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
+ 6 9
= 500 4
* 107 282
+ 10 502
+ 4 6
* 504 504
= 503 505
imp 501 506
all 507
all 508
all 509
* 434 434
* 7 10
* 107 512
= 511 513
all 514
all 515
+ 284 280
+ 280 284
= 517 518
all 519
all 520
all 521
all 522
= 7 10
= 6 9
imp 524 525
all 526
all 527
+ 19 4
= 529 160
imp 525 36
= 93 18
imp 532 36
all 533
imp 534 36
imp 535 36
imp 531 536
imp 209 537
imp 195 538
imp 530 539
all 540
all 541
all 542
all 543
all 544
= 6 18
imp 85 546
= 184 56
imp 548 36
all 549
imp 550 36
imp 551 36
imp 183 552
imp 553 36
imp 92 554
imp 555 36
imp 547 556
imp 557 36
= 9 4
imp 85 559
= 198 18
imp 561 36
all 562
imp 563 36
imp 564 36
imp 81 565
imp 566 36
imp 92 567
imp 568 36
imp 560 569
imp 570 36
= 500 65
= 93 161
imp 573 36
all 574
imp 575 36
imp 576 36
imp 572 577
imp 571 578
imp 558 579
all 580
all 581
all 582
all 583
* 77 163
* 585 168
= 55 586
imp 587 36
all 588
imp 589 36
imp 590 66
imp 60 591
all 592
imp 531 593
imp 209 594
imp 195 595
imp 530 596
imp 175 597
all 598
all 599
all 600
all 601
all 602
* 163 163
* 168 168
+ 604 605
= 55 606
imp 607 36
all 608
imp 609 36
imp 610 66
imp 60 611
all 612
imp 572 613
imp 209 614
imp 195 615
imp 530 616
imp 175 617
all 618
all 619
all 620
all 621
all 622
+ 7 9
= 624 5
= 93 20
imp 626 36
all 627
imp 628 36
= 110 6
imp 630 36
all 631
imp 632 36
imp 633 36
imp 629 634
imp 635 36
imp 433 636
imp 399 637
imp 625 638
all 639
all 640
all 641
= 65 56
imp 85 643
= 128 168
imp 645 36
all 646
imp 647 36
imp 648 36
imp 127 649
imp 650 36
imp 92 651
imp 652 36
imp 644 653
imp 654 36
= 65 18
imp 85 656
= 128 56
imp 658 36
all 659
imp 660 36
imp 661 36
imp 127 662
imp 663 36
imp 92 664
imp 665 36
imp 657 666
imp 667 36
= 361 4
= 93 4
imp 670 36
all 671
imp 672 36
imp 673 439
imp 674 36
imp 573 675
imp 669 676
imp 530 677
imp 668 678
imp 655 679
imp 175 680
all 681
all 682
all 683
all 684
all 685
imp 686 36
imp 642 687
imp 688 36
imp 689 36
imp 623 690
imp 691 36
imp 692 36
imp 603 693
imp 694 36
imp 695 36
imp 584 696
imp 697 36
imp 698 36
imp 545 699
imp 700 36
imp 701 36
imp 528 702
imp 703 36
imp 704 36
imp 523 705
imp 706 36
imp 707 36
imp 516 708
imp 709 36
imp 710 36
imp 510 711
imp 712 36
imp 713 36
imp 499 714
imp 715 36
imp 716 36
imp 469 717
imp 718 36
imp 719 36
imp 460 720
imp 721 36
imp 722 36
imp 407 723
imp 724 36
imp 725 36
imp 373 726
imp 727 36
imp 728 36
imp 347 729
imp 730 36
imp 731 36
imp 330 732
imp 733 36
imp 734 36
imp 312 735
imp 736 36
imp 737 36
imp 301 738
imp 739 36
imp 740 36
imp 269 741
imp 742 36
imp 743 36
imp 261 744
imp 745 36
imp 746 36
imp 242 747
imp 748 36
imp 749 36
imp 239 750
imp 751 36
imp 752 36
imp 226 753
imp 754 36
imp 755 36
imp 159 756
imp 757 36
imp 758 36
imp 149 759
imp 760 36
imp 761 36
imp 120 762
imp 763 36
imp 764 36
imp 84 765
imp 766 36
imp 767 36
imp 74 768
imp 769 36
imp 770 36
imp 54 771
imp 772 36
imp 773 36
imp 46 774
imp 775 36
imp 776 36
imp 43 777
imp 778 36
imp 779 36
imp 34 780
imp 781 36
imp 782 36
imp 17 783
imp 784 36
imp 785 36
imp 3 786
imp 787 36"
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
* 367 69
+ 252 1691
* 18 18
= 1692 1693
imp 216 1694
all 1695
all 1696
all 1697
* 1633 1633
* 250 252
* 367 1700
= 1699 1701
all 1702
all 1703
+ 1428 1426
+ 1426 1428
= 1705 1706
all 1707
all 1708
all 1709
all 1710
= 250 252
imp 1712 119
all 1713
all 1714
+ 260 17
= 1716 726
= 353 127
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 202 1722
imp 770 1723
imp 757 1724
imp 1717 1725
all 1726
all 1727
all 1728
all 1729
all 1730
= 5 127
imp 346 1732
= 746 142
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 745 1738
imp 1739 89
imp 352 1740
imp 1741 89
imp 1733 1742
imp 1743 89
imp 346 1011
= 759 127
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 342 1750
imp 1751 89
imp 352 1752
imp 1753 89
imp 1745 1754
imp 1755 89
= 8 51
= 353 727
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1757 1762
imp 1756 1763
imp 1744 1764
all 1765
all 1766
all 1767
all 1768
imp 329 994
imp 813 1770
all 1771
imp 1772 1352
all 1773
all 1774
* 338 688
* 1776 529
= 59 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 317
imp 325 1782
all 1783
imp 202 1784
imp 770 1785
imp 757 1786
imp 1717 1787
imp 739 1788
all 1789
all 1790
all 1791
all 1792
all 1793
* 688 688
* 529 529
+ 1795 1796
= 59 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 317
imp 325 1802
all 1803
imp 1757 1804
imp 770 1805
imp 757 1806
imp 1717 1807
imp 739 1808
all 1809
all 1810
all 1811
all 1812
all 1813
+ 17 69
+ 0 70
= 1815 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
all 1823
= 881 249
= 353 261
imp 1826 89
all 1827
imp 1828 89
= 370 5
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1829 1834
imp 1835 89
imp 1632 1836
imp 1573 1837
imp 1825 1838
all 1839
all 1840
all 1841
= 51 142
imp 346 1843
= 388 529
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 387 1849
imp 1850 89
imp 352 1851
imp 1852 89
imp 1844 1853
imp 1854 89
= 51 127
imp 346 1856
= 388 142
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 387 1862
imp 1863 89
imp 352 1864
imp 1865 89
imp 1857 1866
imp 1867 89
= 1535 17
= 353 17
imp 1870 89
all 1871
imp 1872 89
imp 1873 1638
imp 1874 89
imp 1758 1875
imp 1869 1876
imp 1717 1877
imp 1868 1878
imp 1855 1879
imp 739 1880
all 1881
all 1882
all 1883
all 1884
all 1885
imp 1886 89
imp 1842 1887
imp 1888 89
imp 1889 89
imp 1814 1890
imp 1891 89
imp 1892 89
imp 1794 1893
imp 1894 89
imp 1895 89
imp 1769 1896
imp 1897 89
imp 1898 89
imp 1731 1899
imp 1900 89
imp 1901 89
imp 1715 1902
imp 1903 89
imp 1904 89
imp 1711 1905
imp 1906 89
imp 1907 89
imp 1704 1908
imp 1909 89
imp 1910 89
imp 1698 1911
imp 1912 89
imp 1913 89
imp 1690 1914
imp 1915 89
imp 1916 89
imp 1673 1917
imp 1918 89
imp 1919 89
imp 1659 1920
imp 1921 89
imp 1922 89
imp 1581 1923
imp 1924 89
imp 1925 89
imp 1547 1926
imp 1927 89
imp 1928 89
imp 1478 1929
imp 1930 89
imp 1931 89
imp 1058 1932
imp 1933 89
imp 1934 89
imp 1454 1935
imp 1936 89
imp 1937 89
imp 1445 1938
imp 1939 89
imp 1940 89
imp 1418 1941
imp 1942 89
imp 1943 89
imp 1413 1944
imp 1945 89
imp 1946 89
imp 1402 1947
imp 1948 89
imp 1949 89
imp 795 1950
imp 1951 89
imp 1952 89
imp 787 1953
imp 1954 89
imp 1955 89
imp 673 1956
imp 1957 89
imp 1958 89
imp 409 1959
imp 1960 89
imp 1961 89
imp 380 1962
imp 1963 89
imp 1964 89
imp 345 1965
imp 1966 89
imp 1967 89
imp 337 1968
imp 1969 89
imp 1970 89
imp 311 1971
imp 1972 89
imp 1973 89
imp 303 1974
imp 1975 89
imp 1976 89
imp 301 1977
imp 1978 89
imp 1979 89
imp 274 1980
imp 1981 89
imp 1982 89
imp 259 1983
imp 1984 89
hyp
mp 248 1986 1986
mp 259 1986 1986
mp 274 1986 1986
mp 301 1986 1986
mp 303 1986 1986
mp 311 1986 1986
mp 337 1986 1986
mp 345 1986 1986
mp 380 1986 1986
mp 409 1986 1986
mp 673 1986 1986
mp 787 1986 1986
mp 795 1986 1986
mp 1402 1986 1986
mp 1413 1986 1986
mp 1418 1986 1986
mp 1445 1986 1986
mp 1454 1986 1986
mp 1058 1986 1986
mp 1478 1986 1986
mp 1547 1986 1986
mp 1581 1986 1986
mp 1659 1986 1986
mp 1673 1986 1986
mp 1690 1986 1986
mp 1698 1986 1986
mp 1704 1986 1986
mp 1711 1986 1986
mp 1715 1986 1986
mp 1731 1986 1986
mp 1769 1986 1986
mp 1794 1986 1986
mp 1814 1986 1986
mp 1842 1986 1986
mp 1886 2020 1986
intro 2021
mp 1889 2019 2022
intro 2023
mp 1892 2018 2024
intro 2025
mp 1895 2017 2026
intro 2027
mp 1898 2016 2028
intro 2029
mp 1901 2015 2030
intro 2031
mp 1904 2014 2032
intro 2033
mp 1907 2013 2034
intro 2035
mp 1910 2012 2036
intro 2037
mp 1913 2011 2038
intro 2039
mp 1916 2010 2040
intro 2041
mp 1919 2009 2042
intro 2043
mp 1922 2008 2044
intro 2045
mp 1925 2007 2046
intro 2047
mp 1928 2006 2048
intro 2049
mp 1931 2005 2050
intro 2051
mp 1934 2004 2052
intro 2053
mp 1937 2003 2054
intro 2055
mp 1940 2002 2056
intro 2057
mp 1943 2001 2058
intro 2059
mp 1946 2000 2060
intro 2061
mp 1949 1999 2062
intro 2063
mp 1952 1998 2064
intro 2065
mp 1955 1997 2066
intro 2067
mp 1958 1996 2068
intro 2069
mp 1961 1995 2070
intro 2071
mp 1964 1994 2072
intro 2073
mp 1967 1993 2074
intro 2075
mp 1970 1992 2076
intro 2077
mp 1973 1991 2078
intro 2079
mp 1976 1990 2080
intro 2081
mp 1979 1989 2082
intro 2083
mp 1982 1988 2084
intro 2085
mp 1985 1987 2086
intro 2087
intro 2088
= 370 127
imp 2090 89
all 2091
+ 1796 726
= 353 2093
imp 2094 89
all 2095
imp 2096 89
imp 2092 89
imp 2098 89
imp 2097 2099
+ 726 1
= 2101 1796
= 51 529
imp 346 2103
= 388 688
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 387 2109
imp 2110 89
imp 352 2111
imp 2112 89
imp 2104 2113
imp 2114 89
= 353 1797
imp 2116 89
all 2117
imp 2118 89
imp 2119 1834
imp 2120 89
imp 1855 2121
imp 2115 2122
imp 2102 2123
= 881 1795
= 51 688
imp 346 2126
v n7
= 388 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 387 2133
imp 2134 89
imp 352 2135
imp 2136 89
imp 2127 2137
imp 2138 89
* 2128 2128
+ 2140 249
= 353 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 1834
imp 2146 89
imp 1632 2147
imp 2139 2148
imp 2125 2149
all 2150
spec 1841 142 1986
spec 2151 127 2152
spec 2124 17 2153
mp 1717 2154 1986
mp 1855 2155 1986
mp 1868 2156 1986
mp 2098 1986 1986
intro 2158
intro 2159
mp 2100 2157 2160
intro 2161
dne 2162
spec 1719 1 1986
= 338 208
imp 2165 89
all 2166
imp 346 89
spec 213 338 1986
= 0 338
imp 347 89
imp 283 2171
spec 204 0 1986
spec 2172 338 2173
+ 51 51
= 2175 338
spec 350 51 1986
= 1 2175
= 2175 1
+ 51 0
s 2180
= 2181 208
add0 51
law 2183
refl 2181
law 2185
subst 2182 2180 51 2184 2186
addS 51 0
law 2188
subst 2179 2181 338 2187 2189
refl 2175
law 2191
subst 2178 2175 338 2190 2192
refl 338
law 2194
subst 1027 338 2175 2193 2195
mp 2176 2177 2196
intro 2197
mp 352 2174 2198
subst 1027 338 0 1986 2195
mp 2170 2199 2200
intro 2201
mp 2168 2169 2202
= 1535 127
* 1535 208
* 127 208
= 2205 2206
* 338 17
* 2208 208
* 142 208
= 2209 2210
= 2208 142
imp 2211 2212
* 338 127
* 2214 208
= 2215 236
= 2214 5
imp 2216 2217
all 2218
spec 244 1535 1986
spec 2219 127 2220
spec 2213 1 2221
* 2208 1
= 2223 558
* 2208 338
= 2225 1
* 127 338
* 367 17
= 2228 1
= 529 1
* 338 142
= 2231 1
+ 127 127
* 142 338
= 1 2234
= 2234 1
* 127 2175
* 142 2175
= 2238 1
* 127 51
+ 2240 2240
* 142 51
+ 2242 2242
= 2243 1
+ 127 2240
+ 142 2242
= 2246 143
spec 53 127 1986
refl 2245
law 2249
subst 2247 2240 127 2248 2250
+ 1 2242
= 2243 2252
refl 2241
law 2254
subst 2253 2240 127 2248 2255
subst 2244 2245 2233 2251 2256
* 142 275
+ 2242 558
= 2258 2259
* 529 8
+ 530 533
= 2261 2262
all 2263
spec 74 127 1986
spec 2264 51 2265
spec 2260 51 2266
subst 2239 2241 2233 2257 2267
= 2234 558
refl 2227
law 2270
subst 2269 338 2175 2193 2271
subst 2236 2237 2233 2268 2272
subst 2235 2227 2233 2273 2271
* 2175 127
* 2175 142
= 2276 1
* 51 127
+ 2278 2278
* 51 142
+ 2280 2280
= 2281 1
+ 127 2278
+ 142 2280
= 2284 143
spec 56 127 1986
refl 2283
law 2287
subst 2285 2278 127 2286 2288
+ 1 2280
= 2281 2290
refl 2279
law 2292
subst 2291 2278 127 2286 2293
subst 2282 2283 2233 2289 2294
* 2175 1
+ 55 55
= 2296 2297
+ 51 5
* 2299 1
+ 55 59
= 2300 2301
all 2302
spec 80 51 1986
spec 2303 51 2304
spec 2298 127 2305
subst 2277 2279 2233 2295 2306
* 1 142
= 2231 2308
refl 2214
law 2310
subst 2309 338 2175 2193 2311
subst 2232 2275 2233 2307 2312
subst 2232 2233 2227 2274 2313
= 1 2231
subst 2315 2214 142 1986 2311
subst 2230 2214 2227 2314 2316
subst 2229 142 2227 2317 1986
+ 5 5
+ 5 2319
+ 5 2320
= 1 2228
+ 51 2175
+ 51 2323
* 2324 5
* 2324 17
= 2326 1
* 2323 5
+ 1446 2328
* 51 17
* 2323 17
+ 2330 2331
= 2332 1
+ 5 2328
+ 17 2331
= 2335 25
= 2331 1
* 2175 5
+ 1446 2338
* 2175 17
+ 2330 2340
= 2341 1
+ 5 2338
+ 17 2340
= 2344 25
= 2340 1
+ 1446 1446
+ 2330 2330
= 2348 1
+ 5 1446
+ 17 2330
= 2351 25
spec 56 5 1986
refl 2350
law 2354
subst 2352 1446 5 2353 2355
+ 1 2330
= 2348 2357
refl 2347
law 2359
subst 2358 1446 5 2353 2360
subst 2349 2350 2319 2356 2361
spec 2298 5 2305
subst 2346 2347 2319 2362 2363
refl 2343
law 2365
subst 2345 2338 2319 2364 2366
+ 1 2340
= 2341 2368
refl 2339
law 2370
subst 2369 1446 5 2353 2371
subst 2342 2343 2320 2367 2372
* 2323 1
+ 55 2296
= 2374 2375
spec 2303 2175 2304
spec 2376 5 2377
subst 2337 2339 2320 2373 2378
refl 2334
law 2380
subst 2336 2328 2320 2379 2381
+ 1 2331
= 2332 2383
refl 2329
law 2385
subst 2384 1446 5 2353 2386
subst 2333 2334 2321 2382 2387
* 2324 1
+ 55 2374
= 2389 2390
spec 2303 2323 2304
spec 2391 5 2392
subst 2327 2329 2321 2388 2393
= 2228 265
= 367 1
+ 2323 51
= 2397 1
+ 2175 51
+ 51 2399
= 2400 275
+ 2175 1
+ 51 275
= 2402 2403
+ 2299 1
+ 51 8
= 2405 2406
all 2407
spec 23 51 1986
spec 2408 51 2409
spec 2404 51 2410
refl 2400
law 2412
subst 2401 2399 2323 2411 2413
+ 2323 1
+ 51 2402
= 2415 2416
spec 2408 2175 2409
spec 2417 51 2418
subst 2398 2400 2324 2414 2419
s 2323
= 1 2397
+ 2323 0
s 2423
= 2424 208
add0 2323
law 2426
refl 2424
law 2428
subst 2425 2423 2323 2427 2429
addS 2323 0
law 2431
subst 2398 2424 2421 2430 2432
refl 2397
law 2434
subst 2422 2397 2421 2433 2435
= 367 208
= 366 1
s 2175
= 1 2399
= 2399 1
+ 2175 0
s 2442
= 2443 208
add0 2175
law 2445
refl 2443
law 2447
subst 2444 2442 2175 2446 2448
addS 2175 0
law 2450
subst 2441 2443 2439 2449 2451
refl 2399
law 2453
subst 2440 2399 2439 2452 2454
= 366 208
refl 366
law 2457
subst 2456 338 2175 2193 2458
subst 2438 2439 2399 2455 2459
subst 2438 2399 2323 2411 2460
refl 367
law 2462
subst 2437 366 2323 2461 2463
subst 2396 2421 2397 2436 2464
subst 2396 2397 2324 2420 2465
refl 368
law 2467
subst 2395 367 2324 2466 2468
subst 2229 2325 2321 2394 2469
subst 2322 368 2321 2470 2468
* 2319 2175
+ 17 17
* 2473 2175
= 2474 1
+ 2319 2319
+ 2473 1
+ 17 25
= 2477 2478
+ 127 8
= 174 2480
all 2481
spec 23 5 1986
spec 2482 5 2483
spec 2479 2319 2484
* 5 2175
+ 2486 2486
* 17 2175
+ 2488 2488
= 2489 1
+ 2319 2486
+ 2473 2488
= 2492 2477
= 2488 1
* 5 51
+ 2495 2495
* 17 51
+ 2497 2497
= 2498 1
+ 5 2495
+ 17 2497
= 2501 25
spec 53 5 1986
refl 2500
law 2504
subst 2502 2495 5 2503 2505
+ 1 2497
= 2498 2507
refl 2496
law 2509
subst 2508 2495 5 2503 2510
subst 2499 2500 2319 2506 2511
* 17 275
+ 2497 70
= 2513 2514
* 127 8
+ 163 456
= 2516 2517
all 2518
spec 74 5 1986
spec 2519 51 2520
spec 2515 51 2521
subst 2494 2496 2319 2512 2522
refl 2491
law 2524
subst 2493 2486 2319 2523 2525
+ 1 2488
= 2489 2527
refl 2487
law 2529
subst 2528 2486 2319 2523 2530
subst 2490 2491 2476 2526 2531
* 2473 1
+ 70 70
= 2533 2534
* 150 1
+ 456 59
= 2536 2537
all 2538
spec 80 5 1986
spec 2539 5 2540
spec 2535 2175 2541
subst 2475 2487 2476 2532 2542
subst 2475 2476 2321 2485 2543
* 2319 338
* 2473 338
= 2546 2533
refl 2545
law 2548
subst 2547 338 2175 2193 2549
* 1 338
= 2225 2551
= 2208 1
= 2208 265
refl 1535
law 2555
subst 2554 338 2175 2193 2556
subst 2553 2338 2319 2364 2557
* 1535 338
refl 2559
law 2560
subst 2552 1535 2319 2558 2561
subst 2226 2545 2472 2550 2562
subst 2226 2472 2321 2544 2563
subst 2226 2321 368 2471 2564
subst 2226 368 2227 2318 2565
subst 2224 338 208 1986 2566
mp 2207 2222 2567
mp 2204 1986 2568
intro 2569
gen 2570
mp 2167 2203 2571
intro 2572
dne 2573
mp 1870 2164 2574
intro 2575
mp 1721 1986 2576
intro 2577
gen 2578
mp 2092 2163 2579
intro 2580
dne 2581
mp 1873 1986 2582
imp 325 994
imp 813 2584
all 2585
imp 2586 1456
spec 1774 5 1986
spec 2587 1 2588
imp 381 89
imp 802 2590
spec 204 51 1986
spec 2591 1 2592
mp 802 1986 1986
intro 2594
intro 2595
mp 812 1986 2596
intro 2597
dne 2598
mp 802 2593 2599
refl 1
law 2601
subst 807 1 51 1986 2602
mp 381 2600 2603
intro 2604
= 59 2128
imp 2606 89
all 2607
imp 2608 89
imp 732 317
imp 2609 2610
spec 2611 1 1986
mp 732 2612 1986
mp 736 2613 1986
mp 317 2605 2614
intro 2615
imp 736 89
= 59 1796
imp 2618 89
all 2619
imp 2620 89
imp 2621 736
imp 736 2621
imp 2623 89
imp 2622 2624
imp 806 2610
all 2626
imp 2609 317
imp 806 2628
all 2629
= 59 1795
imp 2631 89
all 2632
imp 2633 89
imp 2634 732
imp 732 2634
imp 2636 89
imp 2635 2637
imp 2638 89
imp 2630 2639
v n8
= 59 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 317
imp 806 2646
all 2647
* 2128 17
= 59 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 806
imp 806 2653
imp 2655 89
imp 2654 2656
imp 2657 89
imp 2648 2658
all 2659
spec 1398 142 1986
spec 2660 142 2661
spec 2640 1 2662
= 70 688
imp 2664 89
all 2665
imp 2666 89
mp 1014 1986 1986
intro 2668
intro 2669
mp 1016 1986 2670
intro 2671
dne 2672
spec 1013 1 2673
mp 806 2674 1986
mp 771 2675 1986
subst 2609 1 5 2676 1986
mp 2667 1986 2677
intro 2678
dne 2679
intro 2680
intro 2681
gen 2682
mp 2627 2663 2683
mp 2622 1986 1986
intro 2685
intro 2686
mp 2625 2684 2687
intro 2688
dne 2689
+ 127 1796
= 59 2691
imp 2692 89
all 2693
imp 2694 89
= 70 142
imp 2696 89
all 2697
imp 2698 89
+ 142 5
= 70 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 484
imp 2699 2705
spec 509 1 1986
spec 508 17 2707
spec 2706 726 2708
mp 329 2709 1986
+ 17 726
= 1 2691
= 2691 17
* 2691 208
= 2714 235
+ 142 1795
* 2716 208
= 2717 2206
= 2716 127
imp 2718 2719
+ 529 2140
* 2721 208
= 2722 236
= 2721 5
imp 2723 2724
all 2725
spec 244 2691 1986
spec 2726 17 2727
spec 2720 1 2728
* 2716 1
= 2730 456
* 2716 338
= 2732 1
* 338 1796
+ 2214 2734
* 17 338
* 338 1795
+ 2231 2737
= 2738 1
+ 142 2734
+ 529 2737
= 2741 1
+ 1796 142
+ 2743 1796
+ 1795 529
+ 2745 1795
= 2746 1
+ 2140 1795
= 2748 1
= 2214 1
= 1 2227
= 2227 1
= 2237 1
= 2241 1
= 2245 128
spec 53 17 1986
refl 2501
law 2757
subst 2755 2497 17 2756 2758
+ 1 2240
= 2241 2760
refl 2498
law 2762
subst 2761 2497 17 2756 2763
subst 2754 2501 2473 2759 2764
* 127 275
+ 2240 456
= 2766 2767
* 142 8
+ 556 558
= 2769 2770
all 2771
spec 74 17 1986
spec 2772 51 2773
spec 2768 51 2774
subst 2753 2498 2473 2765 2775
= 2227 456
refl 2736
law 2778
subst 2777 338 2175 2193 2779
subst 2752 2488 2473 2776 2780
subst 2751 2736 2473 2781 2779
= 2275 1
= 2279 1
= 2283 128
spec 56 17 1986
refl 2351
law 2787
subst 2785 2330 17 2786 2788
+ 1 2278
= 2279 2790
refl 2348
law 2792
subst 2791 2330 17 2786 2793
subst 2784 2351 2473 2789 2794
spec 2298 17 2305
subst 2783 2348 2473 2795 2796
= 2214 263
refl 2208
law 2799
subst 2798 338 2175 2193 2800
subst 2750 2340 2473 2797 2801
subst 2750 2473 2736 2782 2802
= 1 2214
subst 2804 2208 1797 1986 2800
subst 2749 2208 2736 2803 2805
+ 1 1795
= 2807 2748
= 1 2745
refl 2743
law 2810
subst 2809 2743 1795 1986 2811
refl 1797
law 2813
subst 2808 1795 2743 2812 2814
subst 2747 1797 2736 2806 2815
+ 1796 1796
+ 142 2817
= 1 2746
+ 142 1796
+ 2820 1796
+ 529 1795
+ 2822 1
+ 1795 1
+ 529 2824
= 2823 2825
+ 688 5
+ 2827 1
+ 688 8
= 2828 2829
all 2830
spec 23 142 1986
spec 2831 1796 2832
spec 2826 1796 2833
= 2746 2807
= 2824 2807
spec 15 1796 1986
spec 2836 142 2837
refl 2744
law 2839
subst 2835 2743 2820 2838 2840
subst 2747 2821 2818 2834 2841
subst 2819 2744 2818 2842 2840
+ 529 1
= 2741 2844
= 2737 1
* 2175 1796
* 2175 1795
= 2848 1
* 51 1796
+ 2850 2850
* 51 1795
+ 2852 2852
= 2853 1
+ 1796 2850
+ 1795 2852
= 2856 2824
spec 56 1796 1986
refl 2855
law 2859
subst 2857 2850 1796 2858 2860
+ 1 2852
= 2853 2862
refl 2851
law 2864
subst 2863 2850 1796 2858 2865
subst 2854 2855 2817 2861 2866
spec 2298 1796 2305
subst 2849 2851 2817 2867 2868
* 1 1795
= 2737 2870
refl 2734
law 2872
subst 2871 338 2175 2193 2873
subst 2846 2847 2817 2869 2874
refl 2740
law 2876
subst 2845 2734 2817 2875 2877
subst 2742 2818 2744 2843 2878
subst 2742 2744 2736 2816 2879
+ 1 2737
= 2881 2741
subst 2882 142 2214 2316 2877
subst 2739 2740 2736 2880 2883
+ 127 2817
+ 127 2885
= 1 2738
+ 2233 2817
+ 142 142
+ 2889 1
+ 142 143
= 2890 2891
+ 529 5
+ 2893 1
+ 529 8
= 2894 2895
all 2896
spec 23 127 1986
spec 2897 127 2898
spec 2892 2817 2899
+ 2233 2734
+ 2889 2737
= 2902 2890
refl 2901
law 2904
subst 2903 2734 2817 2875 2905
= 2738 2881
refl 2735
law 2908
subst 2907 2214 2233 2313 2909
subst 2739 2901 2888 2906 2910
subst 2739 2888 2886 2900 2911
subst 2887 2735 2886 2912 2909
* 2691 2175
* 2716 2175
= 2915 1
* 1796 2175
+ 2237 2917
* 1795 2175
+ 2238 2919
= 2920 1
+ 2233 2917
+ 2889 2919
= 2923 2890
= 2919 1
* 1796 51
+ 2926 2926
* 1795 51
+ 2928 2928
= 2929 1
+ 1796 2926
+ 1795 2928
= 2932 2824
spec 53 1796 1986
refl 2931
law 2935
subst 2933 2926 1796 2934 2936
+ 1 2928
= 2929 2938
refl 2927
law 2940
subst 2939 2926 1796 2934 2941
subst 2930 2931 2817 2937 2942
* 1795 275
* 1795 1
+ 2928 2945
= 2944 2946
* 2140 8
* 2140 5
* 2140 1
+ 2949 2950
= 2948 2951
all 2952
spec 74 1796 1986
spec 2953 51 2954
spec 2947 51 2955
subst 2925 2927 2817 2943 2956
refl 2922
law 2958
subst 2924 2917 2817 2957 2959
+ 1 2919
= 2920 2961
refl 2918
law 2963
subst 2962 2237 2233 2268 2964
subst 2921 2922 2888 2960 2965
+ 558 2945
= 2730 2967
* 2893 1
+ 533 59
= 2969 2970
all 2971
spec 80 127 1986
spec 2972 1796 2973
spec 2968 2175 2974
subst 2916 2918 2888 2966 2975
subst 2916 2888 2886 2900 2976
= 2732 2730
* 2691 338
refl 2979
law 2980
subst 2978 338 2175 2193 2981
subst 2733 2914 2886 2977 2982
subst 2733 2886 2735 2913 2983
subst 2733 2735 2736 2884 2984
subst 2731 338 208 1986 2985
mp 2715 2729 2986
mp 2713 1986 2987
intro 2988
gen 2989
mp 2167 2203 2990
intro 2991
dne 2992
refl 2711
law 2994
subst 2712 2711 5 2993 2995
subst 484 5 2711 2996 1986
mp 2695 2710 2997
mp 2621 2690 2998
mp 736 1986 2999
intro 3000
mp 736 1986 1986
intro 3002
mp 2617 3001 3003
intro 3004
dne 3005
mp 736 2616 3006
intro 3007
imp 732 89
= 59 2140
imp 3010 89
all 3011
imp 3012 89
imp 3013 2609
imp 2609 3013
imp 3015 89
imp 3014 3016
imp 3017 89
imp 2648 3018
v n9
= 59 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 317
imp 806 3025
all 3026
* 2641 17
= 59 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 806
imp 806 3032
imp 3034 89
imp 3033 3035
imp 3036 89
imp 3027 3037
all 3038
spec 1398 529 1986
spec 3039 529 3040
spec 3019 1 3041
= 70 2128
imp 3043 89
all 3044
imp 3045 89
subst 2645 1 5 2676 1986
mp 3046 1986 3047
intro 3048
dne 3049
intro 3050
intro 3051
gen 3052
mp 2630 3042 3053
mp 2635 1986 1986
intro 3055
intro 3056
mp 2638 3054 3057
intro 3058
dne 3059
= 588 1795
* 588 208
* 1795 208
= 3062 3063
+ 142 127
* 3065 208
* 2140 208
= 3066 3067
= 3065 2140
imp 3068 3069
+ 529 142
* 3071 208
= 3072 236
= 3071 5
imp 3073 3074
all 3075
spec 244 588 1986
spec 3076 1795 3077
spec 3070 1 3078
* 3065 1
= 3080 2950
* 3065 338
= 3082 1
+ 2214 2208
* 1795 338
+ 2231 2214
= 3086 1
+ 142 1797
+ 529 2748
= 3089 1
+ 1795 2743
+ 2140 2745
= 3092 1
+ 1795 1795
* 2140 338
= 1 3095
= 3095 1
* 2140 2175
= 3098 1
* 2140 51
+ 3100 3100
= 3101 1
+ 2140 3100
+ 2140 1
= 3103 3104
spec 53 1795 1986
refl 2932
law 3107
subst 3105 2928 1795 3106 3108
+ 1 3100
= 3101 3110
refl 2929
law 3112
subst 3111 2928 1795 3106 3113
subst 3102 2932 3094 3109 3114
* 2140 275
+ 3100 2950
= 3116 3117
* 2641 2641
* 3119 8
* 3119 5
* 3119 1
+ 3121 3122
= 3120 3123
all 3124
spec 74 1795 1986
spec 3125 51 3126
spec 3118 51 3127
subst 3099 2929 3094 3115 3128
= 3095 2950
refl 3085
law 3131
subst 3130 338 2175 2193 3132
subst 3097 2919 3094 3129 3133
subst 3096 3085 3094 3134 3132
+ 2140 2140
= 3104 3136
refl 3094
law 3138
subst 3137 1795 2743 2812 3139
subst 3093 3094 3085 3135 3140
+ 1796 1795
+ 142 3142
= 1 3092
+ 1795 2820
+ 2140 2822
= 3146 1
= 3089 2844
+ 1 2140
= 3104 3149
spec 15 1795 1986
spec 3150 1796 3151
refl 3088
law 3153
subst 3148 1797 3142 3152 3154
+ 2140 2844
+ 529 3104
= 3156 3157
+ 3119 8
+ 3119 1
+ 5 3160
= 3159 3161
all 3162
spec 34 1795 1986
spec 3163 142 3164
spec 3158 1796 3165
subst 3147 3088 3143 3155 3166
= 3092 3104
refl 3091
law 3169
subst 3168 2743 2820 2838 3170
subst 3093 3145 3143 3167 3171
subst 3144 3091 3143 3172 3170
subst 3090 3143 3091 3173 3155
subst 3090 3091 3085 3141 3174
+ 1 2214
= 3176 3089
= 2844 3089
subst 3178 1797 2208 2805 3154
subst 3177 142 2214 2316 3179
subst 3087 3088 3085 3175 3180
+ 17 2233
+ 17 3182
= 1 3086
+ 2233 2473
+ 2889 2233
= 3186 1
+ 17 532
+ 127 3188
+ 127 142
+ 127 3190
+ 142 3191
= 3192 1
+ 127 532
+ 17 3194
+ 142 3190
+ 127 3196
= 3197 128
+ 142 128
+ 127 143
= 3199 3200
+ 5 2844
= 2895 3202
all 3203
spec 34 127 1986
spec 3204 17 3205
spec 3201 127 3206
refl 3195
law 3208
subst 3198 3194 3182 3207 3209
spec 3201 532 3206
subst 3193 3195 3183 3210 3211
+ 127 2473
+ 127 3213
+ 142 2233
+ 142 3215
= 3216 143
= 3215 1
+ 17 588
+ 127 3065
= 3220 128
+ 1 142
= 143 3222
spec 15 127 1986
spec 3223 17 3224
refl 3219
law 3226
subst 3221 588 532 3225 3227
spec 3201 17 3206
subst 3218 3219 3188 3228 3229
refl 3214
law 3231
subst 3217 3213 3188 3230 3232
spec 2892 2473 2899
subst 3187 3214 3189 3233 3234
subst 3187 3189 3183 3212 3235
+ 2233 2208
+ 2889 2214
= 3238 2890
refl 3237
law 3240
subst 3239 2208 2473 2802 3241
= 3086 3176
refl 3084
law 3244
subst 3243 2214 2233 2313 3245
subst 3087 3237 3185 3242 3246
subst 3087 3185 3183 3236 3247
subst 3184 3084 3183 3248 3245
* 532 2175
* 3190 2175
= 3251 1
+ 2473 2233
+ 2233 1
+ 127 128
= 3254 3255
+ 2700 1
+ 142 8
= 3257 3258
all 3259
spec 23 17 1986
spec 3260 17 3261
spec 3256 2233 3262
+ 2488 2237
+ 2237 2238
= 3265 1
+ 2473 2237
+ 2233 2238
= 3268 3254
refl 3267
law 3270
subst 3269 2237 2233 2268 3271
+ 1 2238
= 3265 3273
refl 3264
law 3275
subst 3274 2488 2473 2776 3276
subst 3266 3267 3253 3272 3277
* 3190 1
+ 456 558
= 3279 3280
* 2700 1
+ 558 59
= 3282 3283
all 3284
spec 80 17 1986
spec 3285 127 3286
spec 3281 2175 3287
subst 3252 3264 3253 3278 3288
subst 3252 3253 3183 3263 3289
* 532 338
* 3190 338
= 3292 3279
refl 3291
law 3294
subst 3293 338 2175 2193 3295
= 3082 2551
* 588 338
refl 3298
law 3299
subst 3297 588 532 3225 3300
subst 3083 3291 3250 3296 3301
subst 3083 3250 3183 3290 3302
subst 3083 3183 3084 3249 3303
subst 3083 3084 3085 3181 3304
subst 3081 338 208 1986 3305
mp 3064 3079 3306
mp 3061 1986 3307
intro 3308
gen 3309
mp 2167 2203 3310
intro 3311
dne 3312
imp 484 2704
imp 2699 3314
spec 1406 1 1986
spec 1405 17 3316
spec 3315 5 3317
mp 329 3318 1986
mp 806 3319 1986
subst 484 18 1796 3313 3320
mp 2634 3060 3321
mp 732 1986 3322
intro 3323
mp 732 1986 1986
intro 3325
mp 3009 3324 3326
intro 3327
dne 3328
mp 732 3008 3329
intro 3330
intro 3331
intro 3332
gen 3333
mp 1772 2589 3334
mp 1352 2583 3335
intro 3336
intro 3337
intro 3338
intro 3339
intro 3340
intro 3341
intro 3342
gen 3343
gen 3344
gen 3345
gen 3346
gen 3347
mp 1886 2089 3348
intro 3349
+ 727 1535
+ 0 353
= 3351 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
+ 17 1535
= 3360 3352
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
= 353 5
imp 3368 89
all 3369
imp 3370 89
imp 3367 3371
spec 526 338 1986
spec 3372 251 3373
+ 338 1535
= 3375 3352
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
+ 338 353
= 3351 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
+ 2093 1535
= 3391 3383
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
= 3375 1537
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
= 3391 1537
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3405 3412
imp 3398 3413
+ 1797 1535
+ 127 353
= 3415 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
+ 127 1535
= 3424 1537
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
= 3415 1537
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3431 3438
imp 3423 3439
all 3440
+ 142 1535
= 3442 3416
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
= 3442 1537
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3431 3456
imp 3449 3457
all 3458
all 3459
spec 662 338 1986
spec 3460 251 3461
spec 3441 338 3462
spec 3414 0 3463
+ 51 353
= 1536 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
+ 726 1535
= 3473 3465
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
+ 1796 1535
= 3481 3465
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
= 3473 1537
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
+ 51 17
+ 3496 353
= 3391 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3495 3504
imp 3488 3505
+ 1795 1535
= 3507 3465
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
+ 1795 127
+ 3515 1535
= 3516 3497
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3431 3523
imp 3514 3524
all 3525
+ 2140 1535
+ 142 353
= 3527 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
+ 2140 127
+ 3536 1535
+ 148 353
= 3537 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3431 3545
imp 3535 3546
all 3547
all 3548
+ 529 1535
= 3550 3528
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
+ 709 1535
= 3558 3538
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3431 3565
imp 3557 3566
all 3567
all 3568
all 3569
spec 724 338 1986
spec 3570 249 3571
spec 3549 51 3572
spec 3526 250 3573
spec 3506 51 3574
= 3481 1537
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 770 3582
spec 1546 17 1986
spec 3583 51 3584
mp 1573 3585 1986
mp 3480 3575 3586
imp 1756 3495
spec 1546 5 1986
spec 3588 51 3589
mp 1632 3590 1986
mp 3472 3587 3591
subst 3412 2175 338 2196 3592
mp 3390 3464 3593
spec 1823 338 1986
mp 3382 3594 3595
mp 3359 3374 3596
mp 1829 1986 3597
+ 17 368
= 3599 371
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 1833
spec 526 367 1986
spec 3607 1 3608
+ 1716 368
+ 260 0
+ 3611 370
= 3610 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
+ 532 368
+ 17 0
+ 3621 370
= 3620 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
+ 127 368
= 3630 371
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3629 3637
+ 528 368
+ 532 370
= 3639 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
+ 142 368
+ 127 370
= 3648 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3647 3656
all 3657
all 3658
spec 554 367 1986
spec 3659 1 3660
spec 3658 0 3661
spec 3638 250 3662
+ 726 0
+ 3664 370
= 3599 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
+ 249 5
= 1 3673
refl 881
law 3675
subst 3674 881 249 1986 3676
+ 1796 368
+ 17 370
= 3678 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
+ 250 0
+ 249 0
= 1 3688
add0 250
law 3690
refl 3687
law 3692
subst 3689 3687 250 3691 3693
+ 51 368
+ 260 370
= 3695 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
+ 726 368
= 3704 400
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
= 3678 400
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
= 3695 3679
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 3686
imp 3718 3726
+ 1795 368
= 3728 3649
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
= 3630 3679
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
= 3728 3679
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3742 3749
imp 3735 3750
all 3751
= 3648 3679
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3742 3759
imp 3656 3760
all 3761
all 3762
spec 662 367 1986
spec 3763 249 3764
spec 3752 51 3765
spec 3727 250 3766
spec 408 17 1986
mp 1573 3768 1986
mp 3711 3767 3769
+ 260 368
= 3771 400
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
= 3704 3679
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
+ 726 370
= 3599 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3785 3793
= 3599 3649
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3742 3801
all 3802
spec 578 367 1986
spec 3803 250 3804
spec 3794 51 3805
spec 408 5 1986
mp 1632 3807 1986
mp 3778 3806 3808
mp 3703 3770 3809
subst 3686 250 3687 3694 3810
subst 3672 249 881 3677 3811
mp 3619 3663 3812
mp 3606 3609 3813
mp 1833 3598 3814
intro 3815
intro 3816
intro 3817
intro 3818
gen 3819
gen 3820
gen 3821
mp 1842 3350 3822
intro 3823
* 5 0
+ 5 3825
+ 0 59
= 3826 3827
imp 3828 89
all 3829
imp 3830 89
spec 1821 0 1986
* 1 0
+ 1 3833
+ 0 52
= 3834 3835
spec 3829 51 1986
= 3826 1
+ 0 2495
= 1 3839
= 3839 1
spec 3 1 1986
= 3839 2
spec 53 1 1986
refl 3835
law 3845
subst 3843 52 1 3844 3846
subst 3841 2 1 3842 3847
subst 3840 3835 1 3848 3846
+ 1 0
add0 1
law 3851
= 3826 8
mul0 1
law 3854
refl 3834
law 3856
subst 3853 3833 0 3855 3857
subst 3838 3850 1 3852 3858
subst 3838 1 3835 3849 3859
mp 3836 3837 3860
intro 3861
mp 3831 3832 3862
intro 3863
gen 3864
mp 1824 3824 3865
intro 3866
imp 1801 89
imp 325 3868
imp 813 3869
all 3870
imp 736 994
imp 813 3872
all 3873
imp 736 1350
all 3875
imp 3874 3876
spec 1774 17 1986
spec 3877 727 3878
imp 1026 89
= 59 2734
imp 3881 89
all 3882
imp 3883 89
imp 3884 2621
imp 2621 3884
imp 3886 89
imp 3885 3887
imp 1026 317
imp 806 3889
all 3890
= 59 2737
imp 3892 89
all 3893
imp 3894 89
imp 3895 2634
imp 2634 3895
imp 3897 89
imp 3896 3898
imp 3899 89
imp 3891 3900
= 59 2208
imp 3902 89
all 3903
imp 3904 89
imp 3905 806
imp 806 3905
imp 3907 89
imp 3906 3908
imp 3909 89
imp 3891 3910
all 3911
spec 1398 338 1986
spec 3912 726 3913
spec 3901 1 3914
= 70 338
imp 3916 89
all 3917
imp 3918 89
subst 1026 1 5 2676 1986
mp 3919 1986 3920
intro 3921
dne 3922
intro 3923
intro 3924
gen 3925
mp 3891 3915 3926
mp 3885 1986 1986
intro 3928
intro 3929
mp 3888 3927 3930
intro 3931
dne 3932
+ 2734 142
= 59 3934
imp 3935 89
all 3936
imp 3937 89
+ 2737 5
= 70 3939
imp 3940 89
all 3941
imp 3942 89
= 70 2737
imp 3944 89
all 3945
imp 3946 89
imp 3943 3947
imp 484 3948
* 338 726
spec 514 1 1986
spec 513 3950 3951
spec 3949 127 3952
mp 325 3953 1986
+ 3950 127
= 1 3934
= 3934 1
+ 726 127
+ 3958 726
+ 1 1796
= 3960 1797
= 1 2743
refl 3958
law 3963
subst 3962 3958 1796 1986 3964
refl 2093
law 3966
subst 3961 1796 3958 3965 3967
+ 726 726
+ 127 3969
= 1 2744
= 2744 1
+ 127 726
+ 3973 726
+ 2820 1
+ 1796 1
+ 142 3976
= 3975 3977
spec 2897 726 2898
spec 3978 726 3979
= 2744 3960
= 3976 3960
spec 15 726 1986
spec 3982 127 3983
refl 3959
law 3985
subst 3981 3958 3973 3984 3986
subst 3972 3974 3970 3980 3987
subst 3971 3959 3970 3988 3986
+ 3969 127
+ 2817 142
= 3991 1
+ 726 3973
+ 1796 143
= 3994 3977
+ 1795 8
+ 5 2824
= 3996 3997
all 3998
spec 34 726 1986
spec 3999 127 4000
spec 3995 726 4001
+ 726 3958
+ 1796 2743
= 4004 3976
refl 4003
law 4006
subst 4005 3958 3973 3984 4007
+ 2817 1
+ 1796 3976
= 4009 4010
+ 1795 5
+ 4012 1
= 4013 3996
all 4014
spec 23 726 1986
spec 4015 726 4016
spec 4011 127 4017
subst 3992 4003 3993 4008 4018
subst 3992 3993 3970 4002 4019
= 3934 3222
= 2734 1
* 2175 726
= 2847 1
* 51 726
+ 4025 4025
= 2851 1
+ 726 4025
= 2855 3976
spec 56 726 1986
refl 4028
law 4031
subst 4029 4025 726 4030 4032
+ 1 2850
= 2851 4034
refl 4026
law 4036
subst 4035 4025 726 4030 4037
subst 4027 4028 3969 4033 4038
spec 2298 726 2305
subst 4024 4026 3969 4039 4040
* 1 1796
= 2734 4042
refl 3950
law 4044
subst 4043 338 2175 2193 4045
subst 4022 4023 3969 4041 4046
refl 3955
law 4048
subst 4021 3950 3969 4047 4049
subst 3957 3990 3970 4020 4050
subst 3957 3970 3959 3989 4051
subst 3957 3959 2093 3968 4052
subst 3956 3955 2093 4053 4049
subst 484 2093 3955 4054 1986
mp 3938 3954 4055
mp 3884 3933 4056
mp 2621 2690 4057
mp 736 1986 4058
intro 4059
mp 2617 4060 3003
intro 4061
dne 4062
mp 736 2616 4063
intro 4064
* 338 2140
= 59 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 3013
imp 3013 4070
imp 4072 89
imp 4071 4073
imp 4074 89
imp 3891 4075
spec 3912 1796 3913
spec 4076 1 4077
mp 3891 4078 3926
mp 3896 1986 1986
intro 4080
intro 4081
mp 3899 4079 4082
intro 4083
dne 4084
+ 2093 127
+ 1797 142
= 4087 1
+ 1796 3958
= 3091 1
= 1 2737
subst 4091 2734 2817 2875 2873
= 2824 3094
refl 2817
law 4094
subst 4093 1796 3958 3965 4095
subst 4090 2817 2734 4092 4096
+ 726 1796
+ 127 4098
= 1 3091
+ 1796 3973
= 3145 1
+ 127 2093
= 3088 143
spec 2836 726 2837
refl 4103
law 4106
subst 4104 2093 4098 4105 4107
+ 1795 143
+ 142 2824
= 4109 4110
+ 2140 8
+ 5 3104
= 4112 4113
all 4114
spec 34 1796 1986
spec 4115 127 4116
spec 4111 726 4117
subst 4102 4103 4099 4108 4118
= 3091 2824
refl 4089
law 4121
subst 4120 3958 3973 3984 4122
subst 4090 4101 4099 4119 4123
subst 4100 4089 4099 4124 4122
+ 4098 127
+ 3142 142
= 4127 1
+ 726 2691
spec 3995 1796 4001
+ 1796 127
+ 726 4131
+ 1795 142
+ 1796 4133
= 4134 3976
spec 2836 127 2837
refl 4132
law 4137
subst 4135 4131 2691 4136 4138
+ 3142 1
+ 1796 2824
= 4140 4141
spec 4015 1796 4016
spec 4142 127 4143
subst 4128 4132 4129 4139 4144
subst 4128 4129 4099 4130 4145
= 4087 3222
refl 4086
law 4148
subst 4147 2093 4098 4105 4149
subst 4088 4126 4099 4146 4150
subst 4088 4099 4089 4125 4151
subst 4088 4089 2734 4097 4152
= 70 2748
imp 4154 89
all 4155
imp 4156 89
+ 2748 5
= 70 4158
imp 4159 89
all 4160
imp 4161 89
imp 484 4162
imp 4157 4163
spec 1405 2093 3316
spec 4164 127 4165
mp 1801 4166 1986
mp 325 4167 1986
subst 484 4086 2734 4153 4168
mp 3895 4085 4169
mp 2634 3060 4170
mp 732 1986 4171
intro 4172
mp 3009 4173 3326
intro 4174
dne 4175
mp 732 4065 4176
intro 4177
= 18 51
= 17 529
imp 346 4180
= 980 338
imp 4182 89
all 4183
imp 4184 89
+ 353 127
= 4186 688
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
imp 352 4193
imp 4194 89
imp 4181 4195
imp 4196 89
= 127 688
imp 346 4198
= 940 338
imp 4200 89
all 4201
imp 4202 89
+ 353 142
= 4204 2128
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 352 4211
imp 4212 89
imp 4199 4213
imp 4214 89
= 1 529
imp 346 4216
= 759 688
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 342 4222
imp 4223 89
imp 352 4224
imp 4225 89
imp 4217 4226
imp 4227 89
= 128 51
= 353 2748
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
imp 4229 4234
imp 4228 4235
imp 4215 4236
= 5 2128
imp 346 4238
= 746 2641
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
imp 745 4244
imp 4245 89
imp 352 4246
imp 4247 89
imp 4239 4248
imp 4249 89
= 1 688
imp 346 4251
= 759 2128
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 342 4257
imp 4258 89
imp 352 4259
imp 4260 89
imp 4252 4261
imp 4262 89
+ 3119 2140
= 353 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 1757 4269
imp 4263 4270
imp 4250 4271
all 4272
= 5 2641
imp 346 4274
= 746 3020
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
imp 745 4280
imp 4281 89
imp 352 4282
imp 4283 89
imp 4275 4284
imp 4285 89
* 3020 3020
+ 4287 260
= 353 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 1757 4293
imp 1756 4294
imp 4286 4295
all 4296
all 4297
spec 1768 529 1986
spec 4298 142 4299
spec 4273 17 4300
spec 4237 5 4301
mp 4197 4302 1986
mp 757 4303 1986
mp 4179 4304 1986
= 59 2748
imp 4306 89
all 4307
imp 4308 89
= 8 338
imp 4310 89
all 4311
imp 4312 89
spec 229 1 1986
spec 228 338 4314
spec 487 1 1986
spec 486 338 4316
mp 1026 4317 1986
mp 2168 4318 2202
mp 4313 4315 4319
mp 802 4320 2599
subst 4309 1 338 4321 1986
mp 2119 4305 4322
intro 4323
mp 3880 4178 4324
intro 4325
intro 4326
intro 4327
gen 4328
mp 3871 3879 4329
intro 4330
intro 4331
intro 4332
intro 4333
intro 4334
gen 4335
gen 4336
gen 4337
gen 4338
gen 4339
mp 1814 3867 4340
intro 4341
imp 1781 89
imp 325 4343
imp 813 4344
all 4345
* 2231 127
spec 3877 4347 3878
= 353 142
imp 4349 89
all 4350
imp 4351 89
imp 37 89
= 3958 1796
= 2743 1795
= 127 1
imp 4356 89
= 353 529
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4357 4362
imp 4228 4363
imp 4215 4364
imp 4355 4365
= 2745 2140
= 353 688
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 202 4372
imp 4263 4373
imp 4250 4374
imp 4367 4375
all 4376
+ 2140 17
= 4378 3119
= 1 2128
imp 346 4380
= 759 2641
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 342 4386
imp 4387 89
imp 352 4388
imp 4389 89
imp 4381 4390
imp 4391 89
imp 4392 1723
imp 4286 4393
imp 4379 4394
all 4395
all 4396
= 1716 4287
= 5 3020
imp 346 4399
v n10
= 746 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 745 4406
imp 4407 89
imp 352 4408
imp 4409 89
imp 4400 4410
imp 4411 89
imp 4412 1724
imp 4398 4413
all 4414
all 4415
all 4416
spec 1730 529 1986
spec 4417 142 4418
spec 4397 127 4419
spec 4377 17 4420
spec 4366 5 4421
mp 4354 4422 1986
mp 4197 4423 1986
mp 757 4424 1986
mp 4353 4425 1986
subst 736 1 338 4321 1986
mp 4352 4426 4427
intro 4428
* 688 338
= 59 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 1026
imp 1026 4434
imp 4436 89
imp 4435 4437
* 2128 338
= 59 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 1026
imp 1026 4443
imp 4445 89
imp 4444 4446
imp 4447 89
imp 2648 4448
spec 3039 338 3040
spec 4449 1 4450
mp 2630 4451 3053
mp 4435 1986 1986
intro 4453
intro 4454
mp 4438 4452 4455
intro 4456
dne 4457
* 338 529
* 529 338
= 1776 1
+ 529 529
= 1 4430
= 4430 1
* 529 2175
* 688 2175
= 4466 1
* 529 51
+ 4468 4468
* 688 51
+ 4470 4470
= 4471 1
+ 529 4468
+ 688 4470
+ 688 1
= 4474 4475
spec 53 529 1986
refl 4473
law 4478
subst 4476 4468 529 4477 4479
+ 1 4470
= 4471 4481
refl 4469
law 4483
subst 4482 4468 529 4477 4484
subst 4472 4473 4462 4480 4485
* 688 275
+ 4470 691
= 4487 4488
* 2128 8
* 2128 5
* 2128 1
+ 4491 4492
= 4490 4493
all 4494
spec 74 529 1986
spec 4495 51 4496
spec 4489 51 4497
subst 4467 4469 4462 4486 4498
= 4430 691
refl 4460
law 4501
subst 4500 338 2175 2193 4502
subst 4464 4465 4462 4499 4503
subst 4463 4460 4462 4504 4502
* 2175 529
* 2175 688
= 4507 1
* 51 529
+ 4509 4509
* 51 688
+ 4511 4511
= 4512 1
+ 529 4509
+ 688 4511
= 4515 4475
spec 56 529 1986
refl 4514
law 4518
subst 4516 4509 529 4517 4519
+ 1 4511
= 4512 4521
refl 4510
law 4523
subst 4522 4509 529 4517 4524
subst 4513 4514 4462 4520 4525
spec 2298 529 2305
subst 4508 4510 4462 4526 4527
* 1 688
= 1776 4529
refl 4459
law 4531
subst 4530 338 2175 2193 4532
subst 4461 4506 4462 4528 4533
subst 4461 4462 4460 4505 4534
* 529 1776
= 59 4536
imp 4537 89
all 4538
imp 4539 89
= 59 1776
imp 4541 89
all 4542
imp 4543 89
imp 4540 4544
imp 4544 4540
imp 4546 89
imp 4545 4547
* 338 2128
* 688 4549
= 59 4550
imp 4551 89
all 4552
imp 4553 89
= 59 4549
imp 4555 89
all 4556
imp 4557 89
imp 4554 4558
imp 4558 4554
imp 4560 89
imp 4559 4561
imp 4562 89
imp 2630 4563
spec 2660 4459 2661
spec 4564 1 4565
mp 2627 4566 2683
mp 4545 1986 1986
intro 4568
intro 4569
mp 4548 4567 4570
intro 4571
dne 4572
* 4459 142
* 142 4459
= 1777 1
* 142 529
+ 4577 4577
= 1 4536
= 4536 1
* 142 4462
* 529 4475
* 529 688
+ 4583 533
= 4582 4584
* 688 8
+ 689 691
= 4586 4587
all 4588
spec 74 142 1986
spec 4589 529 4590
spec 4585 529 4591
= 4536 533
refl 4575
law 4594
subst 4593 4459 4462 4534 4595
subst 4580 4581 4578 4592 4596
subst 4579 4575 4578 4597 4595
* 4462 142
+ 688 688
* 4600 529
= 4601 1
* 529 142
+ 4603 4603
* 688 529
+ 4605 4605
= 4606 1
+ 4577 4603
+ 4583 4605
+ 4583 1
= 4609 4610
= 691 4529
spec 66 529 1986
spec 4612 142 4613
refl 4608
law 4615
subst 4611 4603 4577 4614 4616
+ 1 4605
= 4606 4618
refl 4604
law 4620
subst 4619 4603 4577 4614 4621
subst 4607 4608 4578 4617 4622
* 4600 1
+ 691 691
= 4624 4625
+ 2128 5
* 4627 1
+ 4492 59
= 4628 4629
all 4630
spec 80 529 1986
spec 4631 529 4632
spec 4626 142 4633
subst 4602 4604 4578 4623 4634
* 1 529
= 1777 4636
refl 4574
law 4638
subst 4637 4459 4462 4534 4639
subst 4576 4599 4578 4635 4640
subst 4576 4578 4575 4598 4641
subst 484 4574 4575 4642 1986
mp 4540 4573 4643
subst 484 4459 4460 4535 4644
mp 4434 4458 4645
mp 1026 4429 4646
mp 89 1986 4647
intro 4648
= 70 1795
imp 4650 89
all 4651
imp 4652 89
= 70 4012
imp 4654 89
all 4655
imp 4656 89
imp 484 4657
imp 4653 4658
spec 1405 726 3316
spec 4659 127 4660
= 70 689
imp 4662 89
all 4663
imp 4664 89
imp 2667 4665
spec 1047 1 1986
spec 1046 142 4667
spec 4666 142 4668
mp 736 4669 1986
mp 2621 4661 4670
mp 325 4671 1986
subst 484 3958 1796 1986 4672
mp 2634 3060 4673
mp 732 1986 4674
intro 4675
mp 3009 4676 3326
intro 4677
dne 4678
mp 732 2616 4679
mp 89 1986 4680
intro 4681
mp 2617 4649 4682
intro 4683
dne 4684
mp 89 1986 4685
intro 4686
= 59 2743
imp 4688 89
all 4689
imp 4690 89
imp 4657 4653
imp 484 4692
spec 513 726 3951
spec 4693 127 4694
mp 325 4695 1986
= 70 4491
imp 4697 89
all 4698
imp 4699 89
imp 3046 4700
spec 1046 529 4667
spec 4701 529 4702
mp 732 4703 1986
subst 484 1796 3958 3965 4704
mp 4691 4696 4705
mp 2621 2690 4706
mp 736 1986 4707
intro 4708
mp 2617 4709 3003
intro 4710
dne 4711
mp 736 2616 4712
mp 89 1986 4713
intro 4714
mp 3009 4687 4715
intro 4716
dne 4717
intro 4718
intro 4719
intro 4720
gen 4721
mp 4346 4348 4722
intro 4723
intro 4724
intro 4725
intro 4726
intro 4727
gen 4728
gen 4729
gen 4730
gen 4731
gen 4732
mp 1794 4342 4733
intro 4734
spec 1039 1 1986
mp 771 4736 1986
imp 325 89
imp 736 4738
imp 813 4739
spec 4740 1 1986
mp 813 4741 1986
imp 1681 89
all 4743
imp 4744 89
imp 505 484
imp 4745 4746
spec 854 1 1986
spec 853 5 4748
spec 4747 127 4749
mp 806 4750 1986
mp 2699 4751 1986
mp 325 4742 4752
spec 4747 17 4749
mp 806 4754 1986
mp 4745 4755 1986
mp 329 4753 4756
intro 4757
mp 806 1986 1986
intro 4759
intro 4760
mp 1034 1986 4761
intro 4762
dne 4763
mp 806 4758 4764
intro 4765
mp 813 1986 1986
intro 4767
intro 4768
mp 1034 1986 4769
intro 4770
dne 4771
mp 813 4766 4772
intro 4773
mp 1035 4774 1986
mp 89 1986 4775
intro 4776
gen 4777
mp 1037 4737 4778
intro 4779
dne 4780
intro 4781
dne 4782
intro 4783
intro 4784
gen 4785
intro 4786
gen 4787
gen 4788
mp 1775 4735 4789
intro 4790
= 0 51
= 275 51
imp 4793 89
all 4794
imp 4795 89
spec 2172 51 2173
= 2180 51
spec 4794 0 1986
mp 4798 4799 2184
intro 4800
mp 4796 4797 4801
+ 0 1535
= 4803 3465
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
= 4803 1537
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 342 347
imp 352 4818
imp 4817 4819
imp 342 119
imp 745 4821
imp 3431 4822
all 4823
spec 640 338 1986
spec 4824 0 4825
spec 4820 51 4826
= 3391 3465
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
+ 2093 353
= 4803 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
+ 1797 353
= 4803 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 3438 4817
imp 4850 4851
= 4803 3416
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 3431 4817
imp 4859 4860
all 4861
spec 3460 0 3461
spec 4862 261 4863
spec 4852 51 4864
= 3391 3352
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
= 3360 4843
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 3438 4879
= 3360 3416
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 3431 4887
all 4888
spec 578 338 1986
spec 4889 261 4890
spec 4880 0 4891
imp 3371 3367
spec 586 338 1986
spec 4893 261 4894
mp 1761 4895 1986
mp 4872 4892 4896
mp 4842 4865 4897
= 3481 3416
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
= 3507 3528
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
= 3415 3538
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 3582 4919
imp 4912 4920
+ 529 353
= 3527 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
+ 529 17
+ 4930 353
= 3537 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 3431 4938
imp 4929 4939
all 4940
+ 3119 1535
= 4942 3528
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
+ 3119 127
+ 4950 1535
= 4951 3538
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 3431 4958
imp 4949 4959
all 4960
all 4961
spec 3570 260 3571
spec 4962 5 4963
spec 4941 249 4964
spec 4921 1 4965
= 1 142
imp 346 4967
= 759 529
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 342 4973
imp 4974 89
imp 352 4975
imp 4976 89
imp 4968 4977
imp 4978 89
= 3507 1537
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4979 4986
spec 1546 127 1986
spec 4987 5 4988
mp 1744 4989 1986
mp 4905 4966 4990
spec 3583 1 3584
mp 1756 4992 1986
mp 3495 4991 4993
subst 3438 8 51 1986 4994
mp 4834 4898 4995
mp 4810 4827 4996
mp 352 4997 2198
+ 338 0
= 4999 338
spec 385 0 1986
= 4999 1
= 4999 3850
refl 4999
law 5004
subst 5003 338 2175 2193 5005
subst 5002 2442 2175 2446 5006
subst 5002 2175 338 2196 5007
mp 5000 5001 5008
intro 5009
mp 387 4998 5010
mp 4792 4802 5011
intro 5012
intro 5013
intro 5014
intro 5015
gen 5016
gen 5017
gen 5018
gen 5019
mp 1769 4791 5020
intro 5021
imp 342 1205
imp 4185 5023
imp 3456 5024
spec 4824 5 4825
spec 5025 1 5026
+ 1795 353
= 3424 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
+ 2140 353
= 3442 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
= 3527 1537
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 3456
imp 5043 5051
= 3550 3416
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
= 3550 1537
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 3431 5066
imp 5059 5067
all 5068
spec 3460 5 3461
spec 5069 726 5070
spec 5052 1 5071
= 3507 3416
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
= 3360 5036
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5050 5086
spec 4889 726 4890
spec 5087 5 5088
imp 4228 5050
spec 1546 142 1986
spec 5090 5 5091
mp 757 5092 1986
mp 5079 5089 5093
mp 5035 5072 5094
+ 2745 1535
= 5096 1537
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
= 3442 3352
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
+ 588 353
= 5096 5111
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5066 5118
imp 5079 5119
spec 4962 1 4963
spec 3548 17 5121
spec 5120 0 5122
spec 4987 1 4988
mp 770 5124 1986
mp 3582 5123 5125
spec 4893 17 4894
mp 1721 5127 1986
mp 5110 5126 5128
subst 5103 3850 1 3852 5129
subst 4887 1716 726 1986 5130
mp 4986 5095 5131
mp 3431 5027 5132
mp 754 1986 1986
intro 5134
intro 5135
mp 756 1986 5136
intro 5137
dne 5138
mp 352 5139 2198
mp 745 1986 1986
intro 5141
intro 5142
mp 752 5140 5143
intro 5144
dne 5145
mp 745 5133 5146
mp 767 1986 1986
intro 5148
intro 5149
mp 769 1986 5150
intro 5151
dne 5152
mp 352 5153 2198
mp 342 1986 1986
intro 5155
intro 5156
mp 765 5154 5157
intro 5158
dne 5159
mp 342 5147 5160
mp 119 1986 5161
intro 5162
intro 5163
intro 5164
intro 5165
intro 5166
gen 5167
gen 5168
gen 5169
gen 5170
gen 5171
mp 1731 5022 5172
intro 5173
imp 1825 89
all 5175
imp 5176 89
s 249
+ 5178 1
= 5179 875
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
= 971 249
imp 5187 89
all 5188
imp 5189 89
= 5179 1594
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5190 5195
imp 5196 89
+ 260 1
= 5198 260
imp 5199 89
all 5200
imp 5201 89
s 260
+ 5203 1
* 412 412
= 5204 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5202 5210
imp 5211 89
= 881 260
imp 5213 89
all 5214
imp 5215 89
= 5204 875
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5216 5221
imp 5222 89
imp 5223 1205
imp 5212 5224
= 971 726
imp 5226 89
all 5227
imp 5228 89
s 726
+ 5230 1
= 5231 1594
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5229 5236
imp 5237 89
= 881 726
imp 5239 89
all 5240
imp 5241 89
= 5231 875
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5242 5247
imp 5248 89
imp 5249 119
imp 5238 5250
all 5251
spec 1605 250 1986
spec 5252 5 5253
spec 5225 1 5254
spec 888 5 1986
mp 5197 5255 5256
= 971 5
imp 5258 89
all 5259
imp 5260 89
= 7 1594
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5261 5266
imp 5267 89
= 1 249
refl 250
law 5270
subst 5269 250 252 1986 5271
spec 888 1 1986
subst 5268 252 250 5272 5273
mp 5186 5257 5274
intro 5275
gen 5276
gen 5277
mp 1715 5174 5278
intro 5279
+ 1137 556
+ 161 163
+ 5281 5282
= 5283 1
* 5 17
* 5 127
+ 5285 5286
+ 263 5287
+ 265 5288
+ 5282 5281
= 1 5290
= 5290 1
+ 265 5286
+ 263 5285
+ 5293 5294
+ 5286 1329
* 5 142
+ 5297 1334
+ 5296 5298
= 5299 1
+ 5286 5294
+ 265 5301
+ 1329 5298
+ 5286 5303
+ 5286 1
= 5304 5305
= 5303 1
+ 5286 5285
+ 263 5308
+ 1329 1334
+ 5297 5310
+ 5297 1
= 5311 5312
+ 1329 1
+ 1 1329
= 5314 5315
spec 15 5286 1986
spec 5316 5285 5317
refl 5309
law 5319
subst 5313 5308 5287 5318 5320
+ 1329 5312
+ 5297 5314
= 5322 5323
* 127 529
+ 5325 8
+ 5325 1
+ 5 5327
= 5326 5328
all 5329
spec 34 5286 1986
spec 5330 263 5331
spec 5324 5285 5332
subst 5307 5309 5288 5321 5333
refl 5302
law 5335
subst 5306 5301 5288 5334 5336
+ 5296 1
+ 5286 5314
= 5338 5339
+ 1329 5
+ 5341 1
+ 1329 8
= 5342 5343
all 5344
spec 23 265 1986
spec 5345 5286 5346
spec 5340 5294 5347
subst 5300 5302 5289 5337 5348
+ 5293 1428
+ 5296 5281
= 5351 5338
= 5281 1
+ 5285 263
+ 1334 1
+ 1 1334
= 5355 5356
spec 15 5285 1986
spec 5357 263 5358
+ 5285 456
+ 1334 556
= 5361 5355
= 558 2308
spec 66 127 1986
spec 5363 1 5364
refl 5360
law 5366
subst 5362 456 263 5365 5367
+ 1 556
= 5281 5369
= 456 263
spec 66 17 1986
spec 5371 5 5372
refl 1428
law 5374
subst 5370 69 5285 5373 5375
subst 5353 5360 5354 5368 5376
subst 5353 5354 5294 5359 5377
refl 5350
law 5379
subst 5352 1428 5294 5378 5380
+ 1 5281
= 5290 5382
= 5282 1
+ 5286 265
spec 5316 265 5317
+ 5286 70
+ 1329 163
= 5388 5314
spec 5371 1 5372
refl 5387
law 5391
subst 5389 70 265 5390 5392
+ 1 163
= 5282 5394
spec 5363 5 5364
refl 1426
law 5397
subst 5395 163 5286 5396 5398
subst 5384 5387 5385 5393 5399
subst 5384 5385 5293 5386 5400
refl 1706
law 5402
subst 5383 1426 5293 5401 5403
subst 5292 5350 5295 5381 5404
subst 5292 5295 5289 5349 5405
subst 5291 1706 5289 5406 5403
+ 5294 5293
+ 5298 5296
= 5409 1
+ 265 5287
+ 263 5411
+ 5297 5305
+ 5286 5312
= 5413 5414
+ 1324 8
+ 1324 1
+ 5 5417
= 5416 5418
all 5419
spec 34 263 1986
spec 5420 265 5421
spec 5415 5287 5422
+ 5285 5293
+ 263 5424
+ 1334 5296
+ 5297 5426
= 5427 5312
+ 1334 5305
+ 5286 5355
= 5429 5430
* 127 142
+ 5432 8
+ 5432 1
+ 5 5434
= 5433 5435
all 5436
spec 34 5285 1986
spec 5437 265 5438
spec 5431 5286 5439
refl 5425
law 5441
subst 5428 5424 5411 5440 5442
+ 5298 1
+ 5297 5355
= 5444 5445
+ 1324 5
+ 5447 1
= 5448 5416
all 5449
spec 23 263 1986
spec 5450 5285 5451
spec 5446 5293 5452
subst 5410 5425 5412 5443 5453
subst 5410 5412 5289 5423 5454
+ 5294 1426
+ 5298 5282
= 5457 5444
refl 5456
law 5459
subst 5458 1426 5293 5401 5460
+ 1 5282
= 5283 5462
refl 1705
law 5464
subst 5463 1428 5294 5378 5465
subst 5284 5456 5408 5461 5466
subst 5284 5408 5289 5455 5467
subst 5284 5289 1706 5407 5468
gen 5469
gen 5470
gen 5471
gen 5472
mp 1711 5280 5473
intro 5474
* 338 69
* 5476 5476
= 5477 1
* 1 250
* 1 5479
+ 5480 5480
+ 5480 5481
+ 5480 5482
* 249 250
* 367 5484
= 1 5485
= 5485 1
* 2324 5480
* 5 249
* 5 5489
* 2324 5490
= 5491 1
* 51 5480
* 2323 5480
+ 5493 5494
* 51 5490
* 2323 5490
+ 5496 5497
= 5498 1
+ 5480 5494
+ 5490 5497
+ 5490 1
= 5501 5502
= 5497 1
* 2175 5480
+ 5493 5505
* 2175 5490
+ 5496 5507
= 5508 1
+ 5480 5505
+ 5490 5507
= 5511 5502
= 5507 1
+ 5493 5493
+ 5496 5496
= 5515 1
+ 5480 5493
+ 5490 5496
= 5518 5502
spec 56 5480 1986
refl 5517
law 5521
subst 5519 5493 5480 5520 5522
+ 1 5496
= 5515 5524
refl 5514
law 5526
subst 5525 5493 5480 5520 5527
subst 5516 5517 5481 5523 5528
spec 2298 5480 2305
subst 5513 5514 5481 5529 5530
refl 5510
law 5532
subst 5512 5505 5481 5531 5533
+ 1 5507
= 5508 5535
refl 5506
law 5537
subst 5536 5493 5480 5520 5538
subst 5509 5510 5482 5534 5539
spec 2376 5480 2377
subst 5504 5506 5482 5540 5541
refl 5500
law 5543
subst 5503 5494 5482 5542 5544
+ 1 5497
= 5498 5546
refl 5495
law 5548
subst 5547 5493 5480 5520 5549
subst 5499 5500 5483 5545 5550
spec 2391 5480 2392
subst 5492 5495 5483 5551 5552
* 2324 1700
* 2324 5484
= 5555 2389
= 5484 1
* 1 64
* 5 5558
* 5 5285
* 17 5560
= 5561 1
* 5 64
* 1 5563
* 17 5285
* 5 5565
= 5566 59
= 5565 1
* 64 5
* 5285 1
* 5 70
= 5570 5571
spec 86 1 1986
spec 85 5 5573
spec 5572 5 5574
* 59 5
* 69 17
= 5577 265
= 70 265
spec 66 5 1986
spec 5579 1 5580
refl 5576
law 5582
subst 5578 59 64 5581 5583
= 1 5577
* 163 1
* 127 59
= 5586 5587
all 5588
spec 86 5 1986
spec 5589 1 5590
spec 84 5 5591
subst 5585 5576 5563 5592 5583
subst 5568 5576 5569 5584 5593
subst 5568 5569 5479 5575 5594
refl 5564
law 5596
subst 5567 5563 5479 5595 5597
spec 5572 64 5574
* 59 64
* 69 5285
* 1 5285
= 5601 5602
refl 5600
law 5604
subst 5603 59 64 5581 5605
= 1 5601
spec 84 64 5591
subst 5607 5600 5559 5608 5605
subst 5562 5600 268 5606 5609
subst 5562 268 5564 5599 5610
subst 5562 5564 5480 5598 5611
* 5 252
* 5 5613
* 17 250
* 17 5615
= 5616 70
= 5615 1
* 1 59
* 5 69
= 5620 59
refl 5619
law 5622
subst 5621 59 64 5581 5623
* 64 1
spec 5572 1 5574
* 59 1
* 69 5
= 5628 64
refl 5627
law 5630
subst 5629 59 64 5581 5631
= 1 5628
spec 84 1 5591
subst 5633 5627 5613 5634 5631
subst 5618 5627 5625 5632 5635
subst 5618 5625 5619 5626 5636
subst 5618 5619 5558 5624 5637
refl 5614
law 5639
subst 5617 5613 5558 5638 5640
* 17 70
= 788 5642
spec 5589 5 5590
spec 5643 252 5644
subst 5557 5614 5559 5641 5645
subst 5557 5559 5480 5612 5646
refl 5554
law 5648
subst 5556 1700 5480 5647 5649
* 1 5484
= 5485 5651
refl 1701
law 5653
subst 5652 367 2324 2466 5654
subst 5487 5554 5488 5650 5655
subst 5487 5488 5483 5553 5656
subst 5486 1701 5483 5657 5654
+ 64 64
* 5659 5659
+ 5285 5285
* 5661 5661
= 5662 1
+ 5481 5481
+ 5490 5490
+ 5665 1
+ 5490 5502
= 5666 5667
* 17 260
* 17 5669
+ 5670 5
+ 5671 1
+ 5670 8
= 5672 5673
all 5674
spec 23 5480 1986
spec 5675 5480 5676
spec 5668 5481 5677
* 64 5659
+ 5679 5679
* 5285 5661
+ 5681 5681
= 5682 1
+ 5481 5679
+ 5665 5681
= 5685 5666
= 5681 1
+ 268 268
* 5285 5285
+ 5689 5689
= 5690 1
+ 5480 268
+ 5490 5689
= 5693 5502
= 5689 1
subst 5695 5564 5480 5598 5599
refl 5692
law 5697
subst 5694 268 5480 5696 5698
+ 1 5689
= 5690 5700
refl 5688
law 5702
subst 5701 268 5480 5696 5703
subst 5691 5692 5481 5699 5704
+ 5285 1
* 5285 5706
+ 5689 5570
= 5707 5708
* 1334 8
* 1334 5
* 1334 1
+ 5711 5712
= 5710 5713
all 5714
spec 74 64 1986
spec 5715 64 5716
spec 5709 64 5717
subst 5687 5688 5481 5705 5718
refl 5684
law 5720
subst 5686 5679 5481 5719 5721
+ 1 5681
= 5682 5723
refl 5680
law 5725
subst 5724 5679 5481 5719 5726
subst 5683 5684 5664 5722 5727
* 5661 1
+ 5570 5570
= 5729 5730
+ 1334 5
* 5732 1
+ 5712 59
= 5733 5734
all 5735
spec 80 64 1986
spec 5736 64 5737
spec 5731 5659 5738
subst 5663 5680 5664 5728 5739
subst 5663 5664 5483 5678 5740
* 5659 1633
* 5661 5476
= 5743 5729
= 5476 1
* 2175 64
* 2175 5285
= 5747 1
* 51 64
+ 5749 5749
* 51 5285
+ 5751 5751
= 5752 1
+ 64 5749
+ 5285 5751
= 5755 5706
spec 56 64 1986
refl 5754
law 5758
subst 5756 5749 64 5757 5759
+ 1 5751
= 5752 5761
refl 5750
law 5763
subst 5762 5749 64 5757 5764
subst 5753 5754 5659 5760 5765
spec 2298 64 2305
subst 5748 5750 5659 5766 5767
* 2175 59
* 2175 69
= 5770 2296
refl 5769
law 5772
subst 5771 59 64 5581 5773
* 1 69
= 5476 5775
refl 1633
law 5777
subst 5776 338 2175 2193 5778
subst 5745 5769 5746 5774 5779
subst 5745 5746 5659 5768 5780
refl 5742
law 5782
subst 5744 1633 5659 5781 5783
* 1 5476
= 5477 5785
refl 1699
law 5787
subst 5786 1633 5659 5781 5788
subst 5478 5742 5660 5784 5789
subst 5478 5660 5483 5741 5790
subst 5478 5483 1701 5658 5791
gen 5792
gen 5793
mp 1704 5475 5794
intro 5795
* 367 1137
+ 250 5797
= 5798 1
* 8 5
* 367 5800
+ 252 5801
* 18 17
* 367 5803
+ 250 5804
= 5805 1
+ 8 5
* 5807 5807
* 42 42
* 588 588
= 5809 5810
= 1 18
refl 8
law 5813
subst 5812 8 17 1986 5814
refl 1693
law 5816
subst 5811 17 8 5815 5817
+ 250 250
+ 250 5819
+ 250 5820
+ 64 5821
+ 64 5822
+ 64 5823
+ 64 5824
+ 252 5825
+ 18 17
* 5827 5827
= 1 5828
= 5828 1
+ 1 2319
* 5831 5831
+ 5 2473
* 5833 5833
= 5834 1
+ 252 5659
+ 5836 5823
+ 250 5661
+ 249 249
+ 249 5839
+ 249 5840
+ 5285 5841
+ 5285 5842
+ 5838 5843
= 5844 1
+ 5659 5823
+ 252 5846
+ 5661 5843
+ 250 5848
= 5849 881
+ 5661 1
+ 5285 5706
= 5851 5852
+ 5732 1
+ 1334 8
= 5854 5855
all 5856
spec 23 64 1986
spec 5857 64 5858
spec 5853 5823 5859
refl 5847
law 5861
subst 5850 5846 5825 5860 5862
+ 5838 1
+ 250 5851
= 5864 5865
+ 3673 1
+ 249 8
= 5867 5868
all 5869
spec 23 252 1986
spec 5870 5659 5871
spec 5866 5823 5872
subst 5845 5847 5826 5863 5873
* 1 5831
* 2319 5831
+ 5875 5876
* 5 5833
* 2473 5833
+ 5878 5879
= 5880 1
+ 5836 5876
+ 5838 5879
= 5883 5864
= 5879 1
+ 64 5819
+ 5886 5886
+ 5285 5839
+ 5888 5888
= 5889 1
+ 5819 5886
+ 64 5891
+ 5839 5888
+ 5285 5893
= 5894 5706
= 5893 1
+ 64 5820
+ 250 5897
+ 249 5706
+ 5285 971
= 5899 5900
+ 260 8
+ 5 5198
= 5902 5903
all 5904
spec 34 250 1986
spec 5905 64 5906
spec 5901 5820 5907
+ 250 5886
+ 250 5909
+ 249 5888
+ 249 5911
= 5912 971
spec 5901 5819 5907
refl 5910
law 5915
subst 5913 5909 5897 5914 5916
+ 5839 1
+ 249 971
= 5918 5919
+ 260 5
+ 5921 1
= 5922 5902
all 5923
spec 23 250 1986
spec 5924 250 5925
spec 5920 5886 5926
subst 5896 5910 5898 5917 5927
subst 5896 5898 5822 5908 5928
refl 5892
law 5930
subst 5895 5891 5822 5929 5931
+ 5888 1
+ 5285 5918
= 5933 5934
spec 5857 5819 5858
spec 5935 5886 5936
subst 5890 5892 5823 5932 5937
* 5 5831
+ 5939 5939
* 17 5833
+ 5941 5941
= 5942 1
+ 5886 5939
+ 5888 5941
= 5945 5933
= 5941 1
* 5 2319
+ 59 5948
* 17 2473
+ 69 5950
= 5951 1
+ 64 5948
+ 5285 5950
= 5954 5706
* 17 25
+ 249 70
= 5956 5957
spec 2519 5 2520
spec 5958 5 5959
refl 5953
law 5961
subst 5955 5948 5819 5960 5962
+ 1 5950
= 5951 5964
refl 5949
law 5966
subst 5965 59 64 5581 5967
subst 5952 5953 5886 5963 5968
spec 2519 1 2520
spec 72 2319 5970
subst 5947 5949 5886 5969 5971
refl 5944
law 5973
subst 5946 5939 5886 5972 5974
+ 1 5941
= 5942 5976
refl 5940
law 5978
subst 5977 5939 5886 5972 5979
subst 5943 5944 5887 5975 5980
spec 2535 5831 2541
subst 5885 5940 5887 5981 5982
subst 5885 5887 5823 5938 5983
refl 5882
law 5985
subst 5884 5876 5823 5984 5986
+ 1 5879
= 5880 5988
= 5878 1
* 1 2319
+ 252 5991
* 5 2473
+ 250 5993
= 5994 881
* 5 25
+ 5285 59
= 5996 5997
spec 74 1 1986
spec 73 5 5999
spec 5998 5 6000
refl 5992
law 6002
subst 5995 5991 5659 6001 6003
* 5 8
+ 250 59
= 6005 6006
spec 73 1 5999
spec 6007 2319 6008
subst 5990 5992 5836 6004 6009
refl 5877
law 6011
subst 5989 5875 5836 6010 6012
subst 5881 5882 5837 5987 6013
* 5833 1
+ 59 2533
= 6015 6016
spec 80 1 1986
spec 79 2319 6018
spec 6017 5831 6019
subst 5835 5877 5837 6014 6020
subst 5835 5837 5826 5874 6021
* 5831 5807
* 5833 5827
= 6024 6015
= 5827 1
+ 13 5
+ 5 17
+ 6028 1
= 6029 31
spec 23 1 1986
spec 22 5 6031
spec 6030 5 6032
= 5827 42
= 25 42
spec 15 5 1986
spec 6035 1 6036
refl 5807
law 6038
subst 6034 8 13 6037 6039
subst 6026 6027 5831 6033 6040
refl 6023
law 6042
subst 6025 5807 5831 6041 6043
* 1 5827
= 5828 6045
refl 5808
law 6047
subst 6046 5807 5831 6041 6048
subst 5830 6023 5832 6044 6049
subst 5830 5832 5826 6022 6050
subst 5829 5808 5826 6051 6048
= 5805 881
= 5804 1
+ 64 250
* 2324 6055
+ 5285 249
* 2324 6057
= 6058 1
+ 64 5897
+ 64 6060
+ 6055 6061
+ 5285 5840
+ 5285 6063
+ 5285 6064
+ 6057 6065
= 6066 1
+ 250 6061
+ 64 6068
+ 249 6065
+ 5285 6070
= 6071 5706
= 6070 1
+ 250 6060
+ 64 6074
+ 249 6064
+ 5285 6076
= 6077 5706
= 6076 1
+ 64 5898
+ 249 6063
+ 5285 6081
= 6082 5706
refl 6080
law 6084
subst 6083 5898 5822 5908 6085
spec 5901 5897 5907
subst 6079 6080 5823 6086 6087
refl 6075
law 6089
subst 6078 6074 5823 6088 6090
spec 5901 6060 5907
subst 6073 6075 5824 6091 6092
refl 6069
law 6094
subst 6072 6068 5824 6093 6095
+ 6057 1
= 6097 5900
spec 5857 250 5858
spec 6098 6061 6099
subst 6067 6069 5825 6096 6100
* 51 6055
* 2323 6055
+ 6102 6103
* 51 6057
* 2323 6057
+ 6105 6106
= 6107 1
+ 6055 6103
+ 6057 6106
= 6110 6097
= 6106 1
+ 64 5886
+ 6055 6113
+ 5285 5888
+ 6057 6115
= 6116 1
+ 250 6113
+ 64 6118
+ 249 6115
+ 5285 6120
= 6121 5706
= 6120 1
+ 64 5909
+ 5285 5911
= 6125 5706
refl 6124
law 6127
subst 6126 5909 5897 5914 6128
spec 5901 5886 5907
subst 6123 6124 6060 6129 6130
refl 6119
law 6132
subst 6122 6118 6060 6131 6133
spec 6098 6113 6099
subst 6117 6119 6061 6134 6135
* 2175 6055
+ 6102 6137
* 2175 6057
+ 6105 6139
= 6140 1
+ 6055 6137
+ 6057 6139
= 6143 6097
= 6139 1
+ 6055 6055
+ 6057 6057
= 6147 1
+ 250 6055
+ 64 6149
+ 249 6057
+ 5285 6151
= 6152 5706
spec 5901 250 5907
refl 6150
law 6155
subst 6153 6149 5886 6154 6156
spec 6098 6055 6099
subst 6148 6150 6113 6157 6158
+ 6102 6102
+ 6105 6105
= 6161 1
+ 6055 6102
+ 6057 6105
= 6164 6097
= 6105 1
* 51 250
+ 5749 6167
* 51 249
+ 5751 6169
= 6170 1
+ 64 6167
+ 5285 6169
= 6173 5706
spec 56 250 1986
refl 6172
law 6176
subst 6174 6167 250 6175 6177
+ 1 6169
= 6170 6179
refl 6168
law 6181
subst 6180 5749 64 5757 6182
subst 6171 6172 6055 6178 6183
* 51 5706
+ 5751 55
= 6185 6186
* 51 8
+ 1446 55
= 6188 6189
all 6190
spec 74 51 1986
spec 6191 64 6192
spec 6187 250 6193
subst 6166 6168 6055 6184 6194
refl 6163
law 6196
subst 6165 6102 6055 6195 6197
+ 1 6105
= 6161 6199
refl 6160
law 6201
subst 6200 6102 6055 6195 6202
subst 6162 6163 6146 6198 6203
spec 2298 6055 2305
subst 6145 6160 6146 6204 6205
subst 6145 6146 6113 6159 6206
refl 6142
law 6208
subst 6144 6137 6113 6207 6209
+ 1 6139
= 6140 6211
refl 6138
law 6213
subst 6212 6102 6055 6195 6214
subst 6141 6142 6114 6210 6215
spec 2376 6055 2377
subst 6112 6138 6114 6216 6217
subst 6112 6114 6061 6136 6218
refl 6109
law 6220
subst 6111 6103 6061 6219 6221
+ 1 6106
= 6107 6223
refl 6104
law 6225
subst 6224 6102 6055 6195 6226
subst 6108 6109 6062 6222 6227
spec 2391 6055 2392
subst 6059 6104 6062 6228 6229
subst 6059 6062 5825 6101 6230
* 2324 5800
* 2324 5803
= 6233 2389
= 5803 1
* 13 5
* 6028 1
+ 59 70
= 6237 6238
spec 79 5 6018
spec 6239 5 6240
= 5803 265
refl 5800
law 6243
subst 6242 8 13 6037 6244
subst 6235 6236 6055 6241 6245
refl 6232
law 6247
subst 6234 5800 6055 6246 6248
* 1 5803
= 5804 6250
refl 5801
law 6252
subst 6251 367 2324 2466 6253
subst 6054 6232 6056 6249 6254
subst 6054 6056 5825 6231 6255
refl 5802
law 6257
subst 6053 5801 5825 6256 6258
subst 5806 5826 5808 6052 6259
subst 5806 5808 1693 5818 6260
* 367 265
+ 250 6262
= 6263 5805
refl 17
law 6265
subst 450 17 8 5815 6266
subst 6264 8 17 6267 6258
subst 5799 5802 1693 6261 6268
intro 6269
gen 6270
gen 6271
gen 6272
mp 1698 5796 6273
intro 6274
spec 1678 1 1986
* 556 1
= 6277 2242
imp 6278 89
all 6279
imp 6280 89
imp 1242 89
= 142 0
imp 6283 89
* 1422 1
= 6285 530
imp 6286 89
all 6287
imp 6288 89
imp 6289 484
imp 6284 6290
= 529 0
imp 6292 89
* 688 17
* 6294 1
= 6295 689
imp 6296 89
all 6297
imp 6298 89
imp 6299 484
imp 6293 6300
all 6301
spec 1305 127 1986
spec 6302 1 6303
spec 6291 51 6304
mp 6282 6305 1986
= 6285 5
imp 6307 89
all 6308
imp 6309 89
= 1 2242
refl 2240
law 6312
subst 6311 2240 127 2248 6313
= 6277 529
imp 6315 89
all 6316
imp 6317 89
= 6277 688
imp 6319 89
all 6320
imp 6321 89
imp 732 736
imp 2609 6323
= 558 529
imp 6325 89
all 6326
imp 6327 89
all 6324
imp 6329 89
imp 6328 6330
= 558 688
imp 6332 89
all 6333
imp 6334 89
imp 6331 89
imp 6336 89
imp 6335 6337
mp 6336 1986 1986
intro 6339
intro 6340
mp 6338 1986 6341
intro 6342
dne 6343
mp 6329 1986 1986
intro 6345
intro 6346
mp 6331 6344 6347
intro 6348
dne 6349
spec 6324 456 6350
imp 484 6289
imp 484 6299
all 6353
spec 1299 127 1986
spec 6354 1 6355
spec 6352 17 6356
mp 329 6357 1986
subst 6310 1137 529 1986 6358
mp 6322 6351 6359
spec 6352 5 6356
mp 806 6361 1986
subst 6310 163 142 1986 6362
mp 6318 6360 6363
subst 6310 127 2240 6314 6364
mp 6281 6306 6365
mp 1360 6276 6366
intro 6367
intro 6368
gen 6369
intro 6370
intro 6371
intro 6372
intro 6373
gen 6374
gen 6375
gen 6376
gen 6377
gen 6378
mp 1690 6275 6379
intro 6380
spec 1676 1 1986
spec 1675 51 6382
mp 1360 6383 1986
spec 97 1 1986
mp 97 6384 6385
intro 6386
gen 6387
mp 1679 6381 6388
intro 6389
= 8 127
imp 6391 89
all 6392
imp 6393 89
imp 6394 1205
imp 136 6395
spec 229 5 1986
spec 6396 1 6397
imp 207 136
imp 505 6399
spec 487 5 1986
spec 6400 1 6401
mp 484 6402 1986
mp 207 6403 1986
mp 123 6398 6404
spec 486 5 4316
mp 806 6406 1986
mp 834 6407 1986
mp 219 6405 6408
mp 119 1986 6409
intro 6410
refl 5
law 6412
subst 1011 5 0 1986 6413
subst 119 0 5 6414 1986
intro 6415
= 48 17
imp 6417 89
all 6418
imp 6419 89
spec 832 5 1986
subst 329 1 0 1986 1986
mp 6420 6421 6422
mp 306 6416 6423
subst 807 1 5 6424 2602
mp 119 1986 6425
intro 6426
mp 207 6411 6427
intro 6428
dne 6429
mp 119 1986 6430
intro 6431
subst 807 1 0 1986 2602
subst 1205 0 1 6433 1986
intro 6434
spec 832 1 1986
subst 806 5 0 1986 1986
mp 831 6436 6437
mp 206 6435 6438
mp 119 1986 6439
intro 6440
mp 834 6432 6441
intro 6442
dne 6443
intro 6444
intro 6445
gen 6446
gen 6447
mp 1677 6390 6448
intro 6449
imp 834 775
= 3442 3465
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
= 4803 3528
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
= 4803 4922
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 5066 4817
imp 6472 6473
spec 4862 17 4863
spec 6474 51 6475
= 3360 4922
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 5066 6483
spec 4889 17 4890
spec 6484 0 6485
+ 2820 1535
+ 0 1796
+ 6488 353
= 6487 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
+ 4930 1535
+ 0 17
+ 6498 353
= 6497 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
= 3550 3352
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6506 6513
+ 688 17
+ 6515 1535
= 6516 5111
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
+ 688 1535
= 6524 3416
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6523 6531
all 6532
+ 148 1535
= 6534 5111
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 3449
all 6542
all 6543
spec 1663 338 1986
spec 6544 17 6545
spec 6533 0 6546
spec 6514 260 6547
+ 2822 1535
= 6549 1537
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
+ 0 260
+ 0 726
= 1 6558
spec 3 260 1986
refl 6557
law 6561
subst 6559 6557 260 6560 6562
= 3360 5028
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
= 1 3973
refl 1665
law 6572
subst 6571 1665 726 1986 6573
+ 51 1535
+ 1796 353
= 6575 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
= 3527 3465
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
= 6575 1537
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 5050
imp 6590 6598
= 4942 3416
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
= 4942 1537
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 3431 6613
imp 6606 6614
all 6615
spec 3460 726 3461
spec 6616 51 6617
spec 6599 260 6618
spec 5090 51 5091
subst 4228 5 51 1986 1986
mp 1855 6620 6621
mp 3514 6619 6622
imp 4986 6570
spec 4889 260 4890
spec 6624 51 6625
spec 4987 51 4988
subst 4979 1 51 1986 1986
mp 1868 6627 6628
mp 3488 6626 6629
mp 6583 6623 6630
subst 6570 726 1665 6574 6631
subst 6556 260 6557 6563 6632
mp 6496 6548 6633
mp 5110 6486 6634
mp 6465 6476 6635
= 6575 3528
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
= 3360 3465
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6597 6650
spec 4889 51 4890
spec 6651 17 6652
imp 770 6483
imp 306 4967
= 1060 529
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 618 6660
imp 6661 89
imp 279 6662
imp 6663 89
imp 6655 6664
imp 6665 89
+ 688 456
= 516 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6666 6674
all 6675
spec 1240 17 1986
spec 6676 338 6677
spec 6654 51 6678
mp 1573 6679 1986
mp 6643 6653 6680
mp 6458 6636 6681
mp 4810 4827 6682
mp 352 6683 2198
mp 387 6684 5010
mp 4792 4802 6685
intro 6686
dne 6687
intro 6688
mp 207 1986 1986
mp 317 6689 6690
mp 778 1986 6691
intro 6692
mp 775 1986 1986
mp 206 6694 1986
intro 6695
intro 6696
mp 778 1986 6697
intro 6698
mp 207 6693 6699
intro 6700
dne 6701
intro 6702
mp 834 1986 1986
mp 775 6703 6704
mp 778 1986 6705
intro 6706
mp 306 1986 1986
mp 317 6708 6690
intro 6709
mp 773 1986 6710
intro 6711
dne 6712
intro 6713
mp 778 1986 6714
intro 6715
= 4803 6576
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
= 3507 3352
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
= 3527 3352
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 4817 5050
imp 6737 6738
spec 6616 0 6617
spec 6739 260 6740
= 0 142
imp 346 6742
= 354 529
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 352 6748
imp 6749 89
imp 352 6750
imp 6751 89
imp 6743 6752
imp 6753 89
spec 5090 0 5091
subst 4228 5 0 1986 1986
mp 6754 6755 6756
mp 6730 6741 6757
= 3481 3352
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
spec 6624 0 6625
spec 4987 0 4988
subst 4979 1 0 1986 1986
mp 1560 6767 6768
mp 6765 6766 6769
mp 6723 6758 6770
subst 6570 726 1665 6574 6771
subst 6556 260 6557 6563 6772
mp 6496 6548 6773
mp 5110 6486 6774
mp 6465 6476 6775
mp 6458 6776 6681
mp 4810 4827 6777
mp 352 6778 2198
mp 387 6779 5010
mp 4792 4802 6780
intro 6781
dne 6782
mp 778 1986 6783
intro 6784
mp 207 6716 6785
intro 6786
dne 6787
mp 778 1986 6788
intro 6789
mp 834 6707 6790
intro 6791
dne 6792
intro 6793
imp 745 761
imp 6795 89
spec 344 5 1986
mp 745 6797 1986
intro 6798
mp 760 5141 1986
intro 6800
mp 6796 6799 6801
mp 6451 1986 6802
intro 6803
gen 6804
mp 762 1986 6805
intro 6806
dne 6807
intro 6808
mp 763 1986 1986
intro 6810
intro 6811
mp 765 1986 6812
intro 6813
dne 6814
mp 763 6809 6815
intro 6816
mp 765 1986 5157
intro 6818
dne 6819
mp 342 6817 6820
intro 6821
mp 766 6822 5154
mp 343 6794 6823
intro 6824
= 17 51
imp 1301 6826
imp 4185 748
imp 6828 89
spec 344 17 1986
mp 4185 6830 1986
intro 6831
mp 4185 1986 1986
mp 747 6833 1986
intro 6834
mp 6829 6832 6835
mp 6827 1986 6836
intro 6837
gen 6838
mp 749 1986 6839
intro 6840
dne 6841
intro 6842
mp 750 1986 1986
intro 6844
intro 6845
mp 752 1986 6846
intro 6847
dne 6848
mp 750 6843 6849
intro 6850
mp 752 1986 5143
intro 6852
dne 6853
mp 745 6851 6854
intro 6855
mp 753 6856 5140
mp 6451 6825 6857
intro 6858
intro 6859
intro 6860
intro 6861
gen 6862
gen 6863
gen 6864
gen 6865
gen 6866
mp 1673 6450 6867
intro 6868
+ 688 4491
+ 529 4492
= 6870 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
+ 529 6294
= 6879 692
imp 6880 89
all 6881
imp 6882 89
spec 6876 5 1986
spec 6881 1 1986
+ 17 542
+ 17 543
= 6886 6887
+ 1 6879
+ 142 689
+ 1 6890
= 6889 6891
= 6879 6890
imp 6892 6893
* 2128 127
+ 688 6895
+ 1 6896
= 6897 13
= 6896 5
imp 6898 6899
all 6900
spec 46 542 1986
spec 6901 543 6902
spec 6894 17 6903
+ 127 6879
= 6905 1
+ 709 6294
= 6907 1
+ 3065 689
= 6909 1
+ 4636 532
+ 127 6890
= 1 6912
= 6912 1
+ 4636 127
+ 17 6915
* 5 688
+ 6917 1
+ 127 6918
+ 6917 128
= 6919 6920
+ 5 143
= 3258 6922
all 6923
spec 34 17 1986
spec 6924 4636 6925
spec 6921 127 6926
= 6912 128
= 6890 1
+ 127 4636
spec 3223 4636 3224
= 6890 143
spec 4612 1 4613
refl 543
law 6934
subst 6932 533 4636 6933 6935
subst 6929 6930 6915 6931 6936
refl 6887
law 6938
subst 6928 543 6915 6937 6939
subst 6914 6916 6911 6927 6940
subst 6913 6887 6911 6941 6939
+ 532 4636
+ 3190 6917
= 6944 1
+ 17 6930
+ 142 6917
+ 127 6947
= 6948 128
refl 6946
law 6950
subst 6949 6930 6915 6931 6951
+ 3190 1
= 6953 3200
spec 3260 127 3261
spec 6954 4636 6955
subst 6945 6946 6916 6952 6956
subst 6945 6916 6911 6927 6957
+ 3190 689
= 6959 6953
refl 534
law 6961
subst 6960 533 4636 6933 6962
+ 1 689
= 6909 6964
refl 675
law 6966
subst 6965 588 532 3225 6967
subst 6910 534 6943 6963 6968
subst 6910 6943 6911 6958 6969
subst 6910 6911 6887 6942 6970
subst 6908 675 6887 6971 1986
* 5 529
+ 6973 528
= 1 6907
+ 528 6973
+ 127 529
* 17 688
+ 6977 6978
= 6979 1
+ 6973 142
+ 17 6981
+ 6978 1
+ 127 6983
+ 6978 128
= 6984 6985
spec 6924 6973 6925
spec 6986 142 6987
+ 142 6973
+ 17 6989
+ 529 6978
+ 127 6991
= 6992 128
+ 1 529
= 2844 6994
spec 15 142 1986
spec 6995 6973 6996
refl 6990
law 6998
subst 6993 6989 6981 6997 6999
+ 6977 1
+ 127 2844
= 7001 7002
spec 3260 142 3261
spec 7003 6973 7004
subst 6980 6990 6982 7000 7005
subst 6980 6982 6974 6988 7006
+ 6977 6294
= 7008 7001
spec 4612 5 4613
refl 531
law 7011
subst 7009 530 6973 7010 7012
+ 1 6294
= 6907 7014
spec 6995 17 6996
refl 674
law 7017
subst 7015 148 528 7016 7018
subst 6908 531 6976 7013 7019
subst 6908 6976 6974 7007 7020
subst 6975 674 6974 7021 7018
= 6905 128
= 6879 1
= 6879 2844
refl 542
law 7026
subst 7025 530 6973 7010 7027
subst 7024 6989 6981 6997 7028
refl 6886
law 7030
subst 7023 542 6981 7029 7031
subst 6906 6982 6974 6988 7032
subst 6906 6974 674 7022 7033
subst 6906 674 6887 6972 7034
mp 6888 6904 7035
mp 544 6885 7036
intro 7037
mp 6883 6884 7038
intro 7039
mp 6878 1986 7040
intro 7041
gen 7042
mp 678 1986 7043
intro 7044
dne 7045
mp 699 1986 7046
intro 7047
gen 7048
mp 681 1986 7049
intro 7050
dne 7051
intro 7052
gen 7053
gen 7054
gen 7055
gen 7056
mp 1664 6869 7057
intro 7058
= 529 1633
+ 142 252
= 7061 250
= 127 304
imp 7063 1638
imp 7064 89
imp 7065 89
imp 7062 7066
imp 7067 89
imp 7068 89
imp 7060 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 352 1610
imp 7078 89
= 688 1633
+ 529 252
= 7081 250
= 142 304
imp 7083 1638
imp 7084 89
imp 7085 89
imp 7082 7086
imp 7087 89
imp 7088 89
imp 7080 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 387 1564
imp 7098 89
= 2128 1633
+ 688 252
= 7101 250
= 529 304
imp 7103 1638
imp 7104 89
imp 7105 89
imp 7102 7106
imp 7107 89
imp 7108 89
imp 7100 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
= 940 142
imp 7118 89
all 7119
imp 7120 89
spec 196 127 1986
= 2844 142
imp 7123 89
all 7124
imp 7125 89
= 940 529
imp 7127 89
all 7128
imp 7129 89
+ 1165 1
= 7131 688
imp 7132 89
all 7133
imp 7134 89
= 4475 5
imp 7136 89
all 7137
imp 7138 89
= 7131 5
imp 7140 89
all 7141
imp 7142 89
imp 7139 7143
imp 7135 7144
s 688
+ 7146 1
= 7147 17
imp 7148 89
all 7149
imp 7150 89
= 7147 5
imp 7152 89
all 7153
imp 7154 89
imp 123 7155
imp 7151 7156
all 7157
spec 140 412 1986
spec 7158 142 7159
spec 7145 127 7160
= 7 688
imp 7162 89
all 7163
imp 7164 89
+ 2208 51
s 7166
+ 7167 1
= 7168 5
imp 7169 89
all 7170
imp 7171 89
+ 1535 51
s 1535
+ 7174 1
= 7175 2208
imp 7176 89
all 7177
imp 7178 89
s 2208
+ 7180 1
= 7181 2214
imp 7182 89
all 7183
imp 7184 89
+ 2214 5
= 7168 7186
imp 7187 89
all 7188
imp 7189 89
imp 283 7190
imp 7185 7191
s 2214
+ 7193 1
= 7194 2231
imp 7195 89
all 7196
imp 7197 89
+ 2214 17
s 7199
+ 7200 1
+ 2231 5
= 7201 7202
imp 7203 89
all 7204
imp 7205 89
imp 123 7206
imp 7198 7207
all 7208
s 2231
+ 7210 1
= 7211 127
imp 7212 89
all 7213
imp 7214 89
+ 2231 17
s 7216
+ 7217 1
= 7218 150
imp 7219 89
all 7220
imp 7221 89
imp 123 7222
imp 7215 7223
all 7224
all 7225
spec 1592 353 1986
spec 7226 1535 7227
spec 7209 51 7228
spec 7192 51 7229
= 7 2214
imp 7231 89
all 7232
imp 7233 89
* 5 338
= 7235 1
+ 1 1
= 1 1535
= 1535 1
= 2338 1
= 2347 1
+ 1 55
= 2350 8
spec 56 1 1986
refl 7242
law 7245
subst 7243 55 1 7244 7246
+ 1 1446
= 2347 7248
refl 2297
law 7250
subst 7249 55 1 7244 7251
subst 7241 7242 7237 7247 7252
spec 2298 1 2305
subst 7240 2297 7237 7253 7254
= 1535 64
refl 353
law 7257
subst 7256 338 2175 2193 7258
subst 7239 2296 7237 7255 7259
subst 7238 353 7237 7260 7258
* 1 2175
= 2486 1
+ 52 52
= 2496 1
+ 1 52
= 2500 8
refl 7266
law 7268
subst 7267 52 1 3844 7269
+ 1 2495
= 2496 7271
refl 7264
law 7273
subst 7272 52 1 3844 7274
subst 7265 7266 7237 7270 7275
* 5 275
+ 2495 59
= 7277 7278
spec 73 51 5999
spec 7279 51 7280
subst 7263 7264 7237 7276 7281
= 7235 59
refl 2551
law 7284
subst 7283 338 2175 2193 7285
subst 7236 7262 7237 7282 7286
subst 7236 7237 353 7261 7287
s 2736
+ 7289 1
= 7290 5
imp 7291 89
all 7292
imp 7293 89
= 2736 1
= 1 2208
subst 7296 1535 2319 2558 2556
= 2736 70
refl 7235
law 7299
subst 7298 338 2175 2193 7300
subst 7295 2486 2319 2523 7301
subst 7295 2319 1535 7297 7302
= 7290 163
imp 7304 89
all 7305
imp 7306 89
imp 802 7307
imp 352 7308
imp 635 7309
= 980 142
imp 7311 89
all 7312
imp 7313 89
s 1137
+ 7315 1
= 7316 556
imp 7317 89
all 7318
imp 7319 89
imp 123 7320
imp 279 7321
imp 7314 7322
all 7323
spec 956 1 1986
spec 955 5 7325
spec 7324 338 7326
spec 7310 338 7327
imp 136 89
imp 7329 434
spec 620 5 1986
spec 7330 1 7331
mp 215 7332 1986
mp 618 7328 7333
mp 352 7334 2198
spec 107 338 1986
mp 387 7335 7336
subst 7294 7235 1535 7303 7337
subst 7234 2551 353 7288 7338
mp 7179 7230 7339
spec 107 51 1986
mp 4796 7340 7341
subst 7172 7173 142 1986 7342
subst 7165 388 127 1986 7343
mp 7130 7161 7344
= 2101 726
imp 7346 89
all 7347
imp 7348 89
* 939 939
= 5231 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7349 7355
imp 7356 89
= 3976 726
imp 7358 89
all 7359
imp 7360 89
= 2824 1796
imp 7362 89
all 7363
imp 7364 89
= 881 1796
imp 7366 89
all 7367
imp 7368 89
s 1796
+ 7370 1
= 7371 875
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
imp 7378 7139
imp 7365 7379
= 971 1795
imp 7381 89
all 7382
imp 7383 89
imp 2125 89
all 7385
imp 7386 89
s 1795
+ 7388 1
= 7389 875
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7387 7394
imp 7395 89
imp 7396 123
imp 7384 7397
all 7398
spec 991 260 1986
spec 7399 142 7400
spec 7380 127 7401
+ 1797 1
= 7403 726
imp 7404 89
all 7405
imp 7406 89
= 3976 1797
imp 7408 89
all 7409
imp 7410 89
= 2824 2748
imp 7412 89
all 7413
imp 7414 89
+ 2748 1
= 7416 5
imp 7417 89
all 7418
imp 7419 89
= 2824 5
imp 7421 89
all 7422
imp 7423 89
imp 7420 7424
imp 7415 7425
= 3104 17
imp 7427 89
all 7428
imp 7429 89
= 3104 5
imp 7431 89
all 7432
imp 7433 89
imp 123 7434
imp 7430 7435
all 7436
spec 140 726 1986
spec 7437 2093 7438
spec 7426 260 7439
= 4098 2093
spec 7409 1796 1986
= 1 1797
subst 7443 2093 4098 4105 3967
mp 7441 7442 7444
intro 7445
mp 7411 7440 7446
= 2093 260
= 1797 1
imp 7449 7420
spec 125 2093 1986
spec 7450 260 7451
mp 7448 7452 1986
mp 7407 7447 7453
mp 7361 7402 7454
spec 888 127 1986
mp 7357 7455 7456
mp 7126 7345 7457
mp 7121 7122 7458
intro 7459
dne 7460
= 2641 1633
+ 2128 252
= 7463 250
= 688 304
imp 7465 1638
imp 7466 89
imp 7467 89
imp 7464 7468
imp 7469 89
imp 7470 89
imp 7462 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
+ 3065 51
= 59 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 1350
all 7485
= 7480 250
= 17 252
imp 7488 89
imp 7487 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
+ 18 51
* 7497 1
= 7498 260
+ 3071 51
= 59 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 330
all 7505
+ 588 51
* 7507 5
= 7508 252
= 7500 250
imp 7510 1465
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
all 7516
imp 7517 89
imp 7509 7518
imp 7506 7519
+ 688 529
+ 7521 51
= 59 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 330
all 7527
* 7480 5
= 7529 252
= 7522 250
imp 7531 1465
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7530 7539
imp 7528 7540
all 7541
spec 1477 7497 1986
spec 7542 1 7543
spec 7520 127 7544
mp 7486 7545 1986
= 1 726
imp 2437 89
all 7548
= 367 0
imp 7550 89
spec 213 367 1986
= 0 367
= 275 367
imp 7554 89
all 7555
imp 7556 89
spec 2172 367 2173
+ 51 366
= 7559 367
spec 7555 366 1986
= 7559 1
= 1 367
subst 7563 367 2324 2466 2463
= 7559 275
refl 7559
law 7566
subst 7565 366 2323 2461 7567
subst 7562 2324 367 7564 7568
mp 7560 7561 7569
intro 7570
mp 7557 7558 7571
subst 7563 367 0 1986 2463
mp 7553 7572 7573
intro 7574
mp 7551 7552 7575
= 726 7508
* 726 208
* 7508 208
= 7578 7579
* 1796 208
* 7480 17
* 7582 208
= 7581 7583
= 1796 7582
imp 7584 7585
= 3063 236
= 1795 5
imp 7587 7588
all 7589
spec 244 726 1986
spec 7590 7508 7591
spec 7586 1 7592
* 1796 1
* 7582 1
= 7594 7595
* 1796 367
= 7597 1
* 367 726
* 7508 367
* 367 1796
= 7601 1
* 367 7508
* 367 7582
= 7604 1
+ 5286 5286
+ 5286 7606
+ 5286 7607
+ 5285 7608
+ 5285 7609
+ 5285 7610
+ 5285 7611
+ 5 7612
+ 5 7613
+ 5 7614
+ 5 7615
* 7582 367
= 1 7617
= 7617 1
+ 5 5287
* 7620 2324
+ 1334 1329
+ 17 7622
* 7623 2324
= 7624 1
+ 2321 7612
+ 17 2473
+ 17 7627
+ 1329 1329
+ 1329 7629
+ 1329 7630
+ 1334 7631
+ 1334 7632
+ 1334 7633
+ 1334 7634
+ 7628 7635
= 7636 1
+ 2320 7612
+ 5 7638
+ 7627 7635
+ 17 7640
= 7641 25
= 7640 1
+ 2319 7612
+ 5 7644
+ 2473 7635
+ 17 7646
= 7647 25
spec 2479 7612 2484
refl 7645
law 7650
subst 7648 7644 7614 7649 7651
+ 7627 1
+ 17 2477
= 7653 7654
spec 2482 2319 2483
spec 7655 7612 7656
subst 7643 7645 7615 7652 7657
refl 7639
law 7659
subst 7642 7638 7615 7658 7660
+ 7628 1
+ 17 7653
= 7662 7663
spec 2482 2320 2483
spec 7664 7612 7665
subst 7637 7639 7616 7661 7666
* 5 2324
* 5287 2324
+ 7668 7669
* 17 2324
* 7622 2324
+ 7671 7672
= 7673 1
+ 2321 7669
+ 7628 7672
= 7676 7662
= 7672 1
+ 5285 5661
+ 5285 7679
+ 7680 7608
+ 1334 1334
+ 1334 7682
+ 1334 7683
+ 7684 7631
= 7685 1
+ 7679 7608
+ 5285 7687
+ 7683 7631
+ 1334 7689
= 7690 5355
= 7689 1
+ 5661 7608
+ 5285 7693
+ 7682 7631
+ 1334 7695
= 7696 5355
+ 7682 1
+ 1334 5355
= 7698 7699
+ 5432 5
+ 7701 1
= 7702 5433
all 7703
spec 23 5285 1986
spec 7704 5285 7705
spec 7700 7608 7706
refl 7694
law 7708
subst 7697 7693 7610 7707 7709
+ 7683 1
+ 1334 7698
= 7711 7712
spec 7704 5661 7705
spec 7713 7608 7714
subst 7692 7694 7611 7710 7715
refl 7688
law 7717
subst 7691 7687 7611 7716 7718
+ 7684 1
+ 1334 7711
= 7720 7721
spec 7704 7679 7705
spec 7722 7608 7723
subst 7686 7688 7612 7719 7724
* 5285 2324
* 5286 2324
+ 7726 7727
* 1334 2324
* 1329 2324
+ 7729 7730
= 7731 1
+ 7680 7727
+ 7684 7730
= 7734 7720
= 7730 1
* 5286 51
* 5286 2323
+ 7737 7738
* 1329 51
* 1329 2323
+ 7740 7741
= 7742 1
+ 5286 7738
+ 1329 7741
= 7745 5314
= 7741 1
* 5286 2175
+ 7737 7748
* 1329 2175
+ 7740 7750
= 7751 1
+ 5286 7748
+ 1329 7750
= 7754 5314
= 7750 1
+ 7737 7737
+ 7740 7740
= 7758 1
+ 5286 7737
+ 1329 7740
= 7761 5314
spec 53 5286 1986
refl 7760
law 7764
subst 7762 7737 5286 7763 7765
+ 1 7740
= 7758 7767
refl 7757
law 7769
subst 7768 7737 5286 7763 7770
subst 7759 7760 7606 7766 7771
* 1329 275
* 1329 1
+ 7740 7774
= 7773 7775
* 5325 8
* 5325 5
* 5325 1
+ 7778 7779
= 7777 7780
all 7781
spec 74 5286 1986
spec 7782 51 7783
spec 7776 51 7784
subst 7756 7757 7606 7772 7785
refl 7753
law 7787
subst 7755 7748 7606 7786 7788
+ 1 7750
= 7751 7790
refl 7749
law 7792
subst 7791 7737 5286 7763 7793
subst 7752 7753 7607 7789 7794
spec 7776 2175 7784
subst 7747 7749 7607 7795 7796
refl 7744
law 7798
subst 7746 7738 7607 7797 7799
+ 1 7741
= 7742 7801
refl 7739
law 7803
subst 7802 7737 5286 7763 7804
subst 7743 7744 7608 7800 7805
spec 7776 2323 7784
subst 7736 7739 7608 7806 7807
refl 7733
law 7809
subst 7735 7727 7608 7808 7810
+ 1 7730
= 7731 7812
= 7729 1
* 5285 51
* 5285 2323
+ 7815 7816
* 1334 51
* 1334 2323
+ 7818 7819
= 7820 1
+ 5285 7816
+ 1334 7819
= 7823 5355
= 7819 1
* 5285 2175
+ 7815 7826
* 1334 2175
+ 7818 7828
= 7829 1
+ 5285 7826
+ 1334 7828
= 7832 5355
= 7828 1
+ 7815 7815
+ 7818 7818
= 7836 1
+ 5285 7815
+ 1334 7818
= 7839 5355
spec 53 5285 1986
refl 7838
law 7842
subst 7840 7815 5285 7841 7843
+ 1 7818
= 7836 7845
refl 7835
law 7847
subst 7846 7815 5285 7841 7848
subst 7837 7838 5661 7844 7849
* 1334 275
+ 7818 5712
= 7851 7852
* 5432 8
* 5432 5
* 5432 1
+ 7855 7856
= 7854 7857
all 7858
spec 74 5285 1986
spec 7859 51 7860
spec 7853 51 7861
subst 7834 7835 5661 7850 7862
refl 7831
law 7864
subst 7833 7826 5661 7863 7865
+ 1 7828
= 7829 7867
refl 7827
law 7869
subst 7868 7815 5285 7841 7870
subst 7830 7831 7679 7866 7871
spec 7853 2175 7861
subst 7825 7827 7679 7872 7873
refl 7822
law 7875
subst 7824 7816 7679 7874 7876
+ 1 7819
= 7820 7878
refl 7817
law 7880
subst 7879 7815 5285 7841 7881
subst 7821 7822 7680 7877 7882
spec 7853 2323 7861
subst 7814 7817 7680 7883 7884
refl 7728
law 7886
subst 7813 7726 7680 7885 7887
subst 7732 7733 7681 7811 7888
* 7622 1
+ 5712 7774
= 7890 7891
* 7701 1
+ 7856 59
= 7893 7894
all 7895
spec 80 5285 1986
spec 7896 5286 7897
spec 7892 2324 7898
subst 7678 7728 7681 7889 7899
subst 7678 7681 7612 7725 7900
refl 7675
law 7902
subst 7677 7669 7612 7901 7903
+ 1 7672
= 7673 7905
= 7671 1
* 5 2323
+ 2495 7908
* 17 2323
+ 2497 7910
= 7911 1
+ 5 7908
+ 17 7910
= 7914 25
= 7910 1
+ 2495 2486
+ 2497 2488
= 7918 1
+ 5 2486
+ 17 2488
= 7921 25
refl 7920
law 7923
subst 7922 2486 2319 2523 7924
= 7918 2527
refl 7917
law 7927
subst 7926 2495 5 2503 7928
subst 7919 7920 2320 7925 7929
spec 2515 2175 2521
subst 7916 7917 2320 7930 7931
refl 7913
law 7933
subst 7915 7908 2320 7932 7934
+ 1 7910
= 7911 7936
refl 7909
law 7938
subst 7937 2495 5 2503 7939
subst 7912 7913 2321 7935 7940
spec 2515 2323 2521
subst 7907 7909 2321 7941 7942
refl 7670
law 7944
subst 7906 7668 2321 7943 7945
subst 7674 7675 7626 7904 7946
* 7623 1
+ 70 7890
= 7948 7949
spec 2539 5287 2540
spec 7950 2324 7951
subst 7625 7670 7626 7947 7952
subst 7625 7626 7616 7667 7953
* 7620 367
* 7623 367
= 7956 7948
refl 7955
law 7958
subst 7957 367 2324 2466 7959
* 1 367
= 7617 7961
= 7582 1
+ 51 532
* 7964 5
+ 51 3190
* 7966 17
= 7967 1
* 532 5
+ 1446 7969
* 3190 17
+ 2330 7971
= 7972 1
+ 5 7969
+ 17 7971
= 7975 25
= 7971 1
+ 69 163
+ 1137 161
= 7979 1
+ 5285 163
+ 1334 161
= 7982 5355
refl 7981
law 7984
subst 7983 163 5286 5396 7985
+ 1 161
= 7979 7987
refl 7978
law 7989
subst 7988 69 5285 5373 7990
subst 7980 7981 5287 7986 7991
spec 3281 5 3287
subst 7977 7978 5287 7992 7993
refl 7974
law 7995
subst 7976 7969 5287 7994 7996
+ 1 7971
= 7972 7998
refl 7970
law 8000
subst 7999 1446 5 2353 8001
subst 7973 7974 7620 7997 8002
* 7966 1
+ 55 3279
= 8004 8005
spec 2303 532 2304
spec 8006 5 8007
subst 7968 7970 7620 8003 8008
= 7582 265
= 7480 1
+ 532 51
+ 3190 51
= 8013 1
+ 51 127
+ 17 8015
+ 127 275
+ 51 128
= 8017 8018
spec 6924 51 6925
spec 8019 127 8020
+ 127 51
+ 17 8022
+ 142 51
+ 127 8024
= 8025 128
spec 3223 51 3224
refl 8023
law 8028
subst 8026 8022 8015 8027 8029
spec 6954 51 6955
subst 8014 8023 8016 8030 8031
subst 8014 8016 7964 8021 8032
+ 1 51
= 7480 8034
refl 7507
law 8036
subst 8035 588 532 3225 8037
subst 8011 8012 7964 8033 8038
refl 7508
law 8040
subst 8010 7507 7964 8039 8041
subst 7963 7965 7620 8009 8042
refl 7600
law 8044
subst 7962 7508 7620 8043 8045
subst 7619 7955 7621 7960 8046
subst 7619 7621 7616 7954 8047
subst 7618 7600 7616 8048 8045
* 2324 7620
* 2324 7623
= 8051 1
+ 5285 7607
+ 5285 8053
+ 5285 8054
+ 5 8055
+ 5 8056
+ 5 8057
+ 7620 8058
+ 1334 7630
+ 1334 8060
+ 1334 8061
+ 17 8062
+ 17 8063
+ 17 8064
+ 7623 8065
= 8066 1
+ 5287 8058
+ 5 8068
+ 7622 8065
+ 17 8070
= 8071 25
= 8070 1
+ 5 7611
+ 5 8074
+ 5 8075
+ 5285 8076
+ 17 7634
+ 17 8078
+ 17 8079
+ 1334 8080
= 8081 1
+ 5285 8075
+ 5 8083
+ 1334 8079
+ 17 8085
= 8086 25
= 8085 1
+ 5285 8074
+ 5 8089
+ 1334 8078
+ 17 8091
= 8092 25
+ 1334 25
+ 17 5355
= 8094 8095
spec 5437 5 5438
spec 8096 7611 8097
refl 8090
law 8099
subst 8093 8089 7613 8098 8100
spec 8096 8074 8097
subst 8088 8090 7614 8101 8102
refl 8084
law 8104
subst 8087 8083 7614 8103 8105
spec 8096 8075 8097
subst 8082 8084 7615 8106 8107
+ 5286 8058
+ 5285 8109
+ 1329 8065
+ 1334 8111
= 8112 5355
= 8111 1
+ 5286 8057
+ 5 8115
+ 1329 8064
+ 17 8117
= 8118 25
= 8117 1
+ 5286 8056
+ 5 8121
+ 1329 8063
+ 17 8123
= 8124 25
= 8123 1
+ 5286 8055
+ 5 8127
+ 1329 8062
+ 17 8129
= 8130 25
= 8129 1
+ 5286 8054
+ 5285 8133
+ 1329 8061
+ 1334 8135
= 8136 5355
= 8135 1
+ 5286 8053
+ 5285 8139
+ 1329 8060
+ 1334 8141
= 8142 5355
+ 1329 5355
+ 1334 5314
= 8144 8145
spec 5330 5285 5331
spec 8146 7607 8147
refl 8140
law 8149
subst 8143 8139 7609 8148 8150
spec 8146 8053 8147
subst 8138 8140 7610 8151 8152
refl 8134
law 8154
subst 8137 8133 7610 8153 8155
spec 8146 8054 8147
subst 8132 8134 7611 8156 8157
refl 8128
law 8159
subst 8131 8127 7611 8158 8160
+ 1329 25
+ 17 5314
= 8162 8163
spec 5330 5 5331
spec 8164 8055 8165
subst 8126 8128 8074 8161 8166
refl 8122
law 8168
subst 8125 8121 8074 8167 8169
spec 8164 8056 8165
subst 8120 8122 8075 8170 8171
refl 8116
law 8173
subst 8119 8115 8075 8172 8174
spec 8164 8057 8165
subst 8114 8116 8076 8175 8176
refl 8110
law 8178
subst 8113 8109 8076 8177 8179
+ 7622 1
= 8181 8145
spec 7704 5286 7705
spec 8182 8058 8183
subst 8073 8110 8077 8180 8184
subst 8073 8077 7615 8108 8185
refl 8069
law 8187
subst 8072 8068 7615 8186 8188
+ 7623 1
+ 17 8181
= 8190 8191
spec 2482 5287 2483
spec 8192 8058 8193
subst 8067 8069 7616 8189 8194
* 51 7620
* 2323 7620
+ 8196 8197
* 51 7623
* 2323 7623
+ 8199 8200
= 8201 1
+ 7620 8197
+ 7623 8200
= 8204 8190
= 8200 1
+ 5285 7606
+ 5285 8207
+ 5 8208
+ 5 8209
+ 7620 8210
+ 1334 7629
+ 1334 8212
+ 17 8213
+ 17 8214
+ 7623 8215
= 8216 1
+ 5287 8210
+ 5 8218
+ 7622 8215
+ 17 8220
= 8221 25
= 8220 1
+ 5 8054
+ 5 8224
+ 5285 8225
+ 17 8061
+ 17 8227
+ 1334 8228
= 8229 1
+ 5285 8224
+ 5 8231
+ 1334 8227
+ 17 8233
= 8234 25
spec 8096 8054 8097
refl 8232
law 8237
subst 8235 8231 8056 8236 8238
spec 8096 8224 8097
subst 8230 8232 8057 8239 8240
+ 5286 8210
+ 5285 8242
+ 1329 8215
+ 1334 8244
= 8245 5355
= 8244 1
+ 5286 8209
+ 5 8248
+ 1329 8214
+ 17 8250
= 8251 25
= 8250 1
+ 5286 8208
+ 5 8254
+ 1329 8213
+ 17 8256
= 8257 25
= 8256 1
+ 5286 8207
+ 5285 8260
+ 1329 8212
+ 1334 8262
= 8263 5355
spec 8146 7606 8147
refl 8261
law 8266
subst 8264 8260 8053 8265 8267
spec 8146 8207 8147
subst 8259 8261 8054 8268 8269
refl 8255
law 8271
subst 8258 8254 8054 8270 8272
spec 8164 8208 8165
subst 8253 8255 8224 8273 8274
refl 8249
law 8276
subst 8252 8248 8224 8275 8277
spec 8164 8209 8165
subst 8247 8249 8225 8278 8279
refl 8243
law 8281
subst 8246 8242 8225 8280 8282
spec 8182 8210 8183
subst 8223 8243 8226 8283 8284
subst 8223 8226 8057 8241 8285
refl 8219
law 8287
subst 8222 8218 8057 8286 8288
spec 8192 8210 8193
subst 8217 8219 8058 8289 8290
* 2175 7620
+ 8196 8292
* 2175 7623
+ 8199 8294
= 8295 1
+ 7620 8292
+ 7623 8294
= 8298 8190
= 8294 1
+ 7620 7620
+ 7623 7623
= 8302 1
+ 5287 7620
+ 5 8304
+ 7622 7623
+ 17 8306
= 8307 25
= 8306 1
+ 5 8207
+ 5285 8310
spec 8096 8207 8097
+ 5286 7620
+ 5285 8313
+ 1329 7623
+ 1334 8315
= 8316 5355
= 8315 1
+ 5286 5287
+ 5 8319
+ 1329 7622
+ 17 8321
= 8322 25
spec 8146 5286 8147
refl 8320
law 8325
subst 8323 8319 8207 8324 8326
spec 8164 5287 8165
subst 8318 8320 8310 8327 8328
refl 8314
law 8330
subst 8317 8313 8310 8329 8331
spec 8182 7620 8183
subst 8309 8314 8311 8332 8333
subst 8309 8311 8209 8312 8334
refl 8305
law 8336
subst 8308 8304 8209 8335 8337
spec 8192 7620 8193
subst 8303 8305 8210 8338 8339
+ 8196 8196
+ 8199 8199
= 8342 1
+ 7620 8196
+ 7623 8199
= 8345 8190
= 8199 1
* 51 5287
+ 1446 8348
* 51 7622
+ 2330 8350
= 8351 1
+ 5 8348
+ 17 8350
= 8354 25
= 8350 1
* 51 5286
+ 5751 8357
* 51 1334
* 51 1329
+ 8359 8360
= 8361 1
+ 5285 8357
+ 1334 8360
= 8364 5355
spec 56 5286 1986
refl 8363
law 8367
subst 8365 8357 5286 8366 8368
+ 1 8360
= 8361 8370
spec 56 5285 1986
refl 8358
law 8373
subst 8371 5751 5285 8372 8374
subst 8362 8363 5287 8369 8375
* 51 5355
+ 8359 55
= 8377 8378
spec 6191 5285 6192
spec 8379 5286 8380
subst 8356 8358 5287 8376 8381
refl 8353
law 8383
subst 8355 8348 5287 8382 8384
+ 1 8350
= 8351 8386
refl 8349
law 8388
subst 8387 1446 5 2353 8389
subst 8352 8353 7620 8385 8390
* 51 25
+ 2330 55
= 8392 8393
spec 6191 5 6192
spec 8394 5287 8395
subst 8347 8349 7620 8391 8396
refl 8344
law 8398
subst 8346 8196 7620 8397 8399
+ 1 8199
= 8342 8401
refl 8341
law 8403
subst 8402 8196 7620 8397 8404
subst 8343 8344 8301 8400 8405
spec 2298 7620 2305
subst 8300 8341 8301 8406 8407
subst 8300 8301 8210 8340 8408
refl 8297
law 8410
subst 8299 8292 8210 8409 8411
+ 1 8294
= 8295 8413
refl 8293
law 8415
subst 8414 8196 7620 8397 8416
subst 8296 8297 8211 8412 8417
spec 2376 7620 2377
subst 8206 8293 8211 8418 8419
subst 8206 8211 8058 8291 8420
refl 8203
law 8422
subst 8205 8197 8058 8421 8423
+ 1 8200
= 8201 8425
refl 8198
law 8427
subst 8426 8196 7620 8397 8428
subst 8202 8203 8059 8424 8429
spec 2391 7620 2392
subst 8052 8198 8059 8430 8431
subst 8052 8059 7616 8195 8432
* 2324 7508
* 2324 7582
= 8435 2389
refl 8434
law 8437
subst 8436 7508 7620 8043 8438
* 1 7582
= 7604 8440
refl 7603
law 8442
subst 8441 367 2324 2466 8443
subst 7605 8434 8050 8439 8444
subst 7605 8050 7616 8433 8445
subst 7605 7616 7600 8049 8446
+ 1795 7599
+ 1795 7603
= 8448 8449
+ 1 7601
+ 1 7604
= 8451 8452
= 7601 7604
imp 8453 8454
* 367 1795
+ 1 8456
= 8457 13
= 8456 5
imp 8458 8459
all 8460
spec 46 7599 1986
spec 8461 7603 8462
spec 8455 1795 8463
+ 2140 7601
= 8465 1
+ 1795 2140
+ 2140 3119
= 8468 1
= 4264 1
= 1795 1
* 7166 7166
+ 2214 51
* 8473 8473
= 8474 1
* 338 150
+ 8476 51
* 8477 8477
* 338 148
+ 8479 51
* 8480 8480
= 8481 1
+ 127 150
+ 8483 51
* 8484 5
* 367 8485
+ 8474 8486
+ 142 148
+ 8488 51
* 8489 17
* 367 8490
+ 252 8491
+ 2140 7604
= 8492 8493
+ 2231 51
= 1 8495
refl 8473
law 8497
subst 8496 8473 688 1986 8498
+ 143 51
* 8500 17
* 367 8501
+ 2140 8502
= 8503 8493
= 1 148
refl 150
law 8506
subst 8505 150 17 1986 8507
refl 8449
law 8509
subst 8504 17 150 8508 8510
subst 8494 688 8473 8499 8511
+ 260 260
+ 260 8513
+ 260 8514
+ 127 8515
+ 127 8516
+ 127 8517
+ 127 8518
+ 5286 8519
+ 5286 8520
+ 5286 8521
+ 5286 8522
+ 5286 8523
+ 5286 8524
+ 5286 8525
+ 5286 8526
+ 250 8527
+ 250 8528
+ 250 8529
+ 250 8530
+ 5 8531
+ 5 8532
+ 5 8533
+ 5 8534
+ 51 8535
* 8495 8495
+ 8537 8491
= 1 8538
= 8538 1
+ 51 8519
+ 5286 7608
+ 5286 8542
+ 5286 8543
+ 5286 8544
+ 250 8545
+ 250 8546
+ 250 8547
+ 250 8548
+ 5 8549
+ 5 8550
+ 5 8551
+ 5 8552
+ 8541 8553
+ 726 3969
+ 726 8555
+ 142 8556
+ 142 8557
+ 142 8558
+ 142 8559
+ 51 8560
+ 1329 7631
+ 1329 8562
+ 1329 8563
+ 1329 8564
+ 249 8565
+ 249 8566
+ 249 8567
+ 249 8568
+ 17 8569
+ 17 8570
+ 17 8571
+ 17 8572
+ 8561 8573
= 8574 1
+ 8519 8553
+ 51 8576
+ 8560 8573
+ 51 8578
= 8579 275
= 8578 1
+ 5286 8518
+ 5286 8582
+ 5286 8583
+ 5286 8584
+ 5286 8585
+ 5286 8586
+ 5286 8587
+ 5286 8588
+ 250 8589
+ 250 8590
+ 250 8591
+ 250 8592
+ 5 8593
+ 5 8594
+ 5 8595
+ 5 8596
+ 127 8597
+ 1329 8559
+ 1329 8599
+ 1329 8600
+ 1329 8601
+ 1329 8602
+ 1329 8603
+ 1329 8604
+ 1329 8605
+ 249 8606
+ 249 8607
+ 249 8608
+ 249 8609
+ 17 8610
+ 17 8611
+ 17 8612
+ 17 8613
+ 142 8614
= 8615 1
+ 127 8596
+ 5 8617
+ 142 8613
+ 17 8619
= 8620 25
= 8619 1
+ 127 8595
+ 5 8623
+ 142 8612
+ 17 8625
= 8626 25
= 8625 1
+ 127 8594
+ 5 8629
+ 142 8611
+ 17 8631
= 8632 25
= 8631 1
+ 127 8593
+ 5 8635
+ 142 8610
+ 17 8637
= 8638 25
= 8637 1
+ 127 8592
+ 250 8641
+ 142 8609
+ 249 8643
= 8644 971
= 8643 1
+ 127 8591
+ 250 8647
+ 142 8608
+ 249 8649
= 8650 971
= 8649 1
+ 127 8590
+ 250 8653
+ 142 8607
+ 249 8655
= 8656 971
= 8655 1
+ 127 8589
+ 250 8659
+ 142 8606
+ 249 8661
= 8662 971
= 8661 1
+ 127 8588
+ 5286 8665
+ 142 8605
+ 1329 8667
= 8668 5314
= 8667 1
+ 127 8587
+ 5286 8671
+ 142 8604
+ 1329 8673
= 8674 5314
= 8673 1
+ 127 8586
+ 5286 8677
+ 142 8603
+ 1329 8679
= 8680 5314
= 8679 1
+ 127 8585
+ 5286 8683
+ 142 8602
+ 1329 8685
= 8686 5314
= 8685 1
+ 127 8584
+ 5286 8689
+ 142 8601
+ 1329 8691
= 8692 5314
= 8691 1
+ 127 8583
+ 5286 8695
+ 142 8600
+ 1329 8697
= 8698 5314
= 8697 1
+ 127 8582
+ 5286 8701
+ 142 8599
+ 1329 8703
= 8704 5314
+ 142 5314
+ 1329 143
= 8706 8707
spec 3204 5286 3205
spec 8708 8518 8709
refl 8702
law 8711
subst 8705 8701 8520 8710 8712
spec 8708 8582 8709
subst 8700 8702 8521 8713 8714
refl 8696
law 8716
subst 8699 8695 8521 8715 8717
spec 8708 8583 8709
subst 8694 8696 8522 8718 8719
refl 8690
law 8721
subst 8693 8689 8522 8720 8722
spec 8708 8584 8709
subst 8688 8690 8523 8723 8724
refl 8684
law 8726
subst 8687 8683 8523 8725 8727
spec 8708 8585 8709
subst 8682 8684 8524 8728 8729
refl 8678
law 8731
subst 8681 8677 8524 8730 8732
spec 8708 8586 8709
subst 8676 8678 8525 8733 8734
refl 8672
law 8736
subst 8675 8671 8525 8735 8737
spec 8708 8587 8709
subst 8670 8672 8526 8738 8739
refl 8666
law 8741
subst 8669 8665 8526 8740 8742
spec 8708 8588 8709
subst 8664 8666 8527 8743 8744
refl 8660
law 8746
subst 8663 8659 8527 8745 8747
+ 142 971
+ 249 143
= 8749 8750
spec 3204 250 3205
spec 8751 8589 8752
subst 8658 8660 8528 8748 8753
refl 8654
law 8755
subst 8657 8653 8528 8754 8756
spec 8751 8590 8752
subst 8652 8654 8529 8757 8758
refl 8648
law 8760
subst 8651 8647 8529 8759 8761
spec 8751 8591 8752
subst 8646 8648 8530 8762 8763
refl 8642
law 8765
subst 8645 8641 8530 8764 8766
spec 8751 8592 8752
subst 8640 8642 8531 8767 8768
refl 8636
law 8770
subst 8639 8635 8531 8769 8771
+ 142 25
+ 17 143
= 8773 8774
spec 3204 5 3205
spec 8775 8593 8776
subst 8634 8636 8532 8772 8777
refl 8630
law 8779
subst 8633 8629 8532 8778 8780
spec 8775 8594 8776
subst 8628 8630 8533 8781 8782
refl 8624
law 8784
subst 8627 8623 8533 8783 8785
spec 8775 8595 8776
subst 8622 8624 8534 8786 8787
refl 8618
law 8789
subst 8621 8617 8534 8788 8790
spec 8775 8596 8776
subst 8616 8618 8535 8791 8792
+ 8518 8553
+ 127 8794
+ 8559 8573
+ 142 8796
= 8797 143
= 8796 1
+ 5286 8517
+ 5286 8800
+ 5286 8801
+ 5286 8802
+ 5286 8803
+ 5286 8804
+ 5286 8805
+ 5286 8806
+ 250 8807
+ 250 8808
+ 250 8809
+ 250 8810
+ 5 8811
+ 5 8812
+ 5 8813
+ 5 8814
+ 127 8815
+ 1329 8558
+ 1329 8817
+ 1329 8818
+ 1329 8819
+ 1329 8820
+ 1329 8821
+ 1329 8822
+ 1329 8823
+ 249 8824
+ 249 8825
+ 249 8826
+ 249 8827
+ 17 8828
+ 17 8829
+ 17 8830
+ 17 8831
+ 142 8832
= 8833 1
+ 127 8814
+ 5 8835
+ 142 8831
+ 17 8837
= 8838 25
= 8837 1
+ 127 8813
+ 5 8841
+ 142 8830
+ 17 8843
= 8844 25
= 8843 1
+ 127 8812
+ 5 8847
+ 142 8829
+ 17 8849
= 8850 25
= 8849 1
+ 127 8811
+ 5 8853
+ 142 8828
+ 17 8855
= 8856 25
= 8855 1
+ 127 8810
+ 250 8859
+ 142 8827
+ 249 8861
= 8862 971
= 8861 1
+ 127 8809
+ 250 8865
+ 142 8826
+ 249 8867
= 8868 971
= 8867 1
+ 127 8808
+ 250 8871
+ 142 8825
+ 249 8873
= 8874 971
= 8873 1
+ 127 8807
+ 250 8877
+ 142 8824
+ 249 8879
= 8880 971
= 8879 1
+ 127 8806
+ 5286 8883
+ 142 8823
+ 1329 8885
= 8886 5314
= 8885 1
+ 127 8805
+ 5286 8889
+ 142 8822
+ 1329 8891
= 8892 5314
= 8891 1
+ 127 8804
+ 5286 8895
+ 142 8821
+ 1329 8897
= 8898 5314
= 8897 1
+ 127 8803
+ 5286 8901
+ 142 8820
+ 1329 8903
= 8904 5314
= 8903 1
+ 127 8802
+ 5286 8907
+ 142 8819
+ 1329 8909
= 8910 5314
= 8909 1
+ 127 8801
+ 5286 8913
+ 142 8818
+ 1329 8915
= 8916 5314
= 8915 1
+ 127 8800
+ 5286 8919
+ 142 8817
+ 1329 8921
= 8922 5314
spec 8708 8517 8709
refl 8920
law 8925
subst 8923 8919 8582 8924 8926
spec 8708 8800 8709
subst 8918 8920 8583 8927 8928
refl 8914
law 8930
subst 8917 8913 8583 8929 8931
spec 8708 8801 8709
subst 8912 8914 8584 8932 8933
refl 8908
law 8935
subst 8911 8907 8584 8934 8936
spec 8708 8802 8709
subst 8906 8908 8585 8937 8938
refl 8902
law 8940
subst 8905 8901 8585 8939 8941
spec 8708 8803 8709
subst 8900 8902 8586 8942 8943
refl 8896
law 8945
subst 8899 8895 8586 8944 8946
spec 8708 8804 8709
subst 8894 8896 8587 8947 8948
refl 8890
law 8950
subst 8893 8889 8587 8949 8951
spec 8708 8805 8709
subst 8888 8890 8588 8952 8953
refl 8884
law 8955
subst 8887 8883 8588 8954 8956
spec 8708 8806 8709
subst 8882 8884 8589 8957 8958
refl 8878
law 8960
subst 8881 8877 8589 8959 8961
spec 8751 8807 8752
subst 8876 8878 8590 8962 8963
refl 8872
law 8965
subst 8875 8871 8590 8964 8966
spec 8751 8808 8752
subst 8870 8872 8591 8967 8968
refl 8866
law 8970
subst 8869 8865 8591 8969 8971
spec 8751 8809 8752
subst 8864 8866 8592 8972 8973
refl 8860
law 8975
subst 8863 8859 8592 8974 8976
spec 8751 8810 8752
subst 8858 8860 8593 8977 8978
refl 8854
law 8980
subst 8857 8853 8593 8979 8981
spec 8775 8811 8776
subst 8852 8854 8594 8982 8983
refl 8848
law 8985
subst 8851 8847 8594 8984 8986
spec 8775 8812 8776
subst 8846 8848 8595 8987 8988
refl 8842
law 8990
subst 8845 8841 8595 8989 8991
spec 8775 8813 8776
subst 8840 8842 8596 8992 8993
refl 8836
law 8995
subst 8839 8835 8596 8994 8996
spec 8775 8814 8776
subst 8834 8836 8597 8997 8998
+ 8517 8553
+ 127 9000
+ 8558 8573
+ 142 9002
= 9003 143
= 9002 1
+ 5286 8516
+ 5286 9006
+ 5286 9007
+ 5286 9008
+ 5286 9009
+ 5286 9010
+ 5286 9011
+ 5286 9012
+ 250 9013
+ 250 9014
+ 250 9015
+ 250 9016
+ 5 9017
+ 5 9018
+ 5 9019
+ 5 9020
+ 127 9021
+ 1329 8557
+ 1329 9023
+ 1329 9024
+ 1329 9025
+ 1329 9026
+ 1329 9027
+ 1329 9028
+ 1329 9029
+ 249 9030
+ 249 9031
+ 249 9032
+ 249 9033
+ 17 9034
+ 17 9035
+ 17 9036
+ 17 9037
+ 142 9038
= 9039 1
+ 127 9020
+ 5 9041
+ 142 9037
+ 17 9043
= 9044 25
= 9043 1
+ 127 9019
+ 5 9047
+ 142 9036
+ 17 9049
= 9050 25
= 9049 1
+ 127 9018
+ 5 9053
+ 142 9035
+ 17 9055
= 9056 25
= 9055 1
+ 127 9017
+ 5 9059
+ 142 9034
+ 17 9061
= 9062 25
= 9061 1
+ 127 9016
+ 250 9065
+ 142 9033
+ 249 9067
= 9068 971
= 9067 1
+ 127 9015
+ 250 9071
+ 142 9032
+ 249 9073
= 9074 971
= 9073 1
+ 127 9014
+ 250 9077
+ 142 9031
+ 249 9079
= 9080 971
= 9079 1
+ 127 9013
+ 250 9083
+ 142 9030
+ 249 9085
= 9086 971
= 9085 1
+ 127 9012
+ 5286 9089
+ 142 9029
+ 1329 9091
= 9092 5314
= 9091 1
+ 127 9011
+ 5286 9095
+ 142 9028
+ 1329 9097
= 9098 5314
= 9097 1
+ 127 9010
+ 5286 9101
+ 142 9027
+ 1329 9103
= 9104 5314
= 9103 1
+ 127 9009
+ 5286 9107
+ 142 9026
+ 1329 9109
= 9110 5314
= 9109 1
+ 127 9008
+ 5286 9113
+ 142 9025
+ 1329 9115
= 9116 5314
= 9115 1
+ 127 9007
+ 5286 9119
+ 142 9024
+ 1329 9121
= 9122 5314
= 9121 1
+ 127 9006
+ 5286 9125
+ 142 9023
+ 1329 9127
= 9128 5314
spec 8708 8516 8709
refl 9126
law 9131
subst 9129 9125 8800 9130 9132
spec 8708 9006 8709
subst 9124 9126 8801 9133 9134
refl 9120
law 9136
subst 9123 9119 8801 9135 9137
spec 8708 9007 8709
subst 9118 9120 8802 9138 9139
refl 9114
law 9141
subst 9117 9113 8802 9140 9142
spec 8708 9008 8709
subst 9112 9114 8803 9143 9144
refl 9108
law 9146
subst 9111 9107 8803 9145 9147
spec 8708 9009 8709
subst 9106 9108 8804 9148 9149
refl 9102
law 9151
subst 9105 9101 8804 9150 9152
spec 8708 9010 8709
subst 9100 9102 8805 9153 9154
refl 9096
law 9156
subst 9099 9095 8805 9155 9157
spec 8708 9011 8709
subst 9094 9096 8806 9158 9159
refl 9090
law 9161
subst 9093 9089 8806 9160 9162
spec 8708 9012 8709
subst 9088 9090 8807 9163 9164
refl 9084
law 9166
subst 9087 9083 8807 9165 9167
spec 8751 9013 8752
subst 9082 9084 8808 9168 9169
refl 9078
law 9171
subst 9081 9077 8808 9170 9172
spec 8751 9014 8752
subst 9076 9078 8809 9173 9174
refl 9072
law 9176
subst 9075 9071 8809 9175 9177
spec 8751 9015 8752
subst 9070 9072 8810 9178 9179
refl 9066
law 9181
subst 9069 9065 8810 9180 9182
spec 8751 9016 8752
subst 9064 9066 8811 9183 9184
refl 9060
law 9186
subst 9063 9059 8811 9185 9187
spec 8775 9017 8776
subst 9058 9060 8812 9188 9189
refl 9054
law 9191
subst 9057 9053 8812 9190 9192
spec 8775 9018 8776
subst 9052 9054 8813 9193 9194
refl 9048
law 9196
subst 9051 9047 8813 9195 9197
spec 8775 9019 8776
subst 9046 9048 8814 9198 9199
refl 9042
law 9201
subst 9045 9041 8814 9200 9202
spec 8775 9020 8776
subst 9040 9042 8815 9203 9204
+ 8516 8553
+ 127 9206
+ 8557 8573
+ 142 9208
= 9209 143
= 9208 1
+ 5286 8515
+ 5286 9212
+ 5286 9213
+ 5286 9214
+ 5286 9215
+ 5286 9216
+ 5286 9217
+ 5286 9218
+ 250 9219
+ 250 9220
+ 250 9221
+ 250 9222
+ 5 9223
+ 5 9224
+ 5 9225
+ 5 9226
+ 127 9227
+ 1329 8556
+ 1329 9229
+ 1329 9230
+ 1329 9231
+ 1329 9232
+ 1329 9233
+ 1329 9234
+ 1329 9235
+ 249 9236
+ 249 9237
+ 249 9238
+ 249 9239
+ 17 9240
+ 17 9241
+ 17 9242
+ 17 9243
+ 142 9244
= 9245 1
+ 127 9226
+ 5 9247
+ 142 9243
+ 17 9249
= 9250 25
= 9249 1
+ 127 9225
+ 5 9253
+ 142 9242
+ 17 9255
= 9256 25
= 9255 1
+ 127 9224
+ 5 9259
+ 142 9241
+ 17 9261
= 9262 25
= 9261 1
+ 127 9223
+ 5 9265
+ 142 9240
+ 17 9267
= 9268 25
= 9267 1
+ 127 9222
+ 250 9271
+ 142 9239
+ 249 9273
= 9274 971
= 9273 1
+ 127 9221
+ 250 9277
+ 142 9238
+ 249 9279
= 9280 971
= 9279 1
+ 127 9220
+ 250 9283
+ 142 9237
+ 249 9285
= 9286 971
= 9285 1
+ 127 9219
+ 250 9289
+ 142 9236
+ 249 9291
= 9292 971
= 9291 1
+ 127 9218
+ 5286 9295
+ 142 9235
+ 1329 9297
= 9298 5314
= 9297 1
+ 127 9217
+ 5286 9301
+ 142 9234
+ 1329 9303
= 9304 5314
= 9303 1
+ 127 9216
+ 5286 9307
+ 142 9233
+ 1329 9309
= 9310 5314
= 9309 1
+ 127 9215
+ 5286 9313
+ 142 9232
+ 1329 9315
= 9316 5314
= 9315 1
+ 127 9214
+ 5286 9319
+ 142 9231
+ 1329 9321
= 9322 5314
= 9321 1
+ 127 9213
+ 5286 9325
+ 142 9230
+ 1329 9327
= 9328 5314
= 9327 1
+ 127 9212
+ 5286 9331
+ 142 9229
+ 1329 9333
= 9334 5314
spec 8708 8515 8709
refl 9332
law 9337
subst 9335 9331 9006 9336 9338
spec 8708 9212 8709
subst 9330 9332 9007 9339 9340
refl 9326
law 9342
subst 9329 9325 9007 9341 9343
spec 8708 9213 8709
subst 9324 9326 9008 9344 9345
refl 9320
law 9347
subst 9323 9319 9008 9346 9348
spec 8708 9214 8709
subst 9318 9320 9009 9349 9350
refl 9314
law 9352
subst 9317 9313 9009 9351 9353
spec 8708 9215 8709
subst 9312 9314 9010 9354 9355
refl 9308
law 9357
subst 9311 9307 9010 9356 9358
spec 8708 9216 8709
subst 9306 9308 9011 9359 9360
refl 9302
law 9362
subst 9305 9301 9011 9361 9363
spec 8708 9217 8709
subst 9300 9302 9012 9364 9365
refl 9296
law 9367
subst 9299 9295 9012 9366 9368
spec 8708 9218 8709
subst 9294 9296 9013 9369 9370
refl 9290
law 9372
subst 9293 9289 9013 9371 9373
spec 8751 9219 8752
subst 9288 9290 9014 9374 9375
refl 9284
law 9377
subst 9287 9283 9014 9376 9378
spec 8751 9220 8752
subst 9282 9284 9015 9379 9380
refl 9278
law 9382
subst 9281 9277 9015 9381 9383
spec 8751 9221 8752
subst 9276 9278 9016 9384 9385
refl 9272
law 9387
subst 9275 9271 9016 9386 9388
spec 8751 9222 8752
subst 9270 9272 9017 9389 9390
refl 9266
law 9392
subst 9269 9265 9017 9391 9393
spec 8775 9223 8776
subst 9264 9266 9018 9394 9395
refl 9260
law 9397
subst 9263 9259 9018 9396 9398
spec 8775 9224 8776
subst 9258 9260 9019 9399 9400
refl 9254
law 9402
subst 9257 9253 9019 9401 9403
spec 8775 9225 8776
subst 9252 9254 9020 9404 9405
refl 9248
law 9407
subst 9251 9247 9020 9406 9408
spec 8775 9226 8776
subst 9246 9248 9021 9409 9410
+ 8515 8553
+ 127 9412
+ 8556 8573
+ 142 9414
= 9415 143
= 9414 1
+ 5286 8514
+ 5286 9418
+ 5286 9419
+ 5286 9420
+ 5286 9421
+ 5286 9422
+ 5286 9423
+ 5286 9424
+ 250 9425
+ 250 9426
+ 250 9427
+ 250 9428
+ 5 9429
+ 5 9430
+ 5 9431
+ 5 9432
+ 260 9433
+ 1329 8555
+ 1329 9435
+ 1329 9436
+ 1329 9437
+ 1329 9438
+ 1329 9439
+ 1329 9440
+ 1329 9441
+ 249 9442
+ 249 9443
+ 249 9444
+ 249 9445
+ 17 9446
+ 17 9447
+ 17 9448
+ 17 9449
+ 726 9450
= 9451 1
+ 260 9432
+ 5 9453
+ 726 9449
+ 17 9455
= 9456 25
= 9455 1
+ 260 9431
+ 5 9459
+ 726 9448
+ 17 9461
= 9462 25
= 9461 1
+ 260 9430
+ 5 9465
+ 726 9447
+ 17 9467
= 9468 25
= 9467 1
+ 260 9429
+ 5 9471
+ 726 9446
+ 17 9473
= 9474 25
= 9473 1
+ 260 9428
+ 250 9477
+ 726 9445
+ 249 9479
= 9480 971
= 9479 1
+ 260 9427
+ 250 9483
+ 726 9444
+ 249 9485
= 9486 971
= 9485 1
+ 260 9426
+ 250 9489
+ 726 9443
+ 249 9491
= 9492 971
= 9491 1
+ 260 9425
+ 250 9495
+ 726 9442
+ 249 9497
= 9498 971
= 9497 1
+ 260 9424
+ 5286 9501
+ 726 9441
+ 1329 9503
= 9504 5314
= 9503 1
+ 260 9423
+ 5286 9507
+ 726 9440
+ 1329 9509
= 9510 5314
= 9509 1
+ 260 9422
+ 5286 9513
+ 726 9439
+ 1329 9515
= 9516 5314
= 9515 1
+ 260 9421
+ 5286 9519
+ 726 9438
+ 1329 9521
= 9522 5314
= 9521 1
+ 260 9420
+ 5286 9525
+ 726 9437
+ 1329 9527
= 9528 5314
= 9527 1
+ 260 9419
+ 5286 9531
+ 726 9436
+ 1329 9533
= 9534 5314
= 9533 1
+ 260 9418
+ 5286 9537
+ 726 9435
+ 1329 9539
= 9540 5314
+ 726 5314
+ 1329 2101
= 9542 9543
+ 1796 8
+ 5 3976
= 9545 9546
all 9547
spec 34 260 1986
spec 9548 5286 9549
spec 9544 8514 9550
refl 9538
law 9552
subst 9541 9537 9212 9551 9553
spec 9544 9418 9550
subst 9536 9538 9213 9554 9555
refl 9532
law 9557
subst 9535 9531 9213 9556 9558
spec 9544 9419 9550
subst 9530 9532 9214 9559 9560
refl 9526
law 9562
subst 9529 9525 9214 9561 9563
spec 9544 9420 9550
subst 9524 9526 9215 9564 9565
refl 9520
law 9567
subst 9523 9519 9215 9566 9568
spec 9544 9421 9550
subst 9518 9520 9216 9569 9570
refl 9514
law 9572
subst 9517 9513 9216 9571 9573
spec 9544 9422 9550
subst 9512 9514 9217 9574 9575
refl 9508
law 9577
subst 9511 9507 9217 9576 9578
spec 9544 9423 9550
subst 9506 9508 9218 9579 9580
refl 9502
law 9582
subst 9505 9501 9218 9581 9583
spec 9544 9424 9550
subst 9500 9502 9219 9584 9585
refl 9496
law 9587
subst 9499 9495 9219 9586 9588
+ 726 971
+ 249 2101
= 9590 9591
spec 9548 250 9549
spec 9592 9425 9593
subst 9494 9496 9220 9589 9594
refl 9490
law 9596
subst 9493 9489 9220 9595 9597
spec 9592 9426 9593
subst 9488 9490 9221 9598 9599
refl 9484
law 9601
subst 9487 9483 9221 9600 9602
spec 9592 9427 9593
subst 9482 9484 9222 9603 9604
refl 9478
law 9606
subst 9481 9477 9222 9605 9607
spec 9592 9428 9593
subst 9476 9478 9223 9608 9609
refl 9472
law 9611
subst 9475 9471 9223 9610 9612
+ 726 25
+ 17 2101
= 9614 9615
spec 9548 5 9549
spec 9616 9429 9617
subst 9470 9472 9224 9613 9618
refl 9466
law 9620
subst 9469 9465 9224 9619 9621
spec 9616 9430 9617
subst 9464 9466 9225 9622 9623
refl 9460
law 9625
subst 9463 9459 9225 9624 9626
spec 9616 9431 9617
subst 9458 9460 9226 9627 9628
refl 9454
law 9630
subst 9457 9453 9226 9629 9631
spec 9616 9432 9617
subst 9452 9454 9227 9632 9633
+ 8514 8553
+ 260 9635
+ 8555 8573
+ 726 9637
= 9638 2101
= 9637 1
+ 5286 8513
+ 5286 9641
+ 5286 9642
+ 5286 9643
+ 5286 9644
+ 5286 9645
+ 5286 9646
+ 5286 9647
+ 250 9648
+ 250 9649
+ 250 9650
+ 250 9651
+ 5 9652
+ 5 9653
+ 5 9654
+ 5 9655
+ 260 9656
+ 1329 3969
+ 1329 9658
+ 1329 9659
+ 1329 9660
+ 1329 9661
+ 1329 9662
+ 1329 9663
+ 1329 9664
+ 249 9665
+ 249 9666
+ 249 9667
+ 249 9668
+ 17 9669
+ 17 9670
+ 17 9671
+ 17 9672
+ 726 9673
= 9674 1
+ 260 9655
+ 5 9676
+ 726 9672
+ 17 9678
= 9679 25
= 9678 1
+ 260 9654
+ 5 9682
+ 726 9671
+ 17 9684
= 9685 25
= 9684 1
+ 260 9653
+ 5 9688
+ 726 9670
+ 17 9690
= 9691 25
= 9690 1
+ 260 9652
+ 5 9694
+ 726 9669
+ 17 9696
= 9697 25
= 9696 1
+ 260 9651
+ 250 9700
+ 726 9668
+ 249 9702
= 9703 971
= 9702 1
+ 260 9650
+ 250 9706
+ 726 9667
+ 249 9708
= 9709 971
= 9708 1
+ 260 9649
+ 250 9712
+ 726 9666
+ 249 9714
= 9715 971
= 9714 1
+ 260 9648
+ 250 9718
+ 726 9665
+ 249 9720
= 9721 971
= 9720 1
+ 260 9647
+ 5286 9724
+ 726 9664
+ 1329 9726
= 9727 5314
= 9726 1
+ 260 9646
+ 5286 9730
+ 726 9663
+ 1329 9732
= 9733 5314
= 9732 1
+ 260 9645
+ 5286 9736
+ 726 9662
+ 1329 9738
= 9739 5314
= 9738 1
+ 260 9644
+ 5286 9742
+ 726 9661
+ 1329 9744
= 9745 5314
= 9744 1
+ 260 9643
+ 5286 9748
+ 726 9660
+ 1329 9750
= 9751 5314
= 9750 1
+ 260 9642
+ 5286 9754
+ 726 9659
+ 1329 9756
= 9757 5314
= 9756 1
+ 260 9641
+ 5286 9760
+ 726 9658
+ 1329 9762
= 9763 5314
spec 9544 8513 9550
refl 9761
law 9766
subst 9764 9760 9418 9765 9767
spec 9544 9641 9550
subst 9759 9761 9419 9768 9769
refl 9755
law 9771
subst 9758 9754 9419 9770 9772
spec 9544 9642 9550
subst 9753 9755 9420 9773 9774
refl 9749
law 9776
subst 9752 9748 9420 9775 9777
spec 9544 9643 9550
subst 9747 9749 9421 9778 9779
refl 9743
law 9781
subst 9746 9742 9421 9780 9782
spec 9544 9644 9550
subst 9741 9743 9422 9783 9784
refl 9737
law 9786
subst 9740 9736 9422 9785 9787
spec 9544 9645 9550
subst 9735 9737 9423 9788 9789
refl 9731
law 9791
subst 9734 9730 9423 9790 9792
spec 9544 9646 9550
subst 9729 9731 9424 9793 9794
refl 9725
law 9796
subst 9728 9724 9424 9795 9797
spec 9544 9647 9550
subst 9723 9725 9425 9798 9799
refl 9719
law 9801
subst 9722 9718 9425 9800 9802
spec 9592 9648 9593
subst 9717 9719 9426 9803 9804
refl 9713
law 9806
subst 9716 9712 9426 9805 9807
spec 9592 9649 9593
subst 9711 9713 9427 9808 9809
refl 9707
law 9811
subst 9710 9706 9427 9810 9812
spec 9592 9650 9593
subst 9705 9707 9428 9813 9814
refl 9701
law 9816
subst 9704 9700 9428 9815 9817
spec 9592 9651 9593
subst 9699 9701 9429 9818 9819
refl 9695
law 9821
subst 9698 9694 9429 9820 9822
spec 9616 9652 9617
subst 9693 9695 9430 9823 9824
refl 9689
law 9826
subst 9692 9688 9430 9825 9827
spec 9616 9653 9617
subst 9687 9689 9431 9828 9829
refl 9683
law 9831
subst 9686 9682 9431 9830 9832
spec 9616 9654 9617
subst 9681 9683 9432 9833 9834
refl 9677
law 9836
subst 9680 9676 9432 9835 9837
spec 9616 9655 9617
subst 9675 9677 9433 9838 9839
+ 8513 8553
+ 260 9841
+ 3969 8573
+ 726 9843
= 9844 2101
= 9843 1
+ 5286 260
+ 5286 9847
+ 5286 9848
+ 5286 9849
+ 5286 9850
+ 5286 9851
+ 5286 9852
+ 5286 9853
+ 250 9854
+ 250 9855
+ 250 9856
+ 250 9857
+ 5 9858
+ 5 9859
+ 5 9860
+ 5 9861
+ 260 9862
+ 1329 726
+ 1329 9864
+ 1329 9865
+ 1329 9866
+ 1329 9867
+ 1329 9868
+ 1329 9869
+ 1329 9870
+ 249 9871
+ 249 9872
+ 249 9873
+ 249 9874
+ 17 9875
+ 17 9876
+ 17 9877
+ 17 9878
+ 726 9879
= 9880 1
+ 260 9861
+ 5 9882
+ 726 9878
+ 17 9884
= 9885 25
= 9884 1
+ 260 9860
+ 5 9888
+ 726 9877
+ 17 9890
= 9891 25
= 9890 1
+ 260 9859
+ 5 9894
+ 726 9876
+ 17 9896
= 9897 25
= 9896 1
+ 260 9858
+ 5 9900
+ 726 9875
+ 17 9902
= 9903 25
= 9902 1
+ 260 9857
+ 250 9906
+ 726 9874
+ 249 9908
= 9909 971
= 9908 1
+ 260 9856
+ 250 9912
+ 726 9873
+ 249 9914
= 9915 971
= 9914 1
+ 260 9855
+ 250 9918
+ 726 9872
+ 249 9920
= 9921 971
= 9920 1
+ 260 9854
+ 250 9924
+ 726 9871
+ 249 9926
= 9927 971
= 9926 1
+ 260 9853
+ 5286 9930
+ 726 9870
+ 1329 9932
= 9933 5314
= 9932 1
+ 260 9852
+ 5286 9936
+ 726 9869
+ 1329 9938
= 9939 5314
= 9938 1
+ 260 9851
+ 5286 9942
+ 726 9868
+ 1329 9944
= 9945 5314
= 9944 1
+ 260 9850
+ 5286 9948
+ 726 9867
+ 1329 9950
= 9951 5314
= 9950 1
+ 260 9849
+ 5286 9954
+ 726 9866
+ 1329 9956
= 9957 5314
= 9956 1
+ 260 9848
+ 5286 9960
+ 726 9865
+ 1329 9962
= 9963 5314
= 9962 1
+ 260 9847
+ 5286 9966
+ 726 9864
+ 1329 9968
= 9969 5314
spec 9544 260 9550
refl 9967
law 9972
subst 9970 9966 9641 9971 9973
spec 9544 9847 9550
subst 9965 9967 9642 9974 9975
refl 9961
law 9977
subst 9964 9960 9642 9976 9978
spec 9544 9848 9550
subst 9959 9961 9643 9979 9980
refl 9955
law 9982
subst 9958 9954 9643 9981 9983
spec 9544 9849 9550
subst 9953 9955 9644 9984 9985
refl 9949
law 9987
subst 9952 9948 9644 9986 9988
spec 9544 9850 9550
subst 9947 9949 9645 9989 9990
refl 9943
law 9992
subst 9946 9942 9645 9991 9993
spec 9544 9851 9550
subst 9941 9943 9646 9994 9995
refl 9937
law 9997
subst 9940 9936 9646 9996 9998
spec 9544 9852 9550
subst 9935 9937 9647 9999 10000
refl 9931
law 10002
subst 9934 9930 9647 10001 10003
spec 9544 9853 9550
subst 9929 9931 9648 10004 10005
refl 9925
law 10007
subst 9928 9924 9648 10006 10008
spec 9592 9854 9593
subst 9923 9925 9649 10009 10010
refl 9919
law 10012
subst 9922 9918 9649 10011 10013
spec 9592 9855 9593
subst 9917 9919 9650 10014 10015
refl 9913
law 10017
subst 9916 9912 9650 10016 10018
spec 9592 9856 9593
subst 9911 9913 9651 10019 10020
refl 9907
law 10022
subst 9910 9906 9651 10021 10023
spec 9592 9857 9593
subst 9905 9907 9652 10024 10025
refl 9901
law 10027
subst 9904 9900 9652 10026 10028
spec 9616 9858 9617
subst 9899 9901 9653 10029 10030
refl 9895
law 10032
subst 9898 9894 9653 10031 10033
spec 9616 9859 9617
subst 9893 9895 9654 10034 10035
refl 9889
law 10037
subst 9892 9888 9654 10036 10038
spec 9616 9860 9617
subst 9887 9889 9655 10039 10040
refl 9883
law 10042
subst 9886 9882 9655 10041 10043
spec 9616 9861 9617
subst 9881 9883 9656 10044 10045
+ 260 8553
+ 260 10047
+ 726 8573
+ 726 10049
= 10050 2101
= 10049 1
+ 260 8552
+ 5 10053
+ 726 8572
+ 17 10055
= 10056 25
= 10055 1
+ 260 8551
+ 5 10059
+ 726 8571
+ 17 10061
= 10062 25
= 10061 1
+ 260 8550
+ 5 10065
+ 726 8570
+ 17 10067
= 10068 25
= 10067 1
+ 260 8549
+ 5 10071
+ 726 8569
+ 17 10073
= 10074 25
= 10073 1
+ 260 8548
+ 250 10077
+ 726 8568
+ 249 10079
= 10080 971
= 10079 1
+ 260 8547
+ 250 10083
+ 726 8567
+ 249 10085
= 10086 971
= 10085 1
+ 260 8546
+ 250 10089
+ 726 8566
+ 249 10091
= 10092 971
= 10091 1
+ 260 8545
+ 250 10095
+ 726 8565
+ 249 10097
= 10098 971
= 10097 1
+ 260 8544
+ 5286 10101
+ 726 8564
+ 1329 10103
= 10104 5314
= 10103 1
+ 260 8543
+ 5286 10107
+ 726 8563
+ 1329 10109
= 10110 5314
= 10109 1
+ 260 8542
+ 5286 10113
+ 726 8562
+ 1329 10115
= 10116 5314
= 10115 1
+ 260 7608
+ 5286 10119
+ 726 7631
+ 1329 10121
= 10122 5314
= 10121 1
+ 260 7607
+ 5286 10125
+ 726 7630
+ 1329 10127
= 10128 5314
= 10127 1
+ 260 7606
+ 5286 10131
+ 726 7629
+ 1329 10133
= 10134 5314
= 10133 1
+ 260 5286
+ 5286 10137
+ 726 1329
+ 1329 10139
= 10140 5314
+ 1 726
= 2101 10142
spec 15 260 1986
spec 10143 5286 10144
refl 10138
law 10146
subst 10141 10137 9847 10145 10147
spec 9544 5286 9550
subst 10136 10138 9848 10148 10149
refl 10132
law 10151
subst 10135 10131 9848 10150 10152
spec 9544 7606 9550
subst 10130 10132 9849 10153 10154
refl 10126
law 10156
subst 10129 10125 9849 10155 10157
spec 9544 7607 9550
subst 10124 10126 9850 10158 10159
refl 10120
law 10161
subst 10123 10119 9850 10160 10162
spec 9544 7608 9550
subst 10118 10120 9851 10163 10164
refl 10114
law 10166
subst 10117 10113 9851 10165 10167
spec 9544 8542 9550
subst 10112 10114 9852 10168 10169
refl 10108
law 10171
subst 10111 10107 9852 10170 10172
spec 9544 8543 9550
subst 10106 10108 9853 10173 10174
refl 10102
law 10176
subst 10105 10101 9853 10175 10177
spec 9544 8544 9550
subst 10100 10102 9854 10178 10179
refl 10096
law 10181
subst 10099 10095 9854 10180 10182
spec 9592 8545 9593
subst 10094 10096 9855 10183 10184
refl 10090
law 10186
subst 10093 10089 9855 10185 10187
spec 9592 8546 9593
subst 10088 10090 9856 10188 10189
refl 10084
law 10191
subst 10087 10083 9856 10190 10192
spec 9592 8547 9593
subst 10082 10084 9857 10193 10194
refl 10078
law 10196
subst 10081 10077 9857 10195 10197
spec 9592 8548 9593
subst 10076 10078 9858 10198 10199
refl 10072
law 10201
subst 10075 10071 9858 10200 10202
spec 9616 8549 9617
subst 10070 10072 9859 10203 10204
refl 10066
law 10206
subst 10069 10065 9859 10205 10207
spec 9616 8550 9617
subst 10064 10066 9860 10208 10209
refl 10060
law 10211
subst 10063 10059 9860 10210 10212
spec 9616 8551 9617
subst 10058 10060 9861 10213 10214
refl 10054
law 10216
subst 10057 10053 9861 10215 10217
spec 9616 8552 9617
subst 10052 10054 9862 10218 10219
refl 10048
law 10221
subst 10051 10047 9862 10220 10222
+ 3969 1
+ 726 2101
= 10224 10225
+ 1796 5
+ 10227 1
= 10228 9545
all 10229
spec 23 260 1986
spec 10230 260 10231
spec 10226 8553 10232
subst 9846 10048 9863 10223 10233
subst 9846 9863 9656 10046 10234
refl 9842
law 10236
subst 9845 9841 9656 10235 10237
+ 8555 1
+ 726 10224
= 10239 10240
spec 10230 8513 10231
spec 10241 8553 10242
subst 9640 9842 9657 10238 10243
subst 9640 9657 9433 9840 10244
refl 9636
law 10246
subst 9639 9635 9433 10245 10247
+ 8556 1
+ 726 10239
= 10249 10250
spec 10230 8514 10231
spec 10251 8553 10252
subst 9417 9636 9434 10248 10253
subst 9417 9434 9227 9634 10254
refl 9413
law 10256
subst 9416 9412 9227 10255 10257
+ 8557 1
+ 142 10249
= 10259 10260
spec 2897 8515 2898
spec 10261 8553 10262
subst 9211 9413 9228 10258 10263
subst 9211 9228 9021 9411 10264
refl 9207
law 10266
subst 9210 9206 9021 10265 10267
+ 8558 1
+ 142 10259
= 10269 10270
spec 2897 8516 2898
spec 10271 8553 10272
subst 9005 9207 9022 10268 10273
subst 9005 9022 8815 9205 10274
refl 9001
law 10276
subst 9004 9000 8815 10275 10277
+ 8559 1
+ 142 10269
= 10279 10280
spec 2897 8517 2898
spec 10281 8553 10282
subst 8799 9001 8816 10278 10283
subst 8799 8816 8597 8999 10284
refl 8795
law 10286
subst 8798 8794 8597 10285 10287
+ 8560 1
+ 142 10279
= 10289 10290
spec 2897 8518 2898
spec 10291 8553 10292
subst 8581 8795 8598 10288 10293
subst 8581 8598 8535 8793 10294
refl 8577
law 10296
subst 8580 8576 8535 10295 10297
+ 8561 1
+ 51 10289
= 10299 10300
spec 2408 8519 2409
spec 10301 8553 10302
subst 8575 8577 8536 10298 10303
+ 8541 8486
+ 8561 8491
= 10306 10299
= 8491 1
+ 250 7606
+ 5 10309
* 2324 10310
+ 249 7629
+ 17 10312
* 2324 10313
= 10314 1
+ 250 8543
+ 250 10316
+ 250 10317
+ 5 10318
+ 5 10319
+ 5 10320
+ 10310 10321
+ 249 8563
+ 249 10323
+ 249 10324
+ 17 10325
+ 17 10326
+ 17 10327
+ 10313 10328
= 10329 1
+ 10309 10321
+ 5 10331
+ 10312 10328
+ 17 10333
= 10334 25
= 10333 1
+ 5 8548
+ 5 10337
+ 5 10338
+ 250 10339
+ 17 8568
+ 17 10341
+ 17 10342
+ 249 10343
= 10344 1
+ 250 10338
+ 5 10346
+ 249 10342
+ 17 10348
= 10349 25
= 10348 1
+ 250 10337
+ 5 10352
+ 249 10341
+ 17 10354
= 10355 25
+ 249 25
+ 17 971
= 10357 10358
spec 5905 5 5906
spec 10359 8548 10360
refl 10353
law 10362
subst 10356 10352 8550 10361 10363
spec 10359 10337 10360
subst 10351 10353 8551 10364 10365
refl 10347
law 10367
subst 10350 10346 8551 10366 10368
spec 10359 10338 10360
subst 10345 10347 8552 10369 10370
+ 7606 10321
+ 250 10372
+ 7629 10328
+ 249 10374
= 10375 971
= 10374 1
+ 250 8544
+ 250 10378
+ 250 10379
+ 5 10380
+ 5 10381
+ 5 10382
+ 5286 10383
+ 249 8564
+ 249 10385
+ 249 10386
+ 17 10387
+ 17 10388
+ 17 10389
+ 1329 10390
= 10391 1
+ 5286 10382
+ 5 10393
+ 1329 10389
+ 17 10395
= 10396 25
= 10395 1
+ 5286 10381
+ 5 10399
+ 1329 10388
+ 17 10401
= 10402 25
= 10401 1
+ 5286 10380
+ 5 10405
+ 1329 10387
+ 17 10407
= 10408 25
= 10407 1
+ 5286 10379
+ 250 10411
+ 1329 10386
+ 249 10413
= 10414 971
= 10413 1
+ 5286 10378
+ 250 10417
+ 1329 10385
+ 249 10419
= 10420 971
+ 1329 971
+ 249 5314
= 10422 10423
spec 5330 250 5331
spec 10424 8544 10425
refl 10418
law 10427
subst 10421 10417 8546 10426 10428
spec 10424 10378 10425
subst 10416 10418 8547 10429 10430
refl 10412
law 10432
subst 10415 10411 8547 10431 10433
spec 10424 10379 10425
subst 10410 10412 8548 10434 10435
refl 10406
law 10437
subst 10409 10405 8548 10436 10438
spec 8164 10380 8165
subst 10404 10406 10337 10439 10440
refl 10400
law 10442
subst 10403 10399 10337 10441 10443
spec 8164 10381 8165
subst 10398 10400 10338 10444 10445
refl 10394
law 10447
subst 10397 10393 10338 10446 10448
spec 8164 10382 8165
subst 10392 10394 10339 10449 10450
+ 5286 10321
+ 5286 10452
+ 1329 10328
+ 1329 10454
= 10455 5314
= 10454 1
+ 5286 10320
+ 5 10458
+ 1329 10327
+ 17 10460
= 10461 25
= 10460 1
+ 5286 10319
+ 5 10464
+ 1329 10326
+ 17 10466
= 10467 25
= 10466 1
+ 5286 10318
+ 5 10470
+ 1329 10325
+ 17 10472
= 10473 25
= 10472 1
+ 5286 10317
+ 250 10476
+ 1329 10324
+ 249 10478
= 10479 971
= 10478 1
+ 5286 10316
+ 250 10482
+ 1329 10323
+ 249 10484
= 10485 971
spec 10424 8543 10425
refl 10483
law 10488
subst 10486 10482 10378 10487 10489
spec 10424 10316 10425
subst 10481 10483 10379 10490 10491
refl 10477
law 10493
subst 10480 10476 10379 10492 10494
spec 10424 10317 10425
subst 10475 10477 10380 10495 10496
refl 10471
law 10498
subst 10474 10470 10380 10497 10499
spec 8164 10318 8165
subst 10469 10471 10381 10500 10501
refl 10465
law 10503
subst 10468 10464 10381 10502 10504
spec 8164 10319 8165
subst 10463 10465 10382 10505 10506
refl 10459
law 10508
subst 10462 10458 10382 10507 10509
spec 8164 10320 8165
subst 10457 10459 10383 10510 10511
refl 10453
law 10513
subst 10456 10452 10383 10512 10514
+ 7629 1
+ 1329 5314
= 10516 10517
+ 5325 5
+ 10519 1
= 10520 5326
all 10521
spec 23 5286 1986
spec 10522 5286 10523
spec 10518 10321 10524
subst 10377 10453 10384 10515 10525
subst 10377 10384 10339 10451 10526
refl 10373
law 10528
subst 10376 10372 10339 10527 10529
+ 10312 1
+ 249 10516
= 10531 10532
spec 5924 7606 5925
spec 10533 10321 10534
subst 10336 10373 10340 10530 10535
subst 10336 10340 8552 10371 10536
refl 10332
law 10538
subst 10335 10331 8552 10537 10539
+ 10313 1
+ 17 10531
= 10541 10542
spec 2482 10309 2483
spec 10543 10321 10544
subst 10330 10332 8553 10540 10545
* 51 10310
* 2323 10310
+ 10547 10548
* 51 10313
* 2323 10313
+ 10550 10551
= 10552 1
+ 10310 10548
+ 10313 10551
= 10555 10541
= 10551 1
+ 250 7608
+ 250 10558
+ 5 10559
+ 5 10560
+ 10310 10561
+ 249 7631
+ 249 10563
+ 17 10564
+ 17 10565
+ 10313 10566
= 10567 1
+ 10309 10561
+ 5 10569
+ 10312 10566
+ 17 10571
= 10572 25
= 10571 1
+ 5 10317
+ 5 10575
+ 250 10576
+ 17 10324
+ 17 10578
+ 249 10579
= 10580 1
+ 250 10575
+ 5 10582
+ 249 10578
+ 17 10584
= 10585 25
spec 10359 10317 10360
refl 10583
law 10588
subst 10586 10582 10319 10587 10589
spec 10359 10575 10360
subst 10581 10583 10320 10590 10591
+ 7606 10561
+ 250 10593
+ 7629 10566
+ 249 10595
= 10596 971
= 10595 1
+ 250 8542
+ 250 10599
+ 5 10600
+ 5 10601
+ 5286 10602
+ 249 8562
+ 249 10604
+ 17 10605
+ 17 10606
+ 1329 10607
= 10608 1
+ 5286 10601
+ 5 10610
+ 1329 10606
+ 17 10612
= 10613 25
= 10612 1
+ 5286 10600
+ 5 10616
+ 1329 10605
+ 17 10618
= 10619 25
= 10618 1
+ 5286 10599
+ 250 10622
+ 1329 10604
+ 249 10624
= 10625 971
spec 10424 8542 10425
refl 10623
law 10628
subst 10626 10622 10316 10627 10629
spec 10424 10599 10425
subst 10621 10623 10317 10630 10631
refl 10617
law 10633
subst 10620 10616 10317 10632 10634
spec 8164 10600 8165
subst 10615 10617 10575 10635 10636
refl 10611
law 10638
subst 10614 10610 10575 10637 10639
spec 8164 10601 8165
subst 10609 10611 10576 10640 10641
+ 5286 10561
+ 5286 10643
+ 1329 10566
+ 1329 10645
= 10646 5314
= 10645 1
+ 5286 10560
+ 5 10649
+ 1329 10565
+ 17 10651
= 10652 25
= 10651 1
+ 5286 10559
+ 5 10655
+ 1329 10564
+ 17 10657
= 10658 25
= 10657 1
+ 5286 10558
+ 250 10661
+ 1329 10563
+ 249 10663
= 10664 971
spec 10424 7608 10425
refl 10662
law 10667
subst 10665 10661 10599 10666 10668
spec 10424 10558 10425
subst 10660 10662 10600 10669 10670
refl 10656
law 10672
subst 10659 10655 10600 10671 10673
spec 8164 10559 8165
subst 10654 10656 10601 10674 10675
refl 10650
law 10677
subst 10653 10649 10601 10676 10678
spec 8164 10560 8165
subst 10648 10650 10602 10679 10680
refl 10644
law 10682
subst 10647 10643 10602 10681 10683
spec 10518 10561 10524
subst 10598 10644 10603 10684 10685
subst 10598 10603 10576 10642 10686
refl 10594
law 10688
subst 10597 10593 10576 10687 10689
spec 10533 10561 10534
subst 10574 10594 10577 10690 10691
subst 10574 10577 10320 10592 10692
refl 10570
law 10694
subst 10573 10569 10320 10693 10695
spec 10543 10561 10544
subst 10568 10570 10321 10696 10697
* 2175 10310
+ 10547 10699
* 2175 10313
+ 10550 10701
= 10702 1
+ 10310 10699
+ 10313 10701
= 10705 10541
= 10701 1
+ 10310 10310
+ 10313 10313
= 10709 1
+ 10309 10310
+ 5 10711
+ 10312 10313
+ 17 10713
= 10714 25
= 10713 1
+ 5 10558
+ 250 10717
spec 10359 10558 10360
+ 7606 10310
+ 250 10720
+ 7629 10313
+ 249 10722
= 10723 971
= 10722 1
+ 250 7607
+ 5 10726
+ 5286 10727
+ 249 7630
+ 17 10729
+ 1329 10730
= 10731 1
+ 5286 10726
+ 5 10733
+ 1329 10729
+ 17 10735
= 10736 25
spec 10424 7607 10425
refl 10734
law 10739
subst 10737 10733 10558 10738 10740
spec 8164 10726 8165
subst 10732 10734 10717 10741 10742
+ 5286 10310
+ 5286 10744
+ 1329 10313
+ 1329 10746
= 10747 5314
= 10746 1
+ 5286 10309
+ 5 10750
+ 1329 10312
+ 17 10752
= 10753 25
spec 10424 7606 10425
refl 10751
law 10756
subst 10754 10750 10726 10755 10757
spec 8164 10309 8165
subst 10749 10751 10727 10758 10759
refl 10745
law 10761
subst 10748 10744 10727 10760 10762
spec 10518 10310 10524
subst 10725 10745 10728 10763 10764
subst 10725 10728 10717 10743 10765
refl 10721
law 10767
subst 10724 10720 10717 10766 10768
spec 10533 10310 10534
subst 10716 10721 10718 10769 10770
subst 10716 10718 10560 10719 10771
refl 10712
law 10773
subst 10715 10711 10560 10772 10774
spec 10543 10310 10544
subst 10710 10712 10561 10775 10776
+ 10547 10547
+ 10550 10550
= 10779 1
+ 10310 10547
+ 10313 10550
= 10782 10541
= 10550 1
* 51 10309
+ 1446 10785
* 51 10312
+ 2330 10787
= 10788 1
+ 5 10785
+ 17 10787
= 10791 25
= 10787 1
* 51 7606
+ 6167 10794
* 51 7629
+ 6169 10796
= 10797 1
+ 250 10794
+ 249 10796
= 10800 971
= 10796 1
+ 8357 8357
+ 8360 8360
= 10804 1
+ 5286 8357
+ 1329 8360
= 10807 5314
refl 10806
law 10809
subst 10808 8357 5286 8366 10810
= 10804 8370
refl 10803
law 10813
subst 10812 8357 5286 8366 10814
subst 10805 10806 7606 10811 10815
* 51 5314
+ 8360 55
= 10817 10818
spec 6191 5286 6192
spec 10819 5286 10820
subst 10802 10803 7606 10816 10821
refl 10799
law 10823
subst 10801 10794 7606 10822 10824
+ 1 10796
= 10797 10826
refl 10795
law 10828
subst 10827 6167 250 6175 10829
subst 10798 10799 10309 10825 10830
* 51 971
+ 6169 55
= 10832 10833
spec 6191 250 6192
spec 10834 7606 10835
subst 10793 10795 10309 10831 10836
refl 10790
law 10838
subst 10792 10785 10309 10837 10839
+ 1 10787
= 10788 10841
refl 10786
law 10843
subst 10842 1446 5 2353 10844
subst 10789 10790 10310 10840 10845
spec 8394 10309 8395
subst 10784 10786 10310 10846 10847
refl 10781
law 10849
subst 10783 10547 10310 10848 10850
+ 1 10550
= 10779 10852
refl 10778
law 10854
subst 10853 10547 10310 10848 10855
subst 10780 10781 10708 10851 10856
spec 2298 10310 2305
subst 10707 10778 10708 10857 10858
subst 10707 10708 10561 10777 10859
refl 10704
law 10861
subst 10706 10699 10561 10860 10862
+ 1 10701
= 10702 10864
refl 10700
law 10866
subst 10865 10547 10310 10848 10867
subst 10703 10704 10562 10863 10868
spec 2376 10310 2377
subst 10557 10700 10562 10869 10870
subst 10557 10562 10321 10698 10871
refl 10554
law 10873
subst 10556 10548 10321 10872 10874
+ 1 10551
= 10552 10876
refl 10549
law 10878
subst 10877 10547 10310 10848 10879
subst 10553 10554 10322 10875 10880
spec 2391 10310 2392
subst 10315 10549 10322 10881 10882
subst 10315 10322 8553 10546 10883
* 2324 8485
* 2324 8490
= 10886 2389
= 8490 1
+ 5 2233
+ 51 10889
* 10890 5
+ 17 2889
+ 51 10892
* 10893 17
= 10894 1
* 10889 5
+ 1446 10896
* 10892 17
+ 2330 10898
= 10899 1
+ 5 10896
+ 17 10898
= 10902 25
= 10898 1
* 2233 5
+ 250 10905
* 2889 17
+ 249 10907
= 10908 971
= 10907 1
+ 163 163
+ 161 161
= 10912 1
+ 5286 163
+ 1329 161
= 10915 5314
refl 10914
law 10917
subst 10916 163 5286 5396 10918
= 10912 7987
refl 10911
law 10921
subst 10920 163 5286 5396 10922
subst 10913 10914 7606 10919 10923
* 2889 1
+ 558 558
= 10925 10926
spec 2972 127 2973
spec 10927 5 10928
subst 10910 10911 7606 10924 10929
refl 10906
law 10931
subst 10909 10905 7606 10930 10932
* 10892 1
+ 70 10925
= 10934 10935
spec 2539 2233 2540
spec 10936 5 10937
subst 10904 10906 10309 10933 10938
refl 10901
law 10940
subst 10903 10896 10309 10939 10941
+ 1 10898
= 10899 10943
refl 10897
law 10945
subst 10944 1446 5 2353 10946
subst 10900 10901 10310 10942 10947
* 10893 1
+ 55 10934
= 10949 10950
spec 2303 10889 2304
spec 10951 5 10952
subst 10895 10897 10310 10948 10953
= 8490 265
= 8489 1
+ 10889 51
+ 10892 51
= 10958 1
+ 51 2233
+ 5 10960
+ 17 275
+ 51 25
= 10962 10963
+ 5 128
= 2480 10965
all 10966
spec 34 5 1986
spec 10967 51 10968
spec 10964 2233 10969
+ 2233 51
+ 5 10971
+ 2889 51
+ 17 10973
= 10974 25
= 10973 1
+ 127 8015
+ 142 275
+ 51 143
= 10978 10979
spec 3204 51 3205
spec 10980 127 10981
+ 127 8022
+ 142 8024
= 10984 143
refl 10983
law 10986
subst 10985 8022 8015 8027 10987
spec 2892 51 2899
subst 10976 10983 10977 10988 10989
subst 10976 10977 10960 10982 10990
refl 10972
law 10992
subst 10975 10971 10960 10991 10993
+ 10892 1
+ 17 2890
= 10995 10996
spec 2482 2233 2483
spec 10997 51 10998
subst 10959 10972 10961 10994 10999
subst 10959 10961 10890 10970 11000
= 8489 8034
= 8488 1
+ 127 622
spec 8775 127 8776
= 8488 143
spec 3223 5 3224
refl 8483
law 11008
subst 11006 150 622 11007 11009
subst 11003 11004 10889 11005 11010
refl 8484
law 11012
subst 11002 8483 10889 11011 11013
subst 10956 10957 10890 11001 11014
refl 8485
law 11016
subst 10955 8484 10890 11015 11017
subst 10888 10891 10310 10954 11018
refl 10885
law 11020
subst 10887 8485 10310 11019 11021
* 1 8490
= 8491 11023
refl 8486
law 11025
subst 11024 367 2324 2466 11026
subst 10308 10885 10311 11022 11027
subst 10308 10311 8553 10884 11028
refl 10305
law 11030
subst 10307 8486 8553 11029 11031
+ 1 8491
= 8538 11033
= 8537 1
* 10960 10960
+ 51 2889
* 11037 11037
= 11038 1
+ 10960 8517
+ 11037 8558
= 11041 1
+ 2233 8517
+ 51 11043
+ 2889 8558
+ 51 11045
= 11046 275
spec 2892 8517 2899
refl 11044
law 11049
subst 11047 11043 8519 11048 11050
+ 11037 1
+ 51 2890
= 11052 11053
spec 2408 2233 2409
spec 11054 8517 11055
subst 11042 11044 8541 11051 11056
* 51 10960
* 2233 10960
+ 11058 11059
* 51 11037
* 2889 11037
+ 11061 11062
= 11063 1
+ 10960 11059
+ 11037 11062
= 11066 11052
= 11062 1
+ 127 8513
+ 11069 11069
+ 142 3969
+ 11071 11071
= 11072 1
+ 8513 11069
+ 127 11074
+ 3969 11071
+ 142 11076
= 11077 143
= 11076 1
+ 127 8514
+ 260 11080
+ 726 143
+ 142 2101
= 11082 11083
spec 9548 127 9549
spec 11084 8514 11085
+ 260 11069
+ 260 11087
+ 726 11071
+ 726 11089
= 11090 2101
spec 11084 8513 11085
refl 11088
law 11093
subst 11091 11087 11080 11092 11094
spec 10226 11069 10232
subst 11079 11088 11081 11095 11096
subst 11079 11081 8516 11086 11097
refl 11075
law 11099
subst 11078 11074 8516 11098 11100
+ 11071 1
+ 142 10224
= 11102 11103
spec 2897 8513 2898
spec 11104 11069 11105
subst 11073 11075 8517 11101 11106
* 127 10960
+ 11108 11108
* 142 11037
+ 11110 11110
= 11111 1
+ 11069 11108
+ 11071 11110
= 11114 11102
= 11110 1
* 127 2233
+ 2240 11117
* 142 2889
+ 2242 11119
= 11120 1
+ 127 11117
+ 142 11119
= 11123 143
* 142 143
+ 726 558
= 11125 11126
spec 2264 127 2265
spec 11127 127 11128
refl 11122
law 11130
subst 11124 11117 8513 11129 11131
+ 1 11119
= 11120 11133
refl 11118
law 11135
subst 11134 2240 127 2248 11136
subst 11121 11122 11069 11132 11137
spec 2260 2233 2266
subst 11116 11118 11069 11138 11139
refl 11113
law 11141
subst 11115 11108 11069 11140 11142
+ 1 11110
= 11111 11144
refl 11109
law 11146
subst 11145 11108 11069 11140 11147
subst 11112 11113 11070 11143 11148
spec 10927 10960 10928
subst 11068 11109 11070 11149 11150
subst 11068 11070 8517 11107 11151
refl 11065
law 11153
subst 11067 11059 8517 11152 11154
+ 1 11062
= 11063 11156
= 11061 1
* 51 2233
+ 861 11159
* 51 2889
+ 861 11161
= 11162 1
+ 51 11159
+ 51 11161
= 11165 275
= 11161 1
* 51 143
+ 2280 55
= 11168 11169
spec 6191 127 6192
spec 11170 127 11171
subst 11167 2279 2233 2295 11172
refl 11164
law 11174
subst 11166 11159 2233 11173 11175
+ 1 11161
= 11162 11177
spec 56 51 1986
refl 11160
law 11180
subst 11178 861 51 11179 11181
subst 11163 11164 10960 11176 11182
* 51 275
+ 861 55
= 11184 11185
spec 6191 51 6192
spec 11186 2233 11187
subst 11158 11160 10960 11183 11188
refl 11060
law 11190
subst 11157 11058 10960 11189 11191
subst 11064 11065 11040 11155 11192
* 11037 1
+ 55 10925
= 11194 11195
spec 2303 2233 2304
spec 11196 10960 11197
subst 11039 11060 11040 11193 11198
subst 11039 11040 8541 11057 11199
* 10960 8473
* 11037 8495
= 11202 11194
= 8495 1
= 8495 8034
subst 11205 2214 2233 2313 8498
subst 11204 10971 10960 10991 11206
refl 11201
law 11208
subst 11203 8473 10960 11207 11209
* 1 8495
= 8537 11211
refl 8474
law 11213
subst 11212 8473 10960 11207 11214
subst 11035 11201 11036 11210 11215
subst 11035 11036 8541 11200 11216
refl 8487
law 11218
subst 11034 8474 8541 11217 11219
subst 8540 10305 8554 11032 11220
subst 8540 8554 8536 10304 11221
subst 8539 8487 8536 11222 11219
+ 5 10889
+ 51 11224
* 11225 11225
+ 17 10892
+ 51 11227
* 11228 11228
= 11229 1
+ 11225 8813
+ 11228 8830
= 11232 1
+ 11224 8813
+ 51 11234
+ 11227 8830
+ 51 11236
= 11237 275
= 11236 1
+ 10889 8813
+ 5 11240
+ 10892 8830
+ 17 11242
= 11243 25
= 11242 1
+ 2233 8813
+ 5 11246
+ 2889 8830
+ 17 11248
= 11249 25
= 11248 1
+ 127 8841
+ 142 8843
= 11253 143
refl 11252
law 11255
subst 11254 8841 8595 8989 11256
spec 2892 8813 2899
subst 11251 11252 8623 11257 11258
subst 11251 8623 8533 8783 11259
refl 11247
law 11261
subst 11250 11246 8533 11260 11262
spec 10997 8813 10998
subst 11245 11247 8534 11263 11264
refl 11241
law 11266
subst 11244 11240 8534 11265 11267
+ 11227 1
+ 17 10995
= 11269 11270
spec 2482 10889 2483
spec 11271 8813 11272
subst 11239 11241 8535 11268 11273
refl 11235
law 11275
subst 11238 11234 8535 11274 11276
+ 11228 1
+ 51 11269
= 11278 11279
spec 2408 11224 2409
spec 11280 8813 11281
subst 11233 11235 8536 11277 11282
* 51 11225
* 11224 11225
+ 11284 11285
* 51 11228
* 11227 11228
+ 11287 11288
= 11289 1
+ 11225 11285
+ 11228 11288
= 11292 11278
= 11288 1
+ 250 10309
+ 5 11295
+ 250 8805
+ 250 11297
+ 5 11298
+ 11296 11299
+ 249 10312
+ 17 11301
+ 249 8822
+ 249 11303
+ 17 11304
+ 11302 11305
= 11306 1
+ 11295 11299
+ 5 11308
+ 11301 11305
+ 17 11310
= 11311 25
= 11310 1
+ 5 8810
+ 250 11314
spec 10359 8810 10360
+ 10309 11299
+ 250 11317
+ 10312 11305
+ 249 11319
= 11320 971
= 11319 1
+ 5 8809
+ 250 11323
spec 10359 8809 10360
+ 7606 11299
+ 250 11326
+ 7629 11305
+ 249 11328
= 11329 971
= 11328 1
+ 250 8806
+ 250 11332
+ 5 11333
+ 5286 11334
+ 249 8823
+ 249 11336
+ 17 11337
+ 1329 11338
= 11339 1
+ 5286 11333
+ 5 11341
+ 1329 11337
+ 17 11343
= 11344 25
= 11343 1
+ 5286 11332
+ 250 11347
+ 1329 11336
+ 249 11349
= 11350 971
spec 10424 8806 10425
refl 11348
law 11353
subst 11351 11347 8808 11352 11354
spec 10424 11332 10425
subst 11346 11348 8809 11355 11356
refl 11342
law 11358
subst 11345 11341 8809 11357 11359
spec 8164 11333 8165
subst 11340 11342 11323 11360 11361
+ 5286 11299
+ 5286 11363
+ 1329 11305
+ 1329 11365
= 11366 5314
= 11365 1
+ 5286 11298
+ 5 11369
+ 1329 11304
+ 17 11371
= 11372 25
= 11371 1
+ 5286 11297
+ 250 11375
+ 1329 11303
+ 249 11377
= 11378 971
spec 10424 8805 10425
refl 11376
law 11381
subst 11379 11375 11332 11380 11382
spec 10424 11297 10425
subst 11374 11376 11333 11383 11384
refl 11370
law 11386
subst 11373 11369 11333 11385 11387
spec 8164 11298 8165
subst 11368 11370 11334 11388 11389
refl 11364
law 11391
subst 11367 11363 11334 11390 11392
spec 10518 11299 10524
subst 11331 11364 11335 11393 11394
subst 11331 11335 11323 11362 11395
refl 11327
law 11397
subst 11330 11326 11323 11396 11398
spec 10533 11299 10534
subst 11322 11327 11324 11399 11400
subst 11322 11324 11314 11325 11401
refl 11318
law 11403
subst 11321 11317 11314 11402 11404
+ 11301 1
+ 249 10531
= 11406 11407
spec 5924 10309 5925
spec 11408 11299 11409
subst 11313 11318 11315 11405 11410
subst 11313 11315 8812 11316 11411
refl 11309
law 11413
subst 11312 11308 8812 11412 11414
+ 11302 1
+ 17 11406
= 11416 11417
spec 2482 11295 2483
spec 11418 11299 11419
subst 11307 11309 8813 11415 11420
* 5 11225
* 10889 11225
+ 11422 11423
* 17 11228
* 10892 11228
+ 11425 11426
= 11427 1
+ 11296 11423
+ 11302 11426
= 11430 11416
= 11426 1
+ 11296 8803
+ 11302 8820
= 11434 1
+ 11295 8803
+ 5 11436
+ 11301 8820
+ 17 11438
= 11439 25
= 11438 1
+ 10309 8803
+ 250 11442
+ 10312 8820
+ 249 11444
= 11445 971
= 11444 1
+ 7606 8803
+ 250 11448
+ 7629 8820
+ 249 11450
= 11451 971
spec 10518 8803 10524
refl 11449
law 11454
subst 11452 11448 8805 11453 11455
spec 10533 8803 10534
subst 11447 11449 11297 11456 11457
refl 11443
law 11459
subst 11446 11442 11297 11458 11460
spec 11408 8803 11409
subst 11441 11443 11298 11461 11462
refl 11437
law 11464
subst 11440 11436 11298 11463 11465
spec 11418 8803 11419
subst 11435 11437 11299 11466 11467
* 2233 11225
+ 11422 11469
* 2889 11228
+ 11425 11471
= 11472 1
+ 11296 11469
+ 11302 11471
= 11475 11416
= 11471 1
+ 5286 11069
+ 5286 11478
+ 11479 11479
+ 1329 11071
+ 1329 11481
+ 11482 11482
= 11483 1
+ 11478 11479
+ 5286 11485
+ 11481 11482
+ 1329 11487
= 11488 5314
= 11487 1
+ 11069 11479
+ 5286 11491
+ 11071 11482
+ 1329 11493
= 11494 5314
= 11493 1
+ 8513 11479
+ 127 11497
+ 3969 11482
+ 142 11499
= 11500 143
= 11499 1
+ 5286 11080
+ 5286 11503
+ 260 11504
+ 142 8555
+ 1329 11506
+ 1329 11507
+ 726 11508
= 11509 1
+ 260 11503
+ 5286 11511
+ 726 11507
+ 1329 11513
= 11514 5314
= 11513 1
+ 5286 11081
+ 726 11506
+ 1329 11518
= 11519 5314
refl 11517
law 11521
subst 11520 11081 8516 11086 11522
spec 9544 11080 9550
subst 11516 11517 9006 11523 11524
refl 11512
law 11526
subst 11515 11511 9006 11525 11527
spec 9544 11503 9550
subst 11510 11512 9007 11528 11529
+ 260 11479
+ 260 11531
+ 726 11482
+ 726 11533
= 11534 2101
= 11533 1
+ 260 11478
+ 5286 11537
+ 726 11481
+ 1329 11539
= 11540 5314
= 11539 1
+ 5286 11087
+ 1329 11089
= 11544 5314
refl 11543
law 11546
subst 11545 11087 11080 11092 11547
spec 9544 11069 9550
subst 11542 11543 11503 11548 11549
refl 11538
law 11551
subst 11541 11537 11503 11550 11552
spec 9544 11478 9550
subst 11536 11538 11504 11553 11554
refl 11532
law 11556
subst 11535 11531 11504 11555 11557
spec 10226 11479 10232
subst 11502 11532 11505 11558 11559
subst 11502 11505 9007 11530 11560
refl 11498
law 11562
subst 11501 11497 9007 11561 11563
spec 11104 11479 11105
subst 11496 11498 9119 11564 11565
subst 11496 9119 8801 9135 11566
refl 11492
law 11568
subst 11495 11491 8801 11567 11569
+ 11481 1
+ 1329 11102
= 11571 11572
spec 10522 11069 10523
spec 11573 11479 11574
subst 11490 11492 8802 11570 11575
refl 11486
law 11577
subst 11489 11485 8802 11576 11578
+ 11482 1
+ 1329 11571
= 11580 11581
spec 10522 11478 10523
spec 11582 11479 11583
subst 11484 11486 8803 11579 11584
* 127 11225
+ 11586 11586
* 142 11228
+ 11588 11588
= 11589 1
+ 11479 11586
+ 11482 11588
= 11592 11580
= 11588 1
+ 127 9642
+ 142 9659
= 11596 1
+ 127 9641
+ 5286 11598
+ 142 9658
+ 1329 11600
= 11601 5314
spec 8708 8513 8709
refl 11599
law 11604
subst 11602 11598 11478 11603 11605
spec 8708 9641 8709
subst 11597 11599 11479 11606 11607
* 127 11224
+ 2240 11609
* 142 11227
+ 2242 11611
= 11612 1
+ 127 11609
+ 142 11611
= 11615 143
= 11611 1
* 127 10889
+ 163 11618
* 142 10892
+ 161 11620
= 11621 1
+ 5286 11618
+ 1329 11620
= 11624 5314
= 11620 1
+ 163 11117
+ 161 11119
= 11628 1
+ 5286 11117
+ 1329 11119
= 11631 5314
refl 11630
law 11633
subst 11632 11117 8513 11129 11634
= 11628 11133
refl 11627
law 11637
subst 11636 163 5286 5396 11638
subst 11629 11630 9641 11635 11639
* 142 25
+ 161 558
= 11641 11642
spec 2264 5 2265
spec 11643 2233 11644
subst 11626 11627 9641 11640 11645
refl 11623
law 11647
subst 11625 11618 9641 11646 11648
+ 1 11620
= 11621 11650
refl 11619
law 11652
subst 11651 163 5286 5396 11653
subst 11622 11623 9642 11649 11654
spec 11643 10889 11644
subst 11617 11619 9642 11655 11656
refl 11614
law 11658
subst 11616 11609 9642 11657 11659
+ 1 11611
= 11612 11661
refl 11610
law 11663
subst 11662 2240 127 2248 11664
subst 11613 11614 11595 11660 11665
spec 2260 11224 2266
subst 11594 11610 11595 11666 11667
subst 11594 11595 11479 11608 11668
refl 11591
law 11670
subst 11593 11586 11479 11669 11671
+ 1 11588
= 11589 11673
refl 11587
law 11675
subst 11674 11586 11479 11669 11676
subst 11590 11591 11480 11672 11677
spec 10927 11225 10928
subst 11477 11587 11480 11678 11679
subst 11477 11480 8803 11585 11680
refl 11474
law 11682
subst 11476 11469 8803 11681 11683
+ 1 11471
= 11472 11685
= 11425 1
* 5 11224
+ 2495 11688
* 17 11227
+ 2497 11690
= 11691 1
+ 5 11688
+ 17 11690
= 11694 25
= 11690 1
* 5 10889
+ 250 11697
* 17 10892
+ 249 11699
= 11700 971
= 11699 1
* 5 2233
+ 250 11703
* 17 2889
+ 249 11705
= 11706 971
* 17 143
+ 1329 70
= 11708 11709
spec 2519 127 2520
spec 11710 127 11711
refl 11704
law 11713
subst 11707 11703 7606 11712 11714
spec 5958 2233 5959
subst 11702 11704 10309 11715 11716
refl 11698
law 11718
subst 11701 11697 10309 11717 11719
spec 5958 10889 5959
subst 11696 11698 11295 11720 11721
refl 11693
law 11723
subst 11695 11688 11295 11722 11724
+ 1 11690
= 11691 11726
refl 11689
law 11728
subst 11727 2495 5 2503 11729
subst 11692 11693 11296 11725 11730
spec 2515 11224 2521
subst 11687 11689 11296 11731 11732
refl 11470
law 11734
subst 11686 11422 11296 11733 11735
subst 11473 11474 11433 11684 11736
spec 10936 11225 10937
subst 11432 11470 11433 11737 11738
subst 11432 11433 11299 11468 11739
refl 11429
law 11741
subst 11431 11423 11299 11740 11742
+ 1 11426
= 11427 11744
refl 11424
law 11746
subst 11745 11422 11296 11733 11747
subst 11428 11429 11300 11743 11748
* 11227 1
+ 70 10934
= 11750 11751
spec 2539 10889 2540
spec 11752 11225 11753
subst 11294 11424 11300 11749 11754
subst 11294 11300 8813 11421 11755
refl 11291
law 11757
subst 11293 11285 8813 11756 11758
+ 1 11288
= 11289 11760
= 11287 1
* 51 11224
+ 861 11763
* 51 11227
+ 861 11765
= 11766 1
+ 51 11763
+ 51 11765
= 11769 275
= 11765 1
* 51 10889
+ 1446 11772
* 51 10892
+ 2330 11774
= 11775 1
+ 5 11772
+ 17 11774
= 11778 25
= 11774 1
+ 1446 11159
+ 2330 11161
= 11782 1
+ 5 11159
+ 17 11161
= 11785 25
refl 11784
law 11787
subst 11786 11159 2233 11173 11788
= 11782 11177
refl 11781
law 11791
subst 11790 1446 5 2353 11792
subst 11783 11784 10889 11789 11793
spec 8394 2233 8395
subst 11780 11781 10889 11794 11795
refl 11777
law 11797
subst 11779 11772 10889 11796 11798
+ 1 11774
= 11775 11800
refl 11773
law 11802
subst 11801 1446 5 2353 11803
subst 11776 11777 11224 11799 11804
spec 8394 10889 8395
subst 11771 11773 11224 11805 11806
refl 11768
law 11808
subst 11770 11763 11224 11807 11809
+ 1 11765
= 11766 11811
refl 11764
law 11813
subst 11812 861 51 11179 11814
subst 11767 11768 11225 11810 11815
spec 11186 11224 11187
subst 11762 11764 11225 11816 11817
refl 11286
law 11819
subst 11761 11284 11225 11818 11820
subst 11290 11291 11231 11759 11821
* 11228 1
+ 55 11750
= 11823 11824
spec 2303 11224 2304
spec 11825 11225 11826
subst 11230 11286 11231 11822 11827
subst 11230 11231 8536 11283 11828
* 11225 8477
* 11228 8480
= 11831 11823
= 8480 1
+ 11224 51
+ 11227 51
= 11835 1
+ 5 10890
spec 10964 10889 10969
+ 5 10957
+ 17 10958
= 11840 25
refl 11839
law 11842
subst 11841 10957 10890 11001 11843
spec 11271 51 11272
subst 11836 11839 11837 11844 11845
subst 11836 11837 11225 11838 11846
= 8480 8034
= 8479 1
* 2175 622
* 2175 528
= 11851 1
+ 622 622
+ 528 528
= 11854 1
+ 5 11004
+ 142 528
+ 17 11857
= 11858 25
refl 11856
law 11860
subst 11859 11004 10889 11005 11861
+ 528 1
= 11863 8774
spec 2482 127 2483
spec 11864 622 11865
subst 11855 11856 11224 11862 11866
* 51 622
+ 11868 11868
* 51 528
+ 11870 11870
= 11871 1
+ 622 11868
+ 528 11870
= 11874 11863
= 11870 1
+ 1446 2278
+ 2330 2280
= 11878 1
+ 5 2278
+ 17 2280
= 11881 25
refl 11880
law 11883
subst 11882 2278 127 2286 11884
= 11878 2290
refl 11877
law 11887
subst 11886 1446 5 2353 11888
subst 11879 11880 622 11885 11889
spec 8394 127 8395
subst 11876 11877 622 11890 11891
refl 11873
law 11893
subst 11875 11868 622 11892 11894
+ 1 11870
= 11871 11896
refl 11869
law 11898
subst 11897 11868 622 11892 11899
subst 11872 11873 11853 11895 11900
spec 2298 622 2305
subst 11852 11869 11853 11901 11902
subst 11852 11853 11224 11867 11903
* 2175 150
* 2175 148
= 11906 2296
refl 11905
law 11908
subst 11907 150 622 11007 11909
* 1 148
= 8479 11911
refl 8476
law 11913
subst 11912 338 2175 2193 11914
subst 11849 11905 11850 11910 11915
subst 11849 11850 11224 11904 11916
refl 8477
law 11918
subst 11848 8476 11224 11917 11919
subst 11833 11834 11225 11847 11920
refl 11830
law 11922
subst 11832 8477 11225 11921 11923
* 1 8480
= 8481 11925
refl 8478
law 11927
subst 11926 8477 11225 11921 11928
subst 8482 11830 11226 11924 11929
subst 8482 11226 8536 11829 11930
subst 8482 8536 8487 11223 11931
subst 8482 8487 8449 8512 11932
* 388 388
= 11934 8481
subst 450 17 150 8508 6266
subst 11935 150 17 11936 11928
subst 8475 8478 8449 11933 11937
= 252 8474
= 1 8473
refl 7166
law 11941
subst 11940 7166 529 1986 11942
refl 529
law 11944
subst 4251 529 7166 11943 11945
refl 8472
law 11947
subst 11939 7166 529 11946 11948
subst 8471 8472 8449 11938 11949
subst 8470 1796 8449 11950 1986
= 1 4264
+ 1 3119
= 3160 11953
spec 15 2140 1986
spec 11954 1795 11955
refl 2748
law 11957
subst 11952 2748 8467 11956 11958
subst 8469 2748 8449 11951 11959
= 3104 8468
= 1 7601
= 1 3119
= 3119 1
+ 2231 0
* 11965 11965
+ 4459 0
* 11967 11967
= 11968 1
* 2324 726
* 2324 1796
= 11971 1
* 2323 726
+ 4025 11973
* 2323 1796
+ 2850 11975
= 11976 1
+ 726 11973
+ 1796 11975
= 11979 3976
= 11975 1
+ 4025 4023
+ 2850 2847
= 11983 1
+ 726 4023
+ 1796 2847
= 11986 3976
refl 11985
law 11988
subst 11987 4023 3969 4041 11989
+ 1 2847
= 11983 11991
refl 11982
law 11993
subst 11992 4025 726 4030 11994
subst 11984 11985 8555 11990 11995
spec 2376 726 2377
subst 11981 11982 8555 11996 11997
refl 11978
law 11999
subst 11980 11973 8555 11998 12000
+ 1 11975
= 11976 12002
refl 11974
law 12004
subst 12003 4025 726 4030 12005
subst 11977 11978 8556 12001 12006
spec 2391 726 2392
subst 11972 11974 8556 12007 12008
= 7601 4042
refl 7599
law 12011
subst 12010 367 2324 2466 12012
subst 7602 11970 8556 12009 12013
subst 11962 7599 8556 12014 12012
* 2889 2889
* 4462 4462
= 12017 1
+ 3969 3969
spec 4011 3969 4017
+ 11119 11119
* 529 4462
+ 12022 12022
= 12023 1
+ 3969 11119
+ 2817 12022
= 12026 4009
* 529 2844
+ 1796 533
= 12028 12029
spec 4589 142 4590
spec 12030 142 12031
refl 12025
law 12033
subst 12027 11119 3969 12032 12034
+ 1 12022
= 12023 12036
refl 12021
law 12038
subst 12037 11119 3969 12032 12039
subst 12024 12025 12019 12035 12040
* 4462 1
+ 533 533
= 12042 12043
* 2827 1
+ 691 59
= 12045 12046
all 12047
spec 80 142 1986
spec 12048 142 12049
spec 12044 2889 12050
subst 12018 12021 12019 12041 12051
subst 12018 12019 8556 12020 12052
* 2889 11965
* 4462 11967
= 12055 12042
= 11967 1
+ 2889 0
add0 2889
law 12059
= 11967 3850
= 4459 1
= 4506 1
= 4510 1
= 4514 2844
spec 56 142 1986
refl 2284
law 12067
subst 12065 2280 142 12066 12068
+ 1 4509
= 4510 12070
refl 2281
law 12072
subst 12071 2280 142 12066 12073
subst 12064 2284 2889 12069 12074
spec 2298 142 2305
subst 12063 2281 2889 12075 12076
= 4459 4636
refl 2231
law 12079
subst 12078 338 2175 2193 12080
subst 12062 2276 2889 12077 12081
refl 11965
law 12083
subst 12061 2231 2889 12082 12084
subst 12057 12058 2889 12060 12085
refl 12054
law 12087
subst 12056 11965 2889 12086 12088
* 1 11967
= 11968 12090
refl 11966
law 12092
subst 12091 11965 2889 12086 12093
subst 11969 12054 12016 12089 12094
subst 11969 12016 8556 12053 12095
subst 11969 8556 7599 12015 12096
= 252 11968
= 1 2641
= 1 11967
subst 12100 11965 2128 1986 12084
refl 2128
law 12102
subst 12099 2128 11965 12101 12103
subst 12098 11965 2128 12104 12093
subst 11964 11966 7599 12097 12105
refl 2140
law 12107
subst 11963 2140 7599 12106 12108
subst 11962 7599 2140 12109 12012
refl 8467
law 12111
subst 11961 2140 7599 12110 12112
subst 8466 8467 8449 11960 12113
mp 8450 8464 12114
subst 7602 7603 7600 8447 12115
* 726 2324
* 1796 2324
= 12118 1
* 726 51
* 726 2323
+ 12120 12121
* 1796 2323
+ 2926 12123
= 12124 1
+ 726 12121
+ 1796 12123
= 12127 3976
= 12123 1
* 726 2175
+ 12120 12130
+ 2926 2917
= 12132 1
+ 726 12130
+ 1796 2917
= 12135 3976
= 2917 1
+ 12120 12120
= 2927 1
+ 726 12120
= 2931 3976
spec 53 726 1986
refl 12140
law 12143
subst 12141 12120 726 12142 12144
+ 1 2926
= 2927 12146
refl 12138
law 12148
subst 12147 12120 726 12142 12149
subst 12139 12140 3969 12145 12150
* 1796 275
+ 2926 7594
= 12152 12153
* 1795 8
* 1795 5
+ 12156 2945
= 12155 12157
all 12158
spec 74 726 1986
spec 12159 51 12160
spec 12154 51 12161
subst 12137 12138 3969 12151 12162
refl 12134
law 12164
subst 12136 12130 3969 12163 12165
+ 1 2917
= 12132 12167
refl 12131
law 12169
subst 12168 12120 726 12142 12170
subst 12133 12134 8555 12166 12171
spec 12154 2175 12161
subst 12129 12131 8555 12172 12173
refl 12126
law 12175
subst 12128 12121 8555 12174 12176
+ 1 12123
= 12124 12178
refl 12122
law 12180
subst 12179 12120 726 12142 12181
subst 12125 12126 8556 12177 12182
spec 12154 2323 12161
subst 12119 12122 8556 12183 12184
= 7597 7594
* 726 367
refl 12187
law 12188
subst 12186 367 2324 2466 12189
subst 7598 12117 8556 12185 12190
subst 7598 8556 7599 12015 12191
subst 7598 7599 7600 12116 12192
subst 7596 367 208 1986 12193
mp 7580 7593 12194
mp 7577 1986 12195
intro 12196
gen 12197
mp 7549 7576 12198
intro 12199
dne 12200
refl 260
law 12202
subst 7547 260 7498 12201 12203
mp 7499 7546 12204
= 3020 1633
+ 2641 252
= 12207 250
= 2128 304
imp 12209 1638
imp 12210 89
imp 12211 89
imp 12208 12212
imp 12213 89
imp 12214 89
imp 12206 12215
imp 12216 89
imp 12217 89
all 12218
imp 12219 89
imp 12220 89
all 12221
imp 12222 89
= 4401 1633
+ 3020 252
= 12225 250
= 2641 304
imp 12227 1638
imp 12228 89
imp 12229 89
imp 12226 12230
imp 12231 89
imp 12232 89
imp 12224 12233
imp 12234 89
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
* 338 70
= 3020 12242
= 12207 249
+ 249 252
= 2128 12245
imp 1456 89
imp 12246 12247
imp 12248 89
imp 12249 89
imp 12244 12250
imp 12251 89
imp 12252 89
imp 12243 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
spec 12239 5 1986
spec 12256 1 1986
= 3020 1
+ 1776 0
= 12262 1
= 353 5476
= 1 69
= 2824 1795
imp 12266 89
all 12267
imp 12268 89
* 7146 7146
= 7389 12270
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 12269 12275
imp 12276 89
* 69 69
+ 12278 1
= 12279 1795
imp 12280 89
all 12281
imp 12282 89
s 69
* 12284 12284
= 7389 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12283 12290
imp 12291 89
* 1137 1137
+ 12293 1
= 12294 2140
imp 12295 89
all 12296
imp 12297 89
s 2140
+ 12299 1
* 7315 7315
= 12300 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12298 12306
imp 12307 89
= 881 2140
imp 12309 89
all 12310
imp 12311 89
= 12300 875
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 12312 12317
imp 12318 89
= 69 1
imp 12319 12320
imp 12308 12321
= 971 3119
imp 12323 89
all 12324
imp 12325 89
s 3119
+ 12327 1
= 12328 1594
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 12326 12333
imp 12334 89
= 881 3119
imp 12336 89
all 12337
imp 12338 89
= 12328 875
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 12339 12344
imp 12345 89
imp 12346 119
imp 12335 12347
all 12348
spec 1605 1796 1986
spec 12349 59 12350
spec 12322 529 12351
= 12294 5
imp 12353 89
all 12354
imp 12355 89
= 7 12301
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12356 12361
imp 12362 89
* 59 59
= 12278 1
* 7480 252
* 7500 250
= 12367 1
= 1 1795
* 7500 127
= 1795 12370
* 12370 208
= 3063 12372
* 7522 142
* 12374 208
= 3067 12375
= 2140 12374
imp 12376 12377
* 3119 208
= 12379 236
= 3119 5
imp 12380 12381
all 12382
spec 244 1795 1986
spec 12383 12370 12384
spec 12378 1 12385
* 12374 1
= 2950 12387
* 2140 367
= 12389 1
* 12370 367
* 367 2140
= 12392 1
* 367 12370
* 367 12374
= 12395 1
+ 5325 5325
+ 5325 12397
+ 5325 12398
+ 5432 12399
+ 5432 12400
+ 5432 12401
+ 5432 12402
+ 127 12403
+ 127 12404
+ 127 12405
+ 127 12406
* 12374 367
= 1 12408
= 12408 1
+ 5432 5325
+ 127 12411
* 12412 2324
* 142 688
+ 4577 12414
+ 142 12415
* 12416 2324
= 12417 1
+ 127 2233
+ 127 12419
+ 12420 12403
+ 142 2889
+ 142 12422
+ 12414 12414
+ 12414 12424
+ 12414 12425
+ 4577 12426
+ 4577 12427
+ 4577 12428
+ 4577 12429
+ 12423 12430
= 12431 1
+ 12419 12403
+ 127 12433
+ 12422 12430
+ 142 12435
= 12436 143
= 12435 1
+ 2233 12403
+ 127 12439
+ 2889 12430
+ 142 12441
= 12442 143
spec 2892 12403 2899
refl 12440
law 12445
subst 12443 12439 12405 12444 12446
+ 12422 1
+ 142 2890
= 12448 12449
spec 2897 2233 2898
spec 12450 12403 12451
subst 12438 12440 12406 12447 12452
refl 12434
law 12454
subst 12437 12433 12406 12453 12455
+ 12423 1
+ 142 12448
= 12457 12458
spec 2897 12419 2898
spec 12459 12403 12460
subst 12432 12434 12407 12456 12461
* 127 2324
* 12411 2324
+ 12463 12464
* 142 2324
* 12415 2324
+ 12466 12467
= 12468 1
+ 12420 12464
+ 12423 12467
= 12471 12457
= 12467 1
+ 5432 5432
+ 5432 12474
+ 5432 12475
+ 12476 12399
+ 4577 4578
+ 4577 12478
+ 12479 12426
= 12480 1
+ 12475 12399
+ 5432 12482
+ 12478 12426
+ 4577 12484
+ 4577 1
= 12485 12486
= 12484 1
+ 12474 12399
+ 5432 12489
+ 4578 12426
+ 4577 12491
= 12492 12486
+ 4578 1
+ 4577 12486
= 12494 12495
+ 4583 5
+ 12497 1
+ 4583 8
= 12498 12499
all 12500
spec 23 5432 1986
spec 12501 5432 12502
spec 12496 12399 12503
refl 12490
law 12505
subst 12493 12489 12401 12504 12506
+ 12478 1
+ 4577 12494
= 12508 12509
spec 12501 12474 12502
spec 12510 12399 12511
subst 12488 12490 12402 12507 12512
refl 12483
law 12514
subst 12487 12482 12402 12513 12515
+ 12479 1
+ 4577 12508
= 12517 12518
spec 12501 12475 12502
spec 12519 12399 12520
subst 12481 12483 12403 12516 12521
* 5432 2324
* 5325 2324
+ 12523 12524
* 4577 2324
* 12414 2324
+ 12526 12527
= 12528 1
+ 12476 12524
+ 12479 12527
= 12531 12517
= 12527 1
* 5325 51
* 5325 2323
+ 12534 12535
* 12414 51
* 12414 2323
+ 12537 12538
= 12539 1
+ 5325 12535
+ 12414 12538
+ 12414 1
= 12542 12543
= 12538 1
* 5325 2175
+ 12534 12546
* 12414 2175
+ 12537 12548
= 12549 1
+ 5325 12546
+ 12414 12548
= 12552 12543
= 12548 1
+ 12534 12534
+ 12537 12537
= 12556 1
+ 5325 12534
+ 12414 12537
= 12559 12543
spec 53 5325 1986
refl 12558
law 12562
subst 12560 12534 5325 12561 12563
+ 1 12537
= 12556 12565
refl 12555
law 12567
subst 12566 12534 5325 12561 12568
subst 12557 12558 12397 12564 12569
* 12414 275
* 12414 1
+ 12537 12572
= 12571 12573
* 529 2128
* 12575 8
* 12575 5
* 12575 1
+ 12577 12578
= 12576 12579
all 12580
spec 74 5325 1986
spec 12581 51 12582
spec 12574 51 12583
subst 12554 12555 12397 12570 12584
refl 12551
law 12586
subst 12553 12546 12397 12585 12587
+ 1 12548
= 12549 12589
refl 12547
law 12591
subst 12590 12534 5325 12561 12592
subst 12550 12551 12398 12588 12593
spec 12574 2175 12583
subst 12545 12547 12398 12594 12595
refl 12541
law 12597
subst 12544 12535 12398 12596 12598
+ 1 12538
= 12539 12600
refl 12536
law 12602
subst 12601 12534 5325 12561 12603
subst 12540 12541 12399 12599 12604
spec 12574 2323 12583
subst 12533 12536 12399 12605 12606
refl 12530
law 12608
subst 12532 12524 12399 12607 12609
+ 1 12527
= 12528 12611
= 12526 1
* 5432 51
* 5432 2323
+ 12614 12615
* 4577 51
* 4577 2323
+ 12617 12618
= 12619 1
+ 5432 12615
+ 4577 12618
= 12622 12486
= 12618 1
* 5432 2175
+ 12614 12625
* 4577 2175
+ 12617 12627
= 12628 1
+ 5432 12625
+ 4577 12627
= 12631 12486
= 12627 1
+ 12614 12614
+ 12617 12617
= 12635 1
+ 5432 12614
+ 4577 12617
= 12638 12486
spec 53 5432 1986
refl 12637
law 12641
subst 12639 12614 5432 12640 12642
+ 1 12617
= 12635 12644
refl 12634
law 12646
subst 12645 12614 5432 12640 12647
subst 12636 12637 12474 12643 12648
* 4577 275
* 4577 1
+ 12617 12651
= 12650 12652
* 4583 8
* 4583 5
* 4583 1
+ 12655 12656
= 12654 12657
all 12658
spec 74 5432 1986
spec 12659 51 12660
spec 12653 51 12661
subst 12633 12634 12474 12649 12662
refl 12630
law 12664
subst 12632 12625 12474 12663 12665
+ 1 12627
= 12628 12667
refl 12626
law 12669
subst 12668 12614 5432 12640 12670
subst 12629 12630 12475 12666 12671
spec 12653 2175 12661
subst 12624 12626 12475 12672 12673
refl 12621
law 12675
subst 12623 12615 12475 12674 12676
+ 1 12618
= 12619 12678
refl 12616
law 12680
subst 12679 12614 5432 12640 12681
subst 12620 12621 12476 12677 12682
spec 12653 2323 12661
subst 12613 12616 12476 12683 12684
refl 12525
law 12686
subst 12612 12523 12476 12685 12687
subst 12529 12530 12477 12610 12688
* 12415 1
+ 12651 12572
= 12690 12691
* 12497 1
+ 12656 59
= 12693 12694
all 12695
spec 80 5432 1986
spec 12696 5325 12697
spec 12692 2324 12698
subst 12473 12525 12477 12689 12699
subst 12473 12477 12403 12522 12700
refl 12470
law 12702
subst 12472 12464 12403 12701 12703
+ 1 12467
= 12468 12705
= 12466 1
* 127 2323
+ 2240 12708
* 142 2323
+ 2242 12710
= 12711 1
+ 127 12708
+ 142 12710
= 12714 143
= 12710 1
+ 2240 2237
+ 2242 2238
= 12718 1
+ 127 2237
+ 142 2238
= 12721 143
refl 12720
law 12723
subst 12722 2237 2233 2268 12724
= 12718 3273
refl 12717
law 12727
subst 12726 2240 127 2248 12728
subst 12719 12720 12419 12725 12729
spec 2260 2175 2266
subst 12716 12717 12419 12730 12731
refl 12713
law 12733
subst 12715 12708 12419 12732 12734
+ 1 12710
= 12711 12736
refl 12709
law 12738
subst 12737 2240 127 2248 12739
subst 12712 12713 12420 12735 12740
spec 2260 2323 2266
subst 12707 12709 12420 12741 12742
refl 12465
law 12744
subst 12706 12463 12420 12743 12745
subst 12469 12470 12421 12704 12746
* 12416 1
+ 558 12690
= 12748 12749
spec 2972 12411 2973
spec 12750 2324 12751
subst 12418 12465 12421 12747 12752
subst 12418 12421 12407 12462 12753
* 12412 367
* 12416 367
= 12756 12748
refl 12755
law 12758
subst 12757 367 2324 2466 12759
= 12408 7961
= 12374 1
+ 142 529
+ 51 12763
* 12764 127
+ 529 688
+ 51 12766
* 12767 142
= 12768 1
* 12763 127
+ 2278 12770
* 12766 142
+ 2280 12772
= 12773 1
+ 127 12770
+ 142 12772
= 12776 143
= 12772 1
+ 1189 1419
* 688 142
+ 4603 12780
= 12781 1
+ 5432 1419
+ 4577 12780
= 12784 12486
spec 4612 127 4613
refl 12783
law 12787
subst 12785 1419 5325 12786 12788
+ 1 12780
= 12781 12790
= 533 4636
spec 66 142 1986
spec 12792 127 12793
refl 12779
law 12795
subst 12791 1189 5432 12794 12796
subst 12782 12783 12411 12789 12797
* 12766 1
+ 533 691
= 12799 12800
spec 12048 529 12049
spec 12801 127 12802
subst 12778 12779 12411 12798 12803
refl 12775
law 12805
subst 12777 12770 12411 12804 12806
+ 1 12772
= 12773 12808
refl 12771
law 12810
subst 12809 2278 127 2286 12811
subst 12774 12775 12412 12807 12812
* 12767 1
+ 55 12799
= 12814 12815
spec 2303 12763 2304
spec 12816 127 12817
subst 12769 12771 12412 12813 12818
= 12374 2308
= 7522 1
+ 12763 51
+ 12766 51
= 12823 1
+ 51 529
+ 142 12825
+ 529 275
+ 51 2844
= 12827 12828
+ 5 4475
= 2829 12830
all 12831
spec 34 142 1986
spec 12832 51 12833
spec 12829 529 12834
+ 529 51
+ 142 12836
+ 688 51
+ 529 12838
= 12839 2844
+ 1 688
= 4475 12841
spec 15 529 1986
spec 12842 51 12843
refl 12837
law 12845
subst 12840 12836 12825 12844 12846
+ 12766 1
+ 529 4475
= 12848 12849
spec 2831 529 2832
spec 12850 51 12851
subst 12824 12837 12826 12847 12852
subst 12824 12826 12764 12835 12853
= 7522 8034
spec 12842 142 12843
refl 7500
law 12857
subst 12855 3071 12763 12856 12858
subst 12821 12822 12764 12854 12859
refl 12370
law 12861
subst 12820 7500 12764 12860 12862
subst 12762 12765 12412 12819 12863
refl 12391
law 12865
subst 12761 12370 12412 12864 12866
subst 12410 12755 12413 12760 12867
subst 12410 12413 12407 12754 12868
subst 12409 12391 12407 12869 12866
* 2324 12412
* 2324 12416
= 12872 1
+ 5432 12398
+ 5432 12874
+ 5432 12875
+ 127 12876
+ 127 12877
+ 127 12878
+ 12412 12879
+ 4577 12425
+ 4577 12881
+ 4577 12882
+ 142 12883
+ 142 12884
+ 142 12885
+ 12416 12886
= 12887 1
+ 12411 12879
+ 127 12889
+ 12415 12886
+ 142 12891
= 12892 143
= 12891 1
+ 127 12402
+ 127 12895
+ 127 12896
+ 5432 12897
+ 142 12429
+ 142 12899
+ 142 12900
+ 4577 12901
= 12902 1
+ 5432 12896
+ 127 12904
+ 4577 12900
+ 142 12906
= 12907 143
= 12906 1
+ 5432 12895
+ 127 12910
+ 4577 12899
+ 142 12912
= 12913 143
+ 4577 143
+ 142 12486
= 12915 12916
+ 5 4610
= 12499 12918
all 12919
spec 34 5432 1986
spec 12920 127 12921
spec 12917 12402 12922
refl 12911
law 12924
subst 12914 12910 12404 12923 12925
spec 12917 12895 12922
subst 12909 12911 12405 12926 12927
refl 12905
law 12929
subst 12908 12904 12405 12928 12930
spec 12917 12896 12922
subst 12903 12905 12406 12931 12932
+ 5325 12879
+ 5432 12934
+ 12414 12886
+ 4577 12936
= 12937 12486
= 12936 1
+ 5325 12878
+ 127 12940
+ 12414 12885
+ 142 12942
= 12943 143
= 12942 1
+ 5325 12877
+ 127 12946
+ 12414 12884
+ 142 12948
= 12949 143
= 12948 1
+ 5325 12876
+ 127 12952
+ 12414 12883
+ 142 12954
= 12955 143
= 12954 1
+ 5325 12875
+ 5432 12958
+ 12414 12882
+ 4577 12960
= 12961 12486
= 12960 1
+ 5325 12874
+ 5432 12964
+ 12414 12881
+ 4577 12966
= 12967 12486
+ 12414 12486
+ 4577 12543
= 12969 12970
+ 12575 8
+ 12575 1
+ 5 12973
= 12972 12974
all 12975
spec 34 5325 1986
spec 12976 5432 12977
spec 12971 12398 12978
refl 12965
law 12980
subst 12968 12964 12400 12979 12981
spec 12971 12874 12978
subst 12963 12965 12401 12982 12983
refl 12959
law 12985
subst 12962 12958 12401 12984 12986
spec 12971 12875 12978
subst 12957 12959 12402 12987 12988
refl 12953
law 12990
subst 12956 12952 12402 12989 12991
+ 12414 143
+ 142 12543
= 12993 12994
spec 12976 127 12977
spec 12995 12876 12996
subst 12951 12953 12895 12992 12997
refl 12947
law 12999
subst 12950 12946 12895 12998 13000
spec 12995 12877 12996
subst 12945 12947 12896 13001 13002
refl 12941
law 13004
subst 12944 12940 12896 13003 13005
spec 12995 12878 12996
subst 12939 12941 12897 13006 13007
refl 12935
law 13009
subst 12938 12934 12897 13008 13010
+ 12415 1
= 13012 12970
spec 12501 5325 12502
spec 13013 12879 13014
subst 12894 12935 12898 13011 13015
subst 12894 12898 12406 12933 13016
refl 12890
law 13018
subst 12893 12889 12406 13017 13019
+ 12416 1
+ 142 13012
= 13021 13022
spec 2897 12411 2898
spec 13023 12879 13024
subst 12888 12890 12407 13020 13025
* 51 12412
* 2323 12412
+ 13027 13028
* 51 12416
* 2323 12416
+ 13030 13031
= 13032 1
+ 12412 13028
+ 12416 13031
= 13035 13021
= 13031 1
+ 5432 12397
+ 5432 13038
+ 127 13039
+ 127 13040
+ 12412 13041
+ 4577 12424
+ 4577 13043
+ 142 13044
+ 142 13045
+ 12416 13046
= 13047 1
+ 12411 13041
+ 127 13049
+ 12415 13046
+ 142 13051
= 13052 143
= 13051 1
+ 127 12875
+ 127 13055
+ 5432 13056
+ 142 12882
+ 142 13058
+ 4577 13059
= 13060 1
+ 5432 13055
+ 127 13062
+ 4577 13058
+ 142 13064
= 13065 143
spec 12917 12875 12922
refl 13063
law 13068
subst 13066 13062 12877 13067 13069
spec 12917 13055 12922
subst 13061 13063 12878 13070 13071
+ 5325 13041
+ 5432 13073
+ 12414 13046
+ 4577 13075
= 13076 12486
= 13075 1
+ 5325 13040
+ 127 13079
+ 12414 13045
+ 142 13081
= 13082 143
= 13081 1
+ 5325 13039
+ 127 13085
+ 12414 13044
+ 142 13087
= 13088 143
= 13087 1
+ 5325 13038
+ 5432 13091
+ 12414 13043
+ 4577 13093
= 13094 12486
spec 12971 12397 12978
refl 13092
law 13097
subst 13095 13091 12874 13096 13098
spec 12971 13038 12978
subst 13090 13092 12875 13099 13100
refl 13086
law 13102
subst 13089 13085 12875 13101 13103
spec 12995 13039 12996
subst 13084 13086 13055 13104 13105
refl 13080
law 13107
subst 13083 13079 13055 13106 13108
spec 12995 13040 12996
subst 13078 13080 13056 13109 13110
refl 13074
law 13112
subst 13077 13073 13056 13111 13113
spec 13013 13041 13014
subst 13054 13074 13057 13114 13115
subst 13054 13057 12878 13072 13116
refl 13050
law 13118
subst 13053 13049 12878 13117 13119
spec 13023 13041 13024
subst 13048 13050 12879 13120 13121
* 2175 12412
+ 13027 13123
* 2175 12416
+ 13030 13125
= 13126 1
+ 12412 13123
+ 12416 13125
= 13129 13021
= 13125 1
+ 12412 12412
+ 12416 12416
= 13133 1
+ 12411 12412
+ 127 13135
+ 12415 12416
+ 142 13137
= 13138 143
= 13137 1
+ 127 13038
+ 5432 13141
spec 12917 13038 12922
+ 5325 12412
+ 5432 13144
+ 12414 12416
+ 4577 13146
= 13147 12486
= 13146 1
+ 5325 12411
+ 127 13150
+ 12414 12415
+ 142 13152
= 13153 143
spec 12971 5325 12978
refl 13151
law 13156
subst 13154 13150 13038 13155 13157
spec 12995 12411 12996
subst 13149 13151 13141 13158 13159
refl 13145
law 13161
subst 13148 13144 13141 13160 13162
spec 13013 12412 13014
subst 13140 13145 13142 13163 13164
subst 13140 13142 13040 13143 13165
refl 13136
law 13167
subst 13139 13135 13040 13166 13168
spec 13023 12412 13024
subst 13134 13136 13041 13169 13170
+ 13027 13027
+ 13030 13030
= 13173 1
+ 12412 13027
+ 12416 13030
= 13176 13021
= 13030 1
* 51 12411
+ 2278 13179
* 51 12415
+ 2280 13181
= 13182 1
+ 127 13179
+ 142 13181
= 13185 143
= 13181 1
* 51 5432
* 51 5325
+ 13188 13189
* 51 4577
* 51 12414
+ 13191 13192
= 13193 1
+ 5432 13189
+ 4577 13192
= 13196 12486
spec 56 5325 1986
refl 13195
law 13199
subst 13197 13189 5325 13198 13200
+ 1 13192
= 13193 13202
spec 56 5432 1986
refl 13190
law 13205
subst 13203 13188 5432 13204 13206
subst 13194 13195 12411 13201 13207
* 51 12486
+ 13191 55
= 13209 13210
spec 6191 5432 6192
spec 13211 5325 13212
subst 13187 13190 12411 13208 13213
refl 13184
law 13215
subst 13186 13179 12411 13214 13216
+ 1 13181
= 13182 13218
refl 13180
law 13220
subst 13219 2278 127 2286 13221
subst 13183 13184 12412 13217 13222
spec 11170 12411 11171
subst 13178 13180 12412 13223 13224
refl 13175
law 13226
subst 13177 13027 12412 13225 13227
+ 1 13030
= 13173 13229
refl 13172
law 13231
subst 13230 13027 12412 13225 13232
subst 13174 13175 13132 13228 13233
spec 2298 12412 2305
subst 13131 13172 13132 13234 13235
subst 13131 13132 13041 13171 13236
refl 13128
law 13238
subst 13130 13123 13041 13237 13239
+ 1 13125
= 13126 13241
refl 13124
law 13243
subst 13242 13027 12412 13225 13244
subst 13127 13128 13042 13240 13245
spec 2376 12412 2377
subst 13037 13124 13042 13246 13247
subst 13037 13042 12879 13122 13248
refl 13034
law 13250
subst 13036 13028 12879 13249 13251
+ 1 13031
= 13032 13253
refl 13029
law 13255
subst 13254 13027 12412 13225 13256
subst 13033 13034 12880 13252 13257
spec 2391 12412 2392
subst 12873 13029 12880 13258 13259
subst 12873 12880 12407 13026 13260
* 2324 12370
* 2324 12374
= 13263 2389
refl 13262
law 13265
subst 13264 12370 12412 12864 13266
* 1 12374
= 12395 13268
refl 12394
law 13270
subst 13269 367 2324 2466 13271
subst 12396 13262 12871 13267 13272
subst 12396 12871 12407 13261 13273
subst 12396 12407 12391 12870 13274
+ 3119 8456
+ 3119 12394
= 13276 13277
+ 1 12392
+ 1 12395
= 13279 13280
= 12392 12395
imp 13281 13282
* 367 3119
+ 1 13284
= 13285 13
= 13284 5
imp 13286 13287
all 13288
spec 46 8456 1986
spec 13289 12394 13290
spec 13283 3119 13291
+ 4287 12392
= 13293 1
+ 3119 4287
* 4401 4401
+ 4287 13296
= 13297 1
+ 4287 3119
+ 13296 4287
= 13300 1
+ 4459 51
* 13302 13302
= 13303 1
* 338 709
+ 13305 51
* 13306 13306
+ 688 142
* 338 13308
+ 13309 51
* 13310 13310
= 13311 1
+ 529 709
+ 13313 51
* 13314 127
* 367 13315
+ 13303 13316
+ 688 13308
+ 13318 51
* 13319 142
* 367 13320
+ 252 13321
+ 4287 12395
= 13322 13323
+ 1776 51
= 1 13325
refl 13302
law 13327
subst 13326 13302 2641 1986 13328
+ 4475 51
* 13330 142
* 367 13331
+ 4287 13332
= 13333 13323
= 1 13308
refl 709
law 13336
subst 13335 709 142 1986 13337
refl 13277
law 13339
subst 13334 142 709 13338 13340
subst 13324 2641 13302 13329 13341
+ 1796 2817
+ 1796 13343
+ 529 13344
+ 529 13345
+ 529 13346
+ 529 13347
+ 5325 13348
+ 5325 13349
+ 5325 13350
+ 5325 13351
+ 5325 13352
+ 5325 13353
+ 5325 13354
+ 5325 13355
+ 260 13356
+ 260 13357
+ 260 13358
+ 260 13359
+ 127 13360
+ 127 13361
+ 127 13362
+ 127 13363
+ 51 13364
* 13325 13325
+ 13366 13321
= 1 13367
= 13367 1
+ 51 13348
+ 5325 12399
+ 5325 13371
+ 5325 13372
+ 5325 13373
+ 260 13374
+ 260 13375
+ 260 13376
+ 260 13377
+ 127 13378
+ 127 13379
+ 127 13380
+ 127 13381
+ 13370 13382
+ 1795 3094
+ 1795 13384
+ 688 13385
+ 688 13386
+ 688 13387
+ 688 13388
+ 51 13389
+ 12414 12426
+ 12414 13391
+ 12414 13392
+ 12414 13393
+ 726 13394
+ 726 13395
+ 726 13396
+ 726 13397
+ 142 13398
+ 142 13399
+ 142 13400
+ 142 13401
+ 13390 13402
= 13403 1
+ 13348 13382
+ 51 13405
+ 13389 13402
+ 51 13407
= 13408 275
= 13407 1
+ 5325 13347
+ 5325 13411
+ 5325 13412
+ 5325 13413
+ 5325 13414
+ 5325 13415
+ 5325 13416
+ 5325 13417
+ 260 13418
+ 260 13419
+ 260 13420
+ 260 13421
+ 127 13422
+ 127 13423
+ 127 13424
+ 127 13425
+ 529 13426
+ 12414 13388
+ 12414 13428
+ 12414 13429
+ 12414 13430
+ 12414 13431
+ 12414 13432
+ 12414 13433
+ 12414 13434
+ 726 13435
+ 726 13436
+ 726 13437
+ 726 13438
+ 142 13439
+ 142 13440
+ 142 13441
+ 142 13442
+ 688 13443
= 13444 1
+ 529 13425
+ 127 13446
+ 688 13442
+ 142 13448
= 13449 143
= 13448 1
+ 529 13424
+ 127 13452
+ 688 13441
+ 142 13454
= 13455 143
= 13454 1
+ 529 13423
+ 127 13458
+ 688 13440
+ 142 13460
= 13461 143
= 13460 1
+ 529 13422
+ 127 13464
+ 688 13439
+ 142 13466
= 13467 143
= 13466 1
+ 529 13421
+ 260 13470
+ 688 13438
+ 726 13472
= 13473 2101
= 13472 1
+ 529 13420
+ 260 13476
+ 688 13437
+ 726 13478
= 13479 2101
= 13478 1
+ 529 13419
+ 260 13482
+ 688 13436
+ 726 13484
= 13485 2101
= 13484 1
+ 529 13418
+ 260 13488
+ 688 13435
+ 726 13490
= 13491 2101
= 13490 1
+ 529 13417
+ 5325 13494
+ 688 13434
+ 12414 13496
= 13497 12543
= 13496 1
+ 529 13416
+ 5325 13500
+ 688 13433
+ 12414 13502
= 13503 12543
= 13502 1
+ 529 13415
+ 5325 13506
+ 688 13432
+ 12414 13508
= 13509 12543
= 13508 1
+ 529 13414
+ 5325 13512
+ 688 13431
+ 12414 13514
= 13515 12543
= 13514 1
+ 529 13413
+ 5325 13518
+ 688 13430
+ 12414 13520
= 13521 12543
= 13520 1
+ 529 13412
+ 5325 13524
+ 688 13429
+ 12414 13526
= 13527 12543
= 13526 1
+ 529 13411
+ 5325 13530
+ 688 13428
+ 12414 13532
= 13533 12543
+ 688 12543
+ 12414 4475
= 13535 13536
+ 2128 8
+ 2128 1
+ 5 13539
= 13538 13540
all 13541
spec 34 529 1986
spec 13542 5325 13543
spec 13537 13347 13544
refl 13531
law 13546
subst 13534 13530 13349 13545 13547
spec 13537 13411 13544
subst 13529 13531 13350 13548 13549
refl 13525
law 13551
subst 13528 13524 13350 13550 13552
spec 13537 13412 13544
subst 13523 13525 13351 13553 13554
refl 13519
law 13556
subst 13522 13518 13351 13555 13557
spec 13537 13413 13544
subst 13517 13519 13352 13558 13559
refl 13513
law 13561
subst 13516 13512 13352 13560 13562
spec 13537 13414 13544
subst 13511 13513 13353 13563 13564
refl 13507
law 13566
subst 13510 13506 13353 13565 13567
spec 13537 13415 13544
subst 13505 13507 13354 13568 13569
refl 13501
law 13571
subst 13504 13500 13354 13570 13572
spec 13537 13416 13544
subst 13499 13501 13355 13573 13574
refl 13495
law 13576
subst 13498 13494 13355 13575 13577
spec 13537 13417 13544
subst 13493 13495 13356 13578 13579
refl 13489
law 13581
subst 13492 13488 13356 13580 13582
+ 688 2101
+ 726 4475
= 13584 13585
spec 13542 260 13543
spec 13586 13418 13587
subst 13487 13489 13357 13583 13588
refl 13483
law 13590
subst 13486 13482 13357 13589 13591
spec 13586 13419 13587
subst 13481 13483 13358 13592 13593
refl 13477
law 13595
subst 13480 13476 13358 13594 13596
spec 13586 13420 13587
subst 13475 13477 13359 13597 13598
refl 13471
law 13600
subst 13474 13470 13359 13599 13601
spec 13586 13421 13587
subst 13469 13471 13360 13602 13603
refl 13465
law 13605
subst 13468 13464 13360 13604 13606
+ 688 143
+ 142 4475
= 13608 13609
spec 13542 127 13543
spec 13610 13422 13611
subst 13463 13465 13361 13607 13612
refl 13459
law 13614
subst 13462 13458 13361 13613 13615
spec 13610 13423 13611
subst 13457 13459 13362 13616 13617
refl 13453
law 13619
subst 13456 13452 13362 13618 13620
spec 13610 13424 13611
subst 13451 13453 13363 13621 13622
refl 13447
law 13624
subst 13450 13446 13363 13623 13625
spec 13610 13425 13611
subst 13445 13447 13364 13626 13627
+ 13347 13382
+ 529 13629
+ 13388 13402
+ 688 13631
= 13632 4475
= 13631 1
+ 5325 13346
+ 5325 13635
+ 5325 13636
+ 5325 13637
+ 5325 13638
+ 5325 13639
+ 5325 13640
+ 5325 13641
+ 260 13642
+ 260 13643
+ 260 13644
+ 260 13645
+ 127 13646
+ 127 13647
+ 127 13648
+ 127 13649
+ 529 13650
+ 12414 13387
+ 12414 13652
+ 12414 13653
+ 12414 13654
+ 12414 13655
+ 12414 13656
+ 12414 13657
+ 12414 13658
+ 726 13659
+ 726 13660
+ 726 13661
+ 726 13662
+ 142 13663
+ 142 13664
+ 142 13665
+ 142 13666
+ 688 13667
= 13668 1
+ 529 13649
+ 127 13670
+ 688 13666
+ 142 13672
= 13673 143
= 13672 1
+ 529 13648
+ 127 13676
+ 688 13665
+ 142 13678
= 13679 143
= 13678 1
+ 529 13647
+ 127 13682
+ 688 13664
+ 142 13684
= 13685 143
= 13684 1
+ 529 13646
+ 127 13688
+ 688 13663
+ 142 13690
= 13691 143
= 13690 1
+ 529 13645
+ 260 13694
+ 688 13662
+ 726 13696
= 13697 2101
= 13696 1
+ 529 13644
+ 260 13700
+ 688 13661
+ 726 13702
= 13703 2101
= 13702 1
+ 529 13643
+ 260 13706
+ 688 13660
+ 726 13708
= 13709 2101
= 13708 1
+ 529 13642
+ 260 13712
+ 688 13659
+ 726 13714
= 13715 2101
= 13714 1
+ 529 13641
+ 5325 13718
+ 688 13658
+ 12414 13720
= 13721 12543
= 13720 1
+ 529 13640
+ 5325 13724
+ 688 13657
+ 12414 13726
= 13727 12543
= 13726 1
+ 529 13639
+ 5325 13730
+ 688 13656
+ 12414 13732
= 13733 12543
= 13732 1
+ 529 13638
+ 5325 13736
+ 688 13655
+ 12414 13738
= 13739 12543
= 13738 1
+ 529 13637
+ 5325 13742
+ 688 13654
+ 12414 13744
= 13745 12543
= 13744 1
+ 529 13636
+ 5325 13748
+ 688 13653
+ 12414 13750
= 13751 12543
= 13750 1
+ 529 13635
+ 5325 13754
+ 688 13652
+ 12414 13756
= 13757 12543
spec 13537 13346 13544
refl 13755
law 13760
subst 13758 13754 13411 13759 13761
spec 13537 13635 13544
subst 13753 13755 13412 13762 13763
refl 13749
law 13765
subst 13752 13748 13412 13764 13766
spec 13537 13636 13544
subst 13747 13749 13413 13767 13768
refl 13743
law 13770
subst 13746 13742 13413 13769 13771
spec 13537 13637 13544
subst 13741 13743 13414 13772 13773
refl 13737
law 13775
subst 13740 13736 13414 13774 13776
spec 13537 13638 13544
subst 13735 13737 13415 13777 13778
refl 13731
law 13780
subst 13734 13730 13415 13779 13781
spec 13537 13639 13544
subst 13729 13731 13416 13782 13783
refl 13725
law 13785
subst 13728 13724 13416 13784 13786
spec 13537 13640 13544
subst 13723 13725 13417 13787 13788
refl 13719
law 13790
subst 13722 13718 13417 13789 13791
spec 13537 13641 13544
subst 13717 13719 13418 13792 13793
refl 13713
law 13795
subst 13716 13712 13418 13794 13796
spec 13586 13642 13587
subst 13711 13713 13419 13797 13798
refl 13707
law 13800
subst 13710 13706 13419 13799 13801
spec 13586 13643 13587
subst 13705 13707 13420 13802 13803
refl 13701
law 13805
subst 13704 13700 13420 13804 13806
spec 13586 13644 13587
subst 13699 13701 13421 13807 13808
refl 13695
law 13810
subst 13698 13694 13421 13809 13811
spec 13586 13645 13587
subst 13693 13695 13422 13812 13813
refl 13689
law 13815
subst 13692 13688 13422 13814 13816
spec 13610 13646 13611
subst 13687 13689 13423 13817 13818
refl 13683
law 13820
subst 13686 13682 13423 13819 13821
spec 13610 13647 13611
subst 13681 13683 13424 13822 13823
refl 13677
law 13825
subst 13680 13676 13424 13824 13826
spec 13610 13648 13611
subst 13675 13677 13425 13827 13828
refl 13671
law 13830
subst 13674 13670 13425 13829 13831
spec 13610 13649 13611
subst 13669 13671 13426 13832 13833
+ 13346 13382
+ 529 13835
+ 13387 13402
+ 688 13837
= 13838 4475
= 13837 1
+ 5325 13345
+ 5325 13841
+ 5325 13842
+ 5325 13843
+ 5325 13844
+ 5325 13845
+ 5325 13846
+ 5325 13847
+ 260 13848
+ 260 13849
+ 260 13850
+ 260 13851
+ 127 13852
+ 127 13853
+ 127 13854
+ 127 13855
+ 529 13856
+ 12414 13386
+ 12414 13858
+ 12414 13859
+ 12414 13860
+ 12414 13861
+ 12414 13862
+ 12414 13863
+ 12414 13864
+ 726 13865
+ 726 13866
+ 726 13867
+ 726 13868
+ 142 13869
+ 142 13870
+ 142 13871
+ 142 13872
+ 688 13873
= 13874 1
+ 529 13855
+ 127 13876
+ 688 13872
+ 142 13878
= 13879 143
= 13878 1
+ 529 13854
+ 127 13882
+ 688 13871
+ 142 13884
= 13885 143
= 13884 1
+ 529 13853
+ 127 13888
+ 688 13870
+ 142 13890
= 13891 143
= 13890 1
+ 529 13852
+ 127 13894
+ 688 13869
+ 142 13896
= 13897 143
= 13896 1
+ 529 13851
+ 260 13900
+ 688 13868
+ 726 13902
= 13903 2101
= 13902 1
+ 529 13850
+ 260 13906
+ 688 13867
+ 726 13908
= 13909 2101
= 13908 1
+ 529 13849
+ 260 13912
+ 688 13866
+ 726 13914
= 13915 2101
= 13914 1
+ 529 13848
+ 260 13918
+ 688 13865
+ 726 13920
= 13921 2101
= 13920 1
+ 529 13847
+ 5325 13924
+ 688 13864
+ 12414 13926
= 13927 12543
= 13926 1
+ 529 13846
+ 5325 13930
+ 688 13863
+ 12414 13932
= 13933 12543
= 13932 1
+ 529 13845
+ 5325 13936
+ 688 13862
+ 12414 13938
= 13939 12543
= 13938 1
+ 529 13844
+ 5325 13942
+ 688 13861
+ 12414 13944
= 13945 12543
= 13944 1
+ 529 13843
+ 5325 13948
+ 688 13860
+ 12414 13950
= 13951 12543
= 13950 1
+ 529 13842
+ 5325 13954
+ 688 13859
+ 12414 13956
= 13957 12543
= 13956 1
+ 529 13841
+ 5325 13960
+ 688 13858
+ 12414 13962
= 13963 12543
spec 13537 13345 13544
refl 13961
law 13966
subst 13964 13960 13635 13965 13967
spec 13537 13841 13544
subst 13959 13961 13636 13968 13969
refl 13955
law 13971
subst 13958 13954 13636 13970 13972
spec 13537 13842 13544
subst 13953 13955 13637 13973 13974
refl 13949
law 13976
subst 13952 13948 13637 13975 13977
spec 13537 13843 13544
subst 13947 13949 13638 13978 13979
refl 13943
law 13981
subst 13946 13942 13638 13980 13982
spec 13537 13844 13544
subst 13941 13943 13639 13983 13984
refl 13937
law 13986
subst 13940 13936 13639 13985 13987
spec 13537 13845 13544
subst 13935 13937 13640 13988 13989
refl 13931
law 13991
subst 13934 13930 13640 13990 13992
spec 13537 13846 13544
subst 13929 13931 13641 13993 13994
refl 13925
law 13996
subst 13928 13924 13641 13995 13997
spec 13537 13847 13544
subst 13923 13925 13642 13998 13999
refl 13919
law 14001
subst 13922 13918 13642 14000 14002
spec 13586 13848 13587
subst 13917 13919 13643 14003 14004
refl 13913
law 14006
subst 13916 13912 13643 14005 14007
spec 13586 13849 13587
subst 13911 13913 13644 14008 14009
refl 13907
law 14011
subst 13910 13906 13644 14010 14012
spec 13586 13850 13587
subst 13905 13907 13645 14013 14014
refl 13901
law 14016
subst 13904 13900 13645 14015 14017
spec 13586 13851 13587
subst 13899 13901 13646 14018 14019
refl 13895
law 14021
subst 13898 13894 13646 14020 14022
spec 13610 13852 13611
subst 13893 13895 13647 14023 14024
refl 13889
law 14026
subst 13892 13888 13647 14025 14027
spec 13610 13853 13611
subst 13887 13889 13648 14028 14029
refl 13883
law 14031
subst 13886 13882 13648 14030 14032
spec 13610 13854 13611
subst 13881 13883 13649 14033 14034
refl 13877
law 14036
subst 13880 13876 13649 14035 14037
spec 13610 13855 13611
subst 13875 13877 13650 14038 14039
+ 13345 13382
+ 529 14041
+ 13386 13402
+ 688 14043
= 14044 4475
= 14043 1
+ 5325 13344
+ 5325 14047
+ 5325 14048
+ 5325 14049
+ 5325 14050
+ 5325 14051
+ 5325 14052
+ 5325 14053
+ 260 14054
+ 260 14055
+ 260 14056
+ 260 14057
+ 127 14058
+ 127 14059
+ 127 14060
+ 127 14061
+ 529 14062
+ 12414 13385
+ 12414 14064
+ 12414 14065
+ 12414 14066
+ 12414 14067
+ 12414 14068
+ 12414 14069
+ 12414 14070
+ 726 14071
+ 726 14072
+ 726 14073
+ 726 14074
+ 142 14075
+ 142 14076
+ 142 14077
+ 142 14078
+ 688 14079
= 14080 1
+ 529 14061
+ 127 14082
+ 688 14078
+ 142 14084
= 14085 143
= 14084 1
+ 529 14060
+ 127 14088
+ 688 14077
+ 142 14090
= 14091 143
= 14090 1
+ 529 14059
+ 127 14094
+ 688 14076
+ 142 14096
= 14097 143
= 14096 1
+ 529 14058
+ 127 14100
+ 688 14075
+ 142 14102
= 14103 143
= 14102 1
+ 529 14057
+ 260 14106
+ 688 14074
+ 726 14108
= 14109 2101
= 14108 1
+ 529 14056
+ 260 14112
+ 688 14073
+ 726 14114
= 14115 2101
= 14114 1
+ 529 14055
+ 260 14118
+ 688 14072
+ 726 14120
= 14121 2101
= 14120 1
+ 529 14054
+ 260 14124
+ 688 14071
+ 726 14126
= 14127 2101
= 14126 1
+ 529 14053
+ 5325 14130
+ 688 14070
+ 12414 14132
= 14133 12543
= 14132 1
+ 529 14052
+ 5325 14136
+ 688 14069
+ 12414 14138
= 14139 12543
= 14138 1
+ 529 14051
+ 5325 14142
+ 688 14068
+ 12414 14144
= 14145 12543
= 14144 1
+ 529 14050
+ 5325 14148
+ 688 14067
+ 12414 14150
= 14151 12543
= 14150 1
+ 529 14049
+ 5325 14154
+ 688 14066
+ 12414 14156
= 14157 12543
= 14156 1
+ 529 14048
+ 5325 14160
+ 688 14065
+ 12414 14162
= 14163 12543
= 14162 1
+ 529 14047
+ 5325 14166
+ 688 14064
+ 12414 14168
= 14169 12543
spec 13537 13344 13544
refl 14167
law 14172
subst 14170 14166 13841 14171 14173
spec 13537 14047 13544
subst 14165 14167 13842 14174 14175
refl 14161
law 14177
subst 14164 14160 13842 14176 14178
spec 13537 14048 13544
subst 14159 14161 13843 14179 14180
refl 14155
law 14182
subst 14158 14154 13843 14181 14183
spec 13537 14049 13544
subst 14153 14155 13844 14184 14185
refl 14149
law 14187
subst 14152 14148 13844 14186 14188
spec 13537 14050 13544
subst 14147 14149 13845 14189 14190
refl 14143
law 14192
subst 14146 14142 13845 14191 14193
spec 13537 14051 13544
subst 14141 14143 13846 14194 14195
refl 14137
law 14197
subst 14140 14136 13846 14196 14198
spec 13537 14052 13544
subst 14135 14137 13847 14199 14200
refl 14131
law 14202
subst 14134 14130 13847 14201 14203
spec 13537 14053 13544
subst 14129 14131 13848 14204 14205
refl 14125
law 14207
subst 14128 14124 13848 14206 14208
spec 13586 14054 13587
subst 14123 14125 13849 14209 14210
refl 14119
law 14212
subst 14122 14118 13849 14211 14213
spec 13586 14055 13587
subst 14117 14119 13850 14214 14215
refl 14113
law 14217
subst 14116 14112 13850 14216 14218
spec 13586 14056 13587
subst 14111 14113 13851 14219 14220
refl 14107
law 14222
subst 14110 14106 13851 14221 14223
spec 13586 14057 13587
subst 14105 14107 13852 14224 14225
refl 14101
law 14227
subst 14104 14100 13852 14226 14228
spec 13610 14058 13611
subst 14099 14101 13853 14229 14230
refl 14095
law 14232
subst 14098 14094 13853 14231 14233
spec 13610 14059 13611
subst 14093 14095 13854 14234 14235
refl 14089
law 14237
subst 14092 14088 13854 14236 14238
spec 13610 14060 13611
subst 14087 14089 13855 14239 14240
refl 14083
law 14242
subst 14086 14082 13855 14241 14243
spec 13610 14061 13611
subst 14081 14083 13856 14244 14245
+ 13344 13382
+ 529 14247
+ 13385 13402
+ 688 14249
= 14250 4475
= 14249 1
+ 5325 13343
+ 5325 14253
+ 5325 14254
+ 5325 14255
+ 5325 14256
+ 5325 14257
+ 5325 14258
+ 5325 14259
+ 260 14260
+ 260 14261
+ 260 14262
+ 260 14263
+ 127 14264
+ 127 14265
+ 127 14266
+ 127 14267
+ 1796 14268
+ 12414 13384
+ 12414 14270
+ 12414 14271
+ 12414 14272
+ 12414 14273
+ 12414 14274
+ 12414 14275
+ 12414 14276
+ 726 14277
+ 726 14278
+ 726 14279
+ 726 14280
+ 142 14281
+ 142 14282
+ 142 14283
+ 142 14284
+ 1795 14285
= 14286 1
+ 1796 14267
+ 127 14288
+ 1795 14284
+ 142 14290
= 14291 143
= 14290 1
+ 1796 14266
+ 127 14294
+ 1795 14283
+ 142 14296
= 14297 143
= 14296 1
+ 1796 14265
+ 127 14300
+ 1795 14282
+ 142 14302
= 14303 143
= 14302 1
+ 1796 14264
+ 127 14306
+ 1795 14281
+ 142 14308
= 14309 143
= 14308 1
+ 1796 14263
+ 260 14312
+ 1795 14280
+ 726 14314
= 14315 2101
= 14314 1
+ 1796 14262
+ 260 14318
+ 1795 14279
+ 726 14320
= 14321 2101
= 14320 1
+ 1796 14261
+ 260 14324
+ 1795 14278
+ 726 14326
= 14327 2101
= 14326 1
+ 1796 14260
+ 260 14330
+ 1795 14277
+ 726 14332
= 14333 2101
= 14332 1
+ 1796 14259
+ 5325 14336
+ 1795 14276
+ 12414 14338
= 14339 12543
= 14338 1
+ 1796 14258
+ 5325 14342
+ 1795 14275
+ 12414 14344
= 14345 12543
= 14344 1
+ 1796 14257
+ 5325 14348
+ 1795 14274
+ 12414 14350
= 14351 12543
= 14350 1
+ 1796 14256
+ 5325 14354
+ 1795 14273
+ 12414 14356
= 14357 12543
= 14356 1
+ 1796 14255
+ 5325 14360
+ 1795 14272
+ 12414 14362
= 14363 12543
= 14362 1
+ 1796 14254
+ 5325 14366
+ 1795 14271
+ 12414 14368
= 14369 12543
= 14368 1
+ 1796 14253
+ 5325 14372
+ 1795 14270
+ 12414 14374
= 14375 12543
+ 1795 12543
+ 12414 2824
= 14377 14378
spec 4115 5325 4116
spec 14379 13343 14380
refl 14373
law 14382
subst 14376 14372 14047 14381 14383
spec 14379 14253 14380
subst 14371 14373 14048 14384 14385
refl 14367
law 14387
subst 14370 14366 14048 14386 14388
spec 14379 14254 14380
subst 14365 14367 14049 14389 14390
refl 14361
law 14392
subst 14364 14360 14049 14391 14393
spec 14379 14255 14380
subst 14359 14361 14050 14394 14395
refl 14355
law 14397
subst 14358 14354 14050 14396 14398
spec 14379 14256 14380
subst 14353 14355 14051 14399 14400
refl 14349
law 14402
subst 14352 14348 14051 14401 14403
spec 14379 14257 14380
subst 14347 14349 14052 14404 14405
refl 14343
law 14407
subst 14346 14342 14052 14406 14408
spec 14379 14258 14380
subst 14341 14343 14053 14409 14410
refl 14337
law 14412
subst 14340 14336 14053 14411 14413
spec 14379 14259 14380
subst 14335 14337 14054 14414 14415
refl 14331
law 14417
subst 14334 14330 14054 14416 14418
+ 1795 2101
+ 726 2824
= 14420 14421
spec 4115 260 4116
spec 14422 14260 14423
subst 14329 14331 14055 14419 14424
refl 14325
law 14426
subst 14328 14324 14055 14425 14427
spec 14422 14261 14423
subst 14323 14325 14056 14428 14429
refl 14319
law 14431
subst 14322 14318 14056 14430 14432
spec 14422 14262 14423
subst 14317 14319 14057 14433 14434
refl 14313
law 14436
subst 14316 14312 14057 14435 14437
spec 14422 14263 14423
subst 14311 14313 14058 14438 14439
refl 14307
law 14441
subst 14310 14306 14058 14440 14442
spec 4111 14264 4117
subst 14305 14307 14059 14443 14444
refl 14301
law 14446
subst 14304 14300 14059 14445 14447
spec 4111 14265 4117
subst 14299 14301 14060 14448 14449
refl 14295
law 14451
subst 14298 14294 14060 14450 14452
spec 4111 14266 4117
subst 14293 14295 14061 14453 14454
refl 14289
law 14456
subst 14292 14288 14061 14455 14457
spec 4111 14267 4117
subst 14287 14289 14062 14458 14459
+ 13343 13382
+ 1796 14461
+ 13384 13402
+ 1795 14463
= 14464 2824
= 14463 1
+ 5325 2817
+ 5325 14467
+ 5325 14468
+ 5325 14469
+ 5325 14470
+ 5325 14471
+ 5325 14472
+ 5325 14473
+ 260 14474
+ 260 14475
+ 260 14476
+ 260 14477
+ 127 14478
+ 127 14479
+ 127 14480
+ 127 14481
+ 1796 14482
+ 12414 3094
+ 12414 14484
+ 12414 14485
+ 12414 14486
+ 12414 14487
+ 12414 14488
+ 12414 14489
+ 12414 14490
+ 726 14491
+ 726 14492
+ 726 14493
+ 726 14494
+ 142 14495
+ 142 14496
+ 142 14497
+ 142 14498
+ 1795 14499
= 14500 1
+ 1796 14481
+ 127 14502
+ 1795 14498
+ 142 14504
= 14505 143
= 14504 1
+ 1796 14480
+ 127 14508
+ 1795 14497
+ 142 14510
= 14511 143
= 14510 1
+ 1796 14479
+ 127 14514
+ 1795 14496
+ 142 14516
= 14517 143
= 14516 1
+ 1796 14478
+ 127 14520
+ 1795 14495
+ 142 14522
= 14523 143
= 14522 1
+ 1796 14477
+ 260 14526
+ 1795 14494
+ 726 14528
= 14529 2101
= 14528 1
+ 1796 14476
+ 260 14532
+ 1795 14493
+ 726 14534
= 14535 2101
= 14534 1
+ 1796 14475
+ 260 14538
+ 1795 14492
+ 726 14540
= 14541 2101
= 14540 1
+ 1796 14474
+ 260 14544
+ 1795 14491
+ 726 14546
= 14547 2101
= 14546 1
+ 1796 14473
+ 5325 14550
+ 1795 14490
+ 12414 14552
= 14553 12543
= 14552 1
+ 1796 14472
+ 5325 14556
+ 1795 14489
+ 12414 14558
= 14559 12543
= 14558 1
+ 1796 14471
+ 5325 14562
+ 1795 14488
+ 12414 14564
= 14565 12543
= 14564 1
+ 1796 14470
+ 5325 14568
+ 1795 14487
+ 12414 14570
= 14571 12543
= 14570 1
+ 1796 14469
+ 5325 14574
+ 1795 14486
+ 12414 14576
= 14577 12543
= 14576 1
+ 1796 14468
+ 5325 14580
+ 1795 14485
+ 12414 14582
= 14583 12543
= 14582 1
+ 1796 14467
+ 5325 14586
+ 1795 14484
+ 12414 14588
= 14589 12543
spec 14379 2817 14380
refl 14587
law 14592
subst 14590 14586 14253 14591 14593
spec 14379 14467 14380
subst 14585 14587 14254 14594 14595
refl 14581
law 14597
subst 14584 14580 14254 14596 14598
spec 14379 14468 14380
subst 14579 14581 14255 14599 14600
refl 14575
law 14602
subst 14578 14574 14255 14601 14603
spec 14379 14469 14380
subst 14573 14575 14256 14604 14605
refl 14569
law 14607
subst 14572 14568 14256 14606 14608
spec 14379 14470 14380
subst 14567 14569 14257 14609 14610
refl 14563
law 14612
subst 14566 14562 14257 14611 14613
spec 14379 14471 14380
subst 14561 14563 14258 14614 14615
refl 14557
law 14617
subst 14560 14556 14258 14616 14618
spec 14379 14472 14380
subst 14555 14557 14259 14619 14620
refl 14551
law 14622
subst 14554 14550 14259 14621 14623
spec 14379 14473 14380
subst 14549 14551 14260 14624 14625
refl 14545
law 14627
subst 14548 14544 14260 14626 14628
spec 14422 14474 14423
subst 14543 14545 14261 14629 14630
refl 14539
law 14632
subst 14542 14538 14261 14631 14633
spec 14422 14475 14423
subst 14537 14539 14262 14634 14635
refl 14533
law 14637
subst 14536 14532 14262 14636 14638
spec 14422 14476 14423
subst 14531 14533 14263 14639 14640
refl 14527
law 14642
subst 14530 14526 14263 14641 14643
spec 14422 14477 14423
subst 14525 14527 14264 14644 14645
refl 14521
law 14647
subst 14524 14520 14264 14646 14648
spec 4111 14478 4117
subst 14519 14521 14265 14649 14650
refl 14515
law 14652
subst 14518 14514 14265 14651 14653
spec 4111 14479 4117
subst 14513 14515 14266 14654 14655
refl 14509
law 14657
subst 14512 14508 14266 14656 14658
spec 4111 14480 4117
subst 14507 14509 14267 14659 14660
refl 14503
law 14662
subst 14506 14502 14267 14661 14663
spec 4111 14481 4117
subst 14501 14503 14268 14664 14665
+ 2817 13382
+ 1796 14667
+ 3094 13402
+ 1795 14669
= 14670 2824
= 14669 1
+ 5325 1796
+ 5325 14673
+ 5325 14674
+ 5325 14675
+ 5325 14676
+ 5325 14677
+ 5325 14678
+ 5325 14679
+ 260 14680
+ 260 14681
+ 260 14682
+ 260 14683
+ 127 14684
+ 127 14685
+ 127 14686
+ 127 14687
+ 1796 14688
+ 12414 1795
+ 12414 14690
+ 12414 14691
+ 12414 14692
+ 12414 14693
+ 12414 14694
+ 12414 14695
+ 12414 14696
+ 726 14697
+ 726 14698
+ 726 14699
+ 726 14700
+ 142 14701
+ 142 14702
+ 142 14703
+ 142 14704
+ 1795 14705
= 14706 1
+ 1796 14687
+ 127 14708
+ 1795 14704
+ 142 14710
= 14711 143
= 14710 1
+ 1796 14686
+ 127 14714
+ 1795 14703
+ 142 14716
= 14717 143
= 14716 1
+ 1796 14685
+ 127 14720
+ 1795 14702
+ 142 14722
= 14723 143
= 14722 1
+ 1796 14684
+ 127 14726
+ 1795 14701
+ 142 14728
= 14729 143
= 14728 1
+ 1796 14683
+ 260 14732
+ 1795 14700
+ 726 14734
= 14735 2101
= 14734 1
+ 1796 14682
+ 260 14738
+ 1795 14699
+ 726 14740
= 14741 2101
= 14740 1
+ 1796 14681
+ 260 14744
+ 1795 14698
+ 726 14746
= 14747 2101
= 14746 1
+ 1796 14680
+ 260 14750
+ 1795 14697
+ 726 14752
= 14753 2101
= 14752 1
+ 1796 14679
+ 5325 14756
+ 1795 14696
+ 12414 14758
= 14759 12543
= 14758 1
+ 1796 14678
+ 5325 14762
+ 1795 14695
+ 12414 14764
= 14765 12543
= 14764 1
+ 1796 14677
+ 5325 14768
+ 1795 14694
+ 12414 14770
= 14771 12543
= 14770 1
+ 1796 14676
+ 5325 14774
+ 1795 14693
+ 12414 14776
= 14777 12543
= 14776 1
+ 1796 14675
+ 5325 14780
+ 1795 14692
+ 12414 14782
= 14783 12543
= 14782 1
+ 1796 14674
+ 5325 14786
+ 1795 14691
+ 12414 14788
= 14789 12543
= 14788 1
+ 1796 14673
+ 5325 14792
+ 1795 14690
+ 12414 14794
= 14795 12543
spec 14379 1796 14380
refl 14793
law 14798
subst 14796 14792 14467 14797 14799
spec 14379 14673 14380
subst 14791 14793 14468 14800 14801
refl 14787
law 14803
subst 14790 14786 14468 14802 14804
spec 14379 14674 14380
subst 14785 14787 14469 14805 14806
refl 14781
law 14808
subst 14784 14780 14469 14807 14809
spec 14379 14675 14380
subst 14779 14781 14470 14810 14811
refl 14775
law 14813
subst 14778 14774 14470 14812 14814
spec 14379 14676 14380
subst 14773 14775 14471 14815 14816
refl 14769
law 14818
subst 14772 14768 14471 14817 14819
spec 14379 14677 14380
subst 14767 14769 14472 14820 14821
refl 14763
law 14823
subst 14766 14762 14472 14822 14824
spec 14379 14678 14380
subst 14761 14763 14473 14825 14826
refl 14757
law 14828
subst 14760 14756 14473 14827 14829
spec 14379 14679 14380
subst 14755 14757 14474 14830 14831
refl 14751
law 14833
subst 14754 14750 14474 14832 14834
spec 14422 14680 14423
subst 14749 14751 14475 14835 14836
refl 14745
law 14838
subst 14748 14744 14475 14837 14839
spec 14422 14681 14423
subst 14743 14745 14476 14840 14841
refl 14739
law 14843
subst 14742 14738 14476 14842 14844
spec 14422 14682 14423
subst 14737 14739 14477 14845 14846
refl 14733
law 14848
subst 14736 14732 14477 14847 14849
spec 14422 14683 14423
subst 14731 14733 14478 14850 14851
refl 14727
law 14853
subst 14730 14726 14478 14852 14854
spec 4111 14684 4117
subst 14725 14727 14479 14855 14856
refl 14721
law 14858
subst 14724 14720 14479 14857 14859
spec 4111 14685 4117
subst 14719 14721 14480 14860 14861
refl 14715
law 14863
subst 14718 14714 14480 14862 14864
spec 4111 14686 4117
subst 14713 14715 14481 14865 14866
refl 14709
law 14868
subst 14712 14708 14481 14867 14869
spec 4111 14687 4117
subst 14707 14709 14482 14870 14871
+ 1796 13382
+ 1796 14873
+ 1795 13402
+ 1795 14875
= 14876 2824
= 14875 1
+ 1796 13381
+ 127 14879
+ 1795 13401
+ 142 14881
= 14882 143
= 14881 1
+ 1796 13380
+ 127 14885
+ 1795 13400
+ 142 14887
= 14888 143
= 14887 1
+ 1796 13379
+ 127 14891
+ 1795 13399
+ 142 14893
= 14894 143
= 14893 1
+ 1796 13378
+ 127 14897
+ 1795 13398
+ 142 14899
= 14900 143
= 14899 1
+ 1796 13377
+ 260 14903
+ 1795 13397
+ 726 14905
= 14906 2101
= 14905 1
+ 1796 13376
+ 260 14909
+ 1795 13396
+ 726 14911
= 14912 2101
= 14911 1
+ 1796 13375
+ 260 14915
+ 1795 13395
+ 726 14917
= 14918 2101
= 14917 1
+ 1796 13374
+ 260 14921
+ 1795 13394
+ 726 14923
= 14924 2101
= 14923 1
+ 1796 13373
+ 5325 14927
+ 1795 13393
+ 12414 14929
= 14930 12543
= 14929 1
+ 1796 13372
+ 5325 14933
+ 1795 13392
+ 12414 14935
= 14936 12543
= 14935 1
+ 1796 13371
+ 5325 14939
+ 1795 13391
+ 12414 14941
= 14942 12543
= 14941 1
+ 1796 12399
+ 5325 14945
+ 1795 12426
+ 12414 14947
= 14948 12543
= 14947 1
+ 1796 12398
+ 5325 14951
+ 1795 12425
+ 12414 14953
= 14954 12543
= 14953 1
+ 1796 12397
+ 5325 14957
+ 1795 12424
+ 12414 14959
= 14960 12543
= 14959 1
+ 1796 5325
+ 5325 14963
+ 1795 12414
+ 12414 14965
= 14966 12543
spec 2836 5325 2837
refl 14964
law 14969
subst 14967 14963 14673 14968 14970
spec 14379 5325 14380
subst 14962 14964 14674 14971 14972
refl 14958
law 14974
subst 14961 14957 14674 14973 14975
spec 14379 12397 14380
subst 14956 14958 14675 14976 14977
refl 14952
law 14979
subst 14955 14951 14675 14978 14980
spec 14379 12398 14380
subst 14950 14952 14676 14981 14982
refl 14946
law 14984
subst 14949 14945 14676 14983 14985
spec 14379 12399 14380
subst 14944 14946 14677 14986 14987
refl 14940
law 14989
subst 14943 14939 14677 14988 14990
spec 14379 13371 14380
subst 14938 14940 14678 14991 14992
refl 14934
law 14994
subst 14937 14933 14678 14993 14995
spec 14379 13372 14380
subst 14932 14934 14679 14996 14997
refl 14928
law 14999
subst 14931 14927 14679 14998 15000
spec 14379 13373 14380
subst 14926 14928 14680 15001 15002
refl 14922
law 15004
subst 14925 14921 14680 15003 15005
spec 14422 13374 14423
subst 14920 14922 14681 15006 15007
refl 14916
law 15009
subst 14919 14915 14681 15008 15010
spec 14422 13375 14423
subst 14914 14916 14682 15011 15012
refl 14910
law 15014
subst 14913 14909 14682 15013 15015
spec 14422 13376 14423
subst 14908 14910 14683 15016 15017
refl 14904
law 15019
subst 14907 14903 14683 15018 15020
spec 14422 13377 14423
subst 14902 14904 14684 15021 15022
refl 14898
law 15024
subst 14901 14897 14684 15023 15025
spec 4111 13378 4117
subst 14896 14898 14685 15026 15027
refl 14892
law 15029
subst 14895 14891 14685 15028 15030
spec 4111 13379 4117
subst 14890 14892 14686 15031 15032
refl 14886
law 15034
subst 14889 14885 14686 15033 15035
spec 4111 13380 4117
subst 14884 14886 14687 15036 15037
refl 14880
law 15039
subst 14883 14879 14687 15038 15040
spec 4111 13381 4117
subst 14878 14880 14688 15041 15042
refl 14874
law 15044
subst 14877 14873 14688 15043 15045
+ 3094 1
+ 1795 2824
= 15047 15048
+ 2140 5
+ 15050 1
= 15051 4112
all 15052
spec 23 1796 1986
spec 15053 1796 15054
spec 15049 13382 15055
subst 14672 14874 14689 15046 15056
subst 14672 14689 14482 14872 15057
refl 14668
law 15059
subst 14671 14667 14482 15058 15060
+ 13384 1
+ 1795 15047
= 15062 15063
spec 15053 2817 15054
spec 15064 13382 15065
subst 14466 14668 14483 15061 15066
subst 14466 14483 14268 14666 15067
refl 14462
law 15069
subst 14465 14461 14268 15068 15070
+ 13385 1
+ 1795 15062
= 15072 15073
spec 15053 13343 15054
spec 15074 13382 15075
subst 14252 14462 14269 15071 15076
subst 14252 14269 14062 14460 15077
refl 14248
law 15079
subst 14251 14247 14062 15078 15080
+ 13386 1
+ 688 15072
= 15082 15083
+ 4627 1
= 15085 13538
all 15086
spec 23 529 1986
spec 15087 13344 15088
spec 15084 13382 15089
subst 14046 14248 14063 15081 15090
subst 14046 14063 13856 14246 15091
refl 14042
law 15093
subst 14045 14041 13856 15092 15094
+ 13387 1
+ 688 15082
= 15096 15097
spec 15087 13345 15088
spec 15098 13382 15099
subst 13840 14042 13857 15095 15100
subst 13840 13857 13650 14040 15101
refl 13836
law 15103
subst 13839 13835 13650 15102 15104
+ 13388 1
+ 688 15096
= 15106 15107
spec 15087 13346 15088
spec 15108 13382 15109
subst 13634 13836 13651 15105 15110
subst 13634 13651 13426 13834 15111
refl 13630
law 15113
subst 13633 13629 13426 15112 15114
+ 13389 1
+ 688 15106
= 15116 15117
spec 15087 13347 15088
spec 15118 13382 15119
subst 13410 13630 13427 15115 15120
subst 13410 13427 13364 13628 15121
refl 13406
law 15123
subst 13409 13405 13364 15122 15124
+ 13390 1
+ 51 15116
= 15126 15127
spec 2408 13348 2409
spec 15128 13382 15129
subst 13404 13406 13365 15125 15130
+ 13370 13316
+ 13390 13321
= 15133 15126
= 13321 1
+ 260 12397
+ 127 15136
* 2324 15137
+ 726 12424
+ 142 15139
* 2324 15140
= 15141 1
+ 260 13372
+ 260 15143
+ 260 15144
+ 127 15145
+ 127 15146
+ 127 15147
+ 15137 15148
+ 726 13392
+ 726 15150
+ 726 15151
+ 142 15152
+ 142 15153
+ 142 15154
+ 15140 15155
= 15156 1
+ 15136 15148
+ 127 15158
+ 15139 15155
+ 142 15160
= 15161 143
= 15160 1
+ 127 13377
+ 127 15164
+ 127 15165
+ 260 15166
+ 142 13397
+ 142 15168
+ 142 15169
+ 726 15170
= 15171 1
+ 260 15165
+ 127 15173
+ 726 15169
+ 142 15175
= 15176 143
= 15175 1
+ 260 15164
+ 127 15179
+ 726 15168
+ 142 15181
= 15182 143
spec 11084 13377 11085
refl 15180
law 15185
subst 15183 15179 13379 15184 15186
spec 11084 15164 11085
subst 15178 15180 13380 15187 15188
refl 15174
law 15190
subst 15177 15173 13380 15189 15191
spec 11084 15165 11085
subst 15172 15174 13381 15192 15193
+ 12397 15148
+ 260 15195
+ 12424 15155
+ 726 15197
= 15198 2101
= 15197 1
+ 260 13373
+ 260 15201
+ 260 15202
+ 127 15203
+ 127 15204
+ 127 15205
+ 5325 15206
+ 726 13393
+ 726 15208
+ 726 15209
+ 142 15210
+ 142 15211
+ 142 15212
+ 12414 15213
= 15214 1
+ 5325 15205
+ 127 15216
+ 12414 15212
+ 142 15218
= 15219 143
= 15218 1
+ 5325 15204
+ 127 15222
+ 12414 15211
+ 142 15224
= 15225 143
= 15224 1
+ 5325 15203
+ 127 15228
+ 12414 15210
+ 142 15230
= 15231 143
= 15230 1
+ 5325 15202
+ 260 15234
+ 12414 15209
+ 726 15236
= 15237 2101
= 15236 1
+ 5325 15201
+ 260 15240
+ 12414 15208
+ 726 15242
= 15243 2101
+ 12414 2101
+ 726 12543
= 15245 15246
spec 12976 260 12977
spec 15247 13373 15248
refl 15241
law 15250
subst 15244 15240 13375 15249 15251
spec 15247 15201 15248
subst 15239 15241 13376 15252 15253
refl 15235
law 15255
subst 15238 15234 13376 15254 15256
spec 15247 15202 15248
subst 15233 15235 13377 15257 15258
refl 15229
law 15260
subst 15232 15228 13377 15259 15261
spec 12995 15203 12996
subst 15227 15229 15164 15262 15263
refl 15223
law 15265
subst 15226 15222 15164 15264 15266
spec 12995 15204 12996
subst 15221 15223 15165 15267 15268
refl 15217
law 15270
subst 15220 15216 15165 15269 15271
spec 12995 15205 12996
subst 15215 15217 15166 15272 15273
+ 5325 15148
+ 5325 15275
+ 12414 15155
+ 12414 15277
= 15278 12543
= 15277 1
+ 5325 15147
+ 127 15281
+ 12414 15154
+ 142 15283
= 15284 143
= 15283 1
+ 5325 15146
+ 127 15287
+ 12414 15153
+ 142 15289
= 15290 143
= 15289 1
+ 5325 15145
+ 127 15293
+ 12414 15152
+ 142 15295
= 15296 143
= 15295 1
+ 5325 15144
+ 260 15299
+ 12414 15151
+ 726 15301
= 15302 2101
= 15301 1
+ 5325 15143
+ 260 15305
+ 12414 15150
+ 726 15307
= 15308 2101
spec 15247 13372 15248
refl 15306
law 15311
subst 15309 15305 15201 15310 15312
spec 15247 15143 15248
subst 15304 15306 15202 15313 15314
refl 15300
law 15316
subst 15303 15299 15202 15315 15317
spec 15247 15144 15248
subst 15298 15300 15203 15318 15319
refl 15294
law 15321
subst 15297 15293 15203 15320 15322
spec 12995 15145 12996
subst 15292 15294 15204 15323 15324
refl 15288
law 15326
subst 15291 15287 15204 15325 15327
spec 12995 15146 12996
subst 15286 15288 15205 15328 15329
refl 15282
law 15331
subst 15285 15281 15205 15330 15332
spec 12995 15147 12996
subst 15280 15282 15206 15333 15334
refl 15276
law 15336
subst 15279 15275 15206 15335 15337
+ 12424 1
+ 12414 12543
= 15339 15340
+ 12575 5
+ 15342 1
= 15343 12972
all 15344
spec 23 5325 1986
spec 15345 5325 15346
spec 15341 15148 15347
subst 15200 15276 15207 15338 15348
subst 15200 15207 15166 15274 15349
refl 15196
law 15351
subst 15199 15195 15166 15350 15352
+ 15139 1
+ 726 15339
= 15354 15355
spec 10230 12397 10231
spec 15356 15148 15357
subst 15163 15196 15167 15353 15358
subst 15163 15167 13381 15194 15359
refl 15159
law 15361
subst 15162 15158 13381 15360 15362
+ 15140 1
+ 142 15354
= 15364 15365
spec 2897 15136 2898
spec 15366 15148 15367
subst 15157 15159 13382 15363 15368
* 51 15137
* 2323 15137
+ 15370 15371
* 51 15140
* 2323 15140
+ 15373 15374
= 15375 1
+ 15137 15371
+ 15140 15374
= 15378 15364
= 15374 1
+ 260 12399
+ 260 15381
+ 127 15382
+ 127 15383
+ 15137 15384
+ 726 12426
+ 726 15386
+ 142 15387
+ 142 15388
+ 15140 15389
= 15390 1
+ 15136 15384
+ 127 15392
+ 15139 15389
+ 142 15394
= 15395 143
= 15394 1
+ 127 15144
+ 127 15398
+ 260 15399
+ 142 15151
+ 142 15401
+ 726 15402
= 15403 1
+ 260 15398
+ 127 15405
+ 726 15401
+ 142 15407
= 15408 143
spec 11084 15144 11085
refl 15406
law 15411
subst 15409 15405 15146 15410 15412
spec 11084 15398 11085
subst 15404 15406 15147 15413 15414
+ 12397 15384
+ 260 15416
+ 12424 15389
+ 726 15418
= 15419 2101
= 15418 1
+ 260 13371
+ 260 15422
+ 127 15423
+ 127 15424
+ 5325 15425
+ 726 13391
+ 726 15427
+ 142 15428
+ 142 15429
+ 12414 15430
= 15431 1
+ 5325 15424
+ 127 15433
+ 12414 15429
+ 142 15435
= 15436 143
= 15435 1
+ 5325 15423
+ 127 15439
+ 12414 15428
+ 142 15441
= 15442 143
= 15441 1
+ 5325 15422
+ 260 15445
+ 12414 15427
+ 726 15447
= 15448 2101
spec 15247 13371 15248
refl 15446
law 15451
subst 15449 15445 15143 15450 15452
spec 15247 15422 15248
subst 15444 15446 15144 15453 15454
refl 15440
law 15456
subst 15443 15439 15144 15455 15457
spec 12995 15423 12996
subst 15438 15440 15398 15458 15459
refl 15434
law 15461
subst 15437 15433 15398 15460 15462
spec 12995 15424 12996
subst 15432 15434 15399 15463 15464
+ 5325 15384
+ 5325 15466
+ 12414 15389
+ 12414 15468
= 15469 12543
= 15468 1
+ 5325 15383
+ 127 15472
+ 12414 15388
+ 142 15474
= 15475 143
= 15474 1
+ 5325 15382
+ 127 15478
+ 12414 15387
+ 142 15480
= 15481 143
= 15480 1
+ 5325 15381
+ 260 15484
+ 12414 15386
+ 726 15486
= 15487 2101
spec 15247 12399 15248
refl 15485
law 15490
subst 15488 15484 15422 15489 15491
spec 15247 15381 15248
subst 15483 15485 15423 15492 15493
refl 15479
law 15495
subst 15482 15478 15423 15494 15496
spec 12995 15382 12996
subst 15477 15479 15424 15497 15498
refl 15473
law 15500
subst 15476 15472 15424 15499 15501
spec 12995 15383 12996
subst 15471 15473 15425 15502 15503
refl 15467
law 15505
subst 15470 15466 15425 15504 15506
spec 15341 15384 15347
subst 15421 15467 15426 15507 15508
subst 15421 15426 15399 15465 15509
refl 15417
law 15511
subst 15420 15416 15399 15510 15512
spec 15356 15384 15357
subst 15397 15417 15400 15513 15514
subst 15397 15400 15147 15415 15515
refl 15393
law 15517
subst 15396 15392 15147 15516 15518
spec 15366 15384 15367
subst 15391 15393 15148 15519 15520
* 2175 15137
+ 15370 15522
* 2175 15140
+ 15373 15524
= 15525 1
+ 15137 15522
+ 15140 15524
= 15528 15364
= 15524 1
+ 15137 15137
+ 15140 15140
= 15532 1
+ 15136 15137
+ 127 15534
+ 15139 15140
+ 142 15536
= 15537 143
= 15536 1
+ 127 15381
+ 260 15540
spec 11084 15381 11085
+ 12397 15137
+ 260 15543
+ 12424 15140
+ 726 15545
= 15546 2101
= 15545 1
+ 260 12398
+ 127 15549
+ 5325 15550
+ 726 12425
+ 142 15552
+ 12414 15553
= 15554 1
+ 5325 15549
+ 127 15556
+ 12414 15552
+ 142 15558
= 15559 143
spec 15247 12398 15248
refl 15557
law 15562
subst 15560 15556 15381 15561 15563
spec 12995 15549 12996
subst 15555 15557 15540 15564 15565
+ 5325 15137
+ 5325 15567
+ 12414 15140
+ 12414 15569
= 15570 12543
= 15569 1
+ 5325 15136
+ 127 15573
+ 12414 15139
+ 142 15575
= 15576 143
spec 15247 12397 15248
refl 15574
law 15579
subst 15577 15573 15549 15578 15580
spec 12995 15136 12996
subst 15572 15574 15550 15581 15582
refl 15568
law 15584
subst 15571 15567 15550 15583 15585
spec 15341 15137 15347
subst 15548 15568 15551 15586 15587
subst 15548 15551 15540 15566 15588
refl 15544
law 15590
subst 15547 15543 15540 15589 15591
spec 15356 15137 15357
subst 15539 15544 15541 15592 15593
subst 15539 15541 15383 15542 15594
refl 15535
law 15596
subst 15538 15534 15383 15595 15597
spec 15366 15137 15367
subst 15533 15535 15384 15598 15599
+ 15370 15370
+ 15373 15373
= 15602 1
+ 15137 15370
+ 15140 15373
= 15605 15364
= 15373 1
* 51 15136
+ 2278 15608
* 51 15139
+ 2280 15610
= 15611 1
+ 127 15608
+ 142 15610
= 15614 143
= 15610 1
* 51 260
* 51 12397
+ 15617 15618
* 51 12424
+ 4025 15620
= 15621 1
+ 260 15618
+ 726 15620
= 15624 2101
= 15620 1
+ 13189 13189
+ 13192 13192
= 15628 1
+ 5325 13189
+ 12414 13192
= 15631 12543
refl 15630
law 15633
subst 15632 13189 5325 13198 15634
= 15628 13202
refl 15627
law 15637
subst 15636 13189 5325 13198 15638
subst 15629 15630 12397 15635 15639
* 51 12543
+ 13192 55
= 15641 15642
spec 6191 5325 6192
spec 15643 5325 15644
subst 15626 15627 12397 15640 15645
refl 15623
law 15647
subst 15625 15618 12397 15646 15648
+ 1 15620
= 15621 15650
spec 56 260 1986
refl 15619
law 15653
subst 15651 15617 260 15652 15654
subst 15622 15623 15136 15649 15655
* 51 2101
+ 4025 55
= 15657 15658
spec 6191 260 6192
spec 15659 12397 15660
subst 15616 15619 15136 15656 15661
refl 15613
law 15663
subst 15615 15608 15136 15662 15664
+ 1 15610
= 15611 15666
refl 15609
law 15668
subst 15667 2278 127 2286 15669
subst 15612 15613 15137 15665 15670
spec 11170 15136 11171
subst 15607 15609 15137 15671 15672
refl 15604
law 15674
subst 15606 15370 15137 15673 15675
+ 1 15373
= 15602 15677
refl 15601
law 15679
subst 15678 15370 15137 15673 15680
subst 15603 15604 15531 15676 15681
spec 2298 15137 2305
subst 15530 15601 15531 15682 15683
subst 15530 15531 15384 15600 15684
refl 15527
law 15686
subst 15529 15522 15384 15685 15687
+ 1 15524
= 15525 15689
refl 15523
law 15691
subst 15690 15370 15137 15673 15692
subst 15526 15527 15385 15688 15693
spec 2376 15137 2377
subst 15380 15523 15385 15694 15695
subst 15380 15385 15148 15521 15696
refl 15377
law 15698
subst 15379 15371 15148 15697 15699
+ 1 15374
= 15375 15701
refl 15372
law 15703
subst 15702 15370 15137 15673 15704
subst 15376 15377 15149 15700 15705
spec 2391 15137 2392
subst 15142 15372 15149 15706 15707
subst 15142 15149 13382 15369 15708
* 2324 13315
* 2324 13320
= 15711 2389
= 13320 1
+ 127 4462
+ 51 15714
* 15715 127
+ 142 4600
+ 51 15717
* 15718 142
= 15719 1
* 15714 127
+ 2278 15721
* 15717 142
+ 2280 15723
= 15724 1
+ 127 15721
+ 142 15723
= 15727 143
= 15723 1
* 4462 127
+ 260 15730
* 4600 142
+ 726 15732
= 15733 2101
= 15732 1
+ 1419 1419
+ 12780 12780
= 15737 1
+ 5325 1419
+ 12414 12780
= 15740 12543
refl 15739
law 15742
subst 15741 1419 5325 12786 15743
= 15737 12790
refl 15736
law 15746
subst 15745 1419 5325 12786 15747
subst 15738 15739 12397 15744 15748
spec 4626 127 4633
subst 15735 15736 12397 15749 15750
refl 15731
law 15752
subst 15734 15730 12397 15751 15753
* 15717 1
+ 558 4624
= 15755 15756
spec 2972 4462 2973
spec 15757 127 15758
subst 15729 15731 15136 15754 15759
refl 15726
law 15761
subst 15728 15721 15136 15760 15762
+ 1 15723
= 15724 15764
refl 15722
law 15766
subst 15765 2278 127 2286 15767
subst 15725 15726 15137 15763 15768
* 15718 1
+ 55 15755
= 15770 15771
spec 2303 15714 2304
spec 15772 127 15773
subst 15720 15722 15137 15769 15774
= 13320 2308
= 13319 1
+ 15714 51
+ 15717 51
= 15779 1
+ 51 4462
+ 127 15781
spec 10980 4462 10981
+ 4462 51
+ 127 15784
+ 4600 51
+ 142 15786
= 15787 143
= 15786 1
+ 529 12825
+ 688 275
+ 51 4475
= 15791 15792
spec 13542 51 13543
spec 15793 529 15794
+ 529 12836
+ 688 12838
= 15797 4475
refl 15796
law 15799
subst 15798 12836 12825 12844 15800
+ 4600 1
+ 688 4475
= 15802 15803
spec 15087 529 15088
spec 15804 51 15805
subst 15789 15796 15790 15801 15806
subst 15789 15790 15781 15795 15807
refl 15785
law 15809
subst 15788 15784 15781 15808 15810
+ 15717 1
+ 142 15802
= 15812 15813
spec 2897 4462 2898
spec 15814 51 15815
subst 15780 15785 15782 15811 15816
subst 15780 15782 15715 15783 15817
= 13319 8034
= 13318 1
+ 529 6977
spec 13610 529 13611
= 13318 4475
spec 12842 127 12843
refl 13313
law 15825
subst 15823 709 6977 15824 15826
subst 15820 15821 15714 15822 15827
refl 13314
law 15829
subst 15819 13313 15714 15828 15830
subst 15777 15778 15715 15818 15831
refl 13315
law 15833
subst 15776 13314 15715 15832 15834
subst 15713 15716 15137 15775 15835
refl 15710
law 15837
subst 15712 13315 15137 15836 15838
* 1 13320
= 13321 15840
refl 13316
law 15842
subst 15841 367 2324 2466 15843
subst 15135 15710 15138 15839 15844
subst 15135 15138 13382 15709 15845
refl 15132
law 15847
subst 15134 13316 13382 15846 15848
+ 1 13321
= 13367 15850
= 13366 1
* 15781 15781
+ 51 4600
* 15854 15854
= 15855 1
+ 15781 13346
+ 15854 13387
= 15858 1
+ 4462 13346
+ 51 15860
+ 4600 13387
+ 51 15862
= 15863 275
spec 15804 13346 15805
refl 15861
law 15866
subst 15864 15860 13348 15865 15867
+ 15854 1
+ 51 15802
= 15869 15870
spec 2408 4462 2409
spec 15871 13346 15872
subst 15859 15861 13370 15868 15873
* 51 15781
* 4462 15781
+ 15875 15876
* 51 15854
* 4600 15854
+ 15878 15879
= 15880 1
+ 15781 15876
+ 15854 15879
= 15883 15869
= 15879 1
+ 529 2817
+ 15886 15886
+ 688 3094
+ 15888 15888
= 15889 1
+ 2817 15886
+ 529 15891
+ 3094 15888
+ 688 15893
= 15894 4475
= 15893 1
+ 529 13343
+ 1796 15897
+ 1795 4475
+ 688 2824
= 15899 15900
spec 4115 529 4116
spec 15901 13343 15902
+ 1796 15886
+ 1796 15904
+ 1795 15888
+ 1795 15906
= 15907 2824
spec 15901 2817 15902
refl 15905
law 15910
subst 15908 15904 15897 15909 15911
spec 15049 15886 15055
subst 15896 15905 15898 15912 15913
subst 15896 15898 13345 15903 15914
refl 15892
law 15916
subst 15895 15891 13345 15915 15917
+ 15888 1
+ 688 15047
= 15919 15920
spec 15087 2817 15088
spec 15921 15886 15922
subst 15890 15892 13346 15918 15923
* 529 15781
+ 15925 15925
* 688 15854
+ 15927 15927
= 15928 1
+ 15886 15925
+ 15888 15927
= 15931 15919
= 15927 1
+ 4468 12022
* 688 4600
+ 4470 15935
= 15936 1
+ 529 12022
+ 688 15935
= 15939 4475
* 688 4475
+ 1795 691
= 15941 15942
spec 4495 529 4496
spec 15943 529 15944
refl 15938
law 15946
subst 15940 12022 2817 15945 15947
+ 1 15935
= 15936 15949
refl 15934
law 15951
subst 15950 4468 529 4477 15952
subst 15937 15938 15886 15948 15953
spec 4489 4462 4497
subst 15933 15934 15886 15954 15955
refl 15930
law 15957
subst 15932 15925 15886 15956 15958
+ 1 15927
= 15928 15960
refl 15926
law 15962
subst 15961 15925 15886 15956 15963
subst 15929 15930 15887 15959 15964
spec 4626 15781 4633
subst 15885 15926 15887 15965 15966
subst 15885 15887 13346 15924 15967
refl 15882
law 15969
subst 15884 15876 13346 15968 15970
+ 1 15879
= 15880 15972
= 15878 1
* 51 4462
+ 861 15975
* 51 4600
+ 861 15977
= 15978 1
+ 51 15975
+ 51 15977
= 15981 275
= 15977 1
* 51 4475
+ 4511 55
= 15984 15985
spec 6191 529 6192
spec 15986 529 15987
subst 15983 4510 4462 4526 15988
refl 15980
law 15990
subst 15982 15975 4462 15989 15991
+ 1 15977
= 15978 15993
refl 15976
law 15995
subst 15994 861 51 11179 15996
subst 15979 15980 15781 15992 15997
spec 11186 4462 11187
subst 15974 15976 15781 15998 15999
refl 15877
law 16001
subst 15973 15875 15781 16000 16002
subst 15881 15882 15857 15971 16003
* 15854 1
+ 55 4624
= 16005 16006
spec 2303 4462 2304
spec 16007 15781 16008
subst 15856 15877 15857 16004 16009
subst 15856 15857 13370 15874 16010
* 15781 13302
* 15854 13325
= 16013 16005
= 13325 1
= 13325 8034
subst 16016 4459 4462 4534 13328
subst 16015 15784 15781 15808 16017
refl 16012
law 16019
subst 16014 13302 15781 16018 16020
* 1 13325
= 13366 16022
refl 13303
law 16024
subst 16023 13302 15781 16018 16025
subst 15852 16012 15853 16021 16026
subst 15852 15853 13370 16011 16027
refl 13317
law 16029
subst 15851 13303 13370 16028 16030
subst 13369 15132 13383 15849 16031
subst 13369 13383 13365 15131 16032
subst 13368 13317 13365 16033 16030
+ 127 15714
+ 51 16035
* 16036 16036
+ 142 15717
+ 51 16038
* 16039 16039
= 16040 1
+ 16036 13648
+ 16039 13665
= 16043 1
+ 16035 13648
+ 51 16045
+ 16038 13665
+ 51 16047
= 16048 275
= 16047 1
+ 15714 13648
+ 127 16051
+ 15717 13665
+ 142 16053
= 16054 143
= 16053 1
+ 4462 13648
+ 127 16057
+ 4600 13665
+ 142 16059
= 16060 143
= 16059 1
+ 529 13676
+ 688 13678
= 16064 4475
refl 16063
law 16066
subst 16065 13676 13424 13824 16067
spec 15804 13648 15805
subst 16062 16063 13452 16068 16069
subst 16062 13452 13362 13618 16070
refl 16058
law 16072
subst 16061 16057 13362 16071 16073
spec 15814 13648 15815
subst 16056 16058 13363 16074 16075
refl 16052
law 16077
subst 16055 16051 13363 16076 16078
+ 16038 1
+ 142 15812
= 16080 16081
spec 2897 15714 2898
spec 16082 13648 16083
subst 16050 16052 13364 16079 16084
refl 16046
law 16086
subst 16049 16045 13364 16085 16087
+ 16039 1
+ 51 16080
= 16089 16090
spec 2408 16035 2409
spec 16091 13648 16092
subst 16044 16046 13365 16088 16093
* 51 16036
* 16035 16036
+ 16095 16096
* 51 16039
* 16038 16039
+ 16098 16099
= 16100 1
+ 16036 16096
+ 16039 16099
= 16103 16089
= 16099 1
+ 260 15136
+ 127 16106
+ 260 13640
+ 260 16108
+ 127 16109
+ 16107 16110
+ 726 15139
+ 142 16112
+ 726 13657
+ 726 16114
+ 142 16115
+ 16113 16116
= 16117 1
+ 16106 16110
+ 127 16119
+ 16112 16116
+ 142 16121
= 16122 143
= 16121 1
+ 127 13645
+ 260 16125
spec 11084 13645 11085
+ 15136 16110
+ 260 16128
+ 15139 16116
+ 726 16130
= 16131 2101
= 16130 1
+ 127 13644
+ 260 16134
spec 11084 13644 11085
+ 12397 16110
+ 260 16137
+ 12424 16116
+ 726 16139
= 16140 2101
= 16139 1
+ 260 13641
+ 260 16143
+ 127 16144
+ 5325 16145
+ 726 13658
+ 726 16147
+ 142 16148
+ 12414 16149
= 16150 1
+ 5325 16144
+ 127 16152
+ 12414 16148
+ 142 16154
= 16155 143
= 16154 1
+ 5325 16143
+ 260 16158
+ 12414 16147
+ 726 16160
= 16161 2101
spec 15247 13641 15248
refl 16159
law 16164
subst 16162 16158 13643 16163 16165
spec 15247 16143 15248
subst 16157 16159 13644 16166 16167
refl 16153
law 16169
subst 16156 16152 13644 16168 16170
spec 12995 16144 12996
subst 16151 16153 16134 16171 16172
+ 5325 16110
+ 5325 16174
+ 12414 16116
+ 12414 16176
= 16177 12543
= 16176 1
+ 5325 16109
+ 127 16180
+ 12414 16115
+ 142 16182
= 16183 143
= 16182 1
+ 5325 16108
+ 260 16186
+ 12414 16114
+ 726 16188
= 16189 2101
spec 15247 13640 15248
refl 16187
law 16192
subst 16190 16186 16143 16191 16193
spec 15247 16108 15248
subst 16185 16187 16144 16194 16195
refl 16181
law 16197
subst 16184 16180 16144 16196 16198
spec 12995 16109 12996
subst 16179 16181 16145 16199 16200
refl 16175
law 16202
subst 16178 16174 16145 16201 16203
spec 15341 16110 15347
subst 16142 16175 16146 16204 16205
subst 16142 16146 16134 16173 16206
refl 16138
law 16208
subst 16141 16137 16134 16207 16209
spec 15356 16110 15357
subst 16133 16138 16135 16210 16211
subst 16133 16135 16125 16136 16212
refl 16129
law 16214
subst 16132 16128 16125 16213 16215
+ 16112 1
+ 726 15354
= 16217 16218
spec 10230 15136 10231
spec 16219 16110 16220
subst 16124 16129 16126 16216 16221
subst 16124 16126 13647 16127 16222
refl 16120
law 16224
subst 16123 16119 13647 16223 16225
+ 16113 1
+ 142 16217
= 16227 16228
spec 2897 16106 2898
spec 16229 16110 16230
subst 16118 16120 13648 16226 16231
* 127 16036
* 15714 16036
+ 16233 16234
* 142 16039
* 15717 16039
+ 16236 16237
= 16238 1
+ 16107 16234
+ 16113 16237
= 16241 16227
= 16237 1
+ 16107 13638
+ 16113 13655
= 16245 1
+ 16106 13638
+ 127 16247
+ 16112 13655
+ 142 16249
= 16250 143
= 16249 1
+ 15136 13638
+ 260 16253
+ 15139 13655
+ 726 16255
= 16256 2101
= 16255 1
+ 12397 13638
+ 260 16259
+ 12424 13655
+ 726 16261
= 16262 2101
spec 15341 13638 15347
refl 16260
law 16265
subst 16263 16259 13640 16264 16266
spec 15356 13638 15357
subst 16258 16260 16108 16267 16268
refl 16254
law 16270
subst 16257 16253 16108 16269 16271
spec 16219 13638 16220
subst 16252 16254 16109 16272 16273
refl 16248
law 16275
subst 16251 16247 16109 16274 16276
spec 16229 13638 16230
subst 16246 16248 16110 16277 16278
* 4462 16036
+ 16233 16280
* 4600 16039
+ 16236 16282
= 16283 1
+ 16107 16280
+ 16113 16282
= 16286 16227
= 16282 1
+ 5325 15886
+ 5325 16289
+ 16290 16290
+ 12414 15888
+ 12414 16292
+ 16293 16293
= 16294 1
+ 16289 16290
+ 5325 16296
+ 16292 16293
+ 12414 16298
= 16299 12543
= 16298 1
+ 15886 16290
+ 5325 16302
+ 15888 16293
+ 12414 16304
= 16305 12543
= 16304 1
+ 2817 16290
+ 529 16308
+ 3094 16293
+ 688 16310
= 16311 4475
= 16310 1
+ 5325 15897
+ 5325 16314
+ 1796 16315
+ 688 13384
+ 12414 16317
+ 12414 16318
+ 1795 16319
= 16320 1
+ 1796 16314
+ 5325 16322
+ 1795 16318
+ 12414 16324
= 16325 12543
= 16324 1
+ 5325 15898
+ 1795 16317
+ 12414 16329
= 16330 12543
refl 16328
law 16332
subst 16331 15898 13345 15903 16333
spec 14379 15897 14380
subst 16327 16328 13841 16334 16335
refl 16323
law 16337
subst 16326 16322 13841 16336 16338
spec 14379 16314 14380
subst 16321 16323 13842 16339 16340
+ 1796 16290
+ 1796 16342
+ 1795 16293
+ 1795 16344
= 16345 2824
= 16344 1
+ 1796 16289
+ 5325 16348
+ 1795 16292
+ 12414 16350
= 16351 12543
= 16350 1
+ 5325 15904
+ 12414 15906
= 16355 12543
refl 16354
law 16357
subst 16356 15904 15897 15909 16358
spec 14379 15886 14380
subst 16353 16354 16314 16359 16360
refl 16349
law 16362
subst 16352 16348 16314 16361 16363
spec 14379 16289 14380
subst 16347 16349 16315 16364 16365
refl 16343
law 16367
subst 16346 16342 16315 16366 16368
spec 15049 16290 15055
subst 16313 16343 16316 16369 16370
subst 16313 16316 13842 16341 16371
refl 16309
law 16373
subst 16312 16308 13842 16372 16374
spec 15921 16290 15922
subst 16307 16309 13954 16375 16376
subst 16307 13954 13636 13970 16377
refl 16303
law 16379
subst 16306 16302 13636 16378 16380
+ 16292 1
+ 12414 15919
= 16382 16383
spec 15345 15886 15346
spec 16384 16290 16385
subst 16301 16303 13637 16381 16386
refl 16297
law 16388
subst 16300 16296 13637 16387 16389
+ 16293 1
+ 12414 16382
= 16391 16392
spec 15345 16289 15346
spec 16393 16290 16394
subst 16295 16297 13638 16390 16395
* 529 16036
+ 16397 16397
* 688 16039
+ 16399 16399
= 16400 1
+ 16290 16397
+ 16293 16399
= 16403 16391
= 16399 1
+ 529 14468
+ 688 14485
= 16407 1
+ 529 14467
+ 5325 16409
+ 688 14484
+ 12414 16411
= 16412 12543
spec 13537 2817 13544
refl 16410
law 16415
subst 16413 16409 16289 16414 16416
spec 13537 14467 13544
subst 16408 16410 16290 16417 16418
* 529 16035
+ 4468 16420
* 688 16038
+ 4470 16422
= 16423 1
+ 529 16420
+ 688 16422
= 16426 4475
= 16422 1
* 529 15714
+ 1419 16429
* 688 15717
+ 12780 16431
= 16432 1
+ 5325 16429
+ 12414 16431
= 16435 12543
= 16431 1
+ 1419 12022
+ 12780 15935
= 16439 1
+ 5325 12022
+ 12414 15935
= 16442 12543
refl 16441
law 16444
subst 16443 12022 2817 15945 16445
= 16439 15949
refl 16438
law 16448
subst 16447 1419 5325 12786 16449
subst 16440 16441 14467 16446 16450
* 688 143
+ 12780 691
= 16452 16453
spec 4495 127 4496
spec 16454 4462 16455
subst 16437 16438 14467 16451 16456
refl 16434
law 16458
subst 16436 16429 14467 16457 16459
+ 1 16431
= 16432 16461
refl 16430
law 16463
subst 16462 1419 5325 12786 16464
subst 16433 16434 14468 16460 16465
spec 16454 15714 16455
subst 16428 16430 14468 16466 16467
refl 16425
law 16469
subst 16427 16420 14468 16468 16470
+ 1 16422
= 16423 16472
refl 16421
law 16474
subst 16473 4468 529 4477 16475
subst 16424 16425 16406 16471 16476
spec 4489 16035 4497
subst 16405 16421 16406 16477 16478
subst 16405 16406 16290 16419 16479
refl 16402
law 16481
subst 16404 16397 16290 16480 16482
+ 1 16399
= 16400 16484
refl 16398
law 16486
subst 16485 16397 16290 16480 16487
subst 16401 16402 16291 16483 16488
spec 4626 16036 4633
subst 16288 16398 16291 16489 16490
subst 16288 16291 13638 16396 16491
refl 16285
law 16493
subst 16287 16280 13638 16492 16494
+ 1 16282
= 16283 16496
= 16236 1
* 127 16035
+ 2240 16499
* 142 16038
+ 2242 16501
= 16502 1
+ 127 16499
+ 142 16501
= 16505 143
= 16501 1
* 127 15714
+ 260 16508
* 142 15717
+ 726 16510
= 16511 2101
= 16510 1
* 127 4462
+ 260 16514
* 142 4600
+ 726 16516
= 16517 2101
* 142 4475
+ 12414 558
= 16519 16520
spec 2264 529 2265
spec 16521 529 16522
refl 16515
law 16524
subst 16518 16514 12397 16523 16525
spec 11127 4462 11128
subst 16513 16515 15136 16526 16527
refl 16509
law 16529
subst 16512 16508 15136 16528 16530
spec 11127 15714 11128
subst 16507 16509 16106 16531 16532
refl 16504
law 16534
subst 16506 16499 16106 16533 16535
+ 1 16501
= 16502 16537
refl 16500
law 16539
subst 16538 2240 127 2248 16540
subst 16503 16504 16107 16536 16541
spec 2260 16035 2266
subst 16498 16500 16107 16542 16543
refl 16281
law 16545
subst 16497 16233 16107 16544 16546
subst 16284 16285 16244 16495 16547
spec 15757 16036 15758
subst 16243 16281 16244 16548 16549
subst 16243 16244 16110 16279 16550
refl 16240
law 16552
subst 16242 16234 16110 16551 16553
+ 1 16237
= 16238 16555
refl 16235
law 16557
subst 16556 16233 16107 16544 16558
subst 16239 16240 16111 16554 16559
* 16038 1
+ 558 15755
= 16561 16562
spec 2972 15714 2973
spec 16563 16036 16564
subst 16105 16235 16111 16560 16565
subst 16105 16111 13648 16232 16566
refl 16102
law 16568
subst 16104 16096 13648 16567 16569
+ 1 16099
= 16100 16571
= 16098 1
* 51 16035
+ 861 16574
* 51 16038
+ 861 16576
= 16577 1
+ 51 16574
+ 51 16576
= 16580 275
= 16576 1
* 51 15714
+ 2278 16583
* 51 15717
+ 2280 16585
= 16586 1
+ 127 16583
+ 142 16585
= 16589 143
= 16585 1
+ 2278 15975
+ 2280 15977
= 16593 1
+ 127 15975
+ 142 15977
= 16596 143
refl 16595
law 16598
subst 16597 15975 4462 15989 16599
= 16593 15993
refl 16592
law 16602
subst 16601 2278 127 2286 16603
subst 16594 16595 15714 16600 16604
spec 11170 4462 11171
subst 16591 16592 15714 16605 16606
refl 16588
law 16608
subst 16590 16583 15714 16607 16609
+ 1 16585
= 16586 16611
refl 16584
law 16613
subst 16612 2278 127 2286 16614
subst 16587 16588 16035 16610 16615
spec 11170 15714 11171
subst 16582 16584 16035 16616 16617
refl 16579
law 16619
subst 16581 16574 16035 16618 16620
+ 1 16576
= 16577 16622
refl 16575
law 16624
subst 16623 861 51 11179 16625
subst 16578 16579 16036 16621 16626
spec 11186 16035 11187
subst 16573 16575 16036 16627 16628
refl 16097
law 16630
subst 16572 16095 16036 16629 16631
subst 16101 16102 16042 16570 16632
* 16039 1
+ 55 16561
= 16634 16635
spec 2303 16035 2304
spec 16636 16036 16637
subst 16041 16097 16042 16633 16638
subst 16041 16042 13365 16094 16639
* 16036 13306
* 16039 13310
= 16642 16634
= 13310 1
+ 16035 51
+ 16038 51
= 16646 1
+ 127 15715
spec 10980 15714 10981
+ 127 15778
+ 142 15779
= 16651 143
refl 16650
law 16653
subst 16652 15778 15715 15818 16654
spec 16082 51 16083
subst 16647 16650 16648 16655 16656
subst 16647 16648 16036 16649 16657
= 13310 8034
= 13309 1
* 2175 6977
+ 142 688
* 2175 16662
= 16663 1
+ 6977 6977
+ 16662 16662
= 16666 1
+ 127 15821
+ 688 16662
+ 142 16669
= 16670 143
refl 16668
law 16672
subst 16671 15821 15714 15822 16673
+ 16662 1
= 16675 13609
spec 2897 529 2898
spec 16676 6977 16677
subst 16667 16668 16035 16674 16678
* 51 6977
+ 16680 16680
* 51 16662
+ 16682 16682
= 16683 1
+ 6977 16680
+ 16662 16682
= 16686 16675
= 16682 1
+ 2278 4509
+ 2280 4511
= 16690 1
+ 127 4509
+ 142 4511
= 16693 143
refl 16692
law 16695
subst 16694 4509 529 4517 16696
= 16690 4521
refl 16689
law 16699
subst 16698 2278 127 2286 16700
subst 16691 16692 6977 16697 16701
spec 11170 529 11171
subst 16688 16689 6977 16702 16703
refl 16685
law 16705
subst 16687 16680 6977 16704 16706
+ 1 16682
= 16683 16708
refl 16681
law 16710
subst 16709 16680 6977 16704 16711
subst 16684 16685 16665 16707 16712
spec 2298 6977 2305
subst 16664 16681 16665 16713 16714
subst 16664 16665 16035 16679 16715
* 2175 709
* 2175 13308
= 16718 2296
refl 16717
law 16720
subst 16719 709 6977 15824 16721
* 1 13308
= 13309 16723
refl 13305
law 16725
subst 16724 338 2175 2193 16726
subst 16660 16717 16661 16722 16727
subst 16660 16661 16035 16716 16728
refl 13306
law 16730
subst 16659 13305 16035 16729 16731
subst 16644 16645 16036 16658 16732
refl 16641
law 16734
subst 16643 13306 16036 16733 16735
* 1 13310
= 13311 16737
refl 13307
law 16739
subst 16738 13306 16036 16733 16740
subst 13312 16641 16037 16736 16741
subst 13312 16037 13365 16640 16742
subst 13312 13365 13317 16034 16743
subst 13312 13317 13277 13342 16744
= 11934 13311
refl 142
law 16747
subst 4216 142 709 13338 16748
subst 16746 709 142 16749 16740
subst 13304 13307 13277 16745 16750
= 252 13303
= 1 13302
refl 8495
law 16754
subst 16753 8495 2128 1986 16755
subst 12099 2128 8495 16756 12103
refl 8537
law 16758
subst 16752 8495 2128 16757 16759
subst 11964 8537 13277 16751 16760
subst 13301 2140 13277 16761 1986
= 1 13300
+ 13296 1
+ 1 13296
= 16764 16765
spec 15 4287 1986
spec 16766 3119 16767
refl 13299
law 16769
subst 16763 13299 13295 16768 16770
subst 13298 13299 13277 16762 16771
+ 4287 1
= 16773 13297
= 1 12392
= 1 13296
= 13296 1
* 12262 12262
+ 4549 0
* 16779 16779
= 16780 1
* 2324 1795
* 2324 2140
= 16783 1
* 2323 1795
+ 2852 16785
* 51 2140
* 2323 2140
+ 16787 16788
= 16789 1
+ 1795 16785
+ 2140 16788
= 16792 3104
= 16788 1
+ 2852 2848
* 2175 2140
+ 16787 16796
= 16797 1
+ 1795 2848
+ 2140 16796
= 16800 3104
= 16796 1
+ 16787 16787
= 16803 1
+ 2140 16787
= 16805 3104
spec 56 1795 1986
refl 2856
law 16808
subst 16806 2852 1795 16807 16809
+ 1 16787
= 16803 16811
refl 2853
law 16813
subst 16812 2852 1795 16807 16814
subst 16804 2856 3094 16810 16815
spec 2298 1795 2305
subst 16802 2853 3094 16816 16817
refl 16799
law 16819
subst 16801 2848 3094 16818 16820
+ 1 16796
= 16797 16822
refl 16795
law 16824
subst 16823 2852 1795 16807 16825
subst 16798 16799 13384 16821 16826
spec 2376 1795 2377
subst 16794 16795 13384 16827 16828
refl 16791
law 16830
subst 16793 16785 13384 16829 16831
+ 1 16788
= 16789 16833
refl 16786
law 16835
subst 16834 2852 1795 16807 16836
subst 16790 16791 13385 16832 16837
spec 2391 1795 2392
subst 16784 16786 13385 16838 16839
* 1 2140
= 12392 16841
refl 8456
law 16843
subst 16842 367 2324 2466 16844
subst 12393 16782 13385 16840 16845
subst 16775 8456 13385 16846 16844
* 4600 4600
+ 2128 2128
* 16849 16849
= 16850 1
+ 3094 3094
+ 3136 1
+ 2140 3104
= 16853 16854
+ 3119 5
+ 16856 1
= 16857 3159
all 16858
spec 23 1795 1986
spec 16859 1795 16860
spec 16855 3094 16861
+ 15935 15935
* 2128 16849
+ 16864 16864
= 16865 1
+ 3094 15935
+ 3136 16864
= 16868 16853
* 2128 13539
+ 2140 4492
= 16870 16871
* 2641 8
* 2641 5
* 2641 1
+ 16874 16875
= 16873 16876
all 16877
spec 74 688 1986
spec 16878 688 16879
spec 16872 688 16880
refl 16867
law 16882
subst 16869 15935 3094 16881 16883
+ 1 16864
= 16865 16885
refl 16863
law 16887
subst 16886 15935 3094 16881 16888
subst 16866 16867 16852 16884 16889
* 16849 1
+ 4492 4492
= 16891 16892
+ 2641 5
* 16894 1
+ 16875 59
= 16895 16896
all 16897
spec 80 688 1986
spec 16898 688 16899
spec 16893 4600 16900
subst 16851 16863 16852 16890 16901
subst 16851 16852 13385 16862 16902
* 4600 12262
* 16849 16779
= 16905 16891
= 16779 1
+ 4600 0
add0 4600
law 16909
= 16779 3850
= 4549 1
* 2175 2128
= 16913 1
* 51 2128
+ 16915 16915
= 16916 1
+ 2128 16915
= 16918 13539
spec 56 688 1986
refl 4515
law 16921
subst 16919 4511 688 16920 16922
+ 1 16915
= 16916 16924
refl 4512
law 16926
subst 16925 4511 688 16920 16927
subst 16917 4515 4600 16923 16928
spec 2298 688 2305
subst 16914 4512 4600 16929 16930
* 1 2128
= 4549 16932
refl 1776
law 16934
subst 16933 338 2175 2193 16935
subst 16912 4507 4600 16931 16936
refl 12262
law 16938
subst 16911 1776 4600 16937 16939
subst 16907 16908 4600 16910 16940
refl 16904
law 16942
subst 16906 12262 4600 16941 16943
* 1 16779
= 16780 16945
refl 16778
law 16947
subst 16946 12262 4600 16941 16948
subst 16781 16904 16848 16944 16949
subst 16781 16848 13385 16903 16950
subst 16781 13385 8456 16847 16951
= 252 16780
= 1 4401
= 1 16779
subst 16955 12262 3020 1986 16939
refl 3020
law 16957
subst 16954 3020 12262 16956 16958
subst 16953 12262 3020 16959 16948
subst 16777 16778 8456 16952 16960
refl 4287
law 16962
subst 16776 4287 8456 16961 16963
subst 16775 8456 4287 16964 16844
refl 13295
law 16966
subst 16774 4287 8456 16965 16967
subst 13294 13295 13277 16772 16968
mp 13278 13292 16969
subst 12393 12394 12391 13275 16970
* 1795 2324
* 2140 2324
= 16973 1
* 1795 2323
+ 2928 16975
* 2140 2323
+ 3100 16977
= 16978 1
+ 1795 16975
+ 2140 16977
= 16981 3104
= 16977 1
+ 2928 2919
+ 3100 3098
= 16985 1
+ 1795 2919
+ 2140 3098
= 16988 3104
refl 16987
law 16990
subst 16989 2919 3094 3129 16991
+ 1 3098
= 16985 16993
refl 16984
law 16995
subst 16994 2928 1795 3106 16996
subst 16986 16987 13384 16992 16997
spec 3118 2175 3127
subst 16983 16984 13384 16998 16999
refl 16980
law 17001
subst 16982 16975 13384 17000 17002
+ 1 16977
= 16978 17004
refl 16976
law 17006
subst 17005 2928 1795 3106 17007
subst 16979 16980 13385 17003 17008
spec 3118 2323 3127
subst 16974 16976 13385 17009 17010
= 12389 2950
* 1795 367
refl 17013
law 17014
subst 17012 367 2324 2466 17015
subst 12390 16972 13385 17011 17016
subst 12390 13385 8456 16847 17017
subst 12390 8456 12391 16971 17018
subst 12388 367 208 1986 17019
mp 12373 12386 17020
mp 12371 1986 17021
intro 17022
gen 17023
mp 7549 7576 17024
intro 17025
dne 17026
refl 1796
law 17028
subst 12369 1796 7582 17027 17029
* 7500 1
= 17031 12370
= 1 250
subst 450 17 252 1986 6266
refl 252
law 17035
subst 17033 252 17 17034 17036
refl 7582
law 17038
subst 17032 17 252 17037 17039
subst 12368 7582 1796 17030 17040
= 5479 12367
= 1 7500
refl 7480
law 17044
subst 17043 7480 250 1986 17045
subst 5269 250 7480 17046 5271
refl 12366
law 17048
subst 17042 7480 250 17047 17049
subst 5557 12366 1796 17041 17050
= 1 5484
refl 1700
law 17053
subst 17052 1700 5480 5647 17054
* 64 59
* 5285 69
= 17057 5570
refl 17056
law 17059
subst 17058 59 64 5581 17060
= 12278 5775
refl 12364
law 17063
subst 17062 59 64 5581 17064
subst 12365 17056 268 17061 17065
subst 12365 268 5480 5696 17066
subst 12365 5480 1700 17055 17067
subst 12365 1700 1796 17051 17068
spec 888 59 1986
subst 12363 12364 1796 17069 17070
mp 12292 12352 17071
spec 888 529 1986
mp 12277 17072 17073
refl 59
law 17075
subst 12265 59 529 17074 17076
subst 4251 529 59 17077 11945
subst 12264 59 529 17078 5778
= 1 1776
subst 17080 4459 4462 4534 4532
+ 4462 0
add0 4462
law 17083
= 12262 3850
refl 11967
law 17086
subst 17085 4459 4462 4534 17087
subst 12263 17082 4462 17084 17088
subst 12263 4462 4459 17081 17089
subst 12263 4459 1633 17079 17090
= 1 12262
subst 17092 11967 2641 1986 17087
subst 12261 11967 1633 17091 17093
mp 7462 1986 17094
+ 2641 250
= 17096 1
+ 2128 17
+ 2641 127
= 17099 1
+ 17 2128
+ 127 2641
= 17102 1
+ 17 8495
+ 127 13302
= 17105 1
+ 2844 51
= 17107 7500
= 1 709
refl 148
law 17110
subst 17109 148 127 1986 17111
subst 17108 127 148 17112 17045
= 1 13314
= 13314 1
= 15778 1
+ 17 11037
spec 8019 2889 8020
= 15785 128
= 15784 1
+ 51 142
+ 142 17121
spec 12829 142 12834
= 15796 2844
spec 6995 51 6996
refl 10984
law 17126
subst 17124 8024 17121 17125 17127
+ 4462 1
+ 529 2844
= 17129 17130
spec 2831 142 2832
spec 17131 51 17132
subst 17120 10984 17122 17128 17133
subst 17120 17122 11037 17123 17134
refl 10974
law 17136
subst 17119 10973 11037 17135 17137
+ 15714 1
+ 127 17129
= 17139 17140
spec 3260 2889 3261
spec 17141 51 17142
subst 17116 10974 17117 17138 17143
subst 17116 17117 10893 17118 17144
= 13314 8034
= 13313 1
+ 529 128
= 17148 7002
spec 12832 17 12833
spec 17149 142 17150
= 13313 2844
refl 8488
law 17153
subst 17152 148 528 7016 17154
subst 17147 11857 10892 17151 17155
refl 8489
law 17157
subst 17146 8488 10892 17156 17158
subst 17115 10958 10893 17145 17159
subst 17114 8489 10893 17160 17158
= 17105 128
= 13302 1
= 13302 8034
subst 17164 2231 2889 12082 16755
subst 17163 10973 11037 17135 17165
refl 17104
law 17167
subst 17162 8495 11037 17166 17168
subst 17106 17117 10893 17118 17169
subst 17106 10893 8489 17161 17170
subst 17106 8489 7480 17113 17171
= 128 17105
subst 17173 8495 2128 16757 17168
subst 17103 17104 7480 17172 17174
subst 17103 7480 250 1986 17175
+ 2641 1
+ 1 2641
= 17177 17178
spec 15 2128 1986
spec 17179 17 17180
subst 17100 17101 250 17176 17181
= 17177 17099
refl 17098
law 17184
subst 17183 17 252 17037 17185
subst 17097 17098 250 17182 17186
mp 7464 1986 17187
= 2128 1
+ 7480 17
+ 1 127
= 17191 251
= 971 251
refl 304
law 17194
subst 17193 252 17 17034 17195
subst 17192 250 7480 17046 17196
+ 7500 127
= 1 17198
= 17198 1
+ 8489 17
+ 13314 127
= 17202 1
= 13306 1
= 388 8495
subst 17205 127 148 17112 8498
subst 17204 8473 688 1986 17206
= 1 13306
= 16645 1
+ 17 10893
spec 8019 10892 8020
= 16650 128
refl 11840
law 17213
subst 17212 10958 10893 17145 17214
+ 16035 1
+ 127 17139
= 17216 17217
spec 3260 10892 3261
spec 17218 51 17219
subst 17209 11840 17210 17215 17220
subst 17209 17210 11228 17211 17221
= 13306 8034
= 13305 1
= 16661 1
= 16665 1
= 16668 128
refl 11858
law 17228
subst 17227 11857 10892 17151 17229
spec 7003 528 7004
subst 17226 11858 11227 17230 17231
= 16681 1
= 16685 7001
= 16680 1
= 16689 1
= 16692 128
refl 11881
law 17238
subst 17237 2280 142 12066 17239
= 16689 12070
refl 11878
law 17242
subst 17241 2330 17 2786 17243
subst 17236 11881 528 17240 17244
* 51 128
+ 2278 55
= 17246 17247
spec 6191 17 6192
spec 17248 142 17249
subst 17235 11878 528 17245 17250
refl 11874
law 17252
subst 17234 11870 528 17251 17253
+ 1 16680
= 16681 17255
refl 11871
law 17257
subst 17256 11870 528 17251 17258
subst 17233 11874 11854 17254 17259
spec 2298 528 2305
subst 17225 11871 11854 17260 17261
subst 17225 11854 11227 17232 17262
= 16717 2296
refl 11906
law 17265
subst 17264 148 528 7016 17266
* 1 709
= 13305 17268
refl 8479
law 17270
subst 17269 338 2175 2193 17271
subst 17224 11906 11851 17267 17272
subst 17224 11851 11227 17263 17273
refl 8480
law 17275
subst 17223 8479 11227 17274 17276
subst 17204 11835 11228 17222 17277
subst 17208 8480 11228 17278 17276
+ 10893 17
+ 15715 127
= 17281 1
+ 10892 17
+ 51 17283
+ 15714 127
+ 51 17285
= 17286 275
= 17285 1
+ 2889 17
+ 17 17289
+ 4462 127
+ 127 17291
= 17292 128
= 17291 1
spec 17131 17 17132
subst 17294 8488 11857 17155 17295
subst 17294 11857 10892 17151 17296
refl 17290
law 17298
subst 17293 17289 10892 17297 17299
spec 17141 17 17142
subst 17288 17290 11227 17300 17301
refl 17284
law 17303
subst 17287 17283 11227 17302 17304
+ 15715 1
+ 51 17139
= 17306 17307
spec 2408 10892 2409
spec 17308 17 17309
subst 17282 17284 11228 17305 17310
= 17202 17191
refl 17201
law 17313
subst 17312 8489 10893 17160 17314
subst 17203 17280 11228 17311 17315
subst 17203 11228 8480 17279 17316
subst 17203 8480 688 17207 17317
+ 17107 127
= 17319 17202
refl 127
law 17321
subst 4967 127 148 17112 17322
subst 17320 148 127 17323 17314
subst 17200 17201 688 17318 17324
refl 17190
law 17326
subst 17199 17190 688 17325 17327
subst 17189 17190 304 17197 17328
mp 7465 1986 17329
+ 2128 688
+ 17331 51
= 59 17332
imp 17333 89
all 17334
imp 17335 89
imp 17336 737
spec 17337 1 1986
= 1 7522
subst 17339 7500 249 1986 12858
= 70 556
imp 17341 89
all 17342
imp 17343 89
imp 2699 17344
spec 1046 17 4667
spec 17345 17 17346
mp 329 17347 1986
subst 484 249 7500 17340 17348
mp 7526 17338 17349
subst 4967 127 250 1986 17322
= 70 163
imp 17352 89
all 17353
imp 17354 89
imp 4745 17355
spec 1046 5 4667
spec 17356 5 17357
mp 806 17358 1986
subst 484 250 127 17351 17359
mp 325 17350 17360
intro 17361
intro 17362
gen 17363
mp 1352 17330 17364
intro 17365
mp 7467 17188 17366
intro 17367
mp 7470 17095 17368
intro 17369
mp 7473 12260 17370
intro 17371
mp 12258 12259 17372
intro 17373
intro 17374
mp 7488 1986 1986
intro 17376
intro 17377
mp 7490 1986 17378
intro 17379
dne 17380
mp 7488 17375 17381
intro 17382
mp 7487 1986 1986
intro 17384
intro 17385
mp 7490 1986 17386
intro 17387
dne 17388
mp 7487 17383 17389
intro 17390
mp 7491 17391 1986
mp 12241 1986 17392
intro 17393
gen 17394
mp 7493 1986 17395
intro 17396
dne 17397
mp 12223 1986 17398
intro 17399
gen 17400
mp 7496 12205 17401
intro 17402
dne 17403
intro 17404
imp 2645 2628
spec 17406 1 1986
= 59 17101
imp 17408 89
all 17409
imp 17410 89
= 70 150
imp 17412 89
all 17413
imp 17414 89
imp 17415 484
imp 4745 17416
spec 508 5 2707
spec 17417 688 17418
mp 806 17419 1986
+ 5 688
= 1 17101
= 17101 1
+ 5 8473
= 17104 1
= 8500 7480
subst 17426 17 150 8508 8037
= 1 8489
subst 17428 8484 10890 11015 11013
= 17104 25
refl 17424
law 17431
subst 17430 8473 10960 11207 17432
subst 17425 10961 10890 10970 17433
subst 17425 10890 8484 17429 17434
subst 17425 8484 7507 17427 17435
= 25 17104
refl 688
law 17438
subst 4380 688 8473 8499 17439
subst 17437 8473 688 17440 17432
subst 17423 17424 7507 17436 17441
refl 17421
law 17443
subst 17422 17421 7507 17442 17444
subst 484 7507 17421 17445 1986
mp 17411 17420 17446
mp 2609 17407 17447
+ 7507 5
= 17190 1
+ 8484 5
= 17201 1
= 388 8473
subst 17453 17 150 8508 11942
subst 11833 7166 529 1986 17454
= 1 8480
subst 17456 8477 11225 11921 11919
+ 10890 5
= 17280 1
+ 10889 5
+ 51 17460
= 17284 275
= 17283 1
+ 2233 5
+ 5 17464
= 17290 25
= 17289 1
spec 2892 5 2899
subst 17467 8483 11004 11010 17468
subst 17467 11004 10889 11005 17469
refl 17465
law 17471
subst 17466 17464 10889 17470 17472
spec 10997 5 10998
subst 17463 17465 11224 17473 17474
refl 17461
law 17476
subst 17462 17460 11224 17475 17477
+ 10893 1
+ 51 10995
= 17479 17480
spec 2408 10889 2409
spec 17481 5 17482
subst 17459 17461 11225 17478 17483
= 17201 42
refl 17451
law 17486
subst 17485 8484 10890 11015 17487
subst 17452 17458 11225 17484 17488
subst 17452 11225 8477 17457 17489
subst 17452 8477 529 17455 17490
+ 8500 17
= 17492 17201
subst 17493 150 17 11936 17487
subst 17450 17451 529 17491 17494
= 70 7500
imp 17496 89
all 17497
imp 17498 89
+ 7500 5
= 70 17500
imp 17501 89
all 17502
imp 17503 89
imp 484 17504
imp 17499 17505
spec 1405 7507 3316
spec 17506 5 17507
mp 7484 17508 1986
mp 806 17509 1986
subst 484 17449 529 17495 17510
mp 732 17448 17511
intro 17512
intro 17513
gen 17514
mp 7486 17405 17515
mp 7479 1986 17516
intro 17517
gen 17518
mp 122 7461 17519
intro 17520
dne 17521
intro 17522
all 2611
= 1797 252
all 17406
imp 2609 1350
all 17527
imp 17526 17528
imp 17525 17529
+ 2140 250
= 17531 252
imp 3024 330
all 17533
imp 17534 1352
imp 17532 17535
all 17536
spec 1417 529 1986
spec 17537 142 17538
spec 17530 127 17539
mp 7448 17540 1986
mp 17524 17541 1986
mp 739 17523 17542
intro 17543
mp 387 1986 1986
mp 1563 17545 1986
intro 17546
mp 7099 17544 17547
mp 7117 1986 17548
intro 17549
gen 17550
mp 1565 1986 17551
intro 17552
dne 17553
intro 17554
mp 1566 1986 1986
intro 17556
intro 17557
mp 1568 1986 17558
intro 17559
dne 17560
mp 1566 17555 17561
intro 17562
intro 17545
intro 17564
mp 1568 1986 17565
intro 17566
dne 17567
mp 387 17563 17568
intro 17569
mp 1570 1986 1986
intro 17571
intro 17572
mp 1572 1986 17573
intro 17574
dne 17575
mp 352 17576 2198
mp 1569 17570 17577
intro 17578
mp 7099 17579 17547
mp 7097 1986 17580
intro 17581
gen 17582
mp 1565 1986 17583
intro 17584
dne 17585
intro 17586
mp 1566 17587 17561
intro 17588
mp 387 17589 17568
intro 17590
mp 1569 17591 17577
intro 17592
mp 352 1986 1986
mp 1609 17594 1986
intro 17595
mp 7079 17593 17596
mp 7077 1986 17597
intro 17598
gen 17599
mp 1611 1986 17600
intro 17601
dne 17602
intro 17603
mp 1612 1986 1986
intro 17605
intro 17606
mp 1614 1986 17607
intro 17608
dne 17609
mp 1612 17604 17610
intro 17611
intro 17594
intro 17613
mp 1614 1986 17614
intro 17615
dne 17616
mp 352 17612 17617
intro 17618
mp 1616 1986 1986
intro 17620
intro 17621
mp 1618 1986 17622
intro 17623
dne 17624
mp 352 17625 2198
mp 1615 17619 17626
intro 17627
imp 1534 89
all 17629
spec 1075 1 1986
spec 1074 338 17631
imp 1756 317
imp 1868 17633
imp 6754 17634
imp 728 17635
= 2093 250
= 0 529
imp 346 17638
= 354 688
imp 17640 89
all 17641
imp 17642 89
imp 17643 89
imp 352 17644
imp 17645 89
imp 352 17646
imp 17647 89
imp 17639 17648
imp 17649 89
imp 1855 1574
imp 17650 17651
imp 17637 17652
all 17653
+ 1795 249
= 17655 250
= 0 688
imp 346 17657
= 354 2128
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 352 17663
imp 17664 89
imp 352 17665
imp 17666 89
imp 17658 17667
imp 17668 89
imp 17669 1575
imp 17656 17670
all 17671
all 17672
spec 1580 127 1986
spec 17673 17 17674
spec 17654 5 17675
spec 17636 1 17676
mp 262 17677 1986
mp 1560 17678 1986
mp 1573 17679 1986
mp 1534 17680 1986
subst 1756 1 51 17681 1986
mp 1632 1986 17682
intro 17683
gen 17684
mp 17630 17632 17685
intro 17686
dne 17687
mp 399 17628 17688
intro 17689
intro 17690
intro 17691
intro 17692
gen 17693
gen 17694
gen 17695
mp 1659 7059 17696
intro 17697
= 5198 142
imp 17699 89
all 17700
imp 17701 89
= 881 142
imp 17703 89
all 17704
imp 17705 89
= 940 875
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17706 17711
imp 17712 89
imp 17713 136
imp 17702 17714
= 971 529
imp 17716 89
all 17717
imp 17718 89
= 881 529
imp 17720 89
all 17721
imp 17722 89
= 7131 875
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
imp 17723 17728
imp 17729 89
imp 17730 123
imp 17719 17731
all 17732
spec 991 17 1986
spec 17733 5 17734
spec 17715 1 17735
mp 975 1986 1986
intro 17737
intro 17738
mp 1600 1986 17739
intro 17740
dne 17741
mp 975 17736 17742
mp 987 17743 1986
mp 123 6398 17744
= 971 142
imp 17746 89
all 17747
imp 17748 89
imp 17713 123
imp 17749 17750
spec 17733 1 17734
spec 17751 5 17752
mp 979 1986 1986
intro 17754
intro 17755
mp 986 1986 17756
intro 17757
dne 17758
mp 979 17753 17759
mp 1601 17760 1986
mp 219 17745 17761
intro 17762
intro 17763
gen 17764
gen 17765
gen 17766
mp 1606 17698 17767
intro 17768
+ 939 17
+ 17770 1
= 17771 150
imp 17772 89
all 17773
imp 17774 89
= 1583 17770
imp 17776 89
all 17777
imp 17778 89
s 709
+ 17780 1
+ 1165 127
= 17781 17782
imp 17783 89
all 17784
imp 17785 89
+ 17782 1
= 17787 5
imp 17788 89
all 17789
imp 17790 89
= 17781 5
imp 17792 89
all 17793
imp 17794 89
imp 17791 17795
imp 17786 17796
s 13308
+ 17798 1
= 17799 17
imp 17800 89
all 17801
imp 17802 89
= 17799 5
imp 17804 89
all 17805
imp 17806 89
imp 123 17807
imp 17803 17808
all 17809
+ 412 5
s 150
spec 140 17812 1986
spec 17810 17811 17813
spec 17797 25 17814
= 17812 17811
= 1582 1
imp 17817 17795
spec 125 17812 1986
spec 17818 17811 17819
= 1 17770
s 143
= 940 17822
spec 11 127 1986
spec 17823 5 17824
refl 17811
law 17826
subst 17821 17811 17812 17825 17827
mp 17816 17820 17828
mp 17779 17815 17829
= 7131 142
imp 17831 89
all 17832
imp 17833 89
= 17787 2700
imp 17835 89
all 17836
imp 17837 89
imp 136 17838
imp 17834 17839
= 7147 529
imp 17841 89
all 17842
imp 17843 89
+ 7146 17
+ 17845 1
= 17846 2893
imp 17847 89
all 17848
imp 17849 89
imp 123 17850
imp 17844 17851
all 17852
s 2128
+ 17854 1
= 17855 127
imp 17856 89
all 17857
imp 17858 89
+ 17854 17
+ 17860 1
= 17861 150
imp 17862 89
all 17863
imp 17864 89
imp 123 17865
imp 17859 17866
all 17867
all 17868
spec 159 412 1986
spec 17869 17 17870
spec 17853 5 17871
spec 17840 1 17872
mp 944 17873 1986
mp 123 17874 1986
mp 17775 17830 17875
intro 17876
intro 17877
gen 17878
gen 17879
gen 17880
gen 17881
mp 1593 17769 17882
intro 17883
spec 4824 1 4825
spec 4823 51 17885
+ 260 353
= 3360 17887
imp 17888 89
all 17889
imp 17890 89
imp 17891 89
all 17892
imp 17893 89
+ 726 353
= 3424 17895
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
imp 3495 3431
imp 17902 17903
spec 3460 1 3461
spec 3459 250 17905
spec 17904 51 17906
= 3360 17895
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
all 17912
imp 17913 89
imp 3495 17914
spec 4889 250 4890
spec 17915 1 17916
spec 3588 1 3589
mp 1534 17918 1986
mp 1544 17917 17919
mp 17894 17907 17920
+ 0 51
spec 3 51 1986
= 3415 6499
imp 17924 89
all 17925
imp 17926 89
imp 17927 89
all 17928
imp 17929 89
imp 3582 17930
imp 6730 17931
= 3537 6499
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 3431 17939
imp 6737 17940
all 17941
spec 4962 0 4963
spec 17942 249 17943
spec 17932 51 17944
mp 1560 6767 1986
mp 6765 17945 17946
mp 3480 17947 3586
subst 3438 17922 51 17923 17948
subst 6650 261 250 1986 17949
mp 3472 17921 17950
mp 6650 17886 17951
mp 1531 1986 1986
intro 17953
intro 17954
mp 1533 1986 17955
intro 17956
dne 17957
mp 352 17958 2198
mp 1529 17959 5157
intro 17960
dne 17961
mp 342 17952 17962
mp 387 17963 5010
intro 17964
intro 17965
intro 17966
intro 17967
gen 17968
gen 17969
gen 17970
gen 17971
mp 1581 17884 17972
intro 17973
= 861 1
subst 17975 51 1 2603 11179
+ 249 353
= 3473 17977
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
+ 1137 353
= 3473 17985
imp 17986 89
all 17987
imp 17988 89
imp 17989 89
all 17990
imp 17991 89
imp 3456 17992
imp 3449 17993
+ 1419 1535
+ 161 353
= 17995 17996
imp 17997 89
all 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 3431 18003
imp 3557 18004
all 18005
= 6524 3528
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
* 688 127
+ 18014 1535
= 18015 17996
imp 18016 89
all 18017
imp 18018 89
imp 18019 89
all 18020
imp 18021 89
imp 3431 18022
imp 18013 18023
all 18024
all 18025
all 18006
all 18027
spec 1521 338 1986
spec 18028 5 18029
spec 18026 1 18030
spec 18006 5 18031
spec 17994 1 18032
spec 4889 1 4890
spec 4888 5 18034
= 3360 3528
imp 18036 89
all 18037
imp 18038 89
imp 18039 89
all 18040
imp 18041 89
imp 1756 18042
imp 306 450
= 1060 142
imp 18045 89
all 18046
imp 18047 89
imp 18048 89
imp 618 18049
imp 18050 89
imp 279 18051
imp 18052 89
imp 18044 18053
imp 18054 89
+ 529 456
= 516 18056
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
all 18061
imp 18062 89
imp 18055 18063
all 18064
spec 1240 5 1986
spec 18065 338 18066
spec 18043 1 18067
mp 1534 18068 1986
mp 4887 18035 18069
mp 3431 18033 18070
mp 3431 18071 18070
subst 17984 1 51 1986 18072
subst 3495 861 1 17976 18073
intro 18074
spec 344 1 1986
mp 342 18076 17962
mp 207 18077 1986
mp 317 18075 18078
mp 1544 1986 18079
intro 18080
= 246 1
mul0 0
law 18083
subst 18082 0 1 6433 18084
subst 17984 1 0 1986 18072
subst 3495 246 1 18085 18086
mp 1544 1986 18087
intro 18088
mp 207 18081 18089
intro 18090
dne 18091
intro 18092
gen 18093
gen 18094
mp 1547 17974 18095
intro 18096
+ 1189 689
= 18098 1508
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
all 18103
imp 18104 89
+ 1189 691
= 1507 18106
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
+ 12780 4491
+ 4603 4492
= 18114 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
+ 4603 4491
+ 17 4492
= 18123 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
= 18114 18124
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18131 18138
imp 18122 18139
* 2128 529
+ 18141 16874
+ 127 16875
= 18142 18143
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
+ 127 16874
+ 17 16875
= 18151 18152
imp 18153 89
all 18154
imp 18155 89
imp 18156 89
all 18157
imp 18158 89
= 18142 18152
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18159 18166
imp 18150 18167
all 18168
* 3020 5
+ 142 18170
* 3020 1
+ 127 18172
= 18171 18173
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
all 18178
imp 18179 89
+ 127 18170
+ 17 18172
= 18181 18182
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
all 18187
imp 18188 89
= 18171 18182
imp 18190 89
all 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 18189 18196
imp 18180 18197
all 18198
all 18199
spec 662 142 1986
spec 18200 163 18201
spec 18169 69 18202
spec 18140 70 18203
+ 6294 4491
+ 1422 4492
= 18205 18206
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
all 18211
imp 18212 89
imp 6878 18213
+ 2128 16874
= 18215 18143
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
+ 2649 16874
+ 1137 16875
= 18223 18224
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18222 18231
all 18232
+ 161 18170
+ 1137 18172
= 18234 18235
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18180 18242
all 18243
all 18244
spec 1491 142 1986
spec 18245 127 18246
spec 18233 17 18247
spec 18214 5 18248
mp 699 18249 1986
mp 18113 18204 18250
+ 142 4491
+ 127 4492
= 18252 18253
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
+ 1329 4491
+ 1334 4492
= 18261 18262
imp 18263 89
all 18264
imp 18265 89
imp 18266 89
all 18267
imp 18268 89
imp 18260 18269
+ 529 16874
= 18271 18143
imp 18272 89
all 18273
imp 18274 89
imp 18275 89
all 18276
imp 18277 89
+ 1324 16874
+ 1334 16875
= 18279 18280
imp 18281 89
all 18282
imp 18283 89
imp 18284 89
all 18285
imp 18286 89
imp 18278 18287
all 18288
+ 1329 18170
+ 1334 18172
= 18290 18291
imp 18292 89
all 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18180 18298
all 18299
all 18300
spec 1505 142 1986
spec 18301 5 18302
spec 18289 1 18303
spec 18270 17 18304
mp 708 18305 1986
mp 18105 18251 18306
intro 18307
intro 18308
gen 18309
gen 18310
gen 18311
gen 18312
gen 18313
mp 1522 18097 18314
intro 18315
+ 5325 689
+ 5432 691
= 18317 18318
imp 18319 89
all 18320
imp 18321 89
imp 18322 89
all 18323
imp 18324 89
+ 12414 4491
+ 4577 4492
= 18326 18327
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
* 688 1137
+ 5325 18335
= 18336 18318
imp 18337 89
all 18338
imp 18339 89
spec 18332 69 1986
* 529 69
+ 1329 18342
* 529 70
+ 1334 18344
= 18343 18345
spec 18338 70 1986
= 18336 1
* 17 542
* 127 6879
= 18350 1
* 17 543
* 127 6890
= 18353 1
* 1 1324
+ 18355 1334
* 688 163
+ 5432 18357
= 1 18358
= 18358 1
+ 1334 18355
+ 1 5432
= 5434 18362
spec 15 1334 1986
spec 18363 18355 18364
= 18358 5434
= 18357 1
* 529 265
* 688 5286
= 18369 1
* 1 1422
* 5 18014
= 18372 59
spec 4612 17 4613
refl 18371
law 18375
subst 18373 1422 1324 18374 18376
* 4636 17
* 6917 1
* 5 691
= 18379 18380
spec 85 529 5573
spec 18381 17 18382
* 533 17
* 689 127
= 18385 263
refl 18384
law 18387
subst 18386 533 4636 6933 18388
= 1 18385
* 689 1
* 688 59
= 18391 18392
* 4491 1
* 2128 59
= 18394 18395
all 18396
spec 86 529 1986
spec 18397 1 18398
spec 18393 17 18399
subst 18390 18384 18368 18400 18388
subst 18370 18384 18378 18389 18401
subst 18370 18378 18371 18383 18402
subst 18370 18371 18355 18377 18403
= 18357 691
refl 18344
law 18406
subst 18405 70 265 5390 18407
subst 18367 18368 18355 18404 18408
refl 18345
law 18410
subst 18366 18344 18355 18409 18411
subst 18360 18361 18356 18365 18412
subst 18359 18345 18356 18413 18411
* 17 6915
+ 6917 142
* 127 18416
= 18417 1
* 17 4636
+ 18419 1334
* 127 6917
+ 18421 5432
= 18422 18362
= 18421 1
* 265 529
* 5286 1
* 5 456
= 18426 18427
spec 85 17 5573
spec 18428 529 18429
* 70 529
* 163 688
= 18432 4529
refl 18431
law 18434
subst 18433 70 265 5390 18435
= 1 18432
* 142 59
= 6277 18438
all 18439
spec 86 17 1986
spec 18440 1 18441
spec 5588 529 18442
subst 18437 18431 18419 18443 18435
subst 18424 18431 18425 18436 18444
subst 18424 18425 18355 18430 18445
refl 18420
law 18447
subst 18423 18419 18355 18446 18448
* 127 6918
+ 18421 456
= 18450 18451
spec 2772 4636 2773
spec 18452 127 18453
subst 18418 18420 18356 18449 18454
= 18353 456
refl 18352
law 18457
subst 18456 543 6915 6937 18458
subst 18354 18415 18356 18455 18459
subst 18354 18356 18345 18414 18460
= 18350 456
refl 18349
law 18463
subst 18462 542 543 1986 18464
subst 18351 18352 18345 18461 18465
* 5 1324
+ 18467 1329
= 1 18350
* 17 6981
+ 6978 529
* 127 18471
= 18472 1
* 17 6973
+ 18474 1329
* 127 6978
+ 18476 5325
+ 1 5325
= 18477 18478
= 18476 1
* 5285 529
* 17 456
= 5712 18482
spec 5589 17 5590
spec 18483 529 18484
* 69 529
* 1137 688
= 18487 4529
refl 18486
law 18489
subst 18488 69 5285 5373 18490
= 1 18487
* 127 70
= 1292 18493
spec 18440 5 18441
spec 18494 529 18495
subst 18492 18486 18474 18496 18490
subst 18480 18486 18481 18491 18497
subst 18480 18481 18467 18485 18498
refl 18475
law 18500
subst 18479 18474 18467 18499 18501
* 127 6983
+ 18476 456
= 18503 18504
spec 2772 6973 2773
spec 18505 142 18506
subst 18473 18475 18468 18502 18507
subst 18462 542 6981 7029 18464
subst 18351 18470 18468 18508 18509
subst 18469 18349 18468 18510 18464
+ 1329 18467
= 5327 18478
spec 15 1329 1986
spec 18513 18467 18514
= 18336 5327
= 18335 1
* 529 5285
* 688 1334
= 18519 1
* 5 1422
* 17 18014
= 18522 70
refl 18521
law 18524
subst 18523 1422 1324 18374 18525
* 6973 17
* 6978 1
* 17 691
= 18528 18529
spec 5589 529 5590
spec 18530 17 18531
* 530 17
* 6294 127
= 18534 263
refl 18533
law 18536
subst 18535 530 6973 7010 18537
= 1 18534
* 688 70
= 6295 18540
spec 18397 5 18398
spec 18541 17 18542
subst 18539 18533 18518 18543 18537
subst 18520 18533 18527 18538 18544
subst 18520 18527 18521 18532 18545
subst 18520 18521 18467 18526 18546
= 18335 691
refl 18342
law 18549
subst 18548 69 5285 5373 18550
subst 18517 18518 18467 18547 18551
refl 18343
law 18553
subst 18516 18342 18467 18552 18554
subst 18348 18512 18468 18515 18555
subst 18348 18468 18349 18511 18556
subst 18348 18349 18345 18466 18557
mp 18346 18347 18558
intro 18559
mp 18340 18341 18560
intro 18561
mp 18334 1986 18562
intro 18563
gen 18564
mp 546 1986 18565
intro 18566
dne 18567
mp 18325 1986 18568
intro 18569
gen 18570
mp 549 1986 18571
intro 18572
dne 18573
intro 18574
gen 18575
gen 18576
gen 18577
gen 18578
mp 1506 18316 18579
intro 18580
+ 1419 18335
= 18582 18106
imp 18583 89
all 18584
imp 18585 89
spec 18120 69 1986
+ 161 18342
+ 1137 18344
= 18588 18589
spec 18584 70 1986
= 18582 1
* 542 17
* 6879 127
= 18594 1
* 543 17
* 6890 127
= 18597 1
+ 1189 18357
= 1 18599
= 18599 1
+ 1 18357
= 18599 18602
spec 5363 17 5364
refl 18589
law 18605
subst 18603 1137 1334 18604 18606
subst 18601 18345 18361 18412 18607
subst 18601 18361 18356 18365 18608
subst 18600 18589 18356 18609 18606
* 6915 17
* 18416 127
= 18612 1
+ 18378 1137
* 6917 127
+ 18615 1189
= 18616 1
+ 18355 1137
* 127 688
* 5 18619
+ 18620 1189
+ 18620 1
= 18621 18622
refl 18618
law 18624
subst 18623 1137 1334 18604 18625
+ 1 1189
= 18616 18627
= 18615 1
subst 18629 18371 18355 18377 18383
refl 18614
law 18631
subst 18628 18378 18355 18630 18632
subst 18617 18618 18356 18626 18633
* 18416 1
+ 18379 558
= 18635 18636
* 17 2128
+ 18638 5
* 18639 1
* 18638 1
+ 18641 59
= 18640 18642
all 18643
spec 80 4636 1986
spec 18644 127 18645
spec 18637 17 18646
subst 18613 18614 18356 18634 18647
= 18597 263
refl 18596
law 18650
subst 18649 543 6915 6937 18651
subst 18598 18611 18356 18648 18652
subst 18598 18356 18589 18610 18653
= 18594 263
refl 18593
law 18656
subst 18655 542 543 1986 18657
subst 18595 18596 18589 18654 18658
= 1 18594
* 6981 17
* 18471 127
= 18662 1
+ 18527 161
* 6978 127
+ 18665 1419
= 18666 1
+ 18467 161
* 17 18619
+ 18669 1419
+ 18669 1
= 18670 18671
spec 12792 17 12793
refl 18668
law 18674
subst 18672 161 1329 18673 18675
+ 1 1419
= 18666 18677
= 18665 1
subst 18679 18521 18467 18526 18532
refl 18664
law 18681
subst 18678 18527 18467 18680 18682
subst 18667 18668 18468 18676 18683
* 18471 1
+ 18528 533
= 18685 18686
* 127 2128
+ 18688 5
* 18689 1
* 18688 1
+ 18691 59
= 18690 18692
all 18693
spec 80 6973 1986
spec 18694 142 18695
spec 18687 17 18696
subst 18663 18664 18468 18684 18697
subst 18655 542 6981 7029 18657
subst 18595 18661 18468 18698 18699
subst 18660 18593 18468 18700 18657
+ 1 18335
= 18582 18702
refl 18588
law 18704
subst 18703 161 1329 18673 18705
subst 18592 18343 18512 18555 18706
subst 18592 18512 18468 18515 18707
subst 18592 18468 18593 18701 18708
subst 18592 18593 18589 18659 18709
mp 18590 18591 18710
intro 18711
mp 18586 18587 18712
intro 18713
mp 18122 1986 18714
intro 18715
gen 18716
mp 546 1986 18717
intro 18718
dne 18719
mp 18113 1986 18720
intro 18721
gen 18722
mp 549 1986 18723
intro 18724
dne 18725
intro 18726
gen 18727
gen 18728
gen 18729
gen 18730
mp 1492 18581 18731
intro 18732
imp 618 1477
all 18734
all 18735
= 7 6
imp 18737 89
all 18738
imp 18739 89
= 7 183
imp 18741 89
all 18742
imp 18743 89
imp 18744 1477
spec 18735 208 1986
spec 18745 1 18746
spec 107 208 1986
mp 18740 18747 18748
gen 18749
intro 18750
all 18745
imp 18735 18752
all 18753
= 7 0
imp 18755 89
all 18756
imp 18757 89
imp 18758 1477
all 18759
ind 18735
spec 196 1 1986
= 184 0
imp 18763 89
all 18764
imp 18765 89
imp 112 201
imp 18766 18767
= 980 17
imp 18769 89
all 18770
imp 18771 89
= 980 5
imp 18773 89
all 18774
imp 18775 89
imp 123 18776
imp 18772 18777
all 18778
spec 140 208 1986
spec 18779 0 18780
spec 18768 1 18781
mp 18758 18782 1986
spec 112 1 1986
mp 112 18783 18784
mp 195 18762 18785
intro 18786
dne 18787
intro 18788
gen 18789
mp 18760 18761 18790
imp 6826 89
imp 813 4738
imp 18793 89
imp 18794 89
all 18795
spec 1039 17 1986
mp 18792 18797 1986
= 529 250
= 142 252
imp 18800 89
imp 18799 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
= 688 250
= 529 252
imp 18811 89
imp 18810 18812
imp 18813 89
imp 18814 89
all 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
= 2128 250
= 688 252
imp 18822 89
imp 18821 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 18828 89
all 18829
imp 18830 89
= 2641 250
= 2128 252
imp 18833 89
imp 18832 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18839 89
all 18840
imp 18841 89
= 17 250
imp 18843 18834
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
all 18849
= 4636 250
imp 329 2646
all 18852
= 6917 252
= 127 250
= 2641 252
imp 18856 89
imp 18855 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
all 18863
imp 18864 89
imp 18854 18865
imp 18853 18866
= 7 2128
imp 18868 89
all 18869
imp 18870 89
= 7 2641
imp 18872 89
all 18873
imp 18874 89
imp 18875 1477
spec 18876 1 1986
= 128 2128
imp 18878 89
all 18879
imp 18880 89
= 143 5
imp 18882 89
all 18883
imp 18884 89
imp 18885 201
imp 1252 18886
spec 18779 17 18780
spec 18887 688 18888
= 7 1422
imp 18890 89
all 18891
imp 18892 89
= 383 142
imp 18894 89
all 18895
imp 18896 89
= 383 529
imp 18898 89
all 18899
imp 18900 89
s 2330
+ 18902 1
= 18903 530
imp 18904 89
all 18905
imp 18906 89
imp 123 18907
imp 279 18908
imp 18901 18909
= 383 688
imp 18911 89
all 18912
imp 18913 89
= 18903 689
imp 18915 89
all 18916
imp 18917 89
imp 123 18918
imp 279 18919
imp 18914 18920
all 18921
= 383 127
imp 18923 89
all 18924
imp 18925 89
= 18903 163
imp 18927 89
all 18928
imp 18929 89
imp 123 18930
imp 279 18931
imp 18926 18932
all 18933
all 18934
spec 956 51 1986
spec 18935 127 18936
spec 18922 1 18937
spec 18910 1 18938
imp 771 4967
imp 736 18940
all 18941
imp 18942 89
imp 18897 18943
mp 18897 1986 1986
intro 18945
intro 18946
mp 18944 1986 18947
intro 18948
dne 18949
mp 18897 18939 18950
imp 2171 283
imp 112 18952
spec 225 0 1986
spec 18953 1 18954
mp 112 18955 18784
= 688 0
= 1189 1
* 127 456
* 142 556
= 18960 1
* 127 0
* 127 18962
* 142 0
* 142 18964
= 18965 1
mul0 127
law 18967
= 18965 558
refl 18963
law 18970
subst 18969 18962 0 18968 18971
subst 18966 18962 0 18968 18972
* 142 558
= 18974 18965
subst 18975 0 1 6433 18971
subst 18961 18963 0 18973 18976
= 558 18960
= 1 556
refl 456
law 18980
subst 18979 456 17 1986 18981
subst 450 17 456 18982 6266
refl 18959
law 18984
subst 18978 456 17 18983 18985
subst 18958 18959 0 18977 18986
= 1 1189
refl 1137
law 18989
subst 18988 1137 688 1986 18990
subst 17189 1137 0 18987 18991
mp 18957 1986 18992
intro 18993
refl 0
law 18995
subst 206 0 1 1986 18996
mp 206 18994 18997
intro 18998
mp 2171 18956 18999
mp 283 18951 19000
spec 107 1 1986
mp 107 19001 19002
subst 18893 55 1 7244 19003
subst 201 456 17 1986 19004
mp 434 18889 19005
+ 2278 1
= 19007 1189
imp 19008 89
all 19009
imp 19010 89
= 128 2278
imp 19012 89
all 19013
imp 19014 89
= 143 2280
imp 19016 89
all 19017
imp 19018 89
+ 2280 1
= 19020 5
imp 19021 89
all 19022
imp 19023 89
imp 19024 18885
imp 19019 19025
= 2844 17
imp 19027 89
all 19028
imp 19029 89
= 2844 5
imp 19031 89
all 19032
imp 19033 89
imp 123 19034
imp 19030 19035
all 19036
spec 140 17 1986
spec 19037 2330 19038
spec 19026 1137 19039
= 17 2330
imp 4356 18885
spec 125 17 1986
spec 19042 2330 19043
= 1 2278
refl 2330
law 19046
subst 19045 2330 17 2786 19047
mp 19041 19044 19048
mp 19015 19040 19049
+ 1189 1
= 19051 1189
imp 19052 89
all 19053
imp 19054 89
= 19020 4603
imp 19056 89
all 19057
imp 19058 89
+ 4603 1
= 19060 5
imp 19061 89
all 19062
imp 19063 89
imp 19064 19024
imp 19059 19065
+ 4509 1
= 19067 17
imp 19068 89
all 19069
imp 19070 89
= 19067 5
imp 19072 89
all 19073
imp 19074 89
imp 123 19075
imp 19071 19076
all 19077
spec 140 2330 1986
spec 19078 1137 19079
spec 19066 1137 19080
= 128 127
imp 19082 89
all 19083
imp 19084 89
= 275 529
imp 19086 89
all 19087
imp 19088 89
= 19020 530
imp 19090 89
all 19091
imp 19092 89
imp 18885 19093
imp 19089 19094
= 275 688
imp 19096 89
all 19097
imp 19098 89
+ 2330 1
= 19100 689
imp 19101 89
all 19102
imp 19103 89
imp 123 19104
imp 19099 19105
all 19106
= 19100 163
imp 19108 89
all 19109
imp 19110 89
imp 123 19111
imp 455 19112
all 19113
all 19114
spec 172 51 1986
spec 19115 127 19116
spec 19107 17 19117
spec 19095 17 19118
imp 802 283
imp 352 19120
imp 123 283
imp 279 19122
all 19123
spec 140 51 1986
spec 19124 338 19125
spec 19121 127 19126
spec 117 51 1986
mp 352 19127 19128
mp 18897 19129 18950
mp 1248 19119 19130
spec 107 17 1986
mp 19085 19131 19132
mp 19011 19081 19133
= 1137 1137
imp 18958 19064
spec 125 1137 1986
spec 19136 1137 19137
mp 19135 19138 18990
mp 19055 19134 19139
mp 19011 19050 19140
subst 18885 1137 688 1986 19141
mp 18881 19006 19142
mp 18871 18877 19143
spec 1476 529 19144
spec 18867 5 19145
= 70 2641
imp 19147 89
all 19148
imp 19149 89
imp 3024 1350
all 19151
imp 19152 1352
imp 19150 19153
spec 1460 1 1986
spec 1459 688 19155
spec 19154 529 19156
* 1 260
= 19158 688
spec 2607 260 1986
* 5 726
= 19161 1
= 558 1189
subst 19163 17 456 18982 18990
subst 18961 1137 688 1986 19164
= 1 18960
* 127 263
* 142 5297
= 19168 1
* 263 127
* 5297 1
* 5 558
= 19171 19172
spec 85 127 5573
spec 19173 127 19174
* 456 127
* 556 142
= 19177 2308
refl 19176
law 19179
subst 19178 456 263 5365 19180
= 1 19177
* 530 1
* 529 59
= 19183 19184
all 19185
spec 86 127 1986
spec 19186 1 19187
spec 18439 127 19188
subst 19182 19176 19167 19189 19180
subst 19169 19176 19170 19181 19190
subst 19169 19170 19158 19175 19191
= 18960 558
subst 19193 456 263 5365 18985
subst 18961 19167 19158 19192 19194
subst 19166 18959 19158 19195 18985
subst 19162 18959 688 19165 19196
mp 19159 19160 19197
intro 19198
mp 2609 19157 19199
mp 17526 19200 1986
mp 2630 19146 19201
= 142 208
imp 19203 89
all 19204
spec 213 127 1986
spec 2172 127 2173
imp 283 283
imp 4796 19208
spec 19124 51 19125
spec 19209 127 19210
mp 4796 19211 4801
mp 1248 19212 19130
mp 1248 19207 19213
subst 4967 127 0 1986 17322
mp 1548 19214 19215
intro 19216
mp 6282 19206 19217
= 6917 249
* 6917 208
* 249 208
= 19220 19221
* 18638 208
* 260 208
= 19223 19224
= 18638 260
imp 19225 19226
* 127 2641
* 19228 208
= 19229 236
= 19228 5
imp 19230 19231
all 19232
spec 244 6917 1986
spec 19233 249 19234
spec 19227 1 19235
* 260 1
= 18641 19237
* 18638 529
= 19239 1
* 556 688
* 249 142
* 1422 2128
= 19243 1
* 142 2128
= 19245 1
* 142 249
* 529 260
= 19248 1
* 17 1329
* 260 529
= 1 19251
= 19237 18959
spec 18440 17 18441
spec 19253 142 19254
refl 19242
law 19256
subst 19252 19242 19250 19255 19257
* 17 161
* 127 1419
= 19260 456
refl 19259
law 19262
subst 19261 161 1329 18673 19263
* 1329 17
* 127 533
= 7779 19266
spec 18440 142 18441
spec 19267 17 19268
* 161 17
* 1419 127
= 19271 263
refl 19270
law 19273
subst 19272 161 1329 18673 19274
= 1 19271
* 1419 1
* 529 456
= 19277 19278
all 18393
spec 86 142 1986
spec 19280 17 19281
spec 19279 17 19282
subst 19276 19270 19247 19283 19274
subst 19249 19270 19265 19275 19284
subst 19249 19265 19259 19269 19285
subst 19249 19259 19250 19264 19286
subst 19249 19250 19242 19258 19287
= 529 208
imp 19289 89
all 19290
spec 213 142 1986
spec 2172 142 2173
spec 19209 142 19210
mp 4796 19294 4801
spec 19121 142 19126
mp 352 19296 19128
imp 771 4216
imp 732 19298
all 19299
imp 19300 89
imp 18901 19301
mp 18901 1986 1986
intro 19303
intro 19304
mp 19302 1986 19305
intro 19306
dne 19307
mp 18901 19297 19308
mp 19089 19295 19309
mp 19089 19293 19310
subst 4216 142 0 1986 16748
mp 6742 19311 19312
intro 19313
mp 6284 19292 19314
= 19245 19248
* 19245 208
* 19248 208
= 19317 19318
* 529 2641
* 19320 208
* 688 726
* 19322 208
= 19321 19323
= 19320 19322
imp 19324 19325
* 688 3020
* 19327 208
= 19328 236
= 19327 5
imp 19329 19330
all 19331
spec 244 19245 1986
spec 19332 19248 19333
spec 19326 1 19334
* 19320 1
* 19322 1
= 19336 19337
* 19320 688
= 19339 1
* 4603 2128
* 19248 529
* 4605 2641
= 19343 1
* 2641 2128
* 3020 2641
= 19346 1
= 2140 1
* 1419 1419
* 12780 12780
= 19350 1
* 127 1796
* 127 19352
* 19322 688
= 1 19354
= 19354 1
* 127 5325
* 19357 529
* 142 12414
* 19359 688
= 19360 1
* 5325 529
* 127 19362
* 12414 688
* 142 19364
= 19365 558
* 142 691
= 12572 19367
spec 19186 529 19187
spec 19368 529 19369
refl 19363
law 19371
subst 19366 19362 19352 19370 19372
* 19359 1
* 142 12572
= 19374 19375
spec 19186 5325 19187
spec 19376 529 19377
subst 19361 19363 19353 19373 19378
= 19354 4529
= 19322 1
* 142 12780
= 19382 558
refl 19260
law 19384
subst 19383 1419 5325 12786 19385
* 5325 127
spec 19368 127 19369
* 12780 142
= 19389 2308
refl 19271
law 19391
subst 19390 1419 5325 12786 19392
= 1 19389
* 12780 1
* 688 558
= 19395 19396
spec 18397 127 18398
spec 19397 127 19398
subst 19394 19271 19248 19399 19392
subst 19381 19271 19387 19393 19400
subst 19381 19387 19260 19388 19401
subst 19381 19260 19357 19386 19402
refl 19342
law 19404
subst 19380 19248 19357 19403 19405
subst 19356 19358 19353 19379 19406
subst 19355 19342 19353 19407 19405
* 5325 5325
* 12414 12414
= 19410 1
* 529 5325
* 127 19412
* 688 12414
* 142 19414
= 19415 558
= 19414 1
* 1419 529
* 12780 688
= 19419 4529
refl 19418
law 19421
subst 19420 1419 5325 12786 19422
= 1 19419
spec 19397 529 19398
subst 19424 19418 19412 19425 19422
subst 19417 19418 19362 19423 19426
subst 19417 19362 19352 19370 19427
refl 19413
law 19429
subst 19416 19412 19352 19428 19430
spec 19368 5325 19369
subst 19411 19413 19353 19431 19432
* 5325 1419
* 12414 12780
= 19435 12572
refl 19434
law 19437
subst 19436 1419 5325 12786 19438
* 1 12780
= 19350 19440
refl 19349
law 19442
subst 19441 1419 5325 12786 19443
subst 19351 19434 19409 19439 19444
subst 19351 19409 19353 19433 19445
subst 19351 19353 19342 19408 19446
= 252 19350
= 1 12780
refl 1419
law 19450
subst 19449 1419 688 1986 19451
subst 4380 688 1419 19452 17439
subst 19448 1419 688 19453 19443
subst 19348 19349 19342 19447 19454
subst 19347 1795 19342 19455 1986
* 1 2641
= 19457 19346
= 1 4605
refl 4603
law 19460
subst 19459 4603 2641 1986 19461
refl 19345
law 19463
subst 19458 2641 4603 19462 19464
subst 19344 19345 19342 19456 19465
* 142 12575
= 1 19343
* 4577 2128
* 529 691
= 12656 19470
spec 19280 529 19281
spec 19471 2128 19472
= 19343 19457
refl 19341
law 19475
subst 19474 4603 4577 4614 19476
subst 19344 19469 19467 19473 19477
subst 19468 19341 19467 19478 19476
* 142 18141
* 2641 688
* 529 19481
= 19482 533
= 16875 19457
spec 66 2128 1986
spec 19484 529 19485
refl 19480
law 19487
subst 19483 18141 12575 19486 19488
* 529 16875
= 19336 19490
spec 19280 2128 19281
spec 19491 529 19492
subst 19340 19480 19467 19489 19493
subst 19340 19467 19341 19479 19494
subst 19340 19341 19342 19466 19495
subst 19338 529 208 1986 19496
mp 19319 19335 19497
mp 19316 1986 19498
intro 19499
gen 19500
mp 19291 19315 19501
intro 19502
dne 19503
subst 19246 19247 19242 19288 19504
= 16932 19245
= 1 1422
refl 556
law 19508
subst 19507 556 127 1986 19509
refl 18619
law 19511
subst 19506 127 556 19510 19512
subst 19244 18619 19242 19505 19513
* 5 12414
= 1 19243
* 5297 688
* 1324 1
* 17 533
= 19518 19519
spec 5589 142 5590
spec 19520 688 19521
= 19243 16932
spec 12792 5 12793
refl 19241
law 19525
subst 19523 556 5297 19524 19526
subst 19244 19517 19515 19522 19527
subst 19516 19241 19515 19528 19526
* 5 12780
* 17 18141
= 19531 70
= 4492 16932
spec 66 688 1986
spec 19533 142 19534
refl 19530
law 19536
subst 19532 12780 12414 19535 19537
* 17 4492
= 18641 19539
spec 5589 688 5590
spec 19540 142 19541
subst 19240 19530 19515 19538 19542
subst 19240 19515 19241 19529 19543
subst 19240 19241 19242 19514 19544
subst 19238 142 208 1986 19545
mp 19222 19236 19546
mp 19219 1986 19547
intro 19548
gen 19549
mp 19205 19218 19550
intro 19551
dne 19552
mp 18851 19202 19553
= 3020 250
imp 19555 18857
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
= 4401 250
= 3020 252
imp 19565 89
imp 19564 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
* 6294 6294
= 3020 19575
imp 19576 18857
imp 19577 89
imp 19578 89
all 19579
imp 19580 89
spec 19572 530 1986
* 530 530
= 2641 19583
imp 19584 18834
imp 19585 89
spec 19579 1 1986
= 4605 1
* 529 1422
* 688 18014
= 19590 1
* 529 250
* 529 19592
* 688 249
* 688 19594
= 19595 1
* 5 1796
* 5 19597
= 1 19575
= 19575 1
* 6973 6973
* 6978 6978
= 19602 1
* 529 6973
* 5 19604
* 688 6978
* 17 19606
= 19607 70
= 19606 1
* 6973 529
spec 18530 529 18531
* 530 529
* 6294 688
= 19613 4529
refl 19612
law 19615
subst 19614 530 6973 7010 19616
= 1 19613
spec 18541 529 18542
subst 19618 19612 19604 19619 19616
subst 19609 19612 19610 19617 19620
subst 19609 19610 19597 19611 19621
refl 19605
law 19623
subst 19608 19604 19597 19622 19624
spec 18530 6973 18531
subst 19603 19605 19598 19625 19626
* 6973 530
* 6978 6294
= 19629 18528
refl 19628
law 19631
subst 19630 530 6973 7010 19632
* 1 6294
= 19575 19634
refl 19583
law 19636
subst 19635 530 6973 7010 19637
subst 19600 19628 19601 19633 19638
subst 19600 19601 19598 19627 19639
subst 19599 19583 19598 19640 19637
* 5 6973
* 529 19642
* 17 6978
* 688 19644
= 19645 1
* 530 6973
* 6294 6978
* 1 6978
= 19648 19649
refl 19647
law 19651
subst 19650 530 6973 7010 19652
= 1 19648
spec 18541 6973 18542
subst 19654 19647 19643 19655 19652
subst 19646 19647 19601 19653 19656
subst 19646 19601 19605 19626 19657
subst 19646 19605 19598 19625 19658
= 19595 691
= 19594 1
* 5 530
* 17 6294
= 19663 70
refl 19662
law 19665
subst 19664 530 6973 7010 19666
* 6973 5
spec 18530 5 18531
* 530 5
* 6294 17
= 19671 265
refl 19670
law 19673
subst 19672 530 6973 7010 19674
= 1 19671
spec 18541 5 18542
subst 19676 19670 19592 19677 19674
subst 19661 19670 19668 19675 19678
subst 19661 19668 19662 19669 19679
subst 19661 19662 19642 19667 19680
refl 19593
law 19682
subst 19660 19592 19642 19681 19683
subst 19596 19643 19598 19659 19684
subst 19596 19598 19583 19641 19685
* 688 691
= 19687 19595
subst 450 17 250 1986 6266
subst 19688 250 17 19689 19683
subst 19591 19593 19583 19686 19690
= 691 19590
= 1 18014
refl 1422
law 19694
subst 19693 1422 142 1986 19695
subst 4216 142 1422 19696 16748
refl 19589
law 19698
subst 19692 1422 142 19697 19699
subst 19588 19589 19583 19691 19700
subst 12261 4603 19583 19701 19462
mp 19584 1986 19702
mp 18833 19703 1986
intro 19704
mp 19586 19587 19705
intro 19706
mp 19581 19582 19707
intro 19708
intro 19709
mp 18833 1986 1986
intro 19711
intro 19712
mp 18844 1986 19713
intro 19714
dne 19715
mp 18833 19710 19716
intro 19717
mp 18843 1986 1986
intro 19719
intro 19720
mp 18844 1986 19721
intro 19722
dne 19723
mp 18843 19718 19724
intro 19725
mp 18845 19726 1986
mp 19574 1986 19727
intro 19728
gen 19729
mp 18847 1986 19730
intro 19731
dne 19732
mp 19563 1986 19733
intro 19734
gen 19735
mp 18850 19554 19736
intro 19737
dne 19738
mp 18842 1986 19739
intro 19740
gen 19741
mp 496 1986 19742
intro 19743
dne 19744
intro 19745
= 456 1324
imp 19747 89
all 19748
imp 19749 89
imp 497 89
spec 2591 17 2592
imp 771 450
imp 325 19753
all 19754
imp 19755 89
imp 18926 19756
mp 18926 1986 1986
intro 19758
intro 19759
mp 19757 1986 19760
intro 19761
dne 19762
mp 18926 19752 19763
subst 450 17 51 1986 6266
mp 1561 19764 19765
intro 19766
= 456 688
imp 19768 89
all 19769
imp 19770 89
spec 2611 17 1986
mp 19771 19772 1986
mp 1310 19773 1986
mp 6826 19767 19774
intro 19775
imp 19750 1310
imp 1310 19750
imp 19778 89
imp 19777 19779
= 59 18619
imp 19781 89
all 19782
imp 19783 89
imp 19784 732
imp 732 19784
imp 19786 89
imp 19785 19787
imp 19788 89
imp 1390 19789
imp 806 737
all 19791
= 59 161
imp 19793 89
all 19794
imp 19795 89
imp 19796 806
imp 806 19796
imp 19798 89
imp 19797 19799
imp 19800 89
imp 19792 19801
all 19802
spec 1398 5 1986
spec 19803 142 19804
spec 19790 17 19805
mp 18942 1986 1986
intro 19807
intro 19808
mp 18944 1986 19809
intro 19810
dne 19811
spec 18941 1 19812
mp 325 19813 1986
mp 771 19814 1986
subst 325 1 127 19815 1986
mp 1102 1986 19816
intro 19817
dne 19818
intro 19819
intro 19820
gen 19821
mp 332 19806 19822
mp 19777 1986 1986
intro 19824
intro 19825
mp 19780 19823 19826
intro 19827
dne 19828
mp 19750 19829 1986
mp 1310 19776 19830
intro 19831
dne 19832
mp 497 1986 19833
intro 19834
mp 497 1986 1986
intro 19836
mp 19751 19835 19837
intro 19838
dne 19839
intro 19840
* 17 252
= 19842 5297
spec 19748 252 1986
= 1 1324
= 127 208
imp 19846 89
all 19847
spec 213 17 1986
spec 2172 17 2173
spec 19209 17 19210
mp 4796 19851 4801
spec 19121 17 19126
mp 352 19853 19128
mp 18926 19854 19763
mp 455 19852 19855
mp 455 19850 19856
subst 450 17 0 1986 6266
mp 1607 19857 19858
intro 19859
mp 1301 19849 19860
* 127 250
= 1324 19862
* 1324 208
* 19862 208
= 19864 19865
* 18619 208
* 19247 208
= 19867 19868
= 18619 19247
imp 19869 19870
= 19317 236
= 19245 5
imp 19872 19873
all 19874
spec 244 1324 1986
spec 19875 19862 19876
spec 19871 1 19877
* 18619 1
* 19247 1
= 19879 19880
* 18619 142
= 19882 1
* 1137 529
* 19862 127
* 1189 688
= 19886 1
* 2128 688
= 19888 1
= 1796 1
* 163 163
* 161 161
= 19892 1
* 5 260
* 5 19894
* 19247 142
= 1 19896
= 19896 1
* 5 5286
* 19899 127
* 19250 142
= 19901 1
* 5286 127
* 5 19903
* 1329 142
* 17 19905
= 19906 70
* 17 558
= 7774 19908
spec 5589 127 5590
spec 19909 127 19910
refl 19904
law 19912
subst 19907 19903 19894 19911 19913
* 19250 1
* 17 7774
= 19915 19916
spec 5589 5286 5590
spec 19917 127 19918
subst 19902 19904 19895 19914 19919
= 19896 2308
= 19247 1
* 5 163
= 19259 70
refl 19923
law 19925
subst 19924 163 5286 5396 19926
* 5286 5
spec 19909 5 19910
* 163 5
= 19270 265
refl 19930
law 19932
subst 19931 163 5286 5396 19933
= 1 19270
* 161 1
* 142 70
= 19936 19937
spec 19186 5 19187
spec 19938 5 19939
subst 19935 19930 19862 19940 19933
subst 19922 19930 19928 19934 19941
subst 19922 19928 19923 19929 19942
subst 19922 19923 19899 19927 19943
refl 19885
law 19945
subst 19921 19862 19899 19944 19946
subst 19898 19900 19895 19920 19947
subst 19897 19885 19895 19948 19946
* 5286 5286
* 1329 1329
= 19951 1
* 127 5286
* 5 19953
* 142 1329
* 17 19955
= 19956 70
= 19955 1
* 163 127
* 161 142
= 19960 2308
refl 19959
law 19962
subst 19961 163 5286 5396 19963
= 1 19960
spec 19938 127 19939
subst 19965 19959 19953 19966 19963
subst 19958 19959 19903 19964 19967
subst 19958 19903 19894 19911 19968
refl 19954
law 19970
subst 19957 19953 19894 19969 19971
spec 19909 5286 19910
subst 19952 19954 19895 19972 19973
* 5286 163
* 1329 161
= 19976 7774
refl 19975
law 19978
subst 19977 163 5286 5396 19979
* 1 161
= 19892 19981
refl 19891
law 19983
subst 19982 163 5286 5396 19984
subst 19893 19975 19950 19980 19985
subst 19893 19950 19895 19974 19986
subst 19893 19895 19885 19949 19987
= 252 19892
= 1 161
refl 163
law 19991
subst 19990 163 142 1986 19992
subst 4216 142 163 19993 16748
subst 19989 163 142 19994 19984
subst 19890 19891 19885 19988 19995
subst 19889 726 19885 19996 1986
= 4529 19888
refl 4605
law 19999
subst 19998 688 1137 18991 20000
subst 19887 4605 19885 19997 20001
* 17 5325
= 1 19886
* 1334 529
* 127 558
= 7856 20006
spec 18440 127 18441
spec 20007 529 20008
= 19886 4529
refl 19884
law 20011
subst 20010 1137 1334 18604 20012
subst 19887 20005 20003 20009 20013
subst 20004 19884 20003 20014 20012
* 17 1419
* 127 12780
= 20017 456
refl 20016
law 20019
subst 20018 1419 5325 12786 20020
* 127 691
= 19879 20022
spec 18440 529 18441
spec 20023 127 20024
subst 19883 20016 20003 20021 20025
subst 19883 20003 19884 20015 20026
subst 19883 19884 19885 20002 20027
subst 19881 127 208 1986 20028
mp 19866 19878 20029
mp 19863 1986 20030
intro 20031
gen 20032
mp 19848 19861 20033
intro 20034
dne 20035
refl 5297
law 20037
subst 19845 5297 19842 20036 20038
mp 19843 19844 20039
intro 20040
mp 19750 19841 20041
mp 497 19746 20042
mp 18831 1986 20043
intro 20044
gen 20045
mp 4744 1986 20046
intro 20047
dne 20048
intro 20049
= 70 260
imp 20051 89
all 20052
imp 20053 89
imp 4745 89
imp 20054 4745
imp 4745 20054
imp 20057 89
imp 20056 20058
imp 329 1388
all 20060
= 59 726
imp 20062 89
all 20063
imp 20064 89
imp 20065 325
imp 325 20065
imp 20067 89
imp 20066 20068
imp 20069 89
imp 19792 20070
= 59 1422
imp 20072 89
all 20073
imp 20074 89
imp 20075 806
imp 806 20075
imp 20077 89
imp 20076 20078
imp 20079 89
imp 2627 20080
all 20081
spec 1398 17 1986
spec 20082 17 20083
spec 20071 5 20084
mp 19755 1986 1986
intro 20086
intro 20087
mp 19757 1986 20088
intro 20089
dne 20090
spec 19754 1 20091
mp 329 20092 1986
mp 771 20093 1986
subst 736 1 17 20094 1986
mp 1314 1986 20095
intro 20096
dne 20097
intro 20098
intro 20099
gen 20100
mp 20061 20085 20101
mp 20056 1986 1986
intro 20103
intro 20104
mp 20059 20102 20105
intro 20106
dne 20107
mp 20054 20108 1986
mp 4745 1986 20109
intro 20110
mp 4745 1986 1986
intro 20112
mp 20055 20111 20113
intro 20114
dne 20115
intro 20116
= 70 529
imp 20118 89
all 20119
imp 20120 89
= 456 689
imp 20122 89
all 20123
imp 20124 89
imp 19771 20125
= 558 17
imp 20127 89
all 20128
imp 20129 89
= 558 69
imp 20131 89
all 20132
imp 20133 89
imp 20130 20134
all 20135
spec 1047 5 1986
spec 20136 142 20137
spec 20126 127 20138
mp 20121 20139 1986
subst 505 1189 249 1986 20140
mp 20054 20117 20141
mp 4745 20050 20142
mp 18820 1986 20143
intro 20144
gen 20145
mp 324 1986 20146
intro 20147
dne 20148
intro 20149
mp 325 1986 1986
intro 20151
intro 20152
mp 18793 1986 20153
intro 20154
dne 20155
mp 325 20150 20156
intro 20157
mp 18793 1986 4769
intro 20159
dne 20160
mp 813 20158 20161
intro 20162
mp 18794 20163 1986
mp 18809 1986 20164
intro 20165
gen 20166
mp 18796 18798 20167
intro 20168
dne 20169
mp 1473 1986 20170
intro 20171
= 127 861
imp 20173 7489
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
spec 1471 51 1986
= 17 861
= 5 252
imp 20181 89
imp 20180 20182
imp 20183 89
spec 20176 1 1986
= 1 861
refl 861
law 20187
subst 20186 861 51 11179 20188
subst 4356 51 861 20189 1986
mp 20180 1986 20190
= 17 265
= 1 2330
refl 1446
law 20194
subst 20193 1446 5 2353 20195
subst 20192 51 17 19765 20196
subst 1205 69 252 1986 20197
mp 20181 20191 20198
intro 20199
mp 20184 20185 20200
intro 20201
mp 20178 20179 20202
intro 20203
mp 1473 1986 20204
intro 20205
mp 18792 20172 20206
intro 20207
dne 20208
mp 1473 1986 20209
intro 20210
= 127 246
imp 20212 7489
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
spec 1471 0 1986
= 17 246
= 5 861
imp 20220 89
imp 20219 20221
imp 20222 89
spec 20215 51 1986
= 1 246
refl 246
law 20226
subst 20225 246 0 18084 20227
subst 4356 0 246 20228 1986
mp 20219 1986 20229
= 70 17
imp 20231 89
all 20232
imp 20233 89
spec 331 5 1986
spec 102 5 1986
subst 505 0 17 19858 20236
mp 4745 20235 20237
spec 92 5 1986
mp 20234 20238 20239
subst 1205 51 861 20189 20240
mp 20220 20230 20241
intro 20242
mp 20223 20224 20243
intro 20244
mp 20217 20218 20245
intro 20246
mp 1473 1986 20247
intro 20248
mp 1301 20211 20249
intro 20250
dne 20251
intro 20252
intro 20253
gen 20254
gen 20255
intro 20256
imp 1136 1477
spec 20258 1 1986
imp 136 201
imp 635 20260
spec 18779 5 18780
spec 20261 17 20262
mp 618 20263 1986
= 184 412
imp 20265 89
all 20266
imp 20267 89
= 980 6
imp 20269 89
all 20270
imp 20271 89
imp 20272 136
spec 797 5 1986
spec 20273 17 20274
mp 20268 20275 1986
mp 1282 20264 20276
mp 434 20259 20277
intro 20278
gen 20279
mp 18735 20257 20280
intro 20281
gen 20282
intro 20283
gen 20284
mp 18754 18791 20285
mp 18736 18751 20286
mp 1478 18733 20287
intro 20288
spec 331 1 1986
= 533 5
imp 20291 89
all 20292
imp 20293 89
imp 20294 484
imp 20121 20295
spec 853 127 4748
spec 20296 17 20297
mp 325 20298 1986
mp 1102 20299 1986
mp 329 20290 20300
mp 806 20301 1986
intro 20302
intro 20303
gen 20304
intro 20305
intro 20306
gen 20307
gen 20308
gen 20309
mp 1461 20289 20310
intro 20311
+ 2330 1449
+ 20313 5
= 20314 1
* 0 17
+ 20316 1446
+ 20317 17
= 1 20318
= 20318 42
= 20317 1
+ 0 55
+ 0 1446
= 20323 2
refl 20322
law 20325
subst 20324 55 1 7244 20326
= 20317 7248
spec 49 5 1986
refl 1450
law 20330
subst 20328 1449 0 20329 20331
subst 20321 20322 2 20327 20332
subst 20321 2 1 3842 20333
refl 1451
law 20335
subst 20320 1450 1 20334 20336
subst 20319 1451 13 20337 20336
= 20314 13
= 20313 1
+ 5 0
add0 5
law 20342
+ 5 48
+ 17 1449
= 20345 25
spec 49 1 1986
refl 20344
law 20348
subst 20346 48 0 20347 20349
+ 1 1449
= 20313 20351
refl 1447
law 20353
subst 20352 1446 5 2353 20354
subst 20340 20344 20341 20350 20355
subst 20340 20341 5 20343 20356
refl 1448
law 20358
subst 20339 1447 5 20357 20359
subst 20315 8 13 6037 20360
subst 20315 13 1451 20338 20361
gen 20362
gen 20363
mp 1454 20312 20364
intro 20365
+ 12780 1419
* 20367 17
+ 4603 18014
* 20369 5
+ 20368 20370
* 529 5282
* 688 5281
+ 20372 20373
+ 20371 20374
= 20375 1
* 1 1329
* 1 5432
* 1 5325
* 5 1329
* 5 5432
* 5 5325
+ 20381 20382
+ 18467 20383
+ 20380 20384
+ 20379 20385
+ 20378 20386
+ 18355 20387
+ 20377 20388
* 20369 17
* 20367 5
+ 20390 20391
* 688 5282
* 529 5281
+ 20393 20394
+ 20392 20395
= 1 20396
= 20396 1
+ 18467 20381
+ 20379 20399
+ 20377 20400
+ 20380 20382
+ 20378 20402
+ 18355 20403
+ 20401 20404
* 17 4577
+ 18669 20406
+ 19515 20407
+ 20382 20408
* 5 4577
* 17 12414
+ 20003 20411
+ 20410 20412
+ 18620 20413
+ 20409 20414
= 20415 1
+ 20400 20404
+ 20377 20417
+ 20408 20414
+ 20382 20419
+ 20382 1
= 20420 20421
= 20419 1
+ 20378 20385
+ 18355 20424
+ 20379 20425
+ 20406 20411
+ 18669 20427
+ 20003 20428
+ 20410 20429
+ 18620 20430
+ 19515 20431
= 20432 1
+ 20379 20424
+ 18355 20434
+ 19515 20430
+ 18620 20436
= 20437 18622
+ 20410 1
+ 19515 20439
+ 19515 1
+ 20410 20441
= 20440 20442
* 17 12575
+ 20444 8
+ 20444 1
+ 5 20446
= 20445 20447
all 20448
spec 34 20379 1986
spec 20449 20378 20450
spec 20443 20385 20451
refl 20435
law 20453
subst 20438 20434 20387 20452 20454
+ 19515 18622
+ 18620 20441
= 20456 20457
spec 20449 18355 20450
spec 20458 20424 20459
subst 20433 20435 20388 20455 20460
+ 20399 20404
+ 20379 20462
+ 20407 20414
+ 19515 20464
= 20465 20441
= 20464 1
+ 20380 20383
+ 20378 20468
+ 18355 20469
+ 18467 20470
+ 20003 20427
+ 20410 20472
+ 18620 20473
+ 18669 20474
= 20475 1
+ 18467 20469
+ 18355 20477
+ 18669 20473
+ 18620 20479
= 20480 18622
= 20479 1
+ 18467 20468
+ 20378 20483
+ 18669 20472
+ 20410 20485
= 20486 20439
+ 20003 1
+ 18669 20488
+ 20003 18671
= 20489 20490
* 127 19245
+ 20492 8
+ 20492 1
+ 5 20494
= 20493 20495
all 20496
spec 34 18467 1986
spec 20497 20380 20498
spec 20491 20383 20499
refl 20484
law 20501
subst 20487 20483 20385 20500 20502
+ 18669 20439
+ 20410 18671
= 20504 20505
spec 20497 20378 20498
spec 20506 20468 20507
subst 20482 20484 20424 20503 20508
refl 20478
law 20510
subst 20481 20477 20424 20509 20511
+ 18669 18622
+ 18620 18671
= 20513 20514
spec 20497 18355 20498
spec 20515 20469 20516
subst 20476 20478 20425 20512 20517
+ 20381 20404
+ 18467 20519
+ 20406 20414
+ 18669 20521
= 20522 18671
= 20521 1
+ 20381 20403
+ 18355 20525
+ 20406 20413
+ 18620 20527
= 20528 18622
= 20527 1
+ 20381 20402
+ 20378 20531
+ 20406 20412
+ 20410 20533
= 20534 20439
+ 20406 20488
+ 20406 1
+ 20003 20537
= 20536 20538
* 127 4583
+ 20540 8
+ 20540 1
+ 5 20542
= 20541 20543
all 20544
spec 34 20381 1986
spec 20545 20380 20546
spec 20539 20382 20547
refl 20532
law 20549
subst 20535 20531 20468 20548 20550
+ 20406 20439
+ 20410 20537
= 20552 20553
spec 20545 20378 20546
spec 20554 20402 20555
subst 20530 20532 20469 20551 20556
refl 20526
law 20558
subst 20529 20525 20469 20557 20559
+ 20406 18622
+ 18620 20537
= 20561 20562
spec 20545 18355 20546
spec 20563 20403 20564
subst 20524 20526 20470 20560 20565
refl 20520
law 20567
subst 20523 20519 20470 20566 20568
+ 20407 1
+ 18669 20537
= 20570 20571
+ 20492 5
+ 20573 1
= 20574 20493
all 20575
spec 23 18467 1986
spec 20576 20381 20577
spec 20572 20404 20578
subst 20467 20520 20471 20569 20579
subst 20467 20471 20425 20518 20580
refl 20463
law 20582
subst 20466 20462 20425 20581 20583
+ 20408 1
+ 19515 20570
= 20585 20586
+ 20444 5
+ 20588 1
= 20589 20445
all 20590
spec 23 20379 1986
spec 20591 20399 20592
spec 20587 20404 20593
subst 20423 20463 20426 20584 20594
subst 20423 20426 20388 20461 20595
refl 20418
law 20597
subst 20422 20417 20388 20596 20598
+ 20409 1
+ 20382 20585
= 20600 20601
+ 20411 5
+ 20603 1
+ 20411 8
= 20604 20605
all 20606
spec 23 20377 1986
spec 20607 20400 20608
spec 20602 20404 20609
subst 20416 20418 20389 20599 20610
+ 20401 1437
+ 20409 20395
= 20613 20600
= 20395 1
+ 18355 20382
+ 20378 20380
+ 20616 20617
+ 18620 20411
+ 20410 20003
+ 20619 20620
= 20621 1
+ 20382 20617
+ 18355 20623
+ 20411 20620
+ 18620 20625
= 20626 18622
= 20625 1
+ 20382 20380
+ 20378 20629
+ 20411 20003
+ 20410 20631
= 20632 20439
+ 20411 1
+ 1 20411
= 20634 20635
spec 15 20382 1986
spec 20636 20380 20637
refl 20630
law 20639
subst 20633 20629 20402 20638 20640
+ 20411 20439
+ 20410 20634
= 20642 20643
* 127 12575
+ 20645 8
+ 20645 1
+ 5 20647
= 20646 20648
all 20649
spec 34 20382 1986
spec 20650 20378 20651
spec 20644 20380 20652
subst 20628 20630 20403 20641 20653
refl 20624
law 20655
subst 20627 20623 20403 20654 20656
+ 20619 1
+ 18620 20634
= 20658 20659
* 17 19245
+ 20661 5
+ 20662 1
+ 20661 8
= 20663 20664
all 20665
spec 23 18355 1986
spec 20666 20382 20667
spec 20660 20617 20668
subst 20622 20624 20404 20657 20669
+ 20616 1436
+ 20619 20394
= 20672 20658
= 20394 1
* 142 5294
* 529 5298
= 20676 1
* 142 263
* 142 5285
+ 20678 20679
* 529 5297
* 529 1334
+ 20681 20682
= 20683 1
+ 20378 20679
+ 20410 20682
= 20686 20439
= 20682 1
* 5 161
= 20016 70
refl 20689
law 20691
subst 20690 161 1329 18673 20692
* 5297 17
spec 19520 17 19521
* 556 17
* 1422 127
= 20697 263
refl 20696
law 20699
subst 20698 556 5297 19524 20700
= 1 20697
= 6285 18344
spec 19280 5 19281
spec 20703 17 20704
subst 20702 20696 20679 20705 20700
subst 20688 20696 20694 20701 20706
subst 20688 20694 20689 20695 20707
subst 20688 20689 20380 20693 20708
refl 20685
law 20710
subst 20687 20679 20380 20709 20711
+ 1 20682
= 20683 20713
= 20681 1
* 1 1189
* 5 4603
= 20717 59
refl 20716
law 20719
subst 20718 1189 5432 12794 20720
* 2308 127
* 6973 1
* 5 533
= 20723 20724
spec 85 142 5573
spec 20725 127 20726
* 558 127
* 530 142
= 20729 2308
spec 12792 1 12793
refl 20728
law 20732
subst 20730 558 2308 20731 20733
= 1 20729
spec 19280 1 19281
spec 19185 127 20736
subst 20735 20728 20678 20737 20733
subst 20715 20728 20722 20734 20738
subst 20715 20722 20716 20727 20739
subst 20715 20716 20378 20721 20740
refl 20680
law 20742
subst 20714 20678 20378 20741 20743
subst 20684 20685 20617 20712 20744
* 529 5312
+ 20681 533
= 20746 20747
spec 4589 263 4590
spec 20748 5285 20749
subst 20677 20680 20617 20745 20750
= 20394 533
refl 1436
law 20753
subst 20752 1428 5294 5378 20754
subst 20674 20675 20617 20751 20755
refl 20671
law 20757
subst 20673 1436 20617 20756 20758
+ 1 20394
= 20395 20760
= 20393 1
* 529 5293
* 688 5296
= 20764 1
* 529 5286
+ 18368 20766
* 688 1329
+ 18369 20768
= 20769 1
+ 18355 20766
+ 18620 20768
= 20772 18622
= 20768 1
* 5 1419
* 17 12780
= 20776 70
refl 20775
law 20778
subst 20777 1419 5325 12786 20779
* 6973 127
spec 18530 127 18531
* 530 127
* 6294 142
= 20784 2308
refl 20783
law 20786
subst 20785 530 6973 7010 20787
= 1 20784
spec 18541 127 18542
subst 20789 20783 20766 20790 20787
subst 20774 20783 20781 20788 20791
subst 20774 20781 20775 20782 20792
subst 20774 20775 20382 20780 20793
refl 20771
law 20795
subst 20773 20766 20382 20794 20796
+ 1 20768
= 20769 20798
refl 20767
law 20800
subst 20799 18368 18355 18404 20801
subst 20770 20771 20616 20797 20802
* 688 5305
+ 18369 691
= 20804 20805
spec 4495 265 4496
spec 20806 5286 20807
subst 20765 20767 20616 20803 20808
= 20393 691
refl 1435
law 20811
subst 20810 1426 5293 5401 20812
subst 20762 20763 20616 20809 20813
refl 1437
law 20815
subst 20761 1435 20616 20814 20816
subst 20615 20671 20618 20759 20817
subst 20615 20618 20404 20670 20818
refl 20612
law 20820
subst 20614 1437 20404 20819 20821
+ 1 20395
= 20396 20823
= 20392 1
+ 20377 20379
+ 20399 20826
+ 20382 19515
+ 20407 20828
= 20829 1
+ 20379 20381
+ 20377 20831
+ 18467 20832
+ 19515 20406
+ 20382 20834
+ 18669 20835
= 20836 1
+ 18467 20831
+ 20377 20838
+ 18669 20834
+ 20382 20840
= 20841 20421
+ 18669 20441
+ 19515 18671
= 20843 20844
spec 20497 20379 20498
spec 20845 20381 20846
refl 20839
law 20848
subst 20842 20838 20400 20847 20849
+ 18669 20421
+ 20382 18671
= 20851 20852
spec 20497 20377 20498
spec 20853 20831 20854
subst 20837 20839 20401 20850 20855
+ 20381 20826
+ 18467 20857
+ 20406 20828
+ 18669 20859
= 20860 18671
= 20859 1
+ 20381 20379
+ 20377 20863
+ 20406 19515
+ 20382 20865
= 20866 20421
+ 1 20406
= 20537 20868
spec 15 20381 1986
spec 20869 20379 20870
refl 20864
law 20872
subst 20867 20863 20831 20871 20873
+ 20406 20421
+ 20382 20537
= 20875 20876
spec 20545 20377 20546
spec 20877 20379 20878
subst 20862 20864 20832 20874 20879
refl 20858
law 20881
subst 20861 20857 20832 20880 20882
spec 20572 20826 20578
subst 20830 20858 20833 20883 20884
subst 20830 20833 20401 20856 20885
+ 20399 1433
+ 20407 20391
= 20888 20570
= 20391 1
+ 1329 5325
* 20891 1
+ 5325 12414
* 20893 5
= 20894 1
+ 7774 7779
* 12414 5
+ 7778 20897
= 20898 1
+ 20377 7779
+ 20382 20897
= 20901 20421
= 20897 1
* 127 4636
* 142 6917
= 20905 1
* 263 529
spec 19173 529 19174
* 456 529
= 19241 4529
refl 20909
law 20911
subst 20910 456 263 5365 20912
= 1 19241
spec 18439 529 19188
subst 20914 20909 20904 20915 20912
subst 20906 20909 20907 20913 20916
subst 20906 20907 20379 20908 20917
* 142 689
= 20919 558
refl 19266
law 20921
subst 20920 533 4636 6933 20922
spec 19368 1 19369
subst 20903 19266 20904 20923 20924
subst 20903 20904 20379 20918 20925
refl 20900
law 20927
subst 20902 7779 20379 20926 20928
+ 1 20897
= 20898 20930
= 7778 1
* 17 2308
* 127 6973
= 20934 1
* 265 142
spec 18428 142 18429
* 70 142
* 163 529
= 20939 4636
refl 20938
law 20941
subst 20940 70 265 5390 20942
= 1 20939
spec 5588 142 18442
subst 20944 20938 20933 20945 20942
subst 20935 20938 20936 20943 20946
subst 20935 20936 20377 20937 20947
* 127 530
= 20949 456
refl 19908
law 20951
subst 20950 558 2308 20731 20952
spec 19267 1 19268
subst 20932 19908 20933 20953 20954
subst 20932 20933 20377 20948 20955
refl 20896
law 20957
subst 20931 7774 20377 20956 20958
subst 20899 20900 20826 20929 20959
* 20893 1
+ 7779 12572
= 20961 20962
+ 12414 5
* 20964 1
+ 12572 59
= 20965 20966
all 20967
spec 80 1329 1986
spec 20968 5325 20969
spec 20963 1 20970
subst 20895 20896 20826 20960 20971
= 20391 64
= 20367 1
+ 5325 1329
+ 1 12414
= 12543 20976
spec 15 5325 1986
spec 20977 1329 20978
+ 5325 161
+ 12414 1419
= 20981 12543
refl 20980
law 20983
subst 20982 161 1329 18673 20984
= 20367 18677
refl 1420
law 20987
subst 20986 1419 5325 12786 20988
subst 20974 20980 20975 20985 20989
subst 20974 20975 20891 20979 20990
refl 1433
law 20992
subst 20973 1420 20891 20991 20993
subst 20890 20892 20826 20972 20994
refl 20887
law 20996
subst 20889 1433 20826 20995 20997
+ 1 20391
= 20392 20999
= 20390 1
+ 1324 5432
* 21002 5
+ 18619 4577
* 21004 17
= 21005 1
* 1324 5
+ 21007 7855
* 18619 17
* 4577 17
+ 21009 21010
= 21011 1
+ 18467 7855
+ 18669 21010
= 21014 18671
= 21010 1
* 127 5297
* 142 1324
= 21018 1
* 5286 142
spec 19909 142 19910
* 163 142
* 161 529
= 21023 4636
refl 21022
law 21025
subst 21024 163 5286 5396 21026
= 1 21023
spec 19938 142 19939
subst 21028 21022 21017 21029 21026
subst 21019 21022 21020 21027 21030
subst 21019 21020 20381 21021 21031
* 127 556
* 142 1422
= 21034 558
refl 21033
law 21036
subst 21035 556 5297 19524 21037
* 142 533
= 12651 21039
spec 19186 142 19187
spec 21040 5 21041
subst 21016 21033 21017 21038 21042
subst 21016 21017 20381 21032 21043
refl 21013
law 21045
subst 21015 7855 20381 21044 21046
+ 1 21010
= 21011 21048
= 21009 1
* 17 530
* 127 6294
= 21052 456
refl 21051
law 21054
subst 21053 530 6973 7010 21055
spec 20023 5 20024
subst 21050 21051 18474 21056 21057
subst 21050 18474 18467 18499 21058
refl 21008
law 21060
subst 21049 21007 18467 21059 21061
subst 21012 21013 20399 21047 21062
* 21004 1
+ 19879 12651
= 21064 21065
+ 19245 5
* 21067 1
* 19245 1
+ 21069 59
= 21068 21070
all 21071
spec 80 1324 1986
spec 21072 5432 21073
spec 21066 5 21074
subst 21006 21008 20399 21063 21075
= 20390 265
= 20369 1
+ 5432 1324
+ 1 4577
= 12486 21080
spec 15 5432 1986
spec 21081 1324 21082
+ 5432 1422
+ 4577 18014
= 21085 12486
refl 21084
law 21087
subst 21086 1422 1324 18374 21088
+ 1 18014
= 20369 21090
refl 1423
law 21092
subst 21091 1189 5432 12794 21093
subst 21078 21084 21079 21089 21094
subst 21078 21079 21002 21083 21095
refl 1432
law 21097
subst 21077 1423 21002 21096 21098
subst 21001 21003 20399 21076 21099
refl 1434
law 21101
subst 21000 1432 20399 21100 21102
subst 20825 20887 20827 20998 21103
subst 20825 20827 20401 20886 21104
refl 1438
law 21106
subst 20824 1434 20401 21105 21107
subst 20398 20612 20405 20822 21108
subst 20398 20405 20389 20611 21109
subst 20397 1438 20389 21110 21107
+ 20404 20401
+ 20414 20409
= 21113 1
+ 20377 20387
+ 18355 21115
+ 18620 20421
+ 20382 18622
= 21117 21118
+ 20661 1
+ 5 21120
= 20664 21121
all 21122
spec 34 18355 1986
spec 21123 20377 21124
spec 21119 20387 21125
+ 20403 20401
+ 18355 21127
+ 20413 20409
+ 18620 21129
= 21130 18622
= 21129 1
+ 20377 20386
+ 20378 21133
+ 20410 20421
+ 20382 20439
= 21135 21136
* 17 4583
+ 21138 8
+ 21138 1
+ 5 21140
= 21139 21141
all 21142
spec 34 20378 1986
spec 21143 20377 21144
spec 21137 20386 21145
+ 20402 20401
+ 20378 21147
+ 20412 20409
+ 20410 21149
= 21150 20439
= 21149 1
+ 20379 20384
+ 20377 21153
+ 20380 21154
+ 19515 20428
+ 20382 21156
+ 20003 21157
= 21158 1
+ 20380 21153
+ 20377 21160
+ 20003 21156
+ 20382 21162
= 21163 20421
+ 20003 20441
+ 19515 20488
= 21165 21166
* 127 12414
+ 21168 8
+ 21168 1
+ 5 21170
= 21169 21171
all 21172
spec 34 20380 1986
spec 21173 20379 21174
spec 21167 20384 21175
refl 21161
law 21177
subst 21164 21160 20386 21176 21178
+ 20003 20421
+ 20382 20488
= 21180 21181
spec 21173 20377 21174
spec 21182 21153 21183
subst 21159 21161 21133 21179 21184
+ 20382 20401
+ 20380 21186
+ 20411 20409
+ 20003 21188
= 21189 20488
= 21188 1
+ 20382 20400
+ 20377 21192
+ 20411 20408
+ 20382 21194
= 21195 20421
= 21194 1
+ 20382 20399
+ 20379 21198
+ 20411 20407
+ 19515 21200
= 21201 20441
= 21200 1
+ 20382 20381
+ 18467 21204
+ 20411 20406
+ 18669 21206
= 21207 18671
spec 20636 20381 20637
refl 21205
law 21210
subst 21208 21204 20383 21209 21211
+ 20411 18671
+ 18669 20634
= 21213 21214
spec 20650 18467 20651
spec 21215 20381 21216
subst 21203 21205 20384 21212 21217
refl 21199
law 21219
subst 21202 21198 20384 21218 21220
+ 20411 20441
+ 19515 20634
= 21222 21223
spec 20650 20379 20651
spec 21224 20399 21225
subst 21197 21199 21153 21221 21226
refl 21193
law 21228
subst 21196 21192 21153 21227 21229
+ 20411 20421
+ 20382 20634
= 21231 21232
spec 20650 20377 20651
spec 21233 20400 21234
subst 21191 21193 21154 21230 21235
refl 21187
law 21237
subst 21190 21186 21154 21236 21238
+ 20412 1
+ 20003 20634
= 21240 21241
+ 21168 5
+ 21243 1
= 21244 21169
all 21245
spec 23 20380 1986
spec 21246 20382 21247
spec 21242 20401 21248
subst 21152 21187 21155 21239 21249
subst 21152 21155 21133 21185 21250
refl 21148
law 21252
subst 21151 21147 21133 21251 21253
+ 20413 1
+ 20410 21240
= 21255 21256
+ 21138 5
+ 21258 1
= 21259 21139
all 21260
spec 23 20378 1986
spec 21261 20402 21262
spec 21257 20401 21263
subst 21132 21148 21134 21254 21264
subst 21132 21134 21115 21146 21265
refl 21128
law 21267
subst 21131 21127 21115 21266 21268
+ 20414 1
+ 18620 21255
= 21270 21271
spec 20666 20403 20667
spec 21272 20401 21273
subst 21114 21128 21116 21269 21274
subst 21114 21116 20389 21126 21275
+ 20404 1430
+ 20414 20374
= 21278 21270
= 20374 1
+ 20377 20381
+ 20379 18467
+ 21281 21282
+ 20382 20406
+ 19515 18669
+ 21284 21285
= 21286 1
+ 20381 21282
+ 20377 21288
+ 20406 21285
+ 20382 21290
= 21291 20421
= 21290 1
+ 20381 18467
+ 20379 21294
+ 20406 18669
+ 19515 21296
= 21297 20441
spec 20869 18467 20870
refl 21295
law 21300
subst 21298 21294 20399 21299 21301
+ 20406 20441
+ 19515 20537
= 21303 21304
spec 20545 20379 20546
spec 21305 18467 21306
subst 21293 21295 20400 21302 21307
refl 21289
law 21309
subst 21292 21288 20400 21308 21310
+ 21284 1
= 21312 20876
spec 20607 20381 20608
spec 21313 21282 21314
subst 21287 21289 20401 21311 21315
+ 21281 1429
+ 21284 20373
= 21318 21312
= 20373 1
* 529 5294
* 688 5298
= 21322 1
* 529 263
+ 21324 18518
* 688 5297
+ 21326 18519
= 21327 1
+ 20379 18518
+ 19515 18519
= 21330 20441
refl 21329
law 21332
subst 21331 18518 18467 18547 21333
+ 1 18519
= 21327 21335
= 21326 1
* 1 1419
= 19530 59
refl 21338
law 21340
subst 21339 1419 5325 12786 21341
* 4636 127
spec 18381 127 18382
* 533 127
* 689 142
= 21346 2308
refl 21345
law 21348
subst 21347 533 4636 6933 21349
= 1 21346
spec 18393 127 18399
subst 21351 21345 21324 21352 21349
subst 21337 21345 21343 21350 21353
subst 21337 21343 21338 21344 21354
subst 21337 21338 20379 21342 21355
refl 21325
law 21357
subst 21336 21324 20379 21356 21358
subst 21328 21329 21282 21334 21359
* 688 5312
+ 21326 691
= 21361 21362
spec 4495 263 4496
spec 21363 5285 21364
subst 21323 21325 21282 21360 21365
= 20373 691
refl 1429
law 21368
subst 21367 1428 5294 5378 21369
subst 21320 21321 21282 21366 21370
refl 21317
law 21372
subst 21319 1429 21282 21371 21373
+ 1 20373
= 20374 21375
= 20372 1
* 142 5293
* 529 5296
= 21379 1
* 142 265
* 142 5286
+ 21381 21382
* 529 1329
+ 20766 21384
= 21385 1
+ 20377 21382
+ 20382 21384
= 21388 20421
= 21384 1
* 5 1189
* 17 4603
= 21392 70
refl 21391
law 21394
subst 21393 1189 5432 12794 21395
* 5297 127
spec 19520 127 19521
* 556 127
* 1422 142
= 21400 2308
refl 21399
law 21402
subst 21401 556 5297 19524 21403
= 1 21400
spec 20703 127 20704
subst 21405 21399 21382 21406 21403
subst 21390 21399 21397 21404 21407
subst 21390 21397 21391 21398 21408
subst 21390 21391 20381 21396 21409
refl 21387
law 21411
subst 21389 21382 20381 21410 21412
+ 1 21384
= 21385 21414
= 20766 1
= 20775 59
refl 19981
law 21418
subst 21417 161 1329 18673 21419
* 2308 17
spec 20725 17 20726
* 558 17
= 20783 263
refl 21423
law 21425
subst 21424 558 2308 20731 21426
= 1 20783
spec 19185 17 20736
subst 21428 21423 21381 21429 21426
subst 21416 21423 21421 21427 21430
subst 21416 21421 19981 21422 21431
subst 21416 19981 20377 21420 21432
refl 21383
law 21434
subst 21415 21381 20377 21433 21435
subst 21386 21387 21281 21413 21436
* 529 5305
+ 20766 533
= 21438 21439
spec 4589 265 4590
spec 21440 5286 21441
subst 21380 21383 21281 21437 21442
= 20372 533
refl 1427
law 21445
subst 21444 1426 5293 5401 21446
subst 21377 21378 21281 21443 21447
refl 1430
law 21449
subst 21376 1427 21281 21448 21450
subst 21280 21317 21283 21374 21451
subst 21280 21283 20401 21316 21452
refl 21277
law 21454
subst 21279 1430 20401 21453 21455
+ 1 20374
= 20375 21457
= 20371 1
+ 18355 20378
+ 20402 21460
+ 18620 20410
+ 20412 21462
= 21463 1
+ 20378 20382
+ 18355 21465
+ 20380 21466
+ 20410 20411
+ 18620 21468
+ 20003 21469
= 21470 1
+ 20380 21465
+ 18355 21472
+ 20003 21468
+ 18620 21474
= 21475 18622
+ 20003 20439
+ 20410 20488
= 21477 21478
spec 21173 20378 21174
spec 21479 20382 21480
refl 21473
law 21482
subst 21476 21472 20403 21481 21483
+ 20003 18622
+ 18620 20488
= 21485 21486
spec 21173 18355 21174
spec 21487 21465 21488
subst 21471 21473 20404 21484 21489
+ 20382 21460
+ 20380 21491
+ 20411 21462
+ 20003 21493
= 21494 20488
= 21493 1
+ 20382 20378
+ 18355 21497
+ 20411 20410
+ 18620 21499
= 21500 18622
spec 20636 20378 20637
refl 21498
law 21503
subst 21501 21497 21465 21502 21504
+ 20411 18622
= 21506 20659
spec 20650 18355 20651
spec 21507 20378 21508
subst 21496 21498 21466 21505 21509
refl 21492
law 21511
subst 21495 21491 21466 21510 21512
spec 21242 21460 21248
subst 21464 21492 21467 21513 21514
subst 21464 21467 20404 21490 21515
+ 20402 1424
+ 20412 20370
= 21518 21240
= 20370 1
* 21002 1
* 21004 5
= 21522 1
+ 19518 7856
* 18619 5
* 4577 5
+ 21525 21526
= 21527 1
+ 18355 7856
+ 18620 21526
= 21530 18622
= 21526 1
* 127 2308
* 142 6973
= 21534 1
* 263 142
spec 19173 142 19174
* 456 142
* 556 529
= 21539 4636
refl 21538
law 21541
subst 21540 456 263 5365 21542
= 1 21539
spec 18439 142 19188
subst 21544 21538 21533 21545 21542
subst 21535 21538 21536 21543 21546
subst 21535 21536 20378 21537 21547
* 142 530
= 21549 558
refl 20006
law 21551
subst 21550 558 2308 20731 21552
spec 21040 1 21041
subst 21532 20006 21533 21553 21554
subst 21532 21533 20378 21548 21555
refl 21529
law 21557
subst 21531 7856 20378 21556 21558
+ 1 21526
= 21527 21560
= 21525 1
* 127 689
= 21563 456
refl 19519
law 21565
subst 21564 533 4636 6933 21566
spec 20023 1 20024
subst 21562 19519 18419 21567 21568
subst 21562 18419 18355 18446 21569
refl 21524
law 21571
subst 21561 19518 18355 21570 21572
subst 21528 21529 21460 21559 21573
spec 21066 1 21074
subst 21523 21524 21460 21574 21575
= 20370 64
refl 1424
law 21578
subst 21577 1423 21002 21096 21579
subst 21520 21521 21460 21576 21580
refl 21517
law 21582
subst 21519 1424 21460 21581 21583
+ 1 20370
= 20371 21585
= 20368 1
* 20891 5
* 20893 17
= 21589 1
* 1329 5
+ 21591 7778
* 5325 17
* 12414 17
+ 21593 21594
= 21595 1
+ 20380 7778
+ 20003 21594
= 21598 20488
= 21594 1
* 142 6978
= 21601 1
* 5286 529
spec 19909 529 19910
* 161 688
= 21605 4529
refl 20939
law 21607
subst 21606 163 5286 5396 21608
= 1 21605
spec 19938 529 19939
subst 21610 20939 20934 21611 21608
subst 21602 20939 21603 21609 21612
subst 21602 21603 20382 21604 21613
* 142 6294
= 21615 558
refl 20949
law 21617
subst 21616 530 6973 7010 21618
spec 19368 5 19369
subst 21600 20949 20934 21619 21620
subst 21600 20934 20382 21614 21621
refl 21597
law 21623
subst 21599 7778 20382 21622 21624
+ 1 21594
= 21595 21626
= 21593 1
* 17 5297
* 127 1324
= 21630 1
* 5285 142
spec 18483 142 18484
* 69 142
= 19884 4636
refl 21634
law 21636
subst 21635 69 5285 5373 21637
= 1 19884
spec 18494 142 18495
subst 21639 21634 21629 21640 21637
subst 21631 21634 21632 21638 21641
subst 21631 21632 20380 21633 21642
* 17 556
* 127 1422
= 21645 456
refl 21644
law 21647
subst 21646 556 5297 19524 21648
spec 19267 5 19268
subst 21628 21644 21629 21649 21650
subst 21628 21629 20380 21643 21651
refl 21592
law 21653
subst 21627 21591 20380 21652 21654
subst 21596 21597 20402 21625 21655
spec 20963 5 20970
subst 21590 21592 20402 21656 21657
= 20368 265
refl 1421
law 21660
subst 21659 1420 20891 20991 21661
subst 21587 21588 20402 21658 21662
refl 1425
law 21664
subst 21586 1421 20402 21663 21665
subst 21459 21517 21461 21584 21666
subst 21459 21461 20404 21516 21667
refl 1431
law 21669
subst 21458 1425 20404 21668 21670
subst 20376 21277 21112 21456 21671
subst 20376 21112 20389 21276 21672
subst 20376 20389 1438 21111 21673
gen 21674
gen 21675
gen 21676
gen 21677
gen 21678
gen 21679
mp 1445 20366 21680
intro 21681
imp 736 1388
spec 21683 1 1986
* 250 1
= 21685 726
imp 21686 89
all 21687
imp 21688 89
spec 1401 1 1986
spec 1400 127 21690
= 21685 727
imp 21692 89
all 21693
imp 21694 89
= 21685 260
imp 21696 89
all 21697
imp 21698 89
= 788 5
imp 21700 89
all 21701
imp 21702 89
= 788 10227
imp 21704 89
all 21705
imp 21706 89
= 788 1796
imp 21708 89
all 21709
imp 21710 89
imp 21707 21711
imp 21703 21712
= 19237 5
imp 21714 89
all 21715
imp 21716 89
= 19237 18
imp 21718 89
all 21719
imp 21720 89
= 19237 17
imp 21722 89
all 21723
imp 21724 89
imp 21721 21725
imp 21717 21726
all 21727
spec 514 252 1986
spec 21728 260 21729
spec 21713 249 21730
spec 794 1 1986
spec 793 17 21732
mp 329 21733 1986
mp 21699 21731 21734
= 1 727
refl 261
law 21737
subst 21736 261 250 1986 21738
spec 793 5 21732
mp 806 21740 1986
subst 21703 250 261 21739 21741
mp 21695 21735 21742
mp 21689 21691 21743
mp 325 21684 21744
mp 329 21745 1986
intro 21746
intro 21747
gen 21748
intro 21749
intro 21750
gen 21751
gen 21752
gen 21753
mp 1418 21682 21754
intro 21755
= 21685 249
imp 21757 89
all 21758
imp 21759 89
spec 1400 5 21690
imp 21703 21707
imp 21711 21762
imp 21717 21721
imp 21725 21764
all 21765
spec 1406 252 1986
spec 21766 260 21767
spec 21763 249 21768
spec 793 127 21732
mp 1271 1986 20153
intro 21771
dne 21772
mp 325 21770 21773
mp 21689 21769 21774
mp 1269 1986 1986
intro 21776
intro 21777
mp 1271 1986 21778
intro 21779
dne 21780
mp 329 1986 1986
intro 21782
intro 21783
mp 1268 21781 21784
intro 21785
dne 21786
mp 329 21733 21787
mp 21699 21775 21788
subst 21703 261 250 1986 21789
mp 21760 21761 21790
intro 21791
intro 21792
gen 21793
gen 21794
gen 21795
gen 21796
mp 1413 21756 21797
intro 21798
= 558 588
imp 21800 89
all 21801
imp 21802 89
= 533 3065
imp 21804 89
all 21805
imp 21806 89
= 2769 588
spec 21805 8 1986
* 529 18
= 21810 1
+ 1422 530
= 21812 1
= 542 143
refl 568
law 21815
subst 21814 558 17 1986 21816
+ 1 530
= 21812 21818
refl 2770
law 21820
subst 21819 556 127 1986 21821
subst 21813 568 588 21817 21822
* 529 25
+ 1422 533
= 21824 21825
spec 4589 5 4590
spec 21826 1 21827
subst 21811 2770 588 21823 21828
mp 21808 21809 21829
intro 21830
mp 21807 1986 21831
intro 21832
gen 21833
mp 20129 1986 21834
intro 21835
dne 21836
mp 21803 1986 21837
intro 21838
gen 21839
mp 496 1986 21840
intro 21841
dne 21842
intro 21843
intro 21844
gen 21845
gen 21846
gen 21847
mp 1407 21799 21848
intro 21849
imp 618 1401
all 21851
all 21852
imp 18744 1401
spec 21852 208 1986
spec 21854 1 21855
mp 18740 21856 18748
gen 21857
intro 21858
all 21854
imp 21852 21860
all 21861
imp 18758 1401
all 21863
ind 21852
mp 21864 21865 18790
imp 813 1007
imp 21867 89
imp 21868 89
all 21869
spec 1039 5 1986
mp 924 21871 1986
= 533 142
imp 21873 89
all 21874
imp 21875 89
= 691 5
imp 21877 89
all 21878
imp 21879 89
* 1189 1
= 21881 556
imp 21882 89
all 21883
imp 21884 89
imp 505 21885
all 6352
spec 1299 17 1986
spec 21887 5 21888
spec 21886 1 21889
= 19237 250
imp 21891 89
all 21892
imp 21893 89
imp 21894 505
= 184 529
imp 21896 89
all 21897
imp 21898 89
imp 7165 1401
spec 21900 5 1986
= 7 1189
imp 21902 89
all 21903
imp 21904 89
= 25 17
imp 21906 89
all 21907
imp 21908 89
s 2278
+ 21910 1
= 21911 556
imp 21912 89
all 21913
imp 21914 89
imp 136 21915
imp 455 21916
imp 18897 21917
all 18910
spec 18935 17 18936
spec 21919 5 21920
spec 21918 5 21921
mp 18926 21922 19763
= 0 5
imp 21924 89
= 2 17
imp 21926 89
all 21927
imp 21928 89
spec 18953 5 18954
spec 112 5 1986
mp 21929 21930 21931
= 1137 1
* 17 0
mul0 17
law 21935
= 456 18962
refl 21934
law 21938
subst 21937 0 5 6414 21939
subst 21933 21934 0 21936 21940
= 1 1137
refl 69
law 21943
subst 21942 69 142 1986 21944
subst 2230 69 0 21941 21945
mp 6283 1986 21946
intro 21947
subst 206 0 5 1986 18996
mp 306 21948 21949
intro 21950
mp 21925 21932 21951
mp 279 21923 21952
spec 107 5 1986
mp 21909 21953 21954
subst 21905 1446 5 2353 21955
subst 18776 69 142 1986 21956
mp 21899 21901 21957
spec 21895 1 21958
* 260 249
* 21960 1
* 260 250
= 21961 21962
imp 21963 89
all 21964
imp 21965 89
= 249 0
imp 21967 89
= 260 0
imp 21969 89
* 726 260
* 21971 1
* 726 5
= 21972 21973
imp 21974 89
all 21975
imp 21976 89
imp 21977 21717
imp 21970 21978
= 726 0
imp 21980 89
* 1796 17
* 21982 1
* 1796 5
= 21983 21984
imp 21985 89
all 21986
imp 21987 89
imp 21988 484
imp 21981 21989
all 21990
spec 1305 249 1986
spec 21991 250 21992
spec 21979 252 21993
spec 294 17 1986
mp 1301 21995 19860
mp 21968 21994 21996
= 21972 5
imp 21998 89
all 21999
imp 22000 89
* 249 252
= 726 1
* 70 70
= 19891 1
* 1 249
* 1 22006
= 1 21962
= 21962 1
* 1 265
* 17 22010
* 127 19899
= 22012 1
* 17 265
* 1 22014
= 19954 59
= 19953 1
* 265 17
spec 18428 17 18429
* 70 17
= 19959 263
refl 22020
law 22022
subst 22021 70 265 5390 22023
= 1 19959
spec 5588 17 18442
subst 22025 22020 22014 22026 22023
subst 22017 22020 22018 22024 22027
subst 22017 22018 22006 22019 22028
refl 22015
law 22030
subst 22016 22014 22006 22029 22031
spec 18428 265 18429
* 70 265
* 163 5286
* 1 5286
= 22035 22036
refl 22034
law 22038
subst 22037 70 265 5390 22039
= 1 22035
spec 5588 265 18442
subst 22041 22034 22011 22042 22039
subst 22013 22034 266 22040 22043
subst 22013 266 22015 22033 22044
subst 22013 22015 22007 22032 22045
* 17 19842
* 127 19862
= 22048 456
= 19862 1
* 1 70
= 19923 59
refl 22051
law 22053
subst 22052 70 265 5390 22054
* 265 1
spec 18428 1 18429
* 70 1
= 19930 64
refl 22058
law 22060
subst 22059 70 265 5390 22061
= 1 19930
spec 5588 1 18442
subst 22063 22058 19842 22064 22061
subst 22050 22058 22056 22062 22065
subst 22050 22056 22051 22057 22066
subst 22050 22051 22010 22055 22067
refl 22047
law 22069
subst 22049 19842 22010 22068 22070
spec 19253 252 19254
subst 22009 22047 22011 22071 22072
subst 22009 22011 22007 22046 22073
refl 22002
law 22075
subst 22008 22002 22007 22074 22076
= 19950 1
subst 22078 22015 22007 22032 22033
* 265 70
= 19975 18426
refl 22080
law 22082
subst 22081 70 265 5390 22083
* 1 163
= 19891 22085
refl 22004
law 22087
subst 22086 70 265 5390 22088
subst 22005 22080 266 22084 22089
subst 22005 266 22007 22079 22090
subst 22005 22007 22002 22077 22091
= 252 19891
= 1 163
refl 70
law 22095
subst 22094 70 127 1986 22096
subst 4967 127 70 22097 17322
subst 22093 70 127 22098 22088
subst 22003 22004 22002 22092 22099
= 12293 1
= 1 21960
= 21960 1
* 17 1334
* 127 22104
= 22105 1
* 127 1334
* 17 22107
= 22108 70
= 22107 1
* 5285 17
spec 18483 17 18484
* 1137 127
= 22113 263
refl 5577
law 22115
subst 22114 69 5285 5373 22116
= 1 22113
spec 18494 17 18495
subst 22118 5577 5565 22119 22116
subst 22110 5577 22111 22117 22120
subst 22110 22111 5489 22112 22121
refl 5566
law 22123
subst 22109 5565 5489 22122 22124
spec 18483 5285 18484
* 1137 1334
* 1 1334
= 22127 22128
refl 5601
law 22130
subst 22129 69 5285 5373 22131
= 1 22127
spec 18494 5285 18495
subst 22133 5601 5561 22134 22131
subst 22106 5601 5689 22132 22135
subst 22106 5689 5566 22126 22136
subst 22106 5566 5490 22125 22137
* 127 249
* 127 22139
= 22140 456
= 22139 1
* 17 1137
= 22143 70
refl 5620
law 22145
subst 22144 69 5285 5373 22146
* 5285 5
spec 18483 5 18484
* 1137 17
= 22150 265
refl 5628
law 22152
subst 22151 69 5285 5373 22153
= 1 22150
spec 18494 5 18495
subst 22155 5628 5615 22156 22153
subst 22142 5628 22148 22154 22157
subst 22142 22148 5620 22149 22158
subst 22142 5620 5560 22147 22159
refl 5616
law 22161
subst 22141 5615 5560 22160 22162
spec 19253 250 19254
subst 22103 5616 5561 22163 22164
subst 22103 5561 5490 22138 22165
refl 5484
law 22167
subst 22102 5484 5490 22166 22168
* 1334 1334
= 22170 1
subst 22171 5566 5490 22125 22126
* 1334 1137
= 22173 5712
refl 17057
law 22175
subst 22174 69 5285 5373 22176
* 1 1137
= 12293 22178
refl 12278
law 22180
subst 22179 69 5285 5373 22181
subst 22101 17057 5689 22177 22182
subst 22101 5689 5490 22172 22183
subst 22101 5490 5484 22169 22184
= 252 12293
subst 4216 142 69 21945 16748
subst 22186 69 142 22187 22181
subst 19890 12278 5484 22185 22188
subst 2621 726 5484 22189 1986
subst 22001 260 22002 22100 22190
mp 21966 21997 22191
mp 792 21959 22192
mp 484 21890 22193
subst 19796 69 142 1986 22194
subst 21880 70 127 1986 22195
mp 21876 1986 22196
intro 22197
gen 22198
mp 4744 1986 22199
intro 22200
dne 22201
intro 22202
* 726 1
= 22204 260
imp 22205 89
all 22206
imp 22207 89
= 70 726
imp 22209 89
all 22210
imp 22211 89
= 456 1796
imp 22213 89
all 22214
imp 22215 89
= 7594 5
imp 22217 89
all 22218
imp 22219 89
imp 22220 505
imp 22216 22221
= 558 5
imp 22223 89
all 22224
imp 22225 89
imp 484 22226
imp 20130 22227
all 22228
spec 854 5 1986
spec 22229 260 22230
spec 22222 249 22231
= 456 530
imp 22233 89
all 22234
imp 22235 89
imp 1310 22236
spec 20136 127 20137
spec 22237 127 22238
mp 2699 22239 1986
mp 22212 22232 22240
mp 22208 22241 1986
mp 20054 20117 22242
mp 4745 22203 22243
mp 1102 1986 22244
intro 22245
gen 22246
mp 328 1986 22247
intro 22248
dne 22249
intro 22250
mp 21867 1986 21784
intro 22252
dne 22253
mp 329 22251 22254
intro 22255
mp 21867 1986 4769
intro 22257
dne 22258
mp 813 22256 22259
intro 22260
mp 21868 22261 1986
mp 497 1986 22262
intro 22263
gen 22264
mp 21870 21872 22265
intro 22266
dne 22267
mp 484 1986 22268
intro 22269
subst 1011 5 51 1986 6413
subst 806 51 5 22271 6385
mp 484 1986 22272
intro 22273
mp 924 22270 22274
intro 22275
dne 22276
mp 484 1986 22277
intro 22278
= 48 250
imp 22280 89
all 22281
imp 22282 89
= 3825 1
spec 482 0 1986
= 21934 1
spec 302 1 1986
mp 292 22287 1986
subst 807 1 0 22288 2602
mul0 5
law 22290
subst 22286 0 1 22289 22291
mp 22284 22285 22292
intro 22293
intro 22294
spec 832 252 1986
mp 22283 22296 1986
mp 292 22295 22297
intro 22298
= 59 249
imp 22300 89
all 22301
imp 22302 89
= 249 1
= 252 246
subst 22305 0 5 6414 20227
subst 22304 246 0 18084 22306
subst 22303 250 0 22307 1986
mp 22283 22299 22308
mp 484 1986 22309
intro 22310
mp 834 22279 22311
intro 22312
dne 22313
intro 22314
gen 22315
intro 22316
imp 1136 1401
spec 22318 1 1986
mp 434 22319 20277
intro 22320
gen 22321
mp 21852 22317 22322
intro 22323
gen 22324
intro 22325
gen 22326
mp 21862 21866 22327
mp 21853 21859 22328
mp 1402 21850 22329
intro 22330
imp 1338 806
imp 806 1338
imp 22333 89
imp 22332 22334
= 59 5432
imp 22336 89
all 22337
imp 22338 89
imp 22339 329
imp 329 22339
imp 22341 89
imp 22340 22342
imp 22343 89
imp 19792 22344
imp 19796 325
imp 325 19796
imp 22347 89
imp 22346 22348
imp 22349 89
imp 1374 22350
all 22351
spec 1386 5 1986
spec 22352 17 22353
spec 22345 1 22354
mp 1390 22355 1986
mp 22332 1986 1986
intro 22357
intro 22358
mp 22335 22356 22359
intro 22360
dne 22361
subst 484 69 5285 5373 1986
mp 1338 22362 22363
intro 22364
mp 1391 1986 22365
subst 21942 69 5285 5373 21944
spec 17356 17 17357
mp 806 22368 1986
subst 484 5285 69 22367 22369
intro 22370
mp 1392 22366 22371
intro 22372
intro 22373
gen 22374
gen 22375
gen 22376
mp 1399 22331 22377
intro 22378
= 59 163
imp 22380 89
all 22381
imp 22382 89
imp 329 1360
imp 806 22384
all 22385
imp 22386 89
imp 1356 22387
imp 22388 89
imp 22389 89
imp 97 22390
imp 22391 89
= 55 127
imp 22393 89
all 22394
imp 22395 89
imp 325 1360
imp 329 22397
all 22398
imp 22399 89
imp 22396 22400
imp 22401 89
imp 22402 89
imp 1356 22403
imp 22404 89
= 59 1189
imp 22406 89
all 22407
imp 22408 89
= 59 2242
imp 22410 89
all 22411
imp 22412 89
imp 22409 22413
imp 19796 22414
imp 22405 22415
= 55 142
imp 22417 89
all 22418
imp 22419 89
imp 736 1360
imp 325 22421
all 22422
imp 22423 89
imp 22420 22424
imp 22425 89
imp 22426 89
imp 22396 22427
imp 22428 89
= 59 2497
imp 22430 89
all 22431
imp 22432 89
imp 1333 22433
imp 1338 22434
imp 22429 22435
all 22436
imp 732 325
imp 736 22438
all 22439
imp 22440 89
imp 1310 22441
imp 22442 89
imp 22443 89
imp 1314 22444
imp 22445 89
imp 1328 1338
imp 1333 22447
imp 22446 22448
all 22449
all 22450
spec 1345 1 1986
spec 1344 5 22452
spec 22451 51 22453
spec 22437 17 22454
spec 22416 1 22455
spec 1371 1 1986
spec 1370 5 22457
mp 1374 22458 1986
mp 22392 22456 22459
= 265 70
spec 22381 17 1986
subst 22094 70 265 5390 22096
mp 22461 22462 22463
intro 22464
mp 22383 22460 22465
mp 1378 22466 1986
subst 484 2497 17 2756 22467
intro 22468
mp 1379 1986 22469
spec 17345 5 17346
mp 329 22471 1986
intro 22472
mp 1380 22470 22473
intro 22474
intro 22475
gen 22476
gen 22477
gen 22478
mp 1387 22379 22479
intro 22480
spec 97 5 1986
mp 1356 1986 22482
mp 97 1986 6385
spec 1348 1 1986
spec 1347 51 22485
mp 329 20290 1986
mp 806 22487 1986
mp 317 22486 22488
intro 22489
intro 22490
gen 22491
mp 1363 22484 22492
intro 22493
mp 1366 22483 22494
intro 22495
intro 22496
gen 22497
gen 22498
mp 1372 22481 22499
intro 22500
subst 505 5 1 1986 20239
intro 22502
gen 22503
gen 22504
mp 1349 22501 22505
intro 22506
= 59 5325
imp 22508 89
all 22509
imp 22510 89
= 59 19245
imp 22512 89
all 22513
imp 22514 89
= 59 12414
imp 22516 89
all 22517
imp 22518 89
imp 22519 806
imp 22515 22520
all 22521
imp 22522 89
imp 22511 22523
imp 22524 89
imp 22525 89
imp 19784 22526
imp 22527 89
imp 22528 89
all 22529
= 59 19320
imp 22531 89
all 22532
imp 22533 89
imp 22534 1077
all 22535
imp 22536 89
imp 806 22537
imp 22538 89
imp 22539 89
imp 22515 22540
imp 22541 89
imp 22542 89
all 22543
imp 22544 89
spec 1290 5297 1986
spec 22545 5286 22546
= 70 5432
imp 22548 89
all 22549
imp 22550 89
= 456 5325
imp 22552 89
all 22553
imp 22554 89
= 456 18619
imp 22556 89
all 22557
imp 22558 89
mp 22525 1986 1986
intro 22560
intro 22561
mp 22527 1986 22562
intro 22563
dne 22564
mp 22522 1986 1986
intro 22566
intro 22567
mp 22524 22565 22568
intro 22569
dne 22570
spec 22521 17 22571
= 1324 1324
spec 22557 529 1986
refl 1324
law 22575
mp 22573 22574 22576
intro 22577
mp 22559 22572 22578
= 1329 1329
spec 22553 142 1986
refl 1329
law 22582
mp 22580 22581 22583
intro 22584
mp 22555 22579 22585
= 456 4577
imp 22587 89
all 22588
imp 22589 89
= 70 4577
imp 22591 89
all 22592
imp 22593 89
imp 505 22226
imp 1102 22595
= 533 17
imp 22597 89
all 22598
imp 22599 89
imp 484 20294
imp 22600 22601
all 22602
spec 854 17 1986
spec 22603 5 22604
spec 22596 5432 22605
= 456 12414
imp 22607 89
all 22608
imp 22609 89
= 456 19245
imp 22611 89
all 22612
imp 22613 89
= 59 12575
imp 22615 89
all 22616
imp 22617 89
imp 22618 329
imp 22534 22619
= 70 12414
imp 22621 89
all 22622
imp 22623 89
all 22620
imp 22625 89
imp 22624 22626
= 70 19245
imp 22628 89
all 22629
imp 22630 89
imp 22627 89
imp 22632 89
imp 22631 22633
mp 22632 1986 1986
intro 22635
intro 22636
mp 22634 1986 22637
intro 22638
dne 22639
mp 22625 1986 1986
intro 22641
intro 22642
mp 22627 22640 22643
intro 22644
dne 22645
spec 22620 17 22646
mp 22614 22647 1986
mp 22610 22648 1986
mp 497 22606 22649
= 59 4583
imp 22651 89
all 22652
imp 22653 89
spec 6352 142 6356
imp 2609 732
imp 2645 22656
= 533 688
imp 22658 89
all 22659
imp 22660 89
all 22657
imp 22662 89
imp 22661 22663
= 533 2128
imp 22665 89
all 22666
imp 22667 89
imp 22664 89
imp 22669 89
imp 22668 22670
mp 22669 1986 1986
intro 22672
intro 22673
mp 22671 1986 22674
intro 22675
dne 22676
mp 22662 1986 1986
intro 22678
intro 22679
mp 22664 22677 22680
intro 22681
dne 22682
spec 22657 1 22683
= 6277 19245
imp 22685 89
all 22686
imp 22687 89
spec 6291 688 6304
mp 6282 22689 1986
subst 18979 456 5 1986 18981
mp 22631 1986 1986
intro 22692
intro 22693
mp 22634 1986 22694
intro 22695
dne 22696
subst 22534 5 456 22691 22697
mp 22688 22690 22698
mp 2609 22684 22699
= 6277 12414
imp 22701 89
all 22702
imp 22703 89
spec 6291 529 6304
mp 6282 22705 1986
mp 22624 1986 1986
intro 22707
intro 22708
mp 22627 22640 22709
intro 22710
dne 22711
subst 22618 5 456 22691 22712
mp 22704 22706 22713
mp 732 22700 22714
mp 736 22655 22715
subst 22654 456 5 1986 22716
mp 22594 22650 22717
mp 22590 1986 22718
intro 22719
gen 22720
mp 504 22586 22721
intro 22722
dne 22723
mp 22551 1986 22724
intro 22725
gen 22726
mp 22530 22547 22727
intro 22728
dne 22729
mp 1338 1986 22730
intro 22731
= 1 1334
= 263 0
spec 49 17 1986
subst 22734 0 5 6414 22735
refl 5285
law 22737
subst 22733 5285 0 22736 22738
spec 102 1 1986
subst 484 0 5285 22739 22740
mp 1338 1986 22741
intro 22742
mp 834 22732 22743
intro 22744
dne 22745
intro 22746
intro 22747
intro 22748
gen 22749
gen 22750
gen 22751
gen 22752
gen 22753
mp 1346 22507 22754
intro 22755
spec 495 1 1986
mp 6282 19206 1986
= 163 17
* 163 208
= 22760 235
* 161 208
= 22762 2206
= 161 127
imp 22763 22764
* 1419 208
= 22766 236
= 1419 5
imp 22767 22768
all 22769
spec 244 163 1986
spec 22770 17 22771
spec 22765 1 22772
= 19936 456
= 21023 1
* 1189 5
* 4603 17
= 22777 1
subst 22778 161 1329 18673 1986
= 1 22777
= 22777 265
refl 22776
law 22782
subst 22781 1189 5432 12794 22783
subst 22778 7855 20381 21044 22784
subst 22780 22776 20381 22785 22783
subst 22775 21020 20381 21021 21027
subst 22775 20381 22776 22786 22787
subst 22775 22776 1329 22779 22788
subst 22774 142 208 1986 22789
mp 22761 22773 22790
mp 22759 1986 22791
intro 22792
gen 22793
mp 19205 22758 22794
intro 22795
dne 22796
mp 481 22757 22797
intro 22798
mp 497 1986 22799
intro 22800
gen 22801
mp 1295 1986 22802
intro 22803
dne 22804
intro 22805
intro 22806
gen 22807
gen 22808
gen 22809
mp 1306 22756 22810
intro 22811
= 21881 161
imp 22813 89
all 22814
imp 22815 89
spec 22814 1 1986
= 22776 1
* 142 163
= 22819 558
refl 18493
law 22821
subst 22820 70 5 1986 22822
= 1 22819
= 22819 1
* 127 265
= 21382 1
= 21391 59
refl 22178
law 22829
subst 22828 1137 1334 18604 22830
* 263 17
spec 19173 17 19174
* 456 17
= 21399 263
refl 22834
law 22836
subst 22835 456 263 5365 22837
= 1 21399
spec 18439 17 19188
subst 22839 22834 22826 22840 22837
subst 22827 22834 22832 22838 22841
subst 22827 22832 22178 22833 22842
subst 22827 22178 22128 22831 22843
subst 22820 70 265 5390 22822
subst 22825 22826 22128 22844 22845
subst 22824 18493 22128 22846 22822
= 7855 1
* 17 263
= 21017 1
* 265 127
spec 18428 127 18429
* 70 127
= 21022 2308
refl 22853
law 22855
subst 22854 70 265 5390 22856
= 1 21022
spec 5588 127 18442
subst 22858 22853 22849 22859 22856
subst 22850 22853 22851 22857 22860
subst 22850 22851 22128 22852 22861
= 21033 456
refl 18482
law 22864
subst 22863 456 263 5365 22865
spec 20007 1 20008
subst 22848 18482 22849 22866 22867
subst 22848 22849 22128 22862 22868
= 22776 64
refl 1292
law 22871
subst 22870 1137 1334 18604 22872
subst 22818 5712 22128 22869 22873
subst 22818 22128 18493 22847 22874
subst 22818 18493 163 22823 22875
mp 1293 22817 22876
intro 22877
mp 22816 1986 22878
intro 22879
gen 22880
mp 483 1986 22881
intro 22882
dne 22883
intro 22884
gen 22885
gen 22886
gen 22887
mp 1300 22812 22888
intro 22889
imp 736 1077
all 22891
imp 22892 89
imp 806 22893
imp 22894 89
imp 22895 89
imp 325 22896
imp 22897 89
imp 22898 89
all 22899
imp 22900 89
imp 19085 22901
= 25 142
imp 22903 89
all 22904
imp 22905 89
imp 22906 1285
all 22907
spec 1288 5 1986
spec 22908 5 22909
spec 22902 1 22910
mp 21909 22911 21954
gen 22912
gen 22913
mp 1291 22890 22914
intro 22915
= 25 412
imp 22917 89
all 22918
imp 22919 89
imp 22920 1285
all 22921
all 22922
imp 1288 22923
all 22924
= 25 0
imp 22926 89
all 22927
imp 22928 89
imp 22929 1285
all 22930
all 22931
ind 1288
imp 329 1049
all 22934
imp 22935 89
imp 92 22936
imp 22937 89
imp 22938 89
imp 806 22939
imp 22940 89
spec 1283 1 1986
imp 329 329
imp 806 22943
all 22944
imp 22945 89
imp 20234 22946
imp 22947 89
imp 22948 89
imp 484 22949
imp 22950 89
spec 492 5 1986
mp 22929 22952 1986
subst 1011 5 0 22953 6413
spec 1057 1 1986
subst 22951 0 5 22954 22955
mp 22941 22942 22956
intro 22957
intro 22958
gen 22959
gen 22960
mp 22932 22933 22961
imp 449 807
= 457 17
imp 22964 89
all 22965
imp 22966 89
imp 22967 89
imp 434 22968
imp 22969 89
imp 455 22970
imp 22971 89
imp 22963 22972
imp 22973 89
imp 22974 89
all 22975
spec 1074 5 17631
imp 1272 89
all 22978
imp 22979 89
imp 1125 89
all 22981
= 8 142
imp 22983 89
all 22984
imp 22985 89
= 25 529
imp 22987 89
all 22988
imp 22989 89
imp 22990 1285
= 25 688
imp 22992 89
all 22993
imp 22994 89
imp 22995 1285
all 22996
spec 22997 1 1986
spec 22991 17 22998
= 7 939
imp 23000 89
all 23001
imp 23002 89
spec 797 1 1986
spec 796 127 23004
= 128 939
imp 23006 89
all 23007
imp 23008 89
spec 18887 412 18888
mp 22971 1986 1986
intro 23011
intro 23012
mp 22973 1986 23013
intro 23014
dne 23015
imp 1607 89
= 2 127
imp 23018 89
all 23019
imp 23020 89
spec 18953 17 18954
spec 112 17 1986
mp 23021 23022 23023
subst 206 0 17 1986 18996
mp 449 1986 23025
intro 23026
mp 23017 23024 23027
mp 455 23016 23028
mp 434 1986 1986
intro 23030
intro 23031
mp 22969 23029 23032
intro 23033
dne 23034
mp 434 23010 23035
mp 23009 23036 1986
mp 23003 23005 23037
mp 22986 22999 23038
imp 732 1109
all 23040
imp 23041 89
imp 325 23042
imp 23043 89
imp 23044 89
imp 736 23045
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
spec 23048 1 1986
= 17 127
imp 6283 23052
+ 533 127
= 23054 142
imp 23055 89
all 23056
imp 23057 89
imp 23058 89
imp 1188 23059
imp 23060 89
imp 19089 23061
imp 23062 89
imp 23053 23063
imp 23064 89
imp 732 806
imp 325 23066
all 23067
imp 23068 89
imp 736 23069
imp 23070 89
imp 23071 89
imp 329 23072
imp 23073 89
imp 23074 23047
imp 23065 23075
imp 6292 740
= 184 688
imp 23078 89
all 23079
imp 23080 89
+ 691 17
= 23082 529
imp 23083 89
all 23084
imp 23085 89
imp 23086 89
imp 23081 23087
imp 23088 89
imp 19099 23089
imp 23090 89
imp 23077 23091
imp 23092 89
imp 2609 806
imp 329 23094
all 23095
imp 23096 89
imp 732 23097
imp 23098 89
imp 23099 89
imp 806 23100
imp 23101 89
imp 2609 23066
all 23103
imp 23104 89
imp 736 23105
imp 23106 89
imp 23107 89
imp 732 23108
imp 23109 89
imp 23102 23110
imp 23093 23111
all 23112
imp 18957 1243
= 275 2128
imp 23115 89
all 23116
imp 23117 89
= 184 2128
imp 23119 89
all 23120
imp 23121 89
+ 4492 17
= 23123 127
imp 23124 89
all 23125
imp 23126 89
imp 23127 89
imp 23122 23128
imp 23129 89
imp 23118 23130
imp 23131 89
imp 23114 23132
imp 23133 89
imp 2645 806
imp 329 23135
all 23136
imp 23137 89
imp 2609 23138
imp 23139 89
imp 23140 89
imp 806 23141
imp 23142 89
imp 2645 1086
all 23144
imp 23145 89
imp 329 23146
imp 23147 89
imp 23148 89
imp 2609 23149
imp 23150 89
imp 23143 23151
imp 23134 23152
all 23153
all 23154
spec 1277 127 1986
spec 23155 17 23156
spec 23113 5 23157
spec 23076 1 23158
mp 1264 23159 1986
mp 1125 23160 1986
mp 1272 23051 23161
intro 23162
mp 23050 1986 23163
intro 23164
gen 23165
mp 22982 23039 23166
intro 23167
dne 23168
mp 22980 1986 23169
intro 23170
gen 23171
mp 22976 22977 23172
intro 23173
dne 23174
mp 1285 1986 23175
intro 23176
subst 22951 0 5 6414 22955
mp 22941 22942 23178
intro 23179
mp 1285 1986 23180
intro 23181
mp 834 23177 23182
intro 23183
dne 23184
intro 23185
gen 23186
gen 23187
intro 23188
gen 23189
mp 22925 22962 23190
mp 1289 22916 23191
intro 23192
imp 736 23066
all 23194
imp 23195 89
imp 736 23196
imp 23197 89
imp 23198 89
imp 325 23199
imp 23200 89
imp 23201 23047
imp 732 1077
all 23203
imp 23204 89
imp 806 23205
imp 23206 89
imp 23207 89
imp 736 23208
imp 23209 89
imp 329 23066
all 23211
imp 23212 89
imp 736 23213
imp 23214 89
imp 23215 89
imp 806 23216
imp 23217 89
imp 23210 23218
all 23219
spec 1097 17 1986
spec 23220 127 23221
spec 23202 1 23222
+ 142 533
= 642 23224
imp 23225 89
all 23226
imp 23227 89
imp 23228 89
all 23229
imp 23230 89
+ 529 691
= 6890 23232
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 23074 23201
imp 23239 23240
+ 529 4491
= 23242 18253
imp 23243 89
all 23244
imp 23245 89
imp 23246 89
all 23247
imp 23248 89
imp 736 23094
all 23250
imp 23251 89
imp 732 23252
imp 23253 89
imp 23254 89
imp 325 23255
imp 23256 89
imp 23257 23102
imp 23249 23258
all 23259
+ 142 16874
= 23261 18143
imp 23262 89
all 23263
imp 23264 89
imp 23265 89
all 23266
imp 23267 89
imp 325 23135
all 23269
imp 23270 89
imp 2609 23271
imp 23272 89
imp 23273 89
imp 329 23274
imp 23275 89
imp 23276 23143
imp 23268 23277
all 23278
all 23279
spec 1130 127 1986
spec 23280 5 23281
spec 23260 17 23282
spec 23241 1 23283
imp 6283 450
+ 533 5
= 23286 142
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
imp 1198 23291
imp 23292 89
imp 19089 23293
imp 23294 89
imp 23285 23295
imp 23296 89
+ 17 689
= 23298 23232
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 23297 23305
spec 6676 127 6677
spec 23306 5 23307
mp 1264 23308 1986
mp 23231 23284 23309
mp 1125 23310 1986
mp 1117 23223 23311
intro 23312
intro 23313
gen 23314
gen 23315
gen 23316
gen 23317
mp 1278 23193 23318
intro 23319
imp 449 206
+ 163 1
= 23322 142
imp 23323 89
imp 1136 23324
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
imp 455 23329
imp 23330 89
imp 23321 23331
imp 23332 89
imp 23333 89
all 23334
= 435 529
imp 23336 89
imp 434 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 279 23342
imp 23343 89
imp 1155 23344
imp 23345 89
imp 23346 89
all 23347
imp 23348 89
spec 1163 17 1986
spec 23349 5 23350
+ 529 558
= 557 23352
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
spec 23357 1 1986
+ 5 70
+ 127 21934
= 23361 23362
spec 1232 0 1986
= 516 1
+ 163 17
= 23366 1
+ 142 18962
= 1 23368
= 23368 1
+ 127 0
add0 127
law 23372
= 23368 143
refl 23362
law 23375
subst 23374 21934 0 21936 23376
subst 23370 23371 127 23373 23377
subst 23369 23362 127 23378 23376
imp 449 1732
+ 456 17
= 23381 142
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
imp 635 23386
imp 23387 89
imp 455 23388
imp 23389 89
imp 23380 23390
imp 23391 89
imp 1242 306
= 162 529
imp 23394 89
imp 1198 23395
imp 23396 89
imp 23397 89
all 23398
imp 23399 89
imp 1248 23400
imp 23401 89
imp 23393 23402
imp 23403 89
imp 1242 4967
+ 558 5
= 23406 529
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
imp 1136 23411
imp 23412 89
imp 1248 23413
imp 23414 89
imp 23405 23415
imp 23416 89
imp 23417 23323
imp 23404 23418
imp 6283 306
+ 1422 1
= 23421 688
imp 23422 89
imp 7165 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
imp 19089 23428
imp 23429 89
imp 23420 23430
imp 23431 89
imp 6283 4216
= 23286 688
imp 23434 89
all 23435
imp 23436 89
imp 23437 89
imp 1198 23438
imp 23439 89
imp 19089 23440
imp 23441 89
imp 23433 23442
imp 23443 89
imp 23444 1200
imp 23432 23445
all 23446
= 1138 2128
imp 23448 89
imp 1136 23449
imp 23450 89
imp 23451 89
all 23452
imp 23453 89
imp 455 23454
imp 23455 89
imp 1132 23456
imp 23457 89
imp 449 4251
= 457 2128
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 434 23464
imp 23465 89
imp 455 23466
imp 23467 89
imp 23459 23468
imp 23469 89
= 435 688
imp 23470 23471
imp 23458 23472
all 23473
all 23474
spec 1228 127 1986
spec 23475 17 23476
spec 23447 1 23477
spec 23419 5 23478
mp 23333 23479 1986
mp 23392 23480 1986
subst 23367 127 23362 23379 23481
+ 265 5
= 1 23366
= 23366 42
refl 1060
law 23486
subst 23485 70 265 5390 23487
subst 23484 1060 23483 23488 23487
+ 5 265
spec 6035 265 6036
= 516 25
refl 23361
law 23493
subst 23492 70 265 5390 23494
subst 23365 23490 23483 23491 23495
subst 23365 23483 1060 23489 23496
subst 23365 1060 23362 23482 23497
mp 23363 23364 23498
intro 23499
mp 1234 23360 23500
intro 23501
mp 23359 1986 23502
intro 23503
gen 23504
mp 23335 23351 23505
intro 23506
dne 23507
intro 23508
gen 23509
gen 23510
gen 23511
mp 1241 23320 23512
intro 23513
imp 1242 449
= 19051 529
imp 23516 89
imp 1198 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 1248 23522
imp 23523 89
imp 23515 23524
imp 23525 89
imp 23417 1142
imp 23526 23527
imp 1248 23528
imp 23444 1203
imp 23432 23530
imp 19089 23531
all 23532
imp 23471 89
imp 434 23534
imp 23535 89
imp 23470 23536
imp 23458 23537
imp 455 23538
all 23539
all 23540
spec 1222 127 1986
spec 23541 17 23542
spec 23533 5 23543
spec 23529 1 23544
mp 455 23545 23028
mp 1149 23546 1986
mp 468 23547 1986
mp 436 1986 1986
intro 23549
intro 23550
mp 438 23548 23551
intro 23552
dne 23553
mp 436 1986 23554
intro 23555
+ 1137 5
= 23557 1
mp 451 1986 1986
intro 23559
intro 23560
mp 467 1986 23561
intro 23562
dne 23563
mp 449 23564 1986
= 23557 13
= 1137 265
subst 23567 17 0 1986 21944
subst 21933 1449 0 20329 23568
refl 435
law 23570
subst 23566 69 0 23569 23571
subst 23558 2 1 3842 23572
subst 23558 1 127 23565 23573
mp 436 1986 23574
intro 23575
mp 1301 23556 23576
intro 23577
dne 23578
intro 23579
intro 23580
gen 23581
gen 23582
gen 23583
gen 23584
mp 1229 23514 23585
intro 23586
mp 1146 1986 1986
intro 23588
intro 23589
mp 1148 1986 23590
intro 23591
dne 23592
mp 455 23593 1986
= 23557 142
imp 23595 89
imp 1252 23596
imp 23597 89
= 1253 529
imp 23599 89
all 23600
imp 23601 89
imp 23602 89
imp 1252 23603
imp 23604 89
imp 1188 23600
imp 23606 89
= 19060 688
imp 23608 89
imp 7165 23609
imp 23610 89
imp 1243 89
imp 4356 23612
+ 1189 5
= 23614 529
imp 23615 89
imp 21899 23616
imp 23617 89
= 980 688
imp 23619 89
all 23620
imp 23621 89
+ 4603 17
= 23623 688
imp 23624 89
imp 23622 23625
imp 23626 89
+ 530 1
= 23628 688
imp 23629 89
imp 7165 23630
imp 23631 89
= 142 5
imp 23633 1206
imp 23634 89
imp 23632 23635
imp 23627 23636
= 940 2128
imp 23638 89
all 23639
imp 23640 89
+ 4605 127
= 23642 2128
imp 23643 89
imp 23641 23644
imp 23645 89
+ 689 1
= 23647 2128
imp 23648 89
imp 18871 23649
imp 23650 89
= 529 5
imp 23652 4357
imp 23653 89
imp 23651 23654
imp 23646 23655
all 23656
= 980 2641
imp 23658 89
all 23659
imp 23660 89
+ 19888 17
= 23662 2641
imp 23663 89
imp 23661 23664
imp 23665 89
+ 4491 1
= 23667 2641
imp 23668 89
imp 18875 23669
imp 23670 89
= 688 5
imp 23672 1206
imp 23673 89
imp 23671 23674
imp 23666 23675
all 23676
all 23677
= 980 3020
imp 23679 89
all 23680
imp 23681 89
* 2641 127
+ 23683 17
= 23684 3020
imp 23685 89
imp 23682 23686
imp 23687 89
= 7 3020
imp 23689 89
all 23690
imp 23691 89
+ 16874 1
= 23693 3020
imp 23694 89
imp 23692 23695
imp 23696 89
imp 23697 1208
imp 23688 23698
all 23699
all 23700
all 23701
= 1190 4401
imp 23703 89
imp 1188 23704
imp 23705 89
= 1199 4401
imp 23707 89
imp 1198 23708
imp 23709 89
imp 23710 1208
imp 23706 23711
all 23712
all 23713
all 23714
all 23715
spec 1215 529 1986
spec 23716 142 23717
spec 23702 127 23718
spec 23678 5 23719
spec 23657 1 23720
spec 23637 17 23721
mp 23618 23722 1986
mp 23607 23723 1986
mp 1243 1986 1986
intro 23725
intro 23726
mp 23613 23724 23727
intro 23728
dne 23729
subst 23611 5 17 23730 1986
intro 23731
mp 1188 1986 1986
mp 23599 23733 1986
intro 23734
mp 23607 23732 23735
mp 1194 1986 23736
intro 23737
gen 23738
mp 23601 1986 23739
intro 23740
dne 23741
intro 23742
mp 23602 1986 1986
intro 23744
intro 23745
mp 23604 1986 23746
intro 23747
dne 23748
mp 23602 23743 23749
intro 23750
mp 1252 1986 1986
intro 23752
intro 23753
mp 23604 1986 23754
intro 23755
dne 23756
mp 1252 23751 23757
intro 23758
imp 1242 740
imp 1248 23605
imp 23761 89
imp 23760 23762
mp 23761 1986 1986
intro 23764
intro 23765
mp 23763 1986 23766
intro 23767
dne 23768
mp 1248 23769 1986
mp 23605 23759 23770
intro 23771
mp 1139 1986 1986
intro 23773
intro 23774
mp 1141 1986 23775
intro 23776
dne 23777
mp 1139 23772 23778
intro 23779
mp 1136 1986 1986
intro 23781
intro 23782
mp 1141 1986 23783
intro 23784
dne 23785
mp 1136 23780 23786
intro 23787
mp 1142 23788 1986
mp 23598 1986 23789
intro 23790
gen 23791
mp 1144 23594 23792
intro 23793
dne 23794
intro 23795
intro 23796
intro 23797
gen 23798
gen 23799
gen 23800
gen 23801
mp 1223 23587 23802
intro 23803
spec 410 142 1986
= 275 412
imp 23806 89
all 23807
imp 23808 89
= 275 939
imp 23810 89
all 23811
imp 23812 89
= 940 5
imp 23814 89
all 23815
imp 23816 89
imp 23817 283
imp 23813 23818
spec 19124 183 19125
spec 23819 142 23820
imp 112 315
spec 190 0 1986
spec 23822 17 23823
mp 23021 23824 23023
mp 23809 23821 23825
intro 23733
intro 23827
mp 1193 1986 23828
intro 23829
dne 23830
mp 1188 23826 23831
mp 19089 23805 23832
= 142 17
imp 1204 89
imp 23834 23835
imp 23836 89
= 940 6
imp 23838 89
all 23839
imp 23840 89
* 208 142
+ 23842 127
= 23843 688
imp 23844 89
imp 23841 23845
imp 23846 89
* 208 17
+ 23848 5
= 23849 688
imp 23850 89
imp 188 23851
imp 23852 89
= 128 529
imp 23854 89
all 23855
imp 23856 89
= 2844 127
imp 23858 89
all 23859
imp 23860 89
= 8 688
imp 23862 89
all 23863
imp 23864 89
imp 23865 2230
imp 7139 23866
spec 229 142 1986
spec 23867 17 23868
= 980 183
imp 23870 89
all 23871
imp 23872 89
* 6 127
+ 23874 17
= 23875 2128
+ 58 142
= 23877 2128
imp 23878 22986
imp 23876 23879
imp 23873 23880
= 940 412
imp 23882 89
all 23883
imp 23884 89
* 183 5
+ 23886 127
= 23887 2641
* 183 1
+ 23889 529
= 23890 2641
imp 23891 219
imp 23888 23892
imp 23885 23893
all 23894
= 7131 939
imp 23896 89
all 23897
imp 23898 89
* 412 5
+ 23900 142
= 23901 3020
+ 417 17
= 23903 3020
imp 23904 219
imp 23902 23905
imp 23899 23906
all 23907
all 23908
= 1171 4401
= 1174 4401
imp 23911 219
imp 23910 23912
imp 1169 23913
all 23914
all 23915
all 23916
v n11
= 1171 23918
= 1174 23918
imp 23920 219
imp 23919 23921
imp 1169 23922
all 23923
all 23924
all 23925
all 23926
spec 1183 688 1986
spec 23927 1 23928
spec 23917 5 23929
spec 23909 127 23930
spec 23895 17 23931
spec 23881 142 23932
mp 188 23933 1986
mp 23850 23934 1986
mp 23844 23935 1986
mp 23861 23869 23936
= 7131 183
imp 23938 89
all 23939
imp 23940 89
* 6 529
+ 23942 142
= 23943 2128
+ 58 17
= 23945 2128
imp 23946 23865
imp 23944 23947
imp 23941 23948
= 7147 412
imp 23950 89
all 23951
imp 23952 89
+ 23886 529
= 23954 2641
+ 23889 127
= 23956 2641
imp 23957 219
imp 23955 23958
imp 23953 23959
all 23960
= 17855 939
imp 23962 89
all 23963
imp 23964 89
+ 23900 688
= 23966 3020
imp 23967 23905
imp 23965 23968
all 23969
all 23970
spec 23917 127 23929
spec 23971 5 23972
spec 23961 142 23973
spec 23949 17 23974
mp 23841 23975 1986
mp 23844 23976 1986
mp 23850 23977 1986
mp 23857 23937 23978
mp 23834 1986 23979
+ 23842 5
= 23843 23981
= 3222 42
imp 23983 23834
= 6994 13
imp 23985 23652
all 23986
spec 46 127 1986
spec 23987 5 23988
spec 23984 23842 23989
= 23943 1
= 23875 23945
subst 4216 142 17 23979 16748
refl 23849
law 23994
subst 23992 17 142 23993 23995
= 1 23875
subst 23997 23849 688 1986 23995
subst 17189 23849 23981 23996 23998
subst 23991 688 23981 23999 1986
mp 23982 23990 24000
mp 1204 23980 24001
intro 24002
intro 24003
mp 23850 1986 1986
intro 24005
intro 24006
mp 23852 1986 24007
intro 24008
dne 24009
mp 23850 24004 24010
intro 24011
mp 188 1986 1986
intro 24013
intro 24014
mp 23852 1986 24015
intro 24016
dne 24017
mp 188 24012 24018
intro 24019
+ 263 17
= 24021 2128
imp 24022 89
imp 18776 24023
imp 24024 89
subst 24025 529 208 1986 1986
mp 23853 24020 24026
intro 24027
mp 23844 1986 1986
intro 24029
intro 24030
mp 23846 1986 24031
intro 24032
dne 24033
mp 23844 24028 24034
intro 24035
mp 23841 1986 1986
intro 24037
intro 24038
mp 23846 1986 24039
intro 24040
dne 24041
mp 23841 24036 24042
intro 24043
+ 4636 142
= 24045 2128
imp 24046 89
imp 7143 24047
imp 24048 89
subst 24049 529 208 1986 1986
mp 23847 24044 24050
mp 23837 1986 24051
intro 24052
gen 24053
mp 19291 23833 24054
intro 24055
dne 24056
intro 24057
intro 24058
gen 24059
gen 24060
gen 24061
gen 24062
gen 24063
gen 24064
mp 1216 23804 24065
intro 24066
* 1165 17
+ 24068 142
s 24069
+ 24070 1
= 24071 24069
imp 24072 89
all 24073
imp 24074 89
spec 196 1171 1986
* 1165 5
+ 24077 127
+ 24078 1
= 24079 24069
imp 24080 89
all 24081
imp 24082 89
= 24071 24078
imp 24084 89
all 24085
imp 24086 89
* 7146 127
+ 24088 529
s 24089
+ 24090 1
* 7146 17
+ 24092 142
= 24091 24093
imp 24094 89
all 24095
imp 24096 89
+ 24093 1
= 24098 5
imp 24099 89
all 24100
imp 24101 89
= 24091 5
imp 24103 89
all 24104
imp 24105 89
imp 24102 24106
imp 24097 24107
* 17854 142
+ 24109 688
s 24110
+ 24111 1
= 24112 17
imp 24113 89
all 24114
imp 24115 89
= 24112 5
imp 24117 89
all 24118
imp 24119 89
imp 123 24120
imp 24116 24121
all 24122
s 1171
spec 140 24124 1986
spec 24123 1174 24125
spec 24108 1171 24126
+ 24068 1165
+ 24128 1
= 24129 24078
imp 24130 89
all 24131
imp 24132 89
= 24071 24128
imp 24134 89
all 24135
imp 24136 89
+ 24088 7146
= 24091 24138
imp 24139 89
all 24140
imp 24141 89
+ 24138 1
= 24143 5
imp 24144 89
all 24145
imp 24146 89
imp 24147 24106
imp 24142 24148
+ 1170 939
spec 24123 24150 24125
spec 24149 1174 24151
+ 24068 939
+ 24153 1
= 24154 24128
imp 24155 89
all 24156
imp 24157 89
= 24071 24153
imp 24159 89
all 24160
imp 24161 89
+ 24088 1165
= 24091 24163
imp 24164 89
all 24165
imp 24166 89
+ 24163 1
= 24168 5
imp 24169 89
all 24170
imp 24171 89
imp 24172 24106
imp 24167 24173
+ 1170 412
spec 24123 24175 24125
spec 24174 24150 24176
= 24124 24175
= 24070 1
imp 24179 24106
spec 125 24124 1986
spec 24180 24175 24181
= 1 24153
addS 1170 127
law 24184
refl 24175
law 24186
subst 24183 24175 24124 24185 24187
mp 24178 24182 24188
mp 24162 24177 24189
+ 24068 1
= 24191 24068
imp 24192 89
all 24193
imp 24194 89
+ 24088 1
= 24196 24088
imp 24197 89
all 24198
imp 24199 89
+ 24088 5
= 24168 24201
imp 24202 89
all 24203
imp 24204 89
imp 7143 24205
imp 24200 24206
+ 24109 1
= 24208 24109
imp 24209 89
all 24210
imp 24211 89
+ 24109 17
+ 24213 1
+ 24109 5
= 24214 24215
imp 24216 89
all 24217
imp 24218 89
imp 123 24219
imp 24212 24220
all 24221
s 2641
* 24223 529
+ 24224 1
= 24225 127
imp 24226 89
all 24227
imp 24228 89
+ 24224 17
+ 24230 1
= 24231 150
imp 24232 89
all 24233
imp 24234 89
imp 123 24235
imp 24229 24236
all 24237
all 24238
spec 159 1170 1986
spec 24239 1170 24240
spec 24222 412 24241
spec 24207 939 24242
spec 107 1170 1986
mp 24195 24243 24244
mp 1169 24245 1986
mp 24158 24190 24246
mp 24137 24152 24247
+ 24077 1
= 24249 24078
imp 24250 89
all 24251
imp 24252 89
= 24129 24077
imp 24254 89
all 24255
imp 24256 89
= 24143 24092
imp 24258 89
all 24259
imp 24260 89
+ 24092 1
= 24262 5
imp 24263 89
all 24264
imp 24265 89
imp 24266 24147
imp 24261 24267
+ 24109 17854
+ 24269 1
= 24270 17
imp 24271 89
all 24272
imp 24273 89
= 24270 5
imp 24275 89
all 24276
imp 24277 89
imp 123 24278
imp 24274 24279
all 24280
spec 140 24150 1986
spec 24281 1173 24282
spec 24268 1174 24283
* 1165 183
+ 24285 1
= 24286 24077
imp 24287 89
all 24288
imp 24289 89
= 24129 24285
imp 24291 89
all 24292
imp 24293 89
* 7146 412
= 24143 24295
imp 24296 89
all 24297
imp 24298 89
+ 24295 1
= 24300 5
imp 24301 89
all 24302
imp 24303 89
imp 24304 24147
imp 24299 24305
* 939 6
spec 24281 24307 24282
spec 24306 1173 24308
= 24150 24307
= 24128 1
imp 24311 24147
spec 125 24150 1986
spec 24312 24307 24313
= 1 24285
mulS 939 5
law 24316
refl 24307
law 24318
subst 24315 24307 24150 24317 24319
mp 24310 24314 24320
mp 24294 24309 24321
= 7131 1165
imp 24323 89
all 24324
imp 24325 89
= 7147 7146
imp 24327 89
all 24328
imp 24329 89
* 7146 5
= 24300 24331
imp 24332 89
all 24333
imp 24334 89
imp 18776 24335
imp 24330 24336
= 17855 17854
imp 24338 89
all 24339
imp 24340 89
* 17854 17
+ 24342 1
* 17854 5
= 24343 24344
imp 24345 89
all 24346
imp 24347 89
imp 123 24348
imp 24341 24349
all 24350
+ 24223 1
= 24352 127
imp 24353 89
all 24354
imp 24355 89
* 24223 17
+ 24357 1
= 24358 163
imp 24359 89
all 24360
imp 24361 89
imp 123 24362
imp 24356 24363
all 24364
all 24365
spec 172 939 1986
spec 24366 939 24367
spec 24351 6 24368
spec 24337 1 24369
spec 107 939 1986
mp 24326 24370 24371
mp 201 24372 1986
mp 24290 24322 24373
mp 24257 24284 24374
= 1174 1174
spec 24251 17 1986
refl 1174
law 24378
mp 24376 24377 24379
intro 24380
mp 24253 24375 24381
mp 24133 24248 24382
mp 24087 24127 24383
= 1174 1171
= 24078 1
imp 24386 24102
spec 125 1174 1986
spec 24387 1171 24388
= 1 24069
refl 1171
law 24391
subst 24390 1171 529 1986 24392
subst 24386 529 1171 24393 1986
mp 24385 24389 24394
mp 24083 24384 24395
mp 24075 24076 24396
intro 24397
imp 219 89
spec 620 1 1986
spec 619 5 24400
mp 24399 24401 1986
mp 201 24398 24402
intro 24403
dne 24404
intro 24405
intro 24406
intro 24407
gen 24408
gen 24409
gen 24410
gen 24411
gen 24412
gen 24413
mp 1184 24067 24414
intro 24415
= 435 142
imp 24417 89
imp 434 24418
imp 24419 89
imp 24420 89
all 24421
imp 24422 89
imp 24423 89
all 24424
imp 24425 89
imp 283 24426
spec 447 5 1986
spec 24427 1 24428
mp 206 1986 18997
intro 24430
mp 2171 18956 24431
mp 283 24429 24432
imp 23335 89
imp 1242 206
imp 1203 89
all 24436
imp 24437 89
imp 1248 24438
imp 24439 89
imp 24435 24440
imp 24441 89
imp 24442 89
all 24443
imp 24444 89
spec 24443 5 1986
imp 1142 23526
imp 1203 23432
all 24448
imp 23536 23458
all 24450
all 24451
spec 1153 127 1986
spec 24452 17 24453
spec 24449 5 24454
spec 24447 1 24455
mp 439 24456 1986
mp 1149 24446 24457
intro 24458
mp 24445 1986 24459
intro 24460
gen 24461
mp 441 1986 24462
intro 24463
dne 24464
mp 24434 1986 24465
intro 24466
gen 24467
mp 444 24433 24468
intro 24469
dne 24470
mp 1162 1986 24471
intro 24472
= 0 0
imp 206 24474
+ 3825 1
= 24476 17
imp 24477 89
imp 618 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
imp 283 24483
imp 24484 89
imp 24475 24485
imp 24486 89
spec 1160 0 1986
intro 18996
mp 24475 1986 24489
spec 2172 1 2173
mp 283 24491 1986
mp 347 24492 6433
intro 24493
dne 24494
intro 24495
mp 24484 24490 24496
intro 24497
mp 24487 24488 24498
intro 24499
mp 1162 1986 24500
intro 24501
mp 207 24473 24502
intro 24503
dne 24504
gen 24505
gen 24506
mp 1164 24416 24507
intro 24508
= 275 183
imp 24510 89
all 24511
imp 24512 89
imp 201 283
imp 24513 24514
spec 19124 208 19125
spec 24515 17 24516
spec 23822 1 23823
mp 112 24518 18784
mp 315 24517 24519
mp 438 1986 23032
intro 24521
dne 24522
mp 434 24520 24523
mp 455 19850 24524
mp 1607 24525 19858
intro 24526
dne 24527
intro 24528
mp 1132 1986 24529
spec 1143 1 1986
mp 439 24531 1986
intro 24532
intro 24533
mp 1146 24530 24534
intro 24535
intro 24536
gen 24537
gen 24538
gen 24539
gen 24540
mp 1154 24509 24541
intro 24542
+ 127 69
= 24544 1816
imp 24545 89
all 24546
imp 24547 89
imp 24548 89
all 24549
imp 24550 89
spec 526 1 1986
spec 525 5 24552
+ 142 69
= 24554 1816
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
all 24559
imp 24560 89
+ 142 70
= 24544 24562
imp 24563 89
all 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
+ 142 163
= 24570 18056
imp 24571 89
all 24572
imp 24573 89
imp 24574 89
all 24575
imp 24576 89
+ 529 163
+ 17 456
= 24578 24579
imp 24580 89
all 24581
imp 24582 89
imp 24583 89
all 24584
imp 24585 89
= 24570 24579
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
imp 24586 24593
imp 24577 24594
+ 529 556
= 24596 568
imp 24597 89
all 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
= 24596 559
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
imp 566 24610
imp 24603 24611
all 24612
spec 662 1 1986
spec 661 5 24614
spec 24613 17 24615
spec 24595 0 24616
+ 127 70
= 24554 24618
imp 24619 89
all 24620
imp 24621 89
imp 24622 89
all 24623
imp 24624 89
imp 24586 18063
spec 578 1 1986
spec 577 17 24627
spec 24626 5 24628
= 690 701
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
all 24634
imp 24635 89
imp 24636 24586
imp 20121 24637
+ 127 4491
= 24639 18124
imp 24640 89
all 24641
imp 24642 89
imp 24643 89
all 24644
imp 24645 89
imp 24646 566
imp 19771 24647
all 24648
spec 1107 1 1986
spec 1106 127 24650
spec 24649 17 24651
spec 24638 5 24652
mp 1114 1986 1986
intro 24654
intro 24655
mp 1116 1986 24656
intro 24657
dne 24658
mp 1113 24659 20153
intro 24660
dne 24661
mp 325 24653 24662
mp 550 24663 1986
mp 24625 24629 24664
mp 24569 24617 24665
spec 586 1 1986
spec 585 17 24667
mp 1116 1986 21784
intro 24669
dne 24670
mp 329 24668 24671
mp 24561 24666 24672
mp 24551 24553 24673
mp 806 1986 24674
mp 325 1986 24662
imp 732 329
imp 736 24677
all 24678
imp 24679 89
imp 20121 24680
imp 24681 89
imp 24682 89
imp 2699 24683
mp 24682 1986 1986
intro 24685
intro 24686
mp 24684 1986 24687
intro 24688
dne 24689
mp 24679 1986 1986
intro 24691
intro 24692
mp 24681 24690 24693
intro 24694
dne 24695
spec 24678 1 24696
+ 529 69
= 24698 1816
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
spec 525 127 24552
= 24698 24562
imp 24707 89
all 24708
imp 24709 89
imp 24710 89
all 24711
imp 24712 89
+ 688 163
= 24714 18056
imp 24715 89
all 24716
imp 24717 89
imp 24718 89
all 24719
imp 24720 89
= 24714 24579
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
imp 24586 24728
imp 24721 24729
+ 2128 556
= 24731 568
imp 24732 89
all 24733
imp 24734 89
imp 24735 89
all 24736
imp 24737 89
= 24731 559
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 566 24745
imp 24738 24746
all 24747
spec 661 127 24614
spec 24748 17 24749
spec 24730 0 24750
+ 529 70
= 24554 24752
imp 24753 89
all 24754
imp 24755 89
imp 24756 89
all 24757
imp 24758 89
spec 24626 127 24628
= 23242 18124
imp 24761 89
all 24762
imp 24763 89
imp 24764 89
all 24765
imp 24766 89
imp 24767 24586
imp 2667 24768
= 456 2128
imp 24770 89
all 24771
imp 24772 89
imp 18159 566
imp 24773 24774
all 24775
spec 1106 142 24650
spec 24776 17 24777
spec 24769 127 24778
mp 736 24779 1986
= 6870 18124
imp 24781 89
all 24782
imp 24783 89
imp 24784 89
all 24785
imp 24786 89
+ 17 4491
+ 688 4492
= 24788 24789
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
all 24794
imp 24795 89
imp 24787 24796
+ 17 16874
= 24798 18143
imp 24799 89
all 24800
imp 24801 89
imp 24802 89
all 24803
imp 24804 89
imp 18159 24805
all 24806
spec 578 142 1986
spec 24807 127 24808
spec 24797 17 24809
mp 699 24810 1986
mp 23239 24780 24811
mp 24759 24760 24812
mp 24713 24751 24813
mp 329 24668 1986
mp 24561 24814 24815
mp 24705 24706 24816
mp 325 24697 24817
mp 736 24818 1986
intro 24819
intro 24820
gen 24821
mp 1119 24676 24822
intro 24823
mp 1122 24675 24824
intro 24825
intro 24826
intro 24827
gen 24828
gen 24829
gen 24830
gen 24831
mp 1131 24543 24832
intro 24833
+ 127 691
= 6890 24835
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
+ 142 4492
= 23242 24843
imp 24844 89
all 24845
imp 24846 89
imp 24847 89
all 24848
imp 24849 89
+ 688 16874
+ 529 16875
= 24851 24852
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
* 2128 1137
+ 529 24860
= 24861 24843
imp 24862 89
all 24863
imp 24864 89
spec 24857 69 1986
* 688 69
+ 142 24867
+ 127 18540
= 24868 24869
spec 24863 70 1986
= 24861 1
* 6294 5
+ 142 24873
* 6895 17
+ 529 24875
= 24876 1
+ 127 6295
* 6895 5
+ 142 24879
= 24880 1
+ 19649 127
* 2128 163
+ 142 24883
= 1 24884
= 24884 1
+ 127 19649
spec 3223 19649 3224
= 24884 143
= 24883 1
* 688 265
* 2128 5286
= 24892 1
* 5 6895
= 24894 59
spec 19533 17 19534
refl 19634
law 24897
subst 24895 6294 6978 24896 24898
* 4529 17
* 5 2128
* 24901 1
* 5 4492
= 24902 24903
spec 85 688 5573
spec 24904 17 24905
* 691 17
* 4491 127
= 24908 263
spec 19533 1 19534
refl 24907
law 24911
subst 24909 691 4529 24910 24912
= 1 24908
* 16874 1
* 2641 59
= 24915 24916
all 24917
spec 86 688 1986
spec 24918 1 24919
spec 18396 17 24920
subst 24914 24907 24891 24921 24912
subst 24893 24907 24900 24913 24922
subst 24893 24900 19634 24906 24923
subst 24893 19634 19649 24899 24924
= 24883 4492
refl 18540
law 24927
subst 24926 70 265 5390 24928
subst 24890 24891 19649 24925 24929
refl 24869
law 24931
subst 24889 18540 19649 24930 24932
subst 24886 24887 24882 24888 24933
subst 24885 24869 24882 24934 24932
= 24880 143
= 24879 1
* 18688 5
= 24938 1
* 17 4529
* 127 24901
= 24941 1
* 265 688
spec 18428 688 18429
* 70 688
* 163 2128
= 24946 16932
refl 24945
law 24948
subst 24947 70 265 5390 24949
= 1 24946
spec 5588 688 18442
subst 24951 24945 24940 24952 24949
subst 24942 24945 24943 24950 24953
subst 24942 24943 19649 24944 24954
* 127 4491
= 24956 456
refl 18529
law 24958
subst 24957 691 4529 24910 24959
* 127 4492
= 18691 24961
spec 18440 688 18441
spec 24962 1 24963
subst 24939 18529 24940 24960 24964
subst 24939 24940 19649 24955 24965
= 24879 64
refl 6295
law 24968
subst 24967 6294 6978 24896 24969
subst 24937 18528 19649 24966 24970
refl 24878
law 24972
subst 24936 6295 19649 24971 24973
subst 24881 24887 24882 24888 24974
subst 24881 24882 24869 24935 24975
+ 142 64
= 6890 24977
= 1 6895
refl 6294
law 24980
subst 24979 6294 529 1986 24981
subst 24978 529 6294 24982 6935
subst 6929 24878 24869 24976 24983
subst 7024 543 24869 24984 1986
+ 529 265
= 24876 24986
refl 24874
law 24988
subst 24987 6294 529 1986 24989
subst 24877 542 24869 24985 24990
* 5 6978
+ 24992 142
= 1 24876
+ 142 24992
spec 6995 24992 6996
= 24876 2844
= 24875 1
* 6978 5
* 18688 17
= 25000 1
* 17 6917
* 127 18638
= 25003 1
* 5285 688
spec 18483 688 18484
* 69 688
* 1137 2128
= 25008 16932
refl 25007
law 25010
subst 25009 69 5285 5373 25011
= 1 25008
spec 18494 688 18495
subst 25013 25007 25002 25014 25011
subst 25004 25007 25005 25012 25015
subst 25004 25005 24992 25006 25016
* 17 689
* 127 2649
= 25019 456
spec 19533 5 19534
refl 25018
law 25022
subst 25020 689 6917 25021 25023
spec 24962 5 24963
subst 25001 25018 25002 25024 25025
subst 25001 25002 24992 25017 25026
= 24875 265
refl 24873
law 25029
subst 25028 6294 6978 24896 25030
subst 24998 24999 24992 25027 25031
subst 24997 24873 24992 25032 24989
subst 24877 24995 24993 24996 25033
subst 24994 24874 24993 25034 24989
= 24861 2844
= 24860 1
* 688 5285
* 2128 1334
= 25039 1
* 5 6294
* 17 6895
= 25042 70
refl 25041
law 25044
subst 25043 6294 6978 24896 25045
* 6917 17
spec 19540 17 19541
* 689 17
* 2649 127
= 25050 263
refl 25049
law 25052
subst 25051 689 6917 25021 25053
= 1 25050
* 2649 1
* 2128 70
= 25056 25057
spec 24918 5 24919
spec 25058 17 25059
subst 25055 25049 25038 25060 25053
subst 25040 25049 25047 25054 25061
subst 25040 25047 25041 25048 25062
subst 25040 25041 24992 25046 25063
= 24860 4492
refl 24867
law 25066
subst 25065 69 5285 5373 25067
subst 25037 25038 24992 25064 25068
refl 24868
law 25070
subst 25036 24867 24992 25069 25071
subst 24872 24995 24993 24996 25072
subst 24872 24993 24874 25035 25073
subst 24872 24874 24869 24991 25074
mp 24870 24871 25075
intro 25076
mp 24865 24866 25077
intro 25078
mp 24859 1986 25079
intro 25080
gen 25081
mp 546 1986 25082
intro 25083
dne 25084
mp 24850 1986 25085
intro 25086
gen 25087
mp 549 1986 25088
intro 25089
dne 25090
mp 24842 1986 25091
intro 25092
gen 25093
mp 1101 1986 25094
intro 25095
dne 25096
intro 25097
intro 25098
gen 25099
gen 25100
gen 25101
gen 25102
mp 1108 24834 25103
intro 25104
mp 1082 1986 1986
intro 25106
intro 25107
mp 1084 1986 25108
intro 25109
dne 25110
mp 1081 25111 4761
intro 25112
dne 25113
mp 806 1986 25114
mp 1084 1986 21784
intro 25116
dne 25117
mp 329 1986 25118
imp 325 329
imp 736 25120
all 25121
imp 25122 89
imp 4745 25123
imp 25124 89
imp 25125 89
imp 2699 25126
mp 25125 1986 1986
intro 25128
intro 25129
mp 25127 1986 25130
intro 25131
dne 25132
mp 25122 1986 1986
intro 25134
intro 25135
mp 25124 25133 25136
intro 25137
dne 25138
spec 25121 1 25139
mp 325 25140 1986
mp 329 25141 1986
intro 25142
intro 25143
gen 25144
mp 1088 25119 25145
intro 25146
mp 1091 25115 25147
intro 25148
intro 25149
gen 25150
gen 25151
gen 25152
mp 1098 25105 25153
intro 25154
imp 468 89
all 25156
imp 25157 89
imp 23417 89
all 25159
imp 25160 89
spec 25159 1 1986
imp 1142 23417
imp 1203 23444
all 25164
imp 23536 23470
all 25166
all 25167
spec 472 127 1986
spec 25168 17 25169
spec 25165 5 25170
spec 25163 1 25171
mp 439 25172 1986
mp 468 25162 25173
intro 25174
mp 25161 1986 25175
intro 25176
gen 25177
mp 441 1986 25178
intro 25179
dne 25180
mp 25158 1986 25181
intro 25182
gen 25183
mp 444 24433 25184
intro 25185
dne 25186
mp 1074 1986 25187
intro 25188
= 5 5
imp 206 25190
+ 59 17
= 25192 17
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
imp 201 25197
imp 25198 89
imp 283 25199
imp 25200 89
imp 25191 25201
imp 25202 89
spec 1072 5 1986
intro 6413
mp 25191 1986 25205
mp 25200 25206 24496
intro 25207
mp 25203 25204 25208
intro 25209
mp 1074 1986 25210
intro 25211
mp 207 25189 25212
intro 25213
dne 25214
gen 25215
gen 25216
mp 1076 25155 25217
intro 25218
mp 102 1986 22740
spec 92 1 1986
mp 92 1986 25221
intro 1986
intro 25223
gen 25224
mp 1051 25222 25225
intro 25226
mp 1054 25220 25227
intro 25228
gen 25229
mp 1058 25219 25230
intro 25231
= 558 1137
imp 25233 89
all 25234
imp 25235 89
* 127 64
= 25237 69
spec 25234 64 1986
= 20679 1
* 456 5
= 20696 265
refl 25241
law 25243
subst 25242 456 17 1986 25244
= 1 20696
spec 18439 5 19188
subst 25246 25241 25237 25247 25244
subst 25240 25241 69 25245 25248
mp 25238 25239 25249
intro 25250
mp 25236 1986 25251
intro 25252
gen 25253
mp 496 1986 25254
intro 25255
dne 25256
intro 25257
gen 25258
gen 25259
gen 25260
mp 1048 25232 25261
intro 25262
imp 618 1039
all 25264
all 25265
imp 18744 1039
spec 25265 208 1986
spec 25267 1 25268
mp 18740 25269 18748
gen 25270
intro 25271
all 25267
imp 25265 25273
all 25274
imp 18758 1039
all 25276
ind 25265
mp 25277 25278 18790
spec 849 1 1986
imp 2590 802
imp 283 25281
spec 225 51 1986
spec 25282 1 25283
mp 283 25284 24432
refl 51
law 25286
subst 317 51 1 1986 25287
mp 317 1986 25288
intro 25289
mp 2590 25285 25290
mp 802 25280 25291
mp 814 25292 1986
imp 21870 89
imp 434 1039
spec 25295 1 1986
mp 618 25296 1986
mp 802 2593 1986
mp 381 25298 2603
intro 25299
mp 771 25297 25300
imp 18796 89
spec 18795 1 1986
mp 329 4767 4756
intro 25304
mp 21868 25303 25305
intro 25306
intro 25307
mp 806 25308 4764
intro 25309
mp 813 25310 4772
intro 25311
mp 1035 25312 1986
mp 25302 1986 25313
intro 25314
gen 25315
mp 1037 25301 25316
intro 25317
dne 25318
intro 25319
mp 618 1986 1986
intro 25321
intro 25322
mp 840 1986 25323
intro 25324
dne 25325
mp 618 25320 25326
intro 25327
mp 840 1986 2596
intro 25329
dne 25330
mp 802 25328 25331
intro 25332
mp 841 1986 1986
intro 25334
intro 25335
mp 843 1986 25336
intro 25337
dne 25338
mp 841 25333 25339
intro 25340
mp 843 1986 4761
intro 25342
dne 25343
mp 806 25341 25344
intro 25345
mp 844 25346 1986
mp 25294 1986 25347
intro 25348
gen 25349
mp 846 25293 25350
intro 25351
dne 25352
mp 1038 1986 25353
intro 25354
imp 92 89
imp 813 25356
imp 25357 89
spec 1036 1 1986
mp 92 4767 25221
intro 25360
mp 25358 25359 25361
intro 25362
mp 1038 1986 25363
intro 25364
mp 814 25355 25365
intro 25366
dne 25367
mp 1038 1986 25368
intro 25369
imp 3371 89
imp 1033 25371
imp 25372 89
spec 1036 338 1986
mp 1033 1986 1986
spec 102 338 1986
subst 3371 0 1 6433 25376
mp 3371 25375 25377
intro 25378
mp 25373 25374 25379
intro 25380
mp 1038 1986 25381
intro 25382
mp 207 25370 25383
intro 25384
dne 25385
intro 25386
intro 25387
imp 1136 1039
spec 25389 1 1986
mp 434 25390 20277
intro 25391
gen 25392
mp 25265 25388 25393
intro 25394
gen 25395
intro 25396
gen 25397
mp 25275 25279 25398
mp 25266 25272 25399
mp 1040 25263 25400
intro 25401
imp 1757 89
all 25403
imp 25404 89
imp 25405 3880
imp 802 25406
all 25407
+ 366 1
* 338 338
= 25409 25410
imp 25411 89
all 25412
imp 25413 89
= 25409 875
imp 25415 89
all 25416
imp 25417 89
imp 219 3880
imp 802 25419
all 25420
imp 25421 1033
imp 25418 25422
imp 387 25423
spec 1021 338 1986
spec 25424 51 25425
mp 387 25426 5010
+ 366 51
= 25428 25410
spec 25412 51 1986
= 25428 1
= 1 25410
= 25410 1
* 2175 2175
= 25434 1
+ 2175 2175
spec 2404 2175 2410
* 51 2175
+ 25438 25438
= 25439 1
+ 2175 25438
= 25441 2402
= 25438 1
+ 861 861
= 25444 1
+ 51 861
= 25446 275
refl 25446
law 25448
subst 25447 861 51 11179 25449
+ 1 861
= 25444 25451
refl 25444
law 25453
subst 25452 861 51 11179 25454
subst 25445 25446 2175 25450 25455
spec 11186 51 11187
subst 25443 25444 2175 25456 25457
refl 25441
law 25459
subst 25442 25438 2175 25458 25460
+ 1 25438
= 25439 25462
refl 25439
law 25464
subst 25463 25438 2175 25458 25465
subst 25440 25441 25436 25461 25466
spec 2298 2175 2305
subst 25435 25439 25436 25467 25468
subst 25435 25436 2324 25437 25469
* 2175 338
= 25471 2296
refl 25471
law 25473
subst 25472 338 2175 2193 25474
= 25410 2551
refl 25410
law 25477
subst 25476 338 2175 2193 25478
subst 25433 25471 25434 25475 25479
subst 25433 25434 2324 25470 25480
subst 25432 25410 2324 25481 25478
= 25428 8034
refl 25428
law 25484
subst 25483 366 2323 2461 25485
subst 25431 2397 2324 2420 25486
subst 25431 2324 25410 25482 25487
mp 25429 25430 25488
intro 25489
mp 25414 25427 25490
= 383 51
imp 25492 89
all 25493
imp 25494 89
spec 196 51 1986
imp 123 802
imp 933 25497
all 25498
spec 140 338 1986
spec 25499 1 25500
spec 25498 51 25501
mp 802 25502 1986
mp 25405 25503 1986
mp 25495 25496 25504
intro 25505
intro 25506
intro 25507
gen 25508
mp 25408 25491 25509
mp 1033 25402 25510
intro 25511
all 17750
imp 25513 1007
imp 802 25514
all 25515
imp 25516 89
imp 933 25517
imp 25518 89
imp 1017 25519
imp 25519 1017
imp 25521 89
imp 25520 25522
spec 1005 5 1986
mp 25521 1986 1986
intro 25525
intro 25526
mp 25523 25524 25527
intro 25528
dne 25529
mp 933 1986 1986
imp 6394 4738
imp 802 25532
spec 25533 1 1986
mp 802 25534 1986
imp 18776 89
imp 25536 6394
spec 871 5 1986
spec 25537 1 25538
imp 17713 89
all 25540
spec 922 17 1986
+ 5205 1
= 25543 142
imp 25544 89
all 25545
imp 25546 89
= 940 5205
imp 25548 89
all 25549
imp 25550 89
= 7131 7350
imp 25552 89
all 25553
imp 25554 89
+ 7350 1
= 25556 5
imp 25557 89
all 25558
imp 25559 89
imp 25560 7143
imp 25555 25561
spec 7158 1594 7159
spec 25562 127 25563
mp 25551 25564 1986
= 25543 250
imp 25566 89
all 25567
imp 25568 89
= 25556 249
imp 25570 89
all 25571
imp 25572 89
imp 5261 25560
imp 25573 25574
* 1165 1165
+ 25576 1
= 25577 17
imp 25578 89
all 25579
imp 25580 89
= 25577 5
imp 25582 89
all 25583
imp 25584 89
imp 123 25585
imp 25581 25586
all 25587
spec 140 1594 1986
spec 25588 252 25589
spec 25575 127 25590
= 940 17
imp 25592 89
all 25593
imp 25594 89
= 25556 69
imp 25596 89
all 25597
imp 25598 89
imp 23817 25599
imp 25595 25600
= 7131 127
imp 25602 89
all 25603
imp 25604 89
= 24191 163
imp 25606 89
all 25607
imp 25608 89
imp 123 25609
imp 25605 25610
all 25611
= 7147 127
imp 25613 89
all 25614
imp 25615 89
= 24262 163
imp 25617 89
all 25618
imp 25619 89
imp 123 25620
imp 25616 25621
all 25622
all 25623
spec 172 183 1986
spec 25624 1 25625
spec 25612 183 25626
spec 25601 1 25627
imp 136 23817
imp 944 25629
= 7131 17
imp 25631 89
all 25632
imp 25633 89
imp 123 7143
imp 25634 25635
all 25636
spec 140 183 1986
spec 25637 5 25638
spec 25630 1 25639
mp 18772 25640 1986
imp 17730 136
spec 25642 1 1986
mp 17713 25643 1986
mp 123 25641 25644
mp 18776 25628 25645
mp 18776 25646 25645
mp 25569 25591 25647
mp 17706 1986 1986
intro 25649
intro 25650
mp 17712 1986 25651
intro 25652
dne 25653
mp 17706 25648 25654
mp 25547 25565 25655
mp 7121 7122 25656
mp 89 1986 25657
intro 25658
gen 25659
mp 25541 25542 25660
intro 25661
dne 25662
intro 25663
mp 869 25539 25664
mp 219 25535 25665
mp 329 25666 1986
intro 25667
intro 25668
intro 25669
gen 25670
mp 25516 25531 25671
intro 25672
mp 25519 25530 25673
intro 25674
intro 25675
intro 25676
gen 25677
gen 25678
mp 1022 25512 25679
intro 25680
mp 802 1986 2599
imp 987 89
all 25683
spec 922 5 1986
imp 19757 89
imp 18776 814
imp 18926 25687
imp 505 25688
spec 937 5 1986
spec 25689 17 25690
mp 4745 25691 1986
mp 933 25692 1986
imp 201 18776
imp 23873 25694
imp 123 23817
imp 25595 25696
all 25697
spec 140 6 1986
spec 25698 208 25699
spec 25695 17 25700
imp 136 20272
spec 190 5 1986
spec 25702 1 25703
spec 17714 1 1986
mp 987 25705 1986
mp 123 25704 25706
mp 188 25701 25707
imp 17713 1136
spec 969 17 1986
mp 18926 25710 19763
spec 25709 1 25711
mp 987 25712 1986
mp 434 25708 25713
mp 635 25693 25714
mp 25686 25715 1986
mp 89 1986 25716
intro 25717
gen 25718
mp 25684 25685 25719
intro 25720
dne 25721
intro 25722
intro 25723
intro 25724
gen 25725
mp 997 25682 25726
intro 25727
intro 25728
mp 1001 1986 25729
mp 802 25280 1986
mp 814 25731 1986
all 17731
imp 25733 4738
imp 802 25734
spec 25735 1 1986
spec 837 1 1986
spec 836 17 25737
= 64 17
spec 327 5 1986
= 5285 1
subst 12265 59 64 5581 17076
subst 25741 59 17 1986 25742
mp 25739 25740 25743
intro 25744
mp 329 25738 25745
mp 18926 19854 1986
mp 455 19850 25747
mp 1607 25748 19858
intro 25749
mp 1301 25746 25750
mp 206 25751 18997
intro 25752
mp 2171 18956 25753
mp 283 25284 25754
imp 18776 1206
spec 204 5 1986
spec 25756 17 25757
mp 635 25758 1986
subst 20231 51 1 2603 2503
subst 12265 59 5 25760 17076
subst 1205 59 17 1986 25761
mp 1243 25759 25762
intro 25763
mp 317 25764 25288
intro 25765
mp 2590 25755 25766
mp 802 25736 25767
= 5198 529
imp 25769 89
all 25770
imp 25771 89
imp 25772 25642
= 971 688
imp 25774 89
all 25775
imp 25776 89
= 881 688
imp 25778 89
all 25779
imp 25780 89
= 7147 875
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
imp 25781 25786
imp 25787 89
imp 25788 123
imp 25777 25789
all 25790
spec 991 127 1986
spec 25791 5 25792
spec 25773 1 25793
all 1140
imp 25795 89
= 971 1137
imp 25797 89
all 25798
imp 25799 89
= 5198 1189
imp 25801 89
all 25802
imp 25803 89
= 19051 5
imp 25805 89
all 25806
imp 25807 89
= 5198 5
imp 25809 89
all 25810
imp 25811 89
imp 25808 25812
imp 25804 25813
= 2101 17
imp 25815 89
all 25816
imp 25817 89
= 2101 5
imp 25819 89
all 25820
imp 25821 89
imp 123 25822
imp 25818 25823
all 25824
spec 140 250 1986
spec 25825 69 25826
spec 25814 127 25827
= 128 142
imp 25829 89
all 25830
imp 25831 89
= 5198 556
imp 25833 89
all 25834
imp 25835 89
imp 136 25836
imp 25832 25837
= 143 529
imp 25839 89
all 25840
imp 25841 89
= 162 530
imp 25843 89
all 25844
imp 25845 89
imp 123 25846
imp 25842 25847
all 25848
= 23421 163
imp 25850 89
all 25851
imp 25852 89
imp 123 25853
imp 23861 25854
all 25855
all 25856
spec 172 5 1986
spec 25857 17 25858
spec 25849 5 25859
spec 25838 5 25860
imp 132 89
imp 18885 89
imp 25863 22986
spec 221 17 1986
spec 25864 5 25865
mp 25862 25866 1986
mp 1282 25861 25867
mp 21909 25868 21954
mp 25800 25828 25869
= 69 127
imp 21933 25808
spec 125 69 1986
spec 25872 127 25873
mp 25871 25874 1986
mp 25796 25870 25875
mp 17749 25794 25876
mp 17713 25877 1986
intro 25878
gen 25879
mp 25513 25768 25880
mp 329 25881 25745
mp 89 1986 25882
intro 25883
all 17714
spec 25735 5 1986
mp 933 25886 1986
= 2101 529
imp 25888 89
all 25889
imp 25890 89
imp 17730 18885
imp 25891 25892
spec 25791 17 25792
spec 25893 1 25894
= 5198 1137
imp 25896 89
all 25897
imp 25898 89
= 2101 1189
imp 25900 89
all 25901
imp 25902 89
imp 25808 25822
imp 25903 25904
= 3976 17
imp 25906 89
all 25907
imp 25908 89
= 3976 5
imp 25910 89
all 25911
imp 25912 89
imp 123 25913
imp 25909 25914
all 25915
spec 140 249 1986
spec 25916 69 25917
spec 25905 127 25918
= 143 142
imp 25920 89
all 25921
imp 25922 89
= 2101 556
imp 25924 89
all 25925
imp 25926 89
imp 18885 25927
imp 25923 25928
= 2844 529
imp 25930 89
all 25931
imp 25932 89
= 23421 530
imp 25934 89
all 25935
imp 25936 89
imp 123 25937
imp 25933 25938
all 25939
= 4475 127
imp 25941 89
all 25942
imp 25943 89
+ 6294 1
= 25945 163
imp 25946 89
all 25947
imp 25948 89
imp 123 25949
imp 25944 25950
all 25951
all 25952
spec 172 17 1986
spec 25953 17 25954
spec 25940 17 25955
spec 25929 5 25956
mp 19085 25957 19132
mp 132 25958 1986
mp 25899 25919 25959
mp 25796 25960 25875
mp 17702 25895 25961
mp 17713 25962 1986
intro 25963
gen 25964
mp 25885 25887 25965
mp 4745 25966 1986
mp 89 1986 25967
intro 25968
mp 215 25884 25969
intro 25970
dne 25971
mp 89 1986 25972
intro 25973
gen 25974
mp 805 1986 25975
intro 25976
dne 25977
intro 25978
mp 618 25979 25326
intro 25980
mp 802 25981 25331
intro 25982
mp 841 25983 25339
intro 25984
mp 806 25985 25344
intro 25986
mp 844 25987 1986
mp 89 1986 25988
intro 25989
gen 25990
mp 846 25732 25991
intro 25992
dne 25993
intro 25994
dne 25995
intro 25996
mp 997 1986 1986
intro 25998
intro 25999
mp 999 1986 26000
intro 26001
dne 26002
mp 997 25997 26003
intro 26004
mp 999 1986 2596
intro 26006
dne 26007
mp 802 26005 26008
intro 26009
mp 1000 26010 1986
intro 26011
mp 1002 25730 26012
intro 26013
gen 26014
mp 1006 25681 26015
intro 26016
spec 871 1 1986
spec 870 5 26018
= 980 127
imp 26020 89
all 26021
imp 26022 89
spec 196 17 1986
+ 875 1
= 26025 127
imp 26026 89
all 26027
imp 26028 89
= 940 1594
imp 26030 89
all 26031
imp 26032 89
+ 1594 1
= 26034 5
imp 26035 89
all 26036
imp 26037 89
imp 26038 23817
imp 26033 26039
* 208 208
spec 25637 26041 25638
spec 26040 17 26042
mp 984 1986 1986
intro 26044
intro 26045
mp 986 1986 26046
intro 26047
dne 26048
mp 984 26043 26049
= 26025 249
imp 26051 89
all 26052
imp 26053 89
= 26034 260
imp 26055 89
all 26056
imp 26057 89
imp 25812 26038
imp 26058 26059
= 25543 17
imp 26061 89
all 26062
imp 26063 89
= 25543 5
imp 26065 89
all 26066
imp 26067 89
imp 123 26068
imp 26064 26069
all 26070
spec 140 26041 1986
spec 26071 250 26072
spec 26060 17 26073
= 26034 163
imp 26075 89
all 26076
imp 26077 89
imp 201 26078
imp 635 26079
* 412 17
+ 26081 1
= 26082 556
imp 26083 89
all 26084
imp 26085 89
imp 123 26086
imp 7314 26087
all 26088
* 939 17
+ 26090 1
= 26091 163
imp 26092 89
all 26093
imp 26094 89
imp 123 26095
imp 944 26096
all 26097
all 26098
spec 172 208 1986
spec 26099 5 26100
spec 26089 208 26101
spec 26080 5 26102
mp 618 26103 1986
mp 618 26104 1986
mp 26054 26074 26105
mp 975 26106 1986
mp 26029 26050 26107
mp 26023 26024 26108
intro 26109
mp 839 26019 26110
intro 26111
intro 26112
gen 26113
gen 26114
gen 26115
mp 992 26017 26116
intro 26117
imp 987 434
imp 18926 26119
spec 966 5 1986
spec 26120 1 26121
mp 933 26122 1986
mp 900 26123 1986
intro 26124
gen 26125
intro 26126
gen 26127
mp 970 26118 26128
intro 26129
= 184 17
imp 26131 89
all 26132
imp 26133 89
spec 196 5 1986
= 971 17
imp 26136 89
all 26137
imp 26138 89
= 184 249
imp 26140 89
all 26141
imp 26142 89
= 980 260
imp 26144 89
all 26145
imp 26146 89
imp 25812 18776
imp 26147 26148
spec 25698 250 25699
spec 26149 5 26150
spec 962 5 1986
mp 933 26152 1986
mp 26143 26151 26153
= 971 250
imp 26155 89
all 26156
imp 26157 89
= 5198 249
imp 26159 89
all 26160
imp 26161 89
imp 5261 25812
imp 26162 26163
spec 25825 252 25826
spec 26164 5 26165
= 5198 69
imp 26167 89
all 26168
imp 26169 89
imp 136 26170
imp 132 26171
spec 25857 1 25858
spec 170 5 26173
spec 26172 1 26174
mp 123 26175 1986
mp 123 26176 1986
mp 26158 26166 26177
mp 893 1986 1986
intro 26179
intro 26180
mp 899 1986 26181
intro 26182
dne 26183
mp 893 26178 26184
mp 26139 26154 26185
mp 26134 26135 26186
intro 26187
mp 215 7332 26188
intro 26189
intro 26190
gen 26191
gen 26192
mp 967 26130 26193
intro 26194
s 1446
+ 26196 1
= 26197 250
imp 26198 89
all 26199
imp 26200 89
= 7 26196
imp 26202 89
all 26203
imp 26204 89
= 184 18902
imp 26206 89
all 26207
imp 26208 89
= 18903 5
imp 26210 89
all 26211
imp 26212 89
imp 26213 201
imp 26209 26214
s 55
spec 18779 26216 18780
spec 26215 252 26217
= 208 26216
= 6 1
imp 26220 201
spec 125 208 1986
spec 26221 26216 26222
= 1 26196
= 26196 1
spec 15 1 1986
spec 14 51 26226
+ 5 51
= 1 26228
= 26228 1
s 3850
s 20341
= 26232 208
refl 26231
law 26234
subst 26233 3850 1 3852 26235
addS 1 0
law 26237
subst 26230 26231 208 26236 26238
refl 8034
law 26240
subst 26229 8034 208 26239 26241
= 26196 208
refl 26216
law 26244
subst 26243 55 1 7244 26245
subst 26225 208 8034 26242 26246
subst 26225 8034 275 26227 26247
subst 26224 26216 275 26248 26245
subst 26220 8034 275 26227 26242
subst 26220 275 26216 26249 26250
mp 26219 26223 26251
mp 26205 26218 26252
= 18903 249
imp 26254 89
all 26255
imp 26256 89
imp 5261 26213
imp 26257 26258
= 21911 17
imp 26260 89
all 26261
imp 26262 89
= 21911 5
imp 26264 89
all 26265
imp 26266 89
imp 123 26267
imp 26263 26268
all 26269
spec 140 26216 1986
spec 26270 252 26271
spec 26259 252 26272
= 18903 69
imp 26274 89
all 26275
imp 26276 89
imp 123 26277
imp 279 26278
imp 933 26279
spec 18935 1 18936
spec 18934 1 26281
spec 26280 1 26282
mp 802 26283 1986
spec 19121 1 19126
mp 352 26285 19128
mp 802 26286 1986
mp 283 26284 26287
mp 107 26288 19002
mp 26201 26273 26289
= 252 252
= 250 1
imp 26292 5261
spec 125 252 1986
spec 26293 252 26294
mp 26291 26295 17036
mp 885 26290 26296
mp 26201 26253 26297
intro 26298
gen 26299
mp 963 26195 26300
intro 26301
= 946 26090
imp 26303 89
all 26304
imp 26305 89
s 1419
+ 26307 1
* 1165 127
= 26308 26309
imp 26310 89
all 26311
imp 26312 89
+ 26309 1
= 26314 5
imp 26315 89
all 26316
imp 26317 89
= 26308 5
imp 26319 89
all 26320
imp 26321 89
imp 26318 26322
imp 26313 26323
s 12780
+ 26325 1
= 26326 17
imp 26327 89
all 26328
imp 26329 89
= 26326 5
imp 26331 89
all 26332
imp 26333 89
imp 123 26334
imp 26330 26335
all 26336
s 163
spec 140 26338 1986
spec 26337 23900 26339
spec 26324 70 26340
+ 161 51
+ 26342 1
= 26343 26090
imp 26344 89
all 26345
imp 26346 89
= 946 26342
imp 26348 89
all 26349
imp 26350 89
+ 1419 51
= 26308 26352
imp 26353 89
all 26354
imp 26355 89
+ 26352 1
= 26357 5
imp 26358 89
all 26359
imp 26360 89
imp 26361 26322
imp 26356 26362
+ 163 51
spec 26337 26364 26339
spec 26363 23900 26365
= 26338 26364
= 945 1
imp 26368 26322
spec 125 26338 1986
spec 26369 26364 26370
+ 51 5286
= 1 26342
= 26342 1
+ 5286 51
spec 5316 51 5317
= 26342 8034
refl 26364
law 26378
subst 26377 163 5286 5396 26379
subst 26374 26375 26372 26376 26380
subst 26373 26364 26372 26381 26379
s 5286
+ 1329 51
= 1 26384
= 26384 1
+ 5286 0
s 26387
+ 1329 0
s 26389
= 26390 208
add0 5286
law 26392
refl 26388
law 26394
subst 26391 26387 5286 26393 26395
addS 5286 0
law 26397
subst 26386 26388 26383 26396 26398
refl 26375
law 26400
subst 26385 26375 26383 26399 26401
= 945 208
refl 26338
law 26404
subst 26403 163 5286 5396 26405
subst 26368 26383 26375 26402 26406
subst 26368 26375 26372 26376 26407
subst 26368 26372 26364 26382 26408
mp 26367 26371 26409
mp 26351 26366 26410
+ 161 17
+ 26412 1
= 26413 26090
imp 26414 89
all 26415
imp 26416 89
= 26343 26412
imp 26418 89
all 26419
imp 26420 89
+ 1419 127
= 26357 26422
imp 26423 89
all 26424
imp 26425 89
+ 26422 1
= 26427 5
imp 26428 89
all 26429
imp 26430 89
imp 26431 26361
imp 26426 26432
+ 12780 51
+ 26434 1
= 26435 17
imp 26436 89
all 26437
imp 26438 89
= 26435 5
imp 26440 89
all 26441
imp 26442 89
imp 123 26443
imp 26439 26444
all 26445
+ 163 5
spec 140 26364 1986
spec 26446 26447 26448
spec 26433 23900 26449
= 162 161
imp 26451 89
all 26452
imp 26453 89
+ 1419 1
= 26455 1419
imp 26456 89
all 26457
imp 26458 89
+ 1419 5
= 26357 26460
imp 26461 89
all 26462
imp 26463 89
imp 283 26464
imp 26459 26465
+ 12780 1
= 26467 12780
imp 26468 89
all 26469
imp 26470 89
+ 12780 17
+ 26472 1
+ 12780 5
= 26473 26474
imp 26475 89
all 26476
imp 26477 89
imp 123 26478
imp 26471 26479
all 26480
+ 18141 1
= 26482 127
imp 26483 89
all 26484
imp 26485 89
+ 18141 17
+ 26487 1
= 26488 150
imp 26489 89
all 26490
imp 26491 89
imp 123 26492
imp 26486 26493
all 26494
all 26495
spec 159 163 1986
spec 26496 163 26497
spec 26481 51 26498
spec 26466 5 26499
spec 107 163 1986
mp 26454 26500 26501
mp 279 26502 1986
mp 26421 26450 26503
= 26447 23900
= 26412 1
imp 26506 26431
spec 125 26447 1986
spec 26507 23900 26508
+ 5 5286
= 1 26090
= 26090 1
* 8015 5
* 17121 17
= 26514 1
+ 1446 163
+ 2330 161
= 26517 1
+ 5 163
+ 17 161
= 26520 25
refl 26519
law 26522
subst 26521 163 5286 5396 26523
= 26517 7987
refl 26516
law 26526
subst 26525 1446 5 2353 26527
subst 26518 26519 26510 26524 26528
* 17121 1
+ 55 558
= 26530 26531
spec 2303 127 2304
spec 26532 5 26533
subst 26515 26516 26510 26529 26534
= 26090 265
= 939 1
= 1 8024
= 8024 1
s 23371
+ 142 0
s 26541
= 26542 208
refl 26540
law 26544
subst 26543 23371 127 23373 26545
addS 127 0
law 26547
subst 26539 26540 412 26546 26548
refl 8022
law 26550
subst 26538 8022 412 26549 26551
subst 26537 8022 8015 8027 26552
refl 23900
law 26554
subst 26536 412 8015 26553 26555
subst 26512 26513 26510 26535 26556
subst 26511 23900 26510 26557 26555
+ 5286 5
spec 5316 5 5317
= 26412 42
refl 26447
law 26562
subst 26561 163 5286 5396 26563
subst 26506 26559 26510 26560 26564
subst 26506 26510 23900 26558 26565
mp 26505 26509 26566
mp 26417 26504 26567
mp 26347 26411 26568
mp 26306 26341 26569
= 26314 556
imp 26571 89
all 26572
imp 26573 89
imp 136 26574
imp 17834 26575
= 24262 530
imp 26577 89
all 26578
imp 26579 89
imp 123 26580
imp 17844 26581
all 26582
= 24343 163
imp 26584 89
all 26585
imp 26586 89
imp 123 26587
imp 17859 26588
all 26589
all 26590
spec 172 412 1986
spec 26591 17 26592
spec 26583 5 26593
spec 26576 1 26594
mp 944 26595 1986
mp 123 26596 1986
mp 26095 26570 26597
intro 26598
intro 26599
intro 26600
gen 26601
gen 26602
gen 26603
gen 26604
mp 957 26302 26605
intro 26606
imp 1206 814
imp 18792 26608
imp 505 26609
spec 928 5 1986
spec 26610 1 26611
mp 484 26612 1986
spec 2591 5 2592
mp 933 26614 1986
mp 1620 26615 22271
intro 26616
mp 924 26613 26617
spec 25756 1 25757
mp 201 26619 1986
mp 202 26618 26620
intro 26621
intro 26622
intro 26623
gen 26624
gen 26625
mp 938 26607 26626
intro 26627
mp 810 1986 1986
intro 26629
intro 26630
mp 812 1986 26631
intro 26632
dne 26633
spec 809 5 26634
mp 484 26635 1986
mp 924 26636 1986
mp 119 1986 26637
intro 26638
intro 26639
intro 26640
intro 26641
gen 26642
gen 26643
mp 929 26628 26644
intro 26645
= 881 183
imp 26647 89
all 26648
imp 26649 89
s 183
+ 26651 1
= 26652 875
imp 26653 89
all 26654
imp 26655 89
imp 26656 89
imp 26650 26657
imp 26658 89
imp 26659 89
all 26660
imp 26661 89
imp 922 26662
all 26663
= 881 0
imp 26665 89
all 26666
imp 26667 89
= 275 875
imp 26669 89
all 26670
imp 26671 89
imp 26672 89
imp 26668 26673
imp 26674 89
imp 26675 89
all 26676
imp 26677 89
ind 922
spec 26676 0 1986
mp 868 26680 1986
intro 26681
mp 26678 26679 26682
= 881 939
imp 26684 89
all 26685
imp 26686 89
s 939
+ 26688 1
= 26689 875
imp 26690 89
all 26691
imp 26692 89
imp 26693 89
imp 26687 26694
imp 26695 89
imp 26696 89
all 26697
imp 26698 89
imp 987 26699
spec 918 5 1986
spec 26700 1 26701
mp 900 26702 1986
mp 916 1986 26703
intro 26704
gen 26705
mp 921 1986 26706
intro 26707
dne 26708
intro 26709
gen 26710
mp 26664 26683 26711
mp 923 26646 26712
intro 26713
= 26025 183
imp 26715 89
all 26716
imp 26717 89
s 6
* 26719 26719
= 26652 26720
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
imp 26718 26725
imp 26726 89
spec 914 208 1986
* 26651 26651
= 7 26729
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
imp 26038 26734
imp 26735 89
= 8 1594
imp 26737 89
all 26738
imp 26739 89
= 875 1
imp 26740 26741
imp 26038 26742
spec 229 26041 1986
spec 26743 6 26744
= 906 5
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
= 8 412
imp 26751 89
all 26752
imp 26753 89
imp 26750 26754
spec 871 6 1986
spec 26755 26041 26756
mp 26657 26757 1986
mp 26718 26745 26758
mp 897 1986 1986
intro 26760
intro 26761
mp 899 1986 26762
intro 26763
dne 26764
mp 897 26759 26765
spec 888 208 1986
subst 26736 26041 6 26766 26767
mp 26727 26728 26768
intro 26769
mp 916 1986 26770
intro 26771
spec 914 1 1986
= 25 183
imp 26774 89
all 26775
imp 26776 89
imp 136 5261
imp 975 26778
= 5198 17
imp 26780 89
all 26781
imp 26782 89
imp 123 25812
imp 26783 26784
all 26785
spec 140 252 1986
spec 26786 5 26787
spec 26779 6 26788
mp 893 26789 26184
spec 117 5 1986
mp 26777 26790 26791
mp 26650 1986 26792
mp 26656 26793 1986
intro 26794
mp 26659 26773 26795
intro 26796
mp 916 1986 26797
intro 26798
mp 26657 26772 26799
intro 26800
dne 26801
intro 26802
gen 26803
gen 26804
mp 919 26714 26805
intro 26806
spec 107 252 1986
mp 885 1986 26808
spec 879 1 1986
mp 879 26809 26810
intro 26811
gen 26812
mp 889 26807 26813
intro 26814
s 252
+ 26816 7237
= 26817 26041
spec 877 7237 1986
+ 873 2319
= 26820 1
+ 1 252
+ 1 26822
+ 51 26823
= 1 875
* 275 275
* 2299 2299
= 26827 1
+ 275 26822
spec 2408 1 2409
spec 2407 26822 26830
* 1 275
+ 11184 26832
* 51 2299
* 5 2299
+ 26834 26835
= 26836 1
+ 275 26832
+ 2299 26835
= 26839 2405
= 26835 1
+ 52 252
+ 2495 250
+ 1 250
= 26843 26844
refl 26842
law 26846
subst 26845 52 1 3844 26847
spec 7279 1 7280
subst 26841 26842 26822 26848 26849
refl 26838
law 26851
subst 26840 26832 26822 26850 26852
+ 1 26835
= 26836 26854
= 26834 1
+ 861 1446
= 26857 1
+ 51 55
+ 51 1446
= 26860 275
refl 26859
law 26862
subst 26861 55 1 7244 26863
= 26857 7248
refl 11185
law 26866
subst 26865 861 51 11179 26867
subst 26858 26859 275 26864 26868
spec 11186 1 11187
subst 26856 11185 275 26869 26870
refl 26833
law 26872
subst 26855 11184 275 26871 26873
subst 26837 26838 26829 26853 26874
spec 2303 1 2304
spec 2302 275 26876
subst 26828 26833 26829 26875 26877
subst 26828 26829 26824 26831 26878
* 275 208
* 2299 6
= 26881 2300
refl 26880
law 26883
subst 26882 208 275 26250 26884
* 1 6
= 875 26886
refl 26041
law 26888
subst 26887 208 275 26250 26889
subst 26741 26880 26826 26885 26890
subst 26741 26826 26824 26879 26891
subst 26825 26041 26824 26892 26889
+ 51 252
+ 26894 7237
+ 51 250
+ 26896 2319
= 26897 1
+ 252 7237
+ 51 26899
+ 250 2319
+ 51 26901
= 26902 275
= 26901 1
+ 252 1
+ 1 26905
+ 250 5
+ 5 26907
= 26908 8
= 881 26844
spec 15 252 1986
spec 26910 1 26911
refl 26906
law 26913
subst 26909 26905 26822 26912 26914
+ 250 8
+ 5 881
= 26916 26917
+ 5 971
= 5868 26919
all 26920
spec 34 252 1986
spec 26921 1 26922
spec 26918 1 26923
subst 26904 26906 26823 26915 26924
refl 26900
law 26926
subst 26903 26899 26823 26925 26927
+ 26896 1
+ 51 881
= 26929 26930
spec 2408 252 2409
spec 26931 7237 26932
subst 26898 26900 26824 26928 26933
= 26820 5831
= 873 1
+ 252 51
spec 26910 51 26911
+ 250 51
= 1 26939
= 26939 1
+ 252 0
s 26942
s 3687
= 26944 208
add0 252
law 26946
refl 26943
law 26948
subst 26945 26942 252 26947 26949
addS 252 0
law 26951
subst 26941 26943 26816 26950 26952
refl 26937
law 26954
subst 26940 26937 26816 26953 26955
subst 26936 26937 26894 26938 26956
refl 26817
law 26958
subst 26935 26816 26894 26957 26959
subst 26821 26895 26824 26934 26960
subst 26821 26824 26041 26893 26961
mp 26818 26819 26962
intro 26963
gen 26964
mp 880 26815 26965
intro 26966
mp 201 1986 24402
intro 26968
dne 26969
intro 26970
gen 26971
gen 26972
mp 872 26967 26973
intro 26974
+ 246 0
= 26976 0
spec 858 0 1986
= 26976 1
+ 0 0
add0 0
law 26981
= 26976 3850
refl 26976
law 26984
subst 26983 246 0 18084 26985
subst 26979 26980 0 26982 26986
mp 26977 26978 26987
intro 26988
mp 860 1986 26989
= 2180 861
spec 863 0 1986
= 2180 1
subst 26993 51 861 20189 2184
mp 26991 26992 26994
intro 26995
mp 865 26990 26996
intro 26997
mp 868 26975 26998
intro 26999
= 533 127
imp 27001 89
all 27002
imp 27003 89
= 18438 17
spec 27002 59 1986
= 18342 1
* 1422 5
= 27008 1
= 27008 64
refl 6277
law 27011
subst 27010 556 127 1986 27012
subst 27009 456 17 1986 27013
= 1 27008
spec 20703 1 20704
subst 27015 6277 18438 27016 27012
subst 27007 6277 17 27014 27017
mp 27005 27006 27018
intro 27019
mp 27004 1986 27020
intro 27021
gen 27022
mp 496 1986 27023
intro 27024
dne 27025
mp 20130 1986 27026
intro 27027
gen 27028
mp 496 1986 27029
intro 27030
dne 27031
intro 27032
intro 27033
gen 27034
gen 27035
gen 27036
mp 855 27000 27037
intro 27038
spec 826 1 1986
mp 802 27040 1986
mp 814 27041 1986
imp 434 89
imp 802 27043
imp 27044 89
imp 27045 89
imp 329 27046
imp 27047 89
imp 27048 89
all 27049
imp 27050 89
spec 27049 1 1986
spec 836 5 25737
mp 806 27053 1986
spec 2172 5 2173
spec 19121 5 19126
mp 352 27056 19128
mp 933 27057 1986
mp 279 27055 27058
mp 21924 27059 6414
intro 27060
mp 834 27054 27061
mp 206 27062 18997
intro 27063
mp 2171 18956 27064
mp 283 25284 27065
mp 2590 27066 25290
mp 802 1986 27067
spec 225 1 1986
spec 224 5 27069
mp 834 6407 27061
mp 219 27070 27071
mp 815 27072 1986
mp 618 27068 27073
intro 27074
mp 841 4759 27075
intro 27076
mp 844 27052 27077
intro 27078
intro 27079
mp 815 1986 1986
intro 27081
intro 27082
mp 817 1986 27083
intro 27084
dne 27085
mp 815 27080 27086
intro 27087
mp 771 1986 1986
intro 27089
intro 27090
mp 817 1986 27091
intro 27092
dne 27093
mp 771 27088 27094
intro 27095
mp 818 1986 1986
intro 27097
intro 27098
mp 820 1986 27099
intro 27100
dne 27101
mp 818 27096 27102
intro 27103
mp 820 1986 4761
intro 27105
dne 27106
mp 806 27104 27107
intro 27108
mp 821 27109 1986
mp 27051 1986 27110
intro 27111
gen 27112
mp 823 27042 27113
intro 27114
dne 27115
intro 27116
intro 27117
gen 27118
mp 850 27039 27119
intro 27120
mp 206 1986 6438
intro 27122
intro 27123
intro 27124
gen 27125
gen 27126
mp 838 27121 27127
intro 27128
= 1 1449
refl 48
law 27131
subst 27130 48 5 1986 27132
subst 1205 48 0 20347 27133
mp 306 1986 27134
intro 27135
gen 27136
mp 830 1986 27137
intro 27138
dne 27139
intro 27140
gen 27141
mp 833 27129 27142
intro 27143
imp 1011 89
imp 27145 89
imp 771 27146
imp 27147 89
imp 27148 89
imp 329 27149
imp 27150 89
imp 27151 89
all 27152
imp 27153 89
spec 27152 1 1986
mp 815 27089 1986
intro 27156
mp 818 4759 27157
intro 27158
mp 821 27155 27159
intro 27160
mp 27154 1986 27161
intro 27162
dne 27163
intro 27164
intro 27165
gen 27166
mp 810 2594 27167
intro 27168
mp 813 1986 27169
intro 27170
dne 27171
intro 27172
intro 27173
gen 27174
mp 827 27144 27175
intro 27176
+ 17 51
+ 27178 1
= 27179 26228
imp 27180 89
all 27181
imp 27182 89
= 3257 18
imp 27184 89
all 27185
imp 27186 89
= 143 17
imp 27188 89
all 27189
imp 27190 89
imp 27187 27191
all 27192
spec 181 5 1986
spec 27193 1 27194
spec 179 51 27195
= 184 26228
imp 27197 89
all 27198
imp 27199 89
= 27179 183
imp 27201 89
all 27202
imp 27203 89
+ 8022 1
= 27205 412
imp 27206 89
all 27207
imp 27208 89
= 27205 5
imp 27210 89
all 27211
imp 27212 89
imp 18776 27213
imp 27209 27214
+ 8024 1
= 27216 17
imp 27217 89
all 27218
imp 27219 89
= 27216 5
imp 27221 89
all 27222
imp 27223 89
imp 123 27224
imp 27220 27225
all 27226
spec 140 26228 1986
spec 27227 6 27228
spec 27215 8034 27229
= 26228 6
= 27178 1
imp 27232 27213
spec 125 26228 1986
spec 27233 6 27234
= 1 183
= 183 1
spec 6035 51 6036
= 1 27178
s 3621
= 27240 208
refl 26232
law 27242
subst 27241 20341 5 20343 27243
addS 5 0
law 27245
subst 27232 26232 6 27244 27246
refl 26228
law 27248
subst 27239 26228 6 27247 27249
subst 27237 26228 2299 27238 27250
refl 6
law 27252
subst 27236 6 2299 27251 27253
subst 27232 2299 6 27254 27238
mp 27231 27235 27255
mp 27204 27230 27256
= 7 26228
imp 27258 89
all 27259
imp 27260 89
spec 25695 8034 25700
mp 188 27262 1986
= 208 8034
spec 26221 8034 26222
subst 26229 8034 275 26227 26241
subst 26220 275 8034 27266 26250
mp 27264 27265 27267
mp 27261 27263 27268
mp 27200 27257 27269
mp 27183 27196 27270
intro 27271
gen 27272
gen 27273
mp 798 27177 27274
intro 27275
= 19237 249
imp 27277 89
all 27278
imp 27279 89
= 22002 250
spec 27278 252 1986
= 252 249
subst 22094 70 5 1986 22096
subst 27283 5 70 27284 5271
= 1 19891
subst 27286 22004 22007 22091 22088
subst 22009 22007 22004 27287 22074
subst 22009 22004 250 27285 27288
mp 27281 27282 27289
intro 27290
mp 27280 1986 27291
intro 27292
gen 27293
mp 483 1986 27294
intro 27295
dne 27296
intro 27297
gen 27298
gen 27299
mp 795 27276 27300
intro 27301
= 3704 664
imp 27303 89
all 27304
imp 27305 89
imp 27306 89
all 27307
imp 27308 89
spec 672 17 1986
= 3599 664
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
all 27315
imp 27316 89
+ 2748 368
= 27318 3679
imp 27319 89
all 27320
imp 27321 89
imp 27322 89
all 27323
imp 27324 89
= 3728 400
imp 27326 89
all 27327
imp 27328 89
imp 27329 89
all 27330
imp 27331 89
+ 2140 368
= 27333 400
imp 27334 89
all 27335
imp 27336 89
imp 27337 89
all 27338
imp 27339 89
+ 3496 370
= 27318 27341
imp 27342 89
all 27343
imp 27344 89
imp 27345 89
all 27346
imp 27347 89
imp 3749 27348
imp 27340 27349
+ 3119 368
= 27351 400
imp 27352 89
all 27353
imp 27354 89
imp 27355 89
all 27356
imp 27357 89
+ 4950 368
= 27359 27341
imp 27360 89
all 27361
imp 27362 89
imp 27363 89
all 27364
imp 27365 89
imp 3742 27366
imp 27358 27367
all 27368
+ 4287 368
+ 142 370
= 27370 27371
imp 27372 89
all 27373
imp 27374 89
imp 27375 89
all 27376
imp 27377 89
+ 4287 127
+ 27379 368
+ 148 370
= 27380 27381
imp 27382 89
all 27383
imp 27384 89
imp 27385 89
all 27386
imp 27387 89
imp 3742 27388
imp 27378 27389
all 27390
all 27391
+ 529 368
= 27393 27371
imp 27394 89
all 27395
imp 27396 89
imp 27397 89
all 27398
imp 27399 89
+ 709 368
= 27401 27381
imp 27402 89
all 27403
imp 27404 89
imp 27405 89
all 27406
imp 27407 89
imp 3742 27408
imp 27400 27409
all 27410
all 27411
all 27412
spec 724 367 1986
spec 27413 726 27414
spec 27392 51 27415
spec 27369 260 27416
spec 27350 51 27417
spec 408 142 1986
mp 1855 27419 1986
mp 27332 27418 27420
spec 408 127 1986
mp 1868 27422 1986
mp 3718 27421 27423
subst 27325 2175 338 2196 27424
subst 27317 727 249 1986 27425
mp 27309 27310 27426
intro 27427
mp 1868 27428 6628
intro 27429
mp 1855 27430 6621
intro 27431
dne 27432
intro 27433
mp 317 27434 6690
mp 778 1986 27435
intro 27436
mp 207 27437 6699
intro 27438
dne 27439
intro 27440
mp 775 27441 6704
mp 778 1986 27442
intro 27443
= 51 338
spec 2591 338 2592
mp 387 27446 5010
spec 738 338 1986
imp 352 6745
imp 27449 89
spec 4369 1 1986
+ 1535 0
= 1 27452
= 27452 1
+ 7237 0
add0 7237
law 27456
= 27452 3850
refl 354
law 27459
subst 27458 353 7237 7260 27460
subst 27454 27455 7237 27457 27461
subst 27453 354 7237 27462 27460
subst 7239 7237 354 27463 7260
subst 7239 354 529 1986 27464
mp 4358 27451 27465
intro 27466
intro 27467
mp 6744 17594 1986
intro 27469
mp 27450 27468 27470
mp 4371 1986 27471
intro 27472
gen 27473
mp 6746 1986 27474
intro 27475
dne 27476
intro 27477
mp 6747 1986 1986
intro 27479
intro 27480
mp 6749 1986 27481
intro 27482
dne 27483
mp 6747 27478 27484
intro 27485
mp 6749 1986 17614
intro 27487
dne 27488
mp 352 27486 27489
intro 27490
mp 6751 1986 1986
intro 27492
intro 27493
mp 6753 1986 27494
intro 27495
dne 27496
mp 352 27497 2198
mp 6750 27491 27498
mp 4361 27448 27499
imp 352 1551
imp 27501 89
spec 4359 1 1986
subst 7239 354 142 1986 27464
mp 4349 27503 27504
intro 27505
intro 27506
mp 1550 17594 1986
intro 27508
mp 27502 27507 27509
mp 4361 1986 27510
intro 27511
gen 27512
mp 1552 1986 27513
intro 27514
dne 27515
intro 27516
mp 1553 1986 1986
intro 27518
intro 27519
mp 1555 1986 27520
intro 27521
dne 27522
mp 1553 27517 27523
intro 27524
mp 1555 1986 17614
intro 27526
dne 27527
mp 352 27525 27528
intro 27529
mp 1557 1986 1986
intro 27531
intro 27532
mp 1559 1986 27533
intro 27534
dne 27535
mp 352 27536 2198
mp 1556 27530 27537
mp 4352 27500 27538
subst 1027 338 51 27539 2195
mp 27445 27447 27540
intro 27541
mp 1560 27542 6768
intro 27543
mp 6754 27544 6756
intro 27545
dne 27546
mp 778 1986 27547
intro 27548
mp 207 6716 27549
intro 27550
dne 27551
mp 778 1986 27552
intro 27553
mp 834 27444 27554
intro 27555
dne 27556
intro 27557
mp 343 27558 6823
intro 27559
mp 6451 27560 6857
intro 27561
intro 27562
intro 27563
intro 27564
gen 27565
gen 27566
gen 27567
gen 27568
gen 27569
mp 787 27302 27570
intro 27571
= 6909 711
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
all 27577
imp 27578 89
+ 3065 691
= 710 27580
imp 27581 89
all 27582
imp 27583 89
imp 27584 89
all 27585
imp 27586 89
+ 13308 4491
+ 3071 4492
= 27588 27589
imp 27590 89
all 27591
imp 27592 89
imp 27593 89
all 27594
imp 27595 89
+ 3071 4491
= 27597 18124
imp 27598 89
all 27599
imp 27600 89
imp 27601 89
all 27602
imp 27603 89
= 27588 18124
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
imp 27604 27611
imp 27596 27612
+ 2128 529
+ 27614 16874
= 27615 18143
imp 27616 89
all 27617
imp 27618 89
imp 27619 89
all 27620
imp 27621 89
= 27615 18152
imp 27623 89
all 27624
imp 27625 89
imp 27626 89
all 27627
imp 27628 89
imp 18159 27629
imp 27622 27630
all 27631
spec 18200 150 18201
spec 27632 18 27633
spec 27613 25 27634
+ 6515 4491
+ 4930 4492
= 27636 27637
imp 27638 89
all 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
imp 6878 27644
+ 17098 16874
+ 588 16875
= 27646 27647
imp 27648 89
all 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 18222 27654
all 27655
+ 148 18170
+ 588 18172
= 27657 27658
imp 27659 89
all 27660
imp 27661 89
imp 27662 89
all 27663
imp 27664 89
imp 18180 27665
all 27666
all 27667
spec 686 142 1986
spec 27668 127 27669
spec 27656 17 27670
spec 27645 5 27671
mp 699 27672 1986
mp 27587 27635 27673
+ 528 4491
+ 532 4492
= 27675 27676
imp 27677 89
all 27678
imp 27679 89
imp 27680 89
all 27681
imp 27682 89
imp 18260 27683
+ 17 529
+ 27685 16874
+ 532 16875
= 27686 27687
imp 27688 89
all 27689
imp 27690 89
imp 27691 89
all 27692
imp 27693 89
imp 18278 27694
all 27695
+ 528 18170
+ 532 18172
= 27697 27698
imp 27699 89
all 27700
imp 27701 89
imp 27702 89
all 27703
imp 27704 89
imp 18180 27705
all 27706
all 27707
spec 583 142 1986
spec 27708 5 27709
spec 27696 1 27710
spec 27684 17 27711
mp 708 27712 1986
mp 27579 27674 27713
intro 27714
intro 27715
gen 27716
gen 27717
gen 27718
gen 27719
gen 27720
mp 725 27572 27721
intro 27722
= 6907 27580
imp 27724 89
all 27725
imp 27726 89
spec 27594 5 1986
spec 27725 1 1986
+ 542 17
+ 6879 127
= 27731 1
+ 543 17
+ 6890 127
= 27734 1
= 1 6909
subst 27736 675 6911 6970 6967
+ 6915 17
+ 18416 127
= 27739 1
+ 4636 588
+ 6917 3065
= 27742 6918
refl 27741
law 27744
subst 27743 588 532 3225 27745
+ 18416 1
+ 6917 143
= 27747 27748
+ 18639 1
+ 18638 8
= 27750 27751
all 27752
spec 23 4636 1986
spec 27753 127 27754
spec 27749 17 27755
subst 27740 27741 6911 27746 27756
= 27734 17191
refl 27733
law 27759
subst 27758 543 6915 6937 27760
subst 27735 27738 6911 27757 27761
subst 27735 6911 675 27737 27762
= 27731 17191
refl 27730
law 27765
subst 27764 542 543 1986 27766
subst 27732 27733 675 27763 27767
= 1 27731
+ 6981 17
+ 18471 127
= 27771 1
+ 6973 148
+ 6978 709
= 27774 6983
refl 27773
law 27776
subst 27775 148 528 7016 27777
+ 18471 1
+ 6978 2844
= 27779 27780
+ 18689 1
+ 18688 8
= 27782 27783
all 27784
spec 23 6973 1986
spec 27785 142 27786
spec 27781 17 27787
subst 27772 27773 6974 27778 27788
subst 27764 542 6981 7029 27766
subst 27732 27770 6974 27789 27790
subst 27769 27730 6974 27791 27766
subst 6908 6974 27730 27792 7021
subst 6908 27730 675 27768 27793
mp 676 27729 27794
intro 27795
mp 27727 27728 27796
intro 27797
mp 27596 1986 27798
intro 27799
gen 27800
mp 546 1986 27801
intro 27802
dne 27803
mp 27587 1986 27804
intro 27805
gen 27806
mp 549 1986 27807
intro 27808
dne 27809
intro 27810
gen 27811
gen 27812
gen 27813
gen 27814
mp 687 27723 27815
intro 27816
+ 1535 1
= 27818 17
imp 27819 89
imp 342 27820
imp 27821 89
imp 27822 89
all 27823
imp 27824 89
imp 27825 89
all 27826
spec 447 1 1986
spec 446 338 27828
mp 352 27829 2198
= 25409 367
imp 27831 89
all 27832
imp 27833 89
= 383 367
imp 27835 89
all 27836
imp 27837 89
= 3695 664
imp 27839 89
all 27840
imp 27841 89
imp 27842 89
all 27843
imp 27844 89
= 7 367
imp 27846 89
all 27847
imp 27848 89
imp 27849 381
imp 27838 27850
imp 3725 27851
= 184 367
imp 27853 89
all 27854
imp 27855 89
imp 27849 119
imp 27856 27857
imp 3742 27858
all 27859
spec 640 367 1986
spec 27860 51 27861
spec 27852 338 27862
= 3695 3786
imp 27864 89
all 27865
imp 27866 89
imp 27867 89
all 27868
imp 27869 89
+ 1796 370
= 3695 27871
imp 27872 89
all 27873
imp 27874 89
imp 27875 89
all 27876
imp 27877 89
imp 3686 3725
imp 27878 27879
= 3695 3649
imp 27881 89
all 27882
imp 27883 89
imp 27884 89
all 27885
imp 27886 89
imp 3742 3725
imp 27887 27888
all 27889
spec 3763 51 3764
spec 27890 249 27891
spec 27880 338 27892
= 3599 27871
imp 27894 89
all 27895
imp 27896 89
imp 27897 89
all 27898
imp 27899 89
imp 3686 27900
spec 3803 249 3804
spec 27901 51 27902
mp 3711 27903 3769
mp 27870 27893 27904
mp 27309 27905 1986
mp 27845 27863 27906
+ 338 338
= 27908 367
spec 27836 338 1986
= 27908 1
+ 2175 338
= 27912 2402
refl 27912
law 27914
subst 27913 338 2175 2193 27915
+ 1 338
= 27908 27917
refl 27908
law 27919
subst 27918 338 2175 2193 27920
subst 27911 27912 25436 27916 27921
subst 27911 25436 2324 25437 27922
subst 27911 2324 367 7564 27923
mp 27909 27910 27924
intro 27925
mp 27838 27907 27926
= 25428 367
spec 27832 51 1986
subst 25431 2324 367 7564 25487
mp 27928 27929 27930
intro 27931
mp 27834 27927 27932
mp 27445 27447 27933
intro 27934
+ 2208 1
= 27936 127
imp 27937 89
imp 342 27938
imp 27939 89
imp 27940 770
= 27818 142
imp 27942 89
imp 342 27943
imp 27944 89
imp 27945 4979
all 27946
imp 449 4216
= 457 688
imp 27949 89
all 27950
imp 27951 89
imp 27952 89
imp 434 27953
imp 27954 89
imp 455 27955
imp 27956 89
imp 27948 27957
imp 27958 89
imp 23339 27959
all 27960
all 27961
spec 472 17 1986
spec 27962 338 27963
spec 27947 5 27964
spec 27941 1 27965
mp 27822 27966 1986
subst 770 1 51 1986 27967
mp 1573 27935 27968
intro 27969
mp 342 18076 1986
mp 207 27971 1986
mp 317 27970 27972
mp 89 1986 27973
intro 27974
+ 0 368
= 27976 664
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
= 27976 3679
imp 27984 89
all 27985
imp 27986 89
imp 27987 89
all 27988
imp 27989 89
imp 27849 347
imp 7557 27991
imp 27990 27992
spec 27860 0 27861
spec 27993 338 27994
= 27976 3786
imp 27996 89
all 27997
imp 27998 89
imp 27999 89
all 28000
imp 28001 89
= 27976 27871
imp 28003 89
all 28004
imp 28005 89
imp 28006 89
all 28007
imp 28008 89
imp 3686 27990
imp 28009 28010
= 27976 3649
imp 28012 89
all 28013
imp 28014 89
imp 28015 89
all 28016
imp 28017 89
imp 3742 27990
imp 28018 28019
all 28020
spec 3763 0 3764
spec 28021 249 28022
spec 28011 338 28023
= 3704 371
imp 28025 89
all 28026
imp 28027 89
imp 28028 89
all 28029
imp 28030 89
spec 27901 0 27902
spec 379 17 1986
mp 1619 28033 1986
mp 28031 28032 28034
mp 28002 28024 28035
mp 27309 28036 1986
mp 27983 27995 28037
mp 7557 28038 7571
mp 27834 28039 27932
mp 2170 2199 28040
intro 28041
subst 770 1 0 1986 27967
mp 1619 28042 28043
mp 89 1986 28044
intro 28045
mp 207 27975 28046
intro 28047
dne 28048
intro 28049
mp 27819 1986 1986
intro 28051
intro 28052
mp 27821 1986 28053
intro 28054
dne 28055
mp 27819 28050 28056
intro 28057
mp 27821 1986 5157
intro 28059
dne 28060
mp 342 28058 28061
intro 28062
mp 27822 28063 1986
mp 89 1986 28064
intro 28065
gen 28066
mp 27824 1986 28067
intro 28068
dne 28069
mp 89 1986 28070
intro 28071
gen 28072
mp 27827 27830 28073
intro 28074
dne 28075
intro 28076
gen 28077
mp 673 27817 28078
intro 28079
= 690 24835
imp 28081 89
all 28082
imp 28083 89
imp 28084 89
all 28085
imp 28086 89
= 6870 24843
imp 28088 89
all 28089
imp 28090 89
imp 28091 89
all 28092
imp 28093 89
= 18215 24852
imp 28095 89
all 28096
imp 28097 89
imp 28098 89
all 28099
imp 28100 89
+ 2641 18170
+ 688 18172
= 28102 28103
imp 28104 89
all 28105
imp 28106 89
imp 28107 89
all 28108
imp 28109 89
* 2641 148
+ 2128 28111
= 28112 24852
imp 28113 89
all 28114
imp 28115 89
spec 28108 150 1986
* 2128 150
+ 688 28118
* 2128 25
+ 142 28120
= 28119 28121
spec 28114 25 1986
= 28112 1
+ 6896 4491
* 2641 142
+ 2128 28126
+ 28127 3028
= 28128 1
+ 529 2649
+ 28130 4491
+ 688 23683
+ 28132 3028
= 28133 1
+ 23242 2649
+ 688 3028
+ 28136 23683
= 28137 1
+ 24843 2649
+ 18271 23683
= 28140 1
+ 18638 142
+ 16932 28142
* 2641 150
+ 529 28144
= 1 28145
= 28145 1
+ 16932 18638
+ 142 28148
* 5 2641
+ 28150 19228
+ 529 28151
= 28152 1
+ 142 18638
+ 16932 28154
+ 529 19228
+ 28150 28156
+ 28150 1
= 28157 28158
spec 6995 18638 6996
refl 28155
law 28161
subst 28159 28154 28142 28160 28162
+ 529 28158
+ 28150 2844
= 28164 28165
spec 12832 16932 12833
spec 28166 18638 28167
subst 28153 28155 28143 28163 28168
= 28145 2844
= 28144 1
* 2128 42
* 2641 622
= 28173 1
+ 4492 2649
+ 16874 23683
= 28176 1
+ 16932 2649
+ 28150 23683
= 28179 28158
spec 19484 17 19485
refl 28178
law 28182
subst 28180 2649 18638 28181 28183
+ 1 23683
= 28176 28185
spec 19484 1 19485
refl 28175
law 28188
subst 28186 4492 16932 28187 28189
subst 28177 28178 28148 28184 28190
* 3020 8
+ 18170 18172
= 28192 28193
all 28194
spec 74 2128 1986
spec 28195 1 28196
spec 16877 17 28197
subst 28174 28175 28148 28191 28198
= 28144 16875
= 128 17191
spec 15 17 1986
spec 28201 1 28202
refl 28120
law 28204
subst 28200 25 42 28203 28205
subst 28171 28172 28148 28199 28206
refl 28121
law 28208
subst 28170 28120 28148 28207 28209
subst 28147 28149 28143 28169 28210
subst 28146 28121 28143 28211 28209
+ 16932 142
+ 28213 18638
+ 28150 529
+ 28215 19228
= 28216 1
+ 28215 1
= 28218 28165
* 17 3020
+ 28220 5
+ 28221 1
+ 28220 8
= 28222 28223
all 28224
spec 23 16932 1986
spec 28225 142 28226
spec 28219 18638 28227
subst 28217 28155 28143 28163 28228
+ 28213 2649
+ 28215 23683
= 28231 28218
refl 28230
law 28233
subst 28232 2649 18638 28181 28234
= 28140 28185
= 18271 1
+ 142 16932
spec 6995 16932 6996
= 18271 2844
refl 24843
law 28241
subst 28240 4492 16932 28187 28242
subst 28237 28238 28213 28239 28243
refl 28139
law 28245
subst 28236 24843 28213 28244 28246
subst 28141 28230 28214 28235 28247
subst 28141 28214 28143 28229 28248
subst 28141 28143 28121 28212 28249
= 28137 28185
refl 28135
law 28252
subst 28251 23242 24843 1986 28253
subst 28138 28139 28121 28250 28254
+ 18638 529
+ 24901 28256
= 1 28137
+ 24901 529
+ 28259 18638
* 17 2641
+ 28261 688
+ 28262 19228
= 28263 1
+ 529 18638
+ 24901 28265
+ 688 19228
+ 28261 28267
+ 28261 1
= 28268 28269
spec 12842 18638 12843
refl 28266
law 28272
subst 28270 28265 28256 28271 28273
+ 28262 1
+ 28261 4475
= 28275 28276
* 127 3020
+ 28278 5
+ 28279 1
+ 28278 8
= 28280 28281
all 28282
spec 23 24901 1986
spec 28283 529 28284
spec 28277 18638 28285
subst 28264 28266 28257 28274 28286
+ 28259 2649
+ 28262 23683
= 28289 28275
refl 28288
law 28291
subst 28290 2649 18638 28181 28292
= 28136 1
+ 529 24901
spec 12842 24901 12843
= 28136 4475
spec 19484 5 19485
refl 23242
law 28299
subst 28297 4491 24901 28298 28300
subst 28294 28295 28259 28296 28301
subst 28251 23242 28259 28302 28253
subst 28138 28288 28260 28293 28303
subst 28138 28260 28257 28287 28304
subst 28258 28135 28257 28305 28253
+ 28256 24901
+ 19228 688
+ 28308 28261
= 28309 1
+ 18638 28259
+ 19228 28269
+ 19228 1
+ 28261 28313
= 28312 28314
* 142 3020
+ 28316 8
+ 28316 1
+ 5 28318
= 28317 28319
all 28320
spec 34 18638 1986
spec 28321 24901 28322
spec 28315 529 28323
+ 18638 28295
+ 688 28261
+ 19228 28326
= 28327 28313
refl 28325
law 28329
subst 28328 28295 28259 28296 28330
+ 28308 1
+ 19228 4475
= 28332 28333
+ 28316 5
+ 28335 1
= 28336 28317
all 28337
spec 23 18638 1986
spec 28338 529 28339
spec 28334 24901 28340
subst 28310 28325 28311 28331 28341
subst 28310 28311 28257 28324 28342
+ 28256 4491
+ 28308 3028
= 28345 28332
refl 28344
law 28347
subst 28346 4491 24901 28298 28348
+ 1 3028
= 28133 28350
= 28132 1
= 28132 4475
refl 28130
law 28354
subst 28353 2649 18638 28181 28355
subst 28352 28265 28256 28271 28356
refl 28131
law 28358
subst 28351 28130 28256 28357 28359
subst 28134 28344 28307 28349 28360
subst 28134 28307 28257 28343 28361
subst 28134 28257 28135 28306 28362
subst 28134 28135 28121 28255 28363
= 28128 28350
refl 28125
law 28366
subst 28365 6896 28130 1986 28367
subst 28129 28131 28121 28364 28368
+ 18688 688
+ 24901 28370
= 1 28128
+ 28370 24901
* 142 2641
+ 28374 2128
+ 28375 28261
= 28376 1
+ 24901 688
+ 18688 28378
+ 28374 28269
+ 28374 1
+ 28261 28381
= 28380 28382
* 529 3020
+ 28384 8
+ 28384 1
+ 5 28386
= 28385 28387
all 28388
spec 34 18688 1986
spec 28389 24901 28390
spec 28383 688 28391
+ 688 24901
+ 18688 28393
+ 2128 28261
+ 28374 28395
= 28396 28381
+ 1 2128
= 13539 28398
spec 15 688 1986
spec 28399 24901 28400
refl 28394
law 28402
subst 28397 28393 28378 28401 28403
+ 28375 1
+ 28374 13539
= 28405 28406
+ 28384 5
+ 28408 1
= 28409 28385
all 28410
spec 23 18688 1986
spec 28411 688 28412
spec 28407 24901 28413
subst 28377 28394 28379 28404 28414
subst 28377 28379 28371 28392 28415
+ 28370 4491
+ 28375 3028
= 28418 28405
refl 28417
law 28420
subst 28419 4491 24901 28298 28421
= 28127 1
+ 688 18688
spec 28399 18688 28400
= 28127 13539
spec 19484 127 19485
refl 6896
law 28428
subst 28426 6895 18688 28427 28429
subst 28423 28424 28370 28425 28430
subst 28365 6896 28370 28431 28367
subst 28129 28417 28373 28422 28432
subst 28129 28373 28371 28416 28433
subst 28372 28125 28371 28434 28367
+ 24901 18688
+ 688 28436
+ 28261 28374
+ 2128 28438
= 28439 1
+ 24901 28424
+ 2128 28374
+ 28261 28442
= 28443 28269
refl 28441
law 28445
subst 28444 28424 28370 28425 28446
+ 2128 28269
+ 28261 13539
= 28448 28449
+ 2641 8
+ 5 17177
= 28451 28452
all 28453
spec 34 688 1986
spec 28454 24901 28455
spec 28450 18688 28456
subst 28440 28441 28371 28447 28457
= 28112 13539
= 28111 1
* 2128 622
* 2641 528
= 28462 1
+ 4491 6895
+ 3028 28126
= 28465 1
+ 24901 6895
+ 28261 28126
= 28468 28269
refl 28467
law 28470
subst 28469 6895 18688 28427 28471
+ 1 28126
= 28465 28473
refl 28464
law 28475
subst 28474 4491 24901 28298 28476
subst 28466 28467 28436 28472 28477
* 2641 25
+ 3028 16875
= 28479 28480
spec 28195 5 28196
spec 28481 127 28482
subst 28463 28464 28436 28478 28483
= 28111 16875
refl 28118
law 28486
subst 28485 150 622 11007 28487
subst 28460 28461 28436 28484 28488
refl 28119
law 28490
subst 28459 28118 28436 28489 28491
subst 28124 28437 28371 28458 28492
subst 28124 28371 28125 28435 28493
subst 28124 28125 28121 28369 28494
mp 28122 28123 28495
intro 28496
mp 28116 28117 28497
intro 28498
mp 28110 1986 28499
intro 28500
gen 28501
mp 24846 1986 28502
intro 28503
dne 28504
mp 28101 1986 28505
intro 28506
gen 28507
mp 24849 1986 28508
intro 28509
dne 28510
mp 28094 1986 28511
intro 28512
gen 28513
mp 546 1986 28514
intro 28515
dne 28516
mp 28087 1986 28517
intro 28518
gen 28519
mp 549 1986 28520
intro 28521
dne 28522
intro 28523
intro 28524
gen 28525
gen 28526
gen 28527
gen 28528
mp 663 28080 28529
intro 28530
+ 5 142
= 980 28532
imp 28533 89
all 28534
imp 28535 89
imp 28536 136
imp 657 28537
+ 5 529
= 184 28539
imp 28540 89
all 28541
imp 28542 89
imp 28543 123
imp 708 28544
all 28545
spec 630 17 1986
spec 28546 5 28547
spec 28538 1 28548
mp 566 28549 1986
= 128 622
imp 28551 89
all 28552
imp 28553 89
imp 18885 18776
imp 7314 28555
spec 25698 17 25699
spec 28556 42 28557
mp 635 28558 1986
spec 28552 1 1986
mp 6035 28560 28203
intro 28561
mp 28554 28559 28562
mp 626 28550 28563
mp 123 6398 28564
= 7 532
imp 28566 89
all 28567
imp 28568 89
= 184 28532
imp 28570 89
all 28571
imp 28572 89
imp 28573 123
imp 650 28574
spec 28546 1 28547
spec 28575 5 28576
+ 17 530
= 28578 23224
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
all 28583
imp 28584 89
imp 657 28585
= 23298 24835
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
all 28591
imp 28592 89
imp 708 28593
all 28594
spec 578 17 1986
spec 28595 5 28596
spec 28586 1 28597
mp 566 28598 1986
mp 575 28577 28599
= 128 532
imp 28601 89
all 28602
imp 28603 89
spec 18887 6028 18888
mp 434 28605 1986
= 18 6028
spec 28602 5 1986
spec 28201 5 28202
mp 28607 28608 28609
intro 28610
mp 28604 28606 28611
mp 28569 28600 28612
mp 219 28565 28613
intro 28614
intro 28615
intro 28616
gen 28617
gen 28618
gen 28619
mp 641 28531 28620
intro 28621
+ 622 1
= 28623 17
imp 28624 89
all 28625
imp 28626 89
= 980 528
imp 28628 89
all 28629
imp 28630 89
= 11863 5
imp 28632 89
all 28633
imp 28634 89
imp 28635 18776
imp 28631 28636
spec 25698 42 25699
spec 28637 5 28638
mp 626 28639 1986
imp 201 28635
imp 650 28641
+ 27685 1
= 28643 5
imp 28644 89
all 28645
imp 28646 89
imp 201 28647
imp 708 28648
all 28649
spec 613 17 1986
spec 28650 1 28651
spec 28642 5 28652
mp 575 28653 28599
mp 618 28654 7333
mp 28627 28640 28655
mp 26134 26135 28656
intro 28657
dne 28658
intro 28659
intro 28660
gen 28661
gen 28662
gen 28663
mp 631 28622 28664
intro 28665
imp 7329 6394
spec 221 5 1986
spec 28667 1 28668
mp 215 28669 1986
mp 219 27070 28670
imp 1205 136
spec 125 5 1986
spec 28672 1 28673
subst 807 1 5 1986 2602
mp 119 28674 28675
mp 123 1986 28676
intro 28677
mp 815 28671 28678
intro 28679
gen 28680
gen 28681
mp 621 28666 28682
intro 28683
= 128 412
imp 28685 89
all 28686
imp 28687 89
imp 18776 136
imp 28688 28689
imp 123 18885
imp 27191 28691
all 28692
spec 140 5 1986
spec 28693 6 28694
spec 28690 1 28695
mp 26777 28696 26791
mp 201 28697 1986
= 6953 17
imp 28699 89
all 28700
imp 28701 89
= 174 17
imp 28703 89
all 28704
imp 28705 89
= 6953 150
imp 28707 89
all 28708
imp 28709 89
+ 12763 1
= 28711 148
imp 28712 89
all 28713
imp 28714 89
= 149 5
imp 28716 89
all 28717
imp 28718 89
= 28711 5
imp 28720 89
all 28721
imp 28722 89
imp 28719 28723
imp 28715 28724
= 12848 17
imp 28726 89
all 28727
imp 28728 89
= 12848 5
imp 28730 89
all 28731
imp 28732 89
imp 123 28733
imp 28729 28734
all 28735
spec 140 532 1986
spec 28736 25 28737
spec 28725 5 28738
= 28711 2700
imp 28740 89
all 28741
imp 28742 89
imp 19034 28743
imp 25923 28744
+ 4930 1
= 28746 2893
imp 28747 89
all 28748
imp 28749 89
imp 123 28750
imp 25933 28751
all 28752
+ 6515 1
= 28754 150
imp 28755 89
all 28756
imp 28757 89
imp 123 28758
imp 25944 28759
all 28760
all 28761
spec 159 17 1986
spec 28762 17 28763
spec 28753 127 28764
spec 28745 1 28765
mp 19085 28766 19132
imp 207 19034
imp 20294 28768
spec 487 127 1986
spec 28769 1 28770
+ 148 533
= 542 28772
imp 28773 89
all 28774
imp 28775 89
imp 28776 89
all 28777
imp 28778 89
imp 28779 22226
imp 22226 28779
imp 28781 89
imp 28780 28782
+ 4930 691
= 690 28784
imp 28785 89
all 28786
imp 28787 89
imp 28788 89
all 28789
imp 28790 89
imp 28791 20294
imp 20294 28791
imp 28793 89
imp 28792 28794
imp 28795 89
+ 588 4492
= 24639 28797
imp 28798 89
all 28799
imp 28800 89
imp 28801 89
all 28802
imp 28803 89
imp 28804 21880
imp 21880 28804
imp 28806 89
imp 28805 28807
imp 28808 89
all 28809
spec 603 127 1986
spec 28810 17 28811
spec 28796 1 28812
mp 28780 1986 1986
intro 28814
intro 28815
mp 28783 28813 28816
intro 28817
dne 28818
= 1 150
refl 25
law 28821
subst 28820 25 5 1986 28822
subst 24636 5 25 28823 1986
mp 28779 28819 28824
mp 22226 28771 28825
mp 207 28826 1986
mp 18885 28767 28827
mp 28710 28739 28828
= 150 1
imp 28830 28719
spec 125 25 1986
spec 28831 5 28832
mp 120 28833 1986
mp 28706 28829 28834
intro 28835
imp 23817 4357
spec 204 17 1986
spec 28837 5 28838
mp 18772 28839 1986
= 23371 1
= 23371 128
refl 3621
law 28843
subst 28842 0 1 6433 28844
subst 28841 25 5 1986 28845
= 1 23371
add0 17
law 28848
subst 28847 3621 17 28849 28844
subst 4356 3621 5 28846 28850
mp 37 28840 28851
intro 28852
mp 207 28836 28853
mp 28702 1986 28854
intro 28855
gen 28856
mp 122 28698 28857
intro 28858
dne 28859
intro 28860
intro 28861
gen 28862
gen 28863
gen 28864
mp 614 28684 28865
intro 28866
+ 0 558
= 567 28868
imp 28869 89
all 28870
imp 28871 89
imp 28872 89
all 28873
imp 28874 89
+ 0 533
= 28578 28876
imp 28877 89
all 28878
imp 28879 89
imp 28880 89
all 28881
imp 28882 89
imp 28883 22226
spec 526 17 1986
spec 28884 1 28885
+ 588 556
+ 23371 558
= 28887 28888
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
+ 532 530
+ 3621 533
= 28896 28897
imp 28898 89
all 28899
imp 28900 89
imp 28901 89
all 28902
imp 28903 89
= 642 28876
imp 28905 89
all 28906
imp 28907 89
imp 28908 89
all 28909
imp 28910 89
imp 28904 28911
+ 528 689
+ 532 691
= 28913 28914
imp 28915 89
all 28916
imp 28917 89
imp 28918 89
all 28919
imp 28920 89
imp 28921 24842
all 28922
imp 27683 18260
all 28924
all 28925
spec 554 17 1986
spec 28926 1 28927
spec 28923 0 28928
spec 28912 5 28929
+ 3065 530
= 28931 643
imp 28932 89
all 28933
imp 28934 89
imp 28935 89
all 28936
imp 28937 89
= 1 3621
refl 20341
law 28940
subst 28939 20341 5 20343 28941
spec 28586 8 28597
mp 596 28943 1986
subst 28585 8 8 5814 28944
subst 28938 5 20341 28942 28945
mp 28895 28930 28946
mp 28875 28886 28947
intro 28948
mp 597 1986 28949
= 28887 568
imp 28951 89
all 28952
imp 28953 89
imp 28954 89
all 28955
imp 28956 89
+ 3065 533
= 28578 28958
imp 28959 89
all 28960
imp 28961 89
imp 28962 89
all 28963
imp 28964 89
imp 28938 28965
spec 28595 8 28596
spec 28966 5 28967
+ 26541 533
= 28578 28969
imp 28970 89
all 28971
imp 28972 89
imp 28973 89
all 28974
imp 28975 89
imp 28911 28904
imp 24842 28921
all 28978
all 27684
all 28980
spec 583 17 1986
spec 28981 1 28982
spec 28979 0 28983
spec 28977 5 28984
imp 22226 28883
spec 586 17 1986
spec 28986 1 28987
mp 505 28988 1986
mp 28875 28985 28989
subst 28976 8 8 5814 28990
subst 28938 20341 5 20343 28991
mp 28957 28968 28992
intro 28993
mp 598 28950 28994
intro 28995
gen 28996
gen 28997
gen 28998
mp 604 28867 28999
intro 29000
= 557 28868
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
all 29006
imp 29007 89
+ 17 18962
= 29009 517
imp 29010 89
all 29011
imp 29012 89
spec 29006 0 1986
+ 5 21934
= 29015 1816
spec 29011 1 1986
= 29009 1
= 163 1
+ 0 163
= 1 29020
= 29020 1
+ 0 265
spec 3 265 1986
= 29020 2
refl 1816
law 29026
subst 29025 70 265 5390 29027
subst 29022 29023 265 29024 29028
subst 29021 1816 265 29029 29027
subst 29019 265 1816 29030 5390
subst 1205 70 1816 29031 27284
= 29009 25
refl 29015
law 29034
subst 29033 21934 0 21936 29035
subst 29018 20341 5 20343 29036
subst 29018 5 1816 29032 29037
mp 29016 29017 29038
intro 29039
mp 29013 29014 29040
intro 29041
mp 29008 1986 29042
intro 29043
gen 29044
mp 483 1986 29045
intro 29046
dne 29047
intro 29048
gen 29049
gen 29050
mp 587 29001 29051
intro 29052
+ 6977 689
+ 3190 691
= 29054 29055
imp 29056 89
all 29057
imp 29058 89
imp 29059 89
all 29060
imp 29061 89
+ 16662 4491
+ 12763 4492
= 29063 29064
imp 29065 89
all 29066
imp 29067 89
imp 29068 89
all 29069
imp 29070 89
= 7008 29055
imp 29072 89
all 29073
imp 29074 89
spec 29069 5 1986
spec 29073 1 1986
= 7008 1
= 1 6959
= 6959 1
subst 29080 6943 6911 6958 6963
subst 29079 534 6911 29081 6962
subst 6914 6911 534 29082 6941
subst 7023 542 543 1986 7031
subst 6906 6887 534 29083 29084
= 1 6905
subst 29086 6886 6974 7033 7031
subst 29078 6976 6974 7007 7013
subst 29078 6974 6886 29087 29088
subst 29078 6886 534 29085 29089
mp 535 29077 29090
intro 29091
mp 29075 29076 29092
intro 29093
mp 29071 1986 29094
intro 29095
gen 29096
mp 546 1986 29097
intro 29098
dne 29099
mp 29062 1986 29100
intro 29101
gen 29102
mp 549 1986 29103
intro 29104
dne 29105
intro 29106
gen 29107
gen 29108
gen 29109
gen 29110
mp 584 29053 29111
intro 29112
spec 23237 1 1986
= 559 557
spec 23226 5 1986
+ 142 1422
= 1 29117
refl 557
law 29119
subst 29118 557 559 1986 29120
mp 29115 29116 29121
intro 29122
mp 23228 29114 29123
intro 29124
mp 23239 1986 29125
intro 29126
gen 29127
mp 562 1986 29128
intro 29129
dne 29130
mp 23231 1986 29131
intro 29132
gen 29133
mp 565 1986 29134
intro 29135
dne 29136
intro 29137
gen 29138
gen 29139
gen 29140
mp 579 29113 29141
intro 29142
subst 29080 6911 6887 6942 29081
subst 29078 534 6887 29144 1986
= 1 7008
subst 29146 531 6974 29088 7012
subst 6906 6974 531 29147 7033
subst 6906 531 6887 29145 29148
mp 6888 6904 29149
mp 544 6885 29150
intro 29151
mp 6883 6884 29152
intro 29153
mp 6878 1986 29154
intro 29155
gen 29156
mp 537 1986 29157
intro 29158
dne 29159
mp 699 1986 29160
intro 29161
gen 29162
mp 540 1986 29163
intro 29164
dne 29165
intro 29166
gen 29167
gen 29168
gen 29169
gen 29170
mp 555 29143 29171
intro 29172
+ 127 161
= 558 29174
imp 29175 89
all 29176
imp 29177 89
= 558 161
imp 29179 89
all 29180
imp 29181 89
= 533 2700
imp 29183 89
all 29184
imp 29185 89
imp 29186 21876
imp 20294 29187
= 691 18
imp 29189 89
all 29190
imp 29191 89
= 691 17
imp 29193 89
all 29194
imp 29195 89
imp 29192 29196
imp 21880 29197
all 29198
spec 514 127 1986
spec 29199 17 29200
spec 29188 163 29201
= 163 163
spec 29180 5 1986
mp 29203 29204 19992
intro 29205
mp 29182 29202 29206
= 456 516
spec 29176 1 1986
= 556 1
= 1 29174
refl 516
law 29212
subst 29211 516 517 1986 29213
+ 0 556
= 1 29215
= 29215 1
+ 0 263
spec 3 263 1986
= 29215 2
refl 517
law 29221
subst 29220 456 263 5365 29222
subst 29217 29218 263 29219 29223
subst 29216 517 263 29224 29222
subst 29210 263 517 29225 5365
subst 29210 517 516 29214 29226
mp 29208 29209 29227
intro 29228
mp 29178 29207 29229
mp 1102 1986 29230
intro 29231
gen 29232
mp 520 1986 29233
intro 29234
dne 29235
mp 497 1986 29236
intro 29237
gen 29238
mp 523 1986 29239
intro 29240
dne 29241
intro 29242
gen 29243
gen 29244
mp 527 29173 29245
intro 29246
= 456 6028
imp 29248 89
all 29249
imp 29250 89
= 558 18
imp 29252 89
all 29253
imp 29254 89
imp 29255 22226
imp 20130 29256
= 533 18
imp 29258 89
all 29259
imp 29260 89
imp 29261 20294
imp 22600 29262
all 29263
spec 509 17 1986
spec 29264 1 29265
spec 29257 5 29266
mp 505 29267 1986
subst 22226 8 13 6037 1986
mp 29251 29268 29269
intro 29270
intro 29271
gen 29272
gen 29273
gen 29274
mp 515 29247 29275
intro 29276
+ 3065 1
= 29278 142
imp 29279 89
all 29280
imp 29281 89
spec 102 142 1986
subst 21880 0 17 19858 29283
intro 29284
= 128 0
imp 29286 89
all 29287
imp 29288 89
spec 492 17 1986
+ 0 142
= 6953 29291
imp 29292 89
all 29293
imp 29294 89
+ 0 5
= 3257 29296
imp 29297 89
all 29298
imp 29299 89
= 143 0
imp 29301 89
all 29302
imp 29303 89
imp 29300 29304
= 2894 18
imp 29306 89
all 29307
imp 29308 89
imp 29309 19030
all 29310
spec 181 17 1986
spec 29311 0 29312
spec 29305 127 29313
= 29278 29291
imp 29315 89
all 29316
imp 29317 89
= 6953 3065
imp 29319 89
all 29320
imp 29321 89
= 28711 3071
imp 29323 89
all 29324
imp 29325 89
+ 3071 1
= 29327 5
imp 29328 89
all 29329
imp 29330 89
imp 29331 28723
imp 29326 29332
+ 0 127
spec 28736 588 28737
spec 29333 29334 29335
= 532 588
= 3190 1
imp 29338 28723
spec 125 532 1986
spec 29339 588 29340
= 1 3065
refl 588
law 29343
subst 29342 588 532 3225 29344
mp 29337 29341 29345
mp 29322 29336 29346
= 143 29291
imp 29348 89
all 29349
imp 29350 89
= 29327 529
imp 29352 89
all 29353
imp 29354 89
imp 19034 29331
imp 29355 29356
+ 7521 1
= 29358 17
imp 29359 89
all 29360
imp 29361 89
= 29358 5
imp 29363 89
all 29364
imp 29365 89
imp 123 29366
imp 29362 29367
all 29368
spec 140 588 1986
spec 29369 127 29370
spec 29357 29334 29371
mp 29282 29372 1986
= 127 29334
= 142 1
imp 29375 19034
spec 125 127 1986
spec 29376 29334 29377
= 1 29291
spec 3 127 1986
refl 29334
law 29381
subst 29379 29334 127 29380 29382
mp 29374 29378 29383
mp 29351 29373 29384
mp 29318 29347 29385
mp 29295 29314 29386
mp 29289 29290 29387
mp 449 29285 29388
intro 29389
= 23628 142
imp 29391 89
all 29392
imp 29393 89
= 29278 530
imp 29395 89
all 29396
imp 29397 89
= 29327 6294
imp 29399 89
all 29400
imp 29401 89
= 25945 5
imp 29403 89
all 29404
imp 29405 89
imp 29406 29331
imp 29402 29407
spec 29369 558 29370
spec 29408 127 29409
= 588 558
= 3065 1
imp 29412 29331
spec 125 588 1986
spec 29413 558 29414
= 1 530
refl 558
law 29417
subst 29416 558 588 1986 29418
mp 29411 29415 29419
mp 29398 29410 29420
= 23421 142
imp 29422 89
all 29423
imp 29424 89
= 23628 1422
imp 29426 89
all 29427
imp 29428 89
= 25945 18014
imp 29430 89
all 29431
imp 29432 89
+ 18014 1
= 29434 5
imp 29435 89
all 29436
imp 29437 89
imp 29438 29406
imp 29433 29439
+ 6895 1
= 29441 17
imp 29442 89
all 29443
imp 29444 89
= 29441 5
imp 29446 89
all 29447
imp 29448 89
imp 123 29449
imp 29445 29450
all 29451
spec 140 558 1986
spec 29452 556 29453
spec 29440 127 29454
= 4475 688
imp 29456 89
all 29457
imp 29458 89
= 25945 689
imp 29460 89
all 29461
imp 29462 89
imp 123 29463
imp 29459 29464
= 13539 2128
imp 29466 89
all 29467
imp 29468 89
+ 2649 1
= 29470 4491
imp 29471 89
all 29472
imp 29473 89
imp 123 29474
imp 29469 29475
all 29476
= 17177 127
imp 29478 89
all 29479
imp 29480 89
+ 3028 1
= 29482 163
imp 29483 89
all 29484
imp 29485 89
imp 123 29486
imp 29481 29487
all 29488
all 29489
spec 172 142 1986
spec 29490 142 29491
spec 29477 1 29492
spec 29465 5 29493
spec 107 142 1986
mp 25933 29494 29495
mp 219 29496 28670
mp 29429 29455 29497
= 556 127
= 1422 1
imp 29500 29438
spec 125 556 1986
spec 29501 127 29502
mp 29499 29503 1986
mp 29425 29498 29504
mp 29394 29421 29505
mp 29282 29390 29506
mp 27004 1986 29507
intro 29508
= 691 142
imp 29510 89
all 29511
imp 29512 89
spec 29511 1 1986
= 23224 3065
= 6964 3222
= 689 142
imp 29516 29517
+ 1 2649
= 29519 13
= 2649 5
imp 29520 29521
all 29522
spec 46 533 1986
spec 29523 127 29524
spec 29518 142 29525
= 690 1
+ 18014 689
= 29528 1
* 688 150
= 29530 1
= 29530 691
refl 21824
law 29533
subst 29532 25 5 1986 29534
subst 29531 530 3065 1986 29535
= 1 29530
* 688 128
+ 18014 691
= 29538 29539
spec 4495 17 4496
spec 29540 1 29541
subst 29537 21824 21825 29542 29534
subst 29529 21824 3065 29536 29543
= 690 6964
refl 23224
law 29546
subst 29545 142 1422 19696 29547
subst 29527 21825 3065 29544 29548
mp 29515 29526 29549
mp 27001 29514 29550
intro 29551
mp 29513 1986 29552
intro 29553
gen 29554
mp 122 1986 29555
intro 29556
dne 29557
mp 27004 1986 29558
intro 29559
mp 215 29509 29560
intro 29561
dne 29562
mp 27004 1986 29563
intro 29564
gen 29565
mp 21802 1986 29566
intro 29567
dne 29568
mp 20130 1986 29569
intro 29570
gen 29571
mp 496 1986 29572
intro 29573
dne 29574
intro 29575
intro 29576
gen 29577
gen 29578
gen 29579
mp 510 29277 29580
intro 29581
spec 228 0 4314
mp 491 29583 1986
mp 112 29584 18784
intro 29585
gen 29586
mp 493 29582 29587
intro 29588
= 23322 17
imp 29590 89
all 29591
imp 29592 89
= 128 163
imp 29594 89
all 29595
imp 29596 89
= 143 161
imp 29598 89
all 29599
imp 29600 89
= 162 5
imp 29602 89
all 29603
imp 29604 89
imp 29605 18885
imp 29601 29606
spec 19037 70 19038
spec 29607 5 29608
= 143 556
imp 29610 89
all 29611
imp 29612 89
imp 283 29613
spec 479 17 1986
spec 29614 1 29615
mp 283 29616 24432
mp 29597 29609 29617
imp 29019 29605
spec 125 70 1986
spec 29619 5 29620
mp 481 29621 1986
mp 29593 29618 29622
intro 29623
= 163 456
subst 29625 1 0 1986 22096
subst 29019 21934 0 21936 29626
subst 1205 70 0 29627 27284
mp 306 1986 29628
intro 29629
mp 207 29624 29630
mp 132 1986 29631
intro 29632
gen 29633
mp 483 1986 29634
intro 29635
dne 29636
intro 29637
intro 29638
gen 29639
gen 29640
mp 488 29589 29641
intro 29642
+ 2497 1
= 29644 69
imp 29645 89
all 29646
imp 29647 89
= 25 2497
imp 29649 89
all 29650
imp 29651 89
= 128 2240
imp 29653 89
all 29654
imp 29655 89
+ 2240 1
= 29657 5
imp 29658 89
all 29659
imp 29660 89
imp 29661 136
imp 29656 29662
spec 28693 2495 28694
spec 29663 59 29664
= 5 2495
spec 28672 2495 28673
= 1 2497
refl 2495
law 29669
subst 29668 2495 5 2503 29670
mp 29666 29667 29671
mp 29652 29665 29672
= 29657 163
imp 29674 89
all 29675
imp 29676 89
imp 283 29677
imp 19085 29678
= 162 556
imp 29680 89
all 29681
imp 29682 89
imp 123 29683
imp 25923 29684
all 29685
spec 25857 5 25858
spec 29686 51 29687
spec 29679 1 29688
mp 21909 29689 21954
mp 283 29690 1986
mp 29648 29673 29691
intro 29692
gen 29693
gen 29694
mp 480 29643 29695
intro 29696
mp 451 1986 24529
mp 434 1986 24523
spec 459 5 1986
mp 438 1986 23551
intro 29701
dne 29702
mp 436 29700 29703
intro 29704
mp 461 29699 29705
intro 29706
intro 29707
mp 465 29698 29708
intro 29709
intro 29710
gen 29711
gen 29712
gen 29713
gen 29714
mp 473 29697 29715
intro 29716
spec 410 1 1986
mp 283 29718 1986
imp 23329 89
all 29720
imp 29721 89
imp 23342 89
all 29723
imp 29724 89
subst 1011 5 208 1986 6413
+ 23889 5
= 29727 142
imp 29728 89
all 29729
imp 29730 89
imp 29731 89
imp 18744 29732
imp 29733 89
imp 29734 89
all 29735
spec 429 1 1986
spec 428 17 29737
+ 23900 1
= 29739 529
imp 29740 89
imp 23003 29741
imp 29742 89
imp 29743 89
all 29744
imp 29745 89
imp 29746 89
all 29747
imp 29748 89
= 7 1165
imp 29750 89
all 29751
imp 29752 89
+ 1170 1
= 29754 688
imp 29755 89
imp 29753 29756
imp 29757 89
imp 29758 89
all 29759
imp 29760 89
imp 29761 89
all 29762
imp 29763 89
spec 29762 1 1986
imp 20268 29729
imp 29766 89
spec 29744 5 1986
mp 20268 1986 1986
mp 29728 29769 1986
intro 29770
mp 29767 29768 29771
intro 29772
mp 29746 29765 29773
intro 29774
mp 29764 1986 29775
intro 29776
gen 29777
mp 29730 1986 29778
intro 29779
dne 29780
intro 29781
mp 29731 1986 1986
intro 29783
intro 29784
mp 29733 1986 29785
intro 29786
dne 29787
mp 29731 29782 29788
intro 29789
mp 18744 1986 1986
intro 29791
intro 29792
mp 29733 1986 29793
intro 29794
dne 29795
mp 18744 29790 29796
intro 29797
mp 29734 29798 1986
mp 29749 1986 29799
intro 29800
gen 29801
mp 29736 29738 29802
intro 29803
dne 29804
subst 29725 208 5 29726 29805
mp 29722 1986 29806
intro 29807
gen 29808
mp 211 29719 29809
intro 29810
dne 29811
intro 29812
gen 29813
gen 29814
mp 448 29717 29815
intro 29816
= 418 183
imp 29818 89
all 29819
imp 29820 89
imp 29821 89
imp 416 29822
imp 29823 89
imp 29824 89
all 29825
imp 29826 89
imp 428 29827
all 29828
= 29727 0
imp 29830 89
all 29831
imp 29832 89
imp 29833 89
imp 18744 29834
imp 29835 89
imp 29836 89
all 29837
imp 29838 89
ind 428
+ 58 0
= 29841 0
imp 29842 89
all 29843
imp 29844 89
imp 29845 89
imp 315 29846
imp 29847 89
spec 29837 0 1986
spec 315 1 1986
mp 315 1986 29850
* 208 0
+ 29852 0
= 29853 0
spec 29843 0 1986
* 6 0
+ 29856 0
= 29857 1
mul0 208
law 29859
add0 29852
law 29861
subst 29858 29852 0 29860 29862
mp 29854 29855 29863
intro 29864
mp 29845 29851 29865
intro 29866
mp 29848 29849 29867
intro 29868
mp 29839 29840 29869
+ 1173 5
= 29871 412
imp 29872 89
all 29873
imp 29874 89
imp 29875 89
imp 23003 29876
imp 29877 89
imp 29878 89
all 29879
imp 29880 89
mp 422 1986 1986
intro 29882
intro 29883
mp 424 1986 29884
intro 29885
dne 29886
* 1165 1
+ 29888 5
= 29889 939
imp 29890 89
all 29891
imp 29892 89
imp 29893 89
imp 29753 29894
imp 29895 89
imp 29896 89
all 29897
imp 29898 89
= 6 412
imp 29900 89
= 26652 939
imp 29902 89
all 29903
imp 29904 89
+ 1173 183
= 29906 412
imp 29907 89
all 29908
imp 29909 89
imp 29910 89
imp 29905 29911
imp 29912 89
spec 29897 6 1986
= 184 939
imp 29915 89
all 29916
imp 29917 89
imp 27237 89
imp 29919 26749
imp 18776 29920
spec 225 6 1986
spec 29921 412 29922
mp 29918 29923 1986
mp 29901 29924 1986
mp 29905 1986 29925
+ 417 6
= 29927 183
spec 29908 1 1986
+ 1170 183
= 29930 1
s 418
+ 1170 17
s 29933
= 29934 208
refl 29932
law 29936
subst 29935 418 17 1986 29937
addS 417 5
law 29939
subst 29931 29932 183 29938 29940
mp 29928 29929 29941
intro 29942
mp 29910 29926 29943
intro 29944
mp 29913 29914 29945
intro 29946
mp 29899 1986 29947
intro 29948
+ 1173 0
= 29950 412
imp 29951 89
all 29952
imp 29953 89
imp 29954 89
imp 23813 29955
imp 29956 89
spec 29897 0 1986
spec 315 127 1986
mp 23813 1986 29959
* 412 208
+ 29961 0
= 29962 183
spec 29952 208 1986
+ 24307 0
= 29965 1
+ 417 412
= 24150 1
+ 64 1
+ 64 183
= 29969 29970
= 1 939
subst 27236 6 412 1986 27253
refl 412
law 29974
subst 29972 412 6 29973 29975
+ 58 6
refl 29977
law 29978
subst 29971 6 412 29976 29979
subst 29968 29927 183 29941 29980
mulS 412 1
law 29982
add0 29961
law 29984
subst 29966 29961 29967 29983 29985
subst 29966 29967 183 29981 29986
mp 29963 29964 29987
intro 29988
mp 29954 29960 29989
intro 29990
mp 29957 29958 29991
intro 29992
mp 29899 1986 29993
intro 29994
mp 29901 29949 29995
intro 29996
dne 29997
mp 29899 1986 29998
intro 29999
gen 30000
mp 421 29887 30001
intro 30002
dne 30003
intro 30004
mp 416 1986 1986
intro 30006
intro 30007
mp 424 1986 30008
intro 30009
dne 30010
mp 416 30005 30011
mp 29881 1986 30012
intro 30013
gen 30014
mp 427 1986 30015
intro 30016
dne 30017
intro 30018
gen 30019
mp 29829 29870 30020
gen 30021
mp 430 29817 30022
intro 30023
spec 213 1 1986
mp 207 30025 24494
intro 30026
gen 30027
mp 411 30024 30028
intro 30029
imp 387 390
imp 30031 89
* 367 0
+ 249 30033
= 30034 400
imp 30035 89
all 30036
imp 30037 89
spec 3776 0 1986
+ 250 30033
* 367 26905
+ 51 30041
= 30040 30042
spec 30036 26905 1986
= 30034 1
* 7173 7173
= 30046 1
+ 252 252
+ 252 30048
+ 252 30049
+ 1 30050
+ 1 30051
+ 1 30052
+ 1 30053
+ 51 30054
* 367 26907
+ 51 30056
= 1 30057
= 30057 275
= 30056 1
* 2324 26822
+ 5 250
* 2324 30062
= 30063 1
+ 1 30049
+ 1 30065
+ 1 30066
+ 26822 30067
+ 5 5820
+ 5 30069
+ 5 30070
+ 30062 30071
= 30072 1
+ 252 30067
+ 1 30074
+ 250 30071
+ 5 30076
= 30077 8
= 30076 1
+ 252 30066
+ 1 30080
+ 250 30070
+ 5 30082
= 30083 8
= 30082 1
+ 252 30065
+ 1 30086
+ 250 30069
+ 5 30088
= 30089 8
spec 26918 30049 26923
refl 30087
law 30092
subst 30090 30086 30051 30091 30093
spec 26918 30065 26923
subst 30085 30087 30052 30094 30095
refl 30081
law 30097
subst 30084 30080 30052 30096 30098
spec 26918 30066 26923
subst 30079 30081 30053 30099 30100
refl 30075
law 30102
subst 30078 30074 30053 30101 30103
+ 30062 1
= 30105 26917
spec 22 252 6031
spec 30106 30067 30107
subst 30073 30075 30054 30104 30108
* 51 26822
* 2323 26822
+ 30110 30111
* 51 30062
* 2323 30062
+ 30113 30114
= 30115 1
+ 26822 30111
+ 30062 30114
= 30118 30105
= 30114 1
+ 1 30048
+ 1 30121
+ 26822 30122
+ 5 5819
+ 5 30124
+ 30062 30125
= 30126 1
+ 252 30122
+ 1 30128
+ 250 30125
+ 5 30130
= 30131 8
= 30130 1
+ 252 30121
+ 1 30134
+ 250 30124
+ 5 30136
= 30137 8
spec 26918 30048 26923
refl 30135
law 30140
subst 30138 30134 30065 30139 30141
spec 26918 30121 26923
subst 30133 30135 30066 30142 30143
refl 30129
law 30145
subst 30132 30128 30066 30144 30146
spec 30106 30122 30107
subst 30127 30129 30067 30147 30148
* 2175 26822
+ 30110 30150
* 2175 30062
+ 30113 30152
= 30153 1
+ 26822 30150
+ 30062 30152
= 30156 30105
= 30152 1
+ 26822 26822
+ 30062 30062
= 30160 1
+ 252 26822
+ 1 30162
+ 250 30062
+ 5 30164
= 30165 8
spec 26918 252 26923
refl 30163
law 30168
subst 30166 30162 30121 30167 30169
spec 30106 26822 30107
subst 30161 30163 30122 30170 30171
+ 30110 30110
+ 30113 30113
= 30174 1
+ 26822 30110
+ 30062 30113
= 30177 30105
= 30113 1
* 51 252
+ 55 30180
+ 1446 6167
= 30182 1
+ 1 30180
+ 5 6167
= 30185 8
spec 56 252 1986
refl 30184
law 30188
subst 30186 30180 252 30187 30189
+ 1 6167
= 30182 30191
refl 30181
law 30193
subst 30192 55 1 7244 30194
subst 30183 30184 26822 30190 30195
spec 6191 1 6192
spec 6190 252 30197
subst 30179 30181 26822 30196 30198
refl 30176
law 30200
subst 30178 30110 26822 30199 30201
+ 1 30113
= 30174 30203
refl 30173
law 30205
subst 30204 30110 26822 30199 30206
subst 30175 30176 30159 30202 30207
spec 2298 26822 2305
subst 30158 30173 30159 30208 30209
subst 30158 30159 30122 30172 30210
refl 30155
law 30212
subst 30157 30150 30122 30211 30213
+ 1 30152
= 30153 30215
refl 30151
law 30217
subst 30216 30110 26822 30199 30218
subst 30154 30155 30123 30214 30219
spec 2376 26822 2377
subst 30120 30151 30123 30220 30221
subst 30120 30123 30067 30149 30222
refl 30117
law 30224
subst 30119 30111 30067 30223 30225
+ 1 30114
= 30115 30227
refl 30112
law 30229
subst 30228 30110 26822 30199 30230
subst 30116 30117 30068 30226 30231
spec 2391 26822 2392
subst 30064 30112 30068 30232 30233
subst 30064 30068 30054 30109 30234
* 2324 26905
* 2324 26907
= 30237 2389
refl 30236
law 30239
subst 30238 26905 26822 26912 30240
* 1 26907
= 30056 30242
refl 30041
law 30244
subst 30243 367 2324 2466 30245
subst 30060 30236 30061 30241 30246
subst 30060 30061 30054 30235 30247
refl 30042
law 30249
subst 30059 30041 30054 30248 30250
subst 30058 30042 30055 30251 30250
+ 51 7237
* 30253 30253
+ 51 2319
* 30255 30255
= 30256 1
+ 30253 30052
+ 5 5821
+ 5 30259
+ 30255 30260
= 30261 1
+ 7237 30052
+ 51 30263
+ 2319 30260
+ 51 30265
= 30266 275
+ 2319 1
+ 5 8
= 30268 30269
spec 22 1 6031
spec 30270 30052 30271
refl 30264
law 30273
subst 30267 30263 30054 30272 30274
+ 30255 1
+ 51 30268
= 30276 30277
spec 2408 7237 2409
spec 30278 30052 30279
subst 30262 30264 30055 30275 30280
* 51 30253
* 7237 30253
+ 30282 30283
* 51 30255
* 2319 30255
+ 30285 30286
= 30287 1
+ 30253 30283
+ 30255 30286
= 30290 30276
= 30286 1
+ 30121 30121
+ 30124 30124
= 30294 1
+ 30048 30121
+ 1 30296
+ 5819 30124
+ 5 30298
= 30299 8
= 30298 1
+ 252 30134
+ 250 30136
= 30303 881
refl 30302
law 30305
subst 30304 30134 30065 30139 30306
+ 5819 1
+ 250 881
= 30308 30309
spec 5870 252 5871
spec 30310 30121 30311
subst 30301 30302 30086 30307 30312
subst 30301 30086 30051 30091 30313
refl 30297
law 30315
subst 30300 30296 30051 30314 30316
+ 30124 1
+ 5 30308
= 30318 30319
spec 22 30048 6031
spec 30320 30121 30321
subst 30295 30297 30052 30317 30322
* 1 30253
+ 30324 30324
* 5 30255
+ 30326 30326
= 30327 1
+ 30121 30324
+ 30124 30326
= 30330 30318
= 30326 1
* 1 7237
+ 52 30333
+ 2495 5948
= 30335 1
+ 1 30333
+ 5 5948
= 30338 8
spec 6007 1 6008
refl 30337
law 30341
subst 30339 30333 30048 30340 30342
+ 1 5948
= 30335 30344
refl 30334
law 30346
subst 30345 52 1 3844 30347
subst 30336 30337 30121 30343 30348
spec 7279 7237 7280
subst 30332 30334 30121 30349 30350
refl 30329
law 30352
subst 30331 30324 30121 30351 30353
+ 1 30326
= 30327 30355
refl 30325
law 30357
subst 30356 30324 30121 30351 30358
subst 30328 30329 30293 30354 30359
* 2319 1
+ 59 59
= 30361 30362
spec 79 1 6018
spec 30363 30253 30364
subst 30292 30325 30293 30360 30365
subst 30292 30293 30052 30323 30366
refl 30289
law 30368
subst 30291 30283 30052 30367 30369
+ 1 30286
= 30287 30371
= 30285 1
* 51 7237
+ 861 30374
* 51 2319
+ 861 30376
= 30377 1
+ 51 30374
+ 51 30376
= 30380 275
= 30376 1
spec 6190 1 30197
subst 30382 2297 7237 7253 30383
refl 30379
law 30385
subst 30381 30374 7237 30384 30386
+ 1 30376
= 30377 30388
refl 30375
law 30390
subst 30389 861 51 11179 30391
subst 30378 30379 30253 30387 30392
spec 11186 7237 11187
subst 30373 30375 30253 30393 30394
refl 30284
law 30396
subst 30372 30282 30253 30395 30397
subst 30288 30289 30258 30370 30398
* 30255 1
+ 55 30361
= 30400 30401
spec 2303 7237 2304
spec 30402 30253 30403
subst 30257 30284 30258 30399 30404
subst 30257 30258 30055 30281 30405
* 30253 388
* 30255 7173
= 30408 30400
= 7173 1
+ 7237 51
+ 2319 51
= 30412 1
+ 1 275
+ 5 275
= 30415 2406
spec 34 1 1986
spec 33 51 30417
spec 30416 1 30418
+ 1 8034
+ 5 26228
= 30421 8
refl 30420
law 30423
subst 30422 8034 275 26227 30424
spec 30270 51 30271
subst 30413 30420 30414 30425 30426
subst 30413 30414 30253 30419 30427
= 7173 8034
refl 388
law 30430
subst 30429 353 7237 7260 30431
subst 30410 30411 30253 30428 30432
refl 30407
law 30434
subst 30409 388 30253 30433 30435
* 1 7173
= 30046 30437
refl 11934
law 30439
subst 30438 388 30253 30433 30440
subst 30047 30407 30254 30436 30441
subst 30047 30254 30055 30406 30442
subst 30047 30055 30042 30252 30443
+ 252 30033
= 30445 30046
= 1 7173
subst 30447 388 5 1986 30431
subst 1011 5 388 30448 6413
+ 30046 30033
= 30450 1
= 1 30046
subst 30452 11934 30055 30443 30440
+ 30055 0
add0 30055
law 30455
+ 30055 30033
+ 5 30260
+ 5 30458
+ 51 30459
+ 30460 30033
+ 30460 1
= 30461 30462
= 30033 1
* 2324 0
mul0 2324
law 30466
= 30033 3833
refl 30033
law 30469
subst 30468 367 2324 2466 30470
subst 30464 30465 0 30467 30471
refl 30457
law 30473
subst 30463 30033 0 30472 30474
+ 1 30033
= 30450 30476
+ 11934 30033
refl 30478
law 30479
subst 30477 11934 30055 30443 30480
subst 30451 30457 30454 30475 30481
subst 30451 30454 30055 30456 30482
subst 30451 30055 11934 30453 30483
subst 30446 388 5 30449 30484
subst 30045 11934 30042 30444 30485
mp 30043 30044 30486
intro 30487
mp 30038 30039 30488
intro 30489
intro 30490
mp 389 17545 1986
intro 30492
mp 30032 30491 30493
mp 3778 1986 30494
intro 30495
gen 30496
mp 391 1986 30497
intro 30498
dne 30499
intro 30500
mp 392 1986 1986
intro 30502
intro 30503
mp 394 1986 30504
intro 30505
dne 30506
mp 392 30501 30507
intro 30508
mp 394 1986 17565
intro 30510
dne 30511
mp 387 30509 30512
intro 30513
mp 396 1986 1986
intro 30515
intro 30516
mp 398 1986 30517
intro 30518
dne 30519
mp 352 30520 2198
mp 395 30514 30521
intro 30522
gen 30523
mp 409 30030 30524
intro 30525
= 3771 371
imp 30527 89
all 30528
imp 30529 89
imp 30530 89
all 30531
imp 30532 89
imp 352 356
imp 30534 89
= 30034 371
imp 30536 89
all 30537
imp 30538 89
spec 30531 0 1986
* 367 252
+ 0 30541
= 30040 30542
spec 30537 252 1986
* 354 354
* 27452 27452
= 30546 1
* 367 250
+ 0 30548
= 1 30549
= 30549 1
+ 0 30050
spec 3 30050 1986
= 30549 2
= 30548 1
* 2324 252
* 2324 250
= 30557 1
* 2323 252
+ 30180 30559
* 2323 250
+ 6167 30561
= 30562 1
+ 252 30559
+ 250 30561
= 30565 881
= 30561 1
* 2175 252
+ 30180 30568
* 2175 250
+ 6167 30570
= 30571 1
+ 252 30568
+ 250 30570
= 30574 881
= 30570 1
+ 30180 30180
+ 6167 6167
= 30578 1
+ 252 30180
+ 250 6167
= 30581 881
refl 30580
law 30583
subst 30582 30180 252 30187 30584
= 30578 30191
refl 30577
law 30587
subst 30586 30180 252 30187 30588
subst 30579 30580 30048 30585 30589
spec 2298 252 2305
subst 30576 30577 30048 30590 30591
refl 30573
law 30593
subst 30575 30568 30048 30592 30594
+ 1 30570
= 30571 30596
refl 30569
law 30598
subst 30597 30180 252 30187 30599
subst 30572 30573 30049 30595 30600
spec 2376 252 2377
subst 30567 30569 30049 30601 30602
refl 30564
law 30604
subst 30566 30559 30049 30603 30605
+ 1 30561
= 30562 30607
refl 30560
law 30609
subst 30608 30180 252 30187 30610
subst 30563 30564 30050 30606 30611
spec 2391 252 2392
subst 30558 30560 30050 30612 30613
= 30548 5479
refl 30541
law 30616
subst 30615 367 2324 2466 30617
subst 30555 30556 30050 30614 30618
refl 30542
law 30620
subst 30554 30541 30050 30619 30621
subst 30551 30552 30050 30553 30622
subst 30550 30542 30050 30623 30621
* 7237 7237
* 2319 2319
= 30626 1
+ 30048 30048
spec 30310 30048 30311
+ 30333 30333
+ 5948 5948
= 30631 1
+ 30048 30333
+ 5819 5948
= 30634 30308
refl 30633
law 30636
subst 30635 30333 30048 30340 30637
= 30631 30344
refl 30630
law 30640
subst 30639 30333 30048 30340 30641
subst 30632 30633 30628 30638 30642
spec 30363 7237 30364
subst 30627 30630 30628 30643 30644
subst 30627 30628 30050 30629 30645
* 7237 354
* 2319 27452
= 30648 30361
refl 30647
law 30650
subst 30649 354 7237 27462 30651
* 1 27452
= 30546 30653
refl 30545
law 30655
subst 30654 354 7237 27462 30656
subst 30547 30647 30625 30652 30657
subst 30547 30625 30050 30646 30658
subst 30547 30050 30542 30624 30659
= 30445 30546
subst 27453 354 5 1986 27460
subst 1011 5 354 30662 6413
+ 30546 30033
= 30664 1
= 1 30546
subst 30666 30545 30050 30659 30656
+ 30050 0
add0 30050
law 30669
+ 30050 30033
+ 5821 30033
+ 5821 1
= 30672 30673
refl 30671
law 30675
subst 30674 30033 0 30472 30676
= 30664 30476
+ 30545 30033
refl 30679
law 30680
subst 30678 30545 30050 30659 30681
subst 30665 30671 30668 30677 30682
subst 30665 30668 30050 30670 30683
subst 30665 30050 30545 30667 30684
subst 30661 354 5 30663 30685
subst 30045 30545 30542 30660 30686
mp 30543 30544 30687
intro 30688
mp 30539 30540 30689
intro 30690
intro 30691
mp 355 17594 1986
intro 30693
mp 30535 30692 30694
mp 30533 1986 30695
intro 30696
gen 30697
mp 357 1986 30698
intro 30699
dne 30700
intro 30701
mp 358 1986 1986
intro 30703
intro 30704
mp 360 1986 30705
intro 30706
dne 30707
mp 358 30702 30708
intro 30709
mp 360 1986 17614
intro 30711
dne 30712
mp 352 30710 30713
intro 30714
mp 362 1986 1986
intro 30716
intro 30717
mp 364 1986 30718
intro 30719
dne 30720
mp 352 30721 2198
mp 361 30715 30722
intro 30723
gen 30724
mp 380 30526 30725
intro 30726
imp 802 201
imp 745 30728
spec 18779 338 18780
spec 30729 1 30730
mp 342 30731 1986
mp 802 30732 25291
mp 195 18762 30733
intro 30734
dne 30735
mp 317 1986 30736
intro 30737
mp 317 1986 1986
intro 30739
mp 771 30738 30740
intro 30741
dne 30742
intro 30743
intro 30744
gen 30745
mp 345 30727 30746
intro 30747
= 251 246
imp 449 834
imp 30750 89
imp 806 318
all 30752
mp 449 1986 1986
intro 30754
intro 30755
mp 30750 1986 30756
intro 30757
dne 30758
intro 6708
intro 30760
mp 30750 1986 30761
intro 30762
dne 30763
subst 3876 5 0 30764 1986
subst 30753 17 0 30759 30765
mp 320 1986 30766
intro 30767
+ 260 252
= 30769 246
imp 1242 207
imp 30771 89
imp 30770 30772
spec 310 17 1986
spec 30773 5 30774
mp 30749 30775 1986
mp 30751 30768 30776
intro 30777
= 261 252
subst 30779 1 0 1986 1986
mp 30749 30778 30780
intro 30781
intro 30782
intro 30783
gen 30784
gen 30785
gen 30786
mp 337 30748 30787
intro 30788
spec 315 0 1986
mp 4796 4797 30790
imp 49 89
all 30792
imp 30793 89
spec 319 0 1986
spec 92 0 1986
mp 30794 30795 30796
mp 30794 30797 30796
mp 4792 30791 30798
intro 30799
mp 321 30789 30800
intro 30801
gen 24519
mp 316 30802 30803
intro 30804
= 250 0
spec 302 5 1986
= 2 249
imp 30808 89
all 30809
imp 30810 89
= 971 0
imp 30812 89
all 30813
imp 30814 89
= 8 260
imp 30816 89
all 30817
imp 30818 89
imp 30819 22304
imp 25812 30820
spec 229 250 1986
spec 30821 0 30822
+ 251 1
= 30824 0
imp 30825 89
all 30826
imp 30827 89
imp 17193 89
all 30829
imp 30830 89
= 5198 261
imp 30832 89
all 30833
imp 30834 89
+ 261 1
= 30836 5
imp 30837 89
all 30838
imp 30839 89
imp 30840 25812
imp 30835 30841
spec 25825 304 25826
spec 30842 0 30843
= 304 304
spec 30829 252 1986
mp 30845 30846 17195
intro 30847
mp 30831 30844 30848
= 304 0
= 251 1
imp 30851 30840
spec 125 304 1986
spec 30852 0 30853
subst 30851 246 0 18084 1986
mp 30850 30854 30855
mp 30828 30849 30856
mp 30815 30823 30857
spec 112 250 1986
mp 30811 30858 30859
mp 30806 30807 30860
mp 306 1986 30861
= 2 250
imp 30863 89
all 30864
imp 30865 89
= 8 249
imp 30867 89
all 30868
imp 30869 89
imp 30870 26292
imp 5261 30871
spec 229 252 1986
spec 30872 0 30873
= 881 251
imp 30875 89
all 30876
imp 30877 89
= 971 261
imp 30879 89
all 30880
imp 30881 89
imp 30840 5261
imp 30882 30883
spec 26786 304 26787
spec 30884 0 30885
+ 252 250
= 30887 304
spec 30876 250 1986
= 1 251
+ 1 249
= 971 30891
spec 15 250 1986
spec 30892 252 30893
subst 30890 304 30887 30894 17195
mp 30888 30889 30895
intro 30896
mp 30878 30886 30897
mp 30828 30898 30856
mp 26668 30874 30899
spec 112 252 1986
mp 30866 30900 30901
mp 292 22287 30902
mp 206 30862 30903
intro 30904
intro 30905
gen 30906
gen 30907
mp 311 30805 30908
intro 30909
spec 294 1 1986
mp 207 30911 1986
mp 292 30912 1986
intro 30913
dne 30914
mp 206 1986 30915
intro 30916
mp 206 1986 1986
intro 30918
mp 207 30917 30919
intro 30920
dne 30921
intro 30922
gen 30923
mp 303 30910 30924
intro 30925
= 250 208
imp 30927 89
all 30928
spec 213 252 1986
mp 293 30930 30912
* 727 208
= 30932 19221
* 2093 208
= 30934 19224
imp 30935 7448
* 1797 208
= 30937 236
= 1797 5
imp 30938 30939
all 30940
spec 244 727 1986
spec 30941 249 30942
spec 30936 1 30943
* 2093 1
= 30945 19237
* 2093 249
= 30947 1
* 5297 5297
+ 30949 19950
* 1324 1324
+ 30951 19951
= 30952 1
subst 22171 5490 5484 22169 22172
subst 30953 5689 5484 30954 1986
* 5 19161
+ 19895 30956
= 1 30952
+ 30956 19895
* 17 1796
* 17 30960
+ 30961 1
+ 1 30961
= 30962 30963
spec 15 30956 1986
spec 30964 19895 30965
+ 30956 19950
+ 30961 19951
= 30968 30962
refl 30967
law 30970
subst 30969 19950 19895 19974 30971
+ 1 19951
= 30952 30973
= 30951 1
* 5 19168
* 529 1324
* 17 30977
= 30978 70
= 30977 1
* 5297 142
spec 19520 142 19521
* 1422 529
= 30983 4636
refl 19177
law 30985
subst 30984 556 5297 19524 30986
= 1 30983
spec 20703 142 20704
subst 30988 19177 19168 30989 30986
subst 30980 19177 30981 30987 30990
subst 30980 30981 19161 30982 30991
refl 30976
law 30993
subst 30979 19168 19161 30992 30994
spec 19520 5297 19521
subst 30975 30976 30956 30995 30996
refl 30950
law 30998
subst 30974 30949 30956 30997 30999
subst 30953 30967 30959 30972 31000
subst 30953 30959 30957 30966 31001
subst 30958 30950 30957 31002 30999
+ 260 726
* 31004 250
* 4098 249
= 31006 1
* 726 250
+ 21962 31008
* 726 249
* 1796 249
+ 31010 31011
= 31012 1
+ 19895 31008
* 17 726
* 17 31015
+ 31016 31011
+ 31016 1
= 31017 31018
= 31011 1
* 5 5297
* 142 31021
* 17 1324
* 529 31023
= 31024 1
* 556 5297
* 1422 1324
= 31027 18355
refl 31026
law 31029
subst 31028 556 5297 19524 31030
= 1 31027
spec 20703 5297 20704
subst 31032 31026 31022 31033 31030
subst 31025 31026 30949 31031 31034
subst 31025 30949 30976 30996 31035
subst 31025 30976 30956 30995 31036
* 142 250
* 142 31038
* 529 249
* 529 31040
= 31041 533
= 31040 1
* 5 556
* 17 1422
= 31045 70
refl 31044
law 31047
subst 31046 556 5297 19524 31048
* 5297 5
spec 19520 5 19521
* 556 5
* 1422 17
= 31053 265
refl 31052
law 31055
subst 31054 556 5297 19524 31056
= 1 31053
spec 20703 5 20704
subst 31058 31052 31038 31059 31056
subst 31043 31052 31050 31057 31060
subst 31043 31050 31044 31051 31061
subst 31043 31044 31021 31049 31062
refl 31039
law 31064
subst 31042 31038 31021 31063 31065
* 529 533
= 7594 31067
spec 19280 142 19281
spec 31068 250 31069
subst 31020 31039 31022 31066 31070
subst 31020 31022 30956 31037 31071
refl 31014
law 31073
subst 31019 31008 30956 31072 31074
+ 1 31011
= 31012 31076
= 31010 1
* 142 19250
= 31079 1
* 161 1329
= 31081 20377
refl 22035
law 31083
subst 31082 163 5286 5396 31084
= 1 31081
spec 19938 5286 19939
subst 31086 22035 22012 31087 31084
subst 31080 22035 19950 31085 31088
subst 31080 19950 19954 19973 31089
subst 31080 19954 19895 19972 31090
* 142 19247
= 31092 558
refl 22048
law 31094
subst 31093 19862 19899 19944 31095
= 22204 18974
spec 19186 127 19187
spec 31097 250 31098
subst 31078 22048 22012 31096 31099
subst 31078 22012 19895 31091 31100
refl 31009
law 31102
subst 31077 21962 19895 31101 31103
subst 31013 31014 30957 31075 31104
* 4098 1
+ 22204 7594
= 31106 31107
* 10227 1
+ 7594 59
= 31109 31110
all 31111
spec 80 260 1986
spec 31112 726 31113
spec 31108 250 31114
subst 31007 31009 30957 31105 31115
= 30947 22006
spec 3982 260 3983
* 727 250
refl 31119
law 31120
subst 31117 727 31004 31118 31121
subst 30948 31005 30957 31116 31122
subst 30948 30957 30950 31003 31123
subst 30948 30950 5484 30955 31124
subst 30946 250 208 1986 31125
mp 30933 30944 31126
mp 728 1986 31127
intro 31128
gen 31129
mp 30929 30931 31130
intro 31131
dne 31132
intro 31133
intro 31134
gen 31135
gen 31136
gen 31137
gen 31138
mp 301 30926 31139
intro 31140
= 0 252
= 275 250
imp 31143 89
all 31144
imp 31145 89
spec 2172 252 2173
spec 290 1 1986
spec 289 1 31148
mp 283 31149 24432
mp 283 31150 24432
mp 31146 31147 31151
subst 17033 252 0 1986 17036
mp 31142 31152 31153
intro 31154
intro 31155
gen 31156
mp 295 31141 31157
intro 31158
+ 861 1
= 31160 69
imp 31161 89
all 31162
imp 31163 89
= 31160 5
imp 31165 89
all 31166
imp 31167 89
imp 31168 283
imp 865 31169
spec 19124 861 19125
spec 31170 59 31171
= 51 861
imp 381 283
spec 125 51 1986
spec 31174 861 31175
mp 31173 31176 20189
mp 865 31172 31177
= 31160 163
imp 31179 89
all 31180
imp 31181 89
imp 283 31182
imp 455 31183
= 19100 556
imp 31185 89
all 31186
imp 31187 89
imp 123 31188
imp 1248 31189
all 31190
spec 19115 5 19116
spec 31191 51 31192
spec 31184 1 31193
mp 279 31194 1986
mp 283 31195 1986
mp 31164 31178 31196
intro 31197
intro 31198
gen 31199
gen 31200
mp 291 31159 31201
intro 31202
= 30950 1
* 252 261
* 250 727
= 31206 1
* 252 250
* 250 249
= 31209 1
= 1 5689
refl 268
law 31212
subst 31211 268 5480 5696 31213
* 5 59
= 21685 31215
spec 85 1 5573
spec 31216 250 31217
subst 31210 5480 268 31214 31218
= 21685 31209
refl 31208
law 31221
subst 31220 250 261 21739 31222
subst 31207 31208 268 31219 31223
* 1 19158
+ 22007 31225
= 1 31206
+ 249 260
* 252 31228
* 250 31004
= 31230 1
* 252 249
* 252 260
+ 31232 31233
* 250 260
* 250 726
+ 31235 31236
= 31237 1
+ 22007 31233
+ 19895 31236
+ 19895 1
= 31240 31241
spec 31216 260 31217
refl 31239
law 31244
subst 31242 31233 31225 31243 31245
+ 1 31236
= 31237 31247
spec 31216 249 31217
refl 31234
law 31250
subst 31248 31232 22007 31249 31251
subst 31238 31239 31226 31246 31252
* 250 5198
+ 31235 21685
= 31254 31255
* 249 8
* 249 5
+ 31258 788
= 31257 31259
all 31260
spec 74 252 1986
spec 31261 249 31262
spec 31256 260 31263
subst 31231 31234 31226 31253 31264
= 31206 21685
spec 10143 249 10144
refl 31205
law 31268
subst 31266 261 31228 31267 31269
subst 31207 31229 31226 31265 31270
subst 31227 31205 31226 31271 31269
+ 31225 22007
+ 30956 1
+ 1 30956
= 31274 31275
spec 15 31225 1986
spec 31276 22007 31277
+ 31225 266
= 30967 31274
refl 31279
law 31281
subst 31280 266 22007 22079 31282
+ 1 19950
= 30950 31284
= 30949 1
* 1 19167
= 30976 59
refl 31287
law 31289
subst 31288 19167 19158 19192 31290
spec 19173 263 19174
subst 31286 31287 31225 31291 31292
refl 267
law 31294
subst 31285 264 31225 31293 31295
subst 31204 31279 31273 31283 31296
subst 31204 31273 31226 31278 31297
subst 31204 31226 31205 31272 31298
subst 31204 31205 268 31224 31299
intro 31300
gen 31301
gen 31302
gen 31303
gen 31304
mp 274 31203 31305
intro 31306
= 31228 1
= 1 261
+ 1 260
= 5198 31310
spec 15 249 1986
spec 31311 250 31312
refl 251
law 31314
subst 31309 251 254 31313 31315
subst 31308 251 252 1986 31316
intro 31317
gen 31318
gen 31319
gen 31320
mp 259 31307 31321
intro 31322
= 247 1
+ 0 246
= 31325 2
refl 31325
law 31327
subst 31326 246 0 18084 31328
+ 1 246
= 247 31330
refl 247
law 31332
subst 31331 246 0 18084 31333
subst 31324 31325 26980 31329 31334
subst 31324 26980 0 26982 31335
subst 31324 0 246 20228 31336
mp 248 31323 31337
intro 31338
= 236 235
= 235 2206
imp 31341 23052
imp 25832 31342
= 2206 236
imp 31344 1204
imp 27191 31345
all 31346
spec 241 5 1986
spec 31347 17 31348
spec 31343 1 31349
mp 1282 31350 25867
* 127 6
= 1 31352
refl 235
law 31354
subst 31353 235 236 1986 31355
mp 31340 31351 31356
subst 1011 5 17 31357 6413
mp 37 1986 31358
intro 31359
= 2206 235
= 127 17
imp 31361 31362
imp 147 31363
= 2210 236
imp 31365 23633
imp 19030 31366
all 31367
spec 241 17 1986
spec 31368 5 31369
spec 31364 1 31370
mp 132 31371 1986
mp 237 31372 1986
mp 37 1986 31373
intro 31374
mp 25862 31360 31375
intro 31376
dne 31377
intro 31378
gen 31379
gen 31380
gen 31381
mp 245 31339 31382
intro 31383
= 26886 0
= 142 143
= 1 26541
refl 23371
law 31388
subst 31387 23371 127 23373 31389
subst 31386 0 1 6433 31390
subst 29375 128 17 1986 31391
intro 31392
= 29969 0
= 5706 0
imp 31395 206
spec 233 64 1986
spec 31396 1 31397
+ 5285 5
= 31399 1
* 5 183
= 1 31401
mulS 1 5
law 31403
refl 26886
law 31405
subst 31402 26886 29969 31404 31406
subst 31400 26886 0 1986 31407
mp 31394 31398 31408
mp 206 31393 31409
intro 31410
+ 31352 26886
+ 31352 0
= 31412 31413
+ 1 31401
= 31415 3850
= 31401 0
imp 31416 31417
* 17 412
+ 1 31419
= 31420 13
= 31419 5
imp 31421 31422
all 31423
spec 46 26886 1986
spec 31424 0 31425
spec 31418 31352 31426
* 142 183
+ 31428 31401
= 31429 1
* 128 6
* 2700 183
= 31432 1
* 17 6
* 127 183
= 31435 1
+ 31428 0
= 1 31437
add0 31352
law 31439
refl 31413
law 31441
subst 31438 31413 31352 31440 31442
= 1 31428
refl 31352
law 31445
subst 31444 31352 31434 1986 31446
subst 31436 31352 31413 31443 31447
* 1 183
= 31432 31449
refl 31431
law 31451
subst 31450 128 17 1986 31452
subst 31433 31434 31413 31448 31453
+ 5286 127
+ 64 31455
+ 1 31456
= 1 31432
* 17191 2299
* 28532 3496
= 31460 1
+ 1 64
+ 31462 31455
+ 5 5285
+ 31464 1
+ 5 5706
= 31465 31466
spec 22 64 6031
spec 31467 31455 31468
* 1 2299
* 127 2299
+ 31470 31471
* 5 3496
* 142 3496
+ 31473 31474
= 31475 1
+ 31462 31471
+ 31464 31474
= 31478 31465
= 31474 1
+ 127 5286
spec 3223 5286 3224
+ 2240 163
+ 2242 161
= 31484 1
+ 127 163
+ 142 161
= 31487 143
refl 31486
law 31489
subst 31488 163 5286 5396 31490
= 31484 7987
refl 31483
law 31493
subst 31492 2240 127 2248 31494
subst 31485 31486 31481 31491 31495
spec 2260 5 2266
subst 31480 31483 31481 31496 31497
subst 31480 31481 31455 31482 31498
refl 31477
law 31500
subst 31479 31471 31455 31499 31501
+ 1 31474
= 31475 31503
= 31473 1
+ 52 64
+ 2495 5285
+ 1 5285
= 31507 31508
refl 31506
law 31510
subst 31509 52 1 3844 31511
spec 7279 5 7280
subst 31505 31506 31462 31512 31513
refl 31472
law 31515
subst 31504 31470 31462 31514 31516
subst 31476 31477 31463 31502 31517
* 28532 1
+ 59 558
= 31519 31520
spec 79 127 6018
spec 31521 2299 31522
subst 31461 31472 31463 31518 31523
subst 31461 31463 31457 31469 31524
* 17191 6
* 28532 183
= 31527 31519
refl 31526
law 31529
subst 31528 6 2299 27251 31530
spec 3223 1 3224
subst 31450 128 17191 31532 31452
subst 31433 31526 31459 31531 31533
subst 31433 31459 31457 31525 31534
subst 31458 31431 31457 31535 31452
+ 31455 31462
+ 1329 142
+ 31538 31464
= 31539 1
+ 64 127
+ 1 31541
+ 5286 31542
+ 5285 142
+ 5 31544
+ 1329 31545
= 31546 1
+ 5286 31541
+ 1 31548
+ 1329 31544
+ 5 31550
= 31551 8
+ 1329 5706
+ 5285 5314
= 31553 31554
spec 5330 64 5331
spec 31555 127 31556
refl 31549
law 31558
subst 31552 31548 31456 31557 31559
+ 5 5314
= 5343 31561
spec 5330 1 5331
spec 31562 31541 31563
subst 31547 31549 31457 31560 31564
+ 127 31462
+ 5286 31566
+ 142 31464
+ 1329 31568
= 31569 5314
= 31568 1
+ 127 64
+ 1 31572
+ 142 5285
+ 5 31574
= 31575 8
spec 3223 64 3224
refl 31573
law 31578
subst 31576 31572 31541 31577 31579
spec 3204 1 3205
spec 6923 64 31581
subst 31571 31573 31542 31580 31582
refl 31567
law 31584
subst 31570 31566 31542 31583 31585
+ 31538 1
= 31587 8707
spec 10522 127 10523
spec 31588 31462 31589
subst 31540 31567 31543 31586 31590
subst 31540 31543 31457 31565 31591
+ 31455 26886
+ 31538 31401
= 31594 31587
= 31401 1
= 31401 59
subst 31597 6 2299 27251 31406
subst 31596 31470 31462 31514 31598
refl 31593
law 31600
subst 31595 26886 31462 31599 31601
= 31429 31415
= 31428 1
= 31428 558
subst 31605 6 2299 27251 31446
subst 31604 31471 31455 31499 31606
refl 31412
law 31608
subst 31603 31352 31455 31607 31609
subst 31430 31593 31537 31602 31610
subst 31430 31537 31457 31592 31611
subst 31430 31457 31431 31536 31612
subst 31430 31431 31413 31454 31613
mp 31414 31427 31614
mp 31385 31411 31615
mp 31362 1986 31616
intro 31617
gen 31618
mp 131 1986 31619
intro 31620
dne 31621
intro 31622
intro 31623
gen 31624
gen 31625
gen 31626
mp 242 31384 31627
intro 31628
+ 5 208
= 31630 0
= 208 0
imp 31631 31632
imp 232 31633
all 31634
= 3850 0
imp 31636 24474
ind 232
mp 31637 31638 24489
= 9 0
nz 8
law 31641
s 18
= 31643 1
+ 17 6
= 1 31645
addS 5 1
law 31647
refl 31630
law 31649
subst 31646 31630 9 31648 31650
subst 31644 31630 0 1986 31651
mp 31640 31642 31652
intro 31653
dne 31654
intro 31655
intro 31656
gen 31657
mp 31635 31639 31658
gen 31659
mp 234 31629 31660
intro 31661
spec 25698 1 25699
spec 18778 5 31663
imp 1206 18776
imp 136 31665
spec 225 5 1986
spec 31666 1 31667
mp 123 31668 1986
mp 202 31669 1986
mp 201 31664 31670
mp 219 31671 1986
mp 26134 26135 31672
intro 31673
dne 31674
intro 31675
intro 31676
gen 31677
gen 31678
mp 230 31662 31679
intro 31680
mp 207 30025 1986
spec 942 1 1986
+ 939 5
= 31684 1
= 31684 143
+ 51 17191
+ 127 208
+ 142 6
= 1 31689
= 31689 1
+ 142 2299
= 31692 1
+ 51 2700
= 31694 275
refl 8018
law 31696
subst 31695 128 17191 31532 31697
spec 10980 1 10981
subst 31693 8018 31687 31698 31699
= 31689 143
refl 31688
law 31702
subst 31701 208 275 26250 31703
subst 31691 8017 31687 31700 31704
subst 31690 31688 31687 31705 31703
+ 8015 1
+ 17121 5
= 31708 1
+ 17121 1
= 31710 10979
spec 2408 127 2409
spec 31711 1 31712
subst 31709 8018 31687 31698 31713
= 31684 13
refl 980
law 31716
subst 31715 412 8015 26553 31717
subst 31685 31707 31687 31714 31718
subst 31685 31687 31688 31706 31719
subst 31686 208 5 29726 31720
subst 31685 150 17 11936 31721
mp 18769 31683 31722
intro 31723
mp 944 1986 31724
intro 31725
gen 31726
mp 211 31682 31727
intro 31728
dne 31729
mp 18772 1986 31730
intro 31731
= 127 128
subst 31733 0 1 6433 28850
subst 4356 25 5 1986 31734
mp 37 1986 31735
intro 31736
dne 31737
mp 18772 1986 31738
intro 31739
mp 207 31732 31740
intro 31741
dne 31742
mp 18772 1986 31743
intro 31744
gen 31745
mp 122 1986 31746
intro 31747
dne 31748
intro 31749
intro 31750
gen 31751
gen 31752
mp 226 31681 31753
intro 31754
= 8 183
imp 31756 89
all 31757
imp 31758 89
imp 869 31759
all 31760
imp 221 31761
all 31762
imp 112 89
imp 31764 491
all 31765
ind 221
mp 112 1986 18784
intro 31768
dne 31769
intro 31770
gen 31771
mp 31766 31767 31772
= 8 939
imp 31774 89
all 31775
imp 31776 89
spec 190 1 1986
spec 189 17 31778
spec 25864 1 1986
imp 18885 23841
spec 190 17 1986
spec 31781 1 31782
mp 136 31783 1986
subst 23817 208 5 29726 31784
mp 18772 1986 31785
intro 31786
mp 7329 31780 31787
mp 6394 31779 31788
subst 31777 208 5 29726 31789
mp 22920 1986 31790
intro 31791
gen 31792
mp 211 31682 31793
intro 31794
dne 31795
mp 31759 1986 31796
intro 31797
spec 112 6 1986
subst 26754 0 1 6433 31799
mp 31759 1986 31800
intro 31801
mp 207 31798 31802
intro 31803
dne 31804
intro 31805
gen 31806
intro 31807
gen 31808
mp 31763 31773 31809
mp 222 31755 31810
intro 31811
imp 31632 89
= 6 208
imp 31814 89
all 31815
imp 31816 89
imp 31813 31817
imp 213 31818
all 31819
imp 24474 89
= 0 208
imp 31822 89
all 31823
imp 31824 89
imp 31821 31825
ind 213
mp 24474 1986 18996
intro 31828
dne 31829
intro 31830
mp 31826 31827 31831
= 208 208
spec 31815 1 1986
refl 208
law 31835
mp 31833 31834 31836
intro 31837
intro 31838
intro 31839
gen 31840
mp 31820 31832 31841
mp 214 31812 31842
intro 31843
mp 201 31664 1986
spec 125 1 1986
spec 124 5 31846
subst 1011 5 1 1986 6413
mp 807 31847 31848
mp 219 31845 31849
mp 26134 26135 31850
intro 31851
intro 31852
gen 31853
gen 31854
mp 205 31844 31855
intro 31856
nz 1
law 31858
= 31630 20341
+ 1 6
= 31861 3850
= 6 0
imp 31862 31863
+ 1 183
= 31865 13
= 183 5
imp 31866 31867
all 31868
spec 46 208 1986
spec 31869 0 31870
spec 31864 5 31871
= 31645 1
+ 183 5
= 31874 1
subst 31875 5 20341 28942 1986
+ 51 13
= 1 31874
+ 3496 5
= 31879 1
+ 51 18
= 31881 275
refl 2406
law 31883
subst 31882 8 13 6037 31884
+ 3496 1
= 31886 10963
spec 2408 5 2409
spec 31887 1 31888
subst 31880 2406 31877 31885 31889
= 31874 13
refl 7
law 31892
subst 31891 6 2299 27251 31893
subst 31875 2405 31877 31890 31894
subst 31878 7 31877 31895 31893
+ 17 2299
= 31897 1
spec 10964 1 10969
subst 31898 2406 31877 31885 31899
= 31645 25
subst 31901 208 275 26250 31650
subst 31873 30415 31877 31900 31902
subst 31873 31877 7 31896 31903
subst 31873 7 20341 31876 31904
mp 31860 31872 31905
mp 31632 31859 31906
mp 89 1986 31907
intro 31908
gen 31909
mp 194 1986 31910
intro 31911
dne 31912
intro 31913
gen 31914
mp 197 31857 31915
intro 31916
spec 23871 1 1986
= 17811 208
subst 1011 5 25 28823 6413
= 17811 1
+ 51 42
s 25
= 1 17812
= 17812 1
+ 42 51
+ 622 51
= 31927 1
+ 1 3496
spec 30416 17 30418
+ 1 27178
+ 5 8022
= 31932 8
spec 28201 51 28202
refl 31931
law 31935
subst 31933 27178 3496 31934 31936
= 28623 10965
spec 22 17 6031
spec 31938 51 31939
subst 31928 31931 31929 31937 31940
subst 31928 31929 31922 31930 31941
s 42
= 1 31927
+ 42 0
s 31945
+ 622 0
s 31947
= 31948 208
add0 42
law 31950
refl 31946
law 31952
subst 31949 31945 42 31951 31953
addS 42 0
law 31955
subst 31928 31946 31943 31954 31956
refl 31926
law 31958
subst 31944 31926 31943 31957 31959
= 17812 208
refl 31923
law 31962
subst 31961 25 42 28203 31963
subst 31925 31943 31926 31960 31964
subst 31925 31926 31922 31942 31965
subst 31924 31923 31922 31966 31963
+ 8015 5
= 31968 1
+ 51 150
= 31970 275
refl 10963
law 31972
subst 31971 25 42 28203 31973
= 31707 8018
spec 2408 17 2409
spec 31975 1 31976
subst 31969 10963 31922 31974 31977
= 17811 13
= 412 1
= 1 8022
= 8022 1
= 26540 208
refl 27240
law 31984
subst 31983 3621 17 28849 31985
addS 17 0
law 31987
subst 31982 27240 183 31986 31988
refl 27178
law 31990
subst 31981 27178 183 31989 31991
subst 31980 27178 3496 31934 31992
refl 184
law 31994
subst 31979 183 3496 31993 31995
subst 31921 31886 31922 31978 31996
subst 31921 31922 31923 31967 31997
subst 31919 25 5 31920 31998
mp 185 31918 31999
intro 32000
mp 23873 1986 32001
intro 32002
gen 32003
mp 122 1986 32004
intro 32005
dne 32006
intro 32007
gen 32008
gen 32009
mp 191 31917 32010
intro 32011
spec 145 1 1986
+ 128 5
= 32014 18
= 3257 128
= 2700 127
imp 32016 32017
= 28746 8
= 4930 5
imp 32019 32020
all 32021
spec 40 128 1986
spec 32022 17 32023
spec 32018 5 32024
+ 2700 17
= 32026 1
+ 1 622
+ 148 5
= 1 32029
= 32029 1
+ 528 5
= 32032 1
+ 5 17191
spec 10967 1 10968
spec 32 127 32035
+ 17 2700
= 32037 25
refl 10965
law 32039
subst 32038 128 17191 31532 32040
spec 11864 1 11865
subst 32033 10965 32034 32041 32042
subst 32033 32034 32028 32036 32043
= 32029 13
refl 174
law 32046
subst 32045 150 622 11007 32047
subst 32031 28623 32028 32044 32048
subst 32030 174 32028 32049 32047
+ 17191 5
+ 28532 17
= 32052 1
+ 1 150
+ 5 148
= 32055 8
refl 32054
law 32057
subst 32056 150 622 11007 32058
+ 28532 1
= 32060 6922
spec 22 127 6031
spec 32061 5 32062
subst 32053 32054 32028 32059 32063
= 32026 42
refl 32014
law 32066
subst 32065 128 17191 31532 32067
subst 32027 32051 32028 32064 32068
subst 32027 32028 174 32050 32069
subst 32027 174 18 1986 32070
mp 32015 32025 32071
mp 129 32013 32072
intro 32073
mp 147 1986 32074
intro 32075
gen 32076
mp 177 1986 32077
intro 32078
dne 32079
intro 32080
gen 32081
gen 32082
gen 32083
mp 182 32012 32084
intro 32085
= 26455 161
imp 32087 89
all 32088
imp 32089 89
= 26467 1419
imp 32091 89
all 32092
imp 32093 89
+ 5286 558
+ 1419 32095
= 32096 161
spec 32092 32095 1986
+ 1329 64
+ 12780 32099
= 32100 263
= 1 6515
refl 2893
law 32103
subst 32102 2893 142 1986 32104
subst 4216 142 2893 32105 16748
* 6515 5
+ 1329 32107
+ 12780 32108
* 6515 1
= 32109 32110
= 1 2700
refl 128
law 32113
subst 32112 128 17 1986 32114
subst 450 17 128 32115 6266
= 32109 1
+ 5286 5325
+ 4636 32118
+ 64 32119
* 2893 128
* 6515 2700
= 1 32122
= 32122 1
* 28539 17191
+ 17 688
* 32126 28532
= 32127 1
+ 64 5286
+ 4636 5325
+ 32129 32130
+ 5285 1329
+ 6917 12414
+ 32132 32133
= 32134 1
+ 5286 32130
+ 64 32136
+ 1329 32133
+ 5285 32138
= 32139 5706
+ 1329 6918
+ 6917 5314
= 32141 32142
spec 5330 4636 5331
spec 32143 5325 32144
refl 32137
law 32146
subst 32140 32136 32119 32145 32147
+ 32132 1
= 32149 31554
spec 5857 5286 5858
spec 32150 32130 32151
subst 32135 32137 32120 32148 32152
* 5 17191
* 529 17191
+ 32154 32155
* 17 28532
* 688 28532
+ 32157 32158
= 32159 1
+ 32129 32155
+ 32132 32158
= 32162 32149
= 32158 1
+ 533 1419
+ 689 12780
= 32166 1
+ 4636 1419
+ 6917 12780
= 32169 6918
refl 32168
law 32171
subst 32170 1419 5325 12786 32172
= 32166 12790
refl 32165
law 32175
subst 32174 533 4636 6933 32176
subst 32167 32168 32130 32173 32177
spec 4495 1 4496
spec 4588 127 32179
subst 32164 32165 32130 32178 32180
refl 32161
law 32182
subst 32163 32155 32130 32181 32183
+ 1 32158
= 32159 32185
= 32157 1
+ 59 5286
+ 69 1329
= 32189 5315
refl 32188
law 32191
subst 32190 59 64 5581 32192
spec 72 127 5970
subst 32187 32188 32129 32193 32194
refl 32156
law 32196
subst 32186 32154 32129 32195 32197
subst 32160 32161 32131 32184 32198
* 32126 1
+ 70 691
= 32200 32201
spec 2539 529 2540
spec 32202 17191 32203
subst 32128 32156 32131 32199 32204
subst 32128 32131 32120 32153 32205
* 28539 128
* 32126 2700
= 32208 32200
refl 32207
law 32210
subst 32209 128 17191 31532 32211
* 1 2700
= 32122 32213
spec 12842 5 12843
refl 32121
law 32216
subst 32214 2893 28539 32215 32217
subst 32124 32207 32125 32212 32218
subst 32124 32125 32120 32206 32219
subst 32123 32121 32120 32220 32217
+ 4636 5286
+ 64 32222
+ 5325 32223
+ 6917 1329
+ 5285 32225
+ 12414 32226
= 32227 1
+ 5325 32222
+ 64 32229
+ 12414 32225
+ 5285 32231
= 32232 5706
= 32231 1
+ 5325 5286
+ 4636 32235
+ 12414 1329
+ 6917 32237
= 32238 6918
spec 20977 5286 20978
refl 32236
law 32241
subst 32239 32235 32118 32240 32242
+ 12414 6918
+ 6917 12543
= 32244 32245
spec 12976 4636 12977
spec 32246 5286 32247
subst 32234 32236 32119 32243 32248
refl 32230
law 32250
subst 32233 32229 32119 32249 32251
+ 12414 5706
+ 5285 12543
= 32253 32254
spec 12976 64 12977
spec 32255 32222 32256
subst 32228 32230 32120 32252 32257
+ 5286 2969
+ 5325 32259
+ 12414 32108
= 32261 12543
= 32108 1
+ 64 4636
+ 5286 32264
+ 5285 6917
+ 1329 32266
= 32267 1
+ 5286 4636
+ 64 32269
+ 1329 6917
+ 5285 32271
= 32272 5706
spec 5316 4636 5317
refl 32270
law 32275
subst 32273 32269 32222 32274 32276
spec 31555 4636 31556
subst 32268 32270 32223 32277 32278
= 32108 5314
= 32107 1
* 28539 1
* 32126 5
= 32283 1
+ 59 533
+ 69 689
= 32286 1
+ 64 533
+ 5285 689
= 32289 5706
refl 32288
law 32291
subst 32290 533 4636 6933 32292
= 32286 6964
refl 32285
law 32295
subst 32294 59 64 5581 32296
subst 32287 32288 32264 32293 32297
spec 32202 1 32203
subst 32284 32285 32264 32298 32299
= 32107 64
refl 2969
law 32302
subst 32301 2893 28539 32215 32303
subst 32281 32282 32264 32300 32304
refl 32259
law 32306
subst 32280 2969 32264 32305 32307
subst 32263 32265 32223 32279 32308
refl 32260
law 32310
subst 32262 32259 32223 32309 32311
+ 1 32108
= 32109 32313
+ 1419 32259
refl 32315
law 32316
subst 32314 1419 5325 12786 32317
subst 32117 32260 32224 32312 32318
subst 32117 32224 32120 32258 32319
subst 32117 32120 32121 32221 32320
subst 32111 128 17 32116 32321
subst 32101 2893 142 32106 32322
mp 32097 32098 32323
intro 32324
mp 32094 1986 32325
intro 32326
gen 32327
mp 131 1986 32328
intro 32329
dne 32330
mp 32090 1986 32331
intro 32332
gen 32333
mp 146 1986 32334
intro 32335
dne 32336
intro 32337
intro 32338
gen 32339
gen 32340
gen 32341
gen 32342
mp 173 32086 32343
intro 32344
+ 709 1
= 32346 148
imp 32347 89
all 32348
imp 32349 89
+ 13308 1
= 32351 709
imp 32352 89
all 32353
imp 32354 89
+ 709 8
= 32356 148
spec 32353 8 1986
+ 13308 18
= 32359 17191
= 32359 28754
= 32359 1
+ 5 6977
+ 1 32363
+ 2893 128
+ 6515 2700
= 1 32366
= 32366 1
+ 28539 17191
+ 32126 28532
= 32370 1
+ 1 6977
+ 5 32372
spec 32 6977 32035
+ 529 17191
+ 5 32375
+ 688 28532
+ 17 32377
= 32378 25
= 32377 1
+ 1 709
+ 5 13308
= 32382 8
refl 32381
law 32384
subst 32383 709 6977 15824 32385
spec 13542 1 13543
spec 12831 127 32387
subst 32380 32381 32372 32386 32388
refl 32376
law 32390
subst 32379 32375 32372 32389 32391
+ 32126 1
+ 17 4475
= 32393 32394
spec 2482 529 2483
spec 32395 17191 32396
subst 32371 32376 32373 32392 32397
subst 32371 32373 32364 32374 32398
+ 28539 128
+ 32126 2700
= 32401 32393
refl 32400
law 32403
subst 32402 128 17191 31532 32404
+ 1 2700
= 32366 32406
refl 32365
law 32408
subst 32407 2893 28539 32215 32409
subst 32368 32400 32369 32405 32410
subst 32368 32369 32364 32399 32411
subst 32367 32365 32364 32412 32409
+ 6977 13
+ 16662 6028
= 32415 1
+ 1 28539
+ 127 32417
+ 5 32126
+ 142 32419
= 32420 1
+ 127 28539
+ 1 32422
+ 142 32126
+ 5 32424
= 32425 8
spec 8775 529 8776
refl 32423
law 32428
subst 32426 32422 32363 32427 32429
spec 6923 28539 31581
subst 32421 32423 32364 32430 32431
+ 529 13
+ 127 32433
+ 688 6028
+ 142 32435
= 32436 143
= 32435 1
+ 1 2893
+ 5 6515
= 32440 8
refl 32439
law 32442
subst 32441 2893 28539 32215 32443
spec 12831 5 32387
subst 32438 32439 32417 32444 32445
refl 32434
law 32447
subst 32437 32433 32417 32446 32448
spec 16676 13 16677
subst 32416 32434 32418 32449 32450
subst 32416 32418 32364 32432 32451
+ 6977 8
+ 16662 18
= 32454 16675
refl 32453
law 32456
subst 32455 8 13 6037 32457
+ 1 18
= 32359 32459
refl 32356
law 32461
subst 32460 709 6977 15824 32462
subst 32362 32453 32414 32458 32463
subst 32362 32414 32364 32452 32464
subst 32362 32364 32365 32413 32465
subst 32361 128 17 32116 32466
subst 32360 2893 142 32106 32467
mp 32357 32358 32468
intro 32469
mp 32355 1986 32470
intro 32471
gen 32472
mp 131 1986 32473
intro 32474
dne 32475
mp 32350 1986 32476
intro 32477
gen 32478
mp 146 1986 32479
intro 32480
dne 32481
intro 32482
intro 32483
gen 32484
gen 32485
gen 32486
gen 32487
mp 160 32345 32488
intro 32489
= 3258 17
spec 23859 8 1986
+ 529 18
= 32493 1
= 32493 13
= 1 4930
refl 2700
law 32497
subst 32496 2700 127 1986 32498
subst 4967 127 2700 32499 17322
+ 1 28532
+ 4930 5
= 1 32502
= 32502 1
+ 27685 5
= 32505 1
+ 5 3222
spec 32 142 32035
+ 17 2893
= 32509 25
spec 6995 1 6996
refl 6922
law 32512
subst 32510 143 3222 32511 32513
+ 17 2844
= 28643 32515
spec 2482 142 2483
spec 32516 1 32517
subst 32506 6922 32507 32514 32518
subst 32506 32507 32501 32508 32519
= 32502 13
spec 6995 5 6996
refl 3257
law 32523
subst 32521 2700 28532 32522 32524
subst 32504 32060 32501 32520 32525
subst 32503 3257 32501 32526 32524
+ 142 13
+ 529 6028
= 32529 1
+ 5 4930
= 32531 8
refl 32406
law 32533
subst 32532 2700 28532 32522 32534
spec 12832 1 12833
spec 3203 5 32536
subst 32530 32406 32501 32535 32537
= 32493 2844
refl 3258
law 32540
subst 32539 8 13 6037 32541
subst 32494 32528 32501 32538 32542
subst 32494 32501 3257 32527 32543
subst 32495 2700 127 32500 32544
subst 32494 128 17 32116 32545
mp 32491 32492 32546
intro 32547
mp 23861 1986 32548
intro 32549
gen 32550
mp 131 1986 32551
intro 32552
dne 32553
mp 27191 1986 32554
intro 32555
gen 32556
mp 131 1986 32557
intro 32558
dne 32559
intro 32560
intro 32561
gen 32562
gen 32563
gen 32564
mp 141 32490 32565
intro 32566
= 20341 1
spec 121 0 1986
= 3621 1
subst 32570 5 1 1986 20343
mp 32568 32569 32571
intro 32572
intro 32573
gen 32574
gen 32575
mp 126 32567 32576
intro 32577
= 8034 208
spec 115 51 1986
= 1 6
subst 32581 208 275 26250 31836
subst 26230 275 208 32582 26227
mp 32579 32580 32583
intro 32584
gen 32585
mp 118 32578 32586
intro 32587
spec 110 1 1986
mp 3 32589 3842
intro 32590
gen 32591
mp 113 32588 32592
intro 32593
= 3850 1
spec 105 0 1986
mp 32595 32596 3852
intro 32597
gen 32598
mp 108 32594 32599
intro 32600
= 3833 0
spec 100 0 1986
mp 32602 32603 3855
intro 32604
gen 32605
mp 103 32601 32606
intro 32607
spec 95 1 1986
mp 56 32609 7244
intro 32610
gen 32611
mp 98 32608 32612
intro 32613
spec 90 51 1986
mp 53 32615 3844
intro 32616
gen 32617
mp 93 32614 32618
intro 32619
* 69 208
* 17 236
= 32621 32622
imp 84 32623
all 32624
* 59 0
* 5 3833
= 32626 32627
ind 84
* 69 0
= 32630 1
= 21934 70
= 1 3825
refl 3833
law 32634
subst 32633 3833 0 3855 32635
refl 3825
law 32637
subst 32632 0 3833 32636 32638
= 1 21934
subst 32640 3825 0 22291 32638
subst 347 3825 32627 32639 32641
mul0 59
law 32643
subst 32631 0 32627 32642 32644
mp 32628 32629 32645
* 1137 6
= 32647 1
+ 82 69
* 1137 5
+ 32650 1137
= 32651 1
+ 83 69
* 127 69
+ 32654 1137
= 32655 1
+ 59 5
* 17 32657
+ 69 17
* 127 32659
= 32660 456
= 1 31434
mulS 5 1
law 32663
refl 236
law 32665
subst 32662 236 32657 32664 32666
refl 32658
law 32668
subst 32661 32657 236 32667 32669
= 1 32660
* 127 435
+ 32654 456
= 32672 32673
spec 2772 59 2773
spec 32674 5 32675
subst 32671 32658 32653 32676 32669
subst 32656 32658 32622 32670 32677
+ 1 1137
= 32651 32679
refl 32649
law 32681
subst 32680 82 83 1986 32682
subst 32652 32653 32622 32678 32683
mulS 69 1
law 32685
subst 32648 32649 32622 32684 32686
intro 32687
gen 32688
mp 32625 32646 32689
gen 32690
gen 32691
mp 87 32620 32692
intro 32693
* 588 5
= 32695 1
* 1 18
* 5 588
= 32698 1
+ 265 64
= 5308 1
+ 70 64
+ 163 5285
= 32703 23322
spec 66 1 1986
spec 65 5 32705
refl 32702
law 32707
subst 32704 64 59 32706 32708
= 5308 31508
spec 65 17 32705
refl 32700
law 32712
subst 32710 265 70 32711 32713
subst 32701 32702 77 32709 32714
* 5 128
+ 5286 59
= 32716 32717
spec 73 17 5999
spec 32718 5 32719
subst 32699 32700 77 32715 32720
* 588 1
* 1 588
= 32722 32723
spec 66 18 1986
spec 32724 1 32725
subst 32696 32697 77 32721 32726
gen 32727
gen 32728
gen 32729
mp 81 32694 32730
intro 32731
* 17 31630
+ 69 235
= 32733 32734
imp 72 32735
all 32736
* 5 3850
+ 59 3825
= 32738 32739
ind 72
* 17 20341
= 32742 1
+ 59 0
+ 69 0
= 32745 435
refl 32744
law 32747
subst 32746 0 3825 32641 32748
= 1 32745
add0 59
law 32751
subst 32750 32744 59 32752 32748
subst 12320 32744 32739 32749 32753
= 32742 70
refl 32738
law 32756
subst 32755 3850 1 3852 32757
subst 32743 59 32739 32754 32758
mp 32740 32741 32759
* 127 31645
= 32761 1
* 17 9
* 127 31643
= 32764 1
+ 68 17
* 127 18
+ 32767 127
= 32768 1
+ 71 17
+ 1137 163
+ 32771 127
= 32772 1
+ 70 17
+ 69 32774
+ 163 127
+ 1137 32776
= 32777 1138
mulS 17 1
law 32779
subst 31353 235 32774 32780 31355
refl 32775
law 32782
subst 32778 32774 235 32781 32783
+ 32771 1
+ 1137 23322
= 32785 32786
+ 23614 1
+ 1189 8
= 32788 32789
all 32790
spec 23 69 1986
spec 32791 70 32792
spec 32787 17 32793
subst 32773 32775 32734 32784 32794
= 32768 17191
refl 32766
law 32797
subst 32796 68 71 1986 32798
subst 32769 32770 32734 32795 32799
mulS 17 8
law 32801
subst 32765 32766 32734 32800 32802
= 32761 456
refl 32733
law 32805
subst 32804 31630 9 31648 32806
subst 32762 32763 32734 32803 32807
intro 32808
gen 32809
mp 32737 32760 32810
gen 32811
gen 32812
mp 75 32732 32813
intro 32814
* 208 5
= 236 32816
imp 65 32817
all 32818
= 3833 48
ind 65
subst 27130 48 0 20347 27132
subst 22284 0 48 32822 3855
mp 32820 32821 32823
= 31434 1
= 32659 1
+ 64 5
* 6 17
= 1 32828
spec 62 1 1986
spec 61 5 32830
refl 32816
law 32832
subst 32829 32816 32827 32831 32833
= 32659 42
refl 32657
law 32836
subst 32835 59 64 1986 32837
subst 32826 32827 32816 32834 32838
subst 32825 32657 32816 32839 32664
intro 32840
gen 32841
mp 32819 32824 32842
gen 32843
mp 67 32815 32844
intro 32845
* 6 208
+ 236 208
= 32847 32848
imp 61 32849
all 32850
+ 3833 0
= 29852 32852
ind 61
= 29856 1
+ 3825 0
= 1 32856
add0 3833
law 32858
refl 32852
law 32860
subst 32857 32852 3833 32859 32861
subst 347 3833 32852 32862 32636
subst 32855 0 32852 32863 29860
mp 32853 32854 32864
* 183 6
= 32866 1
+ 23886 183
= 32868 1
+ 60 6
+ 69 5
+ 32871 183
= 32872 1
+ 60 5
s 32874
+ 32871 17
s 32876
= 32877 1
+ 32657 1
s 32879
+ 32659 5
s 32881
= 32882 1
+ 32657 208
+ 32659 6
= 32885 31861
refl 32884
law 32887
subst 32886 32657 236 32667 32888
= 1 32885
addS 32657 1
law 32891
subst 32890 32884 32880 32892 32888
subst 32883 32884 32848 32889 32893
= 32877 208
+ 32871 1
+ 435 5
= 32896 32897
+ 23557 1
+ 1138 5
= 32899 32900
all 32901
spec 29 59 1986
spec 32902 1 32903
spec 32898 5 32904
refl 32875
law 32906
subst 32895 32874 32879 32905 32907
subst 32878 32880 32848 32894 32908
addS 60 5
law 32910
subst 32873 32875 32848 32909 32911
= 32868 31865
subst 32913 58 60 1986 29979
subst 32869 32870 32848 32912 32914
mulS 6 1
law 32916
subst 32867 29977 32848 32915 32917
intro 32918
gen 32919
mp 32851 32865 32920
gen 32921
mp 63 32846 32922
intro 32923
* 51 208
= 32925 208
imp 56 32926
all 32927
* 51 0
= 32929 0
ind 56
mul0 51
law 32932
mp 32930 32931 32933
* 51 6
= 32935 1
+ 55 51
+ 1446 51
= 32938 1
+ 55 0
s 32940
+ 1446 0
s 32942
= 32943 1
subst 26243 55 1 1986 26245
= 32943 208
add0 55
law 32947
refl 32941
law 32949
subst 32946 32940 55 32948 32950
subst 32944 26216 208 32945 32951
addS 55 0
law 32953
subst 32939 32941 208 32952 32954
mulS 51 1
law 32956
subst 32936 32937 208 32955 32957
intro 32958
gen 32959
mp 32928 32934 32960
mp 57 32924 32961
intro 32962
= 2495 1
+ 3833 1
+ 3825 5
= 32966 1
= 32966 13
refl 32965
law 32969
subst 32968 3833 0 3855 32970
subst 32967 2 1 3842 32971
mulS 1 0
law 32973
subst 32964 32965 1 32972 32974
gen 32975
mp 54 32963 32976
intro 32977
* 0 208
= 32979 0
imp 49 32980
all 32981
= 246 0
ind 49
mp 32983 32984 18084
* 0 6
= 32986 1
+ 48 0
+ 1449 0
= 32989 1
add0 48
law 32991
subst 32990 48 0 1986 32992
mulS 0 1
law 32994
subst 32987 32988 0 32993 32995
intro 32996
gen 32997
mp 32982 32985 32998
mp 50 32978 32999
intro 33000
= 128 25
imp 33002 31362
= 143 8
imp 33004 23633
all 33005
spec 40 17 1986
spec 33006 5 33007
spec 33003 1 33008
= 622 1
spec 14 5 26226
subst 33010 13 8 33011 1986
subst 28830 42 8 33012 28203
mp 36 33009 33013
intro 33014
gen 33015
gen 33016
gen 33017
mp 47 33001 33018
intro 33019
+ 17 208
= 33021 31630
imp 33022 37
imp 38 33023
all 33024
= 20341 3850
imp 33026 119
ind 38
subst 32570 3850 1 3852 1986
subst 1205 20341 1 33029 28942
intro 33030
mp 33027 33028 33031
= 31923 9
inj 25 8
law 33034
+ 127 6
= 33036 1
subst 33037 31630 9 31648 1986
= 1 33036
addS 17 1
law 33040
refl 33021
law 33042
subst 33039 33021 31923 33041 33043
subst 31925 33021 9 33038 33044
mp 33033 33035 33045
mp 36 1986 33046
intro 33047
intro 33048
gen 33049
mp 33025 33032 33050
gen 33051
gen 33052
mp 41 33020 33053
intro 33054
+ 127 18
= 33056 1
+ 588 5
= 33058 1
+ 17 128
= 605 33060
spec 2482 17 2483
spec 33061 1 33062
= 33058 13
refl 19
law 33065
subst 33064 18 6028 28609 33066
subst 33059 6029 31 33063 33067
= 1 33058
+ 588 1
+ 127 25
= 33070 33071
spec 3260 5 3261
spec 33072 1 33073
subst 33069 19 20 33074 33066
subst 33057 19 31 33068 33075
gen 33076
gen 33077
gen 33078
mp 35 33055 33079
intro 33080
+ 17 13
+ 150 17
= 1 33083
spec 3260 1 3261
spec 2481 5 33085
refl 26
law 33087
subst 33084 26 33082 33086 33088
= 33056 128
refl 20
law 33091
subst 33090 8 13 6037 33092
subst 33057 33082 26 33089 33093
subst 33059 20 26 33094 33074
gen 33095
gen 33096
gen 33097
mp 30 33081 33098
intro 33099
+ 18 208
+ 17 31630
= 33101 33102
imp 21 33103
all 33104
+ 8 0
+ 5 3850
= 33106 33107
ind 21
+ 18 0
= 33110 1
= 18 25
= 1 20341
refl 3850
law 33114
subst 33113 3850 1 3852 33115
subst 33112 1 3850 33116 5814
add0 8
law 33118
subst 33111 8 33107 33117 33119
mp 33108 33109 33120
+ 588 6
= 33122 1
s 19
s 33058
= 33125 1
s 20
s 33056
= 33128 1
+ 17 9
+ 127 31643
= 33131 128
refl 33130
law 33133
subst 33132 9 31630 31651 33134
= 1 33131
addS 17 8
law 33137
subst 33136 33130 33127 33138 33134
subst 33129 33130 33102 33135 33139
= 33125 208
refl 33124
law 33142
subst 33141 19 20 1986 33143
subst 33126 33127 33102 33140 33144
addS 18 1
law 33146
subst 33123 33124 33102 33145 33147
intro 33148
gen 33149
mp 33105 33121 33150
gen 33151
gen 33152
mp 24 33100 33153
intro 33154
+ 208 5
= 31630 33156
imp 14 33157
all 33158
= 3850 2
ind 14
= 1 29296
refl 2
law 33163
subst 33162 2 1 3842 33164
subst 32568 1 2 33165 3852
mp 33160 33161 33166
s 13
+ 6 17
= 1 33169
spec 11 1 1986
spec 10 5 33171
refl 33156
law 33173
subst 33170 33156 33168 33172 33174
= 31643 208
refl 9
law 33177
subst 33176 8 13 1986 33178
subst 31644 33168 33156 33175 33179
subst 31873 9 33156 33180 31648
intro 33181
gen 33182
mp 33159 33167 33183
gen 33184
mp 16 33155 33185
intro 33186
+ 6 208
s 31630
= 33188 33189
imp 10 33190
all 33191
+ 208 0
= 33193 26231
ind 10
+ 6 0
= 33196 1
subst 31814 1 3850 33116 31836
add0 208
law 33199
subst 33197 208 26231 33198 33200
mp 33194 33195 33201
+ 183 6
= 33203 1
s 7
s 31874
= 33206 1
s 9
s 31643
= 33209 208
refl 33208
law 33211
subst 33210 9 31630 31651 33212
= 33206 208
refl 33205
law 33215
subst 33214 7 9 1986 33216
subst 33207 33208 33189 33213 33217
addS 6 1
law 33219
subst 33204 33205 33189 33218 33220
intro 33221
gen 33222
mp 33192 33202 33223
gen 33224
mp 12 33187 33225
intro 33226
+ 0 208
= 33228 208
imp 3 33229
all 33230
= 26980 0
ind 3
mp 33232 33233 26982
+ 0 6
= 33235 1
s 2
s 29296
= 33238 208
refl 33237
law 33240
subst 33239 2 1 1986 33241
addS 0 1
law 33243
subst 33236 33237 208 33242 33244
intro 33245
gen 33246
mp 33231 33234 33247
mp 4 33227 33248"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((((0 * 0) + (0 * 0)) = (0 * 0)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) → ((((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → (((n0 = 0) → ((n1 = 0) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → False)) → False) → False)) → False) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((n0 * n0) * n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = (n3 * n3)) → ((n1 = (n4 * n4)) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2) → False)) → False) → False)) → False)) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) → (((((n1 + (n4 * n4)) = (n3 * n3)) → ((((n2 = ((n3 * n3) + (n4 * n4))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((((n3 = 0) → ((n4 = (Nat.succ 0)) → False)) → False) → False) → (((n3 = (Nat.succ 0)) → ((n4 = 0) → False)) → False))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n0 * n1))) = ((n0 + n1) * (n0 + n1))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 * n1)) * ((Nat.succ (Nat.succ 0)) * (n0 * n1))) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((n0 * n0) * (n1 * n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 * n1)) → (n0 = n1)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n1 * n1) + n2) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n3 = n4) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) = n2) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n1)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n2 + n3) = (Nat.succ 0)) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) = ((n0 * n0) + (n1 * n1))) → False)) → False) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n3 = n4) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = (((Nat.succ (Nat.succ 0)) * n0) * n1)) → False)) → False) → (n5 = (Nat.succ 0))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((n3 + n4) = (Nat.succ 0)) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = ((n0 * n0) + (n1 * n1))) → False)) → False) → (n5 = (Nat.succ 0))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 * n1) + n2) = (n0 * n0)) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) = ((n0 * n0) + (n1 * n1))) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) = n2) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (n5 = (Nat.succ 0))))) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((n1 * n1) + n2) = (n0 * n0)) → ((((Nat.succ (Nat.succ 0)) * n3) = n2) → ((((Nat.succ (Nat.succ 0)) * n4) = ((n0 * n0) + (n1 * n1))) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → False)) → False)))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((0 * 0) + (0 * 0)) = (0 * 0)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((n1 * n1) + (n0 * n0)) = (n2 * n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n3 = 0) → False) → (((((n3 * n0) * (n3 * n0)) + ((n3 * n1) * (n3 * n1))) = ((n3 * n2) * (n3 * n2))) → (((n0 * n0) + (n1 * n1)) = (n2 * n2)))))))) ∧ ((∀ n0 : Nat, (((n0 * n0) = 0) → (n0 = 0))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * n0) + (n1 * n1)) = (0 * 0)) → ((n0 = 0) ∧ (n1 = 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((n2 = 0) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = 0) → False) → (n0 = (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + 0) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = (0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) = n0))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)) = ((Nat.succ (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))) → False)) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 * n2) = n1)) → (∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((n0 * n0) * n2) = (n1 * n1))) → (∃ n2 : Nat, ((n0 * n2) = n1))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((∃ n4 : Nat, ((n3 * n4) = n0)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (∃ n5 : Nat, ((n4 * n5) = n3))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((n0 * n1) = (n2 * n2)) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = (n3 * n3)) ∧ (n1 = (n4 * n4)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n0) + ((Nat.succ (Nat.succ 0)) * n2)) = (n1 + ((Nat.succ (Nat.succ 0)) * n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n2))))) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 * n0) + (n1 * n1)) = (n2 * n2)) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (0 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + 0) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n0 = ((Nat.succ (Nat.succ 0)) * (n3 * n4))) ∧ (((n1 + (n4 * n4)) = (n3 * n3)) ∧ ((n2 = ((n3 * n3) + (n4 * n4))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (n1 * n1)) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n2))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → ((((n3 = 0) ∧ (n4 = (Nat.succ 0))) → False) → ((n3 = (Nat.succ 0)) ∧ (n4 = 0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → (((n2 = 0) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * (n0 * n1))) = ((n0 + n1) * (n0 + n1))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * (n0 * n1)) * ((Nat.succ (Nat.succ 0)) * (n0 * n1))) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((n0 * n0) * (n1 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 * n1)) → (n0 = n1)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((n1 * n1) + n2) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → (((n3 = n4) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) * n5) = n2)) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n2) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n1))))) → (((n2 + n3) = (Nat.succ 0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) * n4) = ((n0 * n0) + (n1 * n1)))) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → (((n3 = n4) → False) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = (((Nat.succ (Nat.succ 0)) * n0) * n1))) → (n5 = (Nat.succ 0))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → ((((n1 * n1) + n2) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n1))))) → (((n3 + n4) = (Nat.succ 0)) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n2)) → ((∃ n6 : Nat, ((n5 * n6) = ((n0 * n0) + (n1 * n1)))) → (n5 = (Nat.succ 0))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 * n1) + n2) = (n0 * n0)) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)) = n1))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) * n3) = ((n0 * n0) + (n1 * n1)))) ∧ (∃ n3 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) = n2))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (n5 = (Nat.succ 0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → ((Nat.succ 0) = n1)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + (Nat.succ 0)) = n1))))) → ((((n1 * n1) + n2) = (n0 * n0)) → ((((Nat.succ (Nat.succ 0)) * n3) = n2) → ((((Nat.succ (Nat.succ 0)) * n4) = ((n0 * n0) + (n1 * n1))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) * n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))) :=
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
