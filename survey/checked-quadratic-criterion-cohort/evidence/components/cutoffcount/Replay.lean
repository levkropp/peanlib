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
v n5
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n6
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n2
* 27 27
v n7
* 29 11
+ 28 30
v n8
* 29 3
+ 32 33
= 31 34
imp 35 7
all 36
imp 37 7
imp 38 7
all 39
imp 40 7
imp 41 7
all 42
imp 43 7
imp 44 7
* 13 11
+ 29 46
* 13 3
+ 0 48
= 47 49
imp 50 7
all 51
imp 52 7
imp 53 7
all 54
imp 55 7
imp 56 7
+ 1 3
v n4
= 58 59
imp 60 7
all 61
imp 62 7
s 59
+ 64 3
= 65 5
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
v n3
= 58 73
imp 74 7
all 75
imp 76 7
s 73
+ 78 3
= 79 5
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
* 5 59
+ 87 46
+ 29 48
= 88 89
imp 90 7
all 91
imp 92 7
imp 93 7
all 94
imp 95 7
imp 96 7
imp 86 97
imp 98 7
imp 99 7
imp 72 100
imp 101 7
imp 102 7
imp 57 103
imp 104 7
imp 105 7
imp 45 106
imp 107 7
imp 108 7
imp 26 109
imp 110 7
= 79 59
imp 112 7
all 113
imp 114 7
* 1 11
s 116
= 58 117
imp 118 7
all 119
imp 120 7
* 3 117
+ 122 0
= 27 123
imp 124 7
all 125
imp 126 7
imp 127 7
imp 121 128
imp 129 7
s 29
* 131 11
s 132
= 65 133
imp 134 7
all 135
imp 136 7
* 3 133
+ 138 59
= 27 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 137 144
imp 145 7
s 11
+ 147 3
= 148 32
imp 149 7
all 150
imp 151 7
s 27
+ 153 3
* 78 59
s 155
= 154 156
imp 157 7
all 158
imp 159 7
* 3 156
+ 161 27
= 5 162
imp 163 7
all 164
imp 165 7
imp 166 7
imp 160 167
imp 168 7
v n11
= 4 170
imp 171 7
all 172
imp 173 7
v n12
= 12 175
imp 176 7
all 177
imp 178 7
= 3 170
imp 19 180
imp 179 181
all 182
imp 183 7
imp 174 184
imp 185 7
v n13
* 187 11
+ 28 188
v n14
* 187 3
+ 190 191
= 189 192
imp 193 7
all 194
imp 195 7
imp 196 7
all 197
imp 198 7
imp 199 7
all 200
imp 201 7
imp 202 7
* 175 11
+ 187 204
* 175 3
+ 0 206
= 205 207
imp 208 7
all 209
imp 210 7
imp 211 7
all 212
imp 213 7
imp 214 7
= 65 170
imp 216 7
all 217
imp 218 7
imp 219 7
imp 63 220
imp 221 7
= 58 11
imp 223 7
all 224
imp 225 7
= 148 170
imp 227 7
all 228
imp 229 7
imp 230 7
imp 226 231
imp 232 7
* 5 27
+ 234 204
+ 187 206
= 235 236
imp 237 7
all 238
imp 239 7
imp 240 7
all 241
imp 242 7
imp 243 7
imp 233 244
imp 245 7
imp 246 7
imp 222 247
imp 248 7
imp 249 7
imp 215 250
imp 251 7
imp 252 7
imp 203 253
imp 254 7
imp 255 7
imp 186 256
imp 257 7
v n10
= 65 259
imp 260 7
all 261
imp 262 7
= 148 259
imp 264 7
all 265
imp 266 7
imp 267 7
imp 263 268
imp 269 7
imp 270 7
imp 258 271
imp 272 7
imp 273 7
all 274
imp 275 7
imp 276 18
imp 276 7
= 3 0
imp 278 279
imp 280 7
imp 277 281
imp 282 7
+ 27 11
s 284
+ 285 3
s 78
* 287 59
s 288
= 286 289
imp 290 7
all 291
imp 292 7
* 3 289
+ 294 284
= 5 295
imp 296 7
all 297
imp 298 7
imp 299 7
imp 293 300
imp 301 7
imp 302 7
imp 283 303
imp 304 7
imp 305 7
imp 169 306
imp 307 7
imp 308 7
all 309
imp 310 7
imp 311 7
all 312
imp 313 7
imp 152 314
all 315
imp 316 7
imp 146 317
imp 318 7
imp 319 7
imp 130 320
imp 321 7
imp 322 7
all 323
imp 324 7
imp 325 7
all 326
imp 327 7
= 79 133
imp 329 7
all 330
imp 331 7
+ 138 73
= 27 333
imp 334 7
all 335
imp 336 7
imp 337 7
imp 332 338
imp 339 7
s 259
= 65 341
imp 342 7
all 343
imp 344 7
= 148 341
imp 346 7
all 347
imp 348 7
imp 349 7
imp 345 350
imp 351 7
imp 352 7
imp 258 353
imp 354 7
imp 355 7
all 356
imp 357 7
imp 358 18
imp 358 7
imp 360 279
imp 361 7
imp 359 362
imp 363 7
imp 364 303
imp 365 7
imp 366 7
imp 169 367
imp 368 7
imp 369 7
all 370
imp 371 7
imp 372 7
all 373
imp 374 7
imp 152 375
all 376
imp 377 7
imp 340 378
imp 379 7
imp 380 7
imp 130 381
imp 382 7
imp 383 7
all 384
imp 385 7
imp 386 7
all 387
imp 388 7
+ 11 2
= 3 390
imp 389 391
imp 328 392
imp 69 393
imp 115 394
imp 111 395
imp 26 396
all 397
all 398
all 399
all 400
all 401
all 402"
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
* 51 5
s 252
= 246 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 0
= 17 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
= 7 0
imp 267 89
all 268
imp 269 89
s 127
* 271 142
s 272
= 184 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 17
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
= 17 278
= 1 51
imp 288 289
imp 288 89
imp 291 206
imp 292 89
imp 290 293
imp 294 89
s 18
+ 296 1
s 271
* 298 142
s 299
= 297 300
imp 301 89
all 302
imp 303 89
* 1 300
+ 305 18
= 278 306
imp 307 89
all 308
imp 309 89
imp 310 89
imp 304 311
imp 312 89
imp 313 89
imp 295 314
imp 315 89
imp 316 89
imp 287 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
imp 270 325
all 326
imp 327 89
imp 266 328
imp 329 89
imp 330 89
imp 266 331
imp 332 89
imp 333 89
all 334
imp 335 89
imp 336 89
all 337
imp 338 89
all 339
= 246 17
imp 341 89
all 342
imp 343 89
= 246 5
imp 345 89
all 346
imp 347 89
= 246 69
imp 349 89
all 350
imp 351 89
imp 348 352
imp 344 353
all 354
all 355
* 127 1
= 357 17
imp 358 89
all 359
imp 360 89
= 357 69
imp 362 89
all 363
imp 364 89
imp 361 365
all 366
all 367
all 368
imp 188 123
all 370
all 371
= 25 69
imp 373 89
all 374
imp 375 89
imp 348 376
all 377
all 378
= 8 127
imp 380 89
all 381
imp 382 89
= 59 17
imp 384 89
all 385
imp 386 89
imp 383 387
imp 348 388
all 389
imp 136 89
imp 390 391
imp 392 89
imp 393 89
imp 348 394
imp 395 89
imp 396 89
all 397
imp 398 89
all 399
all 400
= 7 271
imp 402 89
all 403
imp 404 89
* 271 1
+ 406 5
= 407 17
imp 408 89
all 409
imp 410 89
imp 411 89
imp 405 412
imp 413 89
imp 414 89
all 415
imp 416 89
all 417
all 418
* 183 127
s 420
= 7 421
imp 422 89
all 423
imp 424 89
* 421 1
+ 426 5
= 427 142
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
* 1 421
+ 435 5
= 142 436
imp 437 89
all 438
imp 439 89
imp 440 89
imp 425 441
imp 442 89
imp 434 443
all 444
all 445
all 446
all 447
imp 443 89
all 449
imp 450 89
all 451
all 452
all 453
imp 348 212
all 455
* 5 5
* 5 457
s 458
= 58 459
imp 460 89
all 461
imp 462 89
imp 348 463
all 464
* 127 17
* 466 59
* 163 70
= 467 468
all 469
all 470
all 471
all 472
= 246 142
imp 474 89
all 475
imp 476 89
= 8 142
imp 478 89
all 479
imp 480 89
= 59 278
imp 482 89
all 483
imp 484 89
imp 481 485
imp 348 486
all 487
= 25 127
imp 489 89
all 490
imp 491 89
= 7 17
imp 493 89
all 494
imp 495 89
* 183 278
s 497
* 498 5
* 271 278
s 500
* 501 1
s 502
= 499 503
imp 504 89
all 505
imp 506 89
imp 507 89
all 508
imp 509 89
imp 496 510
imp 492 511
imp 488 512
imp 477 513
all 514
all 515
all 516
all 517
s 70
* 5 519
+ 520 1
* 17 521
s 522
s 69
* 524 519
= 523 525
all 526
all 527
all 528
= 59 127
imp 530 89
all 531
imp 532 89
imp 219 533
imp 348 534
all 535
= 7 127
imp 537 89
all 538
imp 539 89
* 6 142
s 541
* 542 1
* 273 17
s 544
= 543 545
imp 546 89
all 547
imp 548 89
imp 540 549
all 550
imp 551 89
all 552
imp 553 89
imp 536 554
imp 344 555
all 556
all 557
s 406
+ 466 5
* 559 560
+ 17 561
* 1 560
+ 563 17
* 564 271
+ 565 5
= 562 566
all 567
all 568
all 569
all 570
* 273 1
= 572 5
imp 573 89
all 574
imp 575 89
+ 278 5
= 577 280
imp 578 89
all 579
imp 580 89
imp 581 89
imp 277 582
imp 583 89
imp 576 584
imp 287 585
all 586
all 587
all 588
all 589
all 590
= 246 127
imp 592 89
all 593
imp 594 89
= 59 142
imp 596 89
all 597
imp 598 89
imp 383 599
imp 348 600
all 601
= 5 280
imp 603 89
all 604
imp 605 89
imp 606 89
imp 277 607
imp 608 89
= 184 278
imp 610 89
all 611
imp 612 89
v n6
* 183 614
s 615
= 7 616
imp 617 89
all 618
imp 619 89
v n7
* 1 616
+ 622 5
= 621 623
imp 624 89
all 625
imp 626 89
imp 627 89
imp 620 628
imp 629 89
= 127 623
imp 631 89
all 632
imp 633 89
imp 634 89
imp 620 635
imp 636 89
imp 630 637
imp 613 638
all 639
all 640
imp 641 89
imp 609 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 383 647
imp 602 648
imp 595 649
all 650
all 651
all 652
all 653
imp 443 481
all 655
all 656
all 657
all 658
imp 215 496
all 660
all 661
s 142
+ 663 1
s 278
= 664 665
imp 666 89
all 667
imp 668 89
* 663 5
+ 670 127
= 671 278
* 663 1
+ 673 17
= 674 278
imp 675 219
imp 672 676
imp 669 677
all 678
all 679
all 680
all 681
all 682
all 683
= 184 271
imp 685 89
all 686
imp 687 89
+ 406 17
= 689 142
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
= 407 142
imp 697 89
all 698
imp 699 89
imp 700 89
imp 405 701
imp 702 89
imp 703 119
imp 696 704
all 705
all 706
all 707
all 708
imp 443 434
all 710
all 711
all 712
all 713
= 7 273
imp 715 89
all 716
imp 717 89
+ 279 5
= 278 719
imp 720 89
all 721
imp 722 89
imp 723 89
imp 718 724
imp 725 89
imp 726 119
imp 287 727
all 728
all 729
all 730
all 731
all 732
= 143 5
imp 734 89
all 735
imp 736 89
* 183 142
s 738
= 7 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 5
= 127 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
imp 630 752
imp 613 753
all 754
all 755
imp 756 89
all 757
imp 758 89
imp 737 759
imp 390 760
imp 348 761
all 762
all 763
all 764
all 765
+ 271 1
s 670
= 767 768
imp 769 89
all 770
imp 771 89
* 1 768
+ 773 127
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 772 779
imp 780 89
= 184 614
imp 782 89
all 783
imp 784 89
* 183 621
s 786
= 7 787
imp 788 89
all 789
imp 790 89
v n8
* 1 787
+ 793 5
= 792 794
imp 795 89
all 796
imp 797 89
imp 798 89
imp 791 799
imp 800 89
imp 801 443
imp 785 802
all 803
all 804
imp 805 89
imp 781 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
all 814
all 815
all 816
all 817
* 665 5
s 819
= 664 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 142
= 17 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
= 7 614
imp 834 89
all 835
imp 836 89
= 17 792
imp 838 289
imp 838 89
imp 840 206
imp 841 89
imp 839 842
imp 843 89
imp 844 314
imp 845 89
imp 846 89
imp 287 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
imp 837 855
all 856
imp 857 89
imp 833 858
imp 859 89
imp 860 89
imp 266 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
= 17 127
imp 870 289
imp 870 89
imp 872 206
imp 873 89
imp 871 874
imp 875 89
+ 142 127
s 877
+ 878 1
s 665
* 880 5
s 881
= 879 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 877
= 17 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
s 614
= 7 896
imp 897 89
all 898
imp 899 89
imp 900 855
all 901
imp 902 89
imp 895 903
imp 904 89
imp 905 89
imp 266 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 876 914
imp 869 915
all 916
all 917
all 918
all 919
= 7 278
imp 921 89
all 922
imp 923 89
= 17 621
imp 925 289
imp 925 89
imp 927 206
imp 928 89
imp 926 929
imp 930 89
imp 931 314
imp 932 89
imp 933 89
imp 287 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 924 942
all 943
imp 944 89
imp 781 945
imp 946 89
imp 947 89
imp 266 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
all 959
all 960
= 767 253
imp 962 89
all 963
imp 964 89
+ 258 127
= 17 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 965 971
imp 972 89
s 51
+ 974 1
v n9
= 975 976
imp 977 89
all 978
imp 979 89
v n10
= 59 981
imp 982 89
all 983
imp 984 89
imp 289 89
= 1 976
imp 986 987
imp 985 988
all 989
imp 990 89
imp 980 991
imp 992 89
* 17 17
v n11
* 995 5
+ 994 996
v n12
* 995 1
+ 998 999
= 997 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
* 981 5
+ 995 1012
* 981 1
+ 0 1014
= 1013 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
= 664 976
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 477 1028
imp 1029 89
= 7 976
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 348 1035
imp 1036 89
* 278 17
+ 1038 1012
+ 995 1014
= 1039 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1037 1048
imp 1049 89
imp 1050 89
imp 1030 1051
imp 1052 89
imp 1053 89
imp 1023 1054
imp 1055 89
imp 1056 89
imp 1011 1057
imp 1058 89
imp 1059 89
imp 993 1060
imp 1061 89
= 664 792
imp 1063 89
all 1064
imp 1065 89
= 7 792
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1066 1071
imp 1072 89
imp 1073 89
imp 1062 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 289
imp 1079 89
imp 1081 206
imp 1082 89
imp 1080 1083
imp 1084 89
imp 1085 314
imp 1086 89
imp 1087 89
imp 287 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 270 1096
all 1097
imp 1098 89
imp 973 1099
imp 1100 89
imp 1101 89
imp 266 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 206
all 1111
all 1112
all 1113
all 1114
= 17 614
imp 1116 289
imp 1116 89
imp 1118 206
imp 1119 89
imp 1117 1120
imp 1121 89
imp 1122 314
imp 1123 89
imp 1124 89
imp 287 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 270 1133
all 1134
imp 1135 89
imp 973 1136
imp 1137 89
imp 1138 89
imp 266 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 206
all 1148
all 1149
s 663
* 1151 5
s 1152
= 767 1153
imp 1154 89
all 1155
imp 1156 89
* 1 1153
+ 1158 127
= 17 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1157 1164
imp 1165 89
= 7 665
imp 1167 89
all 1168
imp 1169 89
= 975 981
imp 1171 89
all 1172
imp 1173 89
= 59 995
imp 1175 89
all 1176
imp 1177 89
= 1 981
imp 986 1179
imp 1178 1180
all 1181
imp 1182 89
imp 1174 1183
imp 1184 89
* 998 5
+ 994 1186
v n13
* 998 1
+ 1188 1189
= 1187 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
+ 998 996
+ 0 999
= 1202 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
= 664 981
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 477 1216
imp 1217 89
= 7 981
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 348 1223
imp 1224 89
+ 1038 996
= 1226 1000
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1225 1234
imp 1235 89
imp 1236 89
imp 1218 1237
imp 1238 89
imp 1239 89
imp 1211 1240
imp 1241 89
imp 1242 89
imp 1201 1243
imp 1244 89
imp 1245 89
imp 1185 1246
imp 1247 89
imp 1027 1035
imp 1249 89
imp 1250 89
imp 1248 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 289
imp 1256 89
imp 1258 206
imp 1259 89
imp 1257 1260
imp 1261 89
imp 1262 314
imp 1263 89
imp 1264 89
imp 287 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1170 1273
all 1274
imp 1275 89
imp 1166 1276
imp 1277 89
imp 1278 89
imp 266 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
* 896 5
s 1288
= 664 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 142
= 17 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
= 7 621
imp 1303 89
all 1304
imp 1305 89
= 975 998
imp 1307 89
all 1308
imp 1309 89
= 59 1188
imp 1311 89
all 1312
imp 1313 89
= 1 998
imp 986 1315
imp 1314 1316
all 1317
imp 1318 89
imp 1310 1319
imp 1320 89
v n14
* 1322 5
+ 994 1323
v n15
* 1322 1
+ 1325 1326
= 1324 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
* 1188 5
+ 1322 1339
* 1188 1
+ 0 1341
= 1340 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
= 664 998
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 477 1355
imp 1356 89
= 7 998
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 348 1362
imp 1363 89
+ 1038 1339
+ 1322 1341
= 1365 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1373 89
imp 1364 1374
imp 1375 89
imp 1376 89
imp 1357 1377
imp 1378 89
imp 1379 89
imp 1350 1380
imp 1381 89
imp 1382 89
imp 1338 1383
imp 1384 89
imp 1385 89
imp 1321 1386
imp 1387 89
= 664 995
imp 1389 89
all 1390
imp 1391 89
= 7 995
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
imp 1392 1397
imp 1398 89
imp 1399 89
imp 1388 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 289
imp 1405 89
imp 1407 206
imp 1408 89
imp 1406 1409
imp 1410 89
imp 1411 314
imp 1412 89
imp 1413 89
imp 287 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1306 1422
all 1423
imp 1424 89
imp 1302 1425
imp 1426 89
imp 1427 89
imp 266 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
= 975 621
imp 1437 89
all 1438
imp 1439 89
= 59 792
imp 1441 89
all 1442
imp 1443 89
= 1 621
imp 986 1445
imp 1444 1446
all 1447
imp 1448 89
imp 1440 1449
imp 1450 89
* 976 5
+ 994 1452
* 976 1
+ 981 1454
= 1453 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
* 792 5
+ 976 1467
* 792 1
+ 0 1469
= 1468 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
= 246 278
imp 1479 89
all 1480
imp 1481 89
+ 665 1
= 1483 621
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 1306 89
imp 348 1491
imp 1492 89
* 614 17
+ 1494 1467
+ 976 1469
= 1495 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 89
imp 1493 1504
imp 1505 89
imp 1506 89
imp 1490 1507
imp 1508 89
imp 1509 89
imp 1478 1510
imp 1511 89
imp 1512 89
imp 1466 1513
imp 1514 89
imp 1515 89
imp 1451 1516
imp 1517 89
= 1483 614
imp 1519 89
all 1520
imp 1521 89
imp 837 89
imp 1522 1523
imp 1524 89
imp 1525 89
imp 1518 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 289
imp 1531 89
imp 1533 206
imp 1534 89
imp 1532 1535
imp 1536 89
= 17 8
imp 1538 89
imp 1537 1539
imp 1540 89
imp 1541 89
imp 1436 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1287 1550
all 1551
all 1552
all 1553
all 1554
all 1555
imp 1170 942
all 1557
imp 1558 89
imp 1166 1559
imp 1560 89
imp 1561 89
imp 266 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
= 17 976
imp 1571 289
imp 1571 89
imp 1573 206
imp 1574 89
imp 1572 1575
imp 1576 89
imp 1577 314
imp 1578 89
imp 1579 89
imp 287 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1306 1588
all 1589
imp 1590 89
imp 1302 1591
imp 1592 89
imp 1593 89
imp 266 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
= 127 142
imp 1603 289
imp 1603 89
imp 1605 206
imp 1606 89
imp 1604 1607
imp 1608 89
imp 1609 1539
imp 1610 89
imp 1611 89
imp 1602 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1570 1620
all 1621
all 1622
all 1623
= 70 5
imp 1625 89
all 1626
imp 1627 89
imp 207 123
imp 1628 1629
all 1630
all 1631
imp 231 89
all 1633
imp 1634 89
imp 1635 206
all 1636
= 357 18
imp 1638 89
all 1639
imp 1640 89
= 357 5
imp 1642 89
all 1643
imp 1644 89
imp 1641 1645
imp 361 1646
all 1647
all 1648
all 1649
imp 1641 361
imp 1645 1651
all 1652
all 1653
all 1654
+ 17 163
+ 0 357
= 1656 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 1628
all 1665
all 1666
+ 17 142
* 278 5
+ 1668 1669
+ 17 127
* 278 1
+ 1671 1672
= 1670 1673
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
+ 142 1669
+ 127 1672
= 1681 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1680 1689
all 1690
all 1691
all 1692
all 1693
* 142 5
+ 127 1695
* 142 1
+ 17 1697
= 1696 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
+ 17 1695
+ 127 1697
= 1706 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1705 1714
all 1715
all 1716
all 1717
imp 1689 1680
all 1719
all 1720
all 1721
all 1722
imp 1628 1664
all 1724
all 1725
+ 127 17
+ 1727 1697
= 1696 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 1645
imp 1645 1735
imp 1737 89
imp 1736 1738
imp 1739 89
all 1740
all 1741
all 1742
+ 1671 1
= 1744 5
imp 1745 89
all 1746
imp 1747 89
imp 201 1748
imp 1705 1749
all 1750
all 1751
all 1752
+ 5 127
= 184 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 123
imp 1705 1759
all 1760
all 1761
all 1762
= 184 127
imp 1764 89
all 1765
imp 1766 89
imp 540 119
imp 1767 1768
imp 1705 1769
all 1770
all 1771
all 1772
= 1697 5
imp 1774 89
all 1775
imp 1776 89
imp 1689 1777
imp 1777 1689
imp 1779 89
imp 1778 1780
imp 1781 89
imp 120 1782
all 1783
all 1784
all 1785
all 1786
* 127 278
* 614 5
+ 1788 1789
* 127 142
* 614 1
+ 1791 1792
= 1790 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 1792 163
imp 1801 89
all 1802
imp 1803 89
imp 1804 1628
all 1805
+ 278 69
+ 142 70
= 1807 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1806 1815
imp 1800 1816
all 1817
all 1818
all 1819
all 1820
all 1821
imp 387 387
imp 102 1823
all 1824
imp 1825 89
imp 92 1826
imp 1827 89
imp 1828 89
imp 102 1829
imp 1830 89
all 1831
+ 69 1
= 1833 127
imp 1834 89
imp 540 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 348 1843
all 1844
all 1845
= 17 0
= 1 127
imp 1847 1848
+ 357 5
= 1850 142
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 540 1855
imp 1856 89
imp 595 1857
imp 1858 89
imp 1849 1859
imp 1860 89
imp 1837 1861
all 1862
all 1863
all 1864
all 1865
= 5 0
= 1 17
imp 1867 1868
+ 70 5
= 1870 127
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 496 1875
imp 1876 89
imp 344 1877
imp 1878 89
imp 1869 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
all 1884
all 1885
imp 533 387
imp 599 1887
all 1888
imp 1889 89
imp 387 1890
imp 1891 89
imp 1892 89
imp 533 1893
imp 1894 89
imp 599 387
imp 533 1896
all 1897
imp 1898 89
imp 533 1899
imp 1900 89
imp 1901 89
imp 387 1902
imp 1903 89
imp 1895 1904
all 1905
all 1906
all 1907
+ 127 1669
+ 17 1672
= 1909 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 1681 1910
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1917 1924
imp 1689 1925
all 1926
all 1927
all 1928
all 1929
= 1697 127
imp 1931 89
all 1932
imp 1933 89
imp 1705 1917
imp 1934 1935
all 1936
all 1937
all 1938
all 1939
imp 485 387
imp 599 1941
all 1942
imp 1943 89
imp 599 1944
imp 1945 89
imp 1946 89
imp 533 1947
imp 1948 89
imp 533 1941
all 1950
imp 1951 89
imp 599 1952
imp 1953 89
imp 1954 89
imp 387 1955
imp 1956 89
imp 1949 1957
imp 1689 1958
all 1959
all 1960
all 1961
all 1962
imp 1847 1867
= 7 142
imp 1965 89
all 1966
imp 1967 89
+ 466 1
= 1969 142
imp 1970 89
imp 1968 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 595 1976
imp 1977 89
imp 1964 1978
imp 1979 89
imp 1837 1980
all 1981
all 1982
all 1983
all 1984
imp 1867 206
imp 344 1840
imp 1987 89
imp 1986 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
all 1993
all 1994
= 767 278
imp 1996 89
all 1997
imp 1998 89
* 142 127
+ 2000 17
= 2001 278
imp 2002 89
imp 1999 2003
imp 2004 89
+ 1695 1
= 2006 278
imp 2007 89
imp 924 2008
imp 2009 89
= 127 5
= 17 1
imp 2012 89
imp 2011 2013
imp 2014 89
imp 2010 2015
imp 2005 2016
all 2017
all 2018
all 2019
all 2020
all 2021
all 2022
imp 1861 1837
imp 1980 2024
imp 595 2025
all 2026
all 2027
all 2028
all 2029
imp 1861 1834
imp 1980 2031
all 2032
all 2033
all 2034
all 2035
+ 142 357
= 1656 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1881 2044
all 2045
all 2046
all 2047
= 127 0
= 5 17
imp 2049 2050
= 184 142
imp 2052 89
all 2053
imp 2054 89
+ 1697 17
= 2056 127
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 477 2063
imp 2064 89
imp 2051 2065
imp 2066 89
imp 485 1896
all 2068
imp 2069 89
imp 533 2070
imp 2071 89
imp 2072 89
imp 599 2073
imp 2074 89
imp 1957 2075
imp 2067 2076
all 2077
all 2078
all 2079
all 2080
imp 1895 89
all 2082
imp 2083 89
imp 492 2084
all 2085
all 2086
all 2087
all 2084
all 2089
imp 1628 1645
imp 361 2091
all 2092
all 2093
all 2094
* 466 1
= 2096 163
imp 2097 89
all 2098
imp 2099 89
imp 1628 2100
all 2101
all 2102
all 2103
imp 1847 89
imp 2100 1628
imp 2105 2106
all 2107
all 2108
all 2109
= 357 278
imp 2111 89
all 2112
imp 2113 89
= 357 142
imp 2115 89
all 2116
imp 2117 89
= 59 614
imp 2119 89
all 2120
imp 2121 89
imp 485 599
imp 2122 2123
all 2124
imp 2125 89
imp 2118 2126
imp 2127 89
imp 2128 89
imp 2114 2129
imp 2130 89
* 17 278
= 59 2132
imp 2133 89
all 2134
imp 2135 89
* 17 142
= 59 2137
imp 2138 89
all 2139
imp 2140 89
* 17 127
= 59 2142
imp 2143 89
all 2144
imp 2145 89
imp 2141 2146
imp 2136 2147
imp 2131 2148
all 2149
all 2150
all 2151
all 2152
all 2153
imp 119 1628
all 2155
all 2156
imp 387 289
imp 533 2158
all 2159
= 55 17
imp 2161 89
all 2162
imp 2163 89
= 59 51
imp 2165 89
all 2166
imp 2167 89
imp 387 2168
imp 533 2169
all 2170
imp 2171 89
imp 97 2172
imp 2173 89
imp 2174 89
imp 2164 2175
imp 2176 89
imp 2160 2177
all 2178
all 2179
imp 533 289
imp 387 2181
all 2182
= 59 466
imp 2184 89
all 2185
imp 2186 89
imp 2187 533
imp 533 2187
imp 2189 89
imp 2188 2190
imp 2191 89
imp 2183 2192
all 2193
all 2194
all 2195
imp 485 2158
all 2197
+ 2137 1669
+ 2142 1672
= 2199 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 1689
imp 2198 2208
all 2209
all 2210
all 2211
all 2212
imp 1867 89
= 975 5
imp 2215 89
all 2216
imp 2217 89
= 1 5
imp 986 2219
imp 387 2220
all 2221
imp 2222 89
imp 2218 2223
imp 2224 89
imp 2225 2183
imp 201 2226
imp 2214 2227
all 2228
all 2229
= 975 142
imp 2231 89
all 2232
imp 2233 89
= 1 142
imp 986 2235
imp 485 2236
all 2237
imp 2238 89
imp 2234 2239
imp 2240 89
+ 994 1789
+ 621 1792
= 2242 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
+ 614 1669
+ 0 1672
= 2255 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
= 767 142
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 595 2269
imp 2270 89
imp 2055 89
imp 344 2272
imp 2273 89
+ 2000 1669
+ 614 1672
= 2275 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2274 2284
imp 2285 89
imp 2286 89
imp 2271 2287
imp 2288 89
imp 2289 89
imp 2264 2290
imp 2291 89
imp 2292 89
imp 2254 2293
imp 2294 89
imp 2295 89
imp 2241 2296
imp 2297 89
imp 1968 89
imp 348 2299
imp 2300 89
+ 161 1669
= 2302 2276
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2301 2310
imp 2311 89
imp 2312 89
imp 2271 2313
imp 2314 89
imp 2315 89
imp 2264 2316
imp 2317 89
imp 2318 89
imp 2254 2319
imp 2320 89
imp 2321 89
imp 2241 2322
imp 2323 89
imp 2324 119
imp 2298 2325
all 2326
all 2327
all 2328
all 2329
all 2330
= 975 127
imp 2332 89
all 2333
imp 2334 89
imp 986 1848
imp 599 2336
all 2337
imp 2338 89
imp 2335 2339
imp 2340 89
+ 994 1669
= 2342 2276
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
+ 278 1695
+ 0 1697
= 2354 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 1767 89
imp 344 2364
imp 2365 89
imp 540 89
imp 348 2367
imp 2368 89
+ 466 1695
+ 278 1697
= 2370 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2369 2379
imp 2380 89
imp 2381 89
imp 2366 2382
imp 2383 89
imp 2384 89
imp 2363 2385
imp 2386 89
imp 2387 89
imp 2353 2388
imp 2389 89
imp 2390 89
imp 2341 2391
imp 2392 89
+ 2142 1695
= 2394 2371
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2366 2402
imp 2403 89
imp 2404 89
imp 2369 2405
imp 2406 89
imp 2407 89
imp 2363 2408
imp 2409 89
imp 2410 89
imp 2353 2411
imp 2412 89
imp 2413 89
imp 2341 2414
imp 2415 89
imp 2393 2416
all 2417
all 2418
all 2419
all 2420
imp 1868 89
imp 2219 89
= 975 278
imp 2424 89
all 2425
imp 2426 89
= 1 278
imp 986 2428
imp 2122 2429
all 2430
imp 2431 89
imp 2427 2432
imp 2433 89
* 621 5
+ 994 2435
* 621 1
+ 792 2437
= 2436 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
+ 621 1789
+ 0 1792
= 2450 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 613 89
imp 344 2460
imp 2461 89
imp 924 89
imp 348 2463
imp 2464 89
+ 466 1789
= 2466 2243
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2465 2474
imp 2475 89
imp 2476 89
imp 2462 2477
imp 2478 89
imp 2479 89
imp 2459 2480
imp 2481 89
imp 2482 89
imp 2449 2483
imp 2484 89
imp 2485 89
imp 2434 2486
imp 2487 89
= 184 663
imp 2489 89
all 2490
imp 2491 89
= 7 663
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2492 2497
imp 2498 89
imp 2499 89
imp 2488 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2055 2299
imp 2506 89
imp 2507 89
imp 2488 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2505 2513
imp 2423 2514
imp 2422 2515
imp 1767 2516
imp 2298 2517
imp 2241 2518
all 2519
all 2520
all 2521
all 2522
all 2523
+ 466 1669
= 2525 2276
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2301 2533
imp 2534 89
imp 2535 89
imp 2274 2536
imp 2537 89
imp 2538 89
imp 2264 2539
imp 2540 89
imp 2541 89
imp 2254 2542
imp 2543 89
imp 2544 89
imp 2241 2545
imp 2546 89
imp 1767 2367
imp 2548 89
imp 2549 89
imp 2547 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 405 89
imp 688 2556
imp 2557 89
imp 2558 89
imp 2547 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2555 2564
all 2565
all 2566
all 2567
all 2568
imp 2555 89
imp 496 2570
imp 2393 2571
all 2572
all 2573
all 2574
all 2575
= 767 127
imp 2577 89
all 2578
imp 2579 89
imp 2580 2367
imp 2581 89
imp 2582 89
imp 2324 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 496 2589
imp 2393 2590
all 2591
all 2592
all 2593
all 2594
= 975 792
imp 2596 89
all 2597
imp 2598 89
= 59 976
imp 2600 89
all 2601
imp 2602 89
= 1 792
imp 986 2604
imp 2603 2605
all 2606
imp 2607 89
imp 2599 2608
imp 2609 89
+ 994 1012
= 2611 1040
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
+ 981 1452
+ 0 1454
= 2623 2624
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
= 246 621
imp 2633 89
all 2634
imp 2635 89
s 621
+ 2637 1
= 2638 792
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
= 246 614
imp 2646 89
all 2647
imp 2648 89
+ 896 1
= 2650 792
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2649 2655
imp 2656 89
* 792 621
+ 2658 1452
= 2659 1455
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2657 2667
imp 2668 89
imp 2669 89
imp 2645 2670
imp 2671 89
imp 2672 89
imp 2632 2673
imp 2674 89
imp 2675 89
imp 2622 2676
imp 2677 89
imp 2678 89
imp 2610 2679
imp 2680 89
= 2650 621
imp 2682 89
all 2683
imp 2684 89
= 2650 976
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2649 2690
imp 2691 89
* 621 17
+ 2693 1012
= 2694 1040
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 1037 2702
imp 2703 89
imp 2704 89
imp 2692 2705
imp 2706 89
imp 2707 89
imp 1023 2708
imp 2709 89
imp 2710 89
imp 1011 2711
imp 2712 89
imp 2713 89
imp 993 2714
imp 2715 89
imp 2654 1071
imp 2717 89
imp 2718 89
imp 2716 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
= 127 51
imp 2724 2725
imp 2724 89
imp 2727 2049
imp 2728 89
imp 2726 2729
imp 2730 89
s 792
= 2650 2732
imp 2733 89
all 2734
imp 2735 89
= 7 2732
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2736 2741
imp 2742 89
imp 2743 89
imp 2716 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
= 17 51
imp 2749 2750
imp 2749 89
imp 2752 1847
imp 2753 89
imp 2751 2754
imp 2755 89
= 142 278
= 5 51
imp 2757 2758
imp 2757 89
imp 2760 1867
imp 2761 89
imp 2759 2762
imp 2763 89
= 142 614
imp 2765 289
imp 2765 89
imp 2767 206
imp 2768 89
imp 2766 2769
imp 2770 89
= 17 174
imp 2771 2772
imp 2764 2773
imp 2756 2774
imp 2731 2775
imp 2685 2776
imp 2681 2777
imp 2610 2778
all 2779
all 2780
all 2781
all 2782
all 2783
all 2784
all 2785
all 2786
all 2787
* 2637 5
s 2789
= 2650 2790
imp 2791 89
all 2792
imp 2793 89
* 1 2790
+ 2795 614
= 17 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2794 2801
imp 2802 89
= 975 1322
imp 2804 89
all 2805
imp 2806 89
= 59 1325
imp 2808 89
all 2809
imp 2810 89
= 1 1322
imp 986 2812
imp 2811 2813
all 2814
imp 2815 89
imp 2807 2816
imp 2817 89
v n16
* 2819 5
+ 994 2820
v n17
* 2819 1
+ 2822 2823
= 2821 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
* 1325 5
+ 2819 2836
* 1325 1
+ 0 2838
= 2837 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
= 664 1322
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 477 2852
imp 2853 89
= 7 1322
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 348 2859
imp 2860 89
+ 1038 2836
+ 2819 2838
= 2862 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2861 2871
imp 2872 89
imp 2873 89
imp 2854 2874
imp 2875 89
imp 2876 89
imp 2847 2877
imp 2878 89
imp 2879 89
imp 2835 2880
imp 2881 89
imp 2882 89
imp 2818 2883
imp 2884 89
= 664 1188
imp 2886 89
all 2887
imp 2888 89
= 7 1188
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2889 2894
imp 2895 89
imp 2896 89
imp 2885 2897
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 289
imp 2902 89
imp 2904 206
imp 2905 89
imp 2903 2906
imp 2907 89
imp 2908 314
imp 2909 89
imp 2910 89
imp 287 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 1070 2919
all 2920
imp 2921 89
imp 2803 2922
imp 2923 89
imp 2924 89
imp 266 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
= 1483 2790
imp 2934 89
all 2935
imp 2936 89
+ 2795 278
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2937 2943
imp 2944 89
s 1188
= 664 2946
imp 2947 89
all 2948
imp 2949 89
= 7 2946
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2950 2955
imp 2956 89
imp 2957 89
imp 2885 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 289
imp 2963 89
imp 2965 206
imp 2966 89
imp 2964 2967
imp 2968 89
imp 2969 314
imp 2970 89
imp 2971 89
imp 287 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 1070 2980
all 2981
imp 2982 89
imp 2945 2983
imp 2984 89
imp 2985 89
imp 266 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
= 664 2790
imp 2995 89
all 2996
imp 2997 89
+ 2795 142
= 17 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2998 3004
imp 3005 89
= 17 981
imp 3007 289
imp 3007 89
imp 3009 206
imp 3010 89
imp 3008 3011
imp 3012 89
imp 3013 314
imp 3014 89
imp 3015 89
imp 287 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 1070 3024
all 3025
imp 3026 89
imp 3006 3027
imp 3028 89
imp 3029 89
imp 266 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
= 767 2790
imp 3039 89
all 3040
imp 3041 89
+ 2795 127
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
= 17 995
imp 3051 289
imp 3051 89
imp 3053 206
imp 3054 89
imp 3052 3055
imp 3056 89
imp 3057 314
imp 3058 89
imp 3059 89
imp 287 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 1070 3068
all 3069
imp 3070 89
imp 3050 3071
imp 3072 89
imp 3073 89
imp 266 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 2772
imp 3038 3083
imp 2994 3084
imp 2933 3085
all 3086
all 3087
all 3088
all 3089
all 3090
imp 496 3091
imp 2393 3092
imp 2341 3093
all 3094
all 3095
all 3096
all 3097
= 767 17
imp 3099 89
all 3100
imp 3101 89
imp 3102 289
imp 3102 89
imp 3104 206
imp 3105 89
imp 3103 3106
imp 3107 89
imp 956 3108
all 3109
all 3110
all 3111
* 2732 5
s 3113
= 767 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 127
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
imp 1034 855
all 3128
imp 3129 89
imp 3127 3130
imp 3131 89
imp 3132 89
imp 266 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 924 1588
all 3144
imp 3145 89
imp 781 3146
imp 3147 89
imp 3148 89
imp 266 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
hyp
spec 960 17 3161
spec 3160 142 3162
+ 17 974
= 5 3164
s 976
* 3166 5
s 3167
= 767 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 127
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 1222 3024
all 3182
imp 3183 89
imp 3181 3184
imp 3185 89
imp 3186 89
imp 266 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 924 3068
all 3198
imp 3199 89
imp 781 3200
imp 3201 89
imp 3202 89
imp 266 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
spec 960 142 3161
spec 3214 278 3215
+ 127 974
= 17 3217
= 127 1
+ 143 5
+ 142 974
= 3220 3221
imp 1487 2758
imp 1488 1867
imp 3224 89
imp 3223 3225
= 664 3168
imp 3227 89
all 3228
imp 3229 89
+ 3173 142
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 1222 1588
all 3239
imp 3240 89
imp 3238 3241
imp 3242 89
imp 3243 89
imp 266 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
s 981
* 3253 5
s 3254
= 767 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 127
= 17 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
imp 1396 3024
all 3269
imp 3270 89
imp 3268 3271
imp 3272 89
imp 3273 89
imp 266 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 2654 289
imp 2655 206
imp 3284 89
imp 3283 3285
imp 3286 89
imp 3282 3287
= 2638 17
imp 3289 89
all 3290
imp 3291 89
imp 3292 289
imp 3292 89
imp 3294 206
imp 3295 89
imp 3293 3296
imp 3297 89
imp 3211 3298
all 3299
spec 3111 142 3161
spec 3300 614 3301
spec 3288 5 3302
mp 3252 3303 3161
mp 3223 3161 3161
intro 3305
intro 3306
mp 3226 3304 3307
intro 3308
dne 3309
+ 614 1
= 3311 621
imp 3312 89
all 3313
imp 3314 89
+ 621 1
= 3316 5
imp 3317 89
all 3318
imp 3319 89
= 2650 5
imp 3321 89
all 3322
imp 3323 89
imp 3320 3324
imp 2685 3325
= 2638 5
imp 3327 89
all 3328
imp 3329 89
imp 123 3330
imp 3292 3331
all 3332
spec 140 663 3161
spec 3333 278 3334
spec 3326 614 3335
mp 1522 3336 3161
= 3311 896
imp 3338 89
all 3339
imp 3340 89
= 3316 2637
imp 3342 89
all 3343
imp 3344 89
imp 3330 3320
imp 3345 3346
+ 792 1
= 3348 17
imp 3349 89
all 3350
imp 3351 89
= 3348 5
imp 3353 89
all 3354
imp 3355 89
imp 123 3356
imp 3352 3357
all 3358
spec 140 278 3161
spec 3359 665 3360
spec 3347 614 3361
spec 117 278 3161
mp 3341 3362 3363
mp 2685 3364 3161
mp 3315 3337 3365
mp 1487 3310 3366
refl 5
law 3368
subst 1868 5 51 3367 3369
+ 142 51
+ 3371 1
= 3372 3221
imp 2685 289
imp 2685 89
imp 3375 206
imp 3376 89
imp 3374 3377
imp 1396 3068
all 3379
imp 3380 89
imp 3268 3381
imp 3382 89
imp 3383 89
imp 266 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 2642 289
imp 2643 206
imp 3394 89
imp 3393 3395
imp 3396 89
imp 3392 3397
= 17 998
imp 3399 289
imp 3399 89
imp 3401 206
imp 3402 89
imp 3400 3403
imp 3404 89
imp 3405 314
imp 3406 89
imp 3407 89
imp 287 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 924 3416
all 3417
imp 3418 89
imp 781 3419
imp 3420 89
imp 3421 89
imp 266 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
+ 2732 1
= 3431 17
imp 3432 89
all 3433
imp 3434 89
imp 3435 289
imp 3435 89
imp 3437 206
imp 3438 89
imp 3436 3439
imp 3440 89
imp 3430 3441
all 3442
spec 3111 278 3161
spec 3443 614 3444
spec 3398 1 3445
mp 3195 3446 3161
mp 3374 3161 3161
intro 3448
intro 3449
mp 3378 3447 3450
intro 3451
dne 3452
mp 2685 3453 3161
refl 1
law 3455
subst 2219 1 51 3454 3456
+ 3371 51
= 3458 1
+ 51 127
+ 51 3460
= 1 3221
= 3221 1
+ 51 51
+ 127 3464
+ 142 3464
= 3466 1
+ 127 51
+ 51 3468
+ 51 3371
= 3470 246
+ 1 142
= 143 3472
spec 15 127 3161
spec 3473 51 3474
refl 3469
law 3476
subst 3471 3468 3460 3475 3477
+ 142 246
+ 51 143
= 3479 3480
+ 278 8
+ 278 1
+ 5 3483
= 3482 3484
all 3485
spec 34 127 3161
spec 3486 51 3487
spec 3481 51 3488
subst 3467 3469 3461 3478 3489
= 3221 143
= 1 3464
= 3464 1
+ 51 0
s 3494
= 3495 208
add0 51
law 3497
refl 3495
law 3499
subst 3496 3494 51 3498 3500
addS 51 0
law 3502
subst 3493 3495 974 3501 3503
refl 3464
law 3505
subst 3492 3464 974 3504 3506
refl 3217
law 3508
subst 3491 974 3464 3507 3509
subst 3463 3465 3461 3490 3510
subst 3462 3217 3461 3511 3509
+ 3460 51
+ 51 142
+ 3514 51
= 3515 1
+ 3514 1
= 3517 3480
+ 51 5
+ 3519 1
+ 51 8
= 3520 3521
all 3522
spec 23 51 3161
spec 3523 127 3524
spec 3518 51 3525
subst 3516 3469 3461 3478 3526
+ 1 51
= 3458 3528
+ 3468 51
refl 3530
law 3531
subst 3529 3468 3460 3475 3532
subst 3459 3513 3461 3527 3533
subst 3459 3461 3217 3512 3534
subst 3373 51 1 3457 3535
subst 3222 51 5 3370 3536
= 1483 3168
imp 3538 89
all 3539
imp 3540 89
+ 3173 278
= 17 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3541 3547
imp 3548 89
= 975 1188
imp 3550 89
all 3551
imp 3552 89
= 59 1322
imp 3554 89
all 3555
imp 3556 89
= 1 1188
imp 986 3558
imp 3557 3559
all 3560
imp 3561 89
imp 3553 3562
imp 3563 89
+ 994 2836
= 3565 2863
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
+ 1325 1323
+ 0 1326
= 3577 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 2889 89
imp 477 3587
imp 3588 89
imp 348 2894
imp 3590 89
+ 1038 1323
= 3592 1327
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3591 3600
imp 3601 89
imp 3602 89
imp 3589 3603
imp 3604 89
imp 3605 89
imp 3586 3606
imp 3607 89
imp 3608 89
imp 3576 3609
imp 3610 89
imp 3611 89
imp 3564 3612
imp 3613 89
s 998
= 664 3615
imp 3616 89
all 3617
imp 3618 89
= 7 3615
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3619 3624
imp 3625 89
imp 3626 89
imp 3614 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 289
imp 3632 89
imp 3634 206
imp 3635 89
imp 3633 3636
imp 3637 89
imp 3638 314
imp 3639 89
imp 3640 89
imp 287 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 1222 3649
all 3650
imp 3651 89
imp 3549 3652
imp 3653 89
imp 3654 89
imp 266 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
= 2650 3168
imp 3664 89
all 3665
imp 3666 89
+ 3173 614
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 1354 1362
imp 3676 89
imp 3677 89
imp 3614 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 289
imp 3683 89
imp 3685 206
imp 3686 89
imp 3684 3687
imp 3688 89
imp 3689 314
imp 3690 89
imp 3691 89
imp 287 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 1222 3700
all 3701
imp 3702 89
imp 3675 3703
imp 3704 89
imp 3705 89
imp 266 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
= 2638 3255
imp 3715 89
all 3716
imp 3717 89
+ 3260 621
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 1396 2919
all 3727
imp 3728 89
imp 3726 3729
imp 3730 89
imp 3731 89
imp 266 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
= 2650 3255
imp 3741 89
all 3742
imp 3743 89
+ 3260 614
= 17 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3744 3750
imp 3751 89
imp 1396 2980
all 3753
imp 3754 89
imp 3752 3755
imp 3756 89
imp 3757 89
imp 266 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
= 1483 3255
imp 3767 89
all 3768
imp 3769 89
+ 3260 278
= 17 3771
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
imp 3770 3776
imp 3777 89
imp 3778 3271
imp 3779 89
imp 3780 89
imp 266 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
= 127 149
imp 3392 3790
imp 3789 3791
imp 3766 3792
imp 3740 3793
s 995
* 3795 5
s 3796
= 3431 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 792
= 17 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
= 975 1325
imp 3811 89
all 3812
imp 3813 89
= 59 2819
imp 3815 89
all 3816
imp 3817 89
= 1 1325
imp 986 3819
imp 3818 3820
all 3821
imp 3822 89
imp 3814 3823
imp 3824 89
* 2822 5
+ 994 3826
v n18
* 2822 1
+ 3828 3829
= 3827 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
+ 2822 2820
+ 0 2823
= 3842 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
= 664 1325
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 477 3856
imp 3857 89
= 7 1325
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 348 3863
imp 3864 89
+ 1038 2820
= 3866 2824
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3865 3874
imp 3875 89
imp 3876 89
imp 3858 3877
imp 3878 89
imp 3879 89
imp 3851 3880
imp 3881 89
imp 3882 89
imp 3841 3883
imp 3884 89
imp 3885 89
imp 3825 3886
imp 3887 89
imp 2851 2859
imp 3889 89
imp 3890 89
imp 3888 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 289
imp 3896 89
imp 3898 206
imp 3899 89
imp 3897 3900
imp 3901 89
imp 3902 314
imp 3903 89
imp 3904 89
imp 287 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 1361 3913
all 3914
imp 3915 89
imp 3810 3916
imp 3917 89
imp 3918 89
imp 266 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
= 2638 3797
imp 3928 89
all 3929
imp 3930 89
+ 3802 621
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3931 3937
imp 3938 89
s 1322
= 664 3940
imp 3941 89
all 3942
imp 3943 89
= 7 3940
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3944 3949
imp 3950 89
imp 3951 89
imp 3888 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 289
imp 3957 89
imp 3959 206
imp 3960 89
imp 3958 3961
imp 3962 89
imp 3963 314
imp 3964 89
imp 3965 89
imp 287 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 1361 3974
all 3975
imp 3976 89
imp 3939 3977
imp 3978 89
imp 3979 89
imp 266 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
= 664 3797
imp 3989 89
all 3990
imp 3991 89
+ 3802 142
= 17 3993
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
imp 3992 3998
imp 3999 89
imp 1361 3068
all 4001
imp 4002 89
imp 4000 4003
imp 4004 89
imp 4005 89
imp 266 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
= 767 3797
imp 4015 89
all 4016
imp 4017 89
+ 3802 127
= 17 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
imp 1361 3416
all 4027
imp 4028 89
imp 4026 4029
imp 4030 89
imp 4031 89
imp 266 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
+ 577 1
= 142 4041
imp 4040 4042
imp 4014 4043
imp 3988 4044
imp 3927 4045
all 4046
+ 3166 1
* 3615 5
s 4049
= 4048 4050
imp 4051 89
all 4052
imp 4053 89
* 1 4050
+ 4055 976
= 17 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4054 4061
imp 4062 89
= 975 2819
imp 4064 89
all 4065
imp 4066 89
= 59 2822
imp 4068 89
all 4069
imp 4070 89
= 1 2819
imp 986 4072
imp 4071 4073
all 4074
imp 4075 89
imp 4067 4076
imp 4077 89
* 3828 5
+ 994 4079
v n19
* 3828 1
+ 4081 4082
= 4080 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
+ 3828 3826
+ 0 3829
= 4095 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
= 664 2819
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 477 4109
imp 4110 89
= 7 2819
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 348 4116
imp 4117 89
+ 1038 3826
= 4119 3830
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4118 4127
imp 4128 89
imp 4129 89
imp 4111 4130
imp 4131 89
imp 4132 89
imp 4104 4133
imp 4134 89
imp 4135 89
imp 4094 4136
imp 4137 89
imp 4138 89
imp 4078 4139
imp 4140 89
imp 3855 3863
imp 4142 89
imp 4143 89
imp 4141 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 289
imp 4149 89
imp 4151 206
imp 4152 89
imp 4150 4153
imp 4154 89
imp 4155 314
imp 4156 89
imp 4157 89
imp 287 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 2893 4166
all 4167
imp 4168 89
imp 4063 4169
imp 4170 89
imp 4171 89
imp 266 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
= 1483 4050
imp 4181 89
all 4182
imp 4183 89
+ 4055 278
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4184 4190
imp 4191 89
s 1325
= 664 4193
imp 4194 89
all 4195
imp 4196 89
= 7 4193
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
imp 4197 4202
imp 4203 89
imp 4204 89
imp 4141 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 289
imp 4210 89
imp 4212 206
imp 4213 89
imp 4211 4214
imp 4215 89
imp 4216 314
imp 4217 89
imp 4218 89
imp 287 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 2893 4227
all 4228
imp 4229 89
imp 4192 4230
imp 4231 89
imp 4232 89
imp 266 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
= 664 4050
imp 4242 89
all 4243
imp 4244 89
+ 4055 142
= 17 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 2893 3416
all 4254
imp 4255 89
imp 4253 4256
imp 4257 89
imp 4258 89
imp 266 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
= 767 4050
imp 4268 89
all 4269
imp 4270 89
+ 4055 127
= 17 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4271 4277
imp 4278 89
= 17 1188
imp 4280 289
imp 4280 89
imp 4282 206
imp 4283 89
imp 4281 4284
imp 4285 89
imp 4286 314
imp 4287 89
imp 4288 89
imp 287 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 2893 4297
all 4298
imp 4299 89
imp 4279 4300
imp 4301 89
imp 4302 89
imp 266 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
+ 614 5
+ 4312 1
= 17 4313
imp 4311 4314
imp 4267 4315
imp 4241 4316
imp 4180 4317
all 4318
all 4319
* 2946 5
s 4321
= 2650 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 614
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
= 975 2822
imp 4336 89
all 4337
imp 4338 89
= 59 3828
imp 4340 89
all 4341
imp 4342 89
= 1 2822
imp 986 4344
imp 4343 4345
all 4346
imp 4347 89
imp 4339 4348
imp 4349 89
* 4081 5
+ 994 4351
v n20
* 4081 1
+ 4353 4354
= 4352 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
+ 4081 4079
+ 0 4082
= 4367 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
= 664 2822
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 477 4381
imp 4382 89
= 7 2822
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
imp 348 4388
imp 4389 89
+ 1038 4079
= 4391 4083
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
imp 4390 4399
imp 4400 89
imp 4401 89
imp 4383 4402
imp 4403 89
imp 4404 89
imp 4376 4405
imp 4406 89
imp 4407 89
imp 4366 4408
imp 4409 89
imp 4410 89
imp 4350 4411
imp 4412 89
imp 4108 4116
imp 4414 89
imp 4415 89
imp 4413 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 289
imp 4421 89
imp 4423 206
imp 4424 89
imp 4422 4425
imp 4426 89
imp 4427 314
imp 4428 89
imp 4429 89
imp 287 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 2858 4438
all 4439
imp 4440 89
imp 4335 4441
imp 4442 89
imp 4443 89
imp 266 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
= 1483 4322
imp 4453 89
all 4454
imp 4455 89
+ 4327 278
= 17 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
s 2819
= 664 4465
imp 4466 89
all 4467
imp 4468 89
= 7 4465
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4469 4474
imp 4475 89
imp 4476 89
imp 4413 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 289
imp 4482 89
imp 4484 206
imp 4485 89
imp 4483 4486
imp 4487 89
imp 4488 314
imp 4489 89
imp 4490 89
imp 287 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 2858 4499
all 4500
imp 4501 89
imp 4464 4502
imp 4503 89
imp 4504 89
imp 266 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
= 664 4322
imp 4514 89
all 4515
imp 4516 89
+ 4327 142
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 2858 4297
all 4526
imp 4527 89
imp 4525 4528
imp 4529 89
imp 4530 89
imp 266 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
= 767 4322
imp 4540 89
all 4541
imp 4542 89
+ 4327 127
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
= 17 1322
imp 4552 289
imp 4552 89
imp 4554 206
imp 4555 89
imp 4553 4556
imp 4557 89
imp 4558 314
imp 4559 89
imp 4560 89
imp 287 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 2858 4569
all 4570
imp 4571 89
imp 4551 4572
imp 4573 89
imp 4574 89
imp 266 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 2772
imp 4539 4584
imp 4513 4585
imp 4452 4586
all 4587
all 4588
all 4589
= 975 3828
imp 4591 89
all 4592
imp 4593 89
= 59 4081
imp 4595 89
all 4596
imp 4597 89
= 1 3828
imp 986 4599
imp 4598 4600
all 4601
imp 4602 89
imp 4594 4603
imp 4604 89
* 4353 5
+ 994 4606
v n21
* 4353 1
+ 4608 4609
= 4607 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
+ 4353 4351
+ 0 4354
= 4622 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
= 664 3828
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 477 4636
imp 4637 89
= 7 3828
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 348 4643
imp 4644 89
+ 1038 4351
= 4646 4355
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4645 4654
imp 4655 89
imp 4656 89
imp 4638 4657
imp 4658 89
imp 4659 89
imp 4631 4660
imp 4661 89
imp 4662 89
imp 4621 4663
imp 4664 89
imp 4665 89
imp 4605 4666
imp 4667 89
imp 4380 4388
imp 4669 89
imp 4670 89
imp 4668 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 289
imp 4676 89
imp 4678 206
imp 4679 89
imp 4677 4680
imp 4681 89
imp 4682 314
imp 4683 89
imp 4684 89
imp 287 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 1070 4693
all 4694
imp 4695 89
imp 2803 4696
imp 4697 89
imp 4698 89
imp 266 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
s 2822
= 664 4708
imp 4709 89
all 4710
imp 4711 89
= 7 4708
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4712 4717
imp 4718 89
imp 4719 89
imp 4668 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 289
imp 4725 89
imp 4727 206
imp 4728 89
imp 4726 4729
imp 4730 89
imp 4731 314
imp 4732 89
imp 4733 89
imp 287 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 1070 4742
all 4743
imp 4744 89
imp 2945 4745
imp 4746 89
imp 4747 89
imp 266 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 1070 4569
all 4757
imp 4758 89
imp 3006 4759
imp 4760 89
imp 4761 89
imp 266 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
= 17 1325
imp 4771 289
imp 4771 89
imp 4773 206
imp 4774 89
imp 4772 4775
imp 4776 89
imp 4777 314
imp 4778 89
imp 4779 89
imp 287 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 1070 4788
all 4789
imp 4790 89
imp 3050 4791
imp 4792 89
imp 4793 89
imp 266 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 2772
imp 4770 4803
imp 4756 4804
imp 4707 4805
all 4806
all 4807
all 4808
all 4809
imp 2649 3375
imp 4811 89
* 621 614
+ 4813 1467
= 4814 1496
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 1490 4822
imp 4823 89
imp 4824 89
imp 4812 4825
imp 4826 89
imp 4827 89
imp 1478 4828
imp 4829 89
imp 4830 89
imp 1466 4831
imp 4832 89
imp 4833 89
imp 1451 4834
imp 4835 89
imp 348 1071
imp 4837 89
* 792 17
+ 4839 1452
= 4840 1455
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4838 4848
imp 4849 89
imp 4850 89
imp 2645 4851
imp 4852 89
imp 4853 89
imp 2632 4854
imp 4855 89
imp 4856 89
imp 2622 4857
imp 4858 89
imp 4859 89
imp 2610 4860
imp 4861 89
= 975 4081
imp 4863 89
all 4864
imp 4865 89
= 59 4353
imp 4867 89
all 4868
imp 4869 89
= 1 4081
imp 986 4871
imp 4870 4872
all 4873
imp 4874 89
imp 4866 4875
imp 4876 89
* 4608 5
+ 994 4878
v n22
* 4608 1
+ 4880 4881
= 4879 4882
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
+ 4608 4606
+ 0 4609
= 4894 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
= 664 4081
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 477 4908
imp 4909 89
= 7 4081
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 348 4915
imp 4916 89
+ 1038 4606
= 4918 4610
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
imp 4917 4926
imp 4927 89
imp 4928 89
imp 4910 4929
imp 4930 89
imp 4931 89
imp 4903 4932
imp 4933 89
imp 4934 89
imp 4893 4935
imp 4936 89
imp 4937 89
imp 4877 4938
imp 4939 89
imp 4635 4643
imp 4941 89
imp 4942 89
imp 4940 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 289
imp 4948 89
imp 4950 206
imp 4951 89
imp 4949 4952
imp 4953 89
imp 4954 314
imp 4955 89
imp 4956 89
imp 287 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 1070 4965
all 4966
imp 4967 89
imp 2803 4968
imp 4969 89
imp 4970 89
imp 266 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
s 3828
= 664 4980
imp 4981 89
all 4982
imp 4983 89
= 7 4980
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4984 4989
imp 4990 89
imp 4991 89
imp 4940 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 289
imp 4997 89
imp 4999 206
imp 5000 89
imp 4998 5001
imp 5002 89
imp 5003 314
imp 5004 89
imp 5005 89
imp 287 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 1070 5014
all 5015
imp 5016 89
imp 2945 5017
imp 5018 89
imp 5019 89
imp 266 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
= 17 2819
imp 5029 289
imp 5029 89
imp 5031 206
imp 5032 89
imp 5030 5033
imp 5034 89
imp 5035 314
imp 5036 89
imp 5037 89
imp 287 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 1070 5046
all 5047
imp 5048 89
imp 3050 5049
imp 5050 89
imp 5051 89
imp 266 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 2772
imp 3038 5061
imp 5028 5062
imp 4979 5063
all 5064
all 5065
all 5066
all 5067
all 5068
imp 1306 5069
imp 4862 5070
imp 2610 5071
= 184 976
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 344 5077
imp 5078 89
+ 466 1012
= 5080 1040
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 1037 5088
imp 5089 89
imp 5090 89
imp 5079 5091
imp 5092 89
imp 5093 89
imp 1023 5094
imp 5095 89
imp 5096 89
imp 1011 5097
imp 5098 89
imp 5099 89
imp 993 5100
imp 5101 89
= 975 4353
imp 5103 89
all 5104
imp 5105 89
= 59 4608
imp 5107 89
all 5108
imp 5109 89
= 1 4353
imp 986 5111
imp 5110 5112
all 5113
imp 5114 89
imp 5106 5115
imp 5116 89
* 4880 5
+ 994 5118
v n23
* 4880 1
+ 5120 5121
= 5119 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
+ 4880 4878
+ 0 4881
= 5134 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
= 664 4353
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
imp 477 5148
imp 5149 89
= 7 4353
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 348 5155
imp 5156 89
+ 1038 4878
= 5158 4882
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5157 5166
imp 5167 89
imp 5168 89
imp 5150 5169
imp 5170 89
imp 5171 89
imp 5143 5172
imp 5173 89
imp 5174 89
imp 5133 5175
imp 5176 89
imp 5177 89
imp 5117 5178
imp 5179 89
imp 5180 2897
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 289
imp 5185 89
imp 5187 206
imp 5188 89
imp 5186 5189
imp 5190 89
imp 5191 314
imp 5192 89
imp 5193 89
imp 287 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 1070 5202
all 5203
imp 5204 89
imp 2803 5205
imp 5206 89
imp 5207 89
imp 266 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5180 2958
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5221 289
imp 5221 89
imp 5223 206
imp 5224 89
imp 5222 5225
imp 5226 89
imp 5227 314
imp 5228 89
imp 5229 89
imp 287 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 1070 5238
all 5239
imp 5240 89
imp 2945 5241
imp 5242 89
imp 5243 89
imp 266 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 3084
imp 5216 5253
all 5254
all 5255
all 5256
all 5257
all 5258
imp 496 5259
imp 5102 5260
imp 993 5261
all 5262
+ 1188 1672
= 2342 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
+ 998 1695
= 5276 2355
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
+ 998 1697
= 2370 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 2369 5293
imp 5294 89
imp 5295 89
imp 2366 5296
imp 5297 89
imp 5298 89
imp 5284 5299
imp 5300 89
imp 5301 89
imp 5275 5302
imp 5303 89
imp 5304 89
imp 2341 5305
imp 5306 89
v n24
+ 5308 2823
= 2821 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
+ 5120 2836
= 5321 2839
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
+ 5120 2838
= 2862 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 2861 5338
imp 5339 89
imp 5340 89
imp 2854 5341
imp 5342 89
imp 5343 89
imp 5329 5344
imp 5345 89
imp 5346 89
imp 5320 5347
imp 5348 89
imp 5349 89
imp 2818 5350
imp 5351 89
imp 5352 2897
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 289
imp 5357 89
imp 5359 206
imp 5360 89
imp 5358 5361
imp 5362 89
imp 5363 314
imp 5364 89
imp 5365 89
imp 287 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 1070 5374
all 5375
imp 5376 89
imp 2803 5377
imp 5378 89
imp 5379 89
imp 266 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5352 2958
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 289
imp 5393 89
imp 5395 206
imp 5396 89
imp 5394 5397
imp 5398 89
imp 5399 314
imp 5400 89
imp 5401 89
imp 287 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 1070 5410
all 5411
imp 5412 89
imp 2945 5413
imp 5414 89
imp 5415 89
imp 266 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 3084
imp 5388 5425
all 5426
all 5427
all 5428
all 5429
all 5430
imp 496 5431
imp 5307 5432
imp 2341 5433
all 5434
all 5435
spec 3097 621 3161
spec 5436 614 5437
spec 5263 278 5438
spec 5072 142 5439
mp 1451 5440 3161
mp 4836 5441 3161
mp 1522 5442 3161
spec 4810 614 5443
spec 4590 127 5444
spec 4320 17 5445
spec 4047 5 5446
spec 3794 1 5447
mp 3714 5448 3161
mp 3663 5449 3161
mp 3252 5450 3161
mp 3195 5451 3161
subst 3219 174 3217 3537 5452
mp 3218 3161 5453
intro 5454
gen 5455
mp 3197 3216 5456
intro 5457
dne 5458
mp 3165 3161 5459
intro 5460
gen 5461
mp 3143 3163 5462
intro 5463
dne 5464
intro 5465
intro 5466
intro 5467
intro 5468
intro 5469
intro 5470
gen 5471
gen 5472
gen 5473
gen 5474
gen 5475
gen 5476
intro 5477
= 767 183
imp 5479 89
all 5480
imp 5481 89
imp 5482 289
imp 5482 89
imp 5484 206
imp 5485 89
imp 5483 5486
imp 5487 89
imp 1570 5488
all 5489
imp 3110 5490
all 5491
= 184 0
imp 5493 89
all 5494
imp 5495 89
imp 5496 289
imp 5496 89
imp 5498 206
imp 5499 89
imp 5497 5500
imp 5501 89
imp 1147 5502
all 5503
ind 3110
= 184 17
imp 5506 89
all 5507
imp 5508 89
spec 196 5 3161
= 2 17
imp 5511 89
all 5512
imp 5513 89
= 767 0
imp 5515 89
all 5516
imp 5517 89
= 767 5
imp 5519 89
all 5520
imp 5521 89
imp 112 5522
imp 5518 5523
= 664 17
imp 5525 89
all 5526
imp 5527 89
= 664 5
imp 5529 89
all 5530
imp 5531 89
imp 123 5532
imp 5528 5533
all 5534
spec 140 6 3161
spec 5535 0 5536
spec 5524 5 5537
mp 5496 5538 3161
spec 112 5 3161
mp 5514 5539 5540
mp 5509 5510 5541
intro 5542
mp 5496 5543 3161
intro 5544
dne 5545
intro 5546
mp 5497 3161 5547
imp 270 942
all 5549
imp 5550 89
imp 973 5551
imp 5552 89
imp 5553 89
imp 266 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 206
spec 1149 5 3161
spec 5563 1 5564
mp 1147 5565 3161
intro 5566
mp 5499 5548 5567
intro 5568
intro 5569
gen 5570
mp 5504 5505 5571
= 767 882
imp 5573 89
all 5574
imp 5575 89
+ 887 127
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 903
imp 5585 89
imp 5586 89
imp 266 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
imp 2757 289
imp 2760 206
imp 5597 89
imp 5596 5598
imp 5599 89
imp 5600 1539
imp 5601 89
imp 5602 89
imp 3038 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5595 5611
imp 1170 1588
all 5613
imp 5614 89
imp 1166 5615
imp 5616 89
imp 5617 89
imp 266 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 1306 3068
all 5627
imp 5628 89
imp 1302 5629
imp 5630 89
imp 5631 89
imp 266 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
= 127 614
imp 5641 289
imp 5641 89
imp 5643 206
imp 5644 89
imp 5642 5645
imp 5646 89
imp 5647 1539
imp 5648 89
imp 5649 89
imp 5640 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5626 5658
all 5659
spec 1623 17 3161
spec 5660 5 5661
spec 5612 1 5662
mp 1570 5663 3161
= 664 271
imp 5665 89
all 5666
imp 5667 89
imp 5668 2758
imp 5668 89
imp 5670 1867
imp 5671 89
imp 5669 5672
imp 5673 89
= 1483 663
imp 5675 89
all 5676
imp 5677 89
imp 5678 2750
imp 5678 89
imp 5680 1847
imp 5681 89
imp 5679 5682
imp 5683 89
= 1483 142
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
= 142 127
imp 5690 89
= 3483 142
imp 5692 89
all 5693
imp 5694 89
= 3311 5
imp 5696 89
all 5697
imp 5698 89
= 278 1
imp 5700 89
imp 5701 3324
imp 5699 5702
spec 225 142 3161
spec 5703 127 5704
= 2650 6
imp 5706 89
all 5707
imp 5708 89
imp 5709 5699
spec 371 142 3161
spec 5710 127 5711
mp 5678 5712 3161
mp 5695 5705 5713
refl 142
law 5715
subst 2428 142 127 3161 5716
mp 1603 3161 5717
intro 5718
mp 5691 5714 5719
mp 5688 3161 5720
intro 5721
mp 5678 5722 3161
intro 5723
dne 5724
intro 5725
mp 5679 3161 5726
= 18 1
+ 0 0
add0 0
law 5730
= 13 5729
imp 5688 2758
imp 5689 1867
imp 5734 89
imp 5733 5735
imp 3050 3027
imp 5737 89
imp 5738 89
imp 266 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
= 2650 278
imp 5748 89
all 5749
imp 5750 89
imp 5751 289
imp 5751 89
imp 5753 206
imp 5754 89
imp 5752 5755
imp 5756 89
imp 5747 5757
spec 5758 5 3161
mp 1602 5759 3161
mp 5734 3161 3161
intro 5761
intro 5762
mp 5736 5760 5763
intro 5764
dne 5765
mp 5689 5766 3161
subst 1868 5 0 5767 3369
= 2 5729
mp 1606 3161 3161
intro 5770
intro 5771
mp 1608 3161 5772
intro 5773
dne 5774
mp 1605 5775 3161
subst 2219 1 0 5776 3456
refl 5729
law 5778
subst 5769 0 1 5777 5779
subst 5732 0 5 5768 5780
subst 5728 5729 0 5731 5781
subst 3219 8 0 5782 3161
intro 5783
mp 5681 5727 5784
intro 5785
mp 5684 3161 5786
intro 5787
+ 0 51
spec 3 51 3161
= 13 5789
= 2 5789
mp 1604 3161 3161
intro 5793
intro 5794
mp 1608 3161 5795
intro 5796
dne 5797
mp 1603 5798 3161
subst 2219 1 51 5799 3456
refl 5789
law 5801
subst 5792 51 1 5800 5802
subst 5791 0 5 5768 5803
subst 5728 5789 51 5790 5804
subst 3219 8 51 5805 3161
intro 5806
mp 5679 3161 5807
spec 107 271 3161
subst 1170 127 142 3161 5809
mp 5678 3161 5810
intro 5811
dne 5812
intro 5813
mp 5681 5808 5814
intro 5815
mp 5684 3161 5816
intro 5817
mp 1605 5788 5818
intro 5819
dne 5820
mp 5684 3161 5821
intro 5822
= 13 3494
mp 5733 3161 3161
intro 5825
intro 5826
mp 5736 5760 5827
intro 5828
dne 5829
mp 5688 5830 3161
subst 1868 5 51 5831 3369
= 246 3494
imp 3324 5701
spec 204 142 3161
spec 5834 127 5835
mp 5688 5836 3161
refl 127
law 5838
subst 2235 127 142 3161 5839
mp 5690 5837 5840
intro 5841
mp 1605 5775 5842
subst 2219 1 0 5843 3456
refl 3494
law 5845
subst 5833 0 1 5844 5846
subst 5824 51 5 5832 5847
subst 5728 3494 51 3498 5848
subst 3219 8 51 5849 3161
intro 5850
mp 5679 3161 5851
= 143 663
imp 5853 89
all 5854
imp 5855 89
= 3483 5
imp 5857 89
all 5858
imp 5859 89
imp 5860 3324
imp 5751 5861
spec 3333 127 3334
spec 5862 271 5863
mp 5688 5864 3161
spec 117 127 3161
mp 5856 5865 5866
mp 5678 3161 5867
intro 5868
dne 5869
intro 5870
mp 5681 5852 5871
intro 5872
mp 5684 3161 5873
intro 5874
mp 5689 5823 5875
intro 5876
dne 5877
intro 5878
mp 1538 3161 3161
intro 5880
intro 5881
mp 1610 3161 5882
intro 5883
dne 5884
mp 1538 5879 5885
intro 5886
mp 1609 3161 3161
intro 5888
intro 5889
mp 1610 3161 5890
intro 5891
dne 5892
mp 1609 5887 5893
intro 5894
mp 1611 3161 3161
intro 5896
intro 5897
mp 1613 3161 5898
intro 5899
dne 5900
mp 1611 5895 5901
intro 5902
mp 1602 3161 3161
intro 5904
intro 5905
mp 1613 3161 5906
intro 5907
dne 5908
mp 1602 5903 5909
intro 5910
mp 1614 5911 3161
mp 5684 3161 5912
intro 5913
gen 5914
mp 1616 3161 5915
intro 5916
dne 5917
mp 5674 3161 5918
intro 5919
gen 5920
mp 1619 5664 5921
intro 5922
dne 5923
intro 5924
gen 5925
intro 5926
gen 5927
mp 5492 5572 5928
gen 5929
mp 3112 5478 5930
intro 5931
s 2637
* 5933 5
s 5934
= 2650 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 614
= 17 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 2740 2919
all 5949
imp 5950 89
imp 5948 5951
imp 5952 89
imp 5953 89
imp 266 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
= 1483 5935
imp 5963 89
all 5964
imp 5965 89
+ 5940 278
= 17 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
imp 2740 2980
all 5975
imp 5976 89
imp 5974 5977
imp 5978 89
imp 5979 89
imp 266 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
= 664 5935
imp 5989 89
all 5990
imp 5991 89
+ 5940 142
= 17 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
imp 5992 5998
imp 5999 89
imp 2740 3024
all 6001
imp 6002 89
imp 6000 6003
imp 6004 89
imp 6005 89
imp 266 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
= 767 5935
imp 6015 89
all 6016
imp 6017 89
+ 5940 127
= 17 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 2740 3068
all 6027
imp 6028 89
imp 6026 6029
imp 6030 89
imp 6031 89
imp 266 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 2772
imp 6014 6041
imp 5988 6042
imp 5962 6043
all 6044
all 6045
all 6046
all 6047
imp 3090 6048
all 6049
= 2650 253
imp 6051 89
all 6052
imp 6053 89
+ 258 614
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
imp 270 3700
all 6063
imp 6064 89
imp 6062 6065
imp 6066 89
imp 6067 89
imp 266 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
= 1483 253
imp 6077 89
all 6078
imp 6079 89
+ 258 278
= 17 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 270 3649
all 6089
imp 6090 89
imp 6088 6091
imp 6092 89
imp 6093 89
imp 266 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
= 664 253
imp 6103 89
all 6104
imp 6105 89
+ 258 142
= 17 6107
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
imp 6106 6112
imp 6113 89
imp 270 1588
all 6115
imp 6116 89
imp 6114 6117
imp 6118 89
imp 6119 89
imp 266 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 270 3024
all 6129
imp 6130 89
imp 973 6131
imp 6132 89
imp 6133 89
imp 266 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 2772
imp 6128 6143
imp 6102 6144
imp 6076 6145
all 6146
all 6147
all 6148
all 6149
ind 3090
+ 42 5
= 127 6152
imp 270 2919
all 6154
imp 6155 89
imp 973 6156
imp 6157 89
imp 6158 89
imp 266 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 206
imp 3888 1074
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 289
imp 6173 89
imp 6175 206
imp 6176 89
imp 6174 6177
imp 6178 89
imp 6179 314
imp 6180 89
imp 6181 89
imp 287 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 270 6190
all 6191
imp 6192 89
imp 973 6193
imp 6194 89
imp 6195 89
imp 266 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 206
all 6205
+ 4081 999
= 997 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
+ 3828 1012
= 6219 1015
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
+ 3828 1014
= 1039 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 1037 6236
imp 6237 89
imp 6238 89
imp 1030 6239
imp 6240 89
imp 6241 89
imp 6227 6242
imp 6243 89
imp 6244 89
imp 6218 6245
imp 6246 89
imp 6247 89
imp 993 6248
imp 6249 89
imp 6250 1074
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 289
imp 6255 89
imp 6257 206
imp 6258 89
imp 6256 6259
imp 6260 89
imp 6261 314
imp 6262 89
imp 6263 89
imp 287 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 270 6272
all 6273
imp 6274 89
imp 973 6275
imp 6276 89
imp 6277 89
imp 266 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 206
all 6287
all 6288
spec 1114 621 3161
spec 6289 614 6290
spec 6206 278 6291
spec 6168 127 6292
mp 6076 6293 3161
subst 2235 127 0 6294 5839
+ 0 17
+ 6296 5
= 1 6297
imp 270 2980
all 6299
imp 6300 89
imp 973 6301
imp 6302 89
imp 6303 89
imp 266 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 206
spec 6206 665 6291
spec 6313 17 6314
mp 6102 6315 3161
refl 17
law 6317
subst 1848 17 0 6316 6318
+ 2 5
= 0 6320
imp 6142 206
spec 1149 142 3161
spec 6322 5 6323
mp 6128 6324 3161
subst 1868 5 0 6325 3369
+ 5729 1
= 0 6327
imp 270 3068
all 6329
imp 6330 89
imp 973 6331
imp 6332 89
imp 6333 89
imp 266 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 206
spec 1149 278 3161
spec 6343 1 6344
mp 6142 6345 3161
subst 2219 1 0 6346 3456
+ 5729 0
= 1 6348
= 6348 1
+ 1 0
= 6348 6351
refl 6348
law 6353
subst 6352 5729 0 5731 6354
subst 6350 5729 0 5731 6355
subst 6349 6348 0 6356 6354
subst 6328 0 1 6347 6357
subst 6321 0 5 6326 6358
subst 6298 0 17 6319 6359
subst 6153 0 127 6295 6360
intro 6361
intro 6362
intro 6363
intro 6364
gen 6365
gen 6366
gen 6367
gen 6368
mp 6150 6151 6369
imp 1222 4166
all 6371
imp 6372 89
imp 3238 6373
imp 6374 89
imp 6375 89
imp 266 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
= 975 995
imp 6385 89
all 6386
imp 6387 89
= 59 998
imp 6389 89
all 6390
imp 6391 89
= 1 995
imp 986 6393
imp 6392 6394
all 6395
imp 6396 89
imp 6388 6397
imp 6398 89
+ 994 1339
= 6400 1366
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
+ 1188 1186
+ 0 1189
= 6412 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
= 246 792
imp 6422 89
all 6423
imp 6424 89
= 3431 995
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6425 6430
imp 6431 89
imp 348 1397
imp 6433 89
* 976 17
+ 6435 1186
= 6436 1190
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6434 6444
imp 6445 89
imp 6446 89
imp 6432 6447
imp 6448 89
imp 6449 89
imp 6421 6450
imp 6451 89
imp 6452 89
imp 6411 6453
imp 6454 89
imp 6455 89
imp 6399 6456
imp 6457 89
= 3431 981
imp 6459 89
all 6460
imp 6461 89
imp 6462 1223
imp 6463 89
imp 6464 89
imp 6458 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 289
imp 6470 89
imp 6472 206
imp 6473 89
imp 6471 6474
imp 6475 89
= 278 8
imp 6477 89
imp 6476 6478
imp 6479 89
imp 6480 89
imp 6384 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
s 2732
* 6489 5
s 6490
= 767 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 127
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
= 7 3166
imp 6505 89
all 6506
imp 6507 89
imp 6508 3913
all 6509
imp 6510 89
imp 6504 6511
imp 6512 89
imp 6513 89
imp 266 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
= 664 3255
imp 6523 89
all 6524
imp 6525 89
+ 3260 142
= 17 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6526 6532
imp 6533 89
imp 1396 4438
all 6535
imp 6536 89
imp 6534 6537
imp 6538 89
imp 6539 89
imp 266 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
= 246 976
imp 6549 89
all 6550
imp 6551 89
= 4048 998
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6552 6557
imp 6558 89
* 981 17
+ 6560 1339
= 6561 1366
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 1364 6569
imp 6570 89
imp 6571 89
imp 6559 6572
imp 6573 89
imp 6574 89
imp 1350 6575
imp 6576 89
imp 6577 89
imp 1338 6578
imp 6579 89
imp 6580 89
imp 1321 6581
imp 6582 89
= 4048 995
imp 6584 89
all 6585
imp 6586 89
imp 6587 1397
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
imp 6595 289
imp 6595 89
imp 6597 206
imp 6598 89
imp 6596 6599
imp 6600 89
imp 6601 1539
imp 6602 89
imp 6603 89
imp 6548 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6522 6612
imp 1170 4166
all 6614
imp 6615 89
imp 1166 6616
imp 6617 89
imp 6618 89
imp 266 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 1306 4693
all 6628
imp 6629 89
imp 1302 6630
imp 6631 89
imp 6632 89
imp 266 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
= 1483 1188
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 1482 6646
imp 6647 89
+ 1494 1323
= 6649 1327
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 3591 6657
imp 6658 89
imp 6659 89
imp 6648 6660
imp 6661 89
imp 6662 89
imp 3586 6663
imp 6664 89
imp 6665 89
imp 3576 6666
imp 6667 89
imp 6668 89
imp 3564 6669
imp 6670 89
= 1483 998
imp 6672 89
all 6673
imp 6674 89
imp 6675 1362
imp 6676 89
imp 6677 89
imp 6671 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 289
imp 6683 89
imp 6685 206
imp 6686 89
imp 6684 6687
imp 6688 89
imp 6689 1539
imp 6690 89
imp 6691 89
imp 6641 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6627 6700
all 6701
imp 4413 1251
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 289
imp 6707 89
imp 6709 206
imp 6710 89
imp 6708 6711
imp 6712 89
imp 6713 314
imp 6714 89
imp 6715 89
imp 287 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 1170 6724
all 6725
imp 6726 89
imp 1166 6727
imp 6728 89
imp 6729 89
imp 266 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 4940 1400
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 289
imp 6743 89
imp 6745 206
imp 6746 89
imp 6744 6747
imp 6748 89
imp 6749 314
imp 6750 89
imp 6751 89
imp 287 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
imp 1306 6760
all 6761
imp 6762 89
imp 1302 6763
imp 6764 89
imp 6765 89
imp 266 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
= 1483 1322
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 1482 6779
imp 6780 89
+ 1494 2836
= 6782 2863
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 2861 6790
imp 6791 89
imp 6792 89
imp 6781 6793
imp 6794 89
imp 6795 89
imp 2847 6796
imp 6797 89
imp 6798 89
imp 2835 6799
imp 6800 89
imp 6801 89
imp 2818 6802
imp 6803 89
imp 6804 1526
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6809 289
imp 6809 89
imp 6811 206
imp 6812 89
imp 6810 6813
imp 6814 89
imp 6815 1539
imp 6816 89
imp 6817 89
imp 6774 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 6738 6826
all 6827
all 6828
+ 4608 1189
= 1187 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
+ 4353 996
= 6842 1203
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
+ 4353 999
= 1226 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 1225 6859
imp 6860 89
imp 6861 89
imp 1218 6862
imp 6863 89
imp 6864 89
imp 6850 6865
imp 6866 89
imp 6867 89
imp 6841 6868
imp 6869 89
imp 6870 89
imp 1185 6871
imp 6872 89
imp 6873 1251
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 289
imp 6878 89
imp 6880 206
imp 6881 89
imp 6879 6882
imp 6883 89
imp 6884 314
imp 6885 89
imp 6886 89
imp 287 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 1170 6895
all 6896
imp 6897 89
imp 1166 6898
imp 6899 89
imp 6900 89
imp 266 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
+ 5120 1326
= 1324 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
+ 4880 1339
= 6922 1342
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
+ 4880 1341
= 1365 6931
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 1364 6939
imp 6940 89
imp 6941 89
imp 1357 6942
imp 6943 89
imp 6944 89
imp 6930 6945
imp 6946 89
imp 6947 89
imp 6921 6948
imp 6949 89
imp 6950 89
imp 1321 6951
imp 6952 89
imp 6953 1400
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 6958 289
imp 6958 89
imp 6960 206
imp 6961 89
imp 6959 6962
imp 6963 89
imp 6964 314
imp 6965 89
imp 6966 89
imp 287 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 1306 6975
all 6976
imp 6977 89
imp 1302 6978
imp 6979 89
imp 6980 89
imp 266 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
all 6987
imp 6988 89
+ 3828 1454
= 1453 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
+ 2822 1467
= 7002 1470
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
+ 2822 1469
= 1495 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
imp 1493 7019
imp 7020 89
imp 7021 89
imp 1490 7022
imp 7023 89
imp 7024 89
imp 7010 7025
imp 7026 89
imp 7027 89
imp 7001 7028
imp 7029 89
imp 7030 89
imp 1451 7031
imp 7032 89
imp 7033 1526
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 289
imp 7038 89
imp 7040 206
imp 7041 89
imp 7039 7042
imp 7043 89
imp 7044 1539
imp 7045 89
imp 7046 89
imp 6989 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 6909 7055
all 7056
all 7057
all 7058
spec 1555 792 3161
spec 7059 621 7060
spec 6829 614 7061
spec 6702 142 7062
spec 6613 127 7063
mp 5962 7064 3161
+ 148 5
= 127 7066
+ 278 127
+ 7068 17
= 142 7069
imp 1361 4742
all 7071
imp 7072 89
imp 4000 7073
imp 7074 89
imp 7075 89
imp 266 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
= 246 981
imp 7085 89
all 7086
imp 7087 89
+ 3253 1
= 7089 1188
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7088 7094
imp 7095 89
* 995 17
+ 7097 1323
= 7098 1327
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 3591 7106
imp 7107 89
imp 7108 89
imp 7096 7109
imp 7110 89
imp 7111 89
imp 3586 7112
imp 7113 89
imp 7114 89
imp 3576 7115
imp 7116 89
imp 7117 89
imp 3564 7118
imp 7119 89
= 7089 3615
imp 7121 89
all 7122
imp 7123 89
imp 7124 3624
imp 7125 89
imp 7126 89
imp 7120 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 289
imp 7132 89
imp 7134 206
imp 7135 89
imp 7133 7136
imp 7137 89
= 614 8
imp 7139 89
imp 7138 7140
imp 7141 89
imp 7142 89
imp 7084 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
s 3166
* 7151 5
s 7152
= 2638 7153
imp 7154 89
all 7155
imp 7156 89
* 1 7153
+ 7158 621
= 17 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
= 7 3253
imp 7167 89
all 7168
imp 7169 89
imp 7170 4227
all 7171
imp 7172 89
imp 7166 7173
imp 7174 89
imp 7175 89
imp 266 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
s 3253
* 7185 5
s 7186
= 767 7187
imp 7188 89
all 7189
imp 7190 89
* 1 7187
+ 7192 127
= 17 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7191 7198
imp 7199 89
= 7 3795
imp 7201 89
all 7202
imp 7203 89
imp 7204 4499
all 7205
imp 7206 89
imp 7200 7207
imp 7208 89
imp 7209 89
imp 266 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 2893 5014
all 7219
imp 7220 89
imp 4253 7221
imp 7222 89
imp 7223 89
imp 266 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
= 246 995
imp 7233 89
all 7234
imp 7235 89
+ 3795 1
= 7237 1322
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
* 998 17
+ 7245 2836
= 7246 2863
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 2861 7254
imp 7255 89
imp 7256 89
imp 7244 7257
imp 7258 89
imp 7259 89
imp 2847 7260
imp 7261 89
imp 7262 89
imp 2835 7263
imp 7264 89
imp 7265 89
imp 2818 7266
imp 7267 89
= 7237 2946
imp 7269 89
all 7270
imp 7271 89
imp 7272 2955
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7280 289
imp 7280 89
imp 7282 206
imp 7283 89
imp 7281 7284
imp 7285 89
imp 7286 1539
imp 7287 89
imp 7288 89
imp 7232 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7218 7297
imp 1170 4742
all 7299
imp 7300 89
imp 1166 7301
imp 7302 89
imp 7303 89
imp 266 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
s 4081
= 664 7313
imp 7314 89
all 7315
imp 7316 89
= 7 7313
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7317 7322
imp 7323 89
imp 7324 89
imp 5180 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 289
imp 7330 89
imp 7332 206
imp 7333 89
imp 7331 7334
imp 7335 89
imp 7336 314
imp 7337 89
imp 7338 89
imp 287 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 1306 7347
all 7348
imp 7349 89
imp 1302 7350
imp 7351 89
imp 7352 89
imp 266 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
= 1483 1325
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 1482 7366
imp 7367 89
+ 1494 2820
= 7369 2824
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 3865 7377
imp 7378 89
imp 7379 89
imp 7368 7380
imp 7381 89
imp 7382 89
imp 3851 7383
imp 7384 89
imp 7385 89
imp 3841 7386
imp 7387 89
imp 7388 89
imp 3825 7389
imp 7390 89
= 1483 3940
imp 7392 89
all 7393
imp 7394 89
imp 7395 3949
imp 7396 89
imp 7397 89
imp 7391 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 289
imp 7403 89
imp 7405 206
imp 7406 89
imp 7404 7407
imp 7408 89
imp 7409 1539
imp 7410 89
imp 7411 89
imp 7361 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7312 7420
all 7421
imp 4940 1251
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 289
imp 7427 89
imp 7429 206
imp 7430 89
imp 7428 7431
imp 7432 89
imp 7433 314
imp 7434 89
imp 7435 89
imp 287 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
imp 1170 7444
all 7445
imp 7446 89
imp 1166 7447
imp 7448 89
imp 7449 89
imp 266 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
= 975 4608
imp 7459 89
all 7460
imp 7461 89
= 59 4880
imp 7463 89
all 7464
imp 7465 89
= 1 4608
imp 986 7467
imp 7466 7468
all 7469
imp 7470 89
imp 7462 7471
imp 7472 89
* 5120 5
+ 994 7474
* 5120 1
+ 5308 7476
= 7475 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
+ 5120 5118
+ 0 5121
= 7489 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
= 664 4608
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 477 7503
imp 7504 89
= 7 4608
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 348 7510
imp 7511 89
+ 1038 5118
= 7513 5122
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7512 7521
imp 7522 89
imp 7523 89
imp 7505 7524
imp 7525 89
imp 7526 89
imp 7498 7527
imp 7528 89
imp 7529 89
imp 7488 7530
imp 7531 89
imp 7532 89
imp 7473 7533
imp 7534 89
imp 7535 1400
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 289
imp 7540 89
imp 7542 206
imp 7543 89
imp 7541 7544
imp 7545 89
imp 7546 314
imp 7547 89
imp 7548 89
imp 287 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 1306 7557
all 7558
imp 7559 89
imp 1302 7560
imp 7561 89
imp 7562 89
imp 266 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
= 1483 2819
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 1482 7576
imp 7577 89
+ 1494 3826
= 7579 3830
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
imp 4118 7587
imp 7588 89
imp 7589 89
imp 7578 7590
imp 7591 89
imp 7592 89
imp 4104 7593
imp 7594 89
imp 7595 89
imp 4094 7596
imp 7597 89
imp 7598 89
imp 4078 7599
imp 7600 89
imp 7601 1526
imp 7602 89
imp 7603 89
all 7604
imp 7605 89
imp 7606 289
imp 7606 89
imp 7608 206
imp 7609 89
imp 7607 7610
imp 7611 89
imp 7612 1539
imp 7613 89
imp 7614 89
imp 7571 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7458 7623
all 7624
all 7625
+ 5120 1189
= 1187 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
+ 4880 996
= 7639 1203
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
+ 4880 999
= 1226 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 1225 7656
imp 7657 89
imp 7658 89
imp 1218 7659
imp 7660 89
imp 7661 89
imp 7647 7662
imp 7663 89
imp 7664 89
imp 7638 7665
imp 7666 89
imp 7667 89
imp 1185 7668
imp 7669 89
imp 7670 1251
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 289
imp 7675 89
imp 7677 206
imp 7678 89
imp 7676 7679
imp 7680 89
imp 7681 314
imp 7682 89
imp 7683 89
imp 287 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 1170 7692
all 7693
imp 7694 89
imp 1166 7695
imp 7696 89
imp 7697 89
imp 266 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
all 7704
imp 7705 89
v n25
+ 7707 1326
= 1324 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
+ 5308 1339
= 7720 1342
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
+ 5308 1341
= 1365 7729
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 1364 7737
imp 7738 89
imp 7739 89
imp 1357 7740
imp 7741 89
imp 7742 89
imp 7728 7743
imp 7744 89
imp 7745 89
imp 7719 7746
imp 7747 89
imp 7748 89
imp 1321 7749
imp 7750 89
imp 7751 1400
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 7756 289
imp 7756 89
imp 7758 206
imp 7759 89
imp 7757 7760
imp 7761 89
imp 7762 314
imp 7763 89
imp 7764 89
imp 287 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 1306 7773
all 7774
imp 7775 89
imp 1302 7776
imp 7777 89
imp 7778 89
imp 266 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
+ 4353 1454
= 1453 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
+ 4081 1467
= 7800 1470
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
+ 4081 1469
= 1495 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 1493 7817
imp 7818 89
imp 7819 89
imp 1490 7820
imp 7821 89
imp 7822 89
imp 7808 7823
imp 7824 89
imp 7825 89
imp 7799 7826
imp 7827 89
imp 7828 89
imp 1451 7829
imp 7830 89
imp 7831 1526
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 289
imp 7836 89
imp 7838 206
imp 7839 89
imp 7837 7840
imp 7841 89
imp 7842 1539
imp 7843 89
imp 7844 89
imp 7787 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7706 7853
all 7854
all 7855
all 7856
spec 1555 981 3161
spec 7857 976 7858
spec 7626 2732 7859
spec 7422 614 7860
spec 7298 142 7861
mp 7184 7862 3161
+ 614 142
+ 7864 127
= 278 7865
+ 621 278
+ 7867 142
= 614 7868
imp 2858 5046
all 7870
imp 7871 89
imp 4525 7872
imp 7873 89
imp 7874 89
imp 266 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
= 981 995
imp 7884 289
imp 7884 89
imp 7886 206
imp 7887 89
imp 7885 7888
imp 7889 89
= 621 8
imp 7891 89
imp 7890 7892
imp 7893 89
imp 7894 89
imp 7883 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
s 3795
* 7903 5
s 7904
= 3431 7905
imp 7906 89
all 7907
imp 7908 89
* 1 7905
+ 7910 792
= 17 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7909 7916
imp 7917 89
imp 3623 4569
all 7919
imp 7920 89
imp 7918 7921
imp 7922 89
imp 7923 89
imp 266 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
s 3615
* 7933 5
s 7934
= 767 7935
imp 7936 89
all 7937
imp 7938 89
* 1 7935
+ 7940 127
= 17 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7939 7946
imp 7947 89
imp 2954 4788
all 7949
imp 7950 89
imp 7948 7951
imp 7952 89
imp 7953 89
imp 266 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
all 7960
imp 7961 89
* 3940 5
s 7963
= 664 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 142
= 17 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
= 17 2822
imp 7978 289
imp 7978 89
imp 7980 206
imp 7981 89
imp 7979 7982
imp 7983 89
imp 7984 314
imp 7985 89
imp 7986 89
imp 287 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 3862 7995
all 7996
imp 7997 89
imp 7977 7998
imp 7999 89
imp 8000 89
imp 266 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
= 995 998
imp 8010 289
imp 8010 89
imp 8012 206
imp 8013 89
imp 8011 8014
imp 8015 89
imp 8016 1539
imp 8017 89
imp 8018 89
imp 8009 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 7962 8027
imp 1170 5046
all 8029
imp 8030 89
imp 1166 8031
imp 8032 89
imp 8033 89
imp 266 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
= 17 3828
imp 8043 289
imp 8043 89
imp 8045 206
imp 8046 89
imp 8044 8047
imp 8048 89
imp 8049 314
imp 8050 89
imp 8051 89
imp 287 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 1306 8060
all 8061
imp 8062 89
imp 1302 8063
imp 8064 89
imp 8065 89
imp 266 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
= 127 1188
imp 8075 289
imp 8075 89
imp 8077 206
imp 8078 89
imp 8076 8079
imp 8080 89
imp 8081 1539
imp 8082 89
imp 8083 89
imp 8074 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8042 8092
all 8093
spec 1623 976 3161
spec 8094 792 8095
spec 8028 278 8096
mp 7932 8097 3161
+ 792 614
+ 8099 278
= 621 8100
+ 976 621
+ 8102 614
= 792 8103
* 4193 5
s 8105
= 664 8106
imp 8107 89
all 8108
imp 8109 89
* 1 8106
+ 8111 142
= 17 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8110 8117
imp 8118 89
= 17 4081
imp 8120 289
imp 8120 89
imp 8122 206
imp 8123 89
imp 8121 8124
imp 8125 89
imp 8126 314
imp 8127 89
imp 8128 89
imp 287 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 4115 8137
all 8138
imp 8139 89
imp 8119 8140
imp 8141 89
imp 8142 89
imp 266 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
= 998 1322
imp 8152 289
imp 8152 89
imp 8154 206
imp 8155 89
imp 8153 8156
imp 8157 89
= 792 8
imp 8159 89
imp 8158 8160
imp 8161 89
imp 8162 89
imp 8151 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
s 2946
* 8171 5
s 8172
= 4048 8173
imp 8174 89
all 8175
imp 8176 89
* 1 8173
+ 8178 976
= 17 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8177 8184
imp 8185 89
imp 3948 7995
all 8187
imp 8188 89
imp 8186 8189
imp 8190 89
imp 8191 89
imp 266 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
s 3940
* 8201 5
s 8202
= 767 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 127
= 17 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
imp 4201 8060
all 8217
imp 8218 89
imp 8216 8219
imp 8220 89
imp 8221 89
imp 266 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
* 4465 5
s 8231
= 664 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 142
= 17 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
= 17 4353
imp 8246 289
imp 8246 89
imp 8248 206
imp 8249 89
imp 8247 8250
imp 8251 89
imp 8252 314
imp 8253 89
imp 8254 89
imp 287 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 4387 8263
all 8264
imp 8265 89
imp 8245 8266
imp 8267 89
imp 8268 89
imp 266 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
= 1188 1325
imp 8278 289
imp 8278 89
imp 8280 206
imp 8281 89
imp 8279 8282
imp 8283 89
imp 8284 1539
imp 8285 89
imp 8286 89
imp 8277 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8230 8295
imp 1170 8137
all 8297
imp 8298 89
imp 1166 8299
imp 8300 89
imp 8301 89
imp 266 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
= 17 4608
imp 8311 289
imp 8311 89
imp 8313 206
imp 8314 89
imp 8312 8315
imp 8316 89
imp 8317 314
imp 8318 89
imp 8319 89
imp 287 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 1306 8328
all 8329
imp 8330 89
imp 1302 8331
imp 8332 89
imp 8333 89
imp 266 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
= 127 2819
imp 8343 289
imp 8343 89
imp 8345 206
imp 8346 89
imp 8344 8347
imp 8348 89
imp 8349 1539
imp 8350 89
imp 8351 89
imp 8342 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8310 8360
all 8361
spec 1623 998 3161
spec 8362 981 8363
spec 8296 614 8364
mp 8200 8365 3161
+ 981 792
+ 8367 621
= 976 8368
+ 995 976
+ 8370 792
= 981 8371
+ 1 981
+ 8373 976
= 995 8374
+ 621 614
refl 995
law 8377
subst 1315 995 8376 3161 8378
+ 792 621
+ 8380 981
+ 8381 976
= 1 8382
+ 278 142
refl 981
law 8385
subst 6393 981 8384 3161 8386
+ 614 278
+ 8380 1
+ 8389 976
= 8388 8390
refl 976
law 8392
subst 1179 976 1727 3161 8393
+ 8380 877
+ 8395 1
= 8388 8396
refl 792
law 8398
subst 987 792 8 3161 8399
+ 1 278
+ 8395 18
= 8401 8402
+ 621 127
+ 8404 5
= 1 614
= 2650 8106
imp 8407 89
all 8408
imp 8409 89
+ 8111 614
= 17 8411
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 8410 8416
imp 8417 89
imp 4115 8060
all 8419
imp 8420 89
imp 8418 8421
imp 8422 89
imp 8423 89
imp 266 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
= 3431 8106
imp 8433 89
all 8434
imp 8435 89
+ 8111 792
= 17 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
= 975 4880
imp 8445 89
all 8446
imp 8447 89
= 59 5120
imp 8449 89
all 8450
imp 8451 89
= 1 4880
imp 986 8453
imp 8452 8454
all 8455
imp 8456 89
imp 8448 8457
imp 8458 89
* 5308 5
+ 994 8460
* 5308 1
+ 7707 8462
= 8461 8463
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
+ 5308 7474
+ 0 7476
= 8475 8476
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
= 664 4880
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 477 8489
imp 8490 89
= 7 4880
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 348 8496
imp 8497 89
+ 1038 7474
= 8499 7477
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8498 8507
imp 8508 89
imp 8509 89
imp 8491 8510
imp 8511 89
imp 8512 89
imp 8484 8513
imp 8514 89
imp 8515 89
imp 8474 8516
imp 8517 89
imp 8518 89
imp 8459 8519
imp 8520 89
s 4608
= 664 8522
imp 8523 89
all 8524
imp 8525 89
= 7 8522
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8526 8531
imp 8532 89
imp 8533 89
imp 8521 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 289
imp 8539 89
imp 8541 206
imp 8542 89
imp 8540 8543
imp 8544 89
imp 8545 314
imp 8546 89
imp 8547 89
imp 287 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
imp 4115 8556
all 8557
imp 8558 89
imp 8444 8559
imp 8560 89
imp 8561 89
imp 266 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
= 7089 8106
imp 8571 89
all 8572
imp 8573 89
+ 8111 981
= 17 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
imp 7502 7510
imp 8583 89
imp 8584 89
imp 8521 8585
imp 8586 89
imp 8587 89
all 8588
imp 8589 89
imp 8590 289
imp 8590 89
imp 8592 206
imp 8593 89
imp 8591 8594
imp 8595 89
imp 8596 314
imp 8597 89
imp 8598 89
imp 287 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 4115 8607
all 8608
imp 8609 89
imp 8582 8610
imp 8611 89
imp 8612 89
imp 266 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
= 7237 8232
imp 8622 89
all 8623
imp 8624 89
+ 8237 995
= 17 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
= 975 5120
imp 8634 89
all 8635
imp 8636 89
= 59 5308
imp 8638 89
all 8639
imp 8640 89
= 1 5120
imp 986 8642
imp 8641 8643
all 8644
imp 8645 89
imp 8637 8646
imp 8647 89
* 7707 5
+ 994 8649
v n26
* 7707 1
+ 8651 8652
= 8650 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
+ 7707 8460
+ 0 8462
= 8665 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
= 664 5120
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 477 8679
imp 8680 89
= 7 5120
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 348 8686
imp 8687 89
+ 1038 8460
= 8689 8463
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8688 8697
imp 8698 89
imp 8699 89
imp 8681 8700
imp 8701 89
imp 8702 89
imp 8674 8703
imp 8704 89
imp 8705 89
imp 8664 8706
imp 8707 89
imp 8708 89
imp 8648 8709
imp 8710 89
imp 8488 8496
imp 8712 89
imp 8713 89
imp 8711 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 289
imp 8719 89
imp 8721 206
imp 8722 89
imp 8720 8723
imp 8724 89
imp 8725 314
imp 8726 89
imp 8727 89
imp 287 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 4387 8736
all 8737
imp 8738 89
imp 8633 8739
imp 8740 89
imp 8741 89
imp 266 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
= 4048 8232
imp 8751 89
all 8752
imp 8753 89
+ 8237 976
= 17 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8754 8760
imp 8761 89
s 4880
= 664 8763
imp 8764 89
all 8765
imp 8766 89
= 7 8763
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8767 8772
imp 8773 89
imp 8774 89
imp 8711 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 289
imp 8780 89
imp 8782 206
imp 8783 89
imp 8781 8784
imp 8785 89
imp 8786 314
imp 8787 89
imp 8788 89
imp 287 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 4387 8797
all 8798
imp 8799 89
imp 8762 8800
imp 8801 89
imp 8802 89
imp 266 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
= 2638 8232
imp 8812 89
all 8813
imp 8814 89
+ 8237 621
= 17 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8815 8821
imp 8822 89
imp 4387 8137
all 8824
imp 8825 89
imp 8823 8826
imp 8827 89
imp 8828 89
imp 266 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
= 767 8232
imp 8838 89
all 8839
imp 8840 89
+ 8237 127
= 17 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8841 8847
imp 8848 89
imp 8849 8266
imp 8850 89
imp 8851 89
imp 266 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
+ 792 142
+ 8861 1
= 614 8862
imp 8860 8863
imp 8837 8864
imp 8811 8865
imp 8750 8866
+ 3615 1
* 4708 5
s 8869
= 8868 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 998
= 17 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
= 975 5308
imp 8884 89
all 8885
imp 8886 89
= 59 7707
imp 8888 89
all 8889
imp 8890 89
= 1 5308
imp 986 8892
imp 8891 8893
all 8894
imp 8895 89
imp 8887 8896
imp 8897 89
* 8651 5
+ 994 8899
v n27
* 8651 1
+ 8901 8902
= 8900 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
+ 8651 8649
+ 0 8652
= 8915 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
= 664 5308
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
imp 477 8929
imp 8930 89
= 7 5308
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 348 8936
imp 8937 89
+ 1038 8649
= 8939 8653
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8938 8947
imp 8948 89
imp 8949 89
imp 8931 8950
imp 8951 89
imp 8952 89
imp 8924 8953
imp 8954 89
imp 8955 89
imp 8914 8956
imp 8957 89
imp 8958 89
imp 8898 8959
imp 8960 89
imp 8678 8686
imp 8962 89
imp 8963 89
imp 8961 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 289
imp 8969 89
imp 8971 206
imp 8972 89
imp 8970 8973
imp 8974 89
imp 8975 314
imp 8976 89
imp 8977 89
imp 287 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
all 8984
imp 8985 89
imp 4642 8986
all 8987
imp 8988 89
imp 8883 8989
imp 8990 89
imp 8991 89
imp 266 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
= 7089 8870
imp 9001 89
all 9002
imp 9003 89
+ 8875 981
= 17 9005
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9004 9010
imp 9011 89
s 5120
= 664 9013
imp 9014 89
all 9015
imp 9016 89
= 7 9013
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9017 9022
imp 9023 89
imp 9024 89
imp 8961 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 9030 289
imp 9030 89
imp 9032 206
imp 9033 89
imp 9031 9034
imp 9035 89
imp 9036 314
imp 9037 89
imp 9038 89
imp 287 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 4642 9047
all 9048
imp 9049 89
imp 9012 9050
imp 9051 89
imp 9052 89
imp 266 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
= 664 8870
imp 9062 89
all 9063
imp 9064 89
+ 8875 142
= 17 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9065 9071
imp 9072 89
imp 4642 8263
all 9074
imp 9075 89
imp 9073 9076
imp 9077 89
imp 9078 89
imp 266 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
= 767 8870
imp 9088 89
all 9089
imp 9090 89
+ 8875 127
= 17 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9091 9097
imp 9098 89
imp 4642 8328
all 9100
imp 9101 89
imp 9099 9102
imp 9103 89
imp 9104 89
imp 266 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
+ 976 5
+ 9114 1
= 621 9115
imp 9113 9116
imp 9087 9117
imp 9061 9118
imp 9000 9119
all 9120
+ 2946 1
* 4980 5
s 9123
= 9122 9124
imp 9125 89
all 9126
imp 9127 89
* 1 9124
+ 9129 1188
= 17 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 9128 9135
imp 9136 89
= 975 7707
imp 9138 89
all 9139
imp 9140 89
= 59 8651
imp 9142 89
all 9143
imp 9144 89
= 1 7707
imp 986 9146
imp 9145 9147
all 9148
imp 9149 89
imp 9141 9150
imp 9151 89
* 8901 5
+ 994 9153
v n28
* 8901 1
+ 9155 9156
= 9154 9157
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
+ 8901 8899
+ 0 8902
= 9169 9170
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
= 664 7707
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 477 9183
imp 9184 89
= 7 7707
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 348 9190
imp 9191 89
+ 1038 8899
= 9193 8903
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9192 9201
imp 9202 89
imp 9203 89
imp 9185 9204
imp 9205 89
imp 9206 89
imp 9178 9207
imp 9208 89
imp 9209 89
imp 9168 9210
imp 9211 89
imp 9212 89
imp 9152 9213
imp 9214 89
imp 8928 8936
imp 9216 89
imp 9217 89
imp 9215 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
imp 9223 289
imp 9223 89
imp 9225 206
imp 9226 89
imp 9224 9227
imp 9228 89
imp 9229 314
imp 9230 89
imp 9231 89
imp 287 9232
imp 9233 89
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
imp 4914 9240
all 9241
imp 9242 89
imp 9137 9243
imp 9244 89
imp 9245 89
imp 266 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
= 1483 9124
imp 9255 89
all 9256
imp 9257 89
+ 9129 278
= 17 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 9258 9264
imp 9265 89
s 5308
= 664 9267
imp 9268 89
all 9269
imp 9270 89
= 7 9267
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9271 9276
imp 9277 89
imp 9278 89
imp 9215 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 289
imp 9284 89
imp 9286 206
imp 9287 89
imp 9285 9288
imp 9289 89
imp 9290 314
imp 9291 89
imp 9292 89
imp 287 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 4914 9301
all 9302
imp 9303 89
imp 9266 9304
imp 9305 89
imp 9306 89
imp 266 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
= 664 9124
imp 9316 89
all 9317
imp 9318 89
+ 9129 142
= 17 9320
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
imp 9319 9325
imp 9326 89
imp 4914 8328
all 9328
imp 9329 89
imp 9327 9330
imp 9331 89
imp 9332 89
imp 266 9333
imp 9334 89
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
= 767 9124
imp 9342 89
all 9343
imp 9344 89
+ 9129 127
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
= 17 4880
imp 9354 289
imp 9354 89
imp 9356 206
imp 9357 89
imp 9355 9358
imp 9359 89
imp 9360 314
imp 9361 89
imp 9362 89
imp 287 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
all 9369
imp 9370 89
imp 4914 9371
all 9372
imp 9373 89
imp 9353 9374
imp 9375 89
imp 9376 89
imp 266 9377
imp 9378 89
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
all 9383
imp 9384 89
+ 981 5
+ 9386 1
= 17 9387
imp 9385 9388
imp 9341 9389
imp 9315 9390
imp 9254 9391
all 9392
all 9393
* 7313 5
s 9395
= 2650 9396
imp 9397 89
all 9398
imp 9399 89
* 1 9396
+ 9401 614
= 17 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9400 9407
imp 9408 89
= 975 8651
imp 9410 89
all 9411
imp 9412 89
= 59 8901
imp 9414 89
all 9415
imp 9416 89
= 1 8651
imp 986 9418
imp 9417 9419
all 9420
imp 9421 89
imp 9413 9422
imp 9423 89
* 9155 5
+ 994 9425
v n29
* 9155 1
+ 9427 9428
= 9426 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
+ 9155 9153
+ 0 9156
= 9441 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
= 664 8651
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 477 9455
imp 9456 89
= 7 8651
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 348 9462
imp 9463 89
+ 1038 9153
= 9465 9157
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9464 9473
imp 9474 89
imp 9475 89
imp 9457 9476
imp 9477 89
imp 9478 89
imp 9450 9479
imp 9480 89
imp 9481 89
imp 9440 9482
imp 9483 89
imp 9484 89
imp 9424 9485
imp 9486 89
imp 9182 9190
imp 9488 89
imp 9489 89
imp 9487 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 289
imp 9495 89
imp 9497 206
imp 9498 89
imp 9496 9499
imp 9500 89
imp 9501 314
imp 9502 89
imp 9503 89
imp 287 9504
imp 9505 89
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 5154 9512
all 9513
imp 9514 89
imp 9409 9515
imp 9516 89
imp 9517 89
imp 266 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
= 1483 9396
imp 9527 89
all 9528
imp 9529 89
+ 9401 278
= 17 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
s 7707
= 664 9539
imp 9540 89
all 9541
imp 9542 89
= 7 9539
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9543 9548
imp 9549 89
imp 9550 89
imp 9487 9551
imp 9552 89
imp 9553 89
all 9554
imp 9555 89
imp 9556 289
imp 9556 89
imp 9558 206
imp 9559 89
imp 9557 9560
imp 9561 89
imp 9562 314
imp 9563 89
imp 9564 89
imp 287 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 5154 9573
all 9574
imp 9575 89
imp 9538 9576
imp 9577 89
imp 9578 89
imp 266 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
= 664 9396
imp 9588 89
all 9589
imp 9590 89
+ 9401 142
= 17 9592
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 9591 9597
imp 9598 89
imp 5154 9371
all 9600
imp 9601 89
imp 9599 9602
imp 9603 89
imp 9604 89
imp 266 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
= 767 9396
imp 9614 89
all 9615
imp 9616 89
+ 9401 127
= 17 9618
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
imp 9617 9623
imp 9624 89
= 17 5120
imp 9626 289
imp 9626 89
imp 9628 206
imp 9629 89
imp 9627 9630
imp 9631 89
imp 9632 314
imp 9633 89
imp 9634 89
imp 287 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 5154 9643
all 9644
imp 9645 89
imp 9625 9646
imp 9647 89
imp 9648 89
imp 266 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 2772
imp 9613 9658
imp 9587 9659
imp 9526 9660
all 9661
all 9662
all 9663
spec 9664 621 3161
spec 9394 278 9665
spec 9121 127 9666
spec 8867 5 9667
mp 8621 9668 3161
mp 8570 9669 3161
mp 8432 9670 3161
mp 8151 9671 3161
refl 278
law 9673
subst 8406 278 8405 9672 9674
+ 8861 17
+ 9676 1
= 9677 8402
+ 614 17
+ 9679 1
= 998 1188
imp 9681 2750
imp 9681 89
imp 9683 1847
imp 9684 89
imp 9682 9685
imp 9686 89
= 246 1322
imp 9688 89
all 9689
imp 9690 89
+ 3940 1
= 9692 2822
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9691 9697
imp 9698 89
* 1325 17
+ 9700 4079
= 9701 4083
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 4390 9709
imp 9710 89
imp 9711 89
imp 9699 9712
imp 9713 89
imp 9714 89
imp 4376 9715
imp 9716 89
imp 9717 89
imp 4366 9718
imp 9719 89
imp 9720 89
imp 4350 9721
imp 9722 89
= 9692 4465
imp 9724 89
all 9725
imp 9726 89
imp 9727 4474
imp 9728 89
imp 9729 89
imp 9723 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
= 142 51
imp 9735 9736
imp 9735 89
= 142 0
imp 9738 9739
imp 9740 89
imp 9737 9741
imp 9742 89
= 9692 2819
imp 9744 89
all 9745
imp 9746 89
imp 9747 4116
imp 9748 89
imp 9749 89
imp 9723 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
= 614 51
imp 9755 9756
imp 9755 89
= 614 0
imp 9758 9759
imp 9760 89
imp 9757 9761
imp 9762 89
= 9692 1325
imp 9764 89
all 9765
imp 9766 89
= 246 1325
imp 9768 89
all 9769
imp 9770 89
+ 4193 1
= 9772 2819
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9771 9777
imp 9778 89
imp 9747 89
imp 9691 9780
imp 9781 89
* 2819 1325
+ 9783 3826
= 9784 3830
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9782 9792
imp 9793 89
imp 9794 89
imp 9779 9795
imp 9796 89
imp 9797 89
imp 4104 9798
imp 9799 89
imp 9800 89
imp 4094 9801
imp 9802 89
imp 9803 89
imp 4078 9804
imp 9805 89
= 246 2819
imp 9807 89
all 9808
imp 9809 89
+ 4465 1
= 9811 2822
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9810 9816
imp 9817 89
= 9772 2822
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9771 9823
imp 9824 89
* 2822 2819
+ 9826 4079
= 9827 4083
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9825 9835
imp 9836 89
imp 9837 89
imp 9818 9838
imp 9839 89
imp 9840 89
imp 4376 9841
imp 9842 89
imp 9843 89
imp 4366 9844
imp 9845 89
imp 9846 89
imp 4350 9847
imp 9848 89
= 9772 3828
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 9771 9854
imp 9855 89
* 2819 17
+ 9857 4351
= 9858 4355
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
imp 4645 9866
imp 9867 89
imp 9868 89
imp 9856 9869
imp 9870 89
imp 9871 89
imp 4631 9872
imp 9873 89
imp 9874 89
imp 4621 9875
imp 9876 89
imp 9877 89
imp 4605 9878
imp 9879 89
imp 9822 4388
imp 9881 89
imp 9882 89
imp 9880 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
= 621 51
imp 9888 9889
imp 9888 89
= 621 0
imp 9891 9892
imp 9893 89
imp 9890 9894
imp 9895 89
= 9772 4708
imp 9897 89
all 9898
imp 9899 89
imp 9900 4717
imp 9901 89
imp 9902 89
imp 9880 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
= 278 51
imp 9908 9909
imp 9908 89
= 278 0
imp 9911 9912
imp 9913 89
imp 9910 9914
imp 9915 89
= 1188 1322
imp 9917 2725
imp 9917 89
imp 9919 2049
imp 9920 89
imp 9918 9921
imp 9922 89
+ 8404 1
= 278 9924
imp 8284 9925
imp 9923 9926
imp 9916 9927
imp 9896 9928
imp 9776 9929
imp 9849 9930
imp 4350 9931
= 246 2822
imp 9933 89
all 9934
imp 9935 89
+ 4708 1
= 9937 3828
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
imp 9936 9942
imp 9943 89
= 9811 3828
imp 9945 89
all 9946
imp 9947 89
imp 9948 89
imp 9810 9949
imp 9950 89
* 3828 2822
+ 9952 4351
= 9953 4355
imp 9954 89
all 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9951 9961
imp 9962 89
imp 9963 89
imp 9944 9964
imp 9965 89
imp 9966 89
imp 4631 9967
imp 9968 89
imp 9969 89
imp 4621 9970
imp 9971 89
imp 9972 89
imp 4605 9973
imp 9974 89
= 9811 4081
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 9810 9980
imp 9981 89
* 2822 17
+ 9983 4606
= 9984 4610
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 89
imp 4917 9992
imp 9993 89
imp 9994 89
imp 9982 9995
imp 9996 89
imp 9997 89
imp 4903 9998
imp 9999 89
imp 10000 89
imp 4893 10001
imp 10002 89
imp 10003 89
imp 4877 10004
imp 10005 89
imp 9948 4643
imp 10007 89
imp 10008 89
imp 10006 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
= 792 51
imp 10014 10015
imp 10014 89
= 792 0
imp 10017 10018
imp 10019 89
imp 10016 10020
imp 10021 89
= 9811 4980
imp 10023 89
all 10024
imp 10025 89
imp 10026 4989
imp 10027 89
imp 10028 89
imp 10006 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 9756
imp 10034 89
imp 10036 9759
imp 10037 89
imp 10035 10038
imp 10039 89
= 1322 1325
imp 10041 2758
imp 10041 89
imp 10043 1867
imp 10044 89
imp 10042 10045
imp 10046 89
= 1322 2819
imp 10048 289
imp 10048 89
imp 10050 206
imp 10051 89
imp 10049 10052
imp 10053 89
+ 792 5
+ 10055 1
= 614 10056
imp 10054 10057
imp 10047 10058
imp 10040 10059
imp 10022 10060
imp 9815 10061
imp 9975 10062
imp 4605 10063
all 10064
= 246 3828
imp 10066 89
all 10067
imp 10068 89
+ 4980 1
= 10070 4081
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 10069 10075
imp 10076 89
= 9937 4081
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 9936 10082
imp 10083 89
* 4081 3828
+ 10085 4606
= 10086 4610
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10084 10094
imp 10095 89
imp 10096 89
imp 10077 10097
imp 10098 89
imp 10099 89
imp 4903 10100
imp 10101 89
imp 10102 89
imp 4893 10103
imp 10104 89
imp 10105 89
imp 4877 10106
imp 10107 89
= 9937 4353
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 9936 10113
imp 10114 89
* 3828 17
+ 10116 4878
= 10117 4882
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
imp 5157 10125
imp 10126 89
imp 10127 89
imp 10115 10128
imp 10129 89
imp 10130 89
imp 5143 10131
imp 10132 89
imp 10133 89
imp 5133 10134
imp 10135 89
imp 10136 89
imp 5117 10137
imp 10138 89
imp 10081 4915
imp 10140 89
imp 10141 89
imp 10139 10142
imp 10143 89
imp 10144 89
all 10145
imp 10146 89
= 976 51
imp 10147 10148
imp 10147 89
= 976 0
imp 10150 10151
imp 10152 89
imp 10149 10153
imp 10154 89
= 9937 7313
imp 10156 89
all 10157
imp 10158 89
imp 10159 7322
imp 10160 89
imp 10161 89
imp 10139 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 10167 2750
imp 10167 89
imp 10169 1847
imp 10170 89
imp 10168 10171
imp 10172 89
= 1325 2819
imp 10174 2758
imp 10174 89
imp 10176 1867
imp 10177 89
imp 10175 10178
imp 10179 89
= 1325 2822
imp 10181 289
imp 10181 89
imp 10183 206
imp 10184 89
imp 10182 10185
imp 10186 89
= 17 9115
imp 10187 10188
imp 10180 10189
imp 10173 10190
imp 10155 10191
imp 9941 10192
imp 10108 10193
imp 4877 10194
all 10195
all 10196
= 246 4081
imp 10198 89
all 10199
imp 10200 89
+ 7313 1
= 10202 4353
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
= 10070 4353
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 10069 10214
imp 10215 89
* 4353 4081
+ 10217 4878
= 10218 4882
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
imp 10216 10226
imp 10227 89
imp 10228 89
imp 10209 10229
imp 10230 89
imp 10231 89
imp 5143 10232
imp 10233 89
imp 10234 89
imp 5133 10235
imp 10236 89
imp 10237 89
imp 5117 10238
imp 10239 89
= 10070 4608
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10069 10245
imp 10246 89
* 4081 17
+ 10248 5118
= 10249 5122
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
imp 7512 10257
imp 10258 89
imp 10259 89
imp 10247 10260
imp 10261 89
imp 10262 89
imp 7498 10263
imp 10264 89
imp 10265 89
imp 7488 10266
imp 10267 89
imp 10268 89
imp 7473 10269
imp 10270 89
imp 10213 5155
imp 10272 89
imp 10273 89
imp 10271 10274
imp 10275 89
imp 10276 89
all 10277
imp 10278 89
imp 10279 2725
imp 10279 89
imp 10281 2049
imp 10282 89
imp 10280 10283
imp 10284 89
s 4353
= 10070 10286
imp 10287 89
all 10288
imp 10289 89
= 7 10286
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
imp 10290 10295
imp 10296 89
imp 10297 89
imp 10271 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10303 2750
imp 10303 89
imp 10305 1847
imp 10306 89
imp 10304 10307
imp 10308 89
= 2819 2822
imp 10310 2758
imp 10310 89
imp 10312 1867
imp 10313 89
imp 10311 10314
imp 10315 89
= 2819 3828
imp 10317 289
imp 10317 89
imp 10319 206
imp 10320 89
imp 10318 10321
imp 10322 89
imp 10323 2772
imp 10316 10324
imp 10309 10325
imp 10285 10326
imp 10074 10327
imp 10240 10328
imp 5117 10329
all 10330
all 10331
all 10332
= 246 4353
imp 10334 89
all 10335
imp 10336 89
+ 10286 1
= 10338 4608
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
= 10202 4608
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10201 10350
imp 10351 89
* 4608 4353
+ 10353 5118
= 10354 5122
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10352 10362
imp 10363 89
imp 10364 89
imp 10345 10365
imp 10366 89
imp 10367 89
imp 7498 10368
imp 10369 89
imp 10370 89
imp 7488 10371
imp 10372 89
imp 10373 89
imp 7473 10374
imp 10375 89
= 2650 4880
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 2649 10381
imp 10382 89
+ 2693 7474
= 10384 7477
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 8498 10392
imp 10393 89
imp 10394 89
imp 10383 10395
imp 10396 89
imp 10397 89
imp 8484 10398
imp 10399 89
imp 10400 89
imp 8474 10401
imp 10402 89
imp 10403 89
imp 8459 10404
imp 10405 89
= 2650 4608
imp 10407 89
all 10408
imp 10409 89
imp 10410 7510
imp 10411 89
imp 10412 89
imp 10406 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 2725
imp 10418 89
imp 10420 2049
imp 10421 89
imp 10419 10422
imp 10423 89
= 2650 8522
imp 10425 89
all 10426
imp 10427 89
imp 10428 8531
imp 10429 89
imp 10430 89
imp 10406 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 2750
imp 10436 89
imp 10438 1847
imp 10439 89
imp 10437 10440
imp 10441 89
= 142 3828
imp 10443 2758
imp 10443 89
imp 10445 1867
imp 10446 89
imp 10444 10447
imp 10448 89
= 142 4081
imp 10450 289
imp 10450 89
imp 10452 206
imp 10453 89
imp 10451 10454
imp 10455 89
imp 10456 2772
imp 10449 10457
imp 10442 10458
imp 10424 10459
imp 10206 10460
imp 10376 10461
imp 7473 10462
all 10463
all 10464
all 10465
all 10466
= 246 4608
imp 10468 89
all 10469
imp 10470 89
+ 8522 1
= 10472 4880
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10471 10477
imp 10478 89
* 4880 621
+ 10480 7474
= 10481 7477
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10383 10489
imp 10490 89
imp 10491 89
imp 10479 10492
imp 10493 89
imp 10494 89
imp 8484 10495
imp 10496 89
imp 10497 89
imp 8474 10498
imp 10499 89
imp 10500 89
imp 8459 10501
imp 10502 89
= 2650 5120
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 2649 10508
imp 10509 89
+ 2693 8460
= 10511 8463
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 8688 10519
imp 10520 89
imp 10521 89
imp 10510 10522
imp 10523 89
imp 10524 89
imp 8674 10525
imp 10526 89
imp 10527 89
imp 8664 10528
imp 10529 89
imp 10530 89
imp 8648 10531
imp 10532 89
imp 10380 8496
imp 10534 89
imp 10535 89
imp 10533 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 2725
imp 10541 89
imp 10543 2049
imp 10544 89
imp 10542 10545
imp 10546 89
= 2650 8763
imp 10548 89
all 10549
imp 10550 89
imp 10551 8772
imp 10552 89
imp 10553 89
imp 10533 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 2750
imp 10559 89
imp 10561 1847
imp 10562 89
imp 10560 10563
imp 10564 89
= 142 4353
imp 10566 289
imp 10566 89
imp 10568 206
imp 10569 89
imp 10567 10570
imp 10571 89
imp 10572 2772
imp 2764 10573
imp 10565 10574
imp 10547 10575
imp 10410 10576
imp 10503 10577
imp 8459 10578
all 10579
all 10580
all 10581
all 10582
all 10583
= 2638 5120
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 2636 10589
imp 10590 89
+ 2658 8460
= 10592 8463
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10510 10600
imp 10601 89
imp 10602 89
imp 10591 10603
imp 10604 89
imp 10605 89
imp 8674 10606
imp 10607 89
imp 10608 89
imp 8664 10609
imp 10610 89
imp 10611 89
imp 8648 10612
imp 10613 89
= 2650 5308
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 2649 10619
imp 10620 89
+ 2693 8649
= 10622 8653
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 8938 10630
imp 10631 89
imp 10632 89
imp 10621 10633
imp 10634 89
imp 10635 89
imp 8924 10636
imp 10637 89
imp 10638 89
imp 8914 10639
imp 10640 89
imp 10641 89
imp 8898 10642
imp 10643 89
imp 10644 2719
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
imp 10649 2725
imp 10649 89
imp 10651 2049
imp 10652 89
imp 10650 10653
imp 10654 89
imp 10644 2744
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 2750
imp 10660 89
imp 10662 1847
imp 10663 89
imp 10661 10664
imp 10665 89
imp 10666 2774
imp 10655 10667
imp 2685 10668
imp 10614 10669
imp 8648 10670
all 10671
all 10672
all 10673
all 10674
all 10675
all 10676
+ 8901 1014
= 2611 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
+ 8651 1452
= 10690 2624
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
+ 8651 1454
= 2659 10699
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 2657 10707
imp 10708 89
imp 10709 89
imp 2645 10710
imp 10711 89
imp 10712 89
imp 10698 10713
imp 10714 89
imp 10715 89
imp 10689 10716
imp 10717 89
imp 10718 89
imp 2610 10719
imp 10720 89
+ 9155 999
= 997 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
+ 8901 1012
= 10734 1015
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
= 2694 10678
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 1037 10750
imp 10751 89
imp 10752 89
imp 2692 10753
imp 10754 89
imp 10755 89
imp 10742 10756
imp 10757 89
imp 10758 89
imp 10733 10759
imp 10760 89
imp 10761 89
imp 993 10762
imp 10763 89
imp 10764 2719
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 10769 2725
imp 10769 89
imp 10771 2049
imp 10772 89
imp 10770 10773
imp 10774 89
imp 10764 2744
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 2750
imp 10780 89
imp 10782 1847
imp 10783 89
imp 10781 10784
imp 10785 89
imp 10786 2774
imp 10775 10787
imp 2685 10788
imp 10721 10789
imp 2610 10790
all 10791
all 10792
all 10793
all 10794
all 10795
all 10796
all 10797
spec 2787 2819 3161
spec 10798 1325 10799
spec 10677 1322 10800
spec 10584 1188 10801
spec 10467 998 10802
spec 10333 614 10803
spec 10197 142 10804
spec 10065 17 10805
spec 9932 1 10806
mp 4078 10807 3161
mp 9806 10808 3161
mp 9767 10809 3161
mp 9763 10810 3161
mp 9743 10811 3161
mp 9687 10812 3161
mp 8158 10813 3161
subst 2428 142 9680 10814 5716
+ 9676 8405
= 10816 1
+ 614 621
+ 127 10818
+ 17 10819
+ 5 10820
+ 1 10821
+ 8376 1727
+ 10823 8
= 1 8402
= 8402 1
+ 10820 13
+ 621 792
+ 142 10828
+ 127 10829
+ 5 17
+ 10830 10831
= 10832 1
+ 5 10819
+ 1 10834
+ 17 10835
+ 17 10829
+ 5 10837
+ 127 10838
= 10839 1
+ 17 10834
+ 1 10841
+ 127 10837
+ 5 10843
= 10844 8
+ 127 25
+ 17 128
= 10846 10847
+ 142 8
+ 5 143
= 10849 10850
all 10851
spec 34 17 3161
spec 10852 5 10853
spec 10848 10819 10854
refl 10842
law 10856
subst 10845 10841 10821 10855 10857
+ 127 8
+ 5 128
= 10859 10860
spec 10852 1 10853
spec 10861 10834 10862
subst 10840 10842 10822 10858 10863
+ 10819 13
+ 17 10865
+ 10829 10831
+ 127 10867
= 10868 128
= 10867 1
+ 5 10818
+ 1 10871
+ 127 10872
+ 17 10828
+ 5 10874
+ 142 10875
= 10876 1
+ 127 10871
+ 1 10878
+ 142 10874
+ 5 10880
= 10881 8
+ 142 25
+ 17 143
= 10883 10884
spec 3486 5 3487
spec 10885 10818 10886
refl 10879
law 10888
subst 10882 10878 10834 10887 10889
spec 3486 1 3487
spec 10851 10871 10891
subst 10877 10879 10835 10890 10892
+ 10818 13
+ 127 10894
+ 10828 10831
+ 142 10896
= 10897 143
= 10896 1
+ 5 621
+ 1 10900
+ 614 10901
+ 17 792
+ 5 10903
+ 621 10904
= 10905 1
+ 614 10900
+ 1 10907
+ 621 10903
+ 5 10909
= 10910 8
+ 621 25
+ 17 3316
= 10912 10913
+ 792 8
+ 5 3348
= 10915 10916
all 10917
spec 34 614 3161
spec 10918 5 10919
spec 10914 621 10920
refl 10908
law 10922
subst 10911 10907 10871 10921 10923
+ 621 8
+ 5 3316
= 10925 10926
spec 10918 1 10919
spec 10927 10900 10928
subst 10906 10908 10872 10924 10929
+ 621 13
+ 614 10931
+ 792 10831
+ 621 10933
= 10934 3316
= 10933 1
+ 621 5
+ 1 10937
+ 792 17
+ 5 10939
= 10940 8
+ 1 792
= 3348 10942
spec 15 621 3161
spec 10943 5 10944
refl 10938
law 10946
subst 10941 10937 10900 10945 10947
+ 976 8
+ 976 1
+ 5 10950
= 10949 10951
all 10952
spec 34 621 3161
spec 10953 1 10954
spec 10917 5 10955
subst 10936 10938 10901 10948 10956
refl 10932
law 10958
subst 10935 10931 10901 10957 10959
+ 10828 1
+ 621 3348
= 10961 10962
= 10056 10915
all 10964
spec 23 614 3161
spec 10965 621 10966
spec 10963 13 10967
subst 10899 10932 10902 10960 10968
subst 10899 10902 10872 10930 10969
refl 10895
law 10971
subst 10898 10894 10872 10970 10972
+ 10829 1
+ 142 10961
= 10974 10975
= 4041 3482
all 10977
spec 23 127 3161
spec 10978 10818 10979
spec 10976 13 10980
subst 10870 10895 10873 10973 10981
subst 10870 10873 10835 10893 10982
refl 10866
law 10984
subst 10869 10865 10835 10983 10985
+ 10830 1
+ 127 10974
= 10987 10988
+ 142 5
+ 10990 1
= 10991 10849
all 10992
spec 23 17 3161
spec 10993 10819 10994
spec 10989 13 10995
subst 10833 10866 10836 10986 10996
subst 10833 10836 10822 10864 10997
+ 10820 8
+ 10830 18
= 11000 10987
= 25 42
spec 15 5 3161
spec 11002 1 11003
refl 10999
law 11005
subst 11001 8 13 11004 11006
+ 1 18
= 8402 11008
= 8395 1
+ 10818 1671
+ 127 142
+ 10828 11012
= 11013 1
+ 127 621
+ 17 11015
+ 614 11016
+ 142 792
+ 127 11018
+ 621 11019
= 11020 1
+ 614 11015
+ 17 11022
+ 621 11018
+ 127 11024
= 11025 128
+ 621 143
+ 142 3316
= 11027 11028
spec 10918 127 10919
spec 11029 621 11030
refl 11023
law 11032
subst 11026 11022 10819 11031 11033
+ 621 128
+ 127 3316
= 11035 11036
spec 10918 17 10919
spec 11037 11015 11038
subst 11021 11023 10820 11034 11039
+ 621 1671
+ 614 11041
+ 792 11012
+ 621 11043
= 11044 3316
= 11043 1
+ 17 8404
+ 127 8861
= 11048 128
spec 10943 127 10944
refl 11047
law 11051
subst 11049 8404 11015 11050 11052
+ 792 128
+ 127 3348
= 11054 11055
spec 10953 17 10954
spec 11056 127 11057
subst 11046 11047 11016 11053 11058
refl 11042
law 11060
subst 11045 11041 11016 11059 11061
spec 10963 1671 10967
subst 11014 11042 11017 11062 11063
subst 11014 11017 10820 11040 11064
+ 10818 1727
+ 10828 877
= 11067 10961
spec 3473 17 3474
refl 11066
law 11070
subst 11068 1727 1671 11069 11071
+ 1 877
= 8395 11073
spec 10943 614 10944
refl 10823
law 11076
subst 11074 8376 10818 11075 11077
subst 11010 11066 11011 11072 11078
subst 11010 11011 10820 11065 11079
refl 10824
law 11081
subst 11009 10823 10820 11080 11082
subst 10826 10999 10827 11007 11083
subst 10826 10827 10822 10998 11084
subst 10825 10824 10822 11085 11082
+ 5 11015
+ 17 614
+ 1 11088
+ 11087 11089
+ 17 11018
+ 11091 11087
= 11092 1
+ 1 10820
+ 5 11094
all 10861
spec 34 5 3161
spec 11096 1 11097
spec 32 10820 11098
+ 11015 11089
+ 5 11100
+ 11018 11087
+ 17 11102
= 11103 25
= 11102 1
+ 17 10818
+ 1 11106
+ 127 11107
+ 127 10828
+ 5 11109
+ 142 11110
= 11111 1
+ 127 11106
+ 1 11113
+ 142 11109
+ 5 11115
= 11116 8
+ 142 128
+ 127 143
= 11118 11119
spec 3486 17 3487
spec 11120 10818 11121
refl 11114
law 11123
subst 11117 11113 10820 11122 11124
spec 10851 11106 10891
subst 11112 11114 11094 11125 11126
+ 621 11089
+ 127 11128
+ 792 11087
+ 142 11130
= 11131 143
= 11130 1
+ 621 11088
+ 1 11134
+ 792 11015
+ 5 11136
= 11137 8
= 11136 1
+ 17 8376
+ 127 8380
= 11141 128
refl 11140
law 11143
subst 11142 8376 10818 11075 11144
spec 11056 614 11057
subst 11139 11140 11106 11145 11146
refl 11135
law 11148
subst 11138 11134 11106 11147 11149
spec 10917 11088 10955
subst 11133 11135 11107 11150 11151
refl 11129
law 11153
subst 11132 11128 11107 11152 11154
+ 11018 1
+ 142 3348
= 11156 11157
spec 10978 621 10979
spec 11158 11089 11159
subst 11105 11129 11108 11155 11160
subst 11105 11108 11094 11127 11161
refl 11101
law 11163
subst 11104 11100 11094 11162 11164
+ 11091 1
+ 17 11156
= 11166 11167
= 174 10859
all 11169
spec 23 5 3161
spec 11170 11015 11171
spec 11168 11089 11172
subst 11093 11101 11095 11165 11173
subst 11093 11095 10822 11099 11174
+ 11087 9680
+ 11091 8405
= 11177 11166
= 8405 1
+ 11088 1
+ 11015 5
= 11181 1
+ 1 614
+ 17 11183
spec 10861 614 10862
+ 17 3311
+ 127 10937
= 11187 128
+ 1 621
= 3316 11189
spec 15 614 3161
spec 11190 1 11191
refl 11186
law 11193
subst 11188 3311 11183 11192 11194
+ 11015 1
= 11196 11036
spec 10993 614 10994
spec 11197 1 11198
subst 11182 11186 11184 11195 11199
subst 11182 11184 11089 11185 11200
= 8405 13
spec 11190 17 11191
refl 9680
law 11204
subst 11202 9679 11088 11203 11205
subst 11179 11180 11089 11201 11206
refl 11176
law 11208
subst 11178 9680 11089 11207 11209
+ 1 8405
= 10816 11211
= 9676 1
+ 11018 17
= 11214 1
+ 127 10900
spec 10885 621 10886
+ 142 10939
= 11218 143
refl 11187
law 11220
subst 11219 10937 10900 10945 11221
spec 11158 5 11159
subst 11215 11187 11216 11222 11223
subst 11215 11216 11087 11217 11224
= 9676 42
refl 8405
law 11227
subst 11226 8404 11015 11050 11228
subst 11213 11181 11087 11225 11229
+ 8405 9680
refl 11231
law 11232
subst 11212 8405 11087 11230 11233
subst 10817 11176 11090 11210 11234
subst 10817 11090 10822 11175 11235
subst 10817 10822 10824 11086 11236
subst 9678 9680 142 10815 11237
subst 8403 8405 278 9675 11238
subst 8397 8 792 8400 11239
subst 8391 1727 976 8394 11240
subst 8383 8384 981 8387 11241
subst 8375 8376 995 8379 11242
intro 11243
mp 8159 3161 3161
intro 11245
intro 11246
mp 8161 3161 11247
intro 11248
dne 11249
mp 8159 11244 11250
intro 11251
mp 8158 3161 3161
intro 11253
intro 11254
mp 8161 3161 11255
intro 11256
dne 11257
mp 8158 11252 11258
intro 11259
mp 8162 3161 3161
intro 11261
intro 11262
mp 8164 3161 11263
intro 11264
dne 11265
mp 8162 11260 11266
intro 11267
mp 8151 3161 3161
intro 11269
intro 11270
mp 8164 3161 11271
intro 11272
dne 11273
mp 8151 11268 11274
intro 11275
mp 8165 11276 3161
mp 8372 3161 11277
intro 11278
gen 11279
mp 8167 3161 11280
intro 11281
dne 11282
mp 8369 3161 11283
intro 11284
gen 11285
mp 8170 8366 11286
intro 11287
dne 11288
intro 11289
mp 7891 3161 3161
intro 11291
intro 11292
mp 7893 3161 11293
intro 11294
dne 11295
mp 7891 11290 11296
intro 11297
mp 7890 3161 3161
intro 11299
intro 11300
mp 7893 3161 11301
intro 11302
dne 11303
mp 7890 11298 11304
intro 11305
mp 7894 3161 3161
intro 11307
intro 11308
mp 7896 3161 11309
intro 11310
dne 11311
mp 7894 11306 11312
intro 11313
mp 7883 3161 3161
intro 11315
intro 11316
mp 7896 3161 11317
intro 11318
dne 11319
mp 7883 11314 11320
intro 11321
mp 7897 11322 3161
mp 8104 3161 11323
intro 11324
gen 11325
mp 7899 3161 11326
intro 11327
dne 11328
mp 8101 3161 11329
intro 11330
gen 11331
mp 7902 8098 11332
intro 11333
dne 11334
intro 11335
mp 7139 3161 3161
intro 11337
intro 11338
mp 7141 3161 11339
intro 11340
dne 11341
mp 7139 11336 11342
intro 11343
mp 7138 3161 3161
intro 11345
intro 11346
mp 7141 3161 11347
intro 11348
dne 11349
mp 7138 11344 11350
intro 11351
mp 7142 3161 3161
intro 11353
intro 11354
mp 7144 3161 11355
intro 11356
dne 11357
mp 7142 11352 11358
intro 11359
mp 7084 3161 3161
intro 11361
intro 11362
mp 7144 3161 11363
intro 11364
dne 11365
mp 7084 11360 11366
intro 11367
mp 7145 11368 3161
mp 7869 3161 11369
intro 11370
gen 11371
mp 7147 3161 11372
intro 11373
dne 11374
mp 7866 3161 11375
intro 11376
gen 11377
mp 7150 7863 11378
intro 11379
dne 11380
intro 11381
mp 6477 3161 3161
intro 11383
intro 11384
mp 6479 3161 11385
intro 11386
dne 11387
mp 6477 11382 11388
intro 11389
mp 6476 3161 3161
intro 11391
intro 11392
mp 6479 3161 11393
intro 11394
dne 11395
mp 6476 11390 11396
intro 11397
mp 6480 3161 3161
intro 11399
intro 11400
mp 6482 3161 11401
intro 11402
dne 11403
mp 6480 11398 11404
intro 11405
mp 6384 3161 3161
intro 11407
intro 11408
mp 6482 3161 11409
intro 11410
dne 11411
mp 6384 11406 11412
intro 11413
mp 6483 11414 3161
mp 7070 3161 11415
intro 11416
gen 11417
mp 6485 3161 11418
intro 11419
dne 11420
mp 7067 3161 11421
intro 11422
gen 11423
mp 6488 7065 11424
intro 11425
dne 11426
intro 11427
intro 11428
intro 11429
intro 11430
gen 11431
gen 11432
gen 11433
gen 11434
intro 11435
gen 11436
mp 6050 6370 11437
intro 11438
intro 11439
intro 11440
gen 11441
gen 11442
gen 11443
gen 11444
mp 3098 5932 11445
intro 11446
= 1 7066
= 127 17
= 142 1
mp 2753 3161 3161
intro 11451
intro 11452
mp 2755 3161 11453
intro 11454
dne 11455
= 3431 976
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 6425 11461
imp 11462 89
= 2638 976
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 2636 11468
imp 11469 89
* 976 792
+ 11471 1012
= 11472 1040
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 11470 11480
imp 11481 89
imp 11482 89
imp 11463 11483
imp 11484 89
imp 11485 89
imp 1023 11486
imp 11487 89
imp 11488 89
imp 1011 11489
imp 11490 89
imp 11491 89
imp 993 11492
imp 11493 89
imp 1445 89
imp 8406 89
= 184 981
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 344 11501
imp 11502 89
+ 466 996
= 11504 1000
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 1225 11512
imp 11513 89
imp 11514 89
imp 11503 11515
imp 11516 89
imp 11517 89
imp 1211 11518
imp 11519 89
imp 11520 89
imp 1201 11521
imp 11522 89
imp 11523 89
imp 1185 11524
imp 11525 89
= 184 3166
imp 11527 89
all 11528
imp 11529 89
imp 6508 89
imp 11530 11531
imp 11532 89
imp 11533 89
imp 11526 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 5076 1035
imp 11540 89
imp 11541 89
imp 11526 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11539 11547
imp 11496 11548
imp 11495 11549
imp 2642 11550
imp 11494 11551
imp 993 11552
= 4048 981
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 6552 11558
imp 11559 89
* 981 127
+ 11561 996
= 11562 1000
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11503 11570
imp 11571 89
imp 11572 89
imp 11560 11573
imp 11574 89
imp 11575 89
imp 1211 11576
imp 11577 89
imp 11578 89
imp 1201 11579
imp 11580 89
imp 11581 89
imp 1185 11582
imp 11583 89
imp 2604 89
= 184 995
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
imp 344 11590
imp 11591 89
+ 466 1186
= 11593 1190
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 6434 11601
imp 11602 89
imp 11603 89
imp 11592 11604
imp 11605 89
imp 11606 89
imp 6421 11607
imp 11608 89
imp 11609 89
imp 6411 11610
imp 11611 89
imp 11612 89
imp 6399 11613
imp 11614 89
= 184 3253
imp 11616 89
all 11617
imp 11618 89
imp 7170 89
imp 11619 11620
imp 11621 89
imp 11622 89
imp 11615 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11500 1223
imp 11629 89
imp 11630 89
imp 11615 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11628 11636
imp 2423 11637
imp 11585 11638
imp 5076 11639
imp 11584 11640
imp 1185 11641
all 11642
= 767 995
imp 11644 89
all 11645
imp 11646 89
imp 11647 89
imp 595 11648
imp 11649 89
+ 2000 1186
= 11651 1190
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11592 11659
imp 11660 89
imp 11661 89
imp 11650 11662
imp 11663 89
imp 11664 89
imp 6421 11665
imp 11666 89
imp 11667 89
imp 6411 11668
imp 11669 89
imp 11670 89
imp 6399 11671
imp 11672 89
= 184 998
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 344 11678
imp 11679 89
+ 466 1339
= 11681 1366
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 1364 11689
imp 11690 89
imp 11691 89
imp 11680 11692
imp 11693 89
imp 11694 89
imp 1350 11695
imp 11696 89
imp 11697 89
imp 1338 11698
imp 11699 89
imp 11700 89
imp 1321 11701
imp 11702 89
imp 11703 2500
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11703 2508
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 11708 11713
imp 2423 11714
imp 2422 11715
imp 1767 11716
imp 11673 11717
imp 6399 11718
all 11719
all 11720
+ 1325 1792
= 2242 11722
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
+ 1322 1669
= 11734 2256
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
+ 1322 1672
= 2275 11743
imp 11744 89
all 11745
imp 11746 89
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 2274 11751
imp 11752 89
imp 11753 89
imp 2271 11754
imp 11755 89
imp 11756 89
imp 11742 11757
imp 11758 89
imp 11759 89
imp 11733 11760
imp 11761 89
imp 11762 89
imp 2241 11763
imp 11764 89
+ 2819 2437
= 2436 11766
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 89
+ 1325 1789
= 11778 2451
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
= 2466 11722
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 2465 11794
imp 11795 89
imp 11796 89
imp 2462 11797
imp 11798 89
imp 11799 89
imp 11786 11800
imp 11801 89
imp 11802 89
imp 11777 11803
imp 11804 89
imp 11805 89
imp 2434 11806
imp 11807 89
imp 11808 2500
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11808 2508
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11813 11818
imp 2423 11819
imp 2422 11820
imp 1767 11821
imp 11765 11822
imp 2241 11823
all 11824
all 11825
all 11826
spec 2523 792 3161
spec 11827 621 11828
spec 11721 614 11829
spec 11643 278 11830
spec 11553 142 11831
mp 2610 11832 3161
mp 2681 11833 3161
mp 2685 11834 3161
mp 2767 11835 3161
mp 2760 11836 3161
mp 2749 11837 3161
mp 2724 3161 11838
intro 11839
mp 2752 11456 11840
subst 1848 17 0 11841 6318
mp 2728 3161 3161
intro 11843
intro 11844
mp 2730 3161 11845
intro 11846
dne 11847
mp 2727 11848 3161
subst 11450 0 17 11842 11849
mp 11449 3161 11850
intro 11851
mp 2751 3161 3161
intro 11853
intro 11854
mp 2755 3161 11855
intro 11856
dne 11857
imp 11547 11539
imp 11615 2550
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11615 2559
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
imp 11864 11869
all 11870
= 2525 11743
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 2301 11879
imp 11880 89
imp 11881 89
imp 2274 11882
imp 11883 89
imp 11884 89
imp 11742 11885
imp 11886 89
imp 11887 89
imp 11733 11888
imp 11889 89
imp 11890 89
imp 2241 11891
imp 11892 89
imp 11893 2550
imp 11894 89
imp 11895 89
all 11896
imp 11897 89
imp 11893 2559
imp 11899 89
imp 11900 89
all 11901
imp 11902 89
imp 11898 11903
all 11904
all 11905
spec 2568 792 3161
spec 11906 621 11907
spec 11871 614 11908
spec 11859 142 11909
mp 2724 11910 3161
mp 2749 11858 11911
subst 1848 17 51 11912 6318
mp 2726 3161 3161
intro 11914
intro 11915
mp 2730 3161 11916
intro 11917
dne 11918
mp 2724 11919 3161
subst 11450 51 17 11913 11920
mp 11449 3161 11921
intro 11922
mp 2727 11852 11923
intro 11924
dne 11925
subst 2235 127 17 11926 5839
subst 1848 17 127 11927 6318
= 142 3220
mp 2761 3161 3161
intro 11930
intro 11931
mp 2763 3161 11932
intro 11933
dne 11934
mp 2760 11935 3161
subst 1868 5 0 11936 3369
+ 142 0
+ 11938 1
= 142 11939
mp 2768 3161 3161
intro 11941
intro 11942
mp 2770 3161 11943
intro 11944
dne 11945
mp 2767 11946 3161
subst 2219 1 0 11947 3456
+ 11938 0
= 1 11949
+ 127 0
+ 11951 0
= 11949 1
add0 127
law 11954
= 11949 6351
refl 11952
law 11957
subst 11956 11951 127 11955 11958
subst 11953 11951 127 11955 11959
subst 11950 11952 127 11960 11958
subst 11940 0 1 11948 11961
subst 11929 0 5 11937 11962
subst 11448 127 17 11928 11963
mp 2772 3161 11964
intro 11965
imp 11547 89
subst 2428 142 278 3161 5716
+ 6435 1012
= 11969 1040
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 1037 11977
imp 11978 89
imp 11979 89
imp 11463 11980
imp 11981 89
imp 11982 89
imp 1023 11983
imp 11984 89
imp 11985 89
imp 1011 11986
imp 11987 89
imp 11988 89
imp 993 11989
imp 11990 89
imp 1070 11967
imp 11991 11992
imp 11864 89
imp 496 11994
imp 11526 11995
all 11996
= 2342 11743
imp 11998 89
all 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
+ 1188 1695
= 12009 2355
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
+ 1188 1697
= 2370 12018
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 2369 12026
imp 12027 89
imp 12028 89
imp 2366 12029
imp 12030 89
imp 12031 89
imp 12017 12032
imp 12033 89
imp 12034 89
imp 12008 12035
imp 12036 89
imp 12037 89
imp 2341 12038
imp 12039 89
imp 11898 89
imp 496 12041
imp 12040 12042
all 12043
all 12044
spec 2575 792 3161
spec 12045 621 12046
spec 11997 614 12047
spec 11993 278 12048
mp 2681 12049 3161
mp 2685 12050 3161
subst 11967 278 142 11968 12051
mp 2727 11848 12052
subst 2235 127 0 12053 5839
* 621 792
+ 12055 1452
= 12056 1455
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 2645 12064
imp 12065 89
imp 12066 89
imp 2657 12067
imp 12068 89
imp 12069 89
imp 2632 12070
imp 12071 89
imp 12072 89
imp 2622 12073
imp 12074 89
imp 12075 89
imp 2610 12076
imp 12077 89
= 2650 2637
imp 12079 89
all 12080
imp 12081 89
= 2638 2637
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
imp 12082 12087
imp 12088 89
imp 12089 89
imp 12078 12090
imp 12091 89
+ 4839 1012
= 12093 1040
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 1037 12101
imp 12102 89
imp 12103 89
imp 11470 12104
imp 12105 89
imp 12106 89
imp 1023 12107
imp 12108 89
imp 12109 89
imp 1011 12110
imp 12111 89
imp 12112 89
imp 993 12113
imp 12114 89
= 2638 2732
imp 12116 89
all 12117
imp 12118 89
imp 12119 2741
imp 12120 89
imp 12121 89
imp 12115 12122
imp 12123 89
imp 12124 89
spec 12125 614 3161
* 17 976
+ 12127 1012
= 12128 1040
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 11463 12136
imp 12137 89
imp 12138 89
imp 1037 12139
imp 12140 89
imp 12141 89
imp 1023 12142
imp 12143 89
imp 12144 89
imp 1011 12145
imp 12146 89
imp 12147 89
imp 993 12148
imp 12149 89
imp 11991 12150
+ 2142 996
= 12152 1000
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
imp 11503 12160
imp 12161 89
imp 12162 89
imp 1225 12163
imp 12164 89
imp 12165 89
imp 1211 12166
imp 12167 89
imp 12168 89
imp 1201 12169
imp 12170 89
imp 12171 89
imp 1185 12172
imp 12173 89
imp 11526 12174
all 12175
= 2394 12018
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 2366 12184
imp 12185 89
imp 12186 89
imp 2369 12187
imp 12188 89
imp 12189 89
imp 12017 12190
imp 12191 89
imp 12192 89
imp 12008 12193
imp 12194 89
imp 12195 89
imp 2341 12196
imp 12197 89
imp 12040 12198
all 12199
all 12200
spec 2420 792 3161
spec 12201 621 12202
spec 12176 614 12203
spec 12151 278 12204
mp 2681 12205 3161
mp 12078 3161 12206
imp 3356 3330
imp 2642 12208
= 3431 5
imp 12210 89
all 12211
imp 12212 89
imp 123 12213
imp 3435 12214
all 12215
spec 140 665 3161
spec 12216 614 12217
spec 12209 896 12218
mp 2685 12219 3161
spec 117 614 3161
mp 3345 12220 12221
mp 12082 3161 12222
spec 107 896 3161
mp 12086 12223 12224
intro 12225
mp 12089 12207 12226
intro 12227
mp 12092 12126 12228
intro 12229
subst 11539 278 142 11968 12230
mp 2749 11858 12231
subst 1848 17 51 12232 6318
= 51 6320
mp 2759 3161 3161
intro 12235
intro 12236
mp 2763 3161 12237
intro 12238
dne 12239
mp 2757 12240 3161
subst 1868 5 51 12241 3369
+ 5789 1
= 51 12243
+ 5789 0
= 1 12245
= 12245 1
= 12245 6351
refl 12245
law 12249
subst 12248 5789 51 5790 12250
subst 12247 3494 51 3498 12251
subst 12246 12245 51 12252 12250
subst 12244 0 1 11948 12253
subst 12234 51 5 12242 12254
subst 6298 51 17 12233 12255
subst 6153 0 127 12054 12256
mp 2772 3161 12257
intro 12258
mp 2760 11966 12259
intro 12260
dne 12261
mp 2772 3161 12262
intro 12263
subst 2428 142 614 3161 5716
+ 6560 996
= 12266 1000
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 1225 12274
imp 12275 89
imp 12276 89
imp 11560 12277
imp 12278 89
imp 12279 89
imp 1211 12280
imp 12281 89
imp 12282 89
imp 1201 12283
imp 12284 89
imp 12285 89
imp 1185 12286
imp 12287 89
= 4048 976
imp 12289 89
all 12290
imp 12291 89
imp 12292 1035
imp 12293 89
imp 12294 89
imp 12288 12295
imp 12296 89
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 1070 12301
imp 11991 12302
+ 161 1186
= 12304 1190
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
imp 6434 12312
imp 12313 89
imp 12314 89
imp 11650 12315
imp 12316 89
imp 12317 89
imp 6421 12318
imp 12319 89
imp 12320 89
imp 6411 12321
imp 12322 89
imp 12323 89
imp 6399 12324
imp 12325 89
imp 12326 2583
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
imp 496 12332
imp 11526 12333
all 12334
= 2302 11743
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 2301 12343
imp 12344 89
imp 12345 89
imp 2271 12346
imp 12347 89
imp 12348 89
imp 11742 12349
imp 12350 89
imp 12351 89
imp 11733 12352
imp 12353 89
imp 12354 89
imp 2241 12355
imp 12356 89
imp 12357 2583
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
imp 496 12363
imp 12040 12364
all 12365
all 12366
spec 2594 792 3161
spec 12367 621 12368
spec 12335 614 12369
spec 12303 278 12370
mp 2681 12371 3161
mp 2685 12372 3161
subst 11967 614 142 12265 12373
mp 2727 11848 12374
subst 2235 127 0 12375 5839
imp 12082 89
imp 12086 12377
imp 12378 89
imp 12379 89
imp 2681 12380
imp 12381 89
= 3431 2732
imp 12383 89
all 12384
imp 12385 89
imp 12386 2741
imp 12387 89
imp 12388 89
imp 11991 12389
imp 12390 89
imp 12391 89
spec 12392 278 3161
mp 2681 3161 3161
mp 12086 3161 12224
mp 12082 12395 12222
intro 12396
mp 12379 12394 12397
intro 12398
mp 12382 12393 12399
intro 12400
subst 11539 614 142 12265 12401
mp 2749 11858 12402
subst 1848 17 51 12403 6318
= 278 614
= 614 1
imp 12406 89
imp 3330 12407
spec 204 278 3161
spec 12408 614 12409
mp 2685 12410 3161
subst 12406 142 614 3161 11968
mp 12405 12411 12412
intro 12413
mp 2760 11935 12414
subst 1868 5 0 12415 3369
= 51 6327
mp 2766 3161 3161
intro 12418
intro 12419
mp 2770 3161 12420
intro 12421
dne 12422
mp 2765 12423 3161
subst 2219 1 51 12424 3456
+ 5729 51
= 1 12426
= 12426 1
= 12426 3528
refl 12426
law 12430
subst 12429 5729 0 5731 12431
subst 12428 5789 51 5790 12432
subst 12427 12426 51 12433 12431
subst 12417 51 1 12425 12434
subst 12234 0 5 12416 12435
subst 6298 51 17 12404 12436
subst 6153 0 127 12376 12437
mp 2772 3161 12438
intro 12439
mp 2767 12264 12440
intro 12441
dne 12442
intro 12443
intro 12444
intro 12445
intro 12446
intro 12447
intro 12448
intro 12449
gen 12450
gen 12451
gen 12452
gen 12453
gen 12454
gen 12455
gen 12456
gen 12457
gen 12458
mp 2788 11447 12459
intro 12460
spec 196 17 3161
mp 2580 12462 3161
intro 12463
mp 540 3161 3161
intro 12465
intro 12466
mp 2581 3161 12467
intro 12468
dne 12469
mp 540 12464 12470
intro 12471
mp 2580 3161 3161
intro 12473
intro 12474
mp 2581 3161 12475
intro 12476
dne 12477
mp 2580 12472 12478
intro 12479
mp 2582 3161 3161
intro 12481
intro 12482
mp 2584 3161 12483
intro 12484
dne 12485
mp 2582 12480 12486
intro 12487
mp 2324 3161 3161
intro 12489
intro 12490
mp 2584 3161 12491
intro 12492
dne 12493
mp 2324 12488 12494
intro 12495
mp 2585 12496 3161
mp 89 3161 12497
intro 12498
gen 12499
mp 2587 3161 12500
intro 12501
dne 12502
intro 12503
intro 12504
intro 12505
gen 12506
gen 12507
gen 12508
gen 12509
mp 2595 12461 12510
intro 12511
+ 1791 1669
= 12513 2276
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 2271 12521
imp 12522 89
imp 12523 89
imp 2274 12524
imp 12525 89
imp 12526 89
imp 2264 12527
imp 12528 89
imp 12529 89
imp 2254 12530
imp 12531 89
imp 12532 89
imp 2241 12533
imp 12534 89
imp 1999 89
imp 595 12536
imp 12537 89
+ 2000 1789
= 12539 2243
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 2462 12547
imp 12548 89
imp 12549 89
imp 12538 12550
imp 12551 89
imp 12552 89
imp 2459 12553
imp 12554 89
imp 12555 89
imp 2449 12556
imp 12557 89
imp 12558 89
imp 2434 12559
imp 12560 89
+ 161 1789
= 12562 2243
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
all 12567
imp 12568 89
imp 12569 89
imp 2465 12570
imp 12571 89
imp 12572 89
imp 12538 12573
imp 12574 89
imp 12575 89
imp 2459 12576
imp 12577 89
imp 12578 89
imp 2449 12579
imp 12580 89
imp 12581 89
imp 2434 12582
imp 12583 89
imp 12584 119
imp 12561 12585
= 975 614
imp 12587 89
all 12588
imp 12589 89
= 59 621
imp 12591 89
all 12592
imp 12593 89
imp 986 8406
imp 12594 12595
all 12596
imp 12597 89
imp 12590 12598
imp 12599 89
+ 994 1467
= 12601 1496
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
+ 792 2435
+ 0 2437
= 12613 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
= 664 614
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 477 12627
imp 12628 89
imp 785 89
imp 344 12630
imp 12631 89
* 278 127
+ 12633 2435
= 12634 2438
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12632 12642
imp 12643 89
imp 12644 89
imp 12629 12645
imp 12646 89
imp 12647 89
imp 12622 12648
imp 12649 89
imp 12650 89
imp 12612 12651
imp 12652 89
imp 12653 89
imp 12600 12654
imp 12655 89
imp 348 1523
imp 12657 89
+ 1038 2435
= 12659 2438
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12658 12667
imp 12668 89
imp 12669 89
imp 12629 12670
imp 12671 89
imp 12672 89
imp 12622 12673
imp 12674 89
imp 12675 89
imp 12612 12676
imp 12677 89
imp 12678 89
imp 12600 12679
imp 12680 89
imp 12681 119
imp 12656 12682
all 12683
= 767 621
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
imp 595 12689
imp 12690 89
= 184 621
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
imp 344 12696
imp 12697 89
+ 2000 1467
= 12699 1496
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 12698 12707
imp 12708 89
imp 12709 89
imp 12691 12710
imp 12711 89
imp 12712 89
imp 1478 12713
imp 12714 89
imp 12715 89
imp 1466 12716
imp 12717 89
imp 12718 89
imp 1451 12719
imp 12720 89
+ 161 1467
= 12722 1496
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 1493 12730
imp 12731 89
imp 12732 89
imp 12691 12733
imp 12734 89
imp 12735 89
imp 1478 12736
imp 12737 89
imp 12738 89
imp 1466 12739
imp 12740 89
imp 12741 89
imp 1451 12742
imp 12743 89
imp 12744 119
imp 12721 12745
all 12746
all 12747
+ 995 1792
= 2242 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
+ 981 1669
= 12761 2256
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
+ 981 1672
= 2275 12770
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
imp 2274 12778
imp 12779 89
imp 12780 89
imp 2271 12781
imp 12782 89
imp 12783 89
imp 12769 12784
imp 12785 89
imp 12786 89
imp 12760 12787
imp 12788 89
imp 12789 89
imp 2241 12790
imp 12791 89
= 2302 12770
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 2301 12800
imp 12801 89
imp 12802 89
imp 2271 12803
imp 12804 89
imp 12805 89
imp 12769 12806
imp 12807 89
imp 12808 89
imp 12760 12809
imp 12810 89
imp 12811 89
imp 2241 12812
imp 12813 89
imp 12814 119
imp 12792 12815
all 12816
all 12817
all 12818
spec 2330 142 3161
spec 12819 127 12820
spec 12748 5 12821
spec 12684 1 12822
spec 12586 17 12823
mp 2547 12824 3161
= 664 278
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 477 12830
imp 12831 89
+ 1038 1789
= 12833 2243
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 2465 12841
imp 12842 89
imp 12843 89
imp 12832 12844
imp 12845 89
imp 12846 89
imp 2459 12847
imp 12848 89
imp 12849 89
imp 2449 12850
imp 12851 89
imp 12852 89
imp 2434 12853
imp 12854 89
+ 2132 1789
= 12856 2243
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12832 12864
imp 12865 89
imp 12866 89
imp 2465 12867
imp 12868 89
imp 12869 89
imp 2459 12870
imp 12871 89
imp 12872 89
imp 2449 12873
imp 12874 89
imp 12875 89
imp 2434 12876
imp 12877 89
imp 12855 12878
+ 466 2435
= 12880 2438
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 12658 12888
imp 12889 89
imp 12890 89
imp 12632 12891
imp 12892 89
imp 12893 89
imp 12622 12894
imp 12895 89
imp 12896 89
imp 12612 12897
imp 12898 89
imp 12899 89
imp 12600 12900
imp 12901 89
+ 2142 2435
= 12903 2438
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 12632 12911
imp 12912 89
imp 12913 89
imp 12658 12914
imp 12915 89
imp 12916 89
imp 12622 12917
imp 12918 89
imp 12919 89
imp 12612 12920
imp 12921 89
imp 12922 89
imp 12600 12923
imp 12924 89
imp 12902 12925
all 12926
= 2342 12770
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
+ 976 1695
= 12939 2355
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
+ 976 1697
= 2370 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 2369 12956
imp 12957 89
imp 12958 89
imp 2366 12959
imp 12960 89
imp 12961 89
imp 12947 12962
imp 12963 89
imp 12964 89
imp 12938 12965
imp 12966 89
imp 12967 89
imp 2341 12968
imp 12969 89
= 2394 12948
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
imp 2366 12978
imp 12979 89
imp 12980 89
imp 2369 12981
imp 12982 89
imp 12983 89
imp 12947 12984
imp 12985 89
imp 12986 89
imp 12938 12987
imp 12988 89
imp 12989 89
imp 2341 12990
imp 12991 89
imp 12970 12992
all 12993
all 12994
spec 2420 142 3161
spec 12995 127 12996
spec 12927 17 12997
spec 12879 5 12998
mp 2298 12999 3161
mp 12535 12825 13000
subst 1968 1 17 13001 3161
mp 2580 12462 13002
intro 13003
mp 2548 3161 12467
intro 13005
dne 13006
mp 540 13004 13007
intro 13008
mp 1767 3161 3161
intro 13010
intro 13011
mp 2548 3161 13012
intro 13013
dne 13014
mp 1767 13009 13015
intro 13016
mp 2549 3161 3161
intro 13018
intro 13019
mp 2551 3161 13020
intro 13021
dne 13022
mp 2549 13017 13023
intro 13024
mp 2547 3161 3161
intro 13026
intro 13027
mp 2551 3161 13028
intro 13029
dne 13030
mp 2547 13025 13031
intro 13032
mp 2552 13033 3161
mp 89 3161 13034
intro 13035
gen 13036
mp 2554 3161 13037
intro 13038
dne 13039
intro 13040
intro 13041
intro 13042
gen 13043
gen 13044
gen 13045
gen 13046
mp 2576 12512 13047
intro 13048
= 767 663
imp 13050 89
all 13051
imp 13052 89
imp 13053 2497
imp 13054 89
imp 13055 89
imp 12584 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
spec 13059 1 3161
= 128 271
imp 13063 89
all 13064
imp 13065 89
imp 737 5522
imp 2268 13067
spec 5535 17 5536
spec 13068 183 13069
mp 1767 13070 3161
spec 117 17 3161
mp 13066 13071 13072
mp 688 3161 13073
imp 737 201
imp 2055 13075
imp 123 5522
imp 3102 13077
all 13078
spec 140 208 3161
spec 13079 17 13080
spec 13076 183 13081
mp 540 13082 3161
mp 13066 13083 13072
mp 405 13074 13084
intro 13085
mp 2558 13026 13086
intro 13087
mp 2561 13062 13088
intro 13089
intro 13090
mp 540 13091 13007
intro 13092
mp 1767 13093 13015
intro 13094
mp 2549 13095 13023
intro 13096
mp 2547 13097 13031
intro 13098
mp 2552 13099 3161
mp 13061 3161 13100
intro 13101
gen 13102
mp 2554 3161 13103
intro 13104
dne 13105
intro 13106
gen 13107
gen 13108
gen 13109
gen 13110
mp 2569 13049 13111
intro 13112
= 767 614
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 595 13118
imp 13119 89
+ 161 2435
= 13121 2438
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 12658 13129
imp 13130 89
imp 13131 89
imp 13120 13132
imp 13133 89
imp 13134 89
imp 12622 13135
imp 13136 89
imp 13137 89
imp 12612 13138
imp 13139 89
imp 13140 89
imp 12600 13141
imp 13142 89
imp 1999 2463
imp 13144 89
imp 13145 89
imp 13143 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 1848 89
spec 13149 1 3161
mp 2488 3161 3161
= 5 127
imp 13155 89
= 25 142
imp 13157 89
all 13158
imp 13159 89
imp 2013 5522
imp 136 13161
spec 225 5 3161
spec 13162 127 13163
= 767 6
imp 13165 89
all 13166
imp 13167 89
imp 13168 136
spec 371 5 3161
spec 13169 127 13170
mp 2492 13171 3161
mp 13160 13164 13172
mp 13156 13173 3161
mp 2055 3161 13174
spec 225 1 3161
spec 224 127 13176
spec 371 1 3161
spec 370 127 13178
mp 2496 13179 3161
mp 481 13177 13180
mp 13152 13181 3161
mp 1968 13175 13182
intro 13183
mp 2507 13154 13184
intro 13185
mp 2510 13153 13186
intro 13187
mp 13151 3161 13188
intro 13189
* 278 142
+ 13191 1789
= 13192 2243
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
imp 12538 13200
imp 13201 89
imp 13202 89
imp 12832 13203
imp 13204 89
imp 13205 89
imp 2459 13206
imp 13207 89
imp 13208 89
imp 2449 13209
imp 13210 89
imp 13211 89
imp 2434 13212
imp 13213 89
+ 12633 1789
= 13215 2243
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 2462 13223
imp 13224 89
imp 13225 89
imp 12832 13226
imp 13227 89
imp 13228 89
imp 2459 13229
imp 13230 89
imp 13231 89
imp 2449 13232
imp 13233 89
imp 13234 89
imp 2434 13235
imp 13236 89
imp 1522 89
imp 1482 13238
imp 13239 89
* 614 142
+ 13241 2435
= 13242 2438
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13120 13250
imp 13251 89
imp 13252 89
imp 13240 13253
imp 13254 89
imp 13255 89
imp 12622 13256
imp 13257 89
imp 13258 89
imp 12612 13259
imp 13260 89
imp 13261 89
imp 12600 13262
imp 13263 89
+ 1494 2435
= 13265 2438
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 12658 13273
imp 13274 89
imp 13275 89
imp 13240 13276
imp 13277 89
imp 13278 89
imp 12622 13279
imp 13280 89
imp 13281 89
imp 12612 13282
imp 13283 89
imp 13284 89
imp 12600 13285
imp 13286 89
imp 13287 2012
imp 13264 13288
* 621 127
+ 13290 1467
= 13291 1496
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 12698 13299
imp 13300 89
imp 13301 89
imp 4812 13302
imp 13303 89
imp 13304 89
imp 1478 13305
imp 13306 89
imp 13307 89
imp 1466 13308
imp 13309 89
imp 13310 89
imp 1451 13311
imp 13312 89
+ 2693 1467
= 13314 1496
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 1493 13322
imp 13323 89
imp 13324 89
imp 4812 13325
imp 13326 89
imp 13327 89
imp 1478 13328
imp 13329 89
imp 13330 89
imp 1466 13331
imp 13332 89
imp 13333 89
imp 1451 13334
imp 13335 89
imp 13336 119
imp 13313 13337
all 13338
= 767 792
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 595 13344
imp 13345 89
= 184 792
imp 13347 89
all 13348
imp 13349 89
imp 13350 89
imp 344 13351
imp 13352 89
+ 2000 1452
= 13354 1455
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13353 13362
imp 13363 89
imp 13364 89
imp 13346 13365
imp 13366 89
imp 13367 89
imp 2632 13368
imp 13369 89
imp 13370 89
imp 2622 13371
imp 13372 89
imp 13373 89
imp 2610 13374
imp 13375 89
+ 161 1452
= 13377 1455
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 4838 13385
imp 13386 89
imp 13387 89
imp 13346 13388
imp 13389 89
imp 13390 89
imp 2632 13391
imp 13392 89
imp 13393 89
imp 2622 13394
imp 13395 89
imp 13396 89
imp 2610 13397
imp 13398 89
imp 13399 119
imp 13376 13400
all 13401
all 13402
+ 998 1792
= 2242 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
+ 995 1669
= 13416 2256
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
+ 995 1672
= 2275 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 2274 13433
imp 13434 89
imp 13435 89
imp 2271 13436
imp 13437 89
imp 13438 89
imp 13424 13439
imp 13440 89
imp 13441 89
imp 13415 13442
imp 13443 89
imp 13444 89
imp 2241 13445
imp 13446 89
= 2302 13425
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 2301 13455
imp 13456 89
imp 13457 89
imp 2271 13458
imp 13459 89
imp 13460 89
imp 13424 13461
imp 13462 89
imp 13463 89
imp 13415 13464
imp 13465 89
imp 13466 89
imp 2241 13467
imp 13468 89
imp 13469 119
imp 13447 13470
all 13471
all 13472
all 13473
spec 2330 278 3161
spec 13474 142 13475
spec 13403 127 13476
spec 13339 5 13477
spec 13289 17 13478
+ 2137 2435
= 13480 2438
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 13120 13488
imp 13489 89
imp 13490 89
imp 12658 13491
imp 13492 89
imp 13493 89
imp 12622 13494
imp 13495 89
imp 13496 89
imp 12612 13497
imp 13498 89
imp 13499 89
imp 12600 13500
imp 13501 89
imp 13143 13502
+ 466 1467
= 13504 1496
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 1493 13512
imp 13513 89
imp 13514 89
imp 12698 13515
imp 13516 89
imp 13517 89
imp 1478 13518
imp 13519 89
imp 13520 89
imp 1466 13521
imp 13522 89
imp 13523 89
imp 1451 13524
imp 13525 89
+ 2142 1467
= 13527 1496
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 12698 13535
imp 13536 89
imp 13537 89
imp 1493 13538
imp 13539 89
imp 13540 89
imp 1478 13541
imp 13542 89
imp 13543 89
imp 1466 13544
imp 13545 89
imp 13546 89
imp 1451 13547
imp 13548 89
imp 13526 13549
all 13550
= 2342 13425
imp 13552 89
all 13553
imp 13554 89
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
+ 981 1695
= 13563 2355
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
+ 981 1697
= 2370 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 2369 13580
imp 13581 89
imp 13582 89
imp 2366 13583
imp 13584 89
imp 13585 89
imp 13571 13586
imp 13587 89
imp 13588 89
imp 13562 13589
imp 13590 89
imp 13591 89
imp 2341 13592
imp 13593 89
= 2394 13572
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 2366 13602
imp 13603 89
imp 13604 89
imp 2369 13605
imp 13606 89
imp 13607 89
imp 13571 13608
imp 13609 89
imp 13610 89
imp 13562 13611
imp 13612 89
imp 13613 89
imp 2341 13614
imp 13615 89
imp 13594 13616
all 13617
all 13618
spec 2420 278 3161
spec 13619 142 13620
spec 13551 5 13621
spec 13503 1 13622
mp 2488 13623 3161
subst 13502 1 127 3161 13624
mp 13237 13479 13625
mp 13214 13626 3161
mp 2050 3161 13627
intro 13628
dne 13629
mp 13151 3161 13630
intro 13631
mp 13152 13190 13632
intro 13633
dne 13634
intro 13635
mp 2496 3161 3161
intro 13637
intro 13638
mp 2498 3161 13639
intro 13640
dne 13641
mp 2496 13636 13642
intro 13643
mp 2492 3161 3161
intro 13645
intro 13646
mp 2498 3161 13647
intro 13648
dne 13649
mp 2492 13644 13650
intro 13651
mp 2499 3161 3161
intro 13653
intro 13654
mp 2501 3161 13655
intro 13656
dne 13657
mp 2499 13652 13658
intro 13659
intro 13154
intro 13661
mp 2501 3161 13662
intro 13663
dne 13664
mp 2488 13660 13665
intro 13666
mp 2502 13667 3161
mp 13151 3161 13668
intro 13669
gen 13670
mp 2504 3161 13671
intro 13672
dne 13673
intro 13674
intro 13675
intro 13676
intro 13677
intro 13678
intro 13679
gen 13680
gen 13681
gen 13682
gen 13683
gen 13684
mp 2524 13113 13685
intro 13686
mp 2341 3161 3161
mp 2353 3161 3161
mp 2363 3161 3161
mp 2369 3161 3161
mp 2366 3161 3161
= 12513 1910
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
+ 17 1669
= 13700 2276
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
* 1 17
= 70 13708
spec 66 5 3161
spec 13709 1 13710
subst 13707 59 64 13711 3161
subst 13699 127 127 5839 13712
mp 2401 13692 13713
intro 13714
mp 2404 13691 13715
intro 13716
mp 2407 13690 13717
intro 13718
mp 2410 13689 13719
intro 13720
mp 2413 13688 13721
intro 13722
intro 13723
mp 2378 3161 3161
intro 13725
intro 13726
mp 2380 3161 13727
intro 13728
dne 13729
mp 2378 13724 13730
intro 13731
intro 13691
intro 13733
mp 2380 3161 13734
intro 13735
dne 13736
mp 2369 13732 13737
intro 13738
mp 2381 3161 3161
intro 13740
intro 13741
mp 2383 3161 13742
intro 13743
dne 13744
mp 2381 13739 13745
intro 13746
intro 13692
intro 13748
mp 2383 3161 13749
intro 13750
dne 13751
mp 2366 13747 13752
intro 13753
mp 2384 3161 3161
intro 13755
intro 13756
mp 2386 3161 13757
intro 13758
dne 13759
mp 2384 13754 13760
intro 13761
intro 13690
intro 13763
mp 2386 3161 13764
intro 13765
dne 13766
mp 2363 13762 13767
intro 13768
mp 2387 3161 3161
intro 13770
intro 13771
mp 2389 3161 13772
intro 13773
dne 13774
mp 2387 13769 13775
intro 13776
intro 13689
intro 13778
mp 2389 3161 13779
intro 13780
dne 13781
mp 2353 13777 13782
intro 13783
mp 2390 3161 3161
intro 13785
intro 13786
mp 2392 3161 13787
intro 13788
dne 13789
mp 2390 13784 13790
intro 13791
intro 13688
intro 13793
mp 2392 3161 13794
intro 13795
dne 13796
mp 2341 13792 13797
intro 13798
mp 2393 13799 3161
intro 13800
gen 13801
gen 13802
gen 13803
gen 13804
mp 2421 13687 13805
intro 13806
+ 142 1789
+ 17 1792
= 13808 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 924 2012
imp 1999 13817
imp 13816 13818
+ 127 2435
+ 17 2437
= 13820 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 837 119
imp 785 13829
imp 13828 13830
all 13831
spec 1772 127 3161
spec 13832 5 13833
spec 13819 1 13834
+ 161 1672
= 2275 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
imp 599 289
imp 485 13844
all 13845
imp 2122 2158
all 13847
+ 2137 1789
+ 2142 1792
= 13849 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
+ 127 1792
= 13808 13858
imp 13859 89
all 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13857 13865
imp 13848 13866
imp 12594 2158
all 13868
+ 2132 2435
+ 2142 2437
= 13870 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
all 13876
imp 13877 89
+ 278 2435
+ 127 2437
= 13879 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
imp 13878 13887
imp 13869 13888
all 13889
imp 1444 2158
all 13891
+ 2137 1467
+ 2142 1469
= 13893 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
+ 142 1467
+ 127 1469
= 13902 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13901 13910
imp 13892 13911
all 13912
all 13913
spec 2212 127 3161
spec 13914 5 13915
spec 13890 1 13916
spec 13867 17 13917
imp 2049 89
imp 485 289
imp 387 13920
all 13921
imp 2225 13922
imp 5532 13923
imp 13919 13924
spec 2229 17 3161
spec 13925 127 13926
= 0 17
= 0 1
imp 13929 89
imp 348 13930
spec 204 0 3161
spec 13931 17 13932
mp 595 3161 3161
intro 13934
intro 13935
mp 2270 3161 13936
intro 13937
dne 13938
mp 595 13933 13939
subst 1848 17 0 3161 6318
mp 13928 13940 13941
intro 13942
mp 2105 13927 13943
mp 2268 3161 3161
intro 13945
intro 13946
mp 2270 3161 13947
intro 13948
dne 13949
mp 2268 13944 13950
mp 2241 13951 3161
mp 13846 13918 13952
= 2255 13836
imp 13954 89
all 13955
imp 13956 89
imp 13957 89
all 13958
imp 13959 89
= 2450 13809
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
all 13965
imp 13966 89
= 13192 13809
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13967 13974
imp 13199 13975
* 614 278
+ 13977 2435
= 13978 13880
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
all 13983
imp 13984 89
= 13978 13821
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
all 13990
imp 13991 89
imp 13828 13992
imp 13985 13993
all 13994
+ 127 1467
+ 17 1469
= 13996 13997
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
= 13902 13997
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14004 14011
imp 13910 14012
all 14013
all 14014
spec 1929 127 3161
spec 14015 69 14016
spec 13995 142 14017
spec 13976 70 14018
mp 2283 14019 3161
= 13215 13809
imp 14021 89
all 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
+ 17 1789
+ 12633 1792
= 14028 14029
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14027 14036
+ 17 2435
= 14038 13880
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
all 14043
imp 14044 89
imp 13828 14045
all 14046
spec 1717 127 3161
spec 14047 70 14048
spec 14037 142 14049
mp 2309 14050 3161
mp 13960 14020 14051
mp 13843 13953 14052
mp 1917 13835 14053
mp 2055 3161 3161
intro 14055
intro 14056
mp 2273 3161 14057
intro 14058
dne 14059
mp 2055 14054 14060
mp 1968 3161 3161
intro 14062
intro 14063
mp 2300 3161 14064
intro 14065
dne 14066
mp 1968 14061 14067
intro 14068
mp 2309 3161 3161
intro 14070
intro 14071
mp 2311 3161 14072
intro 14073
dne 14074
mp 2309 14069 14075
intro 14076
mp 2301 3161 3161
intro 14078
intro 14079
mp 2311 3161 14080
intro 14081
dne 14082
mp 2301 14077 14083
intro 14084
mp 2312 3161 3161
intro 14086
intro 14087
mp 2314 3161 14088
intro 14089
dne 14090
mp 2312 14085 14091
intro 14092
mp 2271 3161 3161
intro 14094
intro 14095
mp 2314 3161 14096
intro 14097
dne 14098
mp 2271 14093 14099
intro 14100
mp 2315 3161 3161
intro 14102
intro 14103
mp 2317 3161 14104
intro 14105
dne 14106
mp 2315 14101 14107
intro 14108
mp 2264 3161 3161
intro 14110
intro 14111
mp 2317 3161 14112
intro 14113
dne 14114
mp 2264 14109 14115
intro 14116
mp 2318 3161 3161
intro 14118
intro 14119
mp 2320 3161 14120
intro 14121
dne 14122
mp 2318 14117 14123
intro 14124
mp 2254 3161 3161
intro 14126
intro 14127
mp 2320 3161 14128
intro 14129
dne 14130
mp 2254 14125 14131
intro 14132
mp 2321 3161 3161
intro 14134
intro 14135
mp 2323 3161 14136
intro 14137
dne 14138
mp 2321 14133 14139
intro 14140
mp 2241 3161 3161
intro 14142
intro 14143
mp 2323 3161 14144
intro 14145
dne 14146
mp 2241 14141 14147
intro 14148
mp 2324 14149 3161
intro 14150
mp 2283 3161 3161
intro 14152
intro 14153
mp 2285 3161 14154
intro 14155
dne 14156
mp 2283 14151 14157
intro 14158
mp 2274 3161 3161
intro 14160
intro 14161
mp 2285 3161 14162
intro 14163
dne 14164
mp 2274 14159 14165
intro 14166
mp 2286 3161 3161
intro 14168
intro 14169
mp 2288 3161 14170
intro 14171
dne 14172
mp 2286 14167 14173
intro 14174
mp 2288 3161 14096
intro 14176
dne 14177
mp 2271 14175 14178
intro 14179
mp 2289 3161 3161
intro 14181
intro 14182
mp 2291 3161 14183
intro 14184
dne 14185
mp 2289 14180 14186
intro 14187
mp 2291 3161 14112
intro 14189
dne 14190
mp 2264 14188 14191
intro 14192
mp 2292 3161 3161
intro 14194
intro 14195
mp 2294 3161 14196
intro 14197
dne 14198
mp 2292 14193 14199
intro 14200
mp 2294 3161 14128
intro 14202
dne 14203
mp 2254 14201 14204
intro 14205
mp 2295 3161 3161
intro 14207
intro 14208
mp 2297 3161 14209
intro 14210
dne 14211
mp 2295 14206 14212
intro 14213
mp 2297 3161 14144
intro 14215
dne 14216
mp 2241 14214 14217
intro 14218
mp 2298 14219 3161
intro 14220
intro 14221
gen 14222
gen 14223
gen 14224
gen 14225
gen 14226
mp 2331 13807 14227
intro 14228
= 70 127
imp 14230 89
all 14231
imp 14232 89
= 664 127
imp 14234 89
all 14235
imp 14236 89
imp 136 5532
imp 14237 14238
= 1483 17
imp 14240 89
all 14241
imp 14242 89
= 1483 5
imp 14244 89
all 14245
imp 14246 89
imp 123 14247
imp 14243 14248
all 14249
spec 140 183 3161
spec 14250 5 14251
spec 14239 17 14252
mp 3102 14253 3161
imp 207 136
imp 1645 14255
spec 1631 5 3161
spec 14256 17 14257
mp 14233 14258 3161
mp 2105 14259 3161
mp 492 14254 14260
mp 2580 12462 14261
intro 14262
imp 986 1868
imp 533 14264
= 975 17
imp 14266 89
all 14267
imp 14268 89
all 14265
imp 14270 89
imp 14269 14271
mp 14270 3161 3161
intro 14273
intro 14274
mp 14272 3161 14275
intro 14276
dne 14277
spec 14265 1 14278
mp 387 14279 3161
mp 986 14280 3161
subst 599 1 5 14281 3161
mp 14233 14263 14282
intro 14283
dne 14284
intro 14285
intro 14286
gen 14287
intro 14288
intro 14289
intro 14290
gen 14291
gen 14292
mp 2230 14229 14293
intro 14294
= 1672 69
imp 14296 89
all 14297
imp 14298 89
= 1672 5
imp 14300 89
all 14301
imp 14302 89
imp 14299 14303
all 14304
* 127 614
+ 14306 2435
+ 1788 2437
= 14307 14308
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
= 2437 163
imp 14316 89
all 14317
imp 14318 89
imp 14319 1628
all 14320
+ 614 69
+ 278 70
= 14322 14323
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
imp 14321 14330
imp 14315 14331
all 14332
* 127 621
+ 14334 1467
+ 1791 1469
= 14335 14336
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
all 14341
imp 14342 89
= 1469 163
imp 14344 89
all 14345
imp 14346 89
imp 14347 1628
all 14348
+ 621 69
= 14350 1808
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
all 14355
imp 14356 89
imp 14349 14357
imp 14343 14358
all 14359
all 14360
+ 1788 1452
+ 1791 1454
= 14362 14363
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
= 1454 163
imp 14371 89
all 14372
imp 14373 89
imp 14374 1628
all 14375
imp 14376 1815
imp 14370 14377
all 14378
all 14379
all 14380
spec 1821 127 3161
spec 14381 17 14382
spec 14361 5 14383
spec 14333 1 14384
spec 1817 127 14385
mp 2207 14386 3161
* 5 17
= 1672 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 14303
imp 14303 14392
imp 14394 89
imp 14393 14395
imp 2122 2181
all 14397
imp 387 13844
all 14399
imp 2146 387
imp 387 2146
imp 14402 89
imp 14401 14403
imp 14404 89
imp 14400 14405
spec 2195 1 3161
spec 2194 5 14407
spec 14406 142 14408
mp 14398 14409 3161
mp 14393 3161 3161
intro 14411
intro 14412
mp 14396 14410 14413
intro 14414
dne 14415
= 1792 5
imp 14417 89
all 14418
imp 14419 89
subst 14420 59 64 13711 3161
mp 14392 14416 14421
intro 14422
gen 14423
mp 14305 14387 14424
intro 14425
intro 14426
gen 14427
gen 14428
gen 14429
gen 14430
mp 2213 14295 14431
intro 14432
* 17 51
spec 53 17 3161
= 59 163
imp 14436 89
all 14437
imp 14438 89
imp 533 2168
imp 387 14440
all 14441
imp 14442 89
imp 2164 14443
imp 14444 89
imp 14445 89
imp 97 14446
imp 14447 89
= 55 127
imp 14449 89
all 14450
imp 14451 89
imp 599 2168
imp 533 14453
all 14454
imp 14455 89
imp 14452 14456
imp 14457 89
imp 14458 89
imp 2164 14459
imp 14460 89
= 59 161
imp 14462 89
all 14463
imp 14464 89
= 59 2000
imp 14466 89
all 14467
imp 14468 89
* 142 51
= 59 14470
imp 14471 89
all 14472
imp 14473 89
imp 14469 14474
imp 14465 14475
imp 14461 14476
= 55 142
imp 14478 89
all 14479
imp 14480 89
imp 485 2168
imp 599 14482
all 14483
imp 14484 89
imp 14481 14485
imp 14486 89
imp 14487 89
imp 14452 14488
imp 14489 89
= 59 14434
imp 14491 89
all 14492
imp 14493 89
imp 2141 14494
imp 2146 14495
imp 14490 14496
all 14497
imp 2122 599
imp 485 14499
all 14500
imp 14501 89
imp 2114 14502
imp 14503 89
imp 14504 89
imp 2118 14505
imp 14506 89
imp 2136 2146
imp 2141 14508
imp 14507 14509
all 14510
all 14511
spec 2153 1 3161
spec 2152 5 14513
spec 14512 51 14514
spec 14498 17 14515
spec 14477 1 14516
spec 2179 1 3161
spec 2178 5 14518
mp 2183 14519 3161
mp 14448 14517 14520
= 13708 70
spec 14437 17 3161
= 1 163
* 1 127
= 357 14525
spec 66 17 3161
spec 14526 1 14527
refl 70
law 14529
subst 14524 70 13708 14528 14530
mp 14522 14523 14531
intro 14532
mp 14439 14521 14533
mp 2187 14534 3161
subst 1628 14434 17 14435 14535
intro 14536
mp 2188 3161 14537
= 70 142
imp 14539 89
all 14540
imp 14541 89
= 70 1695
imp 14543 89
all 14544
imp 14545 89
imp 14542 14546
spec 368 1 3161
spec 367 17 14548
spec 14547 5 14549
mp 533 14550 3161
intro 14551
mp 2189 14538 14552
intro 14553
intro 14554
gen 14555
gen 14556
gen 14557
mp 2196 14433 14558
intro 14559
spec 97 5 3161
mp 2164 3161 14561
spec 97 1 3161
mp 97 3161 14563
spec 2156 1 3161
spec 2155 51 14565
imp 599 2181
spec 14567 1 3161
mp 533 14568 3161
mp 387 14569 3161
mp 289 14566 14570
intro 14571
intro 14572
gen 14573
mp 2171 14564 14574
intro 14575
mp 2174 14562 14576
intro 14577
intro 14578
gen 14579
gen 14580
mp 2180 14560 14581
intro 14582
spec 92 5 3161
subst 1645 5 1 3161 14584
intro 14585
gen 14586
gen 14587
mp 2157 14583 14588
intro 14589
= 59 14306
imp 14591 89
all 14592
imp 14593 89
= 59 1788
imp 14595 89
all 14596
imp 14597 89
* 142 621
= 59 14599
imp 14600 89
all 14601
imp 14602 89
* 142 614
= 59 14604
imp 14605 89
all 14606
imp 14607 89
imp 14608 387
imp 14603 14609
all 14610
imp 14611 89
imp 14598 14612
imp 14613 89
imp 14614 89
imp 14594 14615
imp 14616 89
imp 14617 89
all 14618
* 278 792
= 59 14620
imp 14621 89
all 14622
imp 14623 89
imp 14624 1887
all 14625
imp 14626 89
imp 387 14627
imp 14628 89
imp 14629 89
imp 14603 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
* 5 127
* 5 142
spec 2089 14637 3161
spec 14635 14636 14638
= 70 1791
imp 14640 89
all 14641
imp 14642 89
= 357 1788
imp 14644 89
all 14645
imp 14646 89
= 357 14306
imp 14648 89
all 14649
imp 14650 89
mp 14614 3161 3161
intro 14652
intro 14653
mp 14616 3161 14654
intro 14655
dne 14656
mp 14611 3161 3161
intro 14658
intro 14659
mp 14613 14657 14660
intro 14661
dne 14662
spec 14610 17 14663
= 2132 2132
spec 14649 278 3161
refl 2132
law 14667
mp 14665 14666 14668
intro 14669
mp 14651 14664 14670
= 2137 2137
spec 14645 142 3161
refl 2137
law 14674
mp 14672 14673 14675
intro 14676
mp 14647 14671 14677
* 142 278
= 357 14679
imp 14680 89
all 14681
imp 14682 89
= 70 14679
imp 14684 89
all 14685
imp 14686 89
imp 1645 1777
imp 1934 14688
= 1672 17
imp 14690 89
all 14691
imp 14692 89
imp 1628 14303
imp 14693 14694
all 14695
spec 2094 17 3161
spec 14696 5 14697
spec 14689 1791 14698
= 357 14604
imp 14700 89
all 14701
imp 14702 89
= 357 14599
imp 14704 89
all 14705
imp 14706 89
* 278 621
= 59 14708
imp 14709 89
all 14710
imp 14711 89
imp 14712 533
imp 14624 14713
= 70 14604
imp 14715 89
all 14716
imp 14717 89
all 14714
imp 14719 89
imp 14718 14720
= 70 14599
imp 14722 89
all 14723
imp 14724 89
imp 14721 89
imp 14726 89
imp 14725 14727
mp 14726 3161 3161
intro 14729
intro 14730
mp 14728 3161 14731
intro 14732
dne 14733
mp 14719 3161 3161
intro 14735
intro 14736
mp 14721 14734 14737
intro 14738
dne 14739
spec 14714 17 14740
mp 14707 14741 3161
mp 14703 14742 3161
mp 361 14699 14743
* 278 614
= 59 14745
imp 14746 89
all 14747
imp 14748 89
* 1038 1
= 14750 1669
imp 14751 89
all 14752
imp 14753 89
imp 1628 14754
* 1494 1
= 14756 1789
imp 14757 89
all 14758
imp 14759 89
imp 1628 14760
all 14761
spec 2103 127 3161
spec 14762 1 14763
spec 14755 142 14764
imp 12594 2122
imp 1444 14766
= 1672 614
imp 14768 89
all 14769
imp 14770 89
all 14767
imp 14772 89
imp 14771 14773
= 1672 621
imp 14775 89
all 14776
imp 14777 89
imp 14774 89
imp 14779 89
imp 14778 14780
mp 14779 3161 3161
intro 14782
intro 14783
mp 14781 3161 14784
intro 14785
dne 14786
mp 14772 3161 3161
intro 14788
intro 14789
mp 14774 14787 14790
intro 14791
dne 14792
spec 14767 1 14793
* 1695 1
= 14795 14599
imp 14796 89
all 14797
imp 14798 89
imp 9739 89
imp 14754 1628
imp 14800 14801
imp 9912 89
imp 14760 1628
imp 14803 14804
all 14805
spec 2109 127 3161
spec 14806 1 14807
spec 14802 614 14808
mp 13919 14809 3161
= 1 1695
refl 357
law 14812
subst 14811 357 5 3161 14813
mp 14725 3161 3161
intro 14815
intro 14816
mp 14728 3161 14817
intro 14818
dne 14819
subst 14624 5 357 14814 14820
mp 14799 14810 14821
mp 12594 14794 14822
= 14795 14604
imp 14824 89
all 14825
imp 14826 89
spec 14802 278 14808
mp 13919 14828 3161
mp 14718 3161 3161
intro 14830
intro 14831
mp 14721 14734 14832
intro 14833
dne 14834
subst 14712 5 357 14814 14835
mp 14827 14829 14836
mp 2122 14823 14837
mp 485 14765 14838
subst 14749 357 5 3161 14839
mp 14687 14744 14840
mp 14683 3161 14841
intro 14842
gen 14843
mp 1644 14678 14844
intro 14845
dne 14846
mp 14643 3161 14847
intro 14848
gen 14849
mp 14619 14639 14850
intro 14851
dne 14852
mp 2146 3161 14853
intro 14854
= 1 2142
= 14525 0
subst 1868 5 0 3161 3369
spec 49 17 3161
subst 14857 0 5 14858 14859
refl 14388
law 14861
subst 14856 14388 0 14860 14862
spec 102 1 3161
subst 1628 0 14388 14863 14864
mp 2146 3161 14865
intro 14866
mp 2214 14855 14867
intro 14868
dne 14869
intro 14870
intro 14871
intro 14872
gen 14873
gen 14874
gen 14875
gen 14876
gen 14877
mp 2154 14590 14878
intro 14879
spec 359 1 3161
= 142 208
imp 14882 89
all 14883
spec 213 127 3161
mp 13919 14885 3161
= 163 17
* 163 208
= 14888 235
* 161 208
* 127 208
= 14890 14891
= 161 127
imp 14892 14893
* 12633 208
= 14895 236
= 12633 5
imp 14896 14897
all 14898
spec 244 163 3161
spec 14899 17 14900
spec 14894 1 14901
* 161 1
= 14903 357
* 161 278
= 14905 1
* 2000 5
* 13191 17
= 14908 1
* 1 278
= 1672 14910
spec 66 142 3161
spec 14911 17 14912
subst 14909 161 2137 14913 3161
* 5 1791
= 1 14908
* 1791 5
* 14679 17
= 14918 1
* 127 14637
* 142 2132
= 14921 1
* 14636 142
* 2137 1
* 17 1697
= 14924 14925
* 163 1
* 127 59
= 14927 14928
all 14929
spec 86 5 3161
spec 14930 127 14931
spec 14926 142 14932
* 163 142
= 14905 14910
* 1 142
= 1697 14936
spec 66 127 3161
spec 14937 5 14938
refl 14934
law 14940
subst 14935 163 14636 14939 14941
= 1 14905
* 142 70
= 14903 14944
* 1669 1
* 278 59
= 14946 14947
all 14948
spec 86 127 3161
spec 14949 5 14950
spec 14945 142 14951
subst 14943 14934 14920 14952 14941
subst 14922 14934 14923 14942 14953
subst 14922 14923 14915 14933 14954
* 127 1695
* 142 1038
= 14957 1697
spec 14911 5 14912
refl 14956
law 14960
subst 14958 1695 14637 14959 14961
* 14679 1
* 142 1672
= 14963 14964
spec 14949 142 14950
spec 14965 5 14966
subst 14919 14956 14920 14962 14967
subst 14919 14920 14915 14955 14968
= 14908 13708
spec 14911 127 14912
refl 14907
law 14972
subst 14970 2000 1791 14971 14973
subst 14909 14917 14915 14969 14974
subst 14916 14907 14915 14975 14973
subst 14906 14923 14915 14933 14942
subst 14906 14915 14907 14976 14977
subst 14906 14907 2137 14914 14978
subst 14904 142 208 3161 14979
mp 14889 14902 14980
mp 14887 3161 14981
intro 14982
gen 14983
mp 14884 14886 14984
intro 14985
dne 14986
mp 1625 14881 14987
intro 14988
mp 361 3161 14989
intro 14990
gen 14991
mp 2099 3161 14992
intro 14993
dne 14994
intro 14995
intro 14996
gen 14997
gen 14998
gen 14999
mp 2110 14880 15000
intro 15001
* 2000 1
= 15003 161
imp 15004 89
all 15005
imp 15006 89
spec 15005 1 3161
= 14907 1
* 127 70
* 142 163
= 15011 1697
refl 15010
law 15013
subst 15012 70 5 3161 15014
* 1 2142
= 1 15011
= 15011 1
* 127 13708
* 142 14636
= 15020 1
* 1 466
* 5 2000
= 15023 59
spec 14937 17 14938
refl 15022
law 15026
subst 15024 466 2142 15025 15027
* 14525 17
* 14637 1
* 5 1697
= 15030 15031
spec 86 1 3161
spec 85 127 15033
spec 15032 17 15034
* 357 17
* 1695 127
= 15037 14525
spec 14937 1 14938
refl 15036
law 15040
subst 15038 357 14525 15039 15041
= 1 15037
* 142 59
= 14795 15044
spec 14949 1 14950
spec 15045 17 15046
subst 15043 15036 15019 15047 15041
subst 15021 15036 15029 15042 15048
subst 15021 15029 15022 15035 15049
subst 15021 15022 15016 15028 15050
subst 15012 70 13708 14528 15014
subst 15018 15019 15016 15051 15052
subst 15017 15010 15016 15053 15014
* 2142 1
= 14917 1
* 17 14525
= 14920 1
* 13708 127
* 14636 1
* 5 357
= 15060 15061
spec 85 17 15033
spec 15062 127 15063
* 70 127
= 14934 14936
refl 15065
law 15067
subst 15066 70 13708 14528 15068
= 1 14934
all 15045
spec 86 17 3161
spec 15071 1 15072
spec 14929 127 15073
subst 15070 15065 15057 15074 15068
subst 15058 15065 15059 15069 15075
subst 15058 15059 15016 15064 15076
* 17 357
= 14956 357
refl 15078
law 15080
subst 15079 357 14525 15039 15081
* 1791 1
* 127 1697
= 15083 15084
spec 15071 127 15072
spec 15085 1 15086
subst 15056 15078 15057 15082 15087
subst 15056 15057 15016 15077 15088
= 14907 64
refl 2096
law 15091
subst 15090 466 2142 15025 15092
subst 15009 15055 15016 15089 15093
subst 15009 15016 15010 15054 15094
subst 15009 15010 163 15015 15095
mp 2097 15008 15096
intro 15097
mp 15007 3161 15098
intro 15099
gen 15100
mp 1627 3161 15101
intro 15102
dne 15103
intro 15104
gen 15105
gen 15106
gen 15107
mp 2104 15002 15108
intro 15109
= 1697 17
imp 15111 89
all 15112
imp 15113 89
= 1672 127
imp 15115 89
all 15116
imp 15117 89
= 15044 17
spec 15116 59 3161
* 278 69
= 15121 1
* 1038 5
= 15123 1
= 15123 64
refl 14795
law 15126
subst 15125 1695 127 3161 15127
subst 15124 357 17 3161 15128
= 1 15123
* 278 70
= 14750 15131
* 1789 1
* 614 59
= 15133 15134
all 15135
spec 86 142 3161
spec 15136 5 15137
spec 15132 1 15138
subst 15130 14795 15044 15139 15127
subst 15122 14795 17 15129 15140
mp 15119 15120 15141
intro 15142
mp 15118 3161 15143
intro 15144
gen 15145
mp 360 3161 15146
intro 15147
dne 15148
mp 15114 3161 15149
intro 15150
gen 15151
mp 360 3161 15152
intro 15153
dne 15154
intro 15155
intro 15156
gen 15157
gen 15158
gen 15159
mp 2095 15110 15160
intro 15161
= 25 17
imp 15163 89
all 15164
imp 15165 89
= 128 127
imp 15167 89
all 15168
imp 15169 89
imp 485 1887
all 15171
imp 15172 89
imp 387 15173
imp 15174 89
imp 15175 89
imp 599 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
imp 15170 15181
imp 13160 2084
all 15183
spec 2087 5 3161
spec 15184 5 15185
spec 15182 1 15186
spec 107 5 3161
mp 15166 15187 15188
gen 15189
gen 15190
mp 2090 15162 15191
intro 15192
= 25 271
imp 15194 89
all 15195
imp 15196 89
imp 15197 2084
all 15198
all 15199
imp 2087 15200
all 15201
= 25 0
imp 15203 89
all 15204
imp 15205 89
imp 15206 2084
all 15207
all 15208
ind 2087
imp 533 1823
all 15211
imp 15212 89
imp 92 15213
imp 15214 89
imp 15215 89
imp 387 15216
imp 15217 89
spec 2082 1 3161
= 70 17
imp 15220 89
all 15221
imp 15222 89
imp 533 533
imp 387 15224
all 15225
imp 15226 89
imp 15223 15227
imp 15228 89
imp 15229 89
imp 1628 15230
imp 15231 89
spec 1636 5 3161
mp 15206 15233 3161
subst 1868 5 0 15234 3369
spec 1831 1 3161
subst 15232 0 5 15235 15236
mp 15218 15219 15237
intro 15238
intro 15239
gen 15240
gen 15241
mp 15209 15210 15242
imp 1847 2219
= 1850 17
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 540 15249
imp 15250 89
imp 595 15251
imp 15252 89
imp 15244 15253
imp 15254 89
imp 15255 89
all 15256
spec 1885 1 3161
spec 1884 5 15258
imp 2075 89
all 15260
imp 15261 89
imp 1957 89
all 15263
= 25 278
imp 15265 89
all 15266
imp 15267 89
imp 15268 2084
= 25 614
imp 15270 89
all 15271
imp 15272 89
imp 15273 2084
all 15274
spec 15275 1 3161
spec 15269 17 15276
= 128 663
imp 15278 89
all 15279
imp 15280 89
spec 13076 271 13081
mp 15252 3161 3161
intro 15283
intro 15284
mp 15254 3161 15285
intro 15286
dne 15287
imp 13928 89
= 2 127
imp 15290 89
all 15291
imp 15292 89
imp 13930 348
imp 112 15294
spec 225 0 3161
spec 15295 17 15296
spec 112 17 3161
mp 15293 15297 15298
refl 0
law 15300
subst 206 0 17 3161 15301
mp 1847 3161 15302
intro 15303
mp 15289 15299 15304
mp 595 15288 15305
mp 15250 15306 12467
intro 15307
dne 15308
mp 540 15282 15309
mp 15281 15310 3161
mp 2496 13179 15311
mp 481 15277 15312
imp 2122 1941
all 15314
imp 15315 89
imp 599 15316
imp 15317 89
imp 15318 89
imp 485 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
spec 15322 1 3161
imp 9739 870
+ 1672 127
= 15327 142
imp 15328 89
all 15329
imp 15330 89
imp 15331 89
imp 1999 15332
imp 15333 89
imp 1482 15334
imp 15335 89
imp 15326 15336
imp 15337 89
imp 2122 387
imp 599 15339
all 15340
imp 15341 89
imp 485 15342
imp 15343 89
imp 15344 89
imp 533 15345
imp 15346 89
imp 15347 15321
imp 15338 15348
= 5 142
imp 9912 15350
+ 1792 17
= 15352 278
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 785 15357
imp 15358 89
imp 2649 15359
imp 15360 89
imp 15351 15361
imp 15362 89
imp 12594 387
imp 533 15364
all 15365
imp 15366 89
imp 2122 15367
imp 15368 89
imp 15369 89
imp 387 15370
imp 15371 89
imp 12594 15339
all 15373
imp 15374 89
imp 485 15375
imp 15376 89
imp 15377 89
imp 2122 15378
imp 15379 89
imp 15372 15380
imp 15363 15381
all 15382
imp 9759 2050
+ 2437 17
= 15385 127
imp 15386 89
all 15387
imp 15388 89
imp 15389 89
imp 12695 15390
imp 15391 89
imp 2636 15392
imp 15393 89
imp 15384 15394
imp 15395 89
imp 1444 387
imp 533 15397
all 15398
imp 15399 89
imp 12594 15400
imp 15401 89
imp 15402 89
imp 387 15403
imp 15404 89
imp 1444 1896
all 15406
imp 15407 89
imp 533 15408
imp 15409 89
imp 15410 89
imp 12594 15411
imp 15412 89
imp 15405 15413
imp 15396 15414
all 15415
all 15416
spec 2080 127 3161
spec 15417 17 15418
spec 15383 5 15419
spec 15349 1 15420
mp 2067 15421 3161
mp 1957 15422 3161
mp 2075 15325 15423
intro 15424
mp 15324 3161 15425
intro 15426
gen 15427
mp 15264 15313 15428
intro 15429
dne 15430
mp 15262 3161 15431
intro 15432
gen 15433
mp 15257 15259 15434
intro 15435
dne 15436
mp 2084 3161 15437
intro 15438
subst 15232 0 5 14858 15236
mp 15218 15219 15440
intro 15441
mp 2084 3161 15442
intro 15443
mp 2214 15439 15444
intro 15445
dne 15446
intro 15447
gen 15448
gen 15449
intro 15450
gen 15451
mp 15202 15243 15452
mp 2088 15193 15453
intro 15454
imp 485 15339
all 15456
imp 15457 89
imp 485 15458
imp 15459 89
imp 15460 89
imp 599 15461
imp 15462 89
imp 15463 15321
imp 2122 1887
all 15465
imp 15466 89
imp 387 15467
imp 15468 89
imp 15469 89
imp 485 15470
imp 15471 89
imp 533 15339
all 15473
imp 15474 89
imp 485 15475
imp 15476 89
imp 15477 89
imp 387 15478
imp 15479 89
imp 15472 15480
all 15481
spec 1907 17 3161
spec 15482 127 15483
spec 15464 1 15484
+ 142 1672
= 1909 15486
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
+ 278 1792
= 13808 15494
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15347 15463
imp 15501 15502
imp 485 15364
all 15504
imp 15505 89
imp 2122 15506
imp 15507 89
imp 15508 89
imp 599 15509
imp 15510 89
imp 15511 15372
imp 13887 15512
all 15513
imp 599 15397
all 15515
imp 15516 89
imp 12594 15517
imp 15518 89
imp 15519 89
imp 533 15520
imp 15521 89
imp 15522 15405
imp 13910 15523
all 15524
all 15525
spec 1962 127 3161
spec 15526 5 15527
spec 15514 17 15528
spec 15503 1 15529
imp 9739 1848
+ 1672 5
= 15532 142
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 924 15537
imp 15538 89
imp 1482 15539
imp 15540 89
imp 15531 15541
imp 15542 89
= 14028 15494
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
all 15548
imp 15549 89
imp 15543 15550
imp 1867 2235
= 1870 278
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 496 15557
imp 15558 89
imp 344 15559
imp 15560 89
imp 15552 15561
imp 15562 89
+ 614 357
= 1656 15564
imp 15565 89
all 15566
imp 15567 89
imp 15568 89
all 15569
imp 15570 89
imp 15563 15571
all 15572
spec 2047 17 3161
spec 15573 127 15574
spec 15551 5 15575
mp 2067 15576 3161
mp 15493 15530 15577
mp 1957 15578 3161
mp 1949 15485 15579
intro 15580
intro 15581
gen 15582
gen 15583
gen 15584
gen 15585
mp 2081 15455 15586
intro 15587
imp 1847 206
+ 163 1
= 15590 142
imp 15591 89
imp 1968 15592
imp 15593 89
imp 15594 89
all 15595
imp 15596 89
imp 595 15597
imp 15598 89
imp 15589 15599
imp 15600 89
imp 15601 89
all 15602
= 1833 278
imp 15604 89
imp 540 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 344 15610
imp 15611 89
imp 1986 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
spec 1994 17 3161
spec 15617 5 15618
= 1696 2371
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
spec 15624 1 3161
+ 5 70
* 17 0
+ 127 15629
= 15628 15630
spec 2039 0 3161
= 1656 1
+ 163 17
= 15634 1
* 127 0
+ 142 15636
= 1 15637
= 15637 1
= 15637 143
mul0 17
law 15641
refl 15630
law 15643
subst 15640 15629 0 15642 15644
subst 15639 11951 127 11955 15645
subst 15638 15630 127 15646 15644
imp 1847 13155
+ 357 17
= 15649 142
imp 15650 89
all 15651
imp 15652 89
imp 15653 89
imp 1767 15654
imp 15655 89
imp 595 15656
imp 15657 89
imp 15648 15658
imp 15659 89
imp 2049 1867
= 162 278
imp 15662 89
imp 924 15663
imp 15664 89
imp 15665 89
all 15666
imp 15667 89
imp 477 15668
imp 15669 89
imp 15661 15670
imp 15671 89
imp 2049 2235
+ 1697 5
= 15674 278
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 1968 15679
imp 15680 89
imp 477 15681
imp 15682 89
imp 15673 15683
imp 15684 89
imp 15685 15591
imp 15672 15686
imp 9739 1867
+ 1038 1
= 15689 614
imp 15690 89
imp 837 15691
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 1482 15696
imp 15697 89
imp 15688 15698
imp 15699 89
imp 9739 2428
= 15532 614
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 924 15706
imp 15707 89
imp 1482 15708
imp 15709 89
imp 15701 15710
imp 15711 89
imp 15712 2007
imp 15700 15713
all 15714
= 1969 621
imp 15716 89
imp 1968 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 595 15722
imp 15723 89
imp 1964 15724
imp 15725 89
imp 1847 8406
= 1850 621
imp 15728 89
all 15729
imp 15730 89
imp 15731 89
imp 540 15732
imp 15733 89
imp 595 15734
imp 15735 89
imp 15727 15736
imp 15737 89
= 1833 614
imp 15738 15739
imp 15726 15740
all 15741
all 15742
spec 2035 127 3161
spec 15743 17 15744
spec 15715 1 15745
spec 15687 5 15746
mp 15601 15747 3161
mp 15660 15748 3161
subst 15635 127 15630 15647 15749
+ 13708 5
= 1 15634
= 15634 42
refl 1870
law 15754
subst 15753 70 13708 14528 15755
subst 15752 1870 15751 15756 15755
+ 5 13708
spec 11002 13708 11003
= 1656 25
refl 15628
law 15761
subst 15760 70 13708 14528 15762
subst 15633 15758 15751 15759 15763
subst 15633 15751 1870 15757 15764
subst 15633 1870 15630 15750 15765
mp 15631 15632 15766
intro 15767
mp 2041 15627 15768
intro 15769
mp 15626 3161 15770
intro 15771
gen 15772
mp 15603 15619 15773
intro 15774
dne 15775
intro 15776
gen 15777
gen 15778
gen 15779
mp 2048 15588 15780
intro 15781
imp 2049 1847
+ 2000 1
= 15784 278
imp 15785 89
imp 924 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 477 15791
imp 15792 89
imp 15783 15793
imp 15794 89
imp 15685 1973
imp 15795 15796
imp 477 15797
imp 15712 2010
imp 15700 15799
imp 1482 15800
all 15801
imp 15739 89
imp 540 15803
imp 15804 89
imp 15738 15805
imp 15726 15806
imp 595 15807
all 15808
all 15809
spec 2029 127 3161
spec 15810 17 15811
spec 15802 5 15812
spec 15798 1 15813
mp 595 15814 15305
mp 1980 15815 3161
mp 1861 15816 3161
mp 1834 3161 3161
intro 15818
intro 15819
mp 1836 15817 15820
intro 15821
dne 15822
mp 1834 3161 15823
intro 15824
= 560 1
mp 1849 3161 3161
intro 15827
intro 15828
mp 1860 3161 15829
intro 15830
dne 15831
mp 1847 15832 3161
spec 3 1 3161
= 560 13
= 466 1
* 0 5
spec 49 5 3161
= 466 13708
refl 69
law 15840
subst 15839 17 0 3161 15841
subst 15836 15837 0 15838 15842
refl 1833
law 15844
subst 15835 69 0 15843 15845
subst 15826 2 1 15834 15846
subst 15826 1 127 15833 15847
mp 1834 3161 15848
intro 15849
mp 2105 15825 15850
intro 15851
dne 15852
intro 15853
intro 15854
gen 15855
gen 15856
gen 15857
gen 15858
mp 2036 15782 15859
intro 15860
mp 1977 3161 3161
intro 15862
intro 15863
mp 1979 3161 15864
intro 15865
dne 15866
mp 595 15867 3161
= 560 142
imp 15869 89
imp 2055 15870
imp 15871 89
= 2056 278
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 2055 15877
imp 15878 89
imp 1999 15874
imp 15880 89
+ 13191 1
= 15882 614
imp 15883 89
imp 837 15884
imp 15885 89
imp 2050 89
imp 3219 15887
+ 2000 5
= 15889 278
imp 15890 89
imp 613 15891
imp 15892 89
+ 13191 17
= 15894 614
imp 15895 89
imp 13117 15896
imp 15897 89
+ 1669 1
= 15899 614
imp 15900 89
imp 837 15901
imp 15902 89
= 142 5
imp 15904 2013
imp 15905 89
imp 15903 15906
imp 15898 15907
= 664 621
imp 15909 89
all 15910
imp 15911 89
+ 13977 127
= 15913 621
imp 15914 89
imp 15912 15915
imp 15916 89
+ 1789 1
= 15918 621
imp 15919 89
imp 1306 15920
imp 15921 89
= 278 5
imp 3219 89
imp 15923 15924
imp 15925 89
imp 15922 15926
imp 15917 15927
all 15928
+ 4813 17
= 15930 792
imp 15931 89
imp 13343 15932
imp 15933 89
+ 2435 1
= 15935 792
imp 15936 89
imp 1070 15937
imp 15938 89
= 614 5
imp 15940 2013
imp 15941 89
imp 15939 15942
imp 15934 15943
all 15944
all 15945
= 767 976
imp 15947 89
all 15948
imp 15949 89
* 792 127
+ 15951 17
= 15952 976
imp 15953 89
imp 15950 15954
imp 15955 89
+ 1467 1
= 15957 976
imp 15958 89
imp 1034 15959
imp 15960 89
imp 15961 2015
imp 15956 15962
all 15963
all 15964
all 15965
= 2001 981
imp 15967 89
imp 1999 15968
imp 15969 89
= 2006 981
imp 15971 89
imp 924 15972
imp 15973 89
imp 15974 2015
imp 15970 15975
all 15976
all 15977
all 15978
all 15979
spec 2022 278 3161
spec 15980 142 15981
spec 15966 127 15982
spec 15946 5 15983
spec 15929 1 15984
spec 15908 17 15985
mp 15893 15986 3161
mp 15881 15987 3161
mp 2050 3161 3161
intro 15989
intro 15990
mp 15888 15988 15991
intro 15992
dne 15993
subst 15886 5 17 15994 3161
intro 15995
mp 1999 3161 3161
mp 15873 15997 3161
intro 15998
mp 15881 15996 15999
mp 2005 3161 16000
intro 16001
gen 16002
mp 15875 3161 16003
intro 16004
dne 16005
intro 16006
mp 15876 3161 3161
intro 16008
intro 16009
mp 15878 3161 16010
intro 16011
dne 16012
mp 15876 16007 16013
intro 16014
mp 15878 3161 14057
intro 16016
dne 16017
mp 2055 16015 16018
intro 16019
imp 2049 15350
imp 477 15879
imp 16022 89
imp 16021 16023
mp 16022 3161 3161
intro 16025
intro 16026
mp 16024 3161 16027
intro 16028
dne 16029
mp 477 16030 3161
mp 15879 16020 16031
intro 16032
mp 1970 3161 3161
intro 16034
intro 16035
mp 1972 3161 16036
intro 16037
dne 16038
mp 1970 16033 16039
intro 16040
mp 1972 3161 14064
intro 16042
dne 16043
mp 1968 16041 16044
intro 16045
mp 1973 16046 3161
mp 15872 3161 16047
intro 16048
gen 16049
mp 1975 15868 16050
intro 16051
dne 16052
intro 16053
intro 16054
intro 16055
gen 16056
gen 16057
gen 16058
gen 16059
mp 2030 15861 16060
intro 16061
= 278 208
imp 16063 89
all 16064
spec 455 142 3161
= 246 271
imp 16067 89
all 16068
imp 16069 89
= 246 663
imp 16071 89
all 16072
imp 16073 89
imp 5532 348
imp 16074 16075
imp 123 348
imp 344 16077
all 16078
spec 140 51 3161
spec 16079 183 16080
spec 16076 142 16081
imp 112 250
spec 190 0 3161
spec 16083 17 16084
mp 15293 16085 15298
mp 16070 16082 16086
intro 15997
intro 16088
mp 2004 3161 16089
intro 16090
dne 16091
mp 1999 16087 16092
mp 1482 16066 16093
= 142 17
imp 2011 89
imp 16095 16096
imp 16097 89
= 664 6
imp 16099 89
all 16100
imp 16101 89
* 208 142
+ 16103 127
= 16104 614
imp 16105 89
imp 16102 16106
imp 16107 89
* 208 17
+ 16109 5
= 16110 614
imp 16111 89
imp 188 16112
imp 16113 89
= 128 278
imp 16115 89
all 16116
imp 16117 89
= 3483 127
imp 16119 89
all 16120
imp 16121 89
= 8 614
imp 16123 89
all 16124
imp 16125 89
imp 16126 5700
imp 5699 16127
spec 229 142 3161
spec 16128 17 16129
* 6 127
+ 16131 17
= 16132 621
+ 58 142
= 16134 621
imp 16135 481
imp 16133 16136
imp 5482 16137
* 183 5
+ 16139 127
= 16140 792
* 183 1
+ 16142 278
= 16143 792
imp 16144 219
imp 16141 16145
imp 5668 16146
all 16147
* 271 5
+ 16149 142
= 16150 976
= 689 976
imp 16152 219
imp 16151 16153
imp 5678 16154
all 16155
all 16156
= 671 981
= 674 981
imp 16159 219
imp 16158 16160
imp 669 16161
all 16162
all 16163
all 16164
= 671 995
= 674 995
imp 16167 219
imp 16166 16168
imp 669 16169
all 16170
all 16171
all 16172
all 16173
spec 683 614 3161
spec 16174 1 16175
spec 16165 5 16176
spec 16157 127 16177
spec 16148 17 16178
spec 16138 142 16179
mp 188 16180 3161
mp 16111 16181 3161
mp 16105 16182 3161
mp 16122 16130 16183
= 1483 183
imp 16185 89
all 16186
imp 16187 89
* 6 278
+ 16189 142
= 16190 621
+ 58 17
= 16192 621
imp 16193 16126
imp 16191 16194
imp 16188 16195
= 2650 271
imp 16197 89
all 16198
imp 16199 89
+ 16139 278
= 16201 792
+ 16142 127
= 16203 792
imp 16204 219
imp 16202 16205
imp 16200 16206
all 16207
= 2638 663
imp 16209 89
all 16210
imp 16211 89
+ 16149 614
= 16213 976
imp 16214 16153
imp 16212 16215
all 16216
all 16217
spec 16165 127 16176
spec 16218 5 16219
spec 16208 142 16220
spec 16196 17 16221
mp 16102 16222 3161
mp 16105 16223 3161
mp 16111 16224 3161
mp 16118 16184 16225
mp 16095 3161 16226
+ 16103 5
= 16104 16228
= 3472 42
imp 16230 16095
= 8401 13
imp 16232 15923
all 16233
spec 46 127 3161
spec 16234 5 16235
spec 16231 16103 16236
= 16190 1
= 621 1
= 16132 16192
subst 2428 142 17 16226 5716
refl 16110
law 16242
subst 16240 17 142 16241 16243
= 1 16132
subst 16245 16110 614 3161 16243
subst 16239 16110 16228 16244 16246
subst 16238 614 16228 16247 3161
mp 16229 16237 16248
mp 2011 16227 16249
intro 16250
intro 16251
mp 16111 3161 3161
intro 16253
intro 16254
mp 16113 3161 16255
intro 16256
dne 16257
mp 16111 16252 16258
intro 16259
mp 188 3161 3161
intro 16261
intro 16262
mp 16113 3161 16263
intro 16264
dne 16265
mp 188 16260 16266
intro 16267
+ 14525 17
= 16269 621
imp 16270 89
imp 5522 16271
imp 16272 89
subst 16273 278 208 3161 3161
mp 16114 16268 16274
intro 16275
mp 16105 3161 3161
intro 16277
intro 16278
mp 16107 3161 16279
intro 16280
dne 16281
mp 16105 16276 16282
intro 16283
mp 16102 3161 3161
intro 16285
intro 16286
mp 16107 3161 16287
intro 16288
dne 16289
mp 16102 16284 16290
intro 16291
+ 14910 142
= 16293 621
imp 16294 89
imp 14247 16295
imp 16296 89
subst 16297 278 208 3161 3161
mp 16108 16292 16298
mp 16098 3161 16299
intro 16300
gen 16301
mp 16065 16094 16302
intro 16303
dne 16304
intro 16305
intro 16306
gen 16307
gen 16308
gen 16309
gen 16310
gen 16311
gen 16312
mp 2023 16062 16313
intro 16314
= 1833 142
imp 16316 89
imp 540 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 16322 89
all 16323
imp 16324 89
imp 348 16325
spec 1845 5 3161
spec 16326 1 16327
spec 15295 1 15296
spec 112 1 3161
mp 112 16329 16330
subst 206 0 1 3161 15301
mp 206 3161 16332
intro 16333
mp 13930 16331 16334
mp 348 16328 16335
imp 15603 89
imp 2049 206
imp 2010 89
all 16339
imp 16340 89
imp 477 16341
imp 16342 89
imp 16338 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
spec 16346 5 3161
imp 1973 15795
imp 2010 15700
all 16351
imp 15805 15726
all 16353
all 16354
spec 1984 127 3161
spec 16355 17 16356
spec 16352 5 16357
spec 16350 1 16358
mp 1837 16359 3161
mp 1980 16349 16360
intro 16361
mp 16348 3161 16362
intro 16363
gen 16364
mp 1839 3161 16365
intro 16366
dne 16367
mp 16337 3161 16368
intro 16369
gen 16370
mp 1842 16336 16371
intro 16372
dne 16373
mp 1993 3161 16374
intro 16375
= 0 0
imp 206 16377
* 5 0
+ 16379 1
= 16380 17
imp 16381 89
imp 496 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 348 16387
imp 16388 89
imp 16378 16389
imp 16390 89
spec 1991 0 3161
intro 15301
mp 16378 3161 16393
spec 13931 1 13932
mp 348 16395 3161
subst 2219 1 0 3161 3456
mp 13929 16396 16397
intro 16398
dne 16399
intro 16400
mp 16388 16394 16401
intro 16402
mp 16391 16392 16403
intro 16404
mp 1993 3161 16405
intro 16406
mp 207 16376 16407
intro 16408
dne 16409
gen 16410
gen 16411
mp 1995 16315 16412
intro 16413
= 246 183
imp 16415 89
all 16416
imp 16417 89
imp 201 348
imp 16418 16419
spec 16079 208 16080
spec 16420 17 16421
spec 16083 1 16084
mp 112 16423 16330
mp 250 16422 16424
mp 1836 3161 12467
intro 16426
dne 16427
mp 540 16425 16428
mp 595 13933 16429
mp 13928 16430 13941
intro 16431
dne 16432
intro 16433
mp 1964 3161 16434
spec 1974 1 3161
mp 1837 16436 3161
intro 16437
intro 16438
mp 1977 16435 16439
intro 16440
intro 16441
gen 16442
gen 16443
gen 16444
gen 16445
mp 1985 16414 16446
intro 16447
+ 127 69
+ 0 70
= 16449 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
spec 1666 1 3161
spec 1665 5 16458
+ 142 69
= 16460 16450
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
all 16465
imp 16466 89
= 16449 1808
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
+ 142 163
+ 278 357
= 16475 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
all 16481
imp 16482 89
+ 278 163
+ 17 357
= 16484 16485
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
= 16475 16485
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
all 16497
imp 16498 89
imp 16492 16499
imp 16483 16500
= 2354 1707
imp 16502 89
all 16503
imp 16504 89
imp 16505 89
all 16506
imp 16507 89
= 2354 1698
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
all 16513
imp 16514 89
imp 1705 16515
imp 16508 16516
all 16517
spec 1929 1 3161
spec 1928 5 16519
spec 16518 17 16520
spec 16501 0 16521
+ 127 70
= 16460 16523
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
all 16528
imp 16529 89
= 1656 16476
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
all 16535
imp 16536 89
imp 16492 16537
spec 1717 1 3161
spec 1716 17 16539
spec 16538 5 16540
= 70 278
imp 16542 89
all 16543
imp 16544 89
+ 278 1789
= 16546 13809
imp 16547 89
all 16548
imp 16549 89
imp 16550 89
all 16551
imp 16552 89
imp 16553 16492
imp 16545 16554
= 357 614
imp 16556 89
all 16557
imp 16558 89
imp 13828 1705
imp 16559 16560
all 16561
spec 1939 1 3161
spec 1938 127 16563
spec 16562 17 16564
spec 16555 5 16565
mp 1946 3161 3161
intro 16567
intro 16568
mp 1948 3161 16569
intro 16570
dne 16571
mp 599 3161 3161
intro 16573
intro 16574
mp 1945 16572 16575
intro 16576
dne 16577
mp 599 16566 16578
mp 1689 16579 3161
mp 16530 16541 16580
mp 16474 16522 16581
spec 1725 1 3161
spec 1724 17 16583
mp 533 3161 3161
intro 16585
intro 16586
mp 1948 3161 16587
intro 16588
dne 16589
mp 533 16584 16590
mp 16467 16582 16591
mp 16457 16459 16592
mp 387 3161 16593
mp 599 3161 16578
imp 2122 533
imp 485 16596
all 16597
imp 16598 89
imp 16545 16599
imp 16600 89
imp 16601 89
imp 14542 16602
mp 16601 3161 3161
intro 16604
intro 16605
mp 16603 3161 16606
intro 16607
dne 16608
mp 16598 3161 3161
intro 16610
intro 16611
mp 16600 16609 16612
intro 16613
dne 16614
spec 16597 1 16615
= 1807 16450
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
all 16621
imp 16622 89
spec 1665 127 16458
+ 614 163
= 16625 16476
imp 16626 89
all 16627
imp 16628 89
imp 16629 89
all 16630
imp 16631 89
= 16625 16485
imp 16633 89
all 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
imp 16492 16639
imp 16632 16640
+ 621 1695
= 16642 1707
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
= 16642 1698
imp 16650 89
all 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 1705 16656
imp 16649 16657
all 16658
spec 1928 127 16519
spec 16659 17 16660
spec 16641 0 16661
= 16460 14323
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
all 16667
imp 16668 89
spec 16538 127 16540
= 70 614
imp 16671 89
all 16672
imp 16673 89
= 13879 13821
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
imp 16680 89
imp 16681 16492
imp 16674 16682
= 357 621
imp 16684 89
all 16685
imp 16686 89
imp 14004 1705
imp 16687 16688
all 16689
spec 1938 142 16563
spec 16690 17 16691
spec 16683 127 16692
mp 485 16693 3161
+ 142 1792
= 16546 16695
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
+ 614 2435
= 16703 13821
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
+ 614 2437
= 14038 16711
imp 16712 89
all 16713
imp 16714 89
imp 16715 89
all 16716
imp 16717 89
imp 16710 16718
+ 17 1467
= 16720 13903
imp 16721 89
all 16722
imp 16723 89
imp 16724 89
all 16725
imp 16726 89
imp 14004 16727
all 16728
spec 1717 142 3161
spec 16729 127 16730
spec 16719 17 16731
mp 16702 16732 3161
mp 15501 16694 16733
mp 16669 16670 16734
mp 1815 16662 16735
mp 533 16584 3161
mp 16467 16736 16737
mp 16623 16624 16738
mp 599 16616 16739
mp 485 16740 3161
intro 16741
intro 16742
gen 16743
mp 1951 16595 16744
intro 16745
mp 1954 16594 16746
intro 16747
intro 16748
intro 16749
gen 16750
gen 16751
gen 16752
gen 16753
mp 1963 16448 16754
intro 16755
+ 142 2437
= 13879 16757
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
+ 614 1467
+ 278 1469
= 16765 16766
imp 16767 89
all 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
* 621 466
+ 278 16774
= 16775 16757
imp 16776 89
all 16777
imp 16778 89
spec 16771 69 3161
* 614 69
+ 142 16781
* 614 70
+ 127 16783
= 16782 16784
spec 16777 70 3161
= 16775 1
* 1494 5
+ 142 16788
* 13290 17
+ 278 16790
= 16791 1
+ 278 1494
= 16793 1
= 13808 1
+ 127 14756
* 13290 5
+ 142 16797
= 16798 1
* 17 614
* 1 16800
+ 16801 127
* 621 163
+ 142 16803
= 1 16804
= 16804 1
+ 127 16801
spec 3473 16801 3474
= 16804 143
= 16803 1
* 614 13708
* 621 14636
= 16812 1
* 1 1494
* 5 13290
= 16815 59
* 1 621
= 2437 16817
spec 66 614 3161
spec 16818 17 16819
refl 16814
law 16821
subst 16816 1494 16800 16820 16822
* 1 614
* 16824 17
* 5 621
* 16826 1
* 5 2437
= 16827 16828
spec 85 614 15033
spec 16829 17 16830
* 1792 17
* 2435 127
= 16833 14525
spec 16818 1 16819
refl 16832
law 16836
subst 16834 1792 16824 16835 16837
= 1 16833
* 2435 1
* 621 59
= 16840 16841
* 1467 1
* 792 59
= 16843 16844
all 16845
spec 86 614 3161
spec 16846 1 16847
spec 16842 17 16848
subst 16839 16832 16811 16849 16837
subst 16813 16832 16825 16838 16850
subst 16813 16825 16814 16831 16851
subst 16813 16814 16801 16823 16852
= 16803 2437
refl 16783
law 16855
subst 16854 70 13708 14528 16856
subst 16810 16811 16801 16853 16857
refl 16784
law 16859
subst 16809 16783 16801 16858 16860
subst 16806 16807 16802 16808 16861
subst 16805 16784 16802 16862 16860
= 16798 143
= 16797 1
* 16800 1
* 14334 5
= 16867 1
* 17 16824
* 127 16826
= 16870 1
* 13708 614
spec 15062 614 15063
* 70 614
* 163 621
= 16875 16817
refl 16874
law 16877
subst 16876 70 13708 14528 16878
= 1 16875
spec 14929 614 15073
subst 16880 16874 16869 16881 16878
subst 16871 16874 16872 16879 16882
subst 16871 16872 16801 16873 16883
* 17 1792
* 127 2435
= 16886 357
refl 16885
law 16888
subst 16887 1792 16824 16835 16889
* 14334 1
* 127 2437
= 16891 16892
spec 15071 614 15072
spec 16893 1 16894
subst 16868 16885 16869 16890 16895
subst 16868 16869 16801 16884 16896
= 16797 64
refl 14756
law 16899
subst 16898 1494 16800 16820 16900
subst 16865 16866 16801 16897 16901
refl 16796
law 16903
subst 16864 14756 16801 16902 16904
subst 16799 16807 16802 16808 16905
subst 16799 16802 16784 16863 16906
+ 142 64
= 13808 16908
= 1 13290
refl 1494
law 16911
subst 16910 1494 278 3161 16912
refl 1682
law 16914
subst 16909 278 1494 16913 16915
subst 16795 16796 16784 16907 16916
subst 16794 1682 16784 16917 3161
+ 278 13708
= 16791 16919
refl 16789
law 16921
subst 16920 1494 278 3161 16922
subst 16792 1681 16784 16918 16923
* 5 16800
+ 16925 142
= 1 16791
+ 142 16925
= 3483 8401
spec 15 142 3161
spec 16929 16925 16930
= 16791 3483
= 16790 1
* 16800 5
* 14334 17
= 16935 1
* 5 614
* 17 16937
* 17 621
* 127 16939
= 16940 1
* 14388 614
= 15055 15078
spec 14930 17 14931
spec 16943 614 16944
* 69 614
* 466 621
= 16947 16817
spec 14526 5 14527
refl 16946
law 16950
subst 16948 69 14388 16949 16951
= 1 16947
= 2096 15010
spec 15071 5 15072
spec 16954 614 16955
subst 16953 16946 16938 16956 16951
subst 16941 16946 16942 16952 16957
subst 16941 16942 16925 16945 16958
* 17 1789
* 127 2693
= 16961 357
spec 16818 5 16819
refl 16960
law 16964
subst 16962 1789 16937 16963 16965
spec 16893 5 16894
subst 16936 16960 16938 16966 16967
subst 16936 16938 16925 16959 16968
= 16790 13708
refl 16788
law 16971
subst 16970 1494 16800 16820 16972
subst 16933 16934 16925 16969 16973
subst 16932 16788 16925 16974 16922
subst 16792 16928 16926 16931 16975
subst 16927 16789 16926 16976 16922
= 16775 3483
= 16774 1
* 614 14388
* 621 2142
= 16981 1
* 5 1494
* 17 13290
= 16984 70
refl 16983
law 16986
subst 16985 1494 16800 16820 16987
* 16937 17
* 16939 1
* 17 2437
= 16990 16991
spec 14930 614 14931
spec 16992 17 16993
* 1789 17
* 2693 127
= 16996 14525
refl 16995
law 16998
subst 16997 1789 16937 16963 16999
= 1 16996
* 2693 1
* 621 70
= 17002 17003
spec 16846 5 16847
spec 17004 17 17005
subst 17001 16995 16980 17006 16999
subst 16982 16995 16989 17000 17007
subst 16982 16989 16983 16994 17008
subst 16982 16983 16925 16988 17009
= 16774 2437
refl 16781
law 17012
subst 17011 69 14388 16949 17013
subst 16979 16980 16925 17010 17014
refl 16782
law 17016
subst 16978 16781 16925 17015 17017
subst 16787 16928 16926 16931 17018
subst 16787 16926 16789 16977 17019
subst 16787 16789 16784 16924 17020
mp 16785 16786 17021
intro 17022
mp 16779 16780 17023
intro 17024
mp 16773 3161 17025
intro 17026
gen 17027
mp 1685 3161 17028
intro 17029
dne 17030
mp 16764 3161 17031
intro 17032
gen 17033
mp 1688 3161 17034
intro 17035
dne 17036
mp 13865 3161 17037
intro 17038
gen 17039
mp 1933 3161 17040
intro 17041
dne 17042
intro 17043
intro 17044
gen 17045
gen 17046
gen 17047
gen 17048
mp 1940 16756 17049
intro 17050
= 16546 13858
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
= 16703 16757
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
+ 621 1467
= 17066 16766
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
all 17071
imp 17072 89
+ 792 1452
+ 614 1454
= 17074 17075
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
all 17080
imp 17081 89
* 792 148
+ 621 17083
= 17084 16766
imp 17085 89
all 17086
imp 17087 89
spec 17080 150 3161
* 621 150
+ 614 17090
* 621 25
+ 142 17092
= 17091 17093
spec 17086 25 3161
= 17084 1
+ 614 13290
+ 17097 2435
* 792 142
+ 621 17099
+ 17100 4839
= 17101 1
+ 278 2693
+ 17103 2435
+ 614 15951
+ 17105 4839
= 17106 1
+ 13879 2693
+ 614 4839
+ 17109 15951
= 17110 1
+ 16757 2693
+ 278 1467
+ 17113 15951
= 17114 1
+ 16939 142
+ 16817 17116
* 792 150
+ 278 17118
= 1 17119
= 17119 1
+ 16817 16939
+ 142 17122
* 5 792
* 127 792
+ 17124 17125
+ 278 17126
= 17127 1
+ 142 16939
+ 16817 17129
+ 278 17125
+ 17124 17131
+ 17124 1
= 17132 17133
spec 16929 16939 16930
refl 17130
law 17136
subst 17134 17129 17116 17135 17137
+ 278 17133
+ 17124 3483
= 17139 17140
+ 614 8
+ 5 3311
= 17142 17143
all 17144
spec 34 142 3161
spec 17145 16817 17146
spec 17141 16939 17147
subst 17128 17130 17117 17138 17148
= 17119 3483
= 17118 1
* 621 42
* 792 1754
= 17153 1
+ 2437 2693
+ 1467 15951
= 17156 1
+ 16817 2693
+ 17124 15951
= 17159 17133
* 1 792
= 1469 17161
spec 66 621 3161
spec 17162 17 17163
refl 17158
law 17165
subst 17160 2693 16939 17164 17166
+ 1 15951
= 17156 17168
spec 17162 1 17163
refl 17155
law 17171
subst 17169 2437 16817 17170 17172
subst 17157 17158 17122 17167 17173
* 792 8
+ 1467 1469
= 17175 17176
* 976 8
+ 1452 1454
= 17178 17179
all 17180
spec 74 621 3161
spec 17181 1 17182
spec 17177 17 17183
subst 17154 17155 17122 17174 17184
= 17118 1469
+ 1 127
= 128 17187
spec 15 17 3161
spec 17188 1 17189
refl 17092
law 17191
subst 17186 25 42 17190 17192
subst 17151 17152 17122 17185 17193
refl 17093
law 17195
subst 17150 17092 17122 17194 17196
subst 17121 17123 17117 17149 17197
subst 17120 17093 17117 17198 17196
+ 16817 142
+ 17200 16939
+ 17124 278
+ 17202 17125
= 17203 1
+ 17202 1
= 17205 17140
+ 12127 5
+ 17207 1
+ 12127 8
= 17208 17209
all 17210
spec 23 16817 3161
spec 17211 142 17212
spec 17206 16939 17213
subst 17204 17130 17117 17138 17214
+ 17200 2693
+ 17202 15951
= 17217 17205
refl 17216
law 17219
subst 17218 2693 16939 17164 17220
= 17114 17168
= 17113 1
+ 142 16817
spec 16929 16817 16930
= 17113 3483
refl 16757
law 17227
subst 17226 2437 16817 17170 17228
subst 17223 17224 17200 17225 17229
refl 17112
law 17231
subst 17222 16757 17200 17230 17232
subst 17115 17216 17201 17221 17233
subst 17115 17201 17117 17215 17234
subst 17115 17117 17093 17199 17235
= 17110 17168
refl 17108
law 17238
subst 17237 13879 16757 3161 17239
subst 17111 17112 17093 17236 17240
+ 16939 278
+ 16826 17242
= 1 17110
+ 16826 278
+ 17245 16939
* 17 792
+ 17247 614
+ 17248 17125
= 17249 1
+ 278 16939
+ 16826 17251
+ 614 17125
+ 17247 17253
+ 17247 1
= 17254 17255
= 3311 11183
spec 15 278 3161
spec 17257 16939 17258
refl 17252
law 17260
subst 17256 17251 17242 17259 17261
+ 17248 1
+ 17247 3311
= 17263 17264
* 127 976
+ 17266 5
+ 17267 1
+ 17266 8
= 17268 17269
all 17270
spec 23 16826 3161
spec 17271 278 17272
spec 17265 16939 17273
subst 17250 17252 17243 17262 17274
+ 17245 2693
+ 17248 15951
= 17277 17263
refl 17276
law 17279
subst 17278 2693 16939 17164 17280
= 17109 1
+ 278 16826
spec 17257 16826 17258
= 17109 3311
spec 17162 5 17163
refl 13879
law 17287
subst 17285 2435 16826 17286 17288
subst 17282 17283 17245 17284 17289
subst 17237 13879 17245 17290 17239
subst 17111 17276 17246 17281 17291
subst 17111 17246 17243 17275 17292
subst 17244 17108 17243 17293 17239
+ 17242 16826
+ 17125 614
+ 17296 17247
= 17297 1
+ 16939 17245
+ 17125 17255
+ 17125 1
+ 17247 17301
= 17300 17302
* 142 976
+ 17304 8
+ 17304 1
+ 5 17306
= 17305 17307
all 17308
spec 34 16939 3161
spec 17309 16826 17310
spec 17303 278 17311
+ 16939 17283
+ 614 17247
+ 17125 17314
= 17315 17301
refl 17313
law 17317
subst 17316 17283 17245 17284 17318
+ 17296 1
+ 17125 3311
= 17320 17321
+ 17304 5
+ 17323 1
= 17324 17305
all 17325
spec 23 16939 3161
spec 17326 278 17327
spec 17322 16826 17328
subst 17298 17313 17299 17319 17329
subst 17298 17299 17243 17312 17330
+ 17242 2435
+ 17296 4839
= 17333 17320
refl 17332
law 17335
subst 17334 2435 16826 17286 17336
+ 1 4839
= 17106 17338
= 17105 1
= 17105 3311
refl 17103
law 17342
subst 17341 2693 16939 17164 17343
subst 17340 17251 17242 17259 17344
refl 17104
law 17346
subst 17339 17103 17242 17345 17347
subst 17107 17332 17295 17337 17348
subst 17107 17295 17243 17331 17349
subst 17107 17243 17108 17294 17350
subst 17107 17108 17093 17241 17351
= 17101 17338
refl 17098
law 17354
subst 17353 17097 17103 3161 17355
subst 17102 17104 17093 17352 17356
+ 14334 614
+ 16826 17358
= 1 17101
+ 17358 16826
* 142 792
+ 17362 621
+ 17363 17247
= 17364 1
+ 16826 614
+ 14334 17366
+ 17362 17255
+ 17362 1
+ 17247 17369
= 17368 17370
* 278 976
+ 17372 8
+ 17372 1
+ 5 17374
= 17373 17375
all 17376
spec 34 14334 3161
spec 17377 16826 17378
spec 17371 614 17379
+ 614 16826
+ 14334 17381
+ 621 17247
+ 17362 17383
= 17384 17369
spec 11190 16826 11191
refl 17382
law 17387
subst 17385 17381 17366 17386 17388
+ 17363 1
+ 17362 3316
= 17390 17391
+ 17372 5
+ 17393 1
= 17394 17373
all 17395
spec 23 14334 3161
spec 17396 614 17397
spec 17392 16826 17398
subst 17365 17382 17367 17389 17399
subst 17365 17367 17359 17380 17400
+ 17358 2435
+ 17363 4839
= 17403 17390
refl 17402
law 17405
subst 17404 2435 16826 17286 17406
= 17100 1
+ 614 14334
spec 11190 14334 11191
= 17100 3316
spec 17162 127 17163
refl 17097
law 17413
subst 17411 13290 14334 17412 17414
subst 17408 17409 17358 17410 17415
subst 17353 17097 17358 17416 17355
subst 17102 17402 17361 17407 17417
subst 17102 17361 17359 17401 17418
subst 17360 17098 17359 17419 17355
+ 16826 14334
+ 614 17421
+ 17247 17362
+ 621 17423
= 17424 1
+ 16826 17409
+ 621 17362
+ 17247 17427
= 17428 17255
refl 17426
law 17430
subst 17429 17409 17358 17410 17431
+ 621 17255
+ 17247 3316
= 17433 17434
spec 10918 16826 10919
spec 17435 14334 17436
subst 17425 17426 17359 17432 17437
= 17084 3316
= 17083 1
* 621 1754
* 792 1668
= 17442 1
+ 2435 13290
+ 4839 17099
= 17445 1
+ 16826 13290
+ 17247 17099
= 17448 17255
refl 17447
law 17450
subst 17449 13290 14334 17412 17451
+ 1 17099
= 17445 17453
refl 17444
law 17455
subst 17454 2435 16826 17286 17456
subst 17446 17447 17421 17452 17457
* 792 25
+ 4839 1469
= 17459 17460
spec 17181 5 17182
spec 17461 127 17462
subst 17443 17444 17421 17458 17463
= 17083 1469
spec 3473 5 3474
refl 17090
law 17467
subst 17465 150 1754 17466 17468
subst 17440 17441 17421 17464 17469
refl 17091
law 17471
subst 17439 17090 17421 17470 17472
subst 17096 17422 17359 17438 17473
subst 17096 17359 17098 17420 17474
subst 17096 17098 17093 17357 17475
mp 17094 17095 17476
intro 17477
mp 17088 17089 17478
intro 17479
mp 17082 3161 17480
intro 17481
gen 17482
mp 16760 3161 17483
intro 17484
dne 17485
mp 17073 3161 17486
intro 17487
gen 17488
mp 16763 3161 17489
intro 17490
dne 17491
mp 17065 3161 17492
intro 17493
gen 17494
mp 1685 3161 17495
intro 17496
dne 17497
mp 17058 3161 17498
intro 17499
gen 17500
mp 1688 3161 17501
intro 17502
dne 17503
intro 17504
intro 17505
gen 17506
gen 17507
gen 17508
gen 17509
mp 1930 17051 17510
intro 17511
mp 1892 3161 3161
intro 17513
intro 17514
mp 1894 3161 17515
intro 17516
dne 17517
mp 387 3161 3161
intro 17519
intro 17520
mp 1891 17518 17521
intro 17522
dne 17523
mp 387 3161 17524
mp 1894 3161 16587
intro 17526
dne 17527
mp 533 3161 17528
imp 599 533
imp 485 17530
all 17531
imp 17532 89
imp 14233 17533
imp 17534 89
imp 17535 89
imp 14542 17536
mp 17535 3161 3161
intro 17538
intro 17539
mp 17537 3161 17540
intro 17541
dne 17542
mp 17532 3161 3161
intro 17544
intro 17545
mp 17534 17543 17546
intro 17547
dne 17548
spec 17531 1 17549
mp 599 17550 3161
mp 533 17551 3161
intro 17552
intro 17553
gen 17554
mp 1898 17529 17555
intro 17556
mp 1901 17525 17557
intro 17558
intro 17559
gen 17560
gen 17561
gen 17562
mp 1908 17512 17563
intro 17564
imp 1861 89
all 17566
imp 17567 89
imp 15685 89
all 17569
imp 17570 89
spec 17569 1 3161
imp 1973 15685
imp 2010 15712
all 17574
imp 15805 15738
all 17576
all 17577
spec 1865 127 3161
spec 17578 17 17579
spec 17575 5 17580
spec 17573 1 17581
mp 1837 17582 3161
mp 1861 17572 17583
intro 17584
mp 17571 3161 17585
intro 17586
gen 17587
mp 1839 3161 17588
intro 17589
dne 17590
mp 17568 3161 17591
intro 17592
gen 17593
mp 1842 16336 17594
intro 17595
dne 17596
mp 1884 3161 17597
intro 17598
= 5 5
imp 206 17600
+ 59 17
= 17602 17
imp 17603 89
all 17604
imp 17605 89
imp 17606 89
imp 201 17607
imp 17608 89
imp 348 17609
imp 17610 89
imp 17601 17611
imp 17612 89
spec 1882 5 3161
intro 3369
mp 17601 3161 17615
mp 17610 17616 16401
intro 17617
mp 17613 17614 17618
intro 17619
mp 1884 3161 17620
intro 17621
mp 207 17599 17622
intro 17623
dne 17624
gen 17625
gen 17626
mp 1886 17565 17627
intro 17628
mp 1849 3161 16434
mp 540 3161 16428
spec 1852 5 3161
mp 1836 3161 15820
intro 17633
dne 17634
mp 1834 17632 17635
intro 17636
mp 1854 17631 17637
intro 17638
intro 17639
mp 1858 17630 17640
intro 17641
intro 17642
gen 17643
gen 17644
gen 17645
gen 17646
mp 1866 17629 17647
intro 17648
spec 455 1 3161
mp 348 17650 3161
imp 15597 89
all 17652
imp 17653 89
imp 15610 89
all 17655
imp 17656 89
subst 1868 5 208 3161 3369
= 7 183
imp 17659 89
all 17660
imp 17661 89
+ 16142 5
= 17663 142
imp 17664 89
all 17665
imp 17666 89
imp 17667 89
imp 17662 17668
imp 17669 89
imp 17670 89
all 17671
spec 418 1 3161
spec 417 17 17673
+ 16149 1
= 17675 278
imp 17676 89
imp 2496 17677
imp 17678 89
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
all 17683
imp 17684 89
+ 670 1
= 17686 614
imp 17687 89
imp 1170 17688
imp 17689 89
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
all 17694
imp 17695 89
spec 17694 1 3161
imp 688 17665
imp 17698 89
spec 17680 5 3161
mp 688 3161 3161
mp 17664 17701 3161
intro 17702
mp 17699 17700 17703
intro 17704
mp 17682 17697 17705
intro 17706
mp 17696 3161 17707
intro 17708
gen 17709
mp 17666 3161 17710
intro 17711
dne 17712
intro 17713
mp 17667 3161 3161
intro 17715
intro 17716
mp 17669 3161 17717
intro 17718
dne 17719
mp 17667 17714 17720
intro 17721
mp 17662 3161 3161
intro 17723
intro 17724
mp 17669 3161 17725
intro 17726
dne 17727
mp 17662 17722 17728
intro 17729
mp 17670 17730 3161
mp 17685 3161 17731
intro 17732
gen 17733
mp 17672 17674 17734
intro 17735
dne 17736
subst 17657 208 5 17658 17737
mp 17654 3161 17738
intro 17739
gen 17740
mp 211 17651 17741
intro 17742
dne 17743
intro 17744
gen 17745
gen 17746
mp 1846 17649 17747
intro 17748
mp 102 3161 14864
spec 92 1 3161
mp 92 3161 17751
intro 3161
intro 17753
gen 17754
mp 1825 17752 17755
intro 17756
mp 1828 17750 17757
intro 17758
gen 17759
mp 1832 17749 17760
intro 17761
imp 147 89
= 128 142
imp 17764 89
all 17765
imp 5860 89
= 8 278
imp 17768 89
all 17769
imp 17770 89
imp 17767 17771
spec 221 127 3161
spec 17772 17 17773
mp 17763 17774 3161
= 16484 15564
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 1628
imp 1628 17782
imp 17784 89
imp 17783 17785
= 143 278
+ 614 1695
+ 621 1697
= 17788 17789
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
all 17794
imp 17795 89
imp 17796 1645
imp 1645 17796
imp 17798 89
imp 17797 17799
imp 17800 89
imp 17787 17801
+ 621 1669
= 17803 1682
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
imp 17810 1777
imp 1777 17810
imp 17812 89
imp 17811 17813
imp 17814 89
imp 5857 17815
all 17816
imp 13865 14303
imp 14303 13865
imp 17819 89
imp 17818 17820
imp 17821 89
imp 120 17822
all 17823
all 17824
spec 1786 5 3161
spec 17825 127 17826
spec 17817 142 17827
spec 17802 1 17828
mp 17764 17829 3161
mp 17784 3161 3161
intro 17831
intro 17832
mp 17786 17830 17833
intro 17834
dne 17835
= 2437 1695
imp 17837 89
all 17838
imp 17839 89
imp 17840 1645
spec 17841 1 3161
+ 14679 2435
+ 14604 2437
= 17843 17844
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 1804
imp 1804 17851
imp 17853 89
imp 17852 17854
+ 2142 70
= 17856 2137
+ 1791 1
= 17858 1788
+ 14745 1467
+ 14708 1469
= 17860 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
all 17866
imp 17867 89
= 2437 5
imp 17869 89
all 17870
imp 17871 89
imp 17868 17872
imp 17872 17868
imp 17874 89
imp 17873 17875
imp 17876 89
imp 17859 17877
+ 14679 1
= 17879 5
* 614 621
+ 17881 1452
+ 127 1454
= 17882 17883
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
= 1469 5
imp 17891 89
all 17892
imp 17893 89
imp 17890 17894
imp 17894 17890
imp 17896 89
imp 17895 17897
imp 17898 89
imp 17880 17899
all 17900
+ 142 1012
+ 127 1014
= 17902 17903
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
all 17908
imp 17909 89
= 1454 5
imp 17911 89
all 17912
imp 17913 89
imp 17910 17914
imp 17914 17910
imp 17916 89
imp 17915 17917
imp 17918 89
imp 120 17919
all 17920
all 17921
spec 1786 278 3161
spec 17922 2142 17923
spec 17901 2137 17924
spec 17878 70 17925
+ 1791 163
= 17927 1
* 17 128
* 127 10990
= 17930 357
refl 17929
law 17932
subst 17931 128 142 3161 17933
+ 13708 2142
= 1 17930
= 17930 1
* 17 17187
+ 5 142
* 127 17939
= 17940 1
+ 70 2142
+ 163 1791
+ 1 1791
= 17943 17944
refl 17942
law 17946
subst 17945 70 13708 14528 17947
* 127 8
+ 163 357
= 17949 17950
* 142 8
+ 1695 1697
= 17952 17953
all 17954
spec 74 17 3161
spec 17955 1 17956
spec 17951 127 17957
subst 17941 17942 17935 17948 17958
spec 3473 1 3474
subst 17931 128 17187 17960 17933
subst 17937 17938 17935 17959 17961
subst 17936 17929 17935 17962 17933
+ 2142 13708
= 17858 17944
spec 15 2142 3161
spec 17965 13708 17966
= 17927 17858
refl 17856
law 17969
subst 17968 70 13708 14528 17970
subst 17928 17964 17935 17967 17971
subst 17928 17935 17929 17963 17972
subst 17928 17929 2137 17934 17973
mp 17857 17926 17974
mp 17852 3161 3161
intro 17976
intro 17977
mp 17855 17975 17978
intro 17979
dne 17980
+ 14604 2435
+ 14679 2437
= 17982 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
+ 14708 1467
= 17991 13997
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
all 17996
imp 17997 89
= 16720 17861
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 17998 18005
+ 127 1452
+ 17 1454
= 18007 18008
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
all 18013
imp 18014 89
+ 17 1452
= 18016 17883
imp 18017 89
all 18018
imp 18019 89
imp 18020 89
all 18021
imp 18022 89
imp 18015 18023
all 18024
spec 1717 278 3161
spec 18025 2137 18026
spec 18006 2142 18027
mp 17990 18028 3161
mp 17851 17981 18029
mp 1804 17842 18030
mp 1628 17836 18031
mp 17782 3161 18032
intro 18033
gen 18034
mp 17766 17775 18035
intro 18036
dne 18037
mp 16669 16670 18038
mp 1815 3161 18039
intro 18040
imp 16632 1628
imp 1628 16632
imp 18043 89
imp 18042 18044
+ 614 1697
= 16642 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 1645
imp 1645 18053
imp 18055 89
imp 18054 18056
imp 18057 89
imp 5692 18058
+ 792 1669
= 18060 1682
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
all 18065
imp 18066 89
imp 18067 1777
imp 1777 18067
imp 18069 89
imp 18068 18070
imp 18071 89
imp 5696 18072
all 18073
spec 17825 142 17826
spec 18074 127 18075
spec 18059 1 18076
mp 144 18077 3161
mp 18043 3161 3161
intro 18079
intro 18080
mp 18045 18078 18081
intro 18082
dne 18083
imp 17990 1804
imp 1804 17990
imp 18086 89
imp 18085 18087
+ 2137 70
= 18089 2142
+ 1788 1
= 18091 1791
+ 14745 1469
= 17991 18093
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
all 18098
imp 18099 89
imp 18100 17872
imp 17872 18100
imp 18102 89
imp 18101 18103
imp 18104 89
imp 18092 18105
+ 14604 1
= 18107 5
* 614 792
+ 18109 1452
= 18110 17883
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 18117 17894
imp 17894 18117
imp 18119 89
imp 18118 18120
imp 18121 89
imp 18108 18122
all 18123
spec 17922 2137 17923
spec 18124 2142 18125
spec 18106 70 18126
+ 1788 163
= 18128 1
* 17 143
* 127 577
= 18131 357
refl 18130
law 18133
subst 18132 143 127 3161 18134
+ 13708 2137
= 1 18131
= 18131 1
* 17 3472
+ 5 278
* 127 18140
= 18141 1
+ 70 2137
+ 163 1788
+ 1 1788
= 18144 18145
refl 18143
law 18147
subst 18146 70 13708 14528 18148
spec 17951 142 17957
subst 18142 18143 18136 18149 18150
spec 16929 1 16930
subst 18132 143 3472 18152 18134
subst 18138 18139 18136 18151 18153
subst 18137 18130 18136 18154 18134
+ 2137 13708
= 18091 18145
spec 15 2137 3161
spec 18157 13708 18158
= 18128 18091
refl 18089
law 18161
subst 18160 70 13708 14528 18162
subst 18129 18156 18136 18159 18163
subst 18129 18136 18130 18155 18164
subst 18129 18130 2142 18135 18165
mp 18090 18127 18166
mp 18085 3161 3161
intro 18168
intro 18169
mp 18088 18167 18170
intro 18171
dne 18172
mp 17990 18173 3161
mp 1804 17842 18174
mp 1628 18084 18175
mp 16632 3161 18176
intro 18177
gen 18178
mp 146 3161 18179
intro 18180
dne 18181
mp 1815 3161 18182
intro 18183
mp 17763 18041 18184
intro 18185
dne 18186
intro 18187
intro 18188
gen 18189
gen 18190
gen 18191
gen 18192
gen 18193
mp 1822 17762 18194
intro 18195
+ 148 1672
= 1681 18197
imp 18198 89
all 18199
imp 18200 89
imp 18201 89
all 18202
imp 18203 89
imp 18204 1777
imp 1777 18204
imp 18206 89
imp 18205 18207
+ 278 17
+ 18209 1792
= 16546 18210
imp 18211 89
all 18212
imp 18213 89
imp 18214 89
all 18215
imp 18216 89
imp 18217 14303
imp 14303 18217
imp 18219 89
imp 18218 18220
imp 18221 89
+ 1727 2437
= 13820 18223
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
all 18228
imp 18229 89
imp 18230 14420
imp 14420 18230
imp 18232 89
imp 18231 18233
imp 18234 89
all 18235
spec 1742 127 3161
spec 18236 17 18237
spec 18222 1 18238
mp 18205 3161 3161
intro 18240
intro 18241
mp 18208 18239 18242
intro 18243
dne 18244
= 1 150
refl 25
law 18247
subst 18246 25 5 3161 18248
subst 16553 5 25 18249 3161
mp 18204 18245 18250
intro 18251
mp 1778 3161 18252
mp 18206 3161 3161
intro 18254
intro 18255
mp 18208 18239 18256
intro 18257
dne 18258
mp 1777 18259 3161
subst 16553 25 5 3161 18260
intro 18261
mp 1779 18253 18262
intro 18263
intro 18264
gen 18265
gen 18266
gen 18267
gen 18268
mp 1787 18196 18269
intro 18270
imp 383 2012
imp 136 18272
spec 229 5 3161
spec 18273 1 18274
= 767 17939
imp 18276 89
all 18277
imp 18278 89
imp 18279 136
imp 1924 18280
+ 127 1789
= 18282 13809
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
all 18287
imp 18288 89
= 184 18140
imp 18290 89
all 18291
imp 18292 89
imp 18293 123
imp 18289 18294
all 18295
spec 1762 17 3161
spec 18296 5 18297
spec 18281 1 18298
mp 1705 18299 3161
= 128 1754
imp 18301 89
all 18302
imp 18303 89
spec 13068 42 13069
mp 1767 18305 3161
spec 18302 1 3161
mp 11002 18307 17190
intro 18308
mp 18304 18306 18309
mp 1758 18300 18310
mp 123 18275 18311
= 7 1671
imp 18313 89
all 18314
imp 18315 89
= 184 17939
imp 18317 89
all 18318
imp 18319 89
imp 18320 123
imp 1917 18321
spec 18296 1 18297
spec 18322 5 18323
= 13700 15486
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
all 18329
imp 18330 89
imp 1924 18331
= 14028 13858
imp 18333 89
all 18334
imp 18335 89
imp 18336 89
all 18337
imp 18338 89
imp 18289 18339
all 18340
spec 1717 17 3161
spec 18341 5 18342
spec 18332 1 18343
mp 1705 18344 3161
mp 1714 18324 18345
= 128 1671
imp 18347 89
all 18348
imp 18349 89
spec 13076 10831 13081
mp 540 18351 3161
= 18 10831
spec 18348 5 3161
spec 17188 5 17189
mp 18353 18354 18355
intro 18356
mp 18350 18352 18357
mp 18316 18346 18358
mp 219 18312 18359
intro 18360
intro 18361
intro 18362
gen 18363
gen 18364
gen 18365
mp 1773 18271 18366
intro 18367
+ 1754 1
= 18369 17
imp 18370 89
all 18371
imp 18372 89
= 767 1668
imp 18374 89
all 18375
imp 18376 89
+ 1668 1
= 18378 5
imp 18379 89
all 18380
imp 18381 89
imp 18382 5522
imp 18377 18383
spec 5535 42 5536
spec 18384 5 18385
mp 1758 18386 3161
imp 201 18382
imp 1917 18388
+ 17 278
+ 18390 1
= 18391 5
imp 18392 89
all 18393
imp 18394 89
imp 201 18395
imp 18289 18396
all 18397
spec 1752 17 3161
spec 18398 1 18399
spec 18389 5 18400
mp 1714 18401 18345
imp 391 540
spec 661 5 3161
spec 18403 1 18404
mp 215 18405 3161
mp 496 18402 18406
mp 18373 18387 18407
mp 5509 5510 18408
intro 18409
dne 18410
intro 18411
intro 18412
gen 18413
gen 18414
gen 18415
mp 1763 18368 18416
intro 18417
= 25 183
imp 18419 89
all 18420
imp 18421 89
imp 5522 136
imp 13066 18423
= 143 17
imp 18425 89
all 18426
imp 18427 89
imp 123 737
imp 18428 18429
all 18430
spec 140 5 3161
spec 18431 6 18432
spec 18424 1 18433
spec 117 5 3161
mp 18422 18434 18435
mp 201 18436 3161
+ 11012 1
= 18438 17
imp 18439 89
all 18440
imp 18441 89
= 174 17
imp 18443 89
all 18444
imp 18445 89
= 18438 150
imp 18447 89
all 18448
imp 18449 89
+ 142 278
+ 18451 1
= 18452 148
imp 18453 89
all 18454
imp 18455 89
= 149 5
imp 18457 89
all 18458
imp 18459 89
= 18452 5
imp 18461 89
all 18462
imp 18463 89
imp 18460 18464
imp 18456 18465
+ 278 614
+ 18467 1
= 18468 17
imp 18469 89
all 18470
imp 18471 89
= 18468 5
imp 18473 89
all 18474
imp 18475 89
imp 123 18476
imp 18472 18477
all 18478
spec 140 1671 3161
spec 18479 25 18480
spec 18466 5 18481
= 143 142
imp 18483 89
all 18484
imp 18485 89
= 18452 10990
imp 18487 89
all 18488
imp 18489 89
imp 5860 18490
imp 18486 18491
= 3483 278
imp 18493 89
all 18494
imp 18495 89
+ 18209 1
= 18497 577
imp 18498 89
all 18499
imp 18500 89
imp 123 18501
imp 18496 18502
all 18503
= 3311 127
imp 18505 89
all 18506
imp 18507 89
= 9680 150
imp 18509 89
all 18510
imp 18511 89
imp 123 18512
imp 18508 18513
all 18514
all 18515
spec 159 17 3161
spec 18516 17 18517
spec 18504 127 18518
spec 18492 1 18519
spec 107 17 3161
mp 15170 18520 18521
imp 207 5860
imp 14303 18523
spec 1631 127 3161
spec 18524 1 18525
mp 1777 18526 18251
mp 207 18527 3161
mp 737 18522 18528
mp 18450 18482 18529
= 150 1
imp 18531 18460
spec 125 25 3161
spec 18532 5 18533
mp 120 18534 3161
mp 18446 18530 18535
intro 18536
imp 5532 15924
spec 204 17 3161
spec 18538 5 18539
mp 3102 18540 3161
+ 17 0
= 11951 1
= 11951 128
refl 18542
law 18545
subst 18544 0 1 16397 18546
subst 18543 25 5 3161 18547
= 1 11951
add0 17
law 18550
subst 18549 18542 17 18551 18546
subst 3219 18542 5 18548 18552
mp 37 18541 18553
intro 18554
mp 207 18537 18555
mp 18442 3161 18556
intro 18557
gen 18558
mp 122 18437 18559
intro 18560
dne 18561
intro 18562
intro 18563
gen 18564
gen 18565
gen 18566
mp 1753 18418 18567
intro 18568
= 1706 2355
imp 18570 89
all 18571
imp 18572 89
imp 18573 89
all 18574
imp 18575 89
= 13700 2256
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
imp 18583 1777
spec 1666 17 3161
spec 18584 1 18585
+ 1727 1695
+ 11951 1697
= 18587 18588
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
all 18593
imp 18594 89
+ 1671 1669
+ 18542 1672
= 18596 18597
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
= 1909 2256
imp 18605 89
all 18606
imp 18607 89
imp 18608 89
all 18609
imp 18610 89
imp 18604 18611
+ 1668 1789
+ 1671 1792
= 18613 18614
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
all 18619
imp 18620 89
imp 18621 13865
all 18622
+ 1668 2435
+ 1671 2437
= 18624 18625
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
all 18630
imp 18631 89
+ 142 2435
= 18633 13880
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 18632 18640
all 18641
all 18642
spec 1693 17 3161
spec 18643 1 18644
spec 18623 0 18645
spec 18612 5 18646
+ 877 1669
= 18648 1910
imp 18649 89
all 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
+ 5 0
= 1 18542
add0 5
law 18658
refl 18656
law 18660
subst 18657 18656 5 18659 18661
refl 8
law 18663
spec 18332 8 18343
mp 1735 18665 3161
subst 18331 8 8 18664 18666
subst 18655 5 18656 18662 18667
mp 18595 18647 18668
mp 18576 18586 18669
intro 18670
mp 1736 3161 18671
= 18587 1707
imp 18673 89
all 18674
imp 18675 89
imp 18676 89
all 18677
imp 18678 89
+ 877 1672
= 13700 18680
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18655 18687
spec 18341 8 18342
spec 18688 5 18689
+ 11938 1672
= 13700 18691
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 18611 18604
imp 13865 18621
all 18700
imp 18640 18632
all 18702
all 18703
spec 1722 17 3161
spec 18704 1 18705
spec 18701 0 18706
spec 18699 5 18707
imp 1777 18583
spec 1725 17 3161
spec 18709 1 18710
mp 1645 18711 3161
mp 18576 18708 18712
subst 18698 8 8 18664 18713
subst 18655 18656 5 18659 18714
mp 18679 18690 18715
intro 18716
mp 1737 18672 18717
intro 18718
gen 18719
gen 18720
gen 18721
mp 1743 18569 18722
intro 18723
= 1696 2355
imp 18725 89
all 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
+ 17 15636
= 18732 1657
imp 18733 89
all 18734
imp 18735 89
spec 18729 0 3161
+ 5 15629
= 18738 16450
spec 18734 1 3161
= 18732 1
= 163 1
+ 0 163
= 1 18743
= 18743 1
+ 0 13708
spec 3 13708 3161
= 18743 2
refl 16450
law 18749
subst 18748 70 13708 14528 18750
subst 18745 18746 13708 18747 18751
subst 18744 16450 13708 18752 18750
subst 18742 13708 16450 18753 14528
subst 14524 70 5 3161 14530
subst 2012 70 16450 18754 18755
= 18732 25
refl 18738
law 18758
subst 18757 15629 0 15642 18759
subst 18741 18656 5 18659 18760
subst 18741 5 16450 18756 18761
mp 18739 18740 18762
intro 18763
mp 18736 18737 18764
intro 18765
mp 18731 3161 18766
intro 18767
gen 18768
mp 1627 3161 18769
intro 18770
dne 18771
intro 18772
gen 18773
gen 18774
mp 1726 18724 18775
intro 18776
+ 127 278
+ 18778 1789
+ 11012 1792
= 18779 18780
imp 18781 89
all 18782
imp 18783 89
imp 18784 89
all 18785
imp 18786 89
+ 142 614
+ 18788 2435
+ 18451 2437
= 18789 18790
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
+ 18778 1494
= 18798 18780
imp 18799 89
all 18800
imp 18801 89
spec 18795 5 3161
spec 18800 1 3161
= 18798 1
+ 17 1681
+ 127 16793
= 18807 1
+ 17 1682
+ 127 13808
= 18810 1
+ 14910 1671
+ 11012 1789
= 1 18813
= 18813 1
+ 1671 14910
+ 11012 16937
= 18817 1
+ 14910 127
+ 17 18819
+ 16937 1
+ 127 18821
+ 16937 128
= 18822 18823
spec 10852 14910 10853
spec 18824 127 18825
+ 127 14910
+ 17 18827
+ 142 16937
+ 127 18829
= 18830 128
spec 3473 14910 3474
refl 18828
law 18833
subst 18831 18827 18819 18832 18834
= 18438 11119
spec 10993 127 10994
spec 18836 14910 18837
subst 18818 18828 18820 18835 18838
subst 18818 18820 18812 18826 18839
= 18813 18438
= 1792 16824
spec 66 278 3161
spec 18842 1 18843
refl 1673
law 18845
subst 18841 1672 14910 18844 18846
subst 18815 18816 18812 18840 18847
subst 18814 1673 18812 18848 18846
= 18810 128
= 13808 143
subst 18851 1672 14910 18844 16915
subst 16795 18827 18819 18832 18852
refl 18809
law 18854
subst 18850 1682 18819 18853 18855
subst 18811 18820 18812 18826 18856
subst 18811 18812 1673 18849 18857
= 18807 128
refl 18806
law 18860
subst 18859 1681 1682 3161 18861
subst 18808 18809 1673 18858 18862
* 5 278
+ 18864 1668
= 1 18807
+ 18864 142
+ 17 18867
+ 16800 1
+ 127 18869
+ 16800 128
= 18870 18871
spec 10852 18864 10853
spec 18872 142 18873
+ 142 18864
spec 16929 18864 16930
= 16793 3483
spec 18842 5 18843
refl 1681
law 18879
subst 18877 1669 18864 18878 18880
subst 16794 18875 18867 18876 18881
subst 18859 1681 18867 18882 18861
subst 18808 18868 18865 18874 18883
subst 18866 18806 18865 18884 18861
+ 1668 18864
+ 18778 16800
= 18887 1
+ 17 18875
+ 278 16800
+ 127 18890
= 18891 128
refl 18889
law 18893
subst 18892 18875 18867 18876 18894
+ 18778 1
+ 127 3483
= 18896 18897
spec 10993 142 10994
spec 18898 18864 18899
subst 18888 18889 18868 18895 18900
subst 18888 18868 18865 18874 18901
= 18798 18896
refl 1670
law 18904
subst 18903 1669 18864 18878 18905
subst 18805 18886 18865 18902 18906
subst 18805 18865 18806 18885 18907
subst 18805 18806 1673 18863 18908
mp 1674 18804 18909
intro 18910
mp 18802 18803 18911
intro 18912
mp 18797 3161 18913
intro 18914
gen 18915
mp 1685 3161 18916
intro 18917
dne 18918
mp 18787 3161 18919
intro 18920
gen 18921
mp 1688 3161 18922
intro 18923
dne 18924
intro 18925
gen 18926
gen 18927
gen 18928
gen 18929
mp 1723 18777 18930
intro 18931
spec 15499 1 3161
= 1698 1696
spec 15488 5 3161
+ 142 1038
= 1 18936
refl 1696
law 18938
subst 18937 1696 1698 3161 18939
mp 18934 18935 18940
intro 18941
mp 15490 18933 18942
intro 18943
mp 15501 3161 18944
intro 18945
gen 18946
mp 1701 3161 18947
intro 18948
dne 18949
mp 15493 3161 18950
intro 18951
gen 18952
mp 1704 3161 18953
intro 18954
dne 18955
intro 18956
gen 18957
gen 18958
gen 18959
mp 1718 18932 18960
intro 18961
+ 278 2437
= 16703 18963
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
= 16793 16695
imp 18971 89
all 18972
imp 18973 89
spec 18968 5 3161
spec 18972 1 3161
= 18806 18809
+ 1 16793
+ 1 13808
= 18978 18979
= 16793 13808
imp 18980 18981
+ 1 17097
= 18983 13
= 17097 5
imp 18984 18985
all 18986
spec 46 1681 3161
spec 18987 1682 18988
spec 18982 17 18989
= 1 18810
subst 18991 18809 18812 18857 18855
subst 18815 18812 18809 18992 18848
subst 18805 1673 18809 18993 3161
= 1 18798
subst 18995 1670 18865 18907 18905
subst 18808 18865 1670 18996 18884
subst 18808 1670 18809 18994 18997
mp 18977 18990 18998
mp 1683 18976 18999
intro 19000
mp 18974 18975 19001
intro 19002
mp 18970 3161 19003
intro 19004
gen 19005
mp 1676 3161 19006
intro 19007
dne 19008
mp 16702 3161 19009
intro 19010
gen 19011
mp 1679 3161 19012
intro 19013
dne 19014
intro 19015
gen 19016
gen 19017
gen 19018
gen 19019
mp 1694 18962 19020
intro 19021
+ 127 161
= 1697 19023
imp 19024 89
all 19025
imp 19026 89
= 1697 161
imp 19028 89
all 19029
imp 19030 89
= 1672 10990
imp 19032 89
all 19033
imp 19034 89
= 1672 142
imp 19036 89
all 19037
imp 19038 89
imp 19035 19039
imp 14303 19040
= 1792 18
imp 19042 89
all 19043
imp 19044 89
= 1792 17
imp 19046 89
all 19047
imp 19048 89
imp 19045 19049
imp 14420 19050
all 19051
spec 1654 127 3161
spec 19052 17 19053
spec 19041 163 19054
= 163 163
spec 19029 5 3161
refl 163
law 19058
mp 19056 19057 19059
intro 19060
mp 19031 19055 19061
= 357 1656
spec 19025 1 3161
= 1695 1
= 1 19023
refl 1656
law 19067
subst 19066 1656 1657 3161 19068
+ 0 1695
= 1 19070
= 19070 1
+ 0 14525
spec 3 14525 3161
= 19070 2
refl 1657
law 19076
subst 19075 357 14525 15039 19077
subst 19072 19073 14525 19074 19078
subst 19071 1657 14525 19079 19077
subst 19065 14525 1657 19080 15039
subst 19065 1657 1656 19069 19081
mp 19063 19064 19082
intro 19083
mp 19027 19062 19084
mp 1934 3161 19085
intro 19086
gen 19087
mp 1660 3161 19088
intro 19089
dne 19090
mp 361 3161 19091
intro 19092
gen 19093
mp 1663 3161 19094
intro 19095
dne 19096
intro 19097
gen 19098
gen 19099
mp 1667 19022 19100
intro 19101
= 357 10831
imp 19103 89
all 19104
imp 19105 89
= 1697 18
imp 19107 89
all 19108
imp 19109 89
imp 19110 1777
imp 15114 19111
= 1672 18
imp 19113 89
all 19114
imp 19115 89
imp 19116 14303
imp 14693 19117
all 19118
spec 1649 17 3161
spec 19119 1 19120
spec 19112 5 19121
mp 1645 19122 3161
subst 1777 8 13 11004 3161
mp 19106 19123 19124
intro 19125
intro 19126
gen 19127
gen 19128
gen 19129
mp 1655 19102 19130
intro 19131
= 1697 1727
imp 19133 89
all 19134
+ 877 1
= 19136 142
imp 19137 89
all 19138
imp 19139 89
spec 102 142 3161
subst 14420 0 17 13941 19141
intro 19142
= 128 0
imp 19144 89
all 19145
imp 19146 89
spec 1636 17 3161
+ 0 142
= 18438 19149
imp 19150 89
all 19151
imp 19152 89
+ 0 5
= 10991 19154
imp 19155 89
all 19156
imp 19157 89
= 143 0
imp 19159 89
all 19160
imp 19161 89
imp 19158 19162
= 4041 18
imp 19164 89
all 19165
imp 19166 89
= 3483 17
imp 19168 89
all 19169
imp 19170 89
imp 19167 19171
all 19172
spec 181 17 3161
spec 19173 0 19174
spec 19163 127 19175
= 19136 19149
imp 19177 89
all 19178
imp 19179 89
= 18438 877
imp 19181 89
all 19182
imp 19183 89
= 18452 8384
imp 19185 89
all 19186
imp 19187 89
+ 8384 1
= 19189 5
imp 19190 89
all 19191
imp 19192 89
imp 19193 18464
imp 19188 19194
+ 0 127
spec 18479 1727 18480
spec 19195 19196 19197
= 1671 1727
= 11012 1
imp 19200 18464
spec 125 1671 3161
spec 19201 1727 19202
= 1 877
refl 1727
law 19205
subst 19204 1727 1671 11069 19206
mp 19199 19203 19207
mp 19184 19198 19208
= 143 19149
imp 19210 89
all 19211
imp 19212 89
= 19189 278
imp 19214 89
all 19215
imp 19216 89
imp 5860 19193
imp 19217 19218
+ 8388 1
= 19220 17
imp 19221 89
all 19222
imp 19223 89
= 19220 5
imp 19225 89
all 19226
imp 19227 89
imp 123 19228
imp 19224 19229
all 19230
spec 140 1727 3161
spec 19231 127 19232
spec 19219 19196 19233
mp 19140 19234 3161
= 127 19196
imp 11450 5860
spec 125 127 3161
spec 19237 19196 19238
= 1 19149
spec 3 127 3161
refl 19196
law 19242
subst 19240 19196 127 19241 19243
mp 19236 19239 19244
mp 19213 19235 19245
mp 19180 19209 19246
mp 19153 19176 19247
mp 19147 19148 19248
mp 1847 19143 19249
intro 19250
= 15899 142
imp 19252 89
all 19253
imp 19254 89
= 19136 1669
imp 19256 89
all 19257
imp 19258 89
= 19189 1494
imp 19260 89
all 19261
imp 19262 89
+ 1494 1
= 19264 5
imp 19265 89
all 19266
imp 19267 89
imp 19268 19193
imp 19263 19269
spec 19231 1697 19232
spec 19270 127 19271
= 1727 1697
= 877 1
imp 19274 19193
spec 125 1727 3161
spec 19275 1697 19276
= 1 1669
refl 1697
law 19279
subst 19278 1697 1727 3161 19280
mp 19273 19277 19281
mp 19259 19272 19282
= 15689 142
imp 19284 89
all 19285
imp 19286 89
= 15899 1038
imp 19288 89
all 19289
imp 19290 89
* 614 127
= 19264 19292
imp 19293 89
all 19294
imp 19295 89
+ 19292 1
= 19297 5
imp 19298 89
all 19299
imp 19300 89
imp 19301 19268
imp 19296 19302
+ 13290 1
= 19304 17
imp 19305 89
all 19306
imp 19307 89
= 19304 5
imp 19309 89
all 19310
imp 19311 89
imp 123 19312
imp 19308 19313
all 19314
spec 140 1697 3161
spec 19315 1695 19316
spec 19303 127 19317
= 3311 614
imp 19319 89
all 19320
imp 19321 89
= 19264 1789
imp 19323 89
all 19324
imp 19325 89
imp 123 19326
imp 19322 19327
= 3316 621
imp 19329 89
all 19330
imp 19331 89
+ 2693 1
= 19333 2435
imp 19334 89
all 19335
imp 19336 89
imp 123 19337
imp 19332 19338
all 19339
= 3348 127
imp 19341 89
all 19342
imp 19343 89
+ 4839 1
= 19345 163
imp 19346 89
all 19347
imp 19348 89
imp 123 19349
imp 19344 19350
all 19351
all 19352
spec 172 142 3161
spec 19353 142 19354
spec 19340 1 19355
spec 19328 5 19356
spec 107 142 3161
mp 18496 19357 19358
imp 391 383
spec 221 5 3161
spec 19360 1 19361
mp 215 19362 3161
mp 219 19359 19363
mp 19291 19318 19364
= 1695 127
= 1038 1
imp 19367 19301
spec 125 1695 3161
spec 19368 127 19369
mp 19366 19370 3161
mp 19287 19365 19371
mp 19255 19283 19372
mp 19140 19251 19373
mp 15118 3161 19374
intro 19375
= 1792 142
imp 19377 89
all 19378
imp 19379 89
spec 19378 1 3161
= 15486 877
+ 1 1789
= 19383 3472
= 1789 142
imp 19384 19385
+ 1 2693
= 19387 13
= 2693 5
imp 19388 19389
all 19390
spec 46 1672 3161
spec 19391 127 19392
spec 19386 142 19393
= 16546 1
+ 1038 1672
+ 19292 1789
= 19397 1
* 278 25
* 614 150
= 19400 1
= 19400 1792
refl 19399
law 19403
subst 19402 25 5 3161 19404
subst 19401 1669 877 3161 19405
= 1 19400
* 614 128
+ 19292 1792
= 19408 19409
* 621 8
+ 2435 2437
= 19411 19412
all 19413
spec 74 278 3161
spec 19414 17 19415
spec 19410 1 19416
subst 19407 19399 19396 19417 19404
subst 19398 19399 877 19406 19418
= 16546 19383
= 1 19292
refl 1038
law 19422
subst 19421 1038 142 3161 19423
refl 15486
law 19425
subst 19420 142 1038 19424 19426
subst 19395 19396 877 19419 19427
mp 19382 19394 19428
mp 15115 19381 19429
intro 19430
mp 19380 3161 19431
intro 19432
gen 19433
mp 122 3161 19434
intro 19435
dne 19436
mp 15118 3161 19437
intro 19438
mp 215 19376 19439
intro 19440
dne 19441
mp 15118 3161 19442
intro 19443
gen 19444
mp 19135 3161 19445
intro 19446
dne 19447
mp 15114 3161 19448
intro 19449
gen 19450
mp 360 3161 19451
intro 19452
dne 19453
intro 19454
intro 19455
gen 19456
gen 19457
gen 19458
mp 1650 19132 19459
intro 19460
spec 229 1 3161
spec 228 0 19462
mp 1635 19463 3161
mp 112 19464 16330
intro 19465
gen 19466
mp 1637 19461 19467
intro 19468
= 15590 17
imp 19470 89
all 19471
imp 19472 89
= 128 163
imp 19474 89
all 19475
imp 19476 89
= 143 161
imp 19478 89
all 19479
imp 19480 89
= 162 5
imp 19482 89
all 19483
imp 19484 89
imp 19485 737
imp 19481 19486
imp 123 5860
imp 19171 19488
all 19489
spec 140 17 3161
spec 19490 70 19491
spec 19487 5 19492
= 143 1695
imp 19494 89
all 19495
imp 19496 89
imp 348 19497
spec 378 17 3161
spec 19498 1 19499
mp 348 19500 16335
mp 19477 19493 19501
imp 18742 19485
spec 125 70 3161
spec 19503 5 19504
mp 1625 19505 3161
mp 19473 19502 19506
intro 19507
= 163 357
subst 19509 1 0 3161 14530
subst 18742 15629 0 15642 19510
subst 2012 70 0 19511 18755
mp 1867 3161 19512
intro 19513
mp 207 19508 19514
mp 132 3161 19515
intro 19516
gen 19517
mp 1627 3161 19518
intro 19519
dne 19520
intro 19521
intro 19522
gen 19523
gen 19524
mp 1632 19469 19525
intro 19526
= 127 8
imp 19528 89
imp 5600 19529
imp 19530 89
imp 19531 89
imp 3038 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
= 664 3114
imp 19541 89
all 19542
imp 19543 89
+ 3119 142
= 17 19545
imp 19546 89
all 19547
imp 19548 89
imp 19549 89
imp 19544 19550
imp 19551 89
imp 1034 3068
all 19553
imp 19554 89
imp 19552 19555
imp 19556 89
imp 19557 89
imp 266 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
imp 12405 289
imp 12405 89
imp 19568 206
imp 19569 89
imp 19567 19570
imp 19571 89
= 142 8
imp 19573 89
imp 19572 19574
imp 19575 89
imp 19576 89
imp 19566 19577
imp 19578 89
imp 19579 89
all 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
* 896 127
s 19586
= 184 19587
imp 19588 89
all 19589
imp 19590 89
* 1 19587
+ 19592 17
= 142 19593
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
imp 19591 19598
imp 19599 89
s 896
* 19601 127
s 19602
= 297 19603
imp 19604 89
all 19605
imp 19606 89
* 1 19603
+ 19608 18
= 142 19609
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 19607 19614
imp 19615 89
imp 19616 89
imp 19572 19617
imp 19618 89
imp 19619 89
imp 19600 19620
imp 19621 89
imp 19622 89
all 19623
imp 19624 89
imp 19625 89
all 19626
= 664 663
imp 19628 89
all 19629
imp 19630 89
spec 1557 127 3161
mp 19631 19632 5809
imp 1222 3416
all 19634
imp 19635 89
imp 3238 19636
imp 19637 89
imp 19638 89
imp 266 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
= 614 621
imp 19648 289
imp 19648 89
imp 19650 206
imp 19651 89
imp 19649 19652
imp 19653 89
imp 19654 6478
imp 19655 89
imp 19656 89
imp 19647 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 1396 4297
all 19666
imp 19667 89
imp 6534 19668
imp 19669 89
imp 19670 89
imp 266 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
= 621 792
imp 19680 289
imp 19680 89
imp 19682 206
imp 19683 89
imp 19681 19684
imp 19685 89
imp 19686 7140
imp 19687 89
imp 19688 89
imp 19679 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 3549 19636
imp 19698 89
imp 19699 89
imp 266 19700
imp 19701 89
imp 19702 89
all 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
= 278 25
imp 19709 89
imp 19654 19710
imp 19711 89
imp 19712 89
imp 19708 19713
imp 19714 89
imp 19715 89
all 19716
imp 19717 89
spec 19695 5 3161
spec 19716 1 3161
= 278 259
imp 19721 89
all 19722
imp 19723 89
imp 19724 89
imp 257 19725
imp 19726 89
= 278 3043
imp 19728 89
all 19729
imp 19730 89
imp 19731 89
imp 3042 19732
imp 19733 89
= 792 280
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
imp 277 19739
imp 19740 89
= 792 306
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
imp 304 19746
imp 19747 89
imp 19748 89
imp 3013 19749
imp 19750 89
imp 19751 89
imp 19741 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
imp 1070 19760
all 19761
imp 19762 89
imp 19734 19763
imp 19764 89
imp 19765 89
imp 19727 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
spec 19564 127 3161
* 51 127
s 19773
= 246 19774
imp 19775 89
all 19776
imp 19777 89
* 1 19774
+ 19779 0
= 142 19780
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 19778 19785
imp 19786 89
* 271 614
s 19788
= 184 19789
imp 19790 89
all 19791
imp 19792 89
* 1 19789
+ 19794 17
= 621 19795
imp 19796 89
all 19797
imp 19798 89
imp 19799 89
imp 19793 19800
imp 19801 89
* 298 614
s 19803
= 297 19804
imp 19805 89
all 19806
imp 19807 89
* 1 19804
+ 19809 18
= 621 19810
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
imp 19808 19815
imp 19816 89
imp 19817 89
imp 1577 19818
imp 19819 89
imp 19820 89
imp 19802 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 1306 19829
all 19830
imp 19831 89
imp 19600 19832
imp 19833 89
imp 19834 89
imp 19787 19835
imp 19836 89
spec 19769 17 3161
mp 19787 3161 3161
mp 19600 3161 3161
= 7 2637
imp 19841 89
all 19842
imp 19843 89
* 271 621
s 19845
= 184 19846
imp 19847 89
all 19848
imp 19849 89
* 1 19846
+ 19851 17
= 792 19852
imp 19853 89
all 19854
imp 19855 89
imp 19856 89
imp 19850 19857
imp 19858 89
* 298 621
s 19860
= 297 19861
imp 19862 89
all 19863
imp 19864 89
* 1 19861
+ 19866 18
= 792 19867
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
imp 19865 19872
imp 19873 89
imp 19874 89
imp 3013 19875
imp 19876 89
imp 19877 89
imp 19859 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 2740 19886
spec 19887 1 3161
imp 3356 201
imp 13350 19889
spec 13079 614 13080
spec 19890 896 19891
mp 1306 19892 3161
mp 3345 19893 12221
mp 19844 19888 19894
intro 19895
gen 19896
mp 19831 19840 19897
intro 19898
mp 19834 19839 19899
intro 19900
mp 19837 19838 19901
intro 19902
mp 19771 19772 19903
intro 19904
mp 19566 3161 19905
mp 19572 3161 3161
= 1483 19603
imp 19908 89
all 19909
imp 19910 89
+ 19608 278
= 142 19912
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
imp 19911 19917
imp 19918 89
* 5933 142
s 19920
= 2650 19921
imp 19922 89
all 19923
imp 19924 89
* 1 19921
+ 19926 614
= 278 19927
imp 19928 89
all 19929
imp 19930 89
imp 19931 89
imp 19925 19932
imp 19933 89
= 7 19921
imp 19935 89
all 19936
imp 19937 89
+ 19926 5
= 278 19939
imp 19940 89
all 19941
imp 19942 89
imp 19943 89
imp 19938 19944
imp 19945 89
imp 19946 5700
imp 19934 19947
* 6489 278
s 19949
= 184 19950
imp 19951 89
all 19952
imp 19953 89
* 1 19950
+ 19955 17
= 614 19956
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
imp 19954 19961
imp 19962 89
= 7 19950
imp 19964 89
all 19965
imp 19966 89
+ 19955 5
= 614 19968
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 19967 19973
imp 19974 89
imp 19975 119
imp 19963 19976
all 19977
= 7 19789
imp 19979 89
all 19980
imp 19981 89
+ 19794 5
= 621 19983
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 19982 19988
imp 19989 89
imp 19990 119
imp 19802 19991
all 19992
all 19993
= 792 719
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 718 19999
imp 20000 89
imp 20001 119
imp 19741 20002
all 20003
all 20004
all 20005
spec 732 127 3161
spec 20006 17 20007
spec 19994 665 20008
spec 19978 142 20009
spec 19948 8 20010
mp 19919 20011 3161
mp 19616 20012 3161
mp 19573 19907 20013
intro 20014
mp 19576 19906 20015
intro 20016
mp 19579 19720 20017
intro 20018
mp 19718 19719 20019
intro 20020
intro 20021
mp 19616 3161 3161
intro 20023
intro 20024
mp 19618 3161 20025
intro 20026
dne 20027
mp 19616 20022 20028
intro 20029
intro 19907
intro 20031
mp 19618 3161 20032
intro 20033
dne 20034
mp 19572 20030 20035
intro 20036
mp 19619 3161 3161
intro 20038
intro 20039
mp 19621 3161 20040
intro 20041
dne 20042
mp 19619 20037 20043
intro 20044
intro 19840
intro 20046
mp 19621 3161 20047
intro 20048
dne 20049
mp 19600 20045 20050
intro 20051
mp 19622 20052 3161
mp 19697 3161 20053
intro 20054
gen 20055
mp 19624 3161 20056
intro 20057
dne 20058
mp 19665 3161 20059
intro 20060
gen 20061
mp 19627 19633 20062
intro 20063
dne 20064
intro 20065
mp 1558 3161 3161
intro 20067
intro 20068
mp 1560 3161 20069
intro 20070
dne 20071
mp 1558 20066 20072
intro 20073
mp 1166 3161 3161
intro 20075
intro 20076
mp 1560 3161 20077
intro 20078
dne 20079
mp 1166 20074 20080
intro 20081
mp 1561 3161 3161
intro 20083
intro 20084
mp 1563 3161 20085
intro 20086
dne 20087
mp 1561 20082 20088
intro 20089
mp 266 3161 3161
intro 20091
intro 20092
mp 1563 3161 20093
intro 20094
dne 20095
mp 266 20090 20096
intro 20097
mp 1564 20098 3161
mp 19585 3161 20099
intro 20100
gen 20101
mp 1566 3161 20102
intro 20103
dne 20104
mp 19540 3161 20105
intro 20106
gen 20107
mp 1569 3161 20108
intro 20109
dne 20110
intro 20111
gen 20112
gen 20113
gen 20114
mp 1624 19527 20115
intro 20116
imp 1070 3700
all 20118
imp 20119 89
imp 3006 20120
imp 20121 89
imp 20122 89
imp 266 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 20128 89
all 20129
imp 20130 89
+ 2693 1452
= 20132 1455
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
imp 4838 20140
imp 20141 89
imp 20142 89
imp 2657 20143
imp 20144 89
imp 20145 89
imp 2632 20146
imp 20147 89
imp 20148 89
imp 2622 20149
imp 20150 89
imp 20151 89
imp 2610 20152
imp 20153 89
imp 2685 1491
imp 20155 89
imp 20156 89
imp 20154 20157
imp 20158 89
imp 20159 89
all 20160
imp 20161 89
imp 20162 289
imp 20162 89
imp 20164 206
imp 20165 89
imp 20163 20166
imp 20167 89
imp 20168 19529
imp 20169 89
imp 20170 89
imp 20131 20171
imp 20172 89
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
all 20177
imp 20178 89
imp 1034 2919
all 20180
imp 20181 89
imp 19552 20182
imp 20183 89
imp 20184 89
imp 266 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 2642 1071
imp 20194 89
imp 20195 89
imp 12115 20196
imp 20197 89
imp 20198 89
all 20199
imp 20200 89
imp 20201 289
imp 20201 89
imp 20203 206
imp 20204 89
imp 20202 20205
imp 20206 89
imp 20207 19574
imp 20208 89
imp 20209 89
imp 20193 20210
imp 20211 89
imp 20212 89
all 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20207 19617
imp 20219 89
imp 20220 89
imp 19600 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
all 20227
spec 1274 127 3161
mp 19631 20229 5809
imp 1222 3913
all 20231
imp 20232 89
imp 3238 20233
imp 20234 89
imp 20235 89
imp 266 20236
imp 20237 89
imp 20238 89
all 20239
imp 20240 89
imp 20241 89
all 20242
imp 20243 89
imp 6462 89
imp 6425 20245
imp 20246 89
+ 6435 996
= 20248 1000
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
imp 1225 20256
imp 20257 89
imp 20258 89
imp 20247 20259
imp 20260 89
imp 20261 89
imp 1211 20262
imp 20263 89
imp 20264 89
imp 1201 20265
imp 20266 89
imp 20267 89
imp 1185 20268
imp 20269 89
imp 11460 1035
imp 20271 89
imp 20272 89
imp 20270 20273
imp 20274 89
imp 20275 89
all 20276
imp 20277 89
imp 20278 289
imp 20278 89
imp 20280 206
imp 20281 89
imp 20279 20282
imp 20283 89
imp 20284 6478
imp 20285 89
imp 20286 89
imp 20244 20287
imp 20288 89
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
all 20293
imp 20294 89
imp 1396 4166
all 20296
imp 20297 89
imp 6534 20298
imp 20299 89
imp 20300 89
imp 266 20301
imp 20302 89
imp 20303 89
all 20304
imp 20305 89
imp 20306 89
all 20307
imp 20308 89
imp 6587 89
imp 6552 20310
imp 20311 89
+ 6560 1186
= 20313 1190
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
imp 20320 89
imp 6434 20321
imp 20322 89
imp 20323 89
imp 20312 20324
imp 20325 89
imp 20326 89
imp 6421 20327
imp 20328 89
imp 20329 89
imp 6411 20330
imp 20331 89
imp 20332 89
imp 6399 20333
imp 20334 89
imp 11557 1223
imp 20336 89
imp 20337 89
imp 20335 20338
imp 20339 89
imp 20340 89
all 20341
imp 20342 89
imp 20343 289
imp 20343 89
imp 20345 206
imp 20346 89
imp 20344 20347
imp 20348 89
imp 20349 7140
imp 20350 89
imp 20351 89
imp 20309 20352
imp 20353 89
imp 20354 89
all 20355
imp 20356 89
imp 20357 89
all 20358
imp 20359 89
imp 3549 20233
imp 20361 89
imp 20362 89
imp 266 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
all 20369
imp 20370 89
imp 20284 19710
imp 20372 89
imp 20373 89
imp 20371 20374
imp 20375 89
imp 20376 89
all 20377
imp 20378 89
spec 20358 5 3161
spec 20377 1 3161
imp 3689 19749
imp 20382 89
imp 20383 89
imp 19741 20384
imp 20385 89
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
all 20390
imp 20391 89
imp 1070 20392
all 20393
imp 20394 89
imp 19734 20395
imp 20396 89
imp 20397 89
imp 19727 20398
imp 20399 89
imp 20400 89
all 20401
imp 20402 89
spec 20191 127 3161
imp 1411 19818
imp 20405 89
imp 20406 89
imp 19802 20407
imp 20408 89
imp 20409 89
all 20410
imp 20411 89
imp 20412 89
all 20413
imp 20414 89
imp 1306 20415
all 20416
imp 20417 89
imp 19600 20418
imp 20419 89
imp 20420 89
imp 19787 20421
imp 20422 89
spec 20401 17 3161
imp 3689 19875
imp 20425 89
imp 20426 89
imp 19859 20427
imp 20428 89
imp 20429 89
all 20430
imp 20431 89
imp 20432 89
all 20433
imp 20434 89
imp 2740 20435
spec 20436 1 3161
mp 19844 20437 19894
intro 20438
gen 20439
mp 20417 19840 20440
intro 20441
mp 20420 19839 20442
intro 20443
mp 20423 20424 20444
intro 20445
mp 20403 20404 20446
intro 20447
mp 20193 3161 20448
mp 20207 3161 3161
mp 19573 20450 20013
intro 20451
mp 20209 20449 20452
intro 20453
mp 20212 20381 20454
intro 20455
mp 20379 20380 20456
intro 20457
intro 20458
mp 20219 3161 20025
intro 20460
dne 20461
mp 19616 20459 20462
intro 20463
intro 20450
intro 20465
mp 20219 3161 20466
intro 20467
dne 20468
mp 20207 20464 20469
intro 20470
mp 20220 3161 3161
intro 20472
intro 20473
mp 20222 3161 20474
intro 20475
dne 20476
mp 20220 20471 20477
intro 20478
mp 20222 3161 20047
intro 20480
dne 20481
mp 19600 20479 20482
intro 20483
mp 20223 20484 3161
mp 20360 3161 20485
intro 20486
gen 20487
mp 20225 3161 20488
intro 20489
dne 20490
mp 20295 3161 20491
intro 20492
gen 20493
mp 20228 20230 20494
intro 20495
dne 20496
intro 20497
mp 1275 3161 3161
intro 20499
intro 20500
mp 1277 3161 20501
intro 20502
dne 20503
mp 1275 20498 20504
intro 20505
mp 1277 3161 20077
intro 20507
dne 20508
mp 1166 20506 20509
intro 20510
mp 1278 3161 3161
intro 20512
intro 20513
mp 1280 3161 20514
intro 20515
dne 20516
mp 1278 20511 20517
intro 20518
mp 1280 3161 20093
intro 20520
dne 20521
mp 266 20519 20522
intro 20523
mp 1281 20524 3161
mp 20218 3161 20525
intro 20526
gen 20527
mp 1283 3161 20528
intro 20529
dne 20530
mp 20179 3161 20531
intro 20532
gen 20533
mp 1286 3161 20534
intro 20535
dne 20536
intro 20537
gen 20538
gen 20539
gen 20540
gen 20541
gen 20542
mp 1556 20117 20543
intro 20544
* 51 17
s 20546
= 664 20547
imp 20548 89
all 20549
imp 20550 89
* 1 20547
+ 20552 142
= 127 20553
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
imp 20551 20558
imp 20559 89
= 7 20547
imp 20561 89
all 20562
imp 20563 89
+ 20552 5
= 127 20565
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 20564 20570
imp 20571 89
imp 20572 3219
imp 20560 20573
= 184 19774
imp 20575 89
all 20576
imp 20577 89
+ 19779 17
= 142 20579
imp 20580 89
all 20581
imp 20582 89
imp 20583 89
imp 20578 20584
imp 20585 89
= 7 19774
imp 20587 89
all 20588
imp 20589 89
+ 19779 5
= 142 20591
imp 20592 89
all 20593
imp 20594 89
imp 20595 89
imp 20590 20596
imp 20597 89
imp 20598 119
imp 20586 20599
all 20600
= 614 280
imp 20602 89
all 20603
imp 20604 89
imp 20605 89
imp 277 20606
imp 20607 89
= 614 719
imp 20609 89
all 20610
imp 20611 89
imp 20612 89
imp 718 20613
imp 20614 89
imp 20615 119
imp 20608 20616
all 20617
all 20618
all 20619
spec 732 5 3161
spec 20620 1 20621
spec 730 0 20622
spec 20601 17 20623
spec 20574 0 20624
mp 973 20625 3161
mp 266 20626 3161
intro 20627
mp 1135 3161 3161
intro 20629
intro 20630
mp 1137 3161 20631
intro 20632
dne 20633
mp 1135 20628 20634
intro 20635
mp 973 3161 3161
intro 20637
intro 20638
mp 1137 3161 20639
intro 20640
dne 20641
mp 973 20636 20642
intro 20643
mp 1138 3161 3161
intro 20645
intro 20646
mp 1140 3161 20647
intro 20648
dne 20649
mp 1138 20644 20650
intro 20651
mp 1140 3161 20093
intro 20653
dne 20654
mp 266 20652 20655
intro 20656
mp 1141 20657 3161
mp 1847 3161 20658
intro 20659
gen 20660
mp 1143 3161 20661
intro 20662
dne 20663
mp 1867 3161 20664
intro 20665
gen 20666
mp 1146 3161 20667
intro 20668
dne 20669
intro 20670
gen 20671
gen 20672
mp 1150 20545 20673
intro 20674
mp 1098 3161 3161
intro 20676
intro 20677
mp 1100 3161 20678
intro 20679
dne 20680
mp 1098 20628 20681
intro 20682
mp 1100 3161 20639
intro 20684
dne 20685
mp 973 20683 20686
intro 20687
mp 1101 3161 3161
intro 20689
intro 20690
mp 1103 3161 20691
intro 20692
dne 20693
mp 1101 20688 20694
intro 20695
mp 1103 3161 20093
intro 20697
dne 20698
mp 266 20696 20699
intro 20700
mp 1104 20701 3161
mp 1847 3161 20702
intro 20703
gen 20704
mp 1106 3161 20705
intro 20706
dne 20707
mp 1867 3161 20708
intro 20709
gen 20710
mp 1109 3161 20711
intro 20712
dne 20713
intro 20714
gen 20715
gen 20716
gen 20717
gen 20718
mp 1115 20675 20719
intro 20720
imp 1570 89
all 20722
imp 20723 89
imp 959 20724
all 20725
imp 1147 89
all 20727
imp 20728 89
ind 959
spec 20727 0 3161
spec 339 1 3161
mp 339 20731 20732
intro 20733
mp 20729 20730 20734
imp 5595 89
all 20736
imp 20737 89
imp 876 89
all 20739
imp 20740 89
= 0 51
imp 2050 20742
imp 15887 16377
imp 20744 89
imp 20743 20745
imp 20746 89
spec 20739 0 3161
dne 15990
intro 20749
mp 20743 3161 20750
mp 20744 20751 16393
intro 20752
mp 20747 20748 20753
intro 20754
mp 20741 3161 20755
intro 20756
= 51 51
imp 2050 20758
= 51 0
imp 15887 20760
imp 20761 89
imp 20759 20762
imp 20763 89
spec 20739 51 3161
refl 51
law 20766
intro 20767
mp 20759 3161 20768
mp 20761 20769 20750
intro 20770
mp 20764 20765 20771
intro 20772
mp 20741 3161 20773
intro 20774
mp 15887 20757 20775
intro 20776
dne 20777
* 19601 5
s 20779
= 767 20780
imp 20781 89
all 20782
imp 20783 89
* 1 20780
+ 20785 127
= 17 20786
imp 20787 89
all 20788
imp 20789 89
imp 20790 89
imp 20784 20791
imp 20792 89
imp 19844 1588
all 20794
imp 20795 89
imp 20793 20796
imp 20797 89
imp 20798 89
imp 266 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
spec 20808 8 3161
= 1483 1289
imp 20812 89
all 20813
imp 20814 89
+ 1294 278
= 17 20816
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
imp 20815 20821
imp 20822 89
imp 20823 1591
imp 20824 89
imp 20825 89
imp 266 20826
imp 20827 89
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
s 7068
+ 20835 1
= 20836 20780
imp 20837 89
all 20838
imp 20839 89
+ 20785 7068
= 17 20841
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
imp 20840 20846
imp 20847 89
imp 20848 20796
imp 20849 89
imp 20850 89
imp 266 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 1609 20859
imp 20834 20860
= 879 5935
imp 20862 89
all 20863
imp 20864 89
+ 5940 877
= 17 20866
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
imp 20865 20871
imp 20872 89
imp 20873 6003
imp 20874 89
imp 20875 89
imp 266 20876
imp 20877 89
imp 20878 89
all 20879
imp 20880 89
imp 20881 89
all 20882
imp 20883 89
imp 5600 20884
imp 3038 20885
all 20886
imp 837 3068
all 20888
imp 20889 89
imp 833 20890
imp 20891 89
imp 20892 89
imp 266 20893
imp 20894 89
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
all 20899
imp 20900 89
imp 900 3068
all 20902
imp 20903 89
imp 895 20904
imp 20905 89
imp 20906 89
imp 266 20907
imp 20908 89
imp 20909 89
all 20910
imp 20911 89
imp 20912 89
all 20913
imp 20914 89
imp 1122 20915
imp 20901 20916
all 20917
all 20918
spec 919 127 3161
spec 20919 17 20920
spec 20887 5 20921
spec 20861 1 20922
mp 869 20923 3161
mp 876 20924 3161
mp 914 20811 20925
intro 20926
mp 20810 3161 20927
intro 20928
gen 20929
mp 20740 20778 20930
intro 20931
dne 20932
mp 20738 3161 20933
intro 20934
gen 20935
mp 958 3161 20936
intro 20937
dne 20938
intro 20939
gen 20940
mp 20726 20735 20941
gen 20942
mp 961 20721 20943
intro 20944
s 8384
+ 20946 1
= 20947 20780
imp 20948 89
all 20949
imp 20950 89
+ 20785 8384
= 17 20952
imp 20953 89
all 20954
imp 20955 89
imp 20956 89
imp 20951 20957
imp 20958 89
imp 20959 20796
imp 20960 89
imp 20961 89
imp 266 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 20967 89
all 20968
imp 20969 89
s 8388
+ 20971 1
= 20972 5935
imp 20973 89
all 20974
imp 20975 89
+ 5940 8388
= 17 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20976 20982
imp 20983 89
imp 20984 6003
imp 20985 89
imp 20986 89
imp 266 20987
imp 20988 89
imp 20989 89
all 20990
imp 20991 89
imp 20992 89
all 20993
imp 20994 89
= 7 498
imp 20996 89
all 20997
imp 20998 89
* 1 498
+ 21000 5
= 614 21001
imp 21002 89
all 21003
imp 21004 89
imp 21005 89
imp 20999 21006
imp 21007 89
imp 21008 443
imp 11530 21009
all 21010
all 21011
imp 21012 89
imp 20984 21013
imp 21014 89
imp 21015 89
all 21016
imp 21017 89
imp 21018 89
all 21019
imp 630 443
imp 11619 21021
all 21022
all 21023
imp 21024 89
imp 6504 21025
imp 21026 89
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
= 976 794
imp 21034 89
all 21035
imp 21036 89
imp 21037 89
imp 791 21038
imp 21039 89
imp 21040 443
imp 785 21041
all 21042
all 21043
imp 21044 89
imp 781 21045
imp 21046 89
imp 21047 89
all 21048
imp 21049 89
imp 21050 89
all 21051
imp 21052 89
all 21053
all 21054
spec 817 5 3161
spec 21055 1 21056
spec 815 663 21057
spec 21033 1727 21058
s 8376
+ 21060 1
= 21061 6491
imp 21062 89
all 21063
imp 21064 89
+ 6496 8376
= 17 21066
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
imp 21065 21071
imp 21072 89
imp 6508 3068
all 21074
imp 21075 89
imp 21073 21076
imp 21077 89
imp 21078 89
imp 266 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
s 8380
+ 21088 1
= 21089 7153
imp 21090 89
all 21091
imp 21092 89
+ 7158 8380
= 17 21094
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
imp 21093 21099
imp 21100 89
imp 7170 3416
all 21102
imp 21103 89
imp 21101 21104
imp 21105 89
imp 21106 89
imp 266 21107
imp 21108 89
imp 21109 89
all 21110
imp 21111 89
imp 21112 89
all 21113
imp 21114 89
= 127 259
imp 21116 89
all 21117
imp 21118 89
imp 21119 89
imp 257 21120
imp 21121 89
= 127 21066
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
imp 21065 21127
imp 21128 89
= 614 306
imp 21130 89
all 21131
imp 21132 89
imp 21133 89
imp 304 21134
imp 21135 89
imp 21136 89
imp 3057 21137
imp 21138 89
imp 21139 89
imp 20608 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 6508 21148
all 21149
imp 21150 89
imp 21129 21151
imp 21152 89
imp 21153 89
imp 21122 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
spec 21113 5 3161
spec 21157 1 3161
= 246 2637
imp 21162 89
all 21163
imp 21164 89
= 246 2732
imp 21166 89
all 21167
imp 21168 89
* 51 142
s 21170
= 7 21171
imp 21172 89
all 21173
imp 21174 89
* 1 21171
+ 21176 5
= 278 21177
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
imp 21175 21182
imp 21183 89
imp 21184 20572
imp 21169 21185
spec 21011 0 3161
spec 21186 0 21187
spec 250 614 3161
mp 21165 21188 21189
mp 19787 21190 3161
mp 266 3161 21191
mp 20984 3161 3161
imp 3013 19818
imp 21194 89
imp 21195 89
imp 19802 21196
imp 21197 89
imp 21198 89
all 21199
imp 21200 89
imp 21201 89
all 21202
imp 3057 19875
imp 21204 89
imp 21205 89
imp 19859 21206
imp 21207 89
imp 21208 89
all 21209
imp 21210 89
imp 21211 89
all 21212
imp 21213 89
imp 1034 21214
spec 21215 1 3161
mp 1070 21216 3161
* 663 278
s 21218
= 184 21219
imp 21220 89
all 21221
imp 21222 89
* 1 21219
+ 21224 17
= 614 21225
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 21223 21230
imp 21231 89
= 127 995
imp 21233 289
imp 21233 89
imp 21235 206
imp 21236 89
imp 21234 21237
imp 21238 89
* 1151 278
s 21240
= 297 21241
imp 21242 89
all 21243
imp 21244 89
* 1 21241
+ 21246 18
= 614 21247
imp 21248 89
all 21249
imp 21250 89
imp 21251 89
imp 21245 21252
imp 21253 89
imp 21254 89
imp 21239 21255
imp 21256 89
imp 21257 89
imp 21232 21258
imp 21259 89
imp 21260 89
all 21261
imp 21262 89
imp 21263 89
all 21264
imp 21265 89
* 665 614
s 21267
= 184 21268
imp 21269 89
all 21270
imp 21271 89
* 1 21268
+ 21273 17
= 621 21274
imp 21275 89
all 21276
imp 21277 89
imp 21278 89
imp 21272 21279
imp 21280 89
= 142 998
imp 21282 289
imp 21282 89
imp 21284 206
imp 21285 89
imp 21283 21286
imp 21287 89
* 880 614
s 21289
= 297 21290
imp 21291 89
all 21292
imp 21293 89
* 1 21290
+ 21295 18
= 621 21296
imp 21297 89
all 21298
imp 21299 89
imp 21300 89
imp 21294 21301
imp 21302 89
imp 21303 89
imp 21288 21304
imp 21305 89
imp 21306 89
imp 21281 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
= 767 21219
imp 21316 89
all 21317
imp 21318 89
+ 21224 127
= 614 21320
imp 21321 89
all 21322
imp 21323 89
imp 21324 89
imp 21319 21325
imp 21326 89
s 150
+ 21328 1
= 21329 21241
imp 21330 89
all 21331
imp 21332 89
+ 21246 150
= 614 21334
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
imp 21333 21339
imp 21340 89
imp 21341 89
imp 21239 21342
imp 21343 89
imp 21344 89
imp 21327 21345
imp 21346 89
imp 21347 89
all 21348
imp 21349 89
spec 21313 5 3161
spec 21348 1 3161
= 767 3253
imp 21353 89
all 21354
imp 21355 89
= 664 3795
imp 21357 89
all 21358
imp 21359 89
* 663 621
s 21361
= 7 21362
imp 21363 89
all 21364
imp 21365 89
* 1 21362
+ 21367 5
= 792 21368
imp 21369 89
all 21370
imp 21371 89
imp 21372 89
imp 21366 21373
imp 21374 89
= 7 21219
imp 21376 89
all 21377
imp 21378 89
+ 21224 5
= 614 21380
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 21379 21385
imp 21386 89
imp 21375 21387
imp 21360 21388
= 184 3615
imp 21390 89
all 21391
imp 21392 89
* 183 792
s 21394
= 7 21395
imp 21396 89
all 21397
imp 21398 89
* 1 21395
+ 21400 5
= 976 21401
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 21399 21406
imp 21407 89
imp 21408 630
imp 21393 21409
all 21410
spec 21411 17 3161
spec 21389 5 21412
mp 21356 21413 3161
mp 19802 21414 3161
mp 287 3161 21415
mp 3013 3161 3161
+ 298 1
= 21418 3253
imp 21419 89
all 21420
imp 21421 89
+ 1151 1
= 21423 3795
imp 21424 89
all 21425
imp 21426 89
* 1151 621
s 21428
= 7 21429
imp 21430 89
all 21431
imp 21432 89
* 1 21429
+ 21434 5
= 792 21435
imp 21436 89
all 21437
imp 21438 89
imp 21439 89
imp 21433 21440
imp 21441 89
= 7 21241
imp 21443 89
all 21444
imp 21445 89
+ 21246 5
= 614 21447
imp 21448 89
all 21449
imp 21450 89
imp 21451 89
imp 21446 21452
imp 21453 89
imp 21442 21454
imp 21427 21455
spec 21411 183 3161
spec 21456 8 21457
= 767 981
imp 21459 89
all 21460
imp 21461 89
= 21423 6
imp 21463 89
all 21464
imp 21465 89
imp 5532 21466
spec 190 183 3161
spec 21467 976 21468
mp 21462 21469 3161
mp 21422 21458 21470
mp 19817 21471 3161
mp 313 21417 21472
intro 21473
mp 3015 21416 21474
intro 21475
mp 3018 21352 21476
intro 21477
mp 21350 21351 21478
intro 21479
intro 21480
mp 19817 3161 3161
intro 21482
intro 21483
mp 21194 3161 21484
intro 21485
dne 21486
mp 19817 21481 21487
intro 21488
intro 21417
intro 21490
mp 21194 3161 21491
intro 21492
dne 21493
mp 3013 21489 21494
intro 21495
mp 21195 3161 3161
intro 21497
intro 21498
mp 21197 3161 21499
intro 21500
dne 21501
mp 21195 21496 21502
intro 21503
mp 19802 3161 3161
intro 21505
intro 21506
mp 21197 3161 21507
intro 21508
dne 21509
mp 19802 21504 21510
intro 21511
mp 21198 21512 3161
mp 21315 3161 21513
intro 21514
gen 21515
mp 21200 3161 21516
intro 21517
dne 21518
mp 21266 3161 21519
intro 21520
gen 21521
mp 21203 21217 21522
intro 21523
dne 21524
intro 21525
= 8 792
imp 21527 89
all 21528
imp 21529 89
spec 224 621 13176
spec 370 621 13178
mp 2740 21532 3161
mp 21530 21531 21533
mp 11495 21534 3161
mp 1070 21526 21535
mp 3024 3161 21536
intro 21537
= 184 501
imp 21539 89
all 21540
imp 21541 89
* 1 501
+ 21543 17
= 614 21544
imp 21545 89
all 21546
imp 21547 89
imp 21548 89
imp 21542 21549
imp 21550 89
* 298 278
s 21552
= 297 21553
imp 21554 89
all 21555
imp 21556 89
* 1 21553
+ 21558 18
= 614 21559
imp 21560 89
all 21561
imp 21562 89
imp 21563 89
imp 21557 21564
imp 21565 89
imp 21566 89
imp 3057 21567
imp 21568 89
imp 21569 89
imp 21551 21570
imp 21571 89
imp 21572 89
all 21573
imp 21574 89
imp 21575 89
all 21576
imp 21577 89
subst 2219 1 621 3161 3456
* 3166 127
s 21580
= 3431 21581
imp 21582 89
all 21583
imp 21584 89
* 1 21581
+ 21586 792
= 142 21587
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
imp 21585 21592
imp 21593 89
= 792 976
imp 21595 289
imp 21595 89
imp 21597 206
imp 21598 89
imp 21596 21599
imp 21600 89
s 10055
+ 21602 1
* 7151 127
s 21604
= 21603 21605
imp 21606 89
all 21607
imp 21608 89
* 1 21605
+ 21610 10055
= 142 21611
imp 21612 89
all 21613
imp 21614 89
imp 21615 89
imp 21609 21616
imp 21617 89
imp 21618 89
imp 21601 21619
imp 21620 89
imp 21621 89
imp 21594 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
* 3253 142
s 21628
= 184 21629
imp 21630 89
all 21631
imp 21632 89
* 1 21629
+ 21634 17
= 278 21635
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
imp 21633 21640
imp 21641 89
= 976 981
imp 21643 289
imp 21643 89
imp 21645 206
imp 21646 89
imp 21644 21647
imp 21648 89
* 7185 142
s 21650
= 297 21651
imp 21652 89
all 21653
imp 21654 89
* 1 21651
+ 21656 18
= 278 21657
imp 21658 89
all 21659
imp 21660 89
imp 21661 89
imp 21655 21662
imp 21663 89
imp 21664 89
imp 21649 21665
imp 21666 89
imp 21667 89
imp 21642 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
spec 21674 614 3161
* 2732 17
s 21676
= 2638 21677
imp 21678 89
all 21679
imp 21680 89
* 1 21677
+ 21682 621
= 127 21683
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
imp 21681 21688
imp 21689 89
imp 19680 9909
imp 19682 9912
imp 21692 89
imp 21691 21693
imp 21694 89
* 6489 17
s 21696
= 21061 21697
imp 21698 89
all 21699
imp 21700 89
* 1 21697
+ 21702 8376
= 127 21703
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
imp 21701 21708
imp 21709 89
imp 21710 89
imp 21695 21711
imp 21712 89
imp 21713 89
imp 21690 21714
imp 21715 89
spec 21625 278 3161
* 2732 142
s 21718
= 2638 21719
imp 21720 89
all 21721
imp 21722 89
* 1 21719
+ 21724 621
= 278 21725
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
imp 21723 21730
imp 21731 89
= 4048 3166
imp 21733 89
all 21734
imp 21735 89
* 3166 278
s 21737
= 7 21738
imp 21739 89
all 21740
imp 21741 89
* 1 21738
+ 21743 5
= 614 21744
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
imp 21742 21749
imp 21750 89
= 7 21581
imp 21752 89
all 21753
imp 21754 89
+ 21586 5
= 142 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21755 21761
imp 21762 89
imp 21751 21763
imp 21736 21764
= 278 745
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
imp 743 21770
imp 21771 89
imp 630 21772
imp 11619 21773
all 21774
spec 21775 621 3161
spec 21765 614 21776
spec 107 2637 3161
mp 12386 21777 21778
mp 21732 21779 3161
mp 21690 3161 21780
mp 21695 3161 3161
mp 21710 21782 3161
intro 21783
mp 21713 21781 21784
intro 21785
mp 21716 21717 21786
intro 21787
mp 21627 21675 21788
intro 21789
subst 21578 621 1 21579 21790
mp 3024 3161 21791
intro 21792
mp 11495 21538 21793
intro 21794
dne 21795
intro 21796
gen 21797
mp 6002 21193 21798
intro 21799
mp 20986 21192 21800
intro 21801
mp 20989 21161 21802
intro 21803
mp 21159 21160 21804
intro 21805
intro 21806
mp 21012 3161 3161
intro 21808
intro 21809
mp 21014 3161 21810
intro 21811
dne 21812
mp 21012 21807 21813
intro 21814
intro 21193
intro 21816
mp 21014 3161 21817
intro 21818
dne 21819
mp 20984 21815 21820
intro 21821
mp 21015 21822 3161
mp 21115 3161 21823
intro 21824
gen 21825
mp 21017 3161 21826
intro 21827
dne 21828
mp 21087 3161 21829
intro 21830
gen 21831
mp 21020 21059 21832
intro 21833
dne 21834
intro 21835
mp 857 3161 3161
intro 21837
intro 21838
mp 859 3161 21839
intro 21840
dne 21841
mp 857 21836 21842
intro 21843
mp 833 3161 3161
intro 21845
intro 21846
mp 859 3161 21847
intro 21848
dne 21849
mp 833 21844 21850
intro 21851
mp 860 3161 3161
intro 21853
intro 21854
mp 862 3161 21855
intro 21856
dne 21857
mp 860 21852 21858
intro 21859
mp 862 3161 20093
intro 21861
dne 21862
mp 266 21860 21863
intro 21864
mp 863 21865 3161
mp 20995 3161 21866
intro 21867
gen 21868
mp 865 3161 21869
intro 21870
dne 21871
mp 20970 3161 21872
intro 21873
gen 21874
mp 868 3161 21875
intro 21876
dne 21877
intro 21878
intro 21879
gen 21880
gen 21881
gen 21882
gen 21883
mp 920 20945 21884
intro 21885
imp 481 387
imp 348 21887
all 21888
= 18497 5
imp 21890 89
all 21891
imp 21892 89
imp 21893 89
imp 21889 21894
imp 21895 89
imp 21896 89
imp 348 21897
imp 21898 89
imp 21899 89
all 21900
+ 614 127
+ 21902 1
= 21903 5
imp 21904 89
all 21905
imp 21906 89
imp 21907 89
imp 390 21908
imp 21909 89
imp 21910 89
imp 348 21911
imp 21912 89
imp 21913 89
all 21914
imp 21915 89
spec 400 128 3161
spec 21916 5 21917
imp 21408 443
imp 12695 21919
all 21920
all 21921
imp 21922 89
imp 833 21923
imp 21924 89
imp 21925 89
all 21926
imp 21927 89
imp 21928 89
all 21929
imp 21930 89
imp 801 752
imp 785 21932
all 21933
all 21934
imp 21935 89
all 21936
imp 17771 387
imp 348 21938
all 21939
imp 21408 752
imp 12695 21941
all 21942
all 21943
imp 21944 89
all 21945
imp 21946 89
imp 5699 21947
imp 21940 21948
imp 348 21949
* 183 976
s 21951
= 7 21952
imp 21953 89
all 21954
imp 21955 89
* 1 21952
+ 21957 5
= 981 21958
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
imp 21956 21963
imp 21964 89
imp 21965 752
imp 613 21966
all 21967
all 21968
imp 21969 89
all 21970
imp 21971 89
imp 3320 21972
imp 390 21973
imp 348 21974
all 21975
= 995 623
imp 21977 89
all 21978
imp 21979 89
imp 21980 89
imp 620 21981
imp 21982 89
imp 21983 752
imp 613 21984
all 21985
all 21986
imp 21987 89
all 21988
imp 21989 89
imp 3356 21990
imp 390 21991
imp 348 21992
all 21993
all 21994
spec 765 142 3161
spec 21995 127 21996
spec 21976 17 21997
spec 21950 1 21998
mp 348 21999 3161
mp 21889 22000 3161
= 3483 18209
imp 22002 89
all 22003
imp 22004 89
= 3311 21902
imp 22006 89
all 22007
imp 22008 89
imp 21907 5699
imp 22009 22010
= 3316 17
imp 22012 89
all 22013
imp 22014 89
imp 123 3320
imp 22015 22016
all 22017
spec 140 142 3161
spec 22018 10990 22019
spec 22011 1 22020
= 10990 10990
spec 22003 5 3161
refl 10990
law 22024
mp 22022 22023 22025
intro 22026
mp 22005 22021 22027
mp 21893 22028 3161
mp 5860 22001 22029
imp 21965 443
imp 13350 22031
all 22032
all 22033
imp 22034 89
imp 20823 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
imp 22040 89
all 22041
imp 22042 89
* 665 127
s 22044
= 664 22045
imp 22046 89
all 22047
imp 22048 89
* 1 22045
+ 22050 142
= 5 22051
imp 22052 89
all 22053
imp 22054 89
imp 22055 89
imp 22049 22056
imp 22057 89
= 142 21001
imp 22059 89
all 22060
imp 22061 89
imp 22062 89
imp 20999 22063
imp 22064 89
= 127 21001
imp 22066 89
all 22067
imp 22068 89
imp 22069 89
imp 20999 22070
imp 22071 89
imp 22065 22072
imp 12695 22073
all 22074
all 22075
imp 22076 89
imp 22058 22077
imp 22078 89
imp 22079 89
all 22080
imp 17771 533
imp 348 22082
all 22083
imp 16126 599
imp 348 22085
all 22086
* 896 142
s 22088
= 184 22089
imp 22090 89
all 22091
imp 22092 89
* 1 22089
+ 22094 17
= 5 22095
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
imp 22093 22100
imp 22101 89
= 278 623
imp 22103 89
all 22104
imp 22105 89
imp 22106 89
imp 620 22107
imp 22108 89
imp 22109 637
imp 13350 22110
all 22111
all 22112
imp 22113 89
imp 22102 22114
imp 22115 89
imp 22116 89
all 22117
imp 22118 89
imp 383 22119
imp 22087 22120
imp 595 22121
imp 383 485
imp 348 22123
all 22124
= 5 21544
imp 22126 89
all 22127
imp 22128 89
imp 22129 89
imp 21542 22130
imp 22131 89
= 614 794
imp 22133 89
all 22134
imp 22135 89
imp 22136 89
imp 791 22137
imp 22138 89
= 127 794
imp 22140 89
all 22141
imp 22142 89
imp 22143 89
imp 791 22144
imp 22145 89
imp 22139 22146
imp 613 22147
all 22148
all 22149
imp 22150 89
imp 22132 22151
imp 22152 89
imp 22153 89
all 22154
imp 22155 89
imp 481 22156
imp 22125 22157
imp 477 22158
all 22159
spec 653 1 3161
spec 652 5 22161
spec 22160 127 22162
spec 22122 17 22163
mp 344 22164 3161
mp 22084 22165 3161
= 21903 17
imp 22167 89
all 22168
imp 22169 89
= 128 21902
imp 22171 89
all 22172
imp 22173 89
+ 621 142
= 143 22175
imp 22176 89
all 22177
imp 22178 89
+ 22175 1
= 22180 5
imp 22181 89
all 22182
imp 22183 89
imp 22184 737
imp 22179 22185
spec 19490 18209 19491
spec 22186 5 22187
= 18390 18209
spec 22172 278 3161
spec 17188 278 17189
mp 22189 22190 22191
intro 22192
mp 22174 22188 22193
mp 22170 22194 3161
mp 132 22166 22195
* 183 981
s 22197
= 7 22198
imp 22199 89
all 22200
imp 22201 89
* 1 22198
+ 22203 5
= 995 22204
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
imp 22202 22209
imp 22210 89
imp 22211 443
imp 5076 22212
all 22213
all 22214
imp 22215 89
imp 2803 22216
imp 22217 89
imp 22218 89
all 22219
imp 22220 89
imp 22221 89
all 22222
imp 22223 89
spec 22222 1 3161
imp 21408 22072
imp 12695 22226
all 22227
all 22228
imp 22229 89
imp 22058 22230
imp 22231 89
spec 22038 17 3161
mp 22058 3161 3161
= 278 19983
imp 22235 89
all 22236
imp 22237 89
imp 22238 89
imp 19982 22239
imp 22240 89
= 142 19983
imp 22242 89
all 22243
imp 22244 89
imp 22245 89
imp 19982 22246
imp 22247 89
imp 22241 22248
imp 13343 22249
= 278 794
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
imp 791 22255
imp 22256 89
imp 22139 22257
imp 5076 22258
all 22259
spec 22260 5 3161
spec 22250 1 22261
mp 12695 22262 3161
* 271 976
s 22264
= 7 22265
imp 22266 89
all 22267
imp 22268 89
* 1 22265
+ 22270 5
= 981 22271
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
imp 22269 22276
imp 22277 89
imp 22278 22241
imp 13343 22279
imp 22211 22139
imp 5076 22281
all 22282
spec 22283 5 3161
spec 22280 1 22284
mp 12695 22285 3161
mp 21408 22286 3161
mp 22065 22263 22287
intro 22288
intro 22289
gen 22290
gen 22291
mp 22229 22234 22292
intro 22293
mp 22232 22233 22294
intro 22295
mp 22040 22225 22296
intro 22297
intro 22298
mp 22076 3161 3161
intro 22300
intro 22301
mp 22078 3161 22302
intro 22303
dne 22304
mp 22076 22299 22305
intro 22306
intro 22234
intro 22308
mp 22078 3161 22309
intro 22310
dne 22311
mp 22058 22307 22312
intro 22313
mp 22079 22314 3161
mp 22224 3161 22315
intro 22316
gen 22317
mp 22081 22196 22318
intro 22319
dne 22320
mp 22043 3161 22321
intro 22322
gen 22323
mp 21937 22030 22324
intro 22325
dne 22326
intro 22327
mp 21893 3161 3161
intro 22329
intro 22330
mp 21895 3161 22331
intro 22332
dne 22333
mp 21893 22328 22334
intro 22335
mp 21889 3161 3161
intro 22337
intro 22338
mp 21895 3161 22339
intro 22340
dne 22341
mp 21889 22336 22342
intro 22343
mp 21896 3161 3161
intro 22345
intro 22346
mp 21898 3161 22347
intro 22348
dne 22349
mp 21896 22344 22350
intro 22351
mp 348 3161 3161
intro 22353
intro 22354
mp 21898 3161 22355
intro 22356
dne 22357
mp 348 22352 22358
intro 22359
mp 21899 22360 3161
mp 21931 3161 22361
intro 22362
gen 22363
mp 21901 21918 22364
intro 22365
dne 22366
gen 22367
gen 22368
gen 22369
gen 22370
mp 818 21886 22371
intro 22372
imp 801 22072
imp 2055 22374
all 22375
all 22376
imp 22377 89
all 22378
imp 22379 89
imp 383 22380
all 22381
spec 22381 5 3161
mp 15166 22383 15188
intro 22384
imp 2492 22374
all 22386
all 22387
imp 22388 89
all 22389
imp 22390 89
imp 540 22391
imp 22381 22392
all 22393
imp 5496 753
all 22395
all 22396
imp 22397 89
all 22398
imp 22399 89
imp 5514 22400
ind 22381
= 0 436
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
imp 425 22407
imp 22408 89
imp 21008 22409
imp 5496 22410
all 22411
all 22412
spec 22398 0 3161
dne 5543
intro 22415
intro 22416
gen 22417
gen 22418
mp 22413 22414 22419
intro 22420
intro 22421
mp 22401 22402 22422
mp 383 3161 3161
= 184 665
imp 22425 89
all 22426
imp 22427 89
imp 21408 637
imp 22428 22429
all 22430
all 22431
imp 22432 89
all 22433
imp 22434 89
imp 19990 89
all 22436
imp 801 89
all 22438
imp 22439 89
= 976 436
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
imp 425 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
all 22450
spec 453 278 3161
spec 22451 142 22452
spec 22440 5 22453
= 184 896
imp 22455 89
all 22456
imp 22457 89
imp 21965 22146
imp 22458 22459
all 22460
all 22461
imp 22462 89
all 22463
imp 22464 89
= 5 21225
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
imp 21223 22470
imp 22471 89
imp 22257 22146
imp 785 22473
all 22474
all 22475
imp 22476 89
imp 22472 22477
imp 22478 89
imp 22479 89
all 22480
imp 17771 2122
imp 348 22482
all 22483
= 5 21274
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
imp 21272 22489
imp 22490 89
= 614 21401
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
imp 21399 22496
imp 22497 89
= 127 21401
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 21399 22503
imp 22504 89
imp 22498 22505
imp 12695 22506
all 22507
all 22508
imp 22509 89
imp 22491 22510
imp 22511 89
imp 22512 89
all 22513
imp 22514 89
imp 17771 22515
imp 22484 22516
imp 1482 22517
imp 383 12594
imp 348 22519
all 22520
= 5 19852
imp 22522 89
all 22523
imp 22524 89
imp 22525 89
imp 19850 22526
imp 22527 89
= 621 21958
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
imp 21956 22533
imp 22534 89
= 127 21958
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
imp 21956 22540
imp 22541 89
imp 22535 22542
imp 613 22543
all 22544
all 22545
imp 22546 89
imp 22528 22547
imp 22548 89
imp 22549 89
all 22550
imp 22551 89
imp 16126 22552
imp 22521 22553
imp 2649 22554
all 22555
= 792 623
imp 22557 89
all 22558
imp 22559 89
imp 22560 89
imp 620 22561
imp 22562 89
imp 22563 637
imp 613 22564
all 22565
all 22566
imp 22567 89
imp 609 22568
imp 22569 89
imp 22570 89
all 22571
imp 22572 89
imp 383 22573
imp 602 22574
imp 595 22575
all 22576
all 22577
spec 653 5 3161
spec 22578 127 22579
spec 22556 17 22580
spec 22518 1 22581
mp 477 22582 3161
= 8 621
imp 22584 89
all 22585
imp 22586 89
imp 22587 2122
imp 348 22588
spec 22589 1 3161
mp 348 22590 3161
= 143 614
imp 22592 89
all 22593
imp 22594 89
imp 5860 123
imp 15268 22596
spec 140 1 3161
spec 139 127 22598
spec 22597 278 22599
mp 481 22600 3161
mp 22595 22601 3161
mp 16126 22591 22602
intro 22603
intro 22604
gen 22605
mp 488 22583 22606
= 3316 142
imp 22608 89
all 22609
imp 22610 89
= 25 792
imp 22612 89
all 22613
imp 22614 89
imp 3356 123
imp 22615 22616
spec 139 614 22598
spec 22617 127 22618
imp 21375 21530
= 8 976
imp 22621 89
all 22622
imp 22623 89
imp 21408 22624
all 22625
= 981 436
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
imp 425 22631
imp 22632 89
= 8 981
imp 22634 89
all 22635
imp 22636 89
imp 22633 22637
all 22638
all 22639
spec 658 614 3161
spec 22640 278 22641
spec 22626 17 22642
spec 22620 1 22643
mp 19990 22644 3161
mp 22587 22619 22645
mp 22611 22646 3161
mp 481 22607 22647
= 184 2637
imp 22649 89
all 22650
imp 22651 89
imp 22211 22505
imp 22652 22653
all 22654
all 22655
imp 22656 89
all 22657
imp 22658 89
spec 22657 1 3161
= 5 278
imp 22661 89
* 271 792
s 22663
= 7 22664
imp 22665 89
all 22666
imp 22667 89
* 1 22664
+ 22669 5
= 614 22670
imp 22671 89
all 22672
imp 22673 89
imp 22674 89
imp 22668 22675
imp 22676 89
= 142 22670
imp 22678 89
all 22679
imp 22680 89
imp 22681 89
imp 22668 22682
imp 22683 89
imp 22677 22684
imp 12688 22685
= 278 21958
imp 22687 89
all 22688
imp 22689 89
imp 22690 89
imp 21956 22691
imp 22692 89
imp 22535 22693
imp 13350 22694
all 22695
spec 22696 5 3161
spec 22686 1 22697
mp 785 22698 3161
* 271 981
s 22700
= 7 22701
imp 22702 89
all 22703
imp 22704 89
* 1 22701
+ 22706 5
= 995 22707
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
imp 22705 22712
imp 22713 89
imp 22714 22677
imp 12688 22715
* 183 995
s 22717
= 7 22718
imp 22719 89
all 22720
imp 22721 89
* 1 22718
+ 22723 5
= 998 22724
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
imp 22722 22729
imp 22730 89
imp 22731 22535
imp 13350 22732
all 22733
spec 22734 5 3161
spec 22716 1 22735
mp 785 22736 3161
mp 21965 22737 3161
mp 22257 22699 22738
intro 22739
spec 13162 278 13163
spec 13169 278 13170
mp 22458 22742 3161
mp 15273 22741 22743
mp 22662 22744 3161
mp 785 22740 22745
mp 22146 3161 22746
intro 22747
* 6 792
s 22749
= 184 22750
imp 22751 89
all 22752
imp 22753 89
* 1 22750
+ 22755 17
= 142 22756
imp 22757 89
all 22758
imp 22759 89
imp 22760 89
imp 22754 22761
imp 22762 89
subst 1868 5 278 3161 3369
* 896 976
s 22765
= 7 22766
imp 22767 89
all 22768
imp 22769 89
* 1 22766
+ 22771 5
= 981 22772
imp 22773 89
all 22774
imp 22775 89
imp 22776 89
imp 22770 22777
imp 22778 89
* 2637 792
s 22780
= 7 22781
imp 22782 89
all 22783
imp 22784 89
* 1 22781
+ 22786 5
= 142 22787
imp 22788 89
all 22789
imp 22790 89
imp 22791 89
imp 22785 22792
imp 22793 89
= 664 22766
imp 22795 89
all 22796
imp 22797 89
+ 22771 142
= 981 22799
imp 22800 89
all 22801
imp 22802 89
imp 22803 89
imp 22798 22804
imp 22805 89
* 2637 981
s 22807
= 1483 22808
imp 22809 89
all 22810
imp 22811 89
* 1 22808
+ 22813 278
= 995 22814
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
imp 22812 22819
imp 22820 89
= 7 22808
imp 22822 89
all 22823
imp 22824 89
+ 22813 5
= 995 22826
imp 22827 89
all 22828
imp 22829 89
imp 22830 89
imp 22825 22831
imp 22832 89
imp 22833 11450
imp 22821 22834
* 2732 995
s 22836
= 184 22837
imp 22838 89
all 22839
imp 22840 89
* 1 22837
+ 22842 17
= 998 22843
imp 22844 89
all 22845
imp 22846 89
imp 22847 89
imp 22841 22848
imp 22849 89
= 7 22837
imp 22851 89
all 22852
imp 22853 89
+ 22842 5
= 998 22855
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
imp 22854 22860
imp 22861 89
imp 22862 119
imp 22850 22863
all 22864
* 271 998
s 22866
= 184 22867
imp 22868 89
all 22869
imp 22870 89
* 1 22867
+ 22872 17
= 1188 22873
imp 22874 89
all 22875
imp 22876 89
imp 22877 89
imp 22871 22878
imp 22879 89
= 7 22867
imp 22881 89
all 22882
imp 22883 89
+ 22872 5
= 1188 22885
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
imp 22884 22890
imp 22891 89
imp 22892 119
imp 22880 22893
all 22894
all 22895
= 1322 280
imp 22897 89
all 22898
imp 22899 89
imp 22900 89
imp 277 22901
imp 22902 89
= 1322 719
imp 22904 89
all 22905
imp 22906 89
imp 22907 89
imp 718 22908
imp 22909 89
imp 22910 119
imp 22903 22911
all 22912
all 22913
all 22914
spec 732 976 3161
spec 22915 792 22916
spec 22896 278 22917
spec 22865 127 22918
spec 22835 1 22919
mp 22806 22920 3161
mp 22779 22921 3161
subst 22794 127 1 22922 3161
intro 22923
* 6 981
s 22925
= 184 22926
imp 22927 89
all 22928
imp 22929 89
* 1 22926
+ 22931 17
= 995 22932
imp 22933 89
all 22934
imp 22935 89
imp 22936 89
imp 22930 22937
imp 22938 89
subst 8406 278 5 22764 9674
subst 22939 5 278 22940 3161
mp 22779 22924 22941
subst 22763 278 5 22764 22942
mp 22146 3161 22943
intro 22944
mp 22662 22748 22945
intro 22946
dne 22947
intro 22948
intro 22949
gen 22950
gen 22951
mp 22462 22660 22952
intro 22953
intro 22954
mp 22476 3161 3161
intro 22956
intro 22957
mp 22478 3161 22958
intro 22959
dne 22960
mp 22476 22955 22961
intro 22962
mp 22472 3161 3161
intro 22964
intro 22965
mp 22478 3161 22966
intro 22967
dne 22968
mp 22472 22963 22969
intro 22970
mp 22479 22971 3161
mp 22659 3161 22972
intro 22973
gen 22974
mp 22481 22648 22975
intro 22976
dne 22977
mp 22465 3161 22978
intro 22979
gen 22980
mp 22437 22454 22981
intro 22982
dne 22983
mp 22435 3161 22984
intro 22985
gen 22986
mp 22379 22424 22987
intro 22988
dne 22989
intro 22990
imp 201 123
imp 18422 22992
spec 139 208 22598
spec 22993 17 22994
spec 117 1 3161
mp 117 22995 22996
mp 540 22997 3161
mp 383 22991 22998
intro 22999
intro 23000
gen 23001
mp 22394 22423 23002
mp 22382 22385 23003
intro 23004
intro 23005
intro 23006
gen 23007
gen 23008
gen 23009
gen 23010
mp 766 22373 23011
intro 23012
+ 572 5
= 23014 278
imp 23015 89
all 23016
imp 23017 89
imp 23018 89
imp 718 23019
imp 23020 89
+ 572 17
= 23022 278
imp 23023 89
all 23024
imp 23025 89
imp 23026 89
imp 277 23027
imp 23028 89
* 21219 1
+ 23030 127
= 23031 614
imp 23032 89
all 23033
imp 23034 89
imp 23035 89
imp 21319 23036
imp 23037 89
+ 23030 5
= 23039 614
imp 23040 89
all 23041
imp 23042 89
imp 23043 89
imp 21379 23044
imp 23045 89
imp 23046 2012
imp 23038 23047
* 21268 1
+ 23049 17
= 23050 621
imp 23051 89
all 23052
imp 23053 89
imp 23054 89
imp 21272 23055
imp 23056 89
= 7 21268
imp 23058 89
all 23059
imp 23060 89
+ 23049 5
= 23062 621
imp 23063 89
all 23064
imp 23065 89
imp 23066 89
imp 23061 23067
imp 23068 89
imp 23069 119
imp 23057 23070
all 23071
= 689 792
imp 23073 89
all 23074
imp 23075 89
imp 23076 89
imp 688 23077
imp 23078 89
= 407 792
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
imp 405 23084
imp 23085 89
imp 23086 119
imp 23079 23087
all 23088
all 23089
spec 708 142 3161
spec 23090 420 23091
spec 23072 5 23092
spec 23048 1 23093
imp 21387 23046
* 616 1
+ 23096 5
= 23097 621
imp 23098 89
all 23099
imp 23100 89
imp 23101 89
imp 620 23102
imp 23103 89
imp 630 23104
all 23105
= 792 436
imp 23107 89
all 23108
imp 23109 89
imp 23110 89
imp 425 23111
imp 23112 89
= 427 792
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 425 23118
imp 23119 89
imp 23113 23120
all 23121
all 23122
spec 713 142 3161
spec 23123 127 23124
spec 23106 17 23125
spec 23095 5 23126
mp 287 23127 3161
mp 23029 23094 23128
spec 23095 1 23126
mp 726 23130 3161
mp 23021 23129 23131
intro 23132
intro 23133
gen 23134
gen 23135
gen 23136
gen 23137
gen 23138
mp 733 23013 23139
intro 23140
mp 425 3161 3161
intro 23142
intro 23143
mp 442 3161 23144
intro 23145
dne 23146
mp 425 3161 23147
mp 440 3161 3161
intro 23149
intro 23150
mp 442 3161 23151
intro 23152
dne 23153
spec 23024 1 3161
* 273 5
+ 23156 17
= 23157 1
subst 2428 142 436 3161 5716
= 23157 42
= 572 279
spec 66 421 3161
spec 23161 1 23162
refl 427
law 23164
subst 23160 426 435 23163 23165
subst 23158 436 142 23159 23166
mp 428 23155 23167
intro 23168
mp 23026 3161 23169
intro 23170
gen 23171
mp 439 23154 23172
intro 23173
dne 23174
mp 431 23148 23175
intro 23176
intro 23177
gen 23178
gen 23179
gen 23180
gen 23181
mp 714 23141 23182
intro 23183
imp 675 89
all 23185
+ 670 17
= 671 23187
= 3472 17187
imp 23189 5690
spec 16234 17 16235
spec 23190 670 23191
* 665 17
+ 23193 142
= 23194 1
* 665 1
+ 23196 127
+ 23193 127
= 23197 23198
= 767 665
imp 23200 89
all 23201
imp 23202 89
= 664 896
imp 23204 89
all 23205
imp 23206 89
+ 819 127
= 23208 614
+ 23196 142
= 23210 614
imp 23211 219
imp 23209 23212
imp 23207 23213
= 1483 2637
imp 23215 89
all 23216
imp 23217 89
+ 1288 142
= 23219 621
* 896 1
+ 23221 278
= 23222 621
imp 23223 219
imp 23220 23224
imp 23218 23225
all 23226
+ 2789 278
= 23228 792
* 2637 1
+ 23230 17
= 23231 792
imp 23232 219
imp 23229 23233
imp 2736 23234
all 23235
all 23236
= 664 3166
imp 23238 89
all 23239
imp 23240 89
+ 3113 127
= 23242 976
* 2732 1
+ 23244 17
= 23245 976
imp 23246 219
imp 23243 23247
imp 23241 23248
all 23249
all 23250
all 23251
all 16165
spec 683 278 3161
spec 23253 142 23254
spec 23252 17 23255
spec 23237 127 23256
spec 23227 1 23257
spec 23214 5 23258
mp 23203 23259 3161
mp 675 23260 3161
mp 672 23261 3161
mp 123 18275 23262
= 1483 896
imp 23264 89
all 23265
imp 23266 89
= 23194 614
= 23197 614
imp 23269 383
imp 23268 23270
imp 23267 23271
+ 1288 278
= 23273 621
+ 23221 142
= 23275 621
imp 23276 219
imp 23274 23277
imp 12082 23278
all 23279
+ 2789 614
= 23281 792
imp 23282 23233
imp 12119 23283
all 23284
all 23285
spec 23252 127 23255
spec 23286 17 23287
spec 23280 5 23288
spec 23272 1 23289
mp 669 23290 3161
mp 672 23291 3161
mp 675 23292 3161
mp 219 23263 23293
subst 1868 5 1 23294 3369
subst 2219 1 5 23295 3456
refl 23187
law 23297
subst 23199 5 1 23296 23298
= 1 23208
refl 674
law 23301
subst 23300 674 278 3161 23302
subst 12406 674 23187 23299 23303
subst 23195 278 23187 23304 3161
mp 23188 23192 23305
mp 11449 3161 23306
intro 23307
gen 23308
mp 23186 3161 23309
intro 23310
dne 23311
mp 37 3161 23312
intro 23313
gen 23314
mp 692 3161 23315
intro 23316
dne 23317
intro 23318
mp 700 3161 3161
intro 23320
intro 23321
mp 702 3161 23322
intro 23323
dne 23324
mp 700 23319 23325
intro 23326
mp 405 3161 3161
intro 23328
intro 23329
mp 702 3161 23330
intro 23331
dne 23332
mp 405 23327 23333
intro 23334
mp 703 23335 3161
intro 23336
mp 693 3161 3161
intro 23338
intro 23339
mp 695 3161 23340
intro 23341
dne 23342
mp 693 23337 23343
intro 23344
intro 17701
intro 23346
mp 695 3161 23347
intro 23348
dne 23349
mp 688 23345 23350
intro 23351
mp 696 23352 3161
intro 23353
intro 23354
gen 23355
gen 23356
gen 23357
gen 23358
mp 709 23184 23359
intro 23360
s 23194
+ 23362 1
= 23363 23194
imp 23364 89
all 23365
imp 23366 89
spec 196 671 3161
+ 23208 1
= 23369 23194
imp 23370 89
all 23371
imp 23372 89
= 23363 23208
imp 23374 89
all 23375
imp 23376 89
+ 19586 278
s 23378
+ 23379 1
* 896 17
+ 23381 142
= 23380 23382
imp 23383 89
all 23384
imp 23385 89
+ 23382 1
= 23387 5
imp 23388 89
all 23389
imp 23390 89
= 23380 5
imp 23392 89
all 23393
imp 23394 89
imp 23391 23395
imp 23386 23396
* 2637 142
+ 23398 614
s 23399
+ 23400 1
= 23401 17
imp 23402 89
all 23403
imp 23404 89
= 23401 5
imp 23406 89
all 23407
imp 23408 89
imp 123 23409
imp 23405 23410
all 23411
s 671
spec 140 23413 3161
spec 23412 674 23414
spec 23397 671 23415
+ 23193 665
+ 23417 1
= 23418 23208
imp 23419 89
all 23420
imp 23421 89
= 23363 23417
imp 23423 89
all 23424
imp 23425 89
+ 19586 896
= 23380 23427
imp 23428 89
all 23429
imp 23430 89
+ 23427 1
= 23432 5
imp 23433 89
all 23434
imp 23435 89
imp 23436 23395
imp 23431 23437
+ 670 663
spec 23412 23439 23414
spec 23438 674 23440
+ 23193 663
+ 23442 1
= 23443 23417
imp 23444 89
all 23445
imp 23446 89
= 23363 23442
imp 23448 89
all 23449
imp 23450 89
+ 19586 665
= 23380 23452
imp 23453 89
all 23454
imp 23455 89
+ 23452 1
= 23457 5
imp 23458 89
all 23459
imp 23460 89
imp 23461 23395
imp 23456 23462
+ 670 271
spec 23412 23464 23414
spec 23463 23439 23465
= 23413 23464
= 23362 1
imp 23468 23395
spec 125 23413 3161
spec 23469 23464 23470
= 1 23442
addS 670 127
law 23473
refl 23464
law 23475
subst 23472 23464 23413 23474 23476
mp 23467 23471 23477
mp 23451 23466 23478
+ 23193 1
= 23480 23193
imp 23481 89
all 23482
imp 23483 89
+ 19586 1
= 23485 19586
imp 23486 89
all 23487
imp 23488 89
+ 19586 5
= 23457 23490
imp 23491 89
all 23492
imp 23493 89
imp 14247 23494
imp 23489 23495
+ 23398 1
= 23497 23398
imp 23498 89
all 23499
imp 23500 89
+ 23398 17
+ 23502 1
+ 23398 5
= 23503 23504
imp 23505 89
all 23506
imp 23507 89
imp 123 23508
imp 23501 23509
all 23510
* 2732 278
+ 23512 1
= 23513 127
imp 23514 89
all 23515
imp 23516 89
+ 23512 17
+ 23518 1
= 23519 150
imp 23520 89
all 23521
imp 23522 89
imp 123 23523
imp 23517 23524
all 23525
all 23526
spec 159 670 3161
spec 23527 670 23528
spec 23511 271 23529
spec 23496 663 23530
spec 107 670 3161
mp 23484 23531 23532
mp 669 23533 3161
mp 23447 23479 23534
mp 23426 23441 23535
+ 819 1
= 23537 23208
imp 23538 89
all 23539
imp 23540 89
= 23418 819
imp 23542 89
all 23543
imp 23544 89
= 23432 23381
imp 23546 89
all 23547
imp 23548 89
+ 23381 1
= 23550 5
imp 23551 89
all 23552
imp 23553 89
imp 23554 23436
imp 23549 23555
+ 23398 2637
+ 23557 1
= 23558 17
imp 23559 89
all 23560
imp 23561 89
= 23558 5
imp 23563 89
all 23564
imp 23565 89
imp 123 23566
imp 23562 23567
all 23568
spec 140 23439 3161
spec 23569 673 23570
spec 23556 674 23571
* 665 183
+ 23573 1
= 23574 819
imp 23575 89
all 23576
imp 23577 89
= 23418 23573
imp 23579 89
all 23580
imp 23581 89
* 896 271
= 23432 23583
imp 23584 89
all 23585
imp 23586 89
+ 23583 1
= 23588 5
imp 23589 89
all 23590
imp 23591 89
imp 23592 23436
imp 23587 23593
* 663 6
spec 23569 23595 23570
spec 23594 673 23596
= 23439 23595
= 23417 1
imp 23599 23436
spec 125 23439 3161
spec 23600 23595 23601
= 1 23573
mulS 663 5
law 23604
refl 23595
law 23606
subst 23603 23595 23439 23605 23607
mp 23598 23602 23608
mp 23582 23597 23609
= 1483 665
imp 23611 89
all 23612
imp 23613 89
= 2650 896
imp 23615 89
all 23616
imp 23617 89
= 23588 1288
imp 23619 89
all 23620
imp 23621 89
imp 5522 23622
imp 23618 23623
* 2637 17
+ 23625 1
= 23626 2789
imp 23627 89
all 23628
imp 23629 89
imp 123 23630
imp 12086 23631
all 23632
= 3431 127
imp 23634 89
all 23635
imp 23636 89
+ 21676 1
= 23638 163
imp 23639 89
all 23640
imp 23641 89
imp 123 23642
imp 23637 23643
all 23644
all 23645
spec 172 663 3161
spec 23646 663 23647
spec 23633 6 23648
spec 23624 1 23649
spec 107 663 3161
mp 23614 23650 23651
mp 201 23652 3161
mp 23578 23610 23653
mp 23545 23572 23654
= 674 674
spec 23539 17 3161
mp 23656 23657 23302
intro 23658
mp 23541 23655 23659
mp 23422 23536 23660
mp 23377 23416 23661
= 674 671
= 23208 1
imp 23664 23391
spec 125 674 3161
spec 23665 671 23666
= 1 23194
refl 671
law 23669
subst 23668 671 278 3161 23670
subst 23664 278 671 23671 3161
mp 23663 23667 23672
mp 23373 23662 23673
mp 23367 23368 23674
intro 23675
imp 219 89
spec 661 1 3161
spec 660 5 23678
mp 23677 23679 3161
mp 201 23676 23680
intro 23681
dne 23682
intro 23683
intro 23684
intro 23685
gen 23686
gen 23687
gen 23688
gen 23689
gen 23690
gen 23691
mp 684 23361 23692
intro 23693
spec 224 5 13176
mp 219 23695 19363
imp 2012 136
spec 125 5 3161
spec 23697 1 23698
subst 2219 1 5 3161 3456
mp 119 23699 23700
mp 123 3161 23701
intro 23702
mp 2423 23696 23703
intro 23704
gen 23705
gen 23706
mp 662 23694 23707
intro 23708
+ 5 435
= 23710 142
spec 15266 435 3161
* 5 273
+ 17 23713
= 23714 1
spec 11002 435 11003
subst 23715 436 142 23159 23716
mp 23711 23712 23717
intro 23718
mp 15268 3161 23719
intro 23720
gen 23721
mp 439 23154 23722
intro 23723
dne 23724
intro 23725
gen 23726
gen 23727
gen 23728
gen 23729
mp 659 23709 23730
intro 23731
s 16189
* 23733 1
* 21219 17
s 23735
= 23734 23736
imp 23737 89
all 23738
imp 23739 89
imp 1968 23740
all 23741
imp 23742 89
all 23743
imp 219 485
imp 348 23745
all 23746
* 6 614
s 23748
* 23749 1
* 19789 17
s 23751
= 23750 23752
imp 23753 89
all 23754
imp 23755 89
imp 540 23756
all 23757
imp 23758 89
all 23759
imp 23760 89
imp 23747 23761
imp 477 23762
spec 557 17 3161
spec 23763 5 23764
mp 595 23765 3161
mp 602 23766 3161
= 5 21320
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
imp 21319 23772
imp 23773 89
imp 801 22146
imp 785 23775
all 23776
all 23777
imp 23778 89
imp 23774 23779
imp 23780 89
imp 23781 89
all 23782
imp 23783 89
s 23156
* 272 278
+ 23786 17
* 23785 23787
+ 278 23788
= 23789 280
imp 23790 89
all 23791
imp 23792 89
imp 23793 89
imp 277 23794
imp 23795 89
* 21268 127
s 23797
* 21267 621
+ 23799 142
* 23798 23800
+ 621 23801
= 23802 623
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
imp 620 23807
imp 23808 89
imp 630 23809
imp 613 23810
all 23811
all 23812
imp 23813 89
imp 23796 23814
imp 23815 89
s 426
* 420 142
+ 23818 5
* 23817 23819
+ 142 23820
spec 23782 23821 3161
= 25 272
imp 23823 89
all 23824
imp 23825 89
imp 136 13168
spec 190 5 3161
spec 23827 420 23828
= 143 272
imp 23830 89
all 23831
imp 23832 89
imp 5860 136
imp 16118 23834
spec 18431 127 18432
spec 23835 420 23836
mp 13160 23837 3161
+ 21170 1
= 23839 272
imp 23840 89
all 23841
imp 23842 89
= 143 21170
imp 23844 89
all 23845
imp 23846 89
* 51 278
= 3483 23848
imp 23849 89
all 23850
imp 23851 89
+ 23848 1
= 23853 5
imp 23854 89
all 23855
imp 23856 89
imp 23857 5860
imp 23852 23858
= 3311 17
imp 23860 89
all 23861
imp 23862 89
imp 123 5699
imp 23863 23864
all 23865
spec 140 127 3161
spec 23866 19773 23867
spec 23859 420 23868
= 127 19773
spec 19237 19773 19238
= 1 21170
spec 56 127 3161
refl 19773
law 23874
subst 23872 19773 127 23873 23875
mp 23870 23871 23876
mp 23847 23869 23877
= 23853 670
imp 23879 89
all 23880
imp 23881 89
imp 5860 23882
imp 16074 23883
= 246 665
imp 23885 89
all 23886
imp 23887 89
+ 20546 1
= 23889 819
imp 23890 89
all 23891
imp 23892 89
imp 123 23893
imp 23888 23894
all 23895
= 23889 163
imp 23897 89
all 23898
imp 23899 89
imp 123 23900
imp 595 23901
all 23902
all 23903
spec 172 51 3161
spec 23904 183 23905
spec 23896 127 23906
spec 23884 127 23907
spec 250 17 3161
mp 16070 23908 23909
spec 107 127 3161
mp 18486 23910 23911
mp 23843 23878 23912
mp 23833 23838 23913
mp 23826 23829 23914
mp 277 3161 23915
* 1 23819
+ 23917 142
* 23918 421
+ 23919 5
= 23821 23920
spec 23791 23918 3161
s 572
* 23923 23787
+ 278 23924
* 1 23787
+ 23926 278
* 23927 273
+ 23928 17
= 23925 23929
s 23030
* 21218 614
+ 23932 5
* 23931 23933
+ 614 23934
* 1 23933
+ 23936 614
* 23937 21219
+ 23938 5
= 23935 23939
all 23940
s 23049
* 21267 17
+ 23943 5
* 23942 23944
+ 17 23945
* 1 23944
+ 23947 17
* 23948 21268
+ 23949 5
= 23946 23950
all 23951
all 23952
spec 570 420 3161
spec 23953 142 23954
spec 23941 5 23955
spec 23930 1 23956
mp 23921 23922 23957
intro 23958
mp 23793 23916 23959
intro 23960
mp 23796 3161 23961
= 23096 23801
imp 23963 89
all 23964
imp 23965 89
* 19846 1
= 23967 5
imp 23968 89
all 23969
imp 23970 89
= 10055 19852
imp 23972 89
all 23973
imp 23974 89
imp 23975 89
imp 19850 23976
imp 23977 89
imp 23971 23978
imp 19859 23979
+ 23932 127
* 23736 23981
* 663 792
s 23983
= 184 23984
imp 23985 89
all 23986
imp 23987 89
* 1 23984
+ 23989 17
= 976 23990
imp 23991 89
all 23992
imp 23993 89
imp 23994 89
imp 23988 23995
imp 23996 89
* 23984 1
= 23998 5
imp 23999 89
all 24000
imp 24001 89
= 9114 23990
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 23988 24007
imp 24008 89
imp 24002 24009
imp 23997 24010
all 24011
= 184 22265
imp 24013 89
all 24014
imp 24015 89
+ 22270 17
= 981 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24016 24022
imp 24023 89
* 22265 1
= 24025 5
imp 24026 89
all 24027
imp 24028 89
= 9386 24017
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 24016 24034
imp 24035 89
imp 24029 24036
imp 24024 24037
all 24038
all 24039
= 995 280
imp 24041 89
all 24042
imp 24043 89
imp 24044 89
imp 277 24045
imp 24046 89
+ 995 5
= 24048 280
imp 24049 89
all 24050
imp 24051 89
imp 24052 89
imp 277 24053
imp 24054 89
imp 576 24055
imp 24047 24056
all 24057
all 24058
all 24059
spec 590 614 3161
spec 24060 278 24061
spec 24040 5 24062
spec 24012 1 24063
spec 23980 23982 24064
mp 630 24065 3161
= 23096 23798
imp 24067 89
all 24068
imp 24069 89
* 896 621
s 24071
* 24072 142
s 24073
= 23967 24074
imp 24075 89
all 24076
imp 24077 89
* 24074 5
= 23967 24079
imp 24080 89
all 24081
imp 24082 89
imp 24078 24083
= 23998 17
imp 24085 89
all 24086
imp 24087 89
= 23998 69
imp 24089 89
all 24090
imp 24091 89
imp 24088 24092
all 24093
spec 368 23733 3161
spec 24094 23736 24095
spec 24084 23981 24096
* 6 621
s 24098
* 24099 1
= 24100 24074
imp 24101 89
all 24102
imp 24103 89
imp 837 24104
spec 24105 5 3161
mp 613 24106 3161
mp 24070 24097 24107
mp 23966 24066 24108
intro 24109
intro 24110
gen 24111
gen 24112
mp 23813 23962 24113
intro 24114
mp 23816 23822 24115
intro 24116
mp 23784 3161 24117
intro 24118
gen 24119
mp 23744 23767 24120
intro 24121
dne 24122
intro 24123
intro 24124
intro 24125
gen 24126
gen 24127
gen 24128
gen 24129
mp 654 23732 24130
intro 24131
mp 277 3161 3161
intro 24133
intro 24134
mp 286 3161 24135
intro 24136
dne 24137
mp 277 3161 24138
mp 284 3161 3161
intro 24140
intro 24141
mp 286 3161 24142
intro 24143
dne 24144
= 9679 21320
imp 24146 89
all 24147
imp 24148 89
= 23030 17
imp 24150 89
all 24151
+ 21273 142
= 8404 24153
imp 24154 89
all 24155
imp 24156 89
* 8 21219
+ 24158 127
= 9679 24159
spec 24155 8 3161
* 18 21268
+ 24162 142
= 17187 24163
* 5 21219
+ 24165 127
refl 614
law 24167
subst 1445 614 24166 3161 24168
* 17 21268
+ 24170 142
+ 24171 1
= 24172 24163
* 21268 5
= 1 24174
refl 23030
law 24176
subst 24175 23030 17 3161 24177
subst 1848 17 23030 24178 6318
+ 24171 24174
= 24180 1
* 1 14679
* 5 14679
+ 18864 127
+ 24183 24184
+ 5 24185
+ 14910 24186
+ 24182 24187
+ 1 24188
= 1 24163
= 24163 1
+ 24183 18864
+ 5 24192
+ 14910 24193
+ 24182 24194
+ 1 24195
+ 24196 127
* 5 14745
* 17 14745
+ 24199 16800
+ 17 24200
+ 16937 24201
+ 24198 24202
+ 5 24203
+ 24204 142
= 24205 1
+ 24195 127
+ 1 24207
+ 24203 142
+ 5 24209
= 24210 8
= 24209 1
+ 24194 127
+ 24182 24213
+ 24202 142
+ 24198 24215
+ 24198 1
= 24216 24217
= 24215 1
+ 24193 127
+ 14910 24220
+ 24201 142
+ 16937 24222
= 24223 18821
= 24222 1
+ 24192 127
+ 5 24226
+ 24200 142
+ 17 24228
= 24229 25
+ 24200 1
+ 24199 18869
= 24231 24232
* 127 17881
+ 24234 5
+ 24235 1
+ 24234 8
= 24236 24237
all 24238
spec 23 24183 3161
spec 24239 18864 24240
spec 24233 127 24241
refl 24227
law 24243
subst 24230 24226 24185 24242 24244
+ 24201 1
+ 17 24231
= 24246 24247
spec 11170 24192 11171
spec 24248 127 24249
subst 24225 24227 24186 24245 24250
refl 24221
law 24252
subst 24224 24220 24186 24251 24253
+ 24202 1
+ 16937 24246
= 24255 24256
+ 16939 5
+ 24258 1
+ 16939 8
= 24259 24260
all 24261
spec 23 14910 3161
spec 24262 24193 24263
spec 24257 127 24264
subst 24219 24221 24187 24254 24265
refl 24214
law 24267
subst 24218 24213 24187 24266 24268
+ 24203 1
+ 24198 24255
= 24270 24271
* 17 17881
+ 24273 5
+ 24274 1
+ 24273 8
= 24275 24276
all 24277
spec 23 24182 3161
spec 24278 24194 24279
spec 24272 127 24280
subst 24212 24214 24188 24269 24281
refl 24208
law 24283
subst 24211 24207 24188 24282 24284
+ 24204 1
+ 5 24270
= 24286 24287
spec 23 1 3161
spec 22 24195 24289
spec 24288 127 24290
subst 24206 24208 24189 24285 24291
= 24163 3472
= 24162 1
+ 14679 278
+ 51 24295
* 13 24296
+ 14745 614
+ 51 24298
* 10831 24299
= 24300 1
+ 24182 14910
+ 1 24302
+ 24303 24193
+ 24198 16937
+ 5 24305
+ 24306 24201
= 24307 1
+ 24302 24193
+ 1 24309
+ 24305 24201
+ 5 24311
= 24312 8
+ 24305 1
+ 24198 18821
= 24314 24315
spec 24278 14910 24279
spec 24316 24193 24317
refl 24310
law 24319
subst 24313 24309 24195 24318 24320
+ 24306 1
+ 5 24314
= 24322 24323
spec 22 24302 24289
spec 24324 24193 24325
subst 24308 24310 24196 24321 24326
* 1 24296
* 5 24296
+ 24328 24329
* 5 24299
* 17 24299
+ 24331 24332
= 24333 1
+ 24303 24329
+ 24306 24332
= 24336 24322
= 24332 1
* 5 51
* 5 24295
+ 24339 24340
* 17 24298
+ 14434 24342
= 24343 1
+ 5 24340
+ 17 24342
= 24346 25
+ 14745 1
* 17 24348
+ 24199 70
= 24349 24350
all 17951
spec 74 5 3161
spec 24352 14679 24353
spec 24351 278 24354
refl 24345
law 24356
subst 24347 24340 24192 24355 24357
+ 1 24342
= 24343 24359
spec 53 5 3161
refl 24341
law 24362
subst 24360 24339 5 24361 24363
subst 24344 24345 24193 24358 24364
* 17 246
+ 14434 70
= 24366 24367
spec 24352 51 24353
spec 24368 24295 24369
subst 24338 24341 24193 24365 24370
refl 24335
law 24372
subst 24337 24329 24193 24371 24373
+ 1 24332
= 24333 24375
= 24331 1
* 1 24295
+ 52 24378
* 5 24298
+ 24339 24380
= 24381 1
+ 1 24378
+ 5 24380
= 24384 8
* 5 24348
+ 24198 59
= 24386 24387
spec 74 1 3161
spec 73 14679 24389
spec 24388 278 24390
refl 24383
law 24392
subst 24385 24378 24302 24391 24393
+ 1 24380
= 24381 24395
spec 53 1 3161
refl 24379
law 24398
subst 24396 52 1 24397 24399
subst 24382 24383 24303 24394 24400
* 5 246
+ 24339 59
= 24402 24403
spec 73 51 24389
spec 24404 24295 24405
subst 24377 24379 24303 24401 24406
refl 24330
law 24408
subst 24376 24328 24303 24407 24409
subst 24334 24335 24304 24374 24410
* 10831 1
+ 59 70
= 24412 24413
spec 80 1 3161
spec 79 5 24415
spec 24414 24296 24416
subst 24301 24330 24304 24411 24417
subst 24301 24304 24196 24327 24418
* 13 21219
* 10831 21268
= 24421 24412
= 21268 1
+ 24295 51
+ 24298 51
= 24425 1
+ 51 278
+ 14679 24427
+ 14745 246
+ 51 24348
= 24429 24430
+ 17881 8
+ 17881 1
+ 5 24433
= 24432 24434
all 24435
spec 34 14679 3161
spec 24436 51 24437
spec 24431 278 24438
+ 278 51
+ 14679 24440
+ 614 51
+ 14745 24442
= 24443 24348
spec 17257 51 17258
refl 24441
law 24446
subst 24444 24440 24427 24445 24447
+ 24298 1
+ 14745 3311
= 24449 24450
+ 17881 5
+ 24452 1
= 24453 24432
all 24454
spec 23 14679 3161
spec 24455 278 24456
spec 24451 51 24457
subst 24426 24441 24428 24448 24458
subst 24426 24428 24296 24439 24459
s 24295
= 1 24425
+ 24295 0
s 24463
+ 24298 0
s 24465
= 24466 208
add0 24295
law 24468
refl 24464
law 24470
subst 24467 24463 24295 24469 24471
addS 24295 0
law 24473
subst 24426 24464 24461 24472 24474
refl 24424
law 24476
subst 24462 24424 24461 24475 24477
= 21268 208
= 21267 1
* 3514 278
* 24427 614
= 24482 1
+ 278 14679
spec 17257 14679 17258
+ 23848 14679
* 51 614
+ 24487 14745
+ 1 14745
= 24488 24489
spec 56 278 3161
refl 24486
law 24492
subst 24490 23848 278 24491 24493
* 24427 1
+ 55 1672
= 24495 24496
* 3519 1
+ 55 59
= 24498 24499
all 24500
spec 80 51 3161
spec 24501 142 24502
spec 24497 278 24503
subst 24483 24486 24484 24494 24504
subst 24483 24484 24295 24485 24505
= 21267 16824
= 665 1
spec 16929 51 16930
= 1 24440
= 24440 1
s 11938
+ 278 0
s 24513
= 24514 208
add0 142
law 24516
refl 24512
law 24518
subst 24515 11938 142 24517 24519
addS 142 0
law 24521
subst 24511 24512 663 24520 24522
refl 3371
law 24524
subst 24510 3371 663 24523 24525
subst 24508 3371 3514 24509 24526
refl 21218
law 24528
subst 24507 663 3514 24527 24529
subst 24480 24481 24295 24506 24530
refl 21219
law 24532
subst 24479 21218 24295 24531 24533
subst 24423 24461 24424 24478 24534
subst 24423 24424 24296 24460 24535
refl 24420
law 24537
subst 24422 21219 24296 24536 24538
= 24162 21273
refl 24158
law 24541
subst 24540 8 13 11004 24542
subst 24294 24420 24297 24539 24543
subst 24294 24297 24196 24419 24544
refl 24159
law 24546
subst 24293 24158 24196 24545 24547
subst 24191 24197 24189 24292 24548
subst 24190 24159 24189 24549 24547
+ 24186 24303
+ 16800 142
+ 24199 24552
+ 17 24553
+ 24554 24306
= 24555 1
+ 14910 24185
+ 24182 24557
+ 1 24558
+ 5 24559
+ 16937 24553
+ 24198 24561
+ 5 24562
+ 17 24563
= 24564 1
+ 5 24558
+ 1 24566
+ 17 24562
+ 5 24568
= 24569 8
= 24568 1
+ 5 24557
+ 24182 24572
+ 17 24561
+ 24198 24574
= 24575 24217
+ 17 18821
+ 16937 25
= 24577 24578
spec 11096 14910 11097
spec 24579 24185 24580
refl 24573
law 24582
subst 24576 24572 24187 24581 24583
+ 17 24217
+ 24198 25
= 24585 24586
spec 11096 24182 11097
spec 24587 24557 24588
subst 24571 24573 24188 24584 24589
refl 24567
law 24591
subst 24570 24566 24188 24590 24592
spec 32 24558 11098
subst 24565 24567 24189 24593 24594
+ 24185 24303
+ 5 24596
+ 24553 24306
+ 17 24598
= 24599 25
= 24598 1
+ 14910 24184
+ 24182 24602
+ 1 24603
+ 24183 24604
+ 16937 24552
+ 24198 24606
+ 5 24607
+ 24199 24608
= 24609 1
+ 24183 24603
+ 1 24611
+ 24199 24607
+ 5 24613
= 24614 8
= 24613 1
+ 24183 24602
+ 24182 24617
+ 24199 24606
+ 24198 24619
= 24620 24217
+ 24199 18821
+ 24199 1
+ 16937 24623
= 24622 24624
+ 24234 1
+ 5 24626
= 24237 24627
all 24628
spec 34 24183 3161
spec 24629 14910 24630
spec 24625 24184 24631
refl 24618
law 24633
subst 24621 24617 24557 24632 24634
+ 24199 24217
+ 24198 24623
= 24636 24637
spec 24629 24182 24630
spec 24638 24602 24639
subst 24616 24618 24558 24635 24640
refl 24612
law 24642
subst 24615 24611 24558 24641 24643
+ 24199 8
+ 5 24623
= 24645 24646
spec 24629 1 24630
spec 24647 24603 24648
subst 24610 24612 24559 24644 24649
+ 24184 24303
+ 24183 24651
+ 24552 24306
+ 24199 24653
= 24654 24623
= 24653 1
+ 24182 18819
+ 1 24657
+ 18864 24658
+ 16937 142
+ 24198 24660
+ 5 24661
+ 16800 24662
= 24663 1
+ 18864 24657
+ 1 24665
+ 16800 24661
+ 5 24667
= 24668 8
= 24667 1
+ 18864 18819
+ 24182 24671
+ 16800 24660
+ 24198 24673
= 24674 24217
+ 16800 18821
+ 16937 18869
= 24676 24677
+ 14334 8
+ 14334 1
+ 5 24680
= 24679 24681
all 24682
spec 34 18864 3161
spec 24683 14910 24684
spec 24678 127 24685
refl 24672
law 24687
subst 24675 24671 24602 24686 24688
+ 16800 24217
+ 24198 18869
= 24690 24691
spec 24683 24182 24684
spec 24692 18819 24693
subst 24670 24672 24603 24689 24694
refl 24666
law 24696
subst 24669 24665 24603 24695 24697
+ 16800 8
+ 5 18869
= 24699 24700
spec 24683 1 24684
spec 24701 24657 24702
subst 24664 24666 24604 24698 24703
+ 127 24303
+ 18864 24705
+ 142 24306
+ 16800 24707
= 24708 18869
= 24707 1
+ 127 24302
+ 1 24711
+ 142 24305
+ 5 24713
= 24714 8
= 24713 1
+ 24182 18827
+ 24198 18829
= 24718 24217
refl 24717
law 24720
subst 24719 18827 18819 18832 24721
+ 142 24217
+ 24198 143
= 24723 24724
spec 3486 24182 3487
spec 24725 14910 24726
subst 24716 24717 24657 24722 24727
refl 24712
law 24729
subst 24715 24711 24657 24728 24730
spec 10851 24302 10891
subst 24710 24712 24658 24731 24732
refl 24706
law 24734
subst 24709 24705 24658 24733 24735
+ 24552 1
+ 16800 143
= 24737 24738
+ 14334 5
+ 24740 1
= 24741 24679
all 24742
spec 23 18864 3161
spec 24743 127 24744
spec 24739 24303 24745
subst 24656 24706 24659 24736 24746
subst 24656 24659 24604 24704 24747
refl 24652
law 24749
subst 24655 24651 24604 24748 24750
+ 24553 1
+ 24199 24737
= 24752 24753
spec 24239 24184 24240
spec 24754 24303 24755
subst 24601 24652 24605 24751 24756
subst 24601 24605 24559 24650 24757
refl 24597
law 24759
subst 24600 24596 24559 24758 24760
+ 24554 1
+ 17 24752
= 24762 24763
spec 11170 24185 11171
spec 24764 24303 24765
subst 24556 24597 24560 24761 24766
subst 24556 24560 24189 24595 24767
+ 24186 23030
+ 24554 24174
= 24770 24762
= 24174 1
* 24296 1
* 24299 5
= 24774 1
* 24295 1
+ 55 24776
* 24298 5
+ 252 24778
= 24779 1
+ 1 24776
+ 5 24778
= 24782 8
= 24778 1
+ 14963 1672
* 14745 5
+ 24786 1789
= 24787 1
+ 24182 1672
+ 24198 1789
= 24790 24217
refl 24789
law 24792
subst 24791 1672 14910 18844 24793
= 24787 19383
= 24786 1
* 142 14910
* 278 16937
= 24798 1
* 14936 278
* 18864 1
* 5 1672
= 24801 24802
spec 85 142 15033
spec 24803 278 24804
* 1697 278
* 1669 614
= 24807 16824
spec 14911 1 14912
refl 24806
law 24810
subst 24808 1697 14936 24809 24811
= 1 24807
spec 15136 1 15137
spec 14948 278 24814
subst 24813 24806 24797 24815 24811
subst 24799 24806 24800 24812 24816
subst 24799 24800 24182 24805 24817
* 278 1789
= 24819 1672
refl 14964
law 24821
subst 24820 1672 14910 18844 24822
* 14745 1
* 278 1792
= 24824 24825
spec 15136 278 15137
spec 24826 1 24827
subst 24796 14964 24797 24823 24828
subst 24796 24797 24182 24818 24829
refl 24785
law 24831
subst 24795 14963 24182 24830 24832
subst 24788 24789 24302 24794 24833
* 24298 1
+ 24824 1792
= 24835 24836
* 24452 1
* 17881 1
+ 24839 59
= 24838 24840
all 24841
spec 80 14679 3161
spec 24842 278 24843
spec 24837 1 24844
subst 24784 24785 24302 24834 24845
refl 24781
law 24847
subst 24783 24776 24302 24846 24848
+ 1 24778
= 24779 24850
spec 56 1 3161
refl 24777
law 24853
subst 24851 55 1 24852 24854
subst 24780 24781 24303 24849 24855
* 24299 1
+ 55 24835
= 24857 24858
spec 24501 24295 24502
spec 24859 1 24860
subst 24775 24777 24303 24856 24861
= 24174 64
subst 24863 21219 24296 24536 24177
subst 24772 24773 24303 24862 24864
refl 24769
law 24866
subst 24771 23030 24303 24865 24867
+ 1 24174
= 24180 24869
= 24171 1
= 24171 3472
= 24170 1
= 24170 70
refl 24165
law 24875
subst 24874 21219 24296 24536 24876
subst 24873 24329 24193 24371 24877
refl 24166
law 24879
subst 24872 24165 24193 24878 24880
subst 24871 24220 24186 24251 24881
+ 24166 23030
refl 24883
law 24884
subst 24870 24166 24186 24882 24885
subst 24181 24769 24551 24868 24886
subst 24181 24551 24189 24768 24887
subst 24181 24189 24159 24550 24888
subst 24173 23030 17 24179 24889
subst 24164 24166 614 24169 24890
mp 24160 24161 24891
intro 24892
mp 24157 3161 24893
intro 24894
gen 24895
mp 24152 3161 24896
intro 24897
dne 24898
mp 24149 3161 24899
intro 24900
gen 24901
mp 283 24145 24902
intro 24903
dne 24904
mp 581 24139 24905
intro 24906
intro 24907
intro 24908
gen 24909
gen 24910
gen 24911
gen 24912
gen 24913
mp 591 24132 24914
intro 24915
* 768 2001
+ 127 24917
= 24918 1
* 1 14636
* 127 127
* 17 24921
* 1 24922
+ 17 2142
+ 5 24924
+ 24923 24925
+ 15016 24926
+ 24920 24927
+ 64 24928
* 5 2001
+ 24930 127
* 24931 663
+ 24932 17
= 1 24933
= 24933 1
+ 24923 24924
+ 15016 24936
+ 24920 24937
+ 64 24938
+ 24939 5
* 5 2137
* 142 142
* 127 24942
* 5 24943
+ 127 1791
+ 24944 24945
+ 14915 24946
+ 24941 24947
+ 14388 24948
+ 24949 17
= 24950 1
+ 24938 5
+ 64 24952
+ 24948 17
+ 14388 24954
+ 14388 1
= 24955 24956
= 24954 1
+ 24937 5
+ 24920 24959
+ 24947 17
+ 24941 24961
+ 24941 1
= 24962 24963
= 24961 1
+ 24936 5
+ 15016 24966
+ 24946 17
+ 14915 24968
+ 14915 1
= 24969 24970
= 24968 1
+ 24924 5
+ 24923 24973
+ 24945 17
+ 24944 24975
+ 24944 1
= 24976 24977
= 24975 1
+ 5 2142
+ 17 24980
spec 10848 2142 10854
+ 2142 5
+ 17 24983
+ 1791 17
+ 127 24985
= 24986 128
spec 17965 5 17966
refl 24984
law 24989
subst 24987 24983 24980 24988 24990
+ 24945 1
+ 127 17858
= 24992 24993
spec 10993 2142 10994
spec 24994 5 24995
subst 24979 24984 24981 24991 24996
subst 24979 24981 24925 24982 24997
refl 24974
law 24999
subst 24978 24973 24925 24998 25000
+ 24946 1
+ 24944 24992
= 25002 25003
* 278 278
* 142 25005
* 17 25006
+ 25007 5
+ 25008 1
+ 25007 8
= 25009 25010
all 25011
spec 23 24923 3161
spec 25012 24924 25013
spec 25004 5 25014
subst 24972 24974 24926 25001 25015
refl 24967
law 25017
subst 24971 24966 24926 25016 25018
+ 24947 1
+ 14915 25002
= 25020 25021
* 17 14679
+ 25023 5
+ 25024 1
+ 25023 8
= 25025 25026
all 25027
spec 23 15016 3161
spec 25028 24936 25029
spec 25022 5 25030
subst 24965 24967 24927 25019 25031
refl 24960
law 25033
subst 24964 24959 24927 25032 25034
+ 24948 1
+ 24941 25020
= 25036 25037
* 17 1788
+ 25039 5
+ 25040 1
+ 25039 8
= 25041 25042
all 25043
spec 23 24920 3161
spec 25044 24937 25045
spec 25038 5 25046
subst 24958 24960 24928 25035 25047
refl 24953
law 25049
subst 24957 24952 24928 25048 25050
+ 24949 1
+ 14388 25036
= 25052 25053
+ 24983 1
+ 2142 8
= 25055 25056
all 25057
spec 23 64 3161
spec 25058 24938 25059
spec 25054 5 25060
subst 24951 24953 24929 25051 25061
= 24933 42
= 24932 1
+ 15016 17
+ 64 25065
* 25066 3460
+ 14915 127
+ 14388 25068
* 25069 3514
= 25070 1
+ 64 24920
+ 25072 24937
+ 14388 24941
+ 25074 1
+ 14388 24963
= 25075 25076
spec 25058 24920 25059
spec 25077 24937 25078
* 64 3460
* 25065 3460
+ 25080 25081
* 14388 3514
* 25068 3514
+ 25083 25084
= 25085 1
+ 25072 25081
+ 25074 25084
= 25088 25075
= 25084 1
+ 15016 24923
+ 25091 24924
+ 14915 24944
+ 25093 1
+ 14915 24977
= 25094 25095
spec 25028 24923 25029
spec 25096 24924 25097
* 15016 3460
* 17 3460
+ 25099 25100
* 14915 3514
* 127 3514
+ 25102 25103
= 25104 1
+ 25091 25100
+ 25093 25103
= 25107 25094
= 25103 1
+ 14434 2142
* 127 51
+ 25111 1791
= 25112 17944
refl 25110
law 25114
subst 25113 14434 17 14435 25115
* 127 246
+ 25111 357
= 25117 25118
spec 17955 51 17956
spec 25119 127 25120
subst 25109 25110 24924 25116 25121
refl 25106
law 25123
subst 25108 25100 24924 25122 25124
+ 1 25103
= 25104 25126
= 25102 1
* 15016 51
* 15016 127
+ 25129 25130
* 14915 51
* 14915 142
+ 25132 25133
= 25134 1
+ 15016 25130
+ 14915 25133
= 25137 24970
= 25133 1
* 2142 127
* 1 25140
* 1791 142
* 5 25142
= 25143 59
spec 15085 127 15086
refl 25141
law 25146
subst 25144 25140 24922 25145 25147
* 14915 1
* 5 15083
= 25149 25150
spec 85 2142 15033
spec 25151 127 25152
subst 25139 25141 24923 25148 25153
refl 25136
law 25155
subst 25138 25130 24923 25154 25156
+ 1 25133
= 25134 25158
spec 53 15016 3161
refl 25131
law 25161
subst 25159 25129 15016 25160 25162
subst 25135 25136 25091 25157 25163
* 14915 246
+ 25132 25149
= 25165 25166
* 25023 8
* 25023 5
* 25023 1
+ 25169 25170
= 25168 25171
all 25172
spec 74 15016 3161
spec 25173 51 25174
spec 25167 127 25175
subst 25128 25131 25091 25164 25176
refl 25101
law 25178
subst 25127 25099 25091 25177 25179
subst 25105 25106 25092 25125 25180
* 25068 1
+ 25149 357
= 25182 25183
* 25024 1
+ 25170 59
= 25185 25186
all 25187
spec 80 15016 3161
spec 25188 17 25189
spec 25184 3460 25190
subst 25090 25101 25092 25181 25191
subst 25090 25092 24937 25098 25192
refl 25087
law 25194
subst 25089 25081 24937 25193 25195
+ 1 25084
= 25085 25197
= 25083 1
* 64 51
* 64 127
+ 25200 25201
* 14388 51
* 14388 142
+ 25203 25204
= 25205 1
+ 64 25201
+ 14388 25204
= 25208 24956
* 14388 1
* 5 70
= 25210 25211
spec 85 5 15033
spec 25212 127 25213
refl 25207
law 25215
subst 25209 25201 24920 25214 25216
+ 1 25204
= 25205 25218
spec 53 64 3161
refl 25202
law 25221
subst 25219 25200 64 25220 25222
subst 25206 25207 25072 25217 25223
* 14388 246
+ 25203 25210
= 25225 25226
* 2142 8
* 2142 5
+ 25229 15055
= 25228 25230
all 25231
spec 74 64 3161
spec 25232 51 25233
spec 25227 127 25234
subst 25199 25202 25072 25224 25235
refl 25082
law 25237
subst 25198 25080 25072 25236 25238
subst 25086 25087 25073 25196 25239
* 25069 1
+ 25210 25182
= 25241 25242
* 24983 1
+ 15055 59
= 25244 25245
all 25246
spec 80 64 3161
spec 25247 25065 25248
spec 25243 3460 25249
subst 25071 25082 25073 25240 25250
subst 25071 25073 24939 25079 25251
* 25066 271
* 25069 663
= 25254 25241
= 663 1
= 1 3371
= 3371 1
s 11951
= 24512 208
refl 25259
law 25261
subst 25260 11951 127 11955 25262
addS 127 0
law 25264
subst 25258 25259 271 25263 25265
refl 3468
law 25267
subst 25257 3468 271 25266 25268
subst 25256 3468 3460 3475 25269
refl 25253
law 25271
subst 25255 271 3460 25270 25272
* 1 663
= 24932 25274
= 24931 1
+ 64 15016
+ 25277 17
+ 14388 14915
+ 25279 1
+ 14388 24970
= 25280 25281
spec 25058 15016 25059
spec 25282 17 25283
= 24931 17187
= 24930 1
* 1 24980
* 5 25
+ 14388 59
= 25288 25289
spec 73 5 24389
spec 25290 2142 25291
= 24930 59
= 2001 1
= 2001 42
refl 560
law 25296
subst 25295 466 2142 15025 25297
subst 25294 24983 24980 24988 25298
refl 563
law 25300
subst 25293 560 24980 25299 25301
subst 25286 25287 25277 25292 25302
refl 564
law 25304
subst 25285 563 25277 25303 25305
subst 25276 25278 25066 25284 25306
refl 565
law 25308
subst 25275 564 25066 25307 25309
subst 25064 25253 25067 25273 25310
subst 25064 25067 24939 25252 25311
refl 566
law 25313
subst 25063 565 24939 25312 25314
subst 24935 24940 24929 25062 25315
subst 24934 566 24929 25316 25314
+ 24923 24980
+ 15016 25318
+ 24920 25319
+ 64 25320
+ 17 25321
+ 17 1791
+ 24944 25323
+ 14915 25324
+ 24941 25325
+ 14388 25326
+ 127 25327
= 25328 1
+ 17 25320
+ 64 25330
+ 127 25326
+ 14388 25332
= 25333 24956
= 25332 1
+ 17 25319
+ 24920 25336
+ 127 25325
+ 24941 25338
= 25339 24963
= 25338 1
+ 17 25318
+ 15016 25342
+ 127 25324
+ 14915 25344
= 25345 24970
= 25344 1
+ 24923 24981
+ 127 25323
+ 24944 25349
= 25350 24977
refl 25348
law 25352
subst 25351 24981 24925 24982 25353
+ 127 24977
+ 24944 128
= 25355 25356
spec 10852 24923 10853
spec 25357 24980 25358
subst 25347 25348 24926 25354 25359
refl 25343
law 25361
subst 25346 25342 24926 25360 25362
+ 127 24970
+ 14915 128
= 25364 25365
spec 10852 15016 10853
spec 25366 25318 25367
subst 25341 25343 24927 25363 25368
refl 25337
law 25370
subst 25340 25336 24927 25369 25371
+ 127 24963
+ 24941 128
= 25373 25374
spec 10852 24920 10853
spec 25375 25319 25376
subst 25335 25337 24928 25372 25377
refl 25331
law 25379
subst 25334 25330 24928 25378 25380
+ 127 24956
+ 14388 128
= 25382 25383
spec 10852 64 10853
spec 25384 25320 25385
subst 25329 25331 24929 25381 25386
= 24918 128
= 24917 1
+ 1 14525
+ 51 25390
* 25391 24980
+ 5 14637
+ 51 25393
* 25394 25323
= 25395 1
+ 24920 25091
+ 64 25397
+ 24980 25398
+ 24941 25093
+ 14388 25400
+ 25323 25401
= 25402 1
+ 24923 2142
+ 15016 25404
+ 24920 25405
+ 64 25406
+ 5 25407
+ 24944 1791
+ 14915 25409
+ 24941 25410
+ 14388 25411
+ 17 25412
= 25413 1
+ 5 25406
+ 64 25415
+ 17 25411
+ 14388 25417
= 25418 24956
= 25417 1
+ 5 25405
+ 24920 25421
+ 17 25410
+ 24941 25423
= 25424 24963
= 25423 1
+ 5 25404
+ 15016 25427
+ 17 25409
+ 14915 25429
= 25430 24970
+ 17 24977
+ 24944 25
= 25432 25433
spec 11096 24923 11097
spec 25434 2142 25435
refl 25428
law 25437
subst 25431 25427 25318 25436 25438
+ 17 24970
+ 14915 25
= 25440 25441
spec 11096 15016 11097
spec 25442 25404 25443
subst 25426 25428 25319 25439 25444
refl 25422
law 25446
subst 25425 25421 25319 25445 25447
+ 17 24963
+ 24941 25
= 25449 25450
spec 11096 24920 11097
spec 25451 25405 25452
subst 25420 25422 25320 25448 25453
refl 25416
law 25455
subst 25419 25415 25320 25454 25456
+ 17 24956
+ 14388 25
= 25458 25459
spec 11096 64 11097
spec 25460 25406 25461
subst 25414 25416 25321 25457 25462
+ 2142 25398
+ 5 25464
+ 1791 25401
+ 17 25466
= 25467 25
= 25466 1
+ 2142 25397
+ 64 25470
+ 1791 25400
+ 14388 25472
= 25473 24956
= 25472 1
+ 2142 25091
+ 24920 25476
+ 1791 25093
+ 24941 25478
= 25479 24963
= 25478 1
+ 2142 24923
+ 15016 25482
+ 1791 24944
+ 14915 25484
= 25485 24970
spec 17965 24923 17966
refl 25483
law 25488
subst 25486 25482 25404 25487 25489
+ 1791 24970
+ 14915 17858
= 25491 25492
+ 14679 8
+ 5 17879
= 25494 25495
all 25496
spec 34 2142 3161
spec 25497 15016 25498
spec 25493 24923 25499
subst 25481 25483 25405 25490 25500
refl 25477
law 25502
subst 25480 25476 25405 25501 25503
+ 1791 24963
+ 24941 17858
= 25505 25506
spec 25497 24920 25498
spec 25507 25091 25508
subst 25475 25477 25406 25504 25509
refl 25471
law 25511
subst 25474 25470 25406 25510 25512
+ 1791 24956
+ 14388 17858
= 25514 25515
spec 25497 64 25498
spec 25516 25397 25517
subst 25469 25471 25407 25513 25518
refl 25465
law 25520
subst 25468 25464 25407 25519 25521
+ 25323 1
+ 17 17858
= 25523 25524
spec 11170 2142 11171
spec 25525 25398 25526
subst 25403 25465 25408 25522 25527
subst 25403 25408 25321 25463 25528
* 51 24980
* 25390 24980
+ 25530 25531
* 51 25323
* 25393 25323
+ 25533 25534
= 25535 1
+ 24980 25531
+ 25323 25534
= 25538 25523
= 25534 1
+ 24920 24923
+ 25277 25541
+ 24941 24944
+ 25279 25543
= 25544 1
+ 15016 25541
+ 64 25546
+ 14915 25543
+ 14388 25548
= 25549 24956
+ 14915 24963
+ 24941 24970
= 25551 25552
+ 25023 1
+ 5 25554
= 25026 25555
all 25556
spec 34 15016 3161
spec 25557 24920 25558
spec 25553 24923 25559
refl 25547
law 25561
subst 25550 25546 25397 25560 25562
spec 25282 25541 25283
subst 25545 25547 25398 25563 25564
* 14525 24980
+ 25287 25566
* 5 25323
* 14637 25323
+ 25568 25569
= 25570 1
+ 25277 25566
+ 25279 25569
= 25573 25280
= 25569 1
* 14525 5
* 14525 2142
+ 25576 25577
* 14637 17
* 14637 1791
+ 25579 25580
= 25581 1
+ 24920 25577
+ 24941 25580
= 25584 24963
= 25580 1
* 127 2142
* 1 25587
* 142 1791
* 5 25589
= 25590 59
= 25589 1
* 466 127
* 2000 142
= 25594 14936
refl 25593
law 25596
subst 25595 466 2142 15025 25597
= 1 25594
* 142 357
= 15003 25600
spec 14949 17 14950
spec 25601 127 25602
subst 25599 25593 25587 25603 25597
subst 25592 25593 25140 25598 25604
subst 25592 25140 24922 25145 25605
refl 25588
law 25607
subst 25591 25587 24922 25606 25608
spec 15032 2142 15034
subst 25586 25588 24923 25609 25610
refl 25583
law 25612
subst 25585 25577 24923 25611 25613
+ 1 25580
= 25581 25615
= 25579 1
* 1 163
* 5 161
= 25619 59
refl 25618
law 25621
subst 25620 163 14636 14939 25622
spec 15032 5 15034
subst 25617 25618 24920 25623 25624
refl 25578
law 25626
subst 25616 25576 24920 25625 25627
subst 25582 25583 25541 25614 25628
* 14637 25
+ 25579 15030
= 25630 25631
* 2132 8
* 2132 5
* 2132 1
+ 25634 25635
= 25633 25636
all 25637
spec 74 14525 3161
spec 25638 5 25639
spec 25632 2142 25640
subst 25575 25578 25541 25629 25641
refl 25572
law 25643
subst 25574 25566 25541 25642 25644
+ 1 25569
= 25570 25646
refl 25567
law 25648
subst 25647 25287 25277 25292 25649
subst 25571 25572 25542 25645 25650
* 25393 1
+ 59 15030
= 25652 25653
spec 79 14525 24415
spec 25654 24980 25655
subst 25540 25567 25542 25651 25656
subst 25540 25542 25398 25565 25657
refl 25537
law 25659
subst 25539 25531 25398 25658 25660
+ 1 25534
= 25535 25662
= 25533 1
* 51 2142
+ 252 25665
* 51 1791
+ 20546 25667
= 25668 1
+ 5 25665
+ 17 25667
= 25671 25
spec 56 2142 3161
refl 25670
law 25674
subst 25672 25665 2142 25673 25675
+ 1 25667
= 25668 25677
spec 56 5 3161
refl 25666
law 25680
subst 25678 252 5 25679 25681
subst 25669 25670 24980 25676 25682
* 51 25
+ 20546 55
= 25684 25685
* 51 8
+ 252 55
= 25687 25688
all 25689
spec 74 51 3161
spec 25690 5 25691
spec 25686 2142 25692
subst 25664 25666 24980 25683 25693
refl 25532
law 25695
subst 25663 25530 24980 25694 25696
subst 25536 25537 25399 25661 25697
* 25394 1
+ 55 25652
= 25699 25700
spec 24501 25390 24502
spec 25701 24980 25702
subst 25396 25532 25399 25698 25703
subst 25396 25399 25321 25529 25704
* 25391 560
* 25394 2001
= 25707 25699
refl 25706
law 25709
subst 25708 560 24980 25299 25710
* 1 2001
= 24917 25712
= 768 1
+ 25390 51
+ 25393 51
= 25716 1
+ 51 14525
+ 1 25718
+ 5 246
= 25720 3521
spec 34 1 3161
spec 33 51 25722
spec 25721 14525 25723
+ 14525 51
+ 1 25725
+ 14637 51
+ 5 25727
= 25728 8
+ 14637 1
+ 1 14637
= 25730 25731
spec 15 14525 3161
spec 25732 51 25733
refl 25726
law 25735
subst 25729 25725 25718 25734 25736
+ 25393 1
+ 5 25730
= 25738 25739
spec 22 14525 24289
spec 25740 51 25741
subst 25717 25726 25719 25737 25742
subst 25717 25719 25391 25724 25743
s 25390
= 1 25716
+ 25390 0
s 25747
+ 25393 0
s 25749
= 25750 208
add0 25390
law 25752
refl 25748
law 25754
subst 25751 25747 25390 25753 25755
addS 25390 0
law 25757
subst 25717 25748 25745 25756 25758
refl 25715
law 25760
subst 25746 25715 25745 25759 25761
= 768 208
= 670 1
* 3460 1
* 3514 5
= 25766 1
+ 55 357
+ 252 1695
= 25769 1
+ 1 357
+ 5 1695
= 25772 8
refl 25771
law 25774
subst 25773 357 14525 15039 25775
+ 1 1695
= 25769 25777
refl 25768
law 25779
subst 25778 55 1 24852 25780
subst 25770 25771 25390 25776 25781
* 3514 1
+ 55 1697
= 25783 25784
spec 24501 127 24502
spec 25785 1 25786
subst 25767 25768 25390 25782 25787
= 670 64
refl 406
law 25790
subst 25789 271 3460 25270 25791
subst 25764 25765 25390 25788 25792
refl 559
law 25794
subst 25763 406 25390 25793 25795
subst 25714 25745 25715 25762 25796
subst 25714 25715 25391 25744 25797
refl 561
law 25799
subst 25713 559 25391 25798 25800
subst 25389 25706 25392 25711 25801
subst 25389 25392 25321 25705 25802
refl 562
law 25804
subst 25388 561 25321 25803 25805
subst 24919 25322 24929 25387 25806
subst 24919 24929 566 25317 25807
gen 25808
gen 25809
gen 25810
gen 25811
mp 571 24916 25812
intro 25813
imp 540 23740
all 25815
imp 25816 89
all 25817
imp 25818 89
imp 219 25819
all 25820
spec 25820 1 3161
spec 107 1 3161
mp 107 25822 25823
intro 25824
imp 405 23740
all 25826
imp 25827 89
all 25828
imp 25829 89
imp 496 25830
imp 25820 25831
all 25832
imp 270 549
all 25834
imp 25835 89
all 25836
imp 25837 89
imp 112 25838
ind 25820
s 16131
* 25841 1
* 421 0
s 25843
= 25842 25844
imp 25845 89
all 25846
imp 25847 89
imp 270 25848
all 25849
spec 25836 0 3161
spec 196 1 3161
imp 112 201
imp 5496 25853
spec 13079 0 13080
spec 25854 1 25855
mp 270 25856 3161
mp 112 25857 16330
mp 195 25852 25858
intro 25859
dne 25860
intro 25861
gen 25862
mp 25850 25851 25863
intro 25864
intro 25865
mp 25839 25840 25866
spec 22993 5 22994
mp 117 25868 22996
mp 496 25869 3161
mp 219 3161 25870
* 21268 17
s 25872
= 23750 25873
imp 25874 89
all 25875
imp 25876 89
imp 2496 25877
all 25878
imp 25879 89
all 25880
imp 25881 89
* 501 5
= 25883 23931
imp 25884 89
all 25885
imp 25886 89
imp 25887 89
all 25888
* 616 5
= 25890 23942
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
all 25895
imp 25896 89
imp 1968 25897
imp 18486 25898
imp 22484 25899
imp 1482 25900
imp 16126 12594
imp 348 25902
all 25903
* 787 5
s 23967
= 25905 25906
imp 25907 89
all 25908
imp 25909 89
imp 25910 89
all 25911
imp 25912 89
imp 496 25913
imp 15268 25914
imp 25904 25915
imp 2649 25916
all 25917
imp 481 1444
imp 348 25919
all 25920
* 21395 5
* 22664 1
s 25923
= 25922 25924
imp 25925 89
all 25926
imp 25927 89
imp 25928 89
all 25929
imp 25930 89
imp 496 25931
imp 492 25932
imp 25921 25933
imp 2636 25934
all 25935
all 25936
spec 517 127 3161
spec 25937 17 25938
spec 25918 17 25939
spec 25901 5 25940
mp 477 25941 3161
mp 488 25942 3161
mp 15170 25943 18521
mp 1767 25944 3161
* 24072 17
s 25946
= 24100 25947
imp 25948 89
all 25949
imp 25950 89
imp 1170 25951
all 25952
imp 25953 89
all 25954
imp 25955 89
* 22750 1
* 22781 17
s 25958
= 25957 25959
imp 25960 89
all 25961
imp 25962 89
imp 900 25963
all 25964
imp 25965 89
all 25966
imp 25967 89
* 142 25947
+ 25969 17
* 24072 25970
s 25971
= 24100 25972
imp 25973 89
all 25974
imp 25975 89
imp 1170 25976
all 25977
* 17 23931
+ 25979 1
spec 25966 25980 3161
* 21395 1
= 25982 5
imp 25983 89
all 25984
imp 25985 89
s 24174
* 23798 25987
* 127 25987
+ 25989 5
* 21268 25990
s 25991
= 1 25972
* 24072 1
s 25994
* 142 25995
+ 25996 1
* 24072 25997
s 25998
* 24074 25995
= 25999 26000
* 22781 1
s 26002
* 5 26003
+ 26004 1
* 22781 26005
s 26006
* 22781 5
s 26008
* 26009 26003
= 26007 26010
all 26011
spec 528 21268 3161
spec 26012 127 26013
spec 26001 5 26014
refl 25992
law 26016
subst 25993 25992 25988 26015 26017
imp 2235 89
* 24074 25947
= 24100 26020
imp 26021 89
all 26022
imp 26023 89
* 22781 278
s 26025
= 25982 26026
imp 26027 89
all 26028
imp 26029 89
* 26026 5
= 25982 26031
imp 26032 89
all 26033
imp 26034 89
imp 26030 26035
= 24025 17
imp 26037 89
all 26038
imp 26039 89
= 24025 69
imp 26041 89
all 26042
imp 26043 89
imp 26040 26044
all 26045
* 208 614
s 26047
spec 368 26048 3161
spec 26046 23798 26049
spec 26036 25987 26050
= 25957 26026
imp 26052 89
all 26053
imp 26054 89
imp 837 26055
spec 26056 1 3161
spec 224 142 13176
spec 370 142 13178
mp 1170 26059 3161
mp 17771 26058 26060
mp 26019 26061 3161
mp 924 26057 26062
mp 24104 26051 26063
mp 26024 3161 26064
intro 26065
* 22781 127
s 26067
* 26026 26068
= 25957 26069
imp 26070 89
all 26071
imp 26072 89
subst 2219 1 142 3161 3456
* 896 792
s 26075
* 26076 1
= 26077 5
imp 26078 89
all 26079
imp 26080 89
* 25987 23798
= 1 26020
* 24074 1
* 1 24074
= 26084 26085
spec 66 23798 3161
spec 26086 25987 26087
refl 25988
law 26089
subst 26083 25988 26082 26088 26090
* 665 621
s 26092
* 26093 1
= 26094 25947
imp 26095 89
all 26096
imp 26097 89
= 26077 26068
imp 26099 89
all 26100
imp 26101 89
* 26068 5
= 26077 26103
imp 26104 89
all 26105
imp 26106 89
imp 26102 26107
* 2637 976
s 26109
* 26110 1
= 26111 17
imp 26112 89
all 26113
imp 26114 89
= 26111 69
imp 26116 89
all 26117
imp 26118 89
imp 26115 26119
all 26120
* 663 614
s 26122
spec 368 26123 3161
spec 26121 25987 26124
spec 26108 23798 26125
* 26123 17
= 26127 25987
spec 26096 17 3161
mp 26128 26129 3161
intro 26130
mp 26098 26126 26131
subst 26081 26082 25988 26091 26132
subst 26073 142 1 26074 26133
mp 26024 3161 26134
intro 26135
mp 26019 26066 26136
intro 26137
dne 26138
subst 25986 25988 25992 26018 26139
intro 26140
gen 26141
mp 25978 25981 26142
intro 26143
mp 25968 3161 26144
intro 26145
gen 26146
mp 25886 3161 26147
intro 26148
dne 26149
mp 25956 3161 26150
intro 26151
gen 26152
mp 25889 25945 26153
intro 26154
dne 26155
mp 25882 3161 26156
intro 26157
gen 26158
mp 25818 25871 26159
intro 26160
dne 26161
intro 26162
intro 26163
gen 26164
mp 25833 25867 26165
mp 25821 25825 26166
intro 26167
intro 26168
gen 26169
gen 26170
mp 558 25814 26171
intro 26172
s 163
* 17 26174
+ 26175 5
* 127 26176
s 26177
= 26178 1
* 5 994
* 1 26180
+ 13708 14388
+ 26181 26182
+ 51 26183
s 466
* 26185 26174
= 1 26186
= 26186 1
+ 51 14388
+ 51 13708
* 26189 26190
+ 51 2142
+ 51 14636
* 26192 26193
= 26194 1
+ 26181 14388
+ 26190 26196
* 5 24922
+ 26198 2142
+ 26193 26199
= 26200 1
+ 13708 26196
+ 51 26202
+ 14636 26199
+ 51 26204
= 26205 246
+ 26198 1
+ 14636 26207
+ 14636 1
+ 26198 26209
= 26208 26210
+ 2137 8
+ 2137 1
+ 5 26213
= 26212 26214
all 26215
spec 34 13708 3161
spec 26216 26181 26217
spec 26211 14388 26218
refl 26203
law 26220
subst 26206 26202 26183 26219 26221
+ 26193 1
+ 51 26209
= 26223 26224
spec 3523 13708 3524
spec 26225 26196 26226
subst 26201 26203 26184 26222 26227
* 51 26190
* 14388 26190
+ 26229 26230
* 51 26193
* 2142 26193
+ 26232 26233
= 26234 1
+ 26190 26230
+ 26193 26233
= 26237 26223
= 26233 1
+ 14388 26181
+ 2142 1
+ 1 2142
= 26241 26242
spec 15 14388 3161
spec 26243 26181 26244
* 14388 13708
+ 25203 26246
* 2142 51
* 2142 14636
+ 26248 26249
= 26250 1
+ 14388 26246
+ 2142 26249
= 26253 26241
= 26249 1
* 1 994
* 5 26256
* 5 24921
* 17 26258
= 26259 1
* 64 994
spec 25212 994 25213
* 59 994
* 69 24921
* 1 24921
= 26264 26265
refl 26263
law 26267
subst 26266 59 64 13711 26268
= 1 26264
spec 14930 1 14931
spec 84 994 26271
subst 26270 26263 26257 26272 26268
subst 26260 26263 26261 26269 26273
subst 26260 26261 26181 26262 26274
* 17 13708
* 5 26276
* 127 14636
* 17 26278
= 26279 70
= 26278 1
* 13708 17
spec 15062 17 15063
* 70 17
* 163 127
= 26285 14525
refl 26284
law 26287
subst 26286 70 13708 14528 26288
= 1 26285
spec 14929 17 15073
subst 26290 26284 26276 26291 26288
subst 26281 26284 26282 26289 26292
subst 26281 26282 26256 26283 26293
refl 26277
law 26295
subst 26280 26276 26256 26294 26296
spec 16943 13708 16944
subst 26255 26277 26257 26297 26298
subst 26255 26257 26181 26275 26299
refl 26252
law 26301
subst 26254 26246 26181 26300 26302
+ 1 26249
= 26250 26304
spec 53 14388 3161
refl 26247
law 26307
subst 26305 25203 14388 26306 26308
subst 26251 26252 26240 26303 26309
* 2142 246
+ 26248 15055
= 26311 26312
* 1791 8
+ 14917 15083
= 26314 26315
all 26316
spec 74 14388 3161
spec 26317 51 26318
spec 26313 13708 26319
subst 26239 26247 26240 26310 26320
subst 26239 26240 26196 26245 26321
refl 26236
law 26323
subst 26238 26230 26196 26322 26324
+ 1 26233
= 26234 26326
= 26232 1
* 51 51
* 51 13708
+ 26329 26330
* 51 14636
+ 26329 26332
= 26333 1
+ 51 26330
+ 51 26332
= 26336 246
spec 56 13708 3161
refl 26335
law 26339
subst 26337 26330 13708 26338 26340
+ 1 26332
= 26333 26342
spec 56 51 3161
refl 26331
law 26345
subst 26343 26329 51 26344 26346
subst 26334 26335 26190 26341 26347
* 51 246
+ 26329 55
= 26349 26350
spec 25690 51 25691
spec 26351 13708 26352
subst 26328 26331 26190 26348 26353
refl 26231
law 26355
subst 26327 26229 26190 26354 26356
subst 26235 26236 26197 26325 26357
* 26192 1
+ 55 15055
= 26359 26360
spec 24501 14388 24502
spec 26361 26190 26362
subst 26195 26231 26197 26358 26363
subst 26195 26197 26184 26228 26364
* 26189 519
* 26192 26174
= 26367 26359
= 26174 1
+ 13708 51
+ 1 14636
= 26209 26371
spec 15 13708 3161
spec 26372 51 26373
s 13708
+ 14636 51
= 1 26376
= 26376 1
+ 13708 0
s 26379
+ 14636 0
s 26381
= 26382 208
add0 13708
law 26384
refl 26380
law 26386
subst 26383 26379 13708 26385 26387
addS 13708 0
law 26389
subst 26378 26380 26375 26388 26390
refl 26370
law 26392
subst 26377 26370 26375 26391 26393
= 26174 208
refl 519
law 26396
subst 26395 70 13708 14528 26397
subst 26369 26375 26370 26394 26398
subst 26369 26370 26190 26374 26399
refl 26366
law 26401
subst 26368 519 26190 26400 26402
* 1 26174
= 26186 26404
= 26185 1
+ 14388 51
spec 26243 51 26244
s 14388
+ 2142 51
= 1 26410
= 26410 1
+ 14388 0
s 26413
+ 2142 0
s 26415
= 26416 208
add0 14388
law 26418
refl 26414
law 26420
subst 26417 26413 14388 26419 26421
addS 14388 0
law 26423
subst 26412 26414 26409 26422 26424
refl 26407
law 26426
subst 26411 26407 26409 26425 26427
= 26185 208
refl 524
law 26430
subst 26429 69 14388 16949 26431
subst 26406 26409 26407 26428 26432
subst 26406 26407 26189 26408 26433
refl 525
law 26435
subst 26405 524 26189 26434 26436
subst 26188 26366 26191 26403 26437
subst 26188 26191 26184 26365 26438
subst 26187 525 26184 26439 26436
+ 26183 51
+ 14636 2142
+ 26198 26442
+ 26443 51
= 26444 1
+ 51 26182
+ 26181 26446
+ 26198 246
+ 51 26207
= 26448 26449
* 17 24943
+ 26451 8
+ 26451 1
+ 5 26453
= 26452 26454
all 26455
spec 34 26181 3161
spec 26456 51 26457
spec 26450 26182 26458
+ 26182 51
+ 26181 26460
+ 26442 51
+ 26198 26462
= 26463 26207
= 26462 1
+ 13708 26189
+ 14636 246
= 26467 26224
spec 26216 51 26217
spec 26468 14388 26469
+ 13708 26407
+ 14636 26410
= 26472 26209
refl 26471
law 26474
subst 26473 26407 26189 26408 26475
+ 26442 1
+ 14636 26241
= 26477 26478
+ 2137 5
+ 26480 1
= 26481 26212
all 26482
spec 23 13708 3161
spec 26483 14388 26484
spec 26479 51 26485
subst 26465 26471 26466 26476 26486
subst 26465 26466 26446 26470 26487
refl 26461
law 26489
subst 26464 26460 26446 26488 26490
+ 26443 1
+ 26198 26477
= 26492 26493
+ 26451 5
+ 26495 1
= 26496 26452
all 26497
spec 23 26181 3161
spec 26498 26182 26499
spec 26494 51 26500
subst 26445 26461 26447 26491 26501
subst 26445 26447 26184 26459 26502
s 26183
= 1 26444
+ 26183 0
s 26506
+ 26443 0
s 26508
= 26509 208
add0 26183
law 26511
refl 26507
law 26513
subst 26510 26506 26183 26512 26514
addS 26183 0
law 26516
subst 26445 26507 26504 26515 26517
refl 26441
law 26519
subst 26505 26441 26504 26518 26520
= 26178 208
= 26177 1
* 1 14388
+ 26524 5
+ 1 26525
* 17 26526
* 5 2142
+ 26528 17
+ 5 26529
* 127 26530
= 26531 1
* 17 26525
+ 70 26533
* 127 26529
+ 163 26535
= 26536 1
+ 13708 26533
+ 14636 26535
= 26539 26209
= 26535 1
* 17 26524
+ 26542 69
* 127 26528
+ 26544 466
= 26545 1
+ 26181 69
+ 26198 466
= 26548 26207
refl 26547
law 26550
subst 26549 69 14388 16949 26551
+ 1 466
= 26545 26553
= 26544 1
* 17 14388
* 1 26556
* 5 25587
= 26558 59
= 25587 1
* 14388 17
spec 16943 17 16944
* 69 17
= 25593 14525
refl 26563
law 26565
subst 26564 69 14388 16949 26566
= 1 25593
spec 16954 17 16955
subst 26568 26563 26556 26569 26566
subst 26560 26563 26561 26567 26570
subst 26560 26561 26180 26562 26571
refl 26557
law 26573
subst 26559 26556 26180 26572 26574
* 13708 14388
spec 15062 14388 15063
* 70 14388
* 163 2142
= 26579 15016
refl 26578
law 26581
subst 26580 70 13708 14528 26582
= 1 26579
spec 14929 14388 15073
subst 26584 26578 26542 26585 26582
subst 26555 26578 26576 26583 26586
subst 26555 26576 26557 26577 26587
subst 26555 26557 26181 26575 26588
refl 26543
law 26590
subst 26554 26542 26181 26589 26591
subst 26546 26547 26196 26552 26592
+ 26528 1
* 127 26594
+ 26544 357
= 26595 26596
spec 17955 26524 17956
spec 26597 5 26598
subst 26541 26543 26196 26593 26599
refl 26538
law 26601
subst 26540 26533 26196 26600 26602
+ 1 26535
= 26536 26604
refl 26534
law 26606
subst 26605 70 13708 14528 26607
subst 26537 26538 26202 26603 26608
spec 17951 26525 17957
subst 26532 26534 26202 26609 26610
subst 26532 26202 26183 26219 26611
= 26177 357
= 26176 1
+ 26525 1
+ 26529 5
= 26616 1
+ 26524 13
+ 26528 8
+ 5 26594
= 26619 26620
* 17 1791
+ 26622 8
+ 26622 1
+ 5 26624
= 26623 26625
all 26626
spec 34 26524 3161
spec 26627 1 26628
spec 26621 5 26629
+ 26524 8
+ 26528 18
= 26632 26594
refl 26631
law 26634
subst 26633 8 13 11004 26635
+ 26529 1
+ 26528 25
= 26637 26638
+ 26622 5
+ 26640 1
= 26641 26623
all 26642
spec 23 26524 3161
spec 26643 5 26644
spec 26639 1 26645
subst 26617 26631 26618 26636 26646
subst 26617 26618 26526 26630 26647
= 26176 13
= 26175 1
* 5 26190
* 17 26193
= 26652 1
+ 5 26524
spec 11002 26524 11003
* 5 13708
+ 24339 26656
* 17 14636
+ 14434 26658
= 26659 1
+ 5 26656
+ 17 26658
= 26662 25
= 26658 1
* 64 17
spec 25212 17 25213
* 59 17
* 69 127
= 26668 14525
refl 26667
law 26670
subst 26669 59 64 13711 26671
= 1 26668
spec 84 17 26271
subst 26673 26667 26656 26674 26671
subst 26664 26667 26665 26672 26675
subst 26664 26665 26524 26666 26676
refl 26661
law 26678
subst 26663 26656 26524 26677 26679
+ 1 26658
= 26659 26681
refl 26657
law 26683
subst 26682 24339 5 24361 26684
subst 26660 26661 26654 26680 26685
spec 24368 13708 24369
subst 26653 26657 26654 26686 26687
subst 26653 26654 26525 26655 26688
= 26175 70
refl 520
law 26691
subst 26690 519 26190 26400 26692
subst 26650 26651 26525 26689 26693
refl 521
law 26695
subst 26649 520 26525 26694 26696
subst 26614 26615 26526 26648 26697
refl 522
law 26699
subst 26613 521 26526 26698 26700
subst 26523 26527 26183 26612 26701
refl 523
law 26703
subst 26522 522 26183 26702 26704
subst 26179 26504 26441 26521 26705
subst 26179 26441 26184 26503 26706
subst 26179 26184 525 26440 26707
gen 26708
gen 26709
gen 26710
mp 529 26173 26711
intro 26712
* 19789 5
* 26123 1
s 26715
= 26714 26716
imp 26717 89
all 26718
imp 26719 89
imp 26720 89
all 26721
imp 26722 89
= 58 278
imp 26724 89
all 26725
spec 22483 208 3161
spec 250 1 3161
mp 250 26727 26728
imp 17766 89
spec 13076 127 13081
+ 208 5
= 26732 17
spec 538 5 3161
+ 6 17
= 26735 1
+ 51 13
+ 183 5
= 1 26738
= 26738 1
+ 51 17
+ 26741 5
= 26742 1
+ 51 18
= 26744 246
refl 3521
law 26746
subst 26745 8 13 11004 26747
+ 26741 1
+ 51 25
= 26749 26750
spec 3523 5 3524
spec 26751 1 26752
subst 26743 3521 26737 26748 26753
= 26738 13
= 183 1
+ 5 51
spec 11002 51 11003
+ 17 51
= 1 26759
= 26759 1
s 18656
s 18542
= 26763 208
refl 26762
law 26765
subst 26764 18656 5 18659 26766
addS 5 0
law 26768
subst 26761 26762 6 26767 26769
refl 26757
law 26771
subst 26760 26757 6 26770 26772
subst 26756 26757 3519 26758 26773
refl 7
law 26775
subst 26755 6 3519 26774 26776
subst 26740 3520 26737 26754 26777
subst 26739 7 26737 26778 26776
+ 246 5
spec 3523 1 3524
spec 3522 5 26781
= 26735 42
= 6 1
spec 15 1 3161
spec 14 51 26785
= 1 26757
= 26757 1
s 6351
= 26762 208
add0 1
law 26791
refl 26789
law 26793
subst 26790 6351 1 26792 26794
addS 1 0
law 26796
subst 26788 26789 208 26795 26797
refl 3528
law 26799
subst 26787 3528 208 26798 26800
subst 26784 3528 246 26786 26801
refl 26732
law 26803
subst 26783 208 246 26802 26804
subst 26736 26780 26737 26782 26805
subst 26736 26737 7 26779 26806
subst 26736 7 17 3161 26807
mp 26733 26734 26808
intro 26809
mp 540 26731 26810
mp 26730 26811 3161
mp 1968 26729 26812
* 21362 5
s 26094
= 26814 26815
imp 26816 89
all 26817
imp 26818 89
imp 26819 89
all 26820
imp 26821 89
* 19789 1
* 19788 19788
* 19788 26824
s 26825
= 26823 26826
imp 26827 89
all 26828
= 246 19788
imp 26830 89
all 26831
imp 26832 89
spec 464 497 3161
= 246 670
imp 26835 89
all 26836
imp 26837 89
imp 348 26838
imp 16074 26839
spec 355 183 3161
spec 26840 278 26841
mp 16070 26842 23909
mp 2649 26843 3161
mp 26833 26834 26844
* 665 792
s 26846
* 26847 5
s 26077
= 26848 26849
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
all 26854
imp 26855 89
* 663 17
* 663 21361
* 26857 26858
+ 26859 5
* 21362 26860
= 26861 26815
imp 26862 89
all 26863
imp 26864 89
* 271 19788
* 16149 26866
+ 26867 1
spec 26854 26868 3161
* 19789 26868
* 26123 26867
s 26871
= 26870 26872
spec 26863 26867 3161
= 26861 1
* 19789 26867
+ 26876 26823
* 21362 26859
+ 26878 26814
= 26879 1
+ 26876 26826
* 21361 21361
* 21361 26882
s 26883
+ 26878 26884
= 26885 1
* 615 26867
s 26887
+ 26876 26888
* 19845 26859
s 26890
+ 26878 26891
= 26892 1
+ 19789 615
* 26894 26867
s 26895
+ 21362 19845
* 26897 26859
s 26898
* 1 26859
s 26900
= 26899 26901
= 1 26093
= 26093 1
+ 271 183
* 26905 614
s 26906
+ 663 271
* 26908 621
s 26909
= 26910 1
+ 19788 615
s 26912
= 1 26897
+ 21362 1
+ 21361 1
s 26916
= 26915 26917
spec 11 19788 3161
spec 26918 615 26919
refl 26894
law 26921
subst 26914 26894 26913 26920 26922
= 26910 208
* 26908 1
+ 673 406
= 26925 26926
+ 665 5
* 26928 1
+ 23196 59
= 26929 26930
all 26931
spec 80 271 3161
spec 26932 183 26933
spec 26927 614 26934
refl 26907
law 26936
subst 26924 26906 26912 26935 26937
subst 26911 26913 26894 26923 26938
s 16817
= 26093 26940
+ 271 17
s 26942
= 1 26908
addS 271 17
law 26945
refl 26905
law 26947
subst 26944 26905 26943 26946 26948
= 665 208
+ 663 127
= 1 26951
refl 26942
law 26953
subst 26952 26942 142 3161 26954
refl 663
law 26956
subst 26950 142 26942 26955 26957
subst 24508 26943 26905 26949 26958
refl 26123
law 26960
subst 26941 663 26905 26959 26961
subst 26904 26907 26894 26939 26962
subst 26903 26123 26894 26963 26961
refl 26896
law 26965
subst 26902 26894 26123 26964 26966
+ 26876 26887
s 26968
+ 26878 26890
s 26970
= 26971 208
= 1 26898
* 26897 1
* 21362 1
* 19845 1
+ 26975 26976
= 26974 26977
+ 26847 5
* 26979 1
* 26847 1
+ 26981 59
= 26980 26982
all 26983
spec 80 19789 3161
spec 26984 615 26985
spec 26978 26867 26986
refl 26895
law 26988
subst 26973 26895 26968 26987 26989
refl 26969
law 26991
subst 26972 26968 26895 26990 26992
addS 26876 26887
law 26994
subst 26893 26969 26896 26993 26995
subst 26893 26896 26872 26967 26996
+ 26878 208
= 26885 26998
= 1 26890
= 26890 1
* 183 16149
* 614 26866
* 27002 27003
* 621 26858
* 1 27005
= 27006 26883
* 271 26857
= 1 27008
= 27008 1
* 271 16139
* 271 17
* 663 27012
= 27013 673
refl 27011
law 27015
subst 27014 16139 614 3161 27016
+ 26528 14636
+ 14388 27018
+ 5 27019
= 1 27013
= 27013 1
+ 5 14388
* 3460 27023
* 3514 24924
= 27025 1
+ 27023 27018
+ 24924 1
+ 17 26241
= 27028 27029
spec 11170 14388 11171
spec 27030 27018 27031
* 51 27023
* 127 27023
+ 27033 27034
* 51 24924
* 142 24924
+ 27036 27037
= 27038 1
+ 27023 27034
+ 24924 27037
= 27041 27028
= 27037 1
+ 14636 26528
+ 1 2137
= 26213 27045
spec 15 14636 3161
spec 27046 26528 27047
* 127 14388
+ 163 27049
* 142 2142
+ 161 27051
= 27052 1
+ 14636 27049
+ 2137 27051
= 27055 26213
= 27051 1
* 5 466
* 17 2000
= 27059 70
refl 27058
law 27061
subst 27060 466 2142 15025 27062
* 14636 17
spec 14926 17 14932
* 163 17
* 161 127
= 27067 14525
refl 27066
law 27069
subst 27068 163 14636 14939 27070
= 1 27067
spec 14945 17 14951
subst 27072 27066 27049 27073 27070
subst 27057 27066 27064 27071 27074
subst 27057 27064 27058 27065 27075
subst 27057 27058 26528 27063 27076
refl 27054
law 27078
subst 27056 27049 26528 27077 27079
+ 1 27051
= 27052 27081
refl 27050
law 27083
subst 27082 163 14636 14939 27084
subst 27053 27054 27044 27080 27085
* 142 25
+ 161 1697
= 27087 27088
* 278 8
+ 1669 1672
= 27090 27091
all 27092
spec 74 127 3161
spec 27093 5 27094
spec 27089 14388 27095
subst 27043 27050 27044 27086 27096
subst 27043 27044 27018 27048 27097
refl 27040
law 27099
subst 27042 27034 27018 27098 27100
+ 1 27037
= 27038 27102
= 27036 1
* 51 14388
+ 252 27105
+ 20546 25665
= 27107 1
+ 5 27105
+ 17 25665
= 27110 25
spec 56 14388 3161
refl 27109
law 27113
subst 27111 27105 14388 27112 27114
+ 1 25665
= 27107 27116
refl 27106
law 27118
subst 27117 252 5 25679 27119
subst 27108 27109 27023 27115 27120
spec 25686 14388 25692
subst 27104 27106 27023 27121 27122
refl 27035
law 27124
subst 27103 27033 27023 27123 27125
subst 27039 27040 27027 27101 27126
spec 25785 27023 25786
subst 27026 27035 27027 27127 27128
subst 27026 27027 27020 27032 27129
* 3460 16139
* 3514 27012
= 27132 25783
= 27012 1
* 26741 5
* 3460 17
= 27136 1
+ 252 69
+ 20546 466
= 27139 1
+ 5 69
+ 17 466
= 27142 25
refl 27141
law 27144
subst 27143 69 14388 16949 27145
= 27139 26553
refl 27138
law 27148
subst 27147 252 5 25679 27149
subst 27140 27141 27023 27146 27150
= 25765 25768
spec 24501 17 24502
spec 27152 5 27153
subst 27137 27138 27023 27151 27154
= 27012 13708
= 271 1
spec 17188 51 17189
= 1 3468
= 3468 1
= 25259 208
refl 26763
law 27162
subst 27161 18542 17 18551 27163
addS 17 0
law 27165
subst 27160 26763 183 27164 27166
refl 26759
law 27168
subst 27159 26759 183 27167 27169
subst 27157 26759 26741 27158 27170
refl 16139
law 27172
subst 27156 183 26741 27171 27173
subst 27134 27135 27023 27155 27174
refl 27131
law 27176
subst 27133 16139 27023 27175 27177
* 1 27012
= 27013 27179
subst 27180 271 3460 25270 27016
subst 27022 27131 27024 27178 27181
subst 27022 27024 27020 27130 27182
subst 27021 27011 27020 27183 27016
+ 5 14636
* 26741 27185
+ 17 2137
* 3460 27187
= 27188 1
+ 14388 26528
+ 27185 27190
+ 2142 26622
+ 27187 27192
= 27193 1
+ 14636 27190
+ 5 27195
+ 2137 27192
+ 17 27197
= 27198 25
= 27197 1
+ 14388 27044
+ 2137 26622
+ 2142 27202
= 27203 26241
refl 27201
law 27205
subst 27204 27044 27018 27048 27206
+ 2137 26241
+ 2142 26213
= 27208 27209
+ 1788 8
+ 5 18091
= 27211 27212
all 27213
spec 34 14636 3161
spec 27214 14388 27215
spec 27210 26528 27216
subst 27200 27201 27019 27207 27217
refl 27196
law 27219
subst 27199 27195 27019 27218 27220
+ 27187 1
+ 17 26213
= 27222 27223
spec 11170 14636 11171
spec 27224 27190 27225
subst 27194 27196 27020 27221 27226
* 51 27185
* 17 27185
+ 27228 27229
* 51 27187
* 127 27187
+ 27231 27232
= 27233 1
+ 27185 27229
+ 27187 27232
= 27236 27222
= 27232 1
+ 69 26658
* 127 2137
+ 466 27240
= 27241 1
+ 14388 26658
+ 2142 27240
= 27244 26241
= 27240 1
* 14388 127
spec 16943 127 16944
* 466 142
= 27249 14936
refl 26668
law 27251
subst 27250 69 14388 16949 27252
= 1 27249
spec 16954 127 16955
subst 27254 26668 26658 27255 27252
subst 27246 26668 27247 27253 27256
subst 27246 27247 26528 27248 27257
refl 27243
law 27259
subst 27245 26658 26528 27258 27260
+ 1 27240
= 27241 27262
refl 27239
law 27264
subst 27263 69 14388 16949 27265
subst 27242 27243 27190 27261 27266
* 127 25
+ 466 357
= 27268 27269
spec 17955 5 17956
spec 27270 14636 27271
subst 27238 27239 27190 27267 27272
refl 27235
law 27274
subst 27237 27229 27190 27273 27275
+ 1 27232
= 27233 27277
= 27231 1
+ 252 26332
* 51 2137
+ 20546 27281
= 27282 1
+ 5 26332
+ 17 27281
= 27285 25
spec 56 14636 3161
refl 27284
law 27288
subst 27286 26332 14636 27287 27289
+ 1 27281
= 27282 27291
refl 27280
law 27293
subst 27292 252 5 25679 27294
subst 27283 27284 27185 27290 27295
spec 25686 14636 25692
subst 27279 27280 27185 27296 27297
refl 27230
law 27299
subst 27278 27228 27185 27298 27300
subst 27234 27235 27191 27276 27301
spec 27152 27185 27153
subst 27189 27230 27191 27302 27303
subst 27189 27191 27020 27227 27304
* 26741 16149
* 3460 26857
= 27307 25765
= 26857 1
* 3460 5
* 3514 17
= 27311 1
+ 252 163
+ 20546 161
= 27314 1
+ 5 163
+ 17 161
= 27317 25
refl 27316
law 27319
subst 27318 163 14636 14939 27320
+ 1 161
= 27314 27322
refl 27313
law 27324
subst 27323 252 5 25679 27325
subst 27315 27316 27185 27321 27326
spec 25785 5 25786
subst 27312 27313 27185 27327 27328
= 26857 13708
refl 16149
law 27331
subst 27330 271 3460 25270 27332
subst 27309 27310 27185 27329 27333
refl 27306
law 27335
subst 27308 16149 27185 27334 27336
* 1 26857
= 27008 27338
refl 27002
law 27340
subst 27339 183 26741 27171 27341
subst 27010 27306 27186 27337 27342
subst 27010 27186 27020 27305 27343
subst 27010 27020 27011 27184 27344
subst 27010 27011 19788 27017 27345
subst 27009 27002 19788 27346 27341
* 21361 1
= 27348 26883
= 1 27005
= 27005 1
* 614 271
* 27352 19788
* 621 663
* 27354 21361
* 1 21361
= 27355 27356
spec 16818 271 16819
refl 27353
law 27359
subst 27357 27352 19788 27358 27360
= 1 27355
* 27354 1
* 621 673
= 27363 27364
spec 16846 271 16847
spec 27365 19788 27366
subst 27362 27353 27003 27367 27360
subst 27351 27353 26824 27361 27368
refl 27003
law 27370
subst 27350 27003 26824 27369 27371
refl 26825
law 27373
subst 27349 26824 27003 27372 27374
subst 27007 19788 27002 27347 27375
* 26857 1
* 19845 27377
* 27008 2437
= 27378 27379
* 23983 59
* 670 1469
= 27381 27382
all 27383
* 23193 59
* 819 70
= 27385 27386
all 27387
all 27388
spec 472 183 3161
spec 27389 614 27390
spec 27384 16149 27391
spec 27380 26866 27392
subst 27001 27004 26825 27376 27393
refl 26887
law 27395
subst 27000 26887 26825 27394 27396
refl 26881
law 27398
subst 26999 26825 26887 27397 27399
subst 26886 26889 26872 26997 27400
+ 26878 1
= 26879 27402
refl 26877
law 27404
subst 27403 26823 26826 3161 27405
subst 26880 26881 26872 27401 27406
+ 26859 1
* 21362 27408
+ 26878 26975
= 27409 27410
* 26847 8
+ 26848 26981
= 27412 27413
all 27414
spec 74 19789 3161
spec 27415 26867 27416
spec 27411 1 27417
subst 26875 26877 26872 27407 27418
mp 26873 26874 27419
intro 27420
mp 26865 26869 27421
intro 27422
mp 26856 3161 27423
intro 27424
gen 27425
mp 26829 26845 27426
intro 27427
dne 27428
mp 26822 3161 27429
intro 27430
gen 27431
mp 26726 26813 27432
intro 27433
dne 27434
mp 26723 3161 27435
intro 27436
gen 27437
mp 495 3161 27438
intro 27439
dne 27440
intro 27441
intro 27442
intro 27443
intro 27444
gen 27445
gen 27446
gen 27447
gen 27448
mp 518 26713 27449
intro 27450
* 2000 69
= 27452 1
* 127 83
* 127 69
* 142 27455
= 27456 1
* 127 25211
* 161 163
= 1 27459
spec 14945 70 14951
refl 468
law 27462
subst 27460 468 27458 27461 27463
= 27456 1697
= 27455 1
* 17 163
= 1 27467
= 27467 1
= 27467 70
refl 25211
law 27471
subst 27470 70 13708 14528 27472
subst 27469 26656 26524 26677 27473
subst 27468 25211 26524 27474 27472
* 17 64
= 27049 1
* 1 69
= 27058 59
refl 27478
law 27480
subst 27479 69 14388 16949 27481
* 13708 5
spec 15062 5 15063
* 70 5
= 27066 13708
refl 27485
law 27487
subst 27486 70 13708 14528 27488
= 1 27066
spec 14929 5 15073
subst 27490 27485 27476 27491 27488
subst 27477 27485 27483 27489 27492
subst 27477 27483 27478 27484 27493
subst 27477 27478 26524 27482 27494
= 27455 357
refl 83
law 27497
subst 27496 59 64 13711 27498
subst 27466 27476 26524 27495 27499
subst 27466 26524 25211 27475 27500
refl 27454
law 27502
subst 27465 83 25211 27501 27503
subst 27457 27458 468 27464 27504
spec 25601 59 25602
subst 27453 27454 468 27505 27506
gen 27507
gen 27508
gen 27509
gen 27510
mp 473 27451 27511
intro 27512
* 17 994
s 27514
= 16142 27515
imp 27516 89
all 27517
imp 27518 89
s 59
* 6 27520
= 27521 459
spec 27517 27520 3161
s 64
* 208 27524
* 1 1
* 1 27526
s 27527
= 27525 27528
s 6
* 6 5
s 27531
* 27530 27532
= 27533 1
+ 27526 27527
+ 27526 27535
+ 27526 27536
+ 1 27537
+ 1 27538
+ 1 27539
+ 51 27540
+ 51 27541
* 208 208
* 208 27543
s 27544
* 6 6
* 6 27546
s 27547
= 1 27548
= 27548 1
+ 27541 51
+ 457 458
+ 457 27552
+ 457 27553
+ 5 27554
+ 5 27555
+ 5 27556
+ 51 27557
+ 27558 51
= 27559 1
+ 27540 51
+ 51 27561
+ 27557 51
+ 51 27563
= 27564 246
= 27563 1
+ 51 27539
+ 1 27567
spec 25721 27539 25723
+ 27539 51
+ 1 27570
+ 27556 51
+ 5 27572
= 27573 8
= 27572 1
+ 51 27538
+ 1 27576
spec 25721 27538 25723
+ 27538 51
+ 1 27579
+ 27555 51
+ 5 27581
= 27582 8
= 27581 1
+ 51 27537
+ 1 27585
spec 25721 27537 25723
+ 27537 51
+ 1 27588
+ 27554 51
+ 5 27590
= 27591 8
= 27590 1
+ 51 27536
+ 27526 27594
+ 457 246
+ 457 1
+ 51 27597
= 27596 27598
+ 994 8
+ 994 1
+ 5 27601
= 27600 27602
all 27603
spec 34 27526 3161
spec 27604 51 27605
spec 27599 27536 27606
+ 27536 51
+ 27526 27608
+ 27553 51
+ 457 27610
= 27611 27597
= 27610 1
+ 51 27535
+ 27526 27614
spec 27599 27535 27606
+ 27535 51
+ 27526 27617
+ 27552 51
+ 457 27619
= 27620 27597
= 27619 1
+ 51 27527
+ 27526 27623
spec 27599 27527 27606
+ 27527 51
+ 27526 27626
+ 458 51
+ 457 27628
= 27629 27597
+ 458 1
+ 1 458
= 27631 27632
spec 15 27527 3161
spec 27633 51 27634
refl 27627
law 27636
subst 27630 27626 27623 27635 27637
+ 27552 1
+ 457 27631
= 27639 27640
+ 994 5
+ 27642 1
= 27643 27600
all 27644
spec 23 27526 3161
spec 27645 27527 27646
spec 27641 51 27647
subst 27622 27627 27624 27638 27648
subst 27622 27624 27614 27625 27649
refl 27618
law 27651
subst 27621 27617 27614 27650 27652
+ 27553 1
+ 457 27639
= 27654 27655
spec 27645 27535 27646
spec 27656 51 27657
subst 27613 27618 27615 27653 27658
subst 27613 27615 27594 27616 27659
refl 27609
law 27661
subst 27612 27608 27594 27660 27662
+ 27554 1
+ 457 27654
= 27664 27665
spec 27645 27536 27646
spec 27666 51 27667
subst 27593 27609 27595 27663 27668
subst 27593 27595 27585 27607 27669
refl 27589
law 27671
subst 27592 27588 27585 27670 27672
+ 27555 1
+ 5 27664
= 27674 27675
spec 22 27537 24289
spec 27676 51 27677
subst 27584 27589 27586 27673 27678
subst 27584 27586 27576 27587 27679
refl 27580
law 27681
subst 27583 27579 27576 27680 27682
+ 27556 1
+ 5 27674
= 27684 27685
spec 22 27538 24289
spec 27686 51 27687
subst 27575 27580 27577 27683 27688
subst 27575 27577 27567 27578 27689
refl 27571
law 27691
subst 27574 27570 27567 27690 27692
+ 27557 1
+ 5 27684
= 27694 27695
spec 22 27539 24289
spec 27696 51 27697
subst 27566 27571 27568 27693 27698
subst 27566 27568 27541 27569 27699
refl 27562
law 27701
subst 27565 27561 27541 27700 27702
+ 27558 1
+ 51 27694
= 27704 27705
spec 3523 27540 3524
spec 27706 51 27707
subst 27560 27562 27542 27703 27708
s 27541
= 1 27559
+ 27541 0
s 27712
+ 27558 0
s 27714
= 27715 208
add0 27541
law 27717
refl 27713
law 27719
subst 27716 27712 27541 27718 27720
addS 27541 0
law 27722
subst 27560 27713 27710 27721 27723
refl 27551
law 27725
subst 27711 27551 27710 27724 27726
= 27548 208
= 27547 1
+ 1 27526
+ 1 27730
+ 51 27731
* 246 27732
+ 5 457
+ 5 27734
+ 51 27735
* 3519 27736
= 27737 1
+ 1 27536
+ 27732 27739
+ 5 27553
+ 27736 27741
= 27742 1
+ 27731 27739
+ 51 27744
+ 27735 27741
+ 51 27746
= 27747 246
= 27746 1
+ 27730 27739
+ 1 27750
+ 27734 27741
+ 5 27752
= 27753 8
= 27752 1
+ 27526 27739
+ 1 27756
+ 457 27741
+ 5 27758
= 27759 8
+ 457 8
+ 5 27597
= 27761 27762
spec 27604 1 27605
spec 27763 27536 27764
refl 27757
law 27766
subst 27760 27756 27538 27765 27767
+ 27734 1
= 27769 27762
spec 22 27526 24289
spec 27770 27739 27771
subst 27755 27757 27539 27768 27772
refl 27751
law 27774
subst 27754 27750 27539 27773 27775
+ 27735 1
+ 5 27769
= 27777 27778
spec 22 27730 24289
spec 27779 27739 27780
subst 27749 27751 27540 27776 27781
refl 27745
law 27783
subst 27748 27744 27540 27782 27784
+ 27736 1
+ 51 27777
= 27786 27787
spec 3523 27731 3524
spec 27788 27739 27789
subst 27743 27745 27541 27785 27790
* 51 27732
* 1 27732
+ 27792 27793
* 51 27736
* 5 27736
+ 27795 27796
= 27797 1
+ 27732 27793
+ 27736 27796
= 27800 27786
= 27796 1
* 1 27731
+ 52 27803
* 5 27735
+ 24339 27805
= 27806 1
+ 1 27803
+ 5 27805
= 27809 8
= 27805 1
* 1 27730
+ 27526 27812
* 5 27734
+ 457 27814
= 27815 27597
* 5 8
+ 457 59
= 27817 27818
spec 73 1 24389
spec 27819 27526 27820
refl 27813
law 27822
subst 27816 27812 27535 27821 27823
spec 27819 27730 27820
subst 27811 27813 27536 27824 27825
refl 27808
law 27827
subst 27810 27803 27536 27826 27828
+ 1 27805
= 27806 27830
refl 27804
law 27832
subst 27831 52 1 24397 27833
subst 27807 27808 27739 27829 27834
spec 24404 27731 24405
subst 27802 27804 27739 27835 27836
refl 27799
law 27838
subst 27801 27793 27739 27837 27839
+ 1 27796
= 27797 27841
= 27795 1
* 51 27731
+ 26329 27844
* 51 27735
+ 26329 27846
= 27847 1
+ 51 27844
+ 51 27846
= 27850 246
= 27846 1
* 51 27730
+ 55 27853
* 51 27734
+ 252 27855
= 27856 1
+ 1 27853
+ 5 27855
= 27859 8
= 27855 1
* 51 27526
+ 55 27862
* 51 457
+ 252 27864
= 27865 1
+ 1 27862
+ 5 27864
= 27868 8
spec 56 27526 3161
refl 27867
law 27871
subst 27869 27862 27526 27870 27872
+ 1 27864
= 27865 27874
refl 27863
law 27876
subst 27875 55 1 24852 27877
subst 27866 27867 27730 27873 27878
spec 25690 1 25691
spec 25689 27526 27880
subst 27861 27863 27730 27879 27881
refl 27858
law 27883
subst 27860 27853 27730 27882 27884
+ 1 27855
= 27856 27886
refl 27854
law 27888
subst 27887 55 1 24852 27889
subst 27857 27858 27731 27885 27890
spec 25689 27730 27880
subst 27852 27854 27731 27891 27892
refl 27849
law 27894
subst 27851 27844 27731 27893 27895
+ 1 27846
= 27847 27897
refl 27845
law 27899
subst 27898 26329 51 26344 27900
subst 27848 27849 27732 27896 27901
spec 26351 27731 26352
subst 27843 27845 27732 27902 27903
refl 27794
law 27905
subst 27842 27792 27732 27904 27906
subst 27798 27799 27740 27840 27907
spec 24501 1 24502
spec 24500 27732 27909
subst 27738 27794 27740 27908 27910
subst 27738 27740 27541 27791 27911
* 246 27543
* 3519 27546
= 27914 24498
= 27546 1
* 246 246
* 3519 3519
= 27918 1
+ 246 27730
spec 3522 27730 26781
* 1 246
+ 26349 27922
* 51 3519
* 5 3519
+ 27924 27925
= 27926 1
+ 246 27922
+ 3519 27925
= 27929 3520
= 27925 1
+ 52 27526
+ 24339 457
+ 1 457
= 27933 27934
refl 27932
law 27936
subst 27935 52 1 24397 27937
spec 24404 1 24405
subst 27931 27932 27730 27938 27939
refl 27928
law 27941
subst 27930 27922 27730 27940 27942
+ 1 27925
= 27926 27944
= 27924 1
+ 26329 252
= 27947 1
+ 51 55
+ 51 252
= 27950 246
refl 27949
law 27952
subst 27951 55 1 24852 27953
+ 1 252
= 27947 27955
refl 26350
law 27957
subst 27956 26329 51 26344 27958
subst 27948 27949 246 27954 27959
spec 26351 1 26352
subst 27946 26350 246 27960 27961
refl 27923
law 27963
subst 27945 26349 246 27962 27964
subst 27927 27928 27920 27943 27965
spec 24500 246 27909
subst 27919 27923 27920 27966 27967
subst 27919 27920 27732 27921 27968
* 246 208
* 3519 6
= 27971 24498
refl 27970
law 27973
subst 27972 208 246 26802 27974
* 1 6
= 27546 27976
refl 27543
law 27978
subst 27977 208 246 26802 27979
subst 27916 27970 27917 27975 27980
subst 27916 27917 27732 27969 27981
refl 27913
law 27983
subst 27915 27543 27732 27982 27984
* 1 27546
= 27547 27986
refl 27544
law 27988
subst 27987 208 246 26802 27989
subst 27729 27913 27733 27985 27990
subst 27729 27733 27541 27912 27991
refl 27545
law 27993
subst 27728 27544 27541 27992 27994
subst 27550 27710 27551 27727 27995
subst 27550 27551 27542 27709 27996
subst 27549 27545 27542 27997 27994
+ 51 246
+ 51 27730
* 27999 28000
+ 51 3519
+ 51 27734
* 28002 28003
= 28004 1
+ 1 27739
+ 51 28006
+ 28000 28007
+ 5 27741
+ 51 28009
+ 28003 28010
= 28011 1
+ 27730 28007
+ 51 28013
+ 27734 28010
+ 51 28015
= 28016 246
= 28015 1
+ 27526 28007
+ 1 28019
+ 457 28010
+ 5 28021
= 28022 8
= 28021 1
+ 27526 28006
+ 51 28025
+ 457 28009
+ 51 28027
= 28028 246
= 28027 1
spec 27763 27739 27764
subst 28030 27757 27539 27768 28031
refl 28026
law 28033
subst 28029 28025 27539 28032 28034
spec 27599 28006 27606
subst 28024 28026 27567 28035 28036
refl 28020
law 28038
subst 28023 28019 27567 28037 28039
spec 27770 28007 27771
subst 28018 28020 27568 28040 28041
subst 28018 27568 27541 27569 28042
refl 28014
law 28044
subst 28017 28013 27541 28043 28045
+ 28003 1
+ 51 27769
= 28047 28048
spec 3523 27730 3524
spec 28049 28007 28050
subst 28012 28014 27542 28046 28051
* 51 28000
* 246 28000
+ 28053 28054
* 51 28003
* 3519 28003
+ 28056 28057
= 28058 1
+ 28000 28054
+ 28003 28057
= 28061 28047
= 28057 1
+ 1 27535
+ 28000 28064
+ 5 27552
+ 28003 28066
= 28067 1
+ 27730 28064
+ 51 28069
+ 27734 28066
+ 51 28071
= 28072 246
= 28071 1
+ 27526 28064
+ 1 28075
+ 457 28066
+ 5 28077
= 28078 8
spec 27763 27535 27764
refl 28076
law 28081
subst 28079 28075 27739 28080 28082
spec 27770 28064 27771
subst 28074 28076 28006 28083 28084
refl 28070
law 28086
subst 28073 28069 28006 28085 28087
spec 28049 28064 28050
subst 28068 28070 28007 28088 28089
* 1 28000
+ 28053 28091
* 5 28003
+ 28056 28093
= 28094 1
+ 28000 28091
+ 28003 28093
= 28097 28047
= 28093 1
+ 52 27812
+ 24339 27814
= 28101 1
+ 1 27812
+ 5 27814
= 28104 8
refl 28103
law 28106
subst 28105 27812 27535 27821 28107
+ 1 27814
= 28101 28109
refl 28100
law 28111
subst 28110 52 1 24397 28112
subst 28102 28103 28064 28108 28113
spec 24404 27730 24405
subst 28099 28100 28064 28114 28115
refl 28096
law 28117
subst 28098 28091 28064 28116 28118
+ 1 28093
= 28094 28120
= 28056 1
+ 26329 27853
+ 26329 27855
= 28124 1
+ 51 27853
+ 51 27855
= 28127 246
refl 28126
law 28129
subst 28128 27853 27730 27882 28130
= 28124 27886
refl 28123
law 28133
subst 28132 26329 51 26344 28134
subst 28125 28126 28000 28131 28135
spec 26351 27730 26352
subst 28122 28123 28000 28136 28137
refl 28092
law 28139
subst 28121 28053 28000 28138 28140
subst 28095 28096 28065 28119 28141
spec 24500 28000 27909
subst 28063 28092 28065 28142 28143
subst 28063 28065 28007 28090 28144
refl 28060
law 28146
subst 28062 28054 28007 28145 28147
+ 1 28057
= 28058 28149
refl 28055
law 28151
subst 28150 28053 28000 28138 28152
subst 28059 28060 28008 28148 28153
* 28002 1
+ 55 24498
= 28155 28156
spec 24501 246 24502
spec 28157 28000 28158
subst 28005 28055 28008 28154 28159
subst 28005 28008 27542 28052 28160
* 208 1
s 28162
* 27999 28163
* 28002 27532
= 28165 28155
= 27532 1
+ 27730 51
+ 27734 51
= 28169 1
+ 51 27526
+ 1 28171
spec 25721 27526 25723
+ 27526 51
+ 1 28174
+ 457 51
+ 5 28176
= 28177 8
= 27597 27934
spec 15 27526 3161
spec 28179 51 28180
refl 28175
law 28182
subst 28178 28174 28171 28181 28183
spec 27770 51 27771
subst 28170 28175 28172 28184 28185
subst 28170 28172 28000 28173 28186
s 27730
= 1 28169
+ 27730 0
s 28190
+ 27734 0
s 28192
= 28193 208
add0 27730
law 28195
refl 28191
law 28197
subst 28194 28190 27730 28196 28198
addS 27730 0
law 28200
subst 28170 28191 28188 28199 28201
refl 28168
law 28203
subst 28189 28168 28188 28202 28204
= 27532 208
= 27531 1
* 246 1
* 3519 5
= 28209 1
+ 55 27526
+ 252 457
= 28212 27934
refl 28211
law 28214
subst 28213 55 1 24852 28215
spec 24500 1 27909
subst 28210 28211 27730 28216 28217
= 27531 64
refl 28162
law 28220
subst 28219 208 246 26802 28221
subst 28207 28208 27730 28218 28222
refl 28163
law 28224
subst 28206 28162 27730 28223 28225
subst 28167 28188 28168 28205 28226
subst 28167 28168 28000 28187 28227
refl 28164
law 28229
subst 28166 28163 28000 28228 28230
* 1 27532
= 27533 28232
s 208
= 27530 1
+ 246 51
+ 3519 51
= 28237 1
+ 51 3528
+ 51 26757
= 28240 246
refl 28239
law 28242
subst 28241 3528 246 26786 28243
spec 3522 51 26781
subst 28238 28239 27999 28244 28245
s 246
= 1 28237
+ 246 0
s 28249
+ 3519 0
s 28251
= 28252 208
add0 246
law 28254
refl 28250
law 28256
subst 28253 28249 246 28255 28257
addS 246 0
law 28259
subst 28238 28250 28247 28258 28260
refl 28236
law 28262
subst 28248 28236 28247 28261 28263
= 27530 208
refl 28234
law 28266
subst 28265 208 246 26802 28267
subst 28235 28247 28236 28264 28268
subst 28235 28236 27999 28246 28269
* 28234 28163
refl 28271
law 28272
subst 28233 28234 27999 28270 28273
subst 27534 28164 28001 28231 28274
subst 27534 28001 27542 28161 28275
subst 27534 27542 27545 27998 28276
subst 27529 208 5 17658 28277
mp 27522 27523 28278
intro 28279
mp 27519 3161 28280
intro 28281
gen 28282
mp 211 17651 28283
intro 28284
dne 28285
intro 28286
gen 28287
mp 465 27513 28288
intro 28289
spec 213 1 3161
mp 207 28291 16399
intro 28292
gen 28293
mp 456 28290 28294
intro 28295
imp 434 89
all 28297
= 23014 17
imp 28299 89
all 28300
imp 28301 89
imp 28302 89
imp 718 28303
imp 28304 89
imp 28305 89
all 28306
imp 28307 89
* 208 5
spec 418 28309 3161
spec 28308 17 28310
imp 726 89
all 28312
imp 28313 89
spec 28312 1 3161
imp 23021 726
* 498 1
+ 28317 5
= 28318 614
imp 28319 89
all 28320
imp 28321 89
imp 28322 89
imp 20999 28323
imp 28324 89
imp 28325 21008
all 28326
= 427 621
imp 28328 89
all 28329
imp 28330 89
imp 28331 89
imp 425 28332
imp 28333 89
= 621 436
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
imp 425 28339
imp 28340 89
imp 28334 28341
all 28342
all 28343
spec 447 127 3161
spec 28344 17 28345
spec 28327 5 28346
spec 28316 1 28347
mp 434 28348 3161
mp 443 28315 28349
intro 28350
mp 28314 3161 28351
intro 28352
gen 28353
mp 28298 28311 28354
intro 28355
dne 28356
gen 28357
gen 28358
gen 28359
mp 454 28296 28360
intro 28361
mp 433 3161 23144
intro 28363
dne 28364
mp 425 3161 28365
mp 431 3161 3161
intro 28367
intro 28368
mp 433 3161 28369
intro 28370
dne 28371
spec 282 1 3161
= 1 23157
subst 28374 427 142 3161 23165
subst 5700 427 436 23166 28375
mp 437 28373 28376
intro 28377
mp 284 3161 28378
intro 28379
gen 28380
mp 430 28372 28381
intro 28382
dne 28383
mp 440 28366 28384
intro 28385
intro 28386
gen 28387
gen 28388
gen 28389
gen 28390
mp 448 28362 28391
intro 28392
= 407 183
imp 28394 89
all 28395
imp 28396 89
imp 28397 89
imp 405 28398
imp 28399 89
imp 28400 89
all 28401
imp 28402 89
imp 417 28403
all 28404
= 17663 0
imp 28406 89
all 28407
imp 28408 89
imp 28409 89
imp 17662 28410
imp 28411 89
imp 28412 89
all 28413
imp 28414 89
ind 417
+ 58 0
= 28417 0
imp 28418 89
all 28419
imp 28420 89
imp 28421 89
imp 250 28422
imp 28423 89
spec 28413 0 3161
mp 250 3161 26728
* 208 0
+ 28427 0
= 28428 0
spec 28419 0 3161
* 6 0
+ 28431 0
= 28432 1
mul0 208
law 28434
add0 28427
law 28436
subst 28433 28427 0 28435 28437
mp 28429 28430 28438
intro 28439
mp 28421 28426 28440
intro 28441
mp 28424 28425 28442
intro 28443
mp 28415 28416 28444
+ 673 5
= 28446 271
imp 28447 89
all 28448
imp 28449 89
imp 28450 89
imp 2496 28451
imp 28452 89
imp 28453 89
all 28454
imp 28455 89
mp 411 3161 3161
intro 28457
intro 28458
mp 413 3161 28459
intro 28460
dne 28461
+ 23196 5
= 28463 663
imp 28464 89
all 28465
imp 28466 89
imp 28467 89
imp 1170 28468
imp 28469 89
imp 28470 89
all 28471
imp 28472 89
= 6 271
imp 28474 89
s 183
+ 28476 1
= 28477 663
imp 28478 89
all 28479
imp 28480 89
+ 673 183
= 28482 271
imp 28483 89
all 28484
imp 28485 89
imp 28486 89
imp 28481 28487
imp 28488 89
spec 28471 6 3161
imp 26756 89
= 21418 5
imp 28492 89
all 28493
imp 28494 89
imp 28491 28495
imp 5522 28496
spec 225 6 3161
spec 28497 271 28498
mp 2492 28499 3161
mp 28475 28500 3161
mp 28481 3161 28501
+ 406 6
= 28503 183
spec 28484 1 3161
+ 670 183
= 28506 1
s 407
s 23187
= 28509 208
refl 28508
law 28511
subst 28510 407 17 3161 28512
addS 406 5
law 28514
subst 28507 28508 183 28513 28515
mp 28504 28505 28516
intro 28517
mp 28486 28502 28518
intro 28519
mp 28489 28490 28520
intro 28521
mp 28473 3161 28522
intro 28523
+ 673 0
= 28525 271
imp 28526 89
all 28527
imp 28528 89
imp 28529 89
imp 16074 28530
imp 28531 89
spec 28471 0 3161
spec 250 127 3161
mp 16074 3161 28534
* 271 208
+ 28536 0
= 28537 183
spec 28527 208 3161
+ 23595 0
= 28540 1
+ 406 271
= 23439 1
+ 64 1
+ 64 183
= 28544 28545
= 1 663
= 1 183
refl 6
law 28549
subst 28548 6 271 3161 28550
refl 271
law 28552
subst 28547 271 6 28551 28553
+ 58 6
refl 28555
law 28556
subst 28546 6 271 28554 28557
subst 28543 28503 183 28516 28558
mulS 271 1
law 28560
add0 28536
law 28562
subst 28541 28536 28542 28561 28563
subst 28541 28542 183 28559 28564
mp 28538 28539 28565
intro 28566
mp 28529 28535 28567
intro 28568
mp 28532 28533 28569
intro 28570
mp 28473 3161 28571
intro 28572
mp 28475 28524 28573
intro 28574
dne 28575
mp 28473 3161 28576
intro 28577
gen 28578
mp 410 28462 28579
intro 28580
dne 28581
intro 28582
mp 413 3161 23330
intro 28584
dne 28585
mp 405 28583 28586
mp 28456 3161 28587
intro 28588
gen 28589
mp 416 3161 28590
intro 28591
dne 28592
intro 28593
gen 28594
mp 28405 28445 28595
gen 28596
mp 419 28393 28597
intro 28598
= 8 271
imp 28600 89
all 28601
imp 28602 89
imp 28603 387
imp 348 28604
all 28605
imp 28606 391
imp 28607 89
imp 28608 89
imp 348 28609
imp 28610 89
imp 28611 89
all 28612
imp 28613 89
imp 399 28614
all 28615
imp 1635 387
imp 348 28617
all 28618
imp 28619 215
imp 28620 89
imp 28621 89
imp 348 28622
imp 28623 89
imp 28624 89
all 28625
imp 28626 89
ind 399
= 59 183
imp 28629 89
all 28630
imp 28631 89
imp 1635 28632
imp 348 28633
all 28634
imp 117 89
imp 28635 28636
imp 28637 89
imp 28638 89
imp 250 28639
imp 28640 89
spec 28625 208 3161
= 246 0
imp 28643 89
all 28644
imp 28645 89
spec 196 0 3161
spec 16079 1 16080
spec 16078 0 28648
mp 348 28649 3161
mp 1635 28650 3161
mp 28646 28647 28651
intro 28652
dne 28653
intro 28654
intro 28655
gen 28656
mp 28635 3161 28657
mp 117 28658 22996
intro 28659
mp 28638 28426 28660
intro 28661
mp 28641 28642 28662
intro 28663
mp 28627 28628 28664
= 8 663
imp 28666 89
all 28667
imp 28668 89
imp 28669 387
imp 348 28670
all 28671
imp 737 89
imp 28672 28673
imp 28674 89
imp 28675 89
imp 348 28676
imp 28677 89
imp 28678 89
all 28679
imp 28680 89
* 5 183
= 246 28682
imp 28683 89
all 28684
imp 28685 89
* 17 271
= 59 28687
imp 28688 89
all 28689
imp 28690 89
imp 28603 28691
imp 348 28692
all 28693
= 128 28682
imp 28695 89
all 28696
imp 28697 89
imp 28698 89
imp 28694 28699
imp 28700 89
imp 28701 89
imp 28686 28702
imp 28703 89
spec 28679 27976 3161
spec 355 1 3161
spec 354 6 28706
mp 348 28707 3161
spec 250 5 3161
mp 16418 28708 28709
mp 28686 3161 28710
imp 28548 89
= 70 163
imp 28713 89
all 28714
imp 28715 89
imp 14233 28716
spec 367 5 14548
spec 28717 183 28718
imp 481 533
imp 348 28720
spec 28721 1 3161
mp 348 28722 3161
spec 370 17 13178
spec 224 183 13176
mp 28603 28725 3161
mp 28712 28726 3161
mp 405 28724 28727
mp 383 28723 28728
mp 387 28719 28729
mp 28691 3161 28730
intro 28731
= 64 28682
spec 28689 5 3161
= 13708 28687
subst 2219 1 183 3161 3456
* 1 271
= 406 28737
spec 66 183 3161
spec 28738 5 28739
subst 28735 183 1 28736 28740
mp 28733 28734 28741
intro 28742
mp 28691 3161 28743
intro 28744
mp 28712 28732 28745
intro 28746
dne 28747
intro 28748
intro 28749
gen 28750
mp 28694 3161 28751
= 8 28682
imp 28753 89
all 28754
imp 28755 89
spec 19490 1 19491
spec 18430 27976 28757
mp 136 28758 3161
spec 378 1 3161
spec 377 6 28760
mp 16418 28761 28709
mp 28756 28759 28762
mp 28698 28752 28763
intro 28764
mp 28701 28711 28765
intro 28766
mp 28704 28705 28767
intro 28768
intro 28769
mp 136 3161 3161
intro 28771
intro 28772
mp 392 3161 28773
intro 28774
dne 28775
mp 136 28770 28776
intro 28777
mp 390 3161 3161
intro 28779
intro 28780
mp 392 3161 28781
intro 28782
dne 28783
mp 390 28778 28784
intro 28785
mp 393 3161 3161
intro 28787
intro 28788
mp 395 3161 28789
intro 28790
dne 28791
mp 393 28786 28792
intro 28793
mp 395 3161 22355
intro 28795
dne 28796
mp 348 28794 28797
intro 28798
mp 396 28799 3161
mp 28681 3161 28800
intro 28801
gen 28802
mp 398 3161 28803
intro 28804
dne 28805
intro 28806
gen 28807
mp 28616 28665 28808
gen 28809
mp 401 28599 28810
intro 28811
+ 14434 1
= 28813 69
imp 28814 89
all 28815
imp 28816 89
= 25 14434
imp 28818 89
all 28819
imp 28820 89
= 128 25111
imp 28822 89
all 28823
imp 28824 89
+ 25111 1
= 28826 5
imp 28827 89
all 28828
imp 28829 89
imp 28830 136
imp 28825 28831
spec 18431 24339 18432
spec 28832 59 28833
= 5 24339
spec 23697 24339 23698
= 1 14434
refl 24339
law 28838
subst 28837 24339 5 24361 28839
mp 28835 28836 28840
mp 28821 28834 28841
= 28826 163
imp 28843 89
all 28844
imp 28845 89
imp 348 28846
imp 15170 28847
= 162 1695
imp 28849 89
all 28850
imp 28851 89
imp 123 28852
imp 18486 28853
all 28854
= 15689 163
imp 28856 89
all 28857
imp 28858 89
imp 123 28859
imp 16122 28860
all 28861
all 28862
spec 172 5 3161
spec 28863 5 28864
spec 28855 51 28865
spec 28848 1 28866
mp 15166 28867 15188
mp 348 28868 3161
mp 28817 28842 28869
intro 28870
gen 28871
gen 28872
mp 379 28812 28873
intro 28874
+ 26759 1
= 28876 26757
imp 28877 89
all 28878
imp 28879 89
= 10991 18
imp 28881 89
all 28882
imp 28883 89
imp 28884 18428
all 28885
spec 181 5 3161
spec 28886 1 28887
spec 179 51 28888
= 184 26757
imp 28890 89
all 28891
imp 28892 89
= 28876 183
imp 28894 89
all 28895
imp 28896 89
+ 3468 1
= 28898 271
imp 28899 89
all 28900
imp 28901 89
= 28898 5
imp 28903 89
all 28904
imp 28905 89
imp 5522 28906
imp 28902 28907
= 3372 17
imp 28909 89
all 28910
imp 28911 89
= 3372 5
imp 28913 89
all 28914
imp 28915 89
imp 123 28916
imp 28912 28917
all 28918
spec 140 26757 3161
spec 28919 6 28920
spec 28908 3528 28921
= 26757 6
imp 26761 28906
spec 125 26757 3161
spec 28924 6 28925
subst 28548 6 3519 26774 28550
subst 26761 3519 6 28927 26758
mp 28923 28926 28928
mp 28897 28922 28929
= 7 26757
imp 28931 89
all 28932
imp 28933 89
imp 201 5522
imp 5482 28935
spec 5535 208 5536
spec 28936 3528 28937
mp 188 28938 3161
= 208 3528
imp 26784 201
spec 125 208 3161
spec 28941 3528 28942
subst 26787 3528 246 26786 26800
subst 26784 246 3528 28944 26802
mp 28940 28943 28945
mp 28934 28939 28946
mp 28893 28930 28947
mp 28880 28889 28948
intro 28949
gen 28950
gen 28951
mp 372 28875 28952
intro 28953
= 1697 466
imp 28955 89
all 28956
imp 28957 89
* 127 64
= 28959 69
spec 28956 64 3161
* 142 14388
= 28962 1
* 357 5
* 1695 17
= 28965 13708
refl 28964
law 28967
subst 28966 357 17 3161 28968
= 1 28965
spec 15045 5 15046
subst 28970 28964 28959 28971 28968
subst 28963 28964 69 28969 28972
mp 28960 28961 28973
intro 28974
mp 28958 3161 28975
intro 28976
gen 28977
mp 360 3161 28978
intro 28979
dne 28980
intro 28981
gen 28982
gen 28983
gen 28984
mp 369 28954 28985
intro 28986
+ 26329 1
= 28988 69
imp 28989 89
all 28990
imp 28991 89
= 246 26329
imp 28993 89
all 28994
imp 28995 89
= 28988 5
imp 28997 89
all 28998
imp 28999 89
imp 29000 348
imp 28996 29001
spec 16079 26329 16080
spec 29002 59 29003
= 51 26329
= 51 1
imp 29006 348
spec 125 51 3161
spec 29007 26329 29008
= 1 26329
refl 26329
law 29011
subst 29010 26329 51 26344 29012
mp 29005 29009 29013
mp 28996 29004 29014
= 28988 163
imp 29016 89
all 29017
imp 29018 89
imp 348 29019
imp 595 29020
= 23889 1695
imp 29022 89
all 29023
imp 29024 89
imp 123 29025
imp 477 29026
all 29027
spec 23904 5 23905
spec 29028 51 29029
spec 29021 1 29030
mp 344 29031 3161
mp 348 29032 3161
mp 28992 29015 29033
intro 29034
intro 29035
gen 29036
gen 29037
mp 356 28987 29038
intro 29039
= 0 259
imp 29041 89
all 29042
imp 29043 89
imp 29044 89
imp 257 29045
imp 29046 89
= 0 280
imp 29048 89
all 29049
imp 29050 89
imp 29051 89
imp 277 29052
imp 29053 89
= 17 142
imp 29055 289
imp 29055 89
imp 29057 206
imp 29058 89
imp 29056 29059
imp 29060 89
= 0 306
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
imp 304 29066
imp 29067 89
imp 29068 89
imp 29061 29069
imp 29070 89
imp 29071 89
imp 29054 29072
imp 29073 89
imp 29074 89
all 29075
imp 29076 89
imp 29077 89
all 29078
imp 29079 89
imp 270 29080
all 29081
imp 29082 89
imp 29047 29083
imp 29084 89
imp 29085 89
imp 29047 29086
imp 29087 89
imp 29088 89
all 29089
imp 29090 89
spec 337 0 3161
* 51 0
s 29093
= 246 29094
imp 29095 89
all 29096
imp 29097 89
* 1 29094
+ 29099 0
= 0 29100
imp 29101 89
all 29102
imp 29103 89
imp 29104 89
imp 29098 29105
imp 29106 89
* 271 0
s 29108
= 184 29109
imp 29110 89
all 29111
imp 29112 89
* 1 29109
+ 29114 17
= 0 29115
imp 29116 89
all 29117
imp 29118 89
imp 29119 89
imp 29113 29120
imp 29121 89
* 298 0
s 29123
= 297 29124
imp 29125 89
all 29126
imp 29127 89
* 1 29124
+ 29129 18
= 0 29130
imp 29131 89
all 29132
imp 29133 89
imp 29134 89
imp 29128 29135
imp 29136 89
imp 29137 89
imp 876 29138
imp 29139 89
imp 29140 89
imp 29122 29141
imp 29142 89
imp 29143 89
all 29144
imp 29145 89
imp 29146 89
all 29147
imp 29148 89
imp 270 29149
all 29150
imp 29151 89
imp 29107 29152
imp 29153 89
imp 29154 89
imp 29107 29155
imp 29156 89
spec 29089 0 3161
spec 250 29093 3161
mp 29098 3161 29159
* 0 29094
+ 29161 0
= 0 29162
spec 29102 0 3161
= 1 29162
= 29162 1
= 29162 6351
= 29161 1
* 0 51
spec 49 51 3161
= 29161 48
= 29094 208
mul0 51
law 29173
refl 29094
law 29175
subst 29172 29093 0 29174 29176
refl 29161
law 29178
subst 29171 29094 51 29177 29179
subst 29168 29169 0 29170 29180
refl 29162
law 29182
subst 29167 29161 0 29181 29183
subst 29166 5729 0 5731 29184
subst 29165 29162 0 29185 29183
mp 29163 29164 29186
intro 29187
mp 29104 29160 29188
intro 29189
mp 29107 3161 29190
mp 29151 29191 25863
intro 29192
mp 29154 29191 29193
intro 29194
mp 29157 29158 29195
intro 29196
mp 29091 29092 29197
intro 29198
gen 29199
mp 340 29040 29200
intro 29201
gen 16424
mp 251 29202 29203
intro 29204
imp 132 89
= 236 235
= 235 14891
imp 29208 870
imp 26730 29209
= 14891 236
imp 29211 2011
imp 18428 29212
all 29213
spec 241 5 3161
spec 29214 17 29215
spec 29210 1 29216
imp 28673 481
spec 221 17 3161
spec 29218 5 29219
mp 29206 29220 3161
mp 492 29217 29221
* 127 6
= 1 29223
refl 235
law 29225
subst 29224 235 236 3161 29226
mp 29207 29222 29227
subst 1868 5 17 29228 3369
mp 37 3161 29229
intro 29230
= 14891 235
imp 29232 11449
imp 147 29233
* 142 208
= 29235 236
imp 29236 15904
imp 19171 29237
all 29238
spec 241 17 3161
spec 29239 5 29240
spec 29234 1 29241
mp 132 29242 3161
mp 237 29243 3161
mp 37 3161 29244
intro 29245
mp 29206 29231 29246
intro 29247
dne 29248
intro 29249
gen 29250
gen 29251
gen 29252
mp 245 29205 29253
intro 29254
= 27976 0
= 142 143
= 1 11938
refl 11951
law 29259
subst 29258 11951 127 11955 29260
subst 29257 0 1 16397 29261
subst 11450 128 17 3161 29262
intro 29263
= 28544 0
= 24956 0
imp 29266 206
spec 233 64 3161
spec 29267 1 29268
+ 14388 5
= 29270 1
= 1 28682
mulS 1 5
law 29273
refl 27976
law 29275
subst 29272 27976 28544 29274 29276
subst 29271 27976 0 3161 29277
mp 29265 29269 29278
mp 206 29264 29279
intro 29280
+ 29223 27976
+ 29223 0
= 29282 29283
+ 1 28682
= 29285 6351
= 28682 0
imp 29286 29287
+ 1 28687
= 29289 13
= 28687 5
imp 29290 29291
all 29292
spec 46 27976 3161
spec 29293 0 29294
spec 29288 29223 29295
* 142 183
+ 29297 28682
= 29298 1
* 128 6
* 10990 183
= 29301 1
* 17 6
* 127 183
= 29304 1
+ 29297 0
= 1 29306
add0 29223
law 29308
refl 29283
law 29310
subst 29307 29283 29223 29309 29311
= 1 29297
refl 29223
law 29314
subst 29313 29223 29303 3161 29315
subst 29305 29223 29283 29312 29316
* 1 183
= 29301 29318
refl 29300
law 29320
subst 29319 128 17 3161 29321
subst 29302 29303 29283 29317 29322
+ 14636 127
+ 64 29324
+ 1 29325
= 1 29301
* 17187 3519
* 17939 26741
= 29329 1
+ 1 64
+ 29331 29324
+ 27023 1
+ 5 24956
= 29333 29334
spec 22 64 24289
spec 29335 29324 29336
* 1 3519
* 127 3519
+ 29338 29339
* 5 26741
* 142 26741
+ 29341 29342
= 29343 1
+ 29331 29339
+ 27023 29342
= 29346 29333
= 29342 1
+ 127 14636
spec 3473 14636 3474
+ 25111 163
+ 14470 161
= 29352 1
+ 127 163
+ 142 161
= 29355 143
refl 29354
law 29357
subst 29356 163 14636 14939 29358
= 29352 27322
spec 53 127 3161
refl 29351
law 29362
subst 29360 25111 127 29361 29363
subst 29353 29354 29349 29359 29364
* 142 246
+ 14470 1697
= 29366 29367
spec 27093 51 27094
spec 29368 5 29369
subst 29348 29351 29349 29365 29370
subst 29348 29349 29324 29350 29371
refl 29345
law 29373
subst 29347 29339 29324 29372 29374
+ 1 29342
= 29343 29376
= 29341 1
+ 52 64
+ 24339 14388
+ 1 14388
= 29380 29381
refl 29379
law 29383
subst 29382 52 1 24397 29384
spec 24404 5 24405
subst 29378 29379 29331 29385 29386
refl 29340
law 29388
subst 29377 29338 29331 29387 29389
subst 29344 29345 29332 29375 29390
* 17939 1
+ 59 1697
= 29392 29393
spec 79 127 24415
spec 29394 3519 29395
subst 29330 29340 29332 29391 29396
subst 29330 29332 29326 29337 29397
* 17187 6
* 17939 183
= 29400 29392
refl 29399
law 29402
subst 29401 6 3519 26774 29403
subst 29319 128 17187 17960 29321
subst 29302 29399 29328 29404 29405
subst 29302 29328 29326 29398 29406
subst 29327 29300 29326 29407 29321
+ 29324 29331
+ 2137 142
+ 29410 27023
= 29411 1
+ 64 127
+ 1 29413
+ 14636 29414
+ 14388 142
+ 5 29416
+ 2137 29417
= 29418 1
+ 14636 29413
+ 1 29420
+ 2137 29416
+ 5 29422
= 29423 8
+ 2137 24956
+ 14388 26213
= 29425 29426
spec 27214 64 27215
spec 29427 127 29428
refl 29421
law 29430
subst 29424 29420 29325 29429 29431
spec 27214 1 27215
spec 26215 29413 29433
subst 29419 29421 29326 29432 29434
+ 127 29331
+ 14636 29436
+ 142 27023
+ 2137 29438
= 29439 26213
= 29438 1
+ 127 64
+ 1 29442
+ 142 14388
+ 5 29444
= 29445 8
spec 3473 64 3474
refl 29443
law 29448
subst 29446 29442 29413 29447 29449
spec 10851 64 10891
subst 29441 29443 29414 29450 29451
refl 29437
law 29453
subst 29440 29436 29414 29452 29454
+ 29410 1
+ 2137 143
= 29456 29457
+ 1788 5
+ 29459 1
= 29460 27211
all 29461
spec 23 14636 3161
spec 29462 127 29463
spec 29458 29331 29464
subst 29412 29437 29415 29455 29465
subst 29412 29415 29326 29435 29466
+ 29324 27976
+ 29410 28682
= 29469 29456
= 28682 1
= 28682 59
subst 29472 6 3519 26774 29276
subst 29471 29338 29331 29387 29473
refl 29468
law 29475
subst 29470 27976 29331 29474 29476
= 29298 29285
= 29297 1
= 29297 1697
subst 29480 6 3519 26774 29315
subst 29479 29339 29324 29372 29481
refl 29282
law 29483
subst 29478 29223 29324 29482 29484
subst 29299 29468 29409 29477 29485
subst 29299 29409 29326 29467 29486
subst 29299 29326 29300 29408 29487
subst 29299 29300 29283 29323 29488
mp 29284 29296 29489
mp 29256 29281 29490
mp 11449 3161 29491
intro 29492
gen 29493
mp 131 3161 29494
intro 29495
dne 29496
intro 29497
intro 29498
gen 29499
gen 29500
gen 29501
mp 242 29255 29502
intro 29503
+ 5 208
= 29505 0
= 208 0
imp 29506 29507
imp 232 29508
all 29509
= 6351 0
imp 29511 16377
ind 232
mp 29512 29513 16393
= 9 0
nz 8
law 29516
= 296 1
+ 17 6
= 1 29519
addS 5 1
law 29521
refl 29505
law 29523
subst 29520 29505 9 29522 29524
subst 29518 29505 0 3161 29525
mp 29515 29517 29526
intro 29527
dne 29528
intro 29529
intro 29530
gen 29531
mp 29510 29514 29532
gen 29533
mp 234 29504 29534
intro 29535
spec 5535 1 5536
spec 13078 5 29537
spec 13162 1 13163
mp 123 29539 3161
mp 202 29540 3161
mp 201 29538 29541
mp 219 29542 3161
mp 5509 5510 29543
intro 29544
dne 29545
intro 29546
intro 29547
gen 29548
gen 29549
mp 230 29536 29550
intro 29551
mp 207 28291 3161
spec 14235 1 3161
+ 663 5
= 29555 1
= 1 148
refl 150
law 29558
subst 29557 150 17 3161 29559
subst 1848 17 150 29560 6318
= 29555 143
+ 51 17187
+ 127 208
+ 142 6
= 1 29565
= 29565 1
+ 127 246
+ 142 3519
= 29569 1
+ 51 128
+ 51 10990
= 29572 246
refl 29571
law 29574
subst 29573 128 17187 17960 29575
spec 3481 1 3488
subst 29570 29571 29563 29576 29577
= 29565 143
refl 29564
law 29580
subst 29579 208 246 26802 29581
subst 29567 29568 29563 29578 29582
subst 29566 29564 29563 29583 29581
+ 3460 1
+ 3514 5
= 29586 1
spec 3518 1 3525
subst 29587 29571 29563 29576 29588
= 29555 13
refl 767
law 29591
subst 29590 271 3460 25270 29592
subst 29556 29585 29563 29589 29593
subst 29556 29563 29564 29584 29594
subst 29562 208 5 17658 29595
subst 29556 150 17 29561 29596
mp 3099 29554 29597
intro 29598
mp 14237 3161 29599
intro 29600
gen 29601
mp 211 29553 29602
intro 29603
dne 29604
mp 3102 3161 29605
intro 29606
= 127 128
subst 29608 0 1 16397 18552
subst 3219 25 5 3161 29609
mp 37 3161 29610
intro 29611
dne 29612
mp 3102 3161 29613
intro 29614
mp 207 29607 29615
intro 29616
dne 29617
mp 3102 3161 29618
intro 29619
gen 29620
mp 122 3161 29621
intro 29622
dne 29623
intro 29624
intro 29625
gen 29626
gen 29627
mp 226 29552 29628
intro 29629
imp 201 89
= 8 183
imp 29632 89
all 29633
imp 29634 89
imp 29631 29635
all 29636
imp 221 29637
all 29638
imp 112 89
imp 29640 1635
all 29641
ind 221
mp 112 3161 16330
intro 29644
dne 29645
intro 29646
gen 29647
mp 29642 29643 29648
spec 190 1 3161
spec 189 17 29650
spec 29218 1 3161
imp 737 16102
spec 190 17 3161
spec 29653 1 29654
mp 136 29655 3161
subst 5532 208 5 17658 29656
mp 3102 3161 29657
intro 29658
mp 391 29652 29659
mp 383 29651 29660
subst 28669 208 5 17658 29661
mp 15197 3161 29662
intro 29663
gen 29664
mp 211 29553 29665
intro 29666
dne 29667
mp 29635 3161 29668
intro 29669
spec 112 6 3161
subst 28603 0 1 16397 29671
mp 29635 3161 29672
intro 29673
mp 207 29670 29674
intro 29675
dne 29676
intro 29677
gen 29678
intro 29679
gen 29680
mp 29639 29649 29681
mp 222 29630 29682
intro 29683
imp 29507 89
= 6 208
imp 29686 89
all 29687
imp 29688 89
imp 29685 29689
imp 213 29690
all 29691
imp 16377 89
= 0 208
imp 29694 89
all 29695
imp 29696 89
imp 29693 29697
ind 213
mp 16377 3161 15301
intro 29700
dne 29701
intro 29702
mp 29698 29699 29703
= 208 208
spec 29687 1 3161
refl 208
law 29707
mp 29705 29706 29708
intro 29709
intro 29710
intro 29711
gen 29712
mp 29692 29704 29713
mp 214 29684 29714
intro 29715
mp 201 29538 3161
spec 125 1 3161
spec 124 5 29718
subst 1868 5 1 3161 3369
mp 2219 29719 29720
mp 219 29717 29721
mp 5509 5510 29722
intro 29723
intro 29724
gen 29725
gen 29726
mp 205 29716 29727
intro 29728
nz 1
law 29730
= 29505 18656
+ 1 6
= 29733 6351
= 6 0
imp 29734 29735
+ 1 183
= 29737 13
= 183 5
imp 29738 29739
all 29740
spec 46 208 3161
spec 29741 0 29742
spec 29736 5 29743
= 29519 1
subst 26740 5 18656 18662 3161
+ 17 3519
= 29747 1
+ 17 246
= 29749 26750
spec 11096 51 11097
spec 29750 1 29751
subst 29748 3521 26737 26748 29752
= 29519 25
subst 29754 208 246 26802 29524
subst 29745 25720 26737 29753 29755
subst 29745 26737 7 26779 29756
subst 29745 7 18656 29746 29757
mp 29732 29744 29758
mp 29507 29731 29759
mp 89 3161 29760
intro 29761
gen 29762
mp 194 3161 29763
intro 29764
dne 29765
intro 29766
gen 29767
mp 197 29729 29768
intro 29769
spec 5480 1 3161
+ 271 5
= 29772 208
subst 1868 5 25 18249 3369
= 29772 1
+ 51 42
s 25
= 1 21328
= 21328 1
+ 42 51
+ 1754 51
= 29781 1
+ 1 26741
spec 25721 17 25723
+ 1 26759
+ 5 3468
= 29786 8
refl 29785
law 29788
subst 29787 26759 26741 27158 29789
= 18369 10860
spec 22 17 24289
spec 29791 51 29792
subst 29782 29785 29783 29790 29793
subst 29782 29783 29776 29784 29794
s 42
= 1 29781
+ 42 0
s 29798
+ 1754 0
s 29800
= 29801 208
add0 42
law 29803
refl 29799
law 29805
subst 29802 29798 42 29804 29806
addS 42 0
law 29808
subst 29782 29799 29796 29807 29809
refl 29780
law 29811
subst 29797 29780 29796 29810 29812
= 21328 208
refl 29777
law 29815
subst 29814 25 42 17190 29816
subst 29779 29796 29780 29813 29817
subst 29779 29780 29776 29795 29818
subst 29778 29777 29776 29819 29816
+ 3460 5
= 29821 1
+ 51 150
= 29823 246
refl 26750
law 29825
subst 29824 25 42 17190 29826
= 29585 29571
spec 3523 17 3524
spec 29828 1 29829
subst 29822 26750 29776 29827 29830
= 29772 13
refl 184
law 29833
subst 29832 183 26741 27171 29834
subst 29775 26749 29776 29831 29835
subst 29775 29776 29777 29820 29836
subst 29773 25 5 29774 29837
mp 185 29771 29838
intro 29839
mp 5482 3161 29840
intro 29841
gen 29842
mp 122 3161 29843
intro 29844
dne 29845
intro 29846
gen 29847
gen 29848
mp 191 29770 29849
intro 29850
spec 145 1 3161
+ 128 5
= 29853 18
= 10991 128
= 10990 127
imp 29855 29856
= 18497 8
= 18209 5
imp 29858 29859
all 29860
spec 40 128 3161
spec 29861 17 29862
spec 29857 5 29863
+ 10990 17
= 29865 1
+ 1 1754
= 7066 1
+ 1668 5
= 29869 1
+ 5 17187
spec 32 127 11098
+ 17 10990
= 29873 25
refl 10860
law 29875
subst 29874 128 17187 17960 29876
= 18378 10884
spec 11170 127 11171
spec 29878 1 29879
subst 29870 10860 29871 29877 29880
subst 29870 29871 29867 29872 29881
= 7066 13
refl 174
law 29884
subst 29883 150 1754 17466 29885
subst 29868 18369 29867 29882 29886
subst 11448 174 29867 29887 29885
+ 17187 5
+ 17939 17
= 29890 1
+ 1 150
+ 5 148
= 29893 8
refl 29892
law 29895
subst 29894 150 1754 17466 29896
+ 17939 1
= 29898 10850
spec 22 127 24289
spec 29899 5 29900
subst 29891 29892 29867 29897 29901
= 29865 42
refl 29853
law 29904
subst 29903 128 17187 17960 29905
subst 29866 29889 29867 29902 29906
subst 29866 29867 174 29888 29907
subst 29866 174 18 3161 29908
mp 29854 29864 29909
mp 129 29852 29910
intro 29911
mp 147 3161 29912
intro 29913
gen 29914
mp 177 3161 29915
intro 29916
dne 29917
intro 29918
gen 29919
gen 29920
gen 29921
mp 182 29851 29922
intro 29923
+ 12633 1
= 29925 161
imp 29926 89
all 29927
imp 29928 89
+ 13241 1
= 29930 12633
imp 29931 89
all 29932
imp 29933 89
+ 14636 1697
+ 12633 29935
= 29936 161
spec 29932 29935 3161
+ 2137 64
+ 13241 29939
= 29940 14525
= 1 9679
refl 577
law 29943
subst 29942 577 142 3161 29944
subst 2428 142 577 29945 5716
* 9679 5
+ 2137 29947
+ 13241 29948
* 9679 1
= 29949 29950
= 1 10990
refl 128
law 29953
subst 29952 128 17 3161 29954
subst 1848 17 128 29955 6318
= 29949 1
+ 14636 1788
+ 14910 29958
+ 64 29959
* 577 128
* 9679 10990
= 1 29962
= 29962 1
* 18140 17187
* 11088 17939
= 29966 1
+ 64 14636
+ 14910 1788
+ 29968 29969
+ 14388 2137
+ 16937 14604
+ 29971 29972
= 29973 1
+ 14636 29969
+ 64 29975
+ 2137 29972
+ 14388 29977
= 29978 24956
+ 2137 18821
+ 16937 26213
= 29980 29981
spec 27214 14910 27215
spec 29982 1788 29983
refl 29976
law 29985
subst 29979 29975 29959 29984 29986
+ 29971 1
= 29988 29426
spec 25058 14636 25059
spec 29989 29969 29990
subst 29974 29976 29960 29987 29991
* 5 17187
* 278 17187
+ 29993 29994
* 17 17939
* 614 17939
+ 29996 29997
= 29998 1
+ 29968 29994
+ 29971 29997
= 30001 29988
= 29997 1
+ 1672 12633
+ 1789 13241
= 30005 1
+ 14910 12633
+ 16937 13241
= 30008 18821
spec 18842 127 18843
refl 30007
law 30011
subst 30009 12633 1788 30010 30012
+ 1 13241
= 30005 30014
refl 30004
law 30016
subst 30015 1672 14910 18844 30017
subst 30006 30007 29969 30013 30018
* 614 8
+ 1789 1792
= 30020 30021
spec 19414 1 19415
spec 30022 127 30023
subst 30003 30004 29969 30019 30024
refl 30000
law 30026
subst 30002 29994 29969 30025 30027
+ 1 29997
= 29998 30029
= 29996 1
+ 59 14636
+ 69 2137
= 30033 27045
refl 30032
law 30035
subst 30034 59 64 13711 30036
spec 24352 1 24353
spec 72 127 30038
subst 30031 30032 29968 30037 30039
refl 29995
law 30041
subst 30030 29993 29968 30040 30042
subst 29999 30000 29970 30028 30043
* 11088 1
+ 70 1792
= 30045 30046
* 150 1
+ 357 59
= 30048 30049
all 30050
spec 80 5 3161
spec 30051 278 30052
spec 30047 17187 30053
subst 29967 29995 29970 30044 30054
subst 29967 29970 29960 29992 30055
* 18140 128
* 11088 10990
= 30058 30045
refl 30057
law 30060
subst 30059 128 17187 17960 30061
* 1 10990
= 29962 30063
spec 17257 5 17258
refl 29961
law 30066
subst 30064 577 18140 30065 30067
subst 29964 30057 29965 30062 30068
subst 29964 29965 29960 30056 30069
subst 29963 29961 29960 30070 30067
+ 14910 14636
+ 64 30072
+ 1788 30073
+ 16937 2137
+ 14388 30075
+ 14604 30076
= 30077 1
+ 1788 30072
+ 64 30079
+ 14604 30075
+ 14388 30081
= 30082 24956
= 30081 1
+ 1788 14636
+ 14910 30085
+ 14604 2137
+ 16937 30087
= 30088 18821
+ 1 14604
= 18107 30090
spec 15 1788 3161
spec 30091 14636 30092
refl 30086
law 30094
subst 30089 30085 29958 30093 30095
+ 14604 18821
+ 16937 18107
= 30097 30098
+ 14708 8
+ 14708 1
+ 5 30101
= 30100 30102
all 30103
spec 34 1788 3161
spec 30104 14910 30105
spec 30099 14636 30106
subst 30084 30086 29959 30096 30107
refl 30080
law 30109
subst 30083 30079 29959 30108 30110
+ 14604 24956
+ 14388 18107
= 30112 30113
spec 30104 64 30105
spec 30114 30072 30115
subst 30078 30080 29960 30111 30116
* 577 1
+ 14636 30118
+ 1788 30119
+ 14604 29948
= 30121 18107
= 29948 1
+ 64 14910
+ 14636 30124
+ 14388 16937
+ 2137 30126
= 30127 1
+ 14636 14910
+ 64 30129
+ 2137 16937
+ 14388 30131
= 30132 24956
spec 27046 14910 27047
refl 30130
law 30135
subst 30133 30129 30072 30134 30136
spec 29427 14910 29428
subst 30128 30130 30073 30137 30138
= 29948 26213
= 29947 1
* 18140 1
* 11088 5
= 30143 1
+ 59 1672
+ 69 1789
= 30146 1
+ 64 1672
+ 14388 1789
= 30149 24956
refl 30148
law 30151
subst 30150 1672 14910 18844 30152
= 30146 19383
refl 30145
law 30155
subst 30154 59 64 13711 30156
subst 30147 30148 30124 30153 30157
spec 30047 1 30053
subst 30144 30145 30124 30158 30159
= 29947 64
refl 30118
law 30162
subst 30161 577 18140 30065 30163
subst 30141 30142 30124 30160 30164
refl 30119
law 30166
subst 30140 30118 30124 30165 30167
subst 30123 30125 30073 30139 30168
refl 30120
law 30170
subst 30122 30119 30073 30169 30171
+ 1 29948
= 29949 30173
+ 12633 30119
refl 30175
law 30176
subst 30174 12633 1788 30010 30177
subst 29957 30120 30074 30172 30178
subst 29957 30074 29960 30117 30179
subst 29957 29960 29961 30071 30180
subst 29951 128 17 29956 30181
subst 29941 577 142 29946 30182
mp 29937 29938 30183
intro 30184
mp 29934 3161 30185
intro 30186
gen 30187
mp 131 3161 30188
intro 30189
dne 30190
mp 29929 3161 30191
intro 30192
gen 30193
mp 146 3161 30194
intro 30195
dne 30196
intro 30197
intro 30198
gen 30199
gen 30200
gen 30201
gen 30202
mp 173 29924 30203
intro 30204
+ 7068 1
= 30206 148
imp 30207 89
all 30208
imp 30209 89
+ 7864 1
= 30211 7068
imp 30212 89
all 30213
imp 30214 89
+ 7068 8
= 30216 148
spec 30213 8 3161
+ 7864 18
= 30219 17187
= 30219 9680
= 30219 1
+ 5 18778
+ 1 30223
+ 577 128
+ 9679 10990
= 1 30226
= 30226 1
+ 18140 17187
+ 11088 17939
= 30230 1
+ 1 18778
+ 5 30232
spec 32 18778 11098
+ 278 17187
+ 5 30235
+ 614 17939
+ 17 30237
= 30238 25
= 30237 1
+ 1 7068
+ 5 7864
= 30242 8
spec 17257 127 17258
refl 30241
law 30245
subst 30243 7068 18778 30244 30246
all 10927
spec 34 278 3161
spec 30248 1 30249
spec 17144 127 30250
subst 30240 30241 30232 30247 30251
refl 30236
law 30253
subst 30239 30235 30232 30252 30254
= 11180 11186
spec 11170 278 11171
spec 30256 17187 30257
subst 30231 30236 30233 30255 30258
subst 30231 30233 30224 30234 30259
+ 18140 128
+ 11088 10990
= 30262 11180
refl 30261
law 30264
subst 30263 128 17187 17960 30265
+ 1 10990
= 30226 30267
refl 30225
law 30269
subst 30268 577 18140 30065 30270
subst 30228 30261 30229 30266 30271
subst 30228 30229 30224 30260 30272
subst 30227 30225 30224 30273 30270
+ 18778 13
+ 18788 10831
= 30276 1
+ 1 18140
+ 127 30278
+ 5 11088
+ 142 30280
= 30281 1
+ 127 18140
+ 1 30283
+ 142 11088
+ 5 30285
= 30286 8
spec 10885 278 10886
refl 30284
law 30289
subst 30287 30283 30223 30288 30290
spec 10851 18140 10891
subst 30282 30284 30224 30291 30292
+ 278 13
+ 127 30294
+ 614 10831
+ 142 30296
= 30297 143
= 30296 1
+ 1 577
+ 5 9679
= 30301 8
refl 30300
law 30303
subst 30302 577 18140 30065 30304
spec 17144 5 30250
subst 30299 30300 30278 30305 30306
refl 30295
law 30308
subst 30298 30294 30278 30307 30309
+ 18788 1
+ 142 3311
= 30311 30312
spec 10978 278 10979
spec 30313 13 30314
subst 30277 30295 30279 30310 30315
subst 30277 30279 30224 30293 30316
+ 18778 8
+ 18788 18
= 30319 30311
refl 30318
law 30321
subst 30320 8 13 11004 30322
= 30219 11008
refl 30216
law 30325
subst 30324 7068 18778 30244 30326
subst 30222 30318 30275 30323 30327
subst 30222 30275 30224 30317 30328
subst 30222 30224 30225 30274 30329
subst 30221 128 17 29956 30330
subst 30220 577 142 29946 30331
mp 30217 30218 30332
intro 30333
mp 30215 3161 30334
intro 30335
gen 30336
mp 131 3161 30337
intro 30338
dne 30339
mp 30210 3161 30340
intro 30341
gen 30342
mp 146 3161 30343
intro 30344
dne 30345
intro 30346
intro 30347
gen 30348
gen 30349
gen 30350
gen 30351
mp 160 30205 30352
intro 30353
= 10849 17
spec 16120 8 3161
+ 278 18
= 30357 1
= 30357 13
= 1 18209
subst 30360 10990 127 3161 22025
subst 2235 127 10990 30361 5839
+ 1 17939
+ 18209 5
= 1 30364
= 30364 1
+ 18390 5
= 30367 1
+ 5 3472
spec 32 142 11098
+ 17 577
= 30371 25
refl 10850
law 30373
subst 30372 143 3472 18152 30374
+ 17 3483
= 18391 30376
spec 11170 142 11171
spec 30377 1 30378
subst 30368 10850 30369 30375 30379
subst 30368 30369 30363 30370 30380
= 30364 13
spec 16929 5 16930
refl 10991
law 30384
subst 30382 10990 17939 30383 30385
subst 30366 29898 30363 30381 30386
subst 30365 10991 30363 30387 30385
+ 142 13
+ 278 10831
= 30390 1
+ 5 18209
= 30392 8
refl 30267
law 30394
subst 30393 10990 17939 30383 30395
spec 17145 1 17146
spec 3485 5 30397
subst 30391 30267 30363 30396 30398
= 30357 3483
refl 10849
law 30401
subst 30400 8 13 11004 30402
subst 30358 30389 30363 30399 30403
subst 30358 30363 10991 30388 30404
subst 30359 10990 127 30362 30405
subst 30358 128 17 29956 30406
mp 30355 30356 30407
intro 30408
mp 16122 3161 30409
intro 30410
gen 30411
mp 131 3161 30412
intro 30413
dne 30414
mp 18428 3161 30415
intro 30416
gen 30417
mp 131 3161 30418
intro 30419
dne 30420
intro 30421
intro 30422
gen 30423
gen 30424
gen 30425
mp 141 30354 30426
intro 30427
= 18656 1
spec 121 0 3161
= 18542 1
subst 30431 5 1 3161 18659
mp 30429 30430 30432
intro 30433
intro 30434
gen 30435
gen 30436
mp 126 30428 30437
intro 30438
= 3528 208
spec 115 51 3161
= 1 6
subst 30442 208 246 26802 29708
subst 26788 246 208 30443 26786
mp 30440 30441 30444
intro 30445
gen 30446
mp 118 30439 30447
intro 30448
spec 110 1 3161
mp 3 30450 15834
intro 30451
gen 30452
mp 113 30449 30453
intro 30454
= 6351 1
spec 105 0 3161
mp 30456 30457 26792
intro 30458
gen 30459
mp 108 30455 30460
intro 30461
* 1 0
= 30463 0
spec 100 0 3161
mul0 1
law 30466
mp 30464 30465 30467
intro 30468
gen 30469
mp 103 30462 30470
intro 30471
spec 95 1 3161
mp 56 30473 24852
intro 30474
gen 30475
mp 98 30472 30476
intro 30477
spec 90 51 3161
mp 53 30479 24397
intro 30480
gen 30481
mp 93 30478 30482
intro 30483
* 69 208
* 17 236
= 30485 30486
imp 84 30487
all 30488
* 59 0
* 5 30463
= 30490 30491
ind 84
* 69 0
= 30494 1
= 15629 70
= 1 16379
refl 30463
law 30498
subst 30497 30463 0 30467 30499
refl 16379
law 30501
subst 30496 0 30463 30500 30502
= 1 15629
mul0 5
law 30505
subst 30504 16379 0 30506 30502
subst 13929 16379 30491 30503 30507
mul0 59
law 30509
subst 30495 0 30491 30508 30510
mp 30492 30493 30511
* 466 6
= 30513 1
+ 82 69
* 466 5
+ 30516 466
= 30517 1
+ 83 69
+ 27455 466
= 30520 1
+ 59 5
* 17 30522
+ 69 17
* 127 30524
= 30525 357
= 1 29303
mulS 5 1
law 30528
refl 236
law 30530
subst 30527 236 30522 30529 30531
refl 30523
law 30533
subst 30526 30522 236 30532 30534
= 1 30525
* 127 1833
+ 27455 357
= 30537 30538
spec 17955 59 17956
spec 30539 5 30540
subst 30536 30523 30519 30541 30534
subst 30521 30523 30486 30535 30542
= 30517 26553
refl 30515
law 30545
subst 30544 82 83 3161 30546
subst 30518 30519 30486 30543 30547
mulS 69 1
law 30549
subst 30514 30515 30486 30548 30550
intro 30551
gen 30552
mp 30489 30512 30553
gen 30554
gen 30555
mp 87 30484 30556
intro 30557
* 1727 5
= 30559 1
* 1 18
* 5 1727
= 30562 1
+ 13708 64
+ 14636 14388
= 30565 1
+ 70 64
+ 163 14388
= 30568 15590
spec 66 1 3161
spec 65 5 30570
refl 30567
law 30572
subst 30569 64 59 30571 30573
= 30565 29381
spec 65 17 30570
refl 30564
law 30577
subst 30575 13708 70 30576 30578
subst 30566 30567 77 30574 30579
* 5 128
+ 14636 59
= 30581 30582
spec 73 17 24389
spec 30583 5 30584
subst 30563 30564 77 30580 30585
* 1727 1
* 1 1727
= 30587 30588
spec 66 18 3161
spec 30589 1 30590
subst 30560 30561 77 30586 30591
gen 30592
gen 30593
gen 30594
mp 81 30558 30595
intro 30596
* 17 29505
+ 69 235
= 30598 30599
imp 72 30600
all 30601
* 5 6351
+ 59 16379
= 30603 30604
ind 72
* 17 18656
= 30607 1
= 69 1
+ 59 0
+ 69 0
= 30611 1833
refl 30610
law 30613
subst 30612 0 16379 30507 30614
= 1 30611
add0 59
law 30617
subst 30616 30610 59 30618 30614
subst 30609 30610 30604 30615 30619
= 30607 70
refl 30603
law 30622
subst 30621 6351 1 26792 30623
subst 30608 59 30604 30620 30624
mp 30605 30606 30625
* 127 29519
= 30627 1
* 17 9
* 127 296
= 30630 1
+ 68 17
* 127 18
+ 30633 127
= 30634 1
+ 71 17
+ 466 163
+ 30637 127
= 30638 1
+ 70 17
+ 69 30640
+ 163 127
+ 466 30642
= 30643 1969
mulS 17 1
law 30645
subst 29224 235 30640 30646 29226
refl 30641
law 30648
subst 30644 30640 235 30647 30649
+ 30637 1
+ 466 15590
= 30651 30652
+ 15889 1
+ 2000 8
= 30654 30655
all 30656
spec 23 69 3161
spec 30657 70 30658
spec 30653 17 30659
subst 30639 30641 30599 30650 30660
= 30634 17187
refl 30632
law 30663
subst 30662 68 71 3161 30664
subst 30635 30636 30599 30661 30665
mulS 17 8
law 30667
subst 30631 30632 30599 30666 30668
= 30627 357
refl 30598
law 30671
subst 30670 29505 9 29522 30672
subst 30628 30629 30599 30669 30673
intro 30674
gen 30675
mp 30602 30626 30676
gen 30677
gen 30678
mp 75 30597 30679
intro 30680
= 236 28309
imp 65 30682
all 30683
= 30463 48
ind 65
= 16379 1
= 1 15837
spec 49 1 3161
refl 48
law 30690
subst 30688 48 0 30689 30691
subst 30687 0 48 30692 30467
mp 30685 30686 30693
= 29303 1
= 30524 1
+ 64 5
* 6 17
= 1 30698
spec 62 1 3161
spec 61 5 30700
refl 28309
law 30702
subst 30699 28309 30697 30701 30703
= 30524 42
refl 30522
law 30706
subst 30705 59 64 3161 30707
subst 30696 30697 28309 30704 30708
subst 30695 30522 28309 30709 30529
intro 30710
gen 30711
mp 30684 30694 30712
gen 30713
mp 67 30681 30714
intro 30715
* 6 208
+ 236 208
= 30717 30718
imp 61 30719
all 30720
+ 30463 0
= 28427 30722
ind 61
= 28431 1
+ 16379 0
= 1 30726
add0 30463
law 30728
refl 30722
law 30730
subst 30727 30722 30463 30729 30731
subst 13929 30463 30722 30732 30500
subst 30725 0 30722 30733 28435
mp 30723 30724 30734
* 183 6
= 30736 1
+ 16139 183
= 30738 1
+ 60 6
+ 69 5
+ 30741 183
= 30742 1
+ 60 5
s 30744
+ 30741 17
s 30746
= 30747 1
+ 30522 1
s 30749
+ 30524 5
s 30751
= 30752 1
+ 30522 208
+ 30524 6
= 30755 29733
refl 30754
law 30757
subst 30756 30522 236 30532 30758
= 1 30755
addS 30522 1
law 30761
subst 30760 30754 30750 30762 30758
subst 30753 30754 30718 30759 30763
= 30747 208
+ 30741 1
+ 1833 5
= 30766 30767
+ 560 1
+ 1969 5
= 30769 30770
all 30771
spec 29 59 3161
spec 30772 1 30773
spec 30768 5 30774
refl 30745
law 30776
subst 30765 30744 30749 30775 30777
subst 30748 30750 30718 30764 30778
addS 60 5
law 30780
subst 30743 30745 30718 30779 30781
= 30738 29737
subst 30783 58 60 3161 28557
subst 30739 30740 30718 30782 30784
mulS 6 1
law 30786
subst 30737 28555 30718 30785 30787
intro 30788
gen 30789
mp 30721 30735 30790
gen 30791
mp 63 30716 30792
intro 30793
* 51 208
= 30795 208
imp 56 30796
all 30797
= 29093 0
ind 56
mp 30799 30800 29174
* 51 6
= 30802 1
+ 55 51
+ 252 51
= 30805 1
+ 55 0
s 30807
+ 252 0
s 30809
= 30810 1
s 55
= 253 208
refl 30812
law 30814
subst 30813 55 1 3161 30815
= 30810 208
add0 55
law 30818
refl 30808
law 30820
subst 30817 30807 55 30819 30821
subst 30811 30812 208 30816 30822
addS 55 0
law 30824
subst 30806 30808 208 30823 30825
mulS 51 1
law 30827
subst 30803 30804 208 30826 30828
intro 30829
gen 30830
mp 30798 30801 30831
mp 57 30794 30832
intro 30833
= 24339 1
+ 30463 1
+ 16379 5
= 30837 1
= 30837 13
refl 30836
law 30840
subst 30839 30463 0 30467 30841
subst 30838 2 1 15834 30842
mulS 1 0
law 30844
subst 30835 30836 1 30843 30845
gen 30846
mp 54 30834 30847
intro 30848
* 0 208
= 30850 0
imp 49 30851
all 30852
* 0 0
= 30854 0
ind 49
mul0 0
law 30857
mp 30855 30856 30858
* 0 6
= 30860 1
+ 48 0
+ 15837 0
= 30863 1
add0 48
law 30865
subst 30864 48 0 3161 30866
mulS 0 1
law 30868
subst 30861 30862 0 30867 30869
intro 30870
gen 30871
mp 30853 30859 30872
mp 50 30849 30873
intro 30874
= 128 25
imp 30876 11449
= 143 8
imp 30878 15904
all 30879
spec 40 17 3161
spec 30880 5 30881
spec 30877 1 30882
= 1754 1
spec 14 5 26785
subst 30884 13 8 30885 3161
subst 18531 42 8 30886 17190
mp 36 30883 30887
intro 30888
gen 30889
gen 30890
gen 30891
mp 47 30875 30892
intro 30893
+ 17 208
= 30895 29505
imp 30896 37
imp 38 30897
all 30898
= 18656 6351
imp 30900 119
ind 38
subst 30431 6351 1 26792 3161
subst 2012 18656 1 30903 18662
intro 30904
mp 30901 30902 30905
= 29777 9
inj 25 8
law 30908
+ 127 6
= 30910 1
subst 30911 29505 9 29522 3161
= 1 30910
addS 17 1
law 30914
refl 30895
law 30916
subst 30913 30895 29777 30915 30917
subst 29779 30895 9 30912 30918
mp 30907 30909 30919
mp 36 3161 30920
intro 30921
intro 30922
gen 30923
mp 30899 30906 30924
gen 30925
gen 30926
mp 41 30894 30927
intro 30928
+ 127 18
= 30930 1
+ 1727 5
= 30932 1
+ 10831 1
= 1744 10847
spec 11170 17 11171
spec 30935 1 30936
= 30932 13
refl 19
law 30939
subst 30938 18 10831 18355 30940
subst 30933 30934 31 30937 30941
= 1 30932
+ 1727 1
= 30944 10846
spec 10993 5 10994
spec 30945 1 30946
subst 30943 19 20 30947 30940
subst 30931 19 31 30942 30948
gen 30949
gen 30950
gen 30951
mp 35 30929 30952
intro 30953
+ 17 13
+ 150 17
= 1 30956
spec 10993 1 10994
spec 11169 5 30958
refl 26
law 30960
subst 30957 26 30955 30959 30961
= 30930 128
refl 20
law 30964
subst 30963 8 13 11004 30965
subst 30931 30955 26 30962 30966
subst 30933 20 26 30967 30947
gen 30968
gen 30969
gen 30970
mp 30 30954 30971
intro 30972
+ 18 208
+ 17 29505
= 30974 30975
imp 21 30976
all 30977
+ 8 0
+ 5 6351
= 30979 30980
ind 21
+ 18 0
= 30983 1
= 18 25
= 1 18656
refl 6351
law 30987
subst 30986 6351 1 26792 30988
subst 30985 1 6351 30989 18664
add0 8
law 30991
subst 30984 8 30980 30990 30992
mp 30981 30982 30993
+ 1727 6
= 30995 1
s 19
s 30932
= 30998 1
s 20
s 30930
= 31001 1
+ 17 9
+ 127 296
= 31004 128
refl 31003
law 31006
subst 31005 9 29505 29525 31007
= 1 31004
addS 17 8
law 31010
subst 31009 31003 31000 31011 31007
subst 31002 31003 30975 31008 31012
= 30998 208
refl 30997
law 31015
subst 31014 19 20 3161 31016
subst 30999 31000 30975 31013 31017
addS 18 1
law 31019
subst 30996 30997 30975 31018 31020
intro 31021
gen 31022
mp 30978 30994 31023
gen 31024
gen 31025
mp 24 30973 31026
intro 31027
= 29505 26732
imp 14 31029
all 31030
= 6351 2
ind 14
= 1 19154
refl 2
law 31035
subst 31034 2 1 15834 31036
subst 30429 1 2 31037 26792
mp 31032 31033 31038
s 13
= 1 26735
spec 11 1 3161
spec 10 5 31042
subst 31041 26732 31040 31043 26804
= 296 208
refl 9
law 31046
subst 31045 8 13 3161 31047
subst 29518 31040 26732 31044 31048
subst 29745 9 26732 31049 29522
intro 31050
gen 31051
mp 31031 31039 31052
gen 31053
mp 16 31028 31054
intro 31055
+ 6 208
s 29505
= 31057 31058
imp 10 31059
all 31060
+ 208 0
= 31062 26789
ind 10
+ 6 0
= 31065 1
subst 29686 1 6351 30989 29708
add0 208
law 31068
subst 31066 208 26789 31067 31069
mp 31063 31064 31070
+ 183 6
= 31072 1
s 7
s 26738
= 31075 1
s 9
s 296
= 31078 208
refl 31077
law 31080
subst 31079 9 29505 29525 31081
= 31075 208
refl 31074
law 31084
subst 31083 7 9 3161 31085
subst 31076 31077 31058 31082 31086
addS 6 1
law 31088
subst 31073 31074 31058 31087 31089
intro 31090
gen 31091
mp 31061 31071 31092
gen 31093
mp 12 31056 31094
intro 31095
+ 0 208
= 31097 208
imp 3 31098
all 31099
= 5729 0
ind 3
mp 31101 31102 5731
+ 0 6
= 31104 1
s 2
s 19154
= 31107 208
refl 31106
law 31109
subst 31108 2 1 3161 31110
addS 0 1
law 31112
subst 31105 31106 208 31111 31113
intro 31114
gen 31115
mp 31100 31103 31116
mp 4 31096 31117"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1)))) → False)) → False) → ((((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((n6 * n6) + (n1 * n7)) = (n0 + (n1 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n6 : Nat, (((∀ n7 : Nat, (((n0 + (n1 * n6)) = (0 + (n1 * n7))) → False)) → False) → False)) → False) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n1) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n2 * n3) + (n1 * n6)) = (n0 + (n1 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n2) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = 0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n10 = (Nat.succ 0))) → (((((∀ n11 : Nat, (((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = n1) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n1) → False)) → False) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1)))) → False)) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n12 : Nat, (((∀ n13 : Nat, (((n0 + (n1 * n12)) = (0 + (n1 * n13))) → False)) → False) → False)) → False) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n1) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n11) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ n2)) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n10 = 0)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n4 + (Nat.succ (Nat.succ 0)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n1))))) ∧ (((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n6 * n6) + (n1 * n7)) = (n0 + (n1 * n8)))))) → False) ∧ (((∃ n6 : Nat, (∃ n7 : Nat, ((n0 + (n1 * n6)) = (0 + (n1 * n7))))) → False) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) ∧ (∃ n6 : Nat, (((Nat.succ n2) + n6) = n1))) ∧ (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∃ n6 : Nat, (((Nat.succ n3) + n6) = n1))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n2 * n3) + (n1 * n6)) = (n0 + (n1 * n7)))))))))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n1)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n2)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n2))))) → (n10 = (Nat.succ 0))) ∧ (((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n2)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n2))))) → False) → (n10 = 0))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n2))) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ n2)))))) → (n10 = (Nat.succ 0))) ∧ (((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = n1)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n1)) → (((n12 = (Nat.succ 0)) → False) → (n12 = n1))))) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n12 * n12) + (n1 * n13)) = (n0 + (n1 * n14)))))) → False) ∧ (((∃ n12 : Nat, (∃ n13 : Nat, ((n0 + (n1 * n12)) = (0 + (n1 * n13))))) → False) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) ∧ (∃ n12 : Nat, (((Nat.succ n8) + n12) = n1))) ∧ (((∃ n12 : Nat, (((Nat.succ 0) + n12) = n11)) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = n1))) ∧ (∃ n12 : Nat, (∃ n13 : Nat, (((n8 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ n2))) ∧ (∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ n2)))))) → False) → (n10 = 0))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n5 = (n4 + (Nat.succ (Nat.succ 0)))))))))))))))) :=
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
