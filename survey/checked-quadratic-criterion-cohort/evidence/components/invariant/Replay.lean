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
= 4 117
imp 118 7
all 119
imp 120 7
* 3 117
+ 122 1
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
= 3 27
imp 276 277
imp 276 7
imp 279 18
imp 280 7
imp 278 281
imp 282 7
* 27 11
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
imp 358 277
imp 358 7
imp 360 18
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
+ 27 46
* 73 29
+ 391 48
= 390 392
imp 393 7
all 394
imp 395 7
imp 396 7
all 397
imp 398 7
imp 389 399
imp 328 400
imp 69 401
imp 115 402
imp 111 403
imp 26 404
all 405
all 406
all 407
all 408
all 409
all 410
= 58 117
imp 412 7
all 413
imp 414 7
+ 122 0
= 27 416
imp 417 7
all 418
imp 419 7
imp 420 7
imp 415 421
imp 422 7
imp 276 18
= 3 0
imp 279 425
imp 426 7
imp 424 427
imp 428 7
+ 27 11
s 430
+ 431 3
= 432 289
imp 433 7
all 434
imp 435 7
+ 294 430
= 5 437
imp 438 7
all 439
imp 440 7
imp 441 7
imp 436 442
imp 443 7
imp 444 7
imp 429 445
imp 446 7
imp 447 7
imp 169 448
imp 449 7
imp 450 7
all 451
imp 452 7
imp 453 7
all 454
imp 455 7
imp 152 456
all 457
imp 458 7
imp 146 459
imp 460 7
imp 461 7
imp 423 462
imp 463 7
imp 464 7
all 465
imp 466 7
imp 467 7
all 468
imp 469 7
imp 358 18
imp 360 425
imp 472 7
imp 471 473
imp 474 7
imp 475 445
imp 476 7
imp 477 7
imp 169 478
imp 479 7
imp 480 7
all 481
imp 482 7
imp 483 7
all 484
imp 485 7
imp 152 486
all 487
imp 488 7
imp 340 489
imp 490 7
imp 491 7
imp 423 492
imp 493 7
imp 494 7
all 495
imp 496 7
imp 497 7
all 498
imp 499 7
+ 11 2
= 3 501
imp 500 502
imp 470 503
imp 69 504
imp 115 505
imp 111 506
imp 26 507
all 508
all 509
all 510
all 511
all 512
all 513
= 4 11
imp 515 7
all 516
imp 517 7
= 12 27
imp 519 7
all 520
imp 521 7
= 3 11
imp 19 523
imp 522 524
all 525
imp 526 7
imp 518 527
imp 528 7
+ 11 3
= 530 27
imp 531 7
all 532
imp 533 7
s 13
* 535 11
s 536
= 65 537
imp 538 7
all 539
imp 540 7
* 3 537
+ 542 59
= 27 543
imp 544 7
all 545
imp 546 7
imp 547 7
imp 541 548
imp 549 7
= 148 29
imp 551 7
all 552
imp 553 7
= 4 259
imp 555 7
all 556
imp 557 7
= 12 170
imp 559 7
all 560
imp 561 7
= 3 259
imp 19 563
imp 562 564
all 565
imp 566 7
imp 558 567
imp 568 7
+ 28 204
= 570 236
imp 571 7
all 572
imp 573 7
imp 574 7
all 575
imp 576 7
imp 577 7
all 578
imp 579 7
imp 580 7
* 170 11
+ 175 582
* 170 3
+ 0 584
= 583 585
imp 586 7
all 587
imp 588 7
imp 589 7
all 590
imp 591 7
imp 592 7
imp 263 7
imp 63 594
imp 595 7
imp 226 268
imp 597 7
+ 234 582
+ 175 584
= 599 600
imp 601 7
all 602
imp 603 7
imp 604 7
all 605
imp 606 7
imp 607 7
imp 598 608
imp 609 7
imp 610 7
imp 596 611
imp 612 7
imp 613 7
imp 593 614
imp 615 7
imp 616 7
imp 581 617
imp 618 7
imp 619 7
imp 569 620
imp 621 7
v n9
= 65 623
imp 624 7
all 625
imp 626 7
= 148 623
imp 628 7
all 629
imp 630 7
imp 631 7
imp 627 632
imp 633 7
imp 634 7
imp 622 635
imp 636 7
imp 637 7
all 638
imp 639 7
imp 640 277
imp 640 7
imp 642 18
imp 643 7
imp 641 644
imp 645 7
imp 646 303
imp 647 7
imp 648 7
imp 169 649
imp 650 7
imp 651 7
all 652
imp 653 7
imp 654 7
all 655
imp 656 7
imp 554 657
all 658
imp 659 7
imp 550 660
imp 661 7
imp 662 7
imp 130 663
imp 664 7
imp 665 7
all 666
imp 667 7
imp 668 7
all 669
imp 670 7
= 79 537
imp 672 7
all 673
imp 674 7
+ 542 73
= 27 676
imp 677 7
all 678
imp 679 7
imp 680 7
imp 675 681
imp 682 7
imp 640 18
imp 642 425
imp 685 7
imp 684 686
imp 687 7
imp 688 445
imp 689 7
imp 690 7
imp 169 691
imp 692 7
imp 693 7
all 694
imp 695 7
imp 696 7
all 697
imp 698 7
imp 554 699
all 700
imp 701 7
imp 683 702
imp 703 7
imp 704 7
imp 423 705
imp 706 7
imp 707 7
all 708
imp 709 7
imp 710 7
all 711
imp 712 7
* 2 11
= 27 714
= 154 13
imp 716 7
all 717
imp 718 7
* 153 73
s 720
= 148 721
imp 722 7
all 723
imp 724 7
* 3 721
+ 726 11
= 59 727
imp 728 7
all 729
imp 730 7
imp 731 7
imp 725 732
imp 733 7
* 11 170
s 735
+ 736 3
s 153
* 738 73
s 739
= 737 740
imp 741 7
all 742
imp 743 7
* 3 740
+ 745 735
= 59 746
imp 747 7
all 748
imp 749 7
imp 750 7
imp 744 751
imp 752 7
imp 734 753
imp 719 754
all 755
all 756
* 64 11
s 758
= 79 759
imp 760 7
all 761
imp 762 7
* 3 759
+ 764 73
= 27 765
imp 766 7
all 767
imp 768 7
imp 769 7
imp 763 770
imp 771 7
imp 772 7
imp 757 773
imp 774 7
imp 775 7
imp 130 776
imp 777 7
imp 778 7
all 779
imp 780 7
imp 781 7
all 782
imp 783 7
+ 5 30
+ 27 33
= 785 786
imp 787 7
all 788
imp 789 7
imp 790 7
all 791
imp 792 7
imp 793 7
imp 784 794
imp 795 7
imp 796 7
imp 715 797
imp 798 7
imp 799 7
all 800
imp 801 7
imp 802 7
all 803
imp 804 7
imp 713 805
imp 671 806
all 807
all 808
imp 534 809
all 810
imp 529 811
imp 514 812
imp 411 813
all 814
all 815"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
+ 246 1
= 357 343
imp 358 89
all 359
imp 360 89
+ 348 112
= 17 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
= 7 0
imp 370 89
all 371
imp 372 89
s 51
+ 374 1
v n9
= 375 376
imp 377 89
all 378
imp 379 89
v n10
= 59 381
imp 382 89
all 383
imp 384 89
= 1 51
imp 386 89
= 1 376
imp 387 388
imp 385 389
all 390
imp 391 89
imp 380 392
imp 393 89
* 17 17
v n11
* 396 5
+ 395 397
v n12
* 396 1
+ 399 400
= 398 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 408 89
all 409
imp 410 89
imp 411 89
* 381 5
+ 396 413
* 381 1
+ 0 415
= 414 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 423 89
= 341 127
imp 425 89
all 426
imp 427 89
= 224 376
imp 429 89
all 430
imp 431 89
imp 432 89
imp 428 433
imp 434 89
= 341 5
imp 436 89
all 437
imp 438 89
= 7 376
imp 440 89
all 441
imp 442 89
imp 443 89
imp 439 444
imp 445 89
* 225 17
+ 447 413
+ 396 415
= 448 449
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
imp 456 89
imp 446 457
imp 458 89
imp 459 89
imp 435 460
imp 461 89
imp 462 89
imp 424 463
imp 464 89
imp 465 89
imp 412 466
imp 467 89
imp 468 89
imp 394 469
imp 470 89
v n8
= 224 472
imp 473 89
all 474
imp 475 89
= 7 472
imp 477 89
all 478
imp 479 89
imp 480 89
imp 476 481
imp 482 89
imp 483 89
imp 471 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 489 386
imp 489 89
imp 491 191
imp 492 89
imp 490 493
imp 494 89
s 18
+ 496 1
s 246
* 498 127
s 499
= 497 500
imp 501 89
all 502
imp 503 89
* 1 500
+ 505 18
= 225 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
imp 513 89
imp 495 514
imp 515 89
imp 516 89
imp 321 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 373 525
all 526
imp 527 89
imp 369 528
imp 529 89
imp 530 89
imp 356 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 539 191
all 540
all 541
all 542
all 543
s 223
* 545 5
s 546
= 357 547
imp 548 89
all 549
imp 550 89
* 1 547
+ 552 112
= 17 553
imp 554 89
all 555
imp 556 89
imp 557 89
imp 551 558
imp 559 89
= 7 226
imp 561 89
all 562
imp 563 89
= 375 381
imp 565 89
all 566
imp 567 89
= 59 396
imp 569 89
all 570
imp 571 89
= 1 381
imp 387 573
imp 572 574
all 575
imp 576 89
imp 568 577
imp 578 89
* 399 5
+ 395 580
v n13
* 399 1
+ 582 583
= 581 584
imp 585 89
all 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
+ 399 397
+ 0 400
= 596 597
imp 598 89
all 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
= 224 381
imp 606 89
all 607
imp 608 89
imp 609 89
imp 428 610
imp 611 89
= 7 381
imp 613 89
all 614
imp 615 89
imp 616 89
imp 439 617
imp 618 89
+ 447 397
= 620 401
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 89
imp 619 628
imp 629 89
imp 630 89
imp 612 631
imp 632 89
imp 633 89
imp 605 634
imp 635 89
imp 636 89
imp 595 637
imp 638 89
imp 639 89
imp 579 640
imp 641 89
imp 432 444
imp 643 89
imp 644 89
imp 642 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 386
imp 650 89
imp 652 191
imp 653 89
imp 651 654
imp 655 89
imp 656 514
imp 657 89
imp 658 89
imp 321 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 664 89
all 665
imp 666 89
imp 564 667
all 668
imp 669 89
imp 560 670
imp 671 89
imp 672 89
imp 356 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 678 89
all 679
imp 680 89
v n6
s 682
* 683 5
s 684
= 224 685
imp 686 89
all 687
imp 688 89
* 1 685
+ 690 127
= 17 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 689 696
imp 697 89
v n7
= 7 699
imp 700 89
all 701
imp 702 89
= 375 399
imp 704 89
all 705
imp 706 89
= 59 582
imp 708 89
all 709
imp 710 89
= 1 399
imp 387 712
imp 711 713
all 714
imp 715 89
imp 707 716
imp 717 89
v n14
* 719 5
+ 395 720
v n15
* 719 1
+ 722 723
= 721 724
imp 725 89
all 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 731 89
all 732
imp 733 89
imp 734 89
* 582 5
+ 719 736
* 582 1
+ 0 738
= 737 739
imp 740 89
all 741
imp 742 89
imp 743 89
all 744
imp 745 89
imp 746 89
= 224 399
imp 748 89
all 749
imp 750 89
imp 751 89
imp 428 752
imp 753 89
= 7 399
imp 755 89
all 756
imp 757 89
imp 758 89
imp 439 759
imp 760 89
+ 447 736
+ 719 738
= 762 763
imp 764 89
all 765
imp 766 89
imp 767 89
all 768
imp 769 89
imp 770 89
imp 761 771
imp 772 89
imp 773 89
imp 754 774
imp 775 89
imp 776 89
imp 747 777
imp 778 89
imp 779 89
imp 735 780
imp 781 89
imp 782 89
imp 718 783
imp 784 89
= 224 396
imp 786 89
all 787
imp 788 89
= 7 396
imp 790 89
all 791
imp 792 89
imp 793 89
imp 789 794
imp 795 89
imp 796 89
imp 785 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 802 386
imp 802 89
imp 804 191
imp 805 89
imp 803 806
imp 807 89
imp 808 514
imp 809 89
imp 810 89
imp 321 811
imp 812 89
imp 813 89
all 814
imp 815 89
imp 816 89
all 817
imp 818 89
imp 703 819
all 820
imp 821 89
imp 698 822
imp 823 89
imp 824 89
imp 356 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
= 375 699
imp 834 89
all 835
imp 836 89
= 59 472
imp 838 89
all 839
imp 840 89
= 1 699
imp 387 842
imp 841 843
all 844
imp 845 89
imp 837 846
imp 847 89
* 376 5
+ 395 849
* 376 1
+ 381 851
= 850 852
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
* 472 5
+ 376 864
* 472 1
+ 0 866
= 865 867
imp 868 89
all 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 874 89
= 341 225
imp 876 89
all 877
imp 878 89
+ 226 1
= 880 699
imp 881 89
all 882
imp 883 89
imp 884 89
imp 879 885
imp 886 89
imp 703 89
imp 439 888
imp 889 89
* 682 17
+ 891 864
+ 376 866
= 892 893
imp 894 89
all 895
imp 896 89
imp 897 89
all 898
imp 899 89
imp 900 89
imp 890 901
imp 902 89
imp 903 89
imp 887 904
imp 905 89
imp 906 89
imp 875 907
imp 908 89
imp 909 89
imp 863 910
imp 911 89
imp 912 89
imp 848 913
imp 914 89
= 880 682
imp 916 89
all 917
imp 918 89
= 7 682
imp 920 89
all 921
imp 922 89
imp 923 89
imp 919 924
imp 925 89
imp 926 89
imp 915 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 386
imp 932 89
imp 934 191
imp 935 89
imp 933 936
imp 937 89
= 17 8
imp 939 89
imp 938 940
imp 941 89
imp 942 89
imp 833 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 681 951
all 952
all 953
all 954
all 955
all 956
= 375 112
imp 958 89
all 959
imp 960 89
= 59 127
imp 962 89
all 963
imp 964 89
= 1 112
imp 387 966
imp 965 967
all 968
imp 969 89
imp 961 970
imp 971 89
* 225 5
+ 395 973
* 225 1
+ 682 975
= 974 976
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 89
* 127 5
+ 225 988
* 127 1
+ 0 990
= 989 991
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
= 341 17
imp 1000 89
all 1001
imp 1002 89
= 169 112
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
imp 1003 1008
imp 1009 89
= 7 112
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 439 1015
imp 1016 89
* 112 17
+ 1018 988
+ 225 990
= 1019 1020
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1017 1028
imp 1029 89
imp 1030 89
imp 1010 1031
imp 1032 89
imp 1033 89
imp 999 1034
imp 1035 89
imp 1036 89
imp 987 1037
imp 1038 89
imp 1039 89
imp 972 1040
imp 1041 89
= 169 0
imp 1043 89
all 1044
imp 1045 89
imp 373 89
imp 1046 1047
imp 1048 89
imp 1049 89
imp 1042 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
all 1057
all 1058
s 231
= 357 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
= 7 225
imp 1074 89
all 1075
imp 1076 89
= 224 0
imp 1078 89
all 1079
imp 1080 89
imp 1081 1047
imp 1082 89
imp 1083 89
imp 471 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 386
imp 1089 89
imp 1091 191
imp 1092 89
imp 1090 1093
imp 1094 89
imp 1095 514
imp 1096 89
imp 1097 89
imp 321 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1077 1106
all 1107
imp 1108 89
imp 1073 1109
imp 1110 89
imp 1111 89
imp 356 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 191
all 1121
all 1122
all 1123
all 1124
= 375 343
imp 1126 89
all 1127
imp 1128 89
+ 348 51
= 17 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1129 1135
imp 1136 89
* 5 225
s 1138
+ 1139 1
s 168
* 1141 112
s 1142
= 1140 1143
imp 1144 89
all 1145
imp 1146 89
* 1 1143
+ 1148 1138
= 127 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1147 1154
imp 1155 89
imp 292 1156
imp 1046 1157
all 1158
all 1159
imp 1137 89
imp 1160 1161
imp 1162 89
imp 1163 89
imp 1137 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
all 1172
= 1 17
imp 489 1174
imp 491 386
imp 1176 89
imp 1175 1177
imp 1178 89
s 69
+ 1180 1
= 1181 500
imp 1182 89
all 1183
imp 1184 89
+ 505 69
= 225 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1185 1191
imp 1192 89
imp 1193 89
imp 1179 1194
imp 1195 89
imp 1196 89
imp 321 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 373 1205
all 1206
imp 1207 89
imp 369 1208
imp 1209 89
imp 1210 89
imp 1137 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 386
all 1220
all 1221
all 1222
all 1223
imp 650 1174
imp 652 386
imp 1226 89
imp 1225 1227
imp 1228 89
imp 1229 1194
imp 1230 89
imp 1231 89
imp 321 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 564 1240
all 1241
imp 1242 89
imp 560 1243
imp 1244 89
imp 1245 89
imp 1137 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 802 1174
imp 804 386
imp 1256 89
imp 1255 1257
imp 1258 89
imp 1259 1194
imp 1260 89
imp 1261 89
imp 321 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 703 1270
all 1271
imp 1272 89
imp 698 1273
imp 1274 89
imp 1275 89
imp 1137 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 932 966
imp 934 386
imp 1286 89
imp 1285 1287
imp 1288 89
= 17 59
imp 1290 89
imp 1289 1291
imp 1292 89
imp 1293 89
imp 1284 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1254 1302
all 1303
all 1304
all 1305
all 1306
all 1307
imp 1089 1174
imp 1091 386
imp 1310 89
imp 1309 1311
imp 1312 89
imp 1313 1194
imp 1314 89
imp 1315 89
imp 321 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1077 1324
all 1325
imp 1326 89
imp 1073 1327
imp 1328 89
imp 1329 89
imp 1137 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 386
all 1339
all 1340
all 1341
all 1342
+ 17 148
* 112 1
+ 17 1345
= 1344 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
all 1353
all 1354
= 375 472
imp 1356 89
all 1357
imp 1358 89
= 59 376
imp 1360 89
all 1361
imp 1362 89
= 1 472
imp 387 1364
imp 1363 1365
all 1366
imp 1367 89
imp 1359 1368
imp 1369 89
+ 395 413
= 1371 449
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
+ 381 849
+ 0 851
= 1383 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 476 89
imp 428 1393
imp 1394 89
imp 439 481
imp 1396 89
+ 447 849
= 1398 852
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1397 1406
imp 1407 89
imp 1408 89
imp 1395 1409
imp 1410 89
imp 1411 89
imp 1392 1412
imp 1413 89
imp 1414 89
imp 1382 1415
imp 1416 89
imp 1417 89
imp 1370 1418
imp 1419 89
= 224 699
imp 1421 89
all 1422
imp 1423 89
imp 1424 888
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 1174
imp 1432 89
imp 1434 386
imp 1435 89
imp 1433 1436
imp 1437 89
imp 1438 1194
imp 1439 89
imp 1440 89
imp 321 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 373 1449
all 1450
imp 1451 89
imp 1137 1452
imp 1453 89
imp 1454 89
imp 1137 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
all 1463
all 1464
all 1465
= 341 6
imp 1467 89
all 1468
imp 1469 89
all 1470
= 341 69
imp 1472 89
all 1473
imp 1474 89
imp 439 1475
imp 1003 1476
all 1477
all 1478
= 1345 17
imp 1480 89
all 1481
imp 1482 89
= 1345 69
imp 1484 89
all 1485
imp 1486 89
imp 1483 1487
all 1488
all 1489
all 1490
imp 173 108
all 1492
all 1493
= 25 69
imp 1495 89
all 1496
imp 1497 89
imp 439 1498
all 1499
all 1500
= 8 112
imp 1502 89
all 1503
imp 1504 89
= 59 17
imp 1506 89
all 1507
imp 1508 89
imp 1505 1509
imp 439 1510
all 1511
imp 121 89
imp 1512 1513
imp 1514 89
imp 1515 89
imp 439 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
all 1521
all 1522
= 264 17
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 263 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
all 1533
all 1534
imp 301 292
all 1536
all 1537
all 1538
all 1539
imp 292 89
all 1541
imp 1542 89
all 1543
all 1544
all 1545
imp 439 197
all 1547
* 5 5
* 5 1549
s 1550
= 58 1551
imp 1552 89
all 1553
imp 1554 89
imp 439 1555
all 1556
* 1018 59
* 148 70
= 1558 1559
all 1560
all 1561
all 1562
all 1563
= 8 127
imp 1565 89
all 1566
imp 1567 89
= 59 225
imp 1569 89
all 1570
imp 1571 89
imp 1568 1572
imp 439 1573
all 1574
= 25 112
imp 1576 89
all 1577
imp 1578 89
* 168 225
s 1580
* 1581 5
* 246 225
s 1583
* 1584 1
s 1585
= 1582 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 219 1593
imp 1579 1594
imp 1575 1595
imp 428 1596
all 1597
all 1598
all 1599
all 1600
s 70
* 5 1602
+ 1603 1
* 17 1604
s 1605
* 1180 1602
= 1606 1607
all 1608
all 1609
all 1610
= 59 112
imp 1612 89
all 1613
imp 1614 89
imp 204 1615
imp 439 1616
all 1617
* 6 127
s 1619
* 1620 1
* 308 17
s 1622
= 1621 1623
imp 1624 89
all 1625
imp 1626 89
imp 1014 1627
all 1628
imp 1629 89
all 1630
imp 1631 89
imp 1618 1632
imp 1003 1633
all 1634
all 1635
s 251
+ 1018 5
* 1637 1638
+ 17 1639
* 1 1638
+ 1641 17
* 1642 246
+ 1643 5
= 1640 1644
all 1645
all 1646
all 1647
all 1648
* 308 1
= 1650 5
imp 1651 89
all 1652
imp 1653 89
+ 225 5
= 1655 314
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 312 1660
imp 1661 89
imp 1654 1662
imp 321 1663
all 1664
all 1665
all 1666
all 1667
all 1668
= 341 112
imp 1670 89
all 1671
imp 1672 89
imp 1505 965
imp 439 1674
all 1675
= 5 314
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 312 1681
imp 1682 89
= 169 225
imp 1684 89
all 1685
imp 1686 89
* 168 682
s 1688
= 7 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 5
= 699 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
= 112 1695
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1693 1707
imp 1708 89
imp 1702 1709
imp 1687 1710
all 1711
all 1712
imp 1713 89
imp 1683 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1505 1719
imp 1676 1720
imp 1673 1721
all 1722
all 1723
all 1724
all 1725
imp 292 1568
all 1727
all 1728
all 1729
all 1730
= 128 5
imp 1732 89
all 1733
imp 1734 89
* 168 127
s 1736
= 7 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 5
= 112 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
imp 1702 1750
imp 1687 1751
all 1752
all 1753
imp 1754 89
all 1755
imp 1756 89
imp 1735 1757
imp 1512 1758
imp 439 1759
all 1760
all 1761
all 1762
all 1763
= 169 682
imp 1765 89
all 1766
imp 1767 89
* 168 699
s 1769
= 7 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 5
= 472 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1783 292
imp 1768 1784
all 1785
all 1786
imp 1787 89
imp 1073 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
all 1796
all 1797
all 1798
all 1799
* 226 5
s 1801
= 224 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 127
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
= 375 396
imp 1816 89
all 1817
imp 1818 89
= 59 399
imp 1820 89
all 1821
imp 1822 89
= 1 396
imp 387 1824
imp 1823 1825
all 1826
imp 1827 89
imp 1819 1828
imp 1829 89
+ 395 736
= 1831 763
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
+ 582 580
+ 0 583
= 1843 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 789 89
imp 428 1853
imp 1854 89
imp 439 794
imp 1856 89
+ 447 580
= 1858 584
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1857 1866
imp 1867 89
imp 1868 89
imp 1855 1869
imp 1870 89
imp 1871 89
imp 1852 1872
imp 1873 89
imp 1874 89
imp 1842 1875
imp 1876 89
imp 1877 89
imp 1830 1878
imp 1879 89
imp 609 617
imp 1881 89
imp 1882 89
imp 1880 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 1174
imp 1888 89
imp 1890 386
imp 1891 89
imp 1889 1892
imp 1893 89
imp 1894 1194
imp 1895 89
imp 1896 89
imp 321 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 923 1905
all 1906
imp 1907 89
imp 1815 1908
imp 1909 89
imp 1910 89
imp 1137 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
= 375 682
imp 1920 89
all 1921
imp 1922 89
= 59 699
imp 1924 89
all 1925
imp 1926 89
= 1 682
imp 387 1928
imp 1927 1929
all 1930
imp 1931 89
imp 1923 1932
imp 1933 89
+ 395 864
= 1935 893
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
* 699 5
+ 472 1947
* 699 1
+ 0 1949
= 1948 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
= 224 682
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 428 1963
imp 1964 89
imp 439 924
imp 1966 89
+ 447 1947
+ 472 1949
= 1968 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
imp 1967 1977
imp 1978 89
imp 1979 89
imp 1965 1980
imp 1981 89
imp 1982 89
imp 1958 1983
imp 1984 89
imp 1985 89
imp 1946 1986
imp 1987 89
imp 1988 89
imp 1934 1989
imp 1990 89
= 224 225
imp 1992 89
all 1993
imp 1994 89
imp 1077 89
imp 1995 1996
imp 1997 89
imp 1998 89
imp 1991 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 1174
imp 2004 89
imp 2006 386
imp 2007 89
imp 2005 2008
imp 2009 89
* 127 112
s 2011
+ 2012 1
s 226
* 2014 5
s 2015
= 2013 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 2011
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
= 7 683
imp 2030 89
all 2031
imp 2032 89
imp 2033 1905
all 2034
imp 2035 89
imp 2029 2036
imp 2037 89
imp 2038 89
imp 1137 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2010 2047
imp 1919 2048
all 2049
all 2050
all 2051
all 2052
all 2053
all 2054
imp 1077 1240
all 2056
imp 2057 89
imp 1073 2058
imp 2059 89
imp 2060 89
imp 1137 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
all 2072
all 2073
all 2074
all 2075
imp 1432 386
imp 1434 191
imp 2078 89
imp 2077 2079
imp 2080 89
imp 2081 514
imp 2082 89
imp 2083 89
imp 321 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 373 2092
all 2093
imp 2094 89
imp 356 2095
imp 2096 89
imp 2097 89
imp 356 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
all 2106
all 2107
all 2108
imp 1888 386
imp 1890 191
imp 2111 89
imp 2110 2112
imp 2113 89
imp 2114 514
imp 2115 89
imp 2116 89
imp 321 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 923 2125
all 2126
imp 2127 89
imp 1815 2128
imp 2129 89
imp 2130 89
imp 356 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2004 386
imp 2006 191
imp 2141 89
imp 2140 2142
imp 2143 89
+ 127 112
s 2145
+ 2146 1
= 2147 2016
imp 2148 89
all 2149
imp 2150 89
+ 2021 2145
= 17 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 2033 2125
all 2160
imp 2161 89
imp 2159 2162
imp 2163 89
imp 2164 89
imp 356 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2144 2173
imp 2139 2174
all 2175
all 2176
all 2177
all 2178
all 2179
all 2180
imp 1077 667
all 2182
imp 2183 89
imp 1073 2184
imp 2185 89
imp 2186 89
imp 356 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
all 2198
all 2199
all 2200
all 2201
* 17 112
+ 2203 988
= 2204 1020
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 1010 2212
imp 2213 89
imp 2214 89
imp 1017 2215
imp 2216 89
imp 2217 89
imp 999 2218
imp 2219 89
imp 2220 89
imp 987 2221
imp 2222 89
imp 2223 89
imp 972 2224
imp 2225 89
imp 1042 2226
all 2227
all 2228
all 2229
all 2230
imp 1042 187
imp 972 2232
all 2233
all 2234
all 2235
all 2236
= 375 127
imp 2238 89
all 2239
imp 2240 89
= 1 127
imp 387 2242
imp 1572 2243
all 2244
imp 2245 89
imp 2241 2246
imp 2247 89
* 682 5
+ 395 2249
* 682 1
+ 699 2251
= 2250 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
+ 682 973
+ 0 975
= 2264 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
= 169 127
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 1003 2278
imp 2279 89
= 7 127
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 439 2285
imp 2286 89
+ 1018 973
= 2288 976
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2287 2296
imp 2297 89
imp 2298 89
imp 2280 2299
imp 2300 89
imp 2301 89
imp 2273 2302
imp 2303 89
imp 2304 89
imp 2263 2305
imp 2306 89
imp 2307 89
imp 2248 2308
imp 2309 89
imp 263 89
imp 250 2311
imp 2312 89
imp 2313 89
imp 2310 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 1007 1015
imp 2320 89
imp 2321 89
imp 2310 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
= 357 127
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 1673 2333
imp 2334 89
+ 146 973
= 2336 976
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2287 2344
imp 2345 89
imp 2346 89
imp 2335 2347
imp 2348 89
imp 2349 89
imp 2273 2350
imp 2351 89
imp 2352 89
imp 2263 2353
imp 2354 89
imp 2355 89
imp 2248 2356
imp 2357 89
imp 2358 1015
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2328 2363
imp 2319 2364
imp 972 2365
all 2366
all 2367
all 2368
all 2369
imp 2363 89
imp 2319 2327
imp 2371 2372
imp 972 2373
all 2374
all 2375
all 2376
all 2377
imp 2327 2319
all 2379
all 2380
all 2381
all 2382
= 375 225
imp 2384 89
all 2385
imp 2386 89
= 59 682
imp 2388 89
all 2389
imp 2390 89
= 1 225
imp 387 2392
imp 2391 2393
all 2394
imp 2395 89
imp 2387 2396
imp 2397 89
imp 919 89
imp 879 2399
imp 2400 89
+ 891 1947
= 2402 1969
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 1967 2410
imp 2411 89
imp 2412 89
imp 2401 2413
imp 2414 89
imp 2415 89
imp 1958 2416
imp 2417 89
imp 2418 89
imp 1946 2419
imp 2420 89
imp 2421 89
imp 1934 2422
imp 2423 89
imp 2424 1996
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
= 5 51
imp 2004 2431
= 5 0
imp 2006 2433
imp 2434 89
imp 2432 2435
imp 2436 89
imp 564 89
imp 230 2438
imp 2439 89
imp 2440 89
imp 1991 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 386
imp 2446 89
imp 2448 191
imp 2449 89
imp 2447 2450
imp 2451 89
imp 2452 104
imp 2437 2453
imp 2430 2454
imp 2398 2455
all 2456
all 2457
all 2458
all 2459
all 2460
all 2461
= 375 17
imp 2463 89
all 2464
imp 2465 89
imp 387 1174
imp 1615 2467
all 2468
imp 2469 89
imp 2466 2470
imp 2471 89
imp 219 89
imp 1042 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
= 357 1802
imp 2480 89
all 2481
imp 2482 89
+ 1807 112
= 17 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2483 2489
imp 2490 89
s 381
= 224 2492
imp 2493 89
all 2494
imp 2495 89
= 7 2492
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2496 2501
imp 2502 89
imp 2503 89
imp 1880 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 386
imp 2509 89
imp 2511 191
imp 2512 89
imp 2510 2513
imp 2514 89
imp 2515 514
imp 2516 89
imp 2517 89
imp 321 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 923 2526
all 2527
imp 2528 89
imp 2491 2529
imp 2530 89
imp 2531 89
imp 356 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 104
imp 2139 2541
all 2542
all 2543
all 2544
imp 2479 2545
imp 2472 2546
all 2547
all 2548
all 2549
= 5 17
imp 2004 2551
imp 2006 2431
imp 2553 89
imp 2552 2554
imp 2555 89
imp 2446 1174
imp 2448 386
imp 2558 89
imp 2557 2559
imp 2560 89
imp 2561 104
imp 2556 2562
imp 2430 2563
imp 2398 2564
all 2565
all 2566
all 2567
all 2568
all 2569
all 2570
imp 2509 1174
imp 2511 386
imp 2573 89
imp 2572 2574
imp 2575 89
imp 2576 1194
imp 2577 89
imp 2578 89
imp 321 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 923 2587
all 2588
imp 2589 89
imp 2491 2590
imp 2591 89
imp 2592 89
imp 1137 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 104
imp 1919 2602
all 2603
all 2604
all 2605
imp 2479 2606
imp 2472 2607
all 2608
all 2609
all 2610
+ 395 1947
= 2612 1969
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
+ 699 2249
+ 0 2251
= 2624 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 1995 89
imp 428 2634
imp 2635 89
= 357 225
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 1673 2641
imp 2642 89
* 225 127
+ 2644 2249
= 2645 2252
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2643 2653
imp 2654 89
imp 2655 89
imp 2636 2656
imp 2657 89
imp 2658 89
imp 2633 2659
imp 2660 89
imp 2661 89
imp 2623 2662
imp 2663 89
imp 2664 89
imp 2398 2665
imp 2666 89
s 699
* 2668 5
s 2669
= 224 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 127
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
imp 480 1905
all 2684
imp 2685 89
imp 2683 2686
imp 2687 89
imp 2688 89
imp 1137 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 357 2670
imp 2698 89
all 2699
imp 2700 89
+ 2675 112
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 480 2587
all 2710
imp 2711 89
imp 2709 2712
imp 2713 89
imp 2714 89
imp 1137 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
+ 17 2249
* 112 699
+ 2725 2251
= 2724 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2723 2733
imp 2697 2734
imp 1995 2735
imp 2332 2736
imp 2667 2737
imp 2398 2738
all 2739
all 2740
all 2741
all 2742
all 2743
all 2744
imp 480 2125
all 2746
imp 2747 89
imp 2683 2748
imp 2749 89
imp 2750 89
imp 356 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 480 2526
all 2760
imp 2761 89
imp 2709 2762
imp 2763 89
imp 2764 89
imp 356 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
+ 5 374
= 1 2774
imp 2773 2775
imp 2759 2776
imp 1995 2777
imp 2332 2778
imp 2667 2779
imp 2398 2780
all 2781
all 2782
all 2783
all 2784
all 2785
all 2786
imp 2787 2781
imp 2745 2788
all 2789
all 2790
all 2791
all 2792
all 2793
all 2794
* 168 472
s 2796
= 7 2797
imp 2798 89
all 2799
imp 2800 89
* 1 2797
+ 2802 5
= 376 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2801 2808
imp 2809 89
imp 2810 1702
imp 1687 2811
all 2812
all 2813
= 225 1743
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 1741 2819
imp 2820 89
imp 2821 1702
imp 1007 2822
imp 2814 2823
all 2824
all 2825
all 2826
all 2827
all 2828
all 2829
all 2830
* 5 699
s 2832
+ 2833 1
= 2834 1143
imp 2835 89
all 2836
imp 2837 89
+ 1148 2832
= 127 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
imp 2838 2844
imp 2845 89
imp 292 2846
imp 1768 2847
all 2848
all 2849
imp 1073 89
imp 2850 2851
imp 2852 89
imp 2853 89
imp 1137 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
= 169 683
imp 2863 89
all 2864
imp 2865 89
imp 2866 2847
all 2867
all 2868
* 112 225
s 2870
+ 2871 1
= 2872 547
imp 2873 89
all 2874
imp 2875 89
+ 552 2870
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2869 2885
imp 2886 89
imp 2887 89
imp 1137 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2862 2896
all 2897
all 2898
all 2899
+ 127 973
+ 112 975
= 2901 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
+ 112 973
+ 17 975
= 2910 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
= 2901 2911
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2918 2925
imp 2909 2926
all 2927
all 2928
all 2929
all 2930
imp 2787 2739
imp 2745 2932
all 2933
all 2934
all 2935
all 2936
all 2937
all 2938
+ 1018 975
= 2336 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2909 2947
all 2948
all 2949
all 2950
all 2951
imp 703 1240
all 2953
imp 2954 89
imp 698 2955
imp 2956 89
imp 2957 89
imp 1137 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
= 357 685
imp 2967 89
all 2968
imp 2969 89
+ 690 112
= 17 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
imp 703 667
all 2979
imp 2980 89
imp 2978 2981
imp 2982 89
imp 2983 89
imp 356 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
* 374 5
= 17 2993
* 5 396
s 2995
+ 2996 1
= 2997 1143
imp 2998 89
all 2999
imp 3000 89
+ 1148 2995
= 127 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3001 3007
imp 3008 89
imp 292 3009
imp 1768 3010
all 3011
all 3012
imp 3013 2851
imp 3014 89
imp 3015 89
imp 1137 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
+ 225 1947
+ 17 1949
= 3025 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3024 3034
imp 3035 89
imp 3036 89
imp 2994 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 2992 3045
imp 2966 3046
all 3047
all 3048
imp 204 3049
s 376
= 224 3051
imp 3052 89
all 3053
imp 3054 89
= 7 3051
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3055 3060
imp 3061 89
imp 3062 89
imp 642 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 1174
imp 3068 89
imp 3070 386
imp 3071 89
imp 3069 3072
imp 3073 89
imp 3074 1194
imp 3075 89
imp 3076 89
imp 321 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 703 3085
all 3086
imp 3087 89
imp 698 3088
imp 3089 89
imp 3090 89
imp 1137 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3068 386
imp 3070 191
imp 3101 89
imp 3100 3102
imp 3103 89
imp 3104 514
imp 3105 89
imp 3106 89
imp 321 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 703 3115
all 3116
imp 3117 89
imp 2978 3118
imp 3119 89
imp 3120 89
imp 356 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 3045
imp 3099 3130
all 3131
all 3132
imp 219 3133
imp 3050 3134
all 3135
imp 923 1324
all 3137
imp 3138 89
imp 1815 3139
imp 3140 89
imp 3141 89
imp 1137 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 923 1106
all 3151
imp 3152 89
imp 2491 3153
imp 3154 89
imp 3155 89
imp 356 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
* 5 381
s 3165
+ 3166 1
= 3167 1143
imp 3168 89
all 3169
imp 3170 89
+ 1148 3165
= 127 3172
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 292 3179
imp 1768 3180
all 3181
all 3182
imp 3183 2851
imp 3184 89
imp 3185 89
imp 1137 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
+ 225 2249
+ 17 2251
= 3195 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3194 3204
imp 3205 89
imp 3206 89
imp 2994 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3164 3215
imp 3150 3216
all 3217
all 3218
imp 97 3219
ind 3050
* 374 0
= 5 3222
* 5 376
s 3224
+ 3225 1
= 3226 1143
imp 3227 89
all 3228
imp 3229 89
+ 1148 3224
= 127 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 292 3238
imp 1046 3239
all 3240
all 3241
imp 369 89
imp 3242 3243
imp 3244 89
imp 3245 89
imp 1137 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 2925 89
imp 3254 3255
imp 3256 89
imp 3257 89
imp 3223 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
hyp
spec 3213 0 3264
= 1 3222
* 5 472
s 3267
+ 3268 1
= 3269 1143
imp 3270 89
all 3271
imp 3272 89
+ 1148 3267
= 127 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3273 3279
imp 3280 89
imp 292 3281
imp 1046 3282
all 3283
all 3284
imp 3285 1161
imp 3286 89
imp 3287 89
imp 1137 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
+ 112 988
+ 51 990
= 3297 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3296 3306
imp 3307 89
imp 3308 89
imp 3266 3309
imp 3310 89
spec 3261 51 3264
= 3222 1
+ 51 51
* 3314 0
mul0 3314
law 3316
* 1 0
= 3222 3318
= 1 3314
= 3314 1
+ 51 0
s 3322
= 3323 193
add0 51
law 3325
refl 3323
law 3327
subst 3324 3322 51 3326 3328
addS 51 0
law 3330
subst 3321 3323 374 3329 3331
refl 3314
law 3333
subst 3320 3314 374 3332 3334
refl 3222
law 3336
subst 3319 374 3314 3335 3337
subst 3313 3315 0 3317 3338
subst 3266 3222 0 3339 3337
imp 642 1084
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 386
imp 3345 89
imp 3347 191
imp 3348 89
imp 3346 3349
imp 3350 89
imp 3351 514
imp 3352 89
imp 3353 89
imp 321 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 703 3362
all 3363
imp 3364 89
imp 2978 3365
imp 3366 89
imp 3367 89
imp 356 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 191
imp 1880 1084
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 386
imp 3382 89
imp 3384 191
imp 3385 89
imp 3383 3386
imp 3387 89
imp 3388 514
imp 3389 89
imp 3390 89
imp 321 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 1077 3399
all 3400
imp 3401 89
imp 1073 3402
imp 3403 89
imp 3404 89
imp 356 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 191
all 3414
+ 722 400
= 398 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
+ 719 413
= 3428 416
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
+ 719 415
= 448 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 446 3445
imp 3446 89
imp 3447 89
imp 435 3448
imp 3449 89
imp 3450 89
imp 3436 3451
imp 3452 89
imp 3453 89
imp 3427 3454
imp 3455 89
imp 3456 89
imp 394 3457
imp 3458 89
imp 3459 1084
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 386
imp 3464 89
imp 3466 191
imp 3467 89
imp 3465 3468
imp 3469 89
imp 3470 514
imp 3471 89
imp 3472 89
imp 321 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 1077 3481
all 3482
imp 3483 89
imp 1073 3484
imp 3485 89
imp 3486 89
imp 356 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 191
all 3496
all 3497
spec 1124 112 3264
spec 3498 17 3499
spec 3415 17 3500
spec 3377 1 3501
mp 3164 3502 3264
subst 104 0 3222 3340 3503
mp 3266 3264 3504
spec 1172 112 3264
mp 3296 3264 3506
+ 17 973
+ 51 975
= 3508 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3345 1174
imp 3347 386
imp 3518 89
imp 3517 3519
imp 3520 89
imp 3521 1194
imp 3522 89
imp 3523 89
imp 321 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 703 3532
all 3533
imp 3534 89
imp 2978 3535
imp 3536 89
imp 3537 89
imp 1137 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 386
imp 3382 1174
imp 3384 386
imp 3549 89
imp 3548 3550
imp 3551 89
imp 3552 1194
imp 3553 89
imp 3554 89
imp 321 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 1077 3563
all 3564
imp 3565 89
imp 1073 3566
imp 3567 89
imp 3568 89
imp 1137 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 386
all 3578
imp 3464 1174
imp 3466 386
imp 3581 89
imp 3580 3582
imp 3583 89
imp 3584 1194
imp 3585 89
imp 3586 89
imp 321 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 1077 3595
all 3596
imp 3597 89
imp 1073 3598
imp 3599 89
imp 3600 89
imp 1137 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 386
all 3610
all 3611
spec 1342 112 3264
spec 3612 17 3613
spec 3579 17 3614
spec 3547 5 3615
mp 3150 3616 3264
refl 5
law 3618
subst 1174 5 51 3617 3619
= 3508 2911
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
spec 1354 17 3264
spec 3627 51 3628
subst 3516 51 5 3620 3629
mp 3305 3507 3630
intro 3631
mp 3308 3505 3632
intro 3633
mp 3311 3312 3634
intro 3635
mp 3263 3265 3636
intro 3637
intro 3638
intro 3639
gen 3640
gen 3641
intro 3642
mp 3220 3221 3643
imp 2709 2686
imp 3645 89
imp 3646 89
imp 1137 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 1077 1270
all 3658
imp 3659 89
imp 1073 3660
imp 3661 89
imp 3662 89
imp 1137 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
= 375 582
imp 3675 89
all 3676
imp 3677 89
= 59 719
imp 3679 89
all 3680
imp 3681 89
= 1 582
imp 387 3683
imp 3682 3684
all 3685
imp 3686 89
imp 3678 3687
imp 3688 89
* 722 5
+ 395 3690
v n16
* 722 1
+ 3692 3693
= 3691 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
+ 722 720
+ 0 723
= 3706 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
= 224 582
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 428 3720
imp 3721 89
= 7 582
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 439 3727
imp 3728 89
+ 447 720
= 3730 724
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3729 3738
imp 3739 89
imp 3740 89
imp 3722 3741
imp 3742 89
imp 3743 89
imp 3715 3744
imp 3745 89
imp 3746 89
imp 3705 3747
imp 3748 89
imp 3749 89
imp 3689 3750
imp 3751 89
imp 3752 645
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 1174
imp 3757 89
imp 3759 386
imp 3760 89
imp 3758 3761
imp 3762 89
imp 3763 1194
imp 3764 89
imp 3765 89
imp 321 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 1077 3774
all 3775
imp 3776 89
imp 1073 3777
imp 3778 89
imp 3779 89
imp 1137 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
all 3791
v n17
+ 3793 583
= 581 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
+ 3692 397
= 3806 597
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
+ 3692 400
= 620 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 619 3823
imp 3824 89
imp 3825 89
imp 612 3826
imp 3827 89
imp 3828 89
imp 3814 3829
imp 3830 89
imp 3831 89
imp 3805 3832
imp 3833 89
imp 3834 89
imp 579 3835
imp 3836 89
imp 3837 645
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 1174
imp 3842 89
imp 3844 386
imp 3845 89
imp 3843 3846
imp 3847 89
imp 3848 1194
imp 3849 89
imp 3850 89
imp 321 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 1077 3859
all 3860
imp 3861 89
imp 1073 3862
imp 3863 89
imp 3864 89
imp 1137 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
all 3876
all 3877
spec 2075 127 3264
spec 3878 112 3879
spec 3792 17 3880
spec 3674 112 3881
= 112 2993
* 5 399
s 3884
+ 3885 1
= 3886 1143
imp 3887 89
all 3888
imp 3889 89
+ 1148 3884
= 127 3891
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
imp 3890 3896
imp 3897 89
imp 292 3898
imp 1768 3899
all 3900
all 3901
imp 3902 2851
imp 3903 89
imp 3904 89
imp 1137 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
+ 682 864
+ 17 866
= 3914 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3913 3923
imp 3924 89
imp 3925 89
imp 3883 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
s 472
* 3935 5
s 3936
= 357 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 112
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
imp 443 819
all 3951
imp 3952 89
imp 3950 3953
imp 3954 89
imp 3955 89
imp 356 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 751 759
imp 3967 89
imp 3968 89
imp 3752 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 386
imp 3974 89
imp 3976 191
imp 3977 89
imp 3975 3978
imp 3979 89
imp 3980 514
imp 3981 89
imp 3982 89
imp 321 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 1077 3991
all 3992
imp 3993 89
imp 1073 3994
imp 3995 89
imp 3996 89
imp 356 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
= 375 719
imp 4009 89
all 4010
imp 4011 89
= 59 722
imp 4013 89
all 4014
imp 4015 89
= 1 719
imp 387 4017
imp 4016 4018
all 4019
imp 4020 89
imp 4012 4021
imp 4022 89
* 3692 5
+ 395 4024
* 3692 1
+ 3793 4026
= 4025 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
+ 3692 3690
+ 0 3693
= 4039 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
= 224 719
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 428 4053
imp 4054 89
= 7 719
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 439 4060
imp 4061 89
+ 447 3690
= 4063 3694
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4062 4071
imp 4072 89
imp 4073 89
imp 4055 4074
imp 4075 89
imp 4076 89
imp 4048 4077
imp 4078 89
imp 4079 89
imp 4038 4080
imp 4081 89
imp 4082 89
imp 4023 4083
imp 4084 89
imp 4085 645
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 386
imp 4090 89
imp 4092 191
imp 4093 89
imp 4091 4094
imp 4095 89
imp 4096 514
imp 4097 89
imp 4098 89
imp 321 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 1077 4107
all 4108
imp 4109 89
imp 1073 4110
imp 4111 89
imp 4112 89
imp 356 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
all 4124
v n18
+ 4126 583
= 581 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
+ 3793 397
= 4139 597
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
+ 3793 400
= 620 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 619 4156
imp 4157 89
imp 4158 89
imp 612 4159
imp 4160 89
imp 4161 89
imp 4147 4162
imp 4163 89
imp 4164 89
imp 4138 4165
imp 4166 89
imp 4167 89
imp 579 4168
imp 4169 89
imp 4170 645
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 386
imp 4175 89
imp 4177 191
imp 4178 89
imp 4176 4179
imp 4180 89
imp 4181 514
imp 4182 89
imp 4183 89
imp 321 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 1077 4192
all 4193
imp 4194 89
imp 1073 4195
imp 4196 89
imp 4197 89
imp 356 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
all 4209
all 4210
spec 2201 225 3264
spec 4211 127 4212
spec 4125 112 4213
spec 4008 127 4214
= 127 2993
* 5 582
s 4217
+ 4218 1
= 4219 1143
imp 4220 89
all 4221
imp 4222 89
+ 1148 4217
= 127 4224
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
imp 4223 4229
imp 4230 89
imp 292 4231
imp 1768 4232
all 4233
all 4234
imp 4235 2851
imp 4236 89
imp 4237 89
imp 1137 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
+ 699 849
+ 17 851
= 4247 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 4246 4256
imp 4257 89
imp 4258 89
imp 4216 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
+ 225 849
= 4268 4248
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4246 4276
imp 4277 89
imp 4278 89
imp 2994 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
= 224 3937
imp 4287 89
all 4288
imp 4289 89
+ 3942 127
= 17 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
imp 443 1270
all 4299
imp 4300 89
imp 4298 4301
imp 4302 89
imp 4303 89
imp 1137 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
* 3051 5
s 4313
= 880 4314
imp 4315 89
all 4316
imp 4317 89
* 1 4314
+ 4319 225
= 17 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4318 4325
imp 4326 89
imp 3974 1174
imp 3976 386
imp 4329 89
imp 4328 4330
imp 4331 89
imp 4332 1194
imp 4333 89
imp 4334 89
imp 321 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 616 4343
all 4344
imp 4345 89
imp 4327 4346
imp 4347 89
imp 4348 89
imp 1137 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
= 357 4314
imp 4358 89
all 4359
imp 4360 89
+ 4319 112
= 17 4362
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
imp 4361 4367
imp 4368 89
imp 616 3991
all 4370
imp 4371 89
imp 4369 4372
imp 4373 89
imp 4374 89
imp 356 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
* 5 719
s 4384
+ 4385 1
= 4386 1143
imp 4387 89
all 4388
imp 4389 89
+ 1148 4384
= 127 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
imp 4390 4396
imp 4397 89
imp 292 4398
imp 1768 4399
all 4400
all 4401
imp 4402 2851
imp 4403 89
imp 4404 89
imp 1137 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
+ 682 413
+ 17 415
= 4414 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 4413 4423
imp 4424 89
imp 4425 89
imp 2994 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4383 4434
imp 4357 4435
* 2492 5
s 4437
= 224 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 127
= 17 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
imp 3719 3727
imp 4452 89
imp 4453 89
imp 4085 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 1174
imp 4459 89
imp 4461 386
imp 4462 89
imp 4460 4463
imp 4464 89
imp 4465 1194
imp 4466 89
imp 4467 89
imp 321 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 793 4476
all 4477
imp 4478 89
imp 4451 4479
imp 4480 89
imp 4481 89
imp 1137 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
= 357 4438
imp 4491 89
all 4492
imp 4493 89
+ 4443 112
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4459 386
imp 4461 191
imp 4504 89
imp 4503 4505
imp 4506 89
imp 4507 514
imp 4508 89
imp 4509 89
imp 321 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 793 4518
all 4519
imp 4520 89
imp 4502 4521
imp 4522 89
imp 4523 89
imp 356 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
* 5 722
s 4533
+ 4534 1
= 4535 1143
imp 4536 89
all 4537
imp 4538 89
+ 1148 4533
= 127 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4539 4545
imp 4546 89
imp 292 4547
imp 1768 4548
all 4549
all 4550
imp 4551 2851
imp 4552 89
imp 4553 89
imp 1137 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
+ 225 397
+ 17 400
= 4563 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4562 4572
imp 4573 89
imp 4574 89
imp 2994 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4532 4583
imp 4490 4584
all 4585
+ 225 1
= 4587 682
imp 4588 89
all 4589
imp 4590 89
= 4587 226
imp 4592 89
all 4593
imp 4594 89
+ 682 1
= 4596 683
imp 4597 89
all 4598
imp 4599 89
+ 683 1
= 4601 5
imp 4602 89
all 4603
imp 4604 89
= 4596 5
imp 4606 89
all 4607
imp 4608 89
imp 4605 4609
imp 4600 4610
+ 699 1
= 4612 17
imp 4613 89
all 4614
imp 4615 89
= 4612 5
imp 4617 89
all 4618
imp 4619 89
imp 108 4620
imp 4616 4621
all 4622
spec 125 127 3264
spec 4623 223 4624
spec 4611 225 4625
spec 102 127 3264
mp 4595 4626 4627
mp 919 4628 3264
mp 4591 3264 4629
spec 4586 5 4630
spec 4436 1 4631
mp 4312 4632 3264
mp 3964 4633 3264
= 225 2993
+ 472 413
= 4636 4415
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
imp 4413 4644
imp 4645 89
imp 4646 89
imp 4635 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
= 682 2993
+ 376 397
= 4657 4564
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4562 4665
imp 4666 89
imp 4667 89
imp 4656 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
= 341 472
imp 4677 89
all 4678
imp 4679 89
+ 3935 1
= 4681 376
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
* 376 17
+ 4689 413
= 4690 449
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 446 4698
imp 4699 89
imp 4700 89
imp 4688 4701
imp 4702 89
imp 4703 89
imp 424 4704
imp 4705 89
imp 4706 89
imp 412 4707
imp 4708 89
imp 4709 89
imp 394 4710
imp 4711 89
imp 4712 481
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
* 374 17
= 225 4719
= 169 699
imp 4721 89
all 4722
imp 4723 89
imp 4724 4399
all 4725
all 4726
imp 2491 89
imp 4727 4728
imp 4729 89
imp 4730 89
imp 1137 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4739 4644
imp 4740 89
imp 4741 89
imp 4720 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
spec 4674 5 3264
spec 4745 1 3264
= 225 1
+ 2668 1
= 4751 4438
imp 4752 89
all 4753
imp 4754 89
+ 4443 699
= 17 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
s 582
= 224 4764
imp 4765 89
all 4766
imp 4767 89
= 7 4764
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4768 4773
imp 4774 89
imp 4775 89
imp 4085 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 386
imp 4781 89
imp 4783 191
imp 4784 89
imp 4782 4785
imp 4786 89
imp 4787 514
imp 4788 89
imp 4789 89
imp 321 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 793 4798
all 4799
imp 4800 89
imp 4763 4801
imp 4802 89
imp 4803 89
imp 356 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
= 880 4438
imp 4813 89
all 4814
imp 4815 89
+ 4443 225
= 17 4817
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
imp 4816 4822
imp 4823 89
imp 4824 4521
imp 4825 89
imp 4826 89
imp 356 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
s 396
* 4836 5
s 4837
= 4601 4838
imp 4839 89
all 4840
imp 4841 89
* 1 4838
+ 4843 682
= 17 4844
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
imp 4842 4849
imp 4850 89
= 375 722
imp 4852 89
all 4853
imp 4854 89
= 59 3692
imp 4856 89
all 4857
imp 4858 89
= 1 722
imp 387 4860
imp 4859 4861
all 4862
imp 4863 89
imp 4855 4864
imp 4865 89
* 3793 5
+ 395 4867
* 3793 1
+ 4126 4869
= 4868 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
+ 3793 4024
+ 0 4026
= 4882 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
= 224 722
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
imp 428 4896
imp 4897 89
= 7 722
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 439 4903
imp 4904 89
+ 447 4024
= 4906 4027
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4905 4914
imp 4915 89
imp 4916 89
imp 4898 4917
imp 4918 89
imp 4919 89
imp 4891 4920
imp 4921 89
imp 4922 89
imp 4881 4923
imp 4924 89
imp 4925 89
imp 4866 4926
imp 4927 89
imp 4052 4060
imp 4929 89
imp 4930 89
imp 4928 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 386
imp 4936 89
imp 4938 191
imp 4939 89
imp 4937 4940
imp 4941 89
imp 4942 514
imp 4943 89
imp 4944 89
imp 321 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 758 4953
all 4954
imp 4955 89
imp 4851 4956
imp 4957 89
imp 4958 89
imp 356 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
= 357 4838
imp 4968 89
all 4969
imp 4970 89
+ 4843 112
= 17 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4971 4977
imp 4978 89
s 719
= 224 4980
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
imp 4928 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 386
imp 4997 89
imp 4999 191
imp 5000 89
imp 4998 5001
imp 5002 89
imp 5003 514
imp 5004 89
imp 5005 89
imp 321 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 758 5014
all 5015
imp 5016 89
imp 4979 5017
imp 5018 89
imp 5019 89
imp 356 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
= 112 1
imp 5028 5029
imp 4967 5030
s 399
* 5032 5
s 5033
= 224 5034
imp 5035 89
all 5036
imp 5037 89
* 1 5034
+ 5039 127
= 17 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 5038 5045
imp 5046 89
= 375 3692
imp 5048 89
all 5049
imp 5050 89
= 59 3793
imp 5052 89
all 5053
imp 5054 89
= 1 3692
imp 387 5056
imp 5055 5057
all 5058
imp 5059 89
imp 5051 5060
imp 5061 89
* 4126 5
+ 395 5063
v n19
* 4126 1
+ 5065 5066
= 5064 5067
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
+ 4126 4867
+ 0 4869
= 5079 5080
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
= 224 3692
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 428 5093
imp 5094 89
= 7 3692
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 439 5100
imp 5101 89
+ 447 4867
= 5103 4870
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
imp 5102 5111
imp 5112 89
imp 5113 89
imp 5095 5114
imp 5115 89
imp 5116 89
imp 5088 5117
imp 5118 89
imp 5119 89
imp 5078 5120
imp 5121 89
imp 5122 89
imp 5062 5123
imp 5124 89
imp 4895 4903
imp 5126 89
imp 5127 89
imp 5125 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 386
imp 5133 89
imp 5135 191
imp 5136 89
imp 5134 5137
imp 5138 89
imp 5139 514
imp 5140 89
imp 5141 89
imp 321 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 3726 5150
all 5151
imp 5152 89
imp 5047 5153
imp 5154 89
imp 5155 89
imp 356 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
= 357 5034
imp 5165 89
all 5166
imp 5167 89
+ 5039 112
= 17 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5168 5174
imp 5175 89
s 722
= 224 5177
imp 5178 89
all 5179
imp 5180 89
= 7 5177
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5181 5186
imp 5187 89
imp 5188 89
imp 5125 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 386
imp 5194 89
imp 5196 191
imp 5197 89
imp 5195 5198
imp 5199 89
imp 5200 514
imp 5201 89
imp 5202 89
imp 321 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 3726 5211
all 5212
imp 5213 89
imp 5176 5214
imp 5215 89
imp 5216 89
imp 356 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 104
imp 5164 5226
all 5227
= 375 3793
imp 5229 89
all 5230
imp 5231 89
= 59 4126
imp 5233 89
all 5234
imp 5235 89
= 1 3793
imp 387 5237
imp 5236 5238
all 5239
imp 5240 89
imp 5232 5241
imp 5242 89
* 5065 5
+ 395 5244
v n20
* 5065 1
+ 5246 5247
= 5245 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
+ 5065 5063
+ 0 5066
= 5260 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
= 224 3793
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 428 5274
imp 5275 89
= 7 3793
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
imp 439 5281
imp 5282 89
+ 447 5063
= 5284 5067
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 5283 5292
imp 5293 89
imp 5294 89
imp 5276 5295
imp 5296 89
imp 5297 89
imp 5269 5298
imp 5299 89
imp 5300 89
imp 5259 5301
imp 5302 89
imp 5303 89
imp 5243 5304
imp 5305 89
imp 5092 5100
imp 5307 89
imp 5308 89
imp 5306 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 386
imp 5314 89
imp 5316 191
imp 5317 89
imp 5315 5318
imp 5319 89
imp 5320 514
imp 5321 89
imp 5322 89
imp 321 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 923 5331
all 5332
imp 5333 89
imp 1815 5334
imp 5335 89
imp 5336 89
imp 356 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
s 3692
= 224 5346
imp 5347 89
all 5348
imp 5349 89
= 7 5346
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5350 5355
imp 5356 89
imp 5357 89
imp 5306 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 386
imp 5363 89
imp 5365 191
imp 5366 89
imp 5364 5367
imp 5368 89
imp 5369 514
imp 5370 89
imp 5371 89
imp 321 5372
imp 5373 89
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 923 5380
all 5381
imp 5382 89
imp 2491 5383
imp 5384 89
imp 5385 89
imp 356 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 104
imp 5345 5395
all 5396
all 5397
= 169 381
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 1003 5403
imp 5404 89
+ 1018 397
= 5406 401
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 619 5414
imp 5415 89
imp 5416 89
imp 5405 5417
imp 5418 89
imp 5419 89
imp 605 5420
imp 5421 89
imp 5422 89
imp 595 5423
imp 5424 89
imp 5425 89
imp 579 5426
imp 5427 89
imp 5428 2473
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
= 375 4126
imp 5435 89
all 5436
imp 5437 89
= 59 5065
imp 5439 89
all 5440
imp 5441 89
= 1 4126
imp 387 5443
imp 5442 5444
all 5445
imp 5446 89
imp 5438 5447
imp 5448 89
* 5246 5
+ 395 5450
v n21
* 5246 1
+ 5452 5453
= 5451 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
+ 5246 5244
+ 0 5247
= 5466 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
= 224 4126
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 428 5480
imp 5481 89
= 7 4126
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
imp 439 5487
imp 5488 89
+ 447 5244
= 5490 5248
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 5489 5498
imp 5499 89
imp 5500 89
imp 5482 5501
imp 5502 89
imp 5503 89
imp 5475 5504
imp 5505 89
imp 5506 89
imp 5465 5507
imp 5508 89
imp 5509 89
imp 5449 5510
imp 5511 89
imp 5512 1883
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 386
imp 5517 89
imp 5519 191
imp 5520 89
imp 5518 5521
imp 5522 89
imp 5523 514
imp 5524 89
imp 5525 89
imp 321 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 923 5534
all 5535
imp 5536 89
imp 1815 5537
imp 5538 89
imp 5539 89
imp 356 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5512 2504
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 386
imp 5553 89
imp 5555 191
imp 5556 89
imp 5554 5557
imp 5558 89
imp 5559 514
imp 5560 89
imp 5561 89
imp 321 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 923 5570
all 5571
imp 5572 89
imp 2491 5573
imp 5574 89
imp 5575 89
imp 356 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 104
imp 5548 5585
all 5586
all 5587
all 5588
imp 5434 5589
imp 394 5590
+ 719 975
= 974 5592
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
+ 582 988
= 5604 991
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5611 89
+ 582 990
= 1019 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 1017 5621
imp 5622 89
imp 5623 89
imp 1010 5624
imp 5625 89
imp 5626 89
imp 5612 5627
imp 5628 89
imp 5629 89
imp 5603 5630
imp 5631 89
imp 5632 89
imp 972 5633
imp 5634 89
imp 5635 2473
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
v n22
+ 5642 738
= 1831 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
+ 5452 580
= 5655 1844
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
+ 5452 583
= 1858 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 1857 5672
imp 5673 89
imp 5674 89
imp 1855 5675
imp 5676 89
imp 5677 89
imp 5663 5678
imp 5679 89
imp 5680 89
imp 5654 5681
imp 5682 89
imp 5683 89
imp 1830 5684
imp 5685 89
imp 5686 1883
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5691 386
imp 5691 89
imp 5693 191
imp 5694 89
imp 5692 5695
imp 5696 89
imp 5697 514
imp 5698 89
imp 5699 89
imp 321 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 923 5708
all 5709
imp 5710 89
imp 1815 5711
imp 5712 89
imp 5713 89
imp 356 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5686 2504
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 386
imp 5727 89
imp 5729 191
imp 5730 89
imp 5728 5731
imp 5732 89
imp 5733 514
imp 5734 89
imp 5735 89
imp 321 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 923 5744
all 5745
imp 5746 89
imp 2491 5747
imp 5748 89
imp 5749 89
imp 356 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 104
imp 5722 5759
all 5760
all 5761
all 5762
imp 5641 5763
imp 2472 5764
all 5765
spec 2549 472 3264
spec 5766 699 5767
spec 5591 682 5768
mp 1370 5769 3264
mp 4718 5770 3264
spec 5398 699 5771
spec 5228 17 5772
spec 5031 127 5773
mp 4835 5774 3264
mp 4812 5775 3264
refl 17
law 5777
subst 966 17 127 5776 5778
subst 4750 17 2993 3264 5779
mp 4216 3264 5780
mp 4246 3264 3264
+ 17 413
+ 112 415
= 5783 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
= 4681 4438
imp 5792 89
all 5793
imp 5794 89
+ 4443 472
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 4781 1174
imp 4783 386
imp 5805 89
imp 5804 5806
imp 5807 89
imp 5808 1194
imp 5809 89
imp 5810 89
imp 321 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 793 5819
all 5820
imp 5821 89
imp 5803 5822
imp 5823 89
imp 5824 89
imp 1137 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
= 4601 4438
imp 5834 89
all 5835
imp 5836 89
+ 4443 682
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5837 5843
imp 5844 89
imp 5845 4479
imp 5846 89
imp 5847 89
imp 1137 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
= 4751 4838
imp 5857 89
all 5858
imp 5859 89
+ 4843 699
= 17 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5860 5866
imp 5867 89
imp 4936 1174
imp 4938 386
imp 5870 89
imp 5869 5871
imp 5872 89
imp 5873 1194
imp 5874 89
imp 5875 89
imp 321 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 758 5884
all 5885
imp 5886 89
imp 5868 5887
imp 5888 89
imp 5889 89
imp 1137 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 4997 1174
imp 4999 386
imp 5900 89
imp 5899 5901
imp 5902 89
imp 5903 1194
imp 5904 89
imp 5905 89
imp 321 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
imp 758 5914
all 5915
imp 5916 89
imp 4979 5917
imp 5918 89
imp 5919 89
imp 1137 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
= 127 1
imp 5928 5929
imp 5898 5930
imp 5133 1174
imp 5135 386
imp 5933 89
imp 5932 5934
imp 5935 89
imp 5936 1194
imp 5937 89
imp 5938 89
imp 321 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 3726 5947
all 5948
imp 5949 89
imp 5047 5950
imp 5951 89
imp 5952 89
imp 1137 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5194 1174
imp 5196 386
imp 5963 89
imp 5962 5964
imp 5965 89
imp 5966 1194
imp 5967 89
imp 5968 89
imp 321 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 3726 5977
all 5978
imp 5979 89
imp 5176 5980
imp 5981 89
imp 5982 89
imp 1137 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 104
imp 5961 5992
all 5993
imp 5314 1174
imp 5316 386
imp 5996 89
imp 5995 5997
imp 5998 89
imp 5999 1194
imp 6000 89
imp 6001 89
imp 321 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 923 6010
all 6011
imp 6012 89
imp 1815 6013
imp 6014 89
imp 6015 89
imp 1137 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 5363 1174
imp 5365 386
imp 6026 89
imp 6025 6027
imp 6028 89
imp 6029 1194
imp 6030 89
imp 6031 89
imp 321 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 923 6040
all 6041
imp 6042 89
imp 2491 6043
imp 6044 89
imp 6045 89
imp 1137 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 104
imp 6024 6055
all 6056
all 6057
imp 5517 1174
imp 5519 386
imp 6060 89
imp 6059 6061
imp 6062 89
imp 6063 1194
imp 6064 89
imp 6065 89
imp 321 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 923 6074
all 6075
imp 6076 89
imp 1815 6077
imp 6078 89
imp 6079 89
imp 1137 6080
imp 6081 89
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 5553 1174
imp 5555 386
imp 6090 89
imp 6089 6091
imp 6092 89
imp 6093 1194
imp 6094 89
imp 6095 89
imp 321 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 923 6104
all 6105
imp 6106 89
imp 2491 6107
imp 6108 89
imp 6109 89
imp 1137 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 104
imp 6088 6119
all 6120
all 6121
all 6122
imp 5434 6123
imp 394 6124
imp 5691 1174
imp 5693 386
imp 6127 89
imp 6126 6128
imp 6129 89
imp 6130 1194
imp 6131 89
imp 6132 89
imp 321 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 923 6141
all 6142
imp 6143 89
imp 1815 6144
imp 6145 89
imp 6146 89
imp 1137 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 5727 1174
imp 5729 386
imp 6157 89
imp 6156 6158
imp 6159 89
imp 6160 1194
imp 6161 89
imp 6162 89
imp 321 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 923 6171
all 6172
imp 6173 89
imp 2491 6174
imp 6175 89
imp 6176 89
imp 1137 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 104
imp 6155 6186
all 6187
all 6188
all 6189
imp 5641 6190
imp 2472 6191
all 6192
spec 2610 472 3264
spec 6193 699 6194
spec 6125 682 6195
mp 1370 6196 3264
mp 4718 6197 3264
spec 6058 699 6198
spec 5994 112 6199
spec 5931 225 6200
mp 5856 6201 3264
mp 5833 6202 3264
subst 5791 112 225 6203 3264
mp 4255 5782 6204
intro 6205
mp 4258 5781 6206
intro 6207
mp 4261 4749 6208
intro 6209
mp 4747 4748 6210
intro 6211
mp 4676 3264 6212
intro 6213
= 699 2993
* 5 3692
s 6216
+ 6217 1
= 6218 1143
imp 6219 89
all 6220
imp 6221 89
+ 1148 6216
= 127 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
imp 292 6230
imp 1768 6231
all 6232
all 6233
imp 6234 2851
imp 6235 89
imp 6236 89
imp 1137 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
+ 381 580
+ 17 583
= 6246 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
imp 6245 6255
imp 6256 89
imp 6257 89
imp 6215 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
* 374 246
= 682 6267
= 169 3935
imp 6269 89
all 6270
imp 6271 89
imp 6272 4548
all 6273
all 6274
s 683
* 6276 5
s 6277
= 357 6278
imp 6279 89
all 6280
imp 6281 89
* 1 6278
+ 6283 112
= 17 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6282 6289
imp 6290 89
imp 6291 89
imp 6275 6292
imp 6293 89
imp 6294 89
imp 1137 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 4665
imp 6304 89
imp 6305 89
imp 6268 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
spec 6264 168 3264
* 374 168
= 225 6313
= 169 2668
imp 6315 89
all 6316
imp 6317 89
imp 6318 4399
all 6319
all 6320
* 127 399
s 6322
+ 6323 1
= 6324 2016
imp 6325 89
all 6326
imp 6327 89
+ 2021 6322
= 17 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
imp 6336 89
imp 6321 6337
imp 6338 89
imp 6339 89
imp 1137 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
* 112 396
+ 6349 415
= 4636 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6348 6358
imp 6359 89
imp 6360 89
imp 6314 6361
imp 6362 89
spec 6309 3224 3264
= 682 1
+ 112 374
+ 127 374
= 6367 1
+ 4719 374
* 374 112
+ 6370 374
= 6371 1
+ 17 17
+ 51 6373
+ 51 6374
= 1 6267
= 6267 1
+ 51 17
* 3314 6378
+ 51 112
* 3314 6380
= 6381 1
+ 6378 6378
+ 6380 6380
= 6384 1
+ 17 6378
+ 51 6386
+ 112 6380
+ 51 6388
= 6389 341
+ 112 341
+ 51 113
= 6391 6392
+ 127 8
+ 5 128
= 6394 6395
all 6396
spec 34 17 3264
spec 6397 51 6398
spec 6393 17 6399
refl 6387
law 6401
subst 6390 6386 6374 6400 6402
+ 6380 1
= 6404 6392
+ 51 5
+ 6406 1
+ 51 8
= 6407 6408
all 6409
spec 23 51 3264
spec 6410 17 6411
spec 6405 6378 6412
subst 6385 6387 6375 6403 6413
* 51 6378
+ 6415 6415
* 51 6380
+ 6417 6417
= 6418 1
+ 6378 6415
+ 6380 6417
= 6421 6404
= 6417 1
* 51 51
* 51 17
+ 6424 6425
* 51 112
+ 6424 6427
= 6428 1
+ 51 6425
+ 51 6427
= 6431 341
spec 56 17 3264
refl 6430
law 6434
subst 6432 6425 17 6433 6435
+ 1 6427
= 6428 6437
spec 56 51 3264
refl 6426
law 6440
subst 6438 6424 51 6439 6441
subst 6429 6430 6378 6436 6442
* 51 341
+ 6424 55
= 6444 6445
* 51 8
+ 342 55
= 6447 6448
all 6449
spec 74 51 3264
spec 6450 51 6451
spec 6446 17 6452
subst 6423 6426 6378 6443 6453
refl 6420
law 6455
subst 6422 6415 6378 6454 6456
+ 1 6417
= 6418 6458
refl 6416
law 6460
subst 6459 6415 6378 6454 6461
subst 6419 6420 6383 6457 6462
* 3314 1
+ 55 55
= 6464 6465
* 6406 1
+ 55 59
= 6467 6468
all 6469
spec 80 51 3264
spec 6470 51 6471
spec 6466 6378 6472
subst 6382 6416 6383 6463 6473
subst 6382 6383 6375 6414 6474
* 3314 168
* 3314 246
= 6477 6464
= 246 1
+ 17 51
+ 1 112
= 113 6481
spec 15 17 3264
spec 6482 51 6483
+ 112 51
= 1 6485
= 6485 1
+ 17 0
s 6488
+ 112 0
s 6490
= 6491 193
add0 17
law 6493
refl 6489
law 6495
subst 6492 6488 17 6494 6496
addS 17 0
law 6498
subst 6487 6489 168 6497 6499
refl 6480
law 6501
subst 6486 6480 168 6500 6502
subst 6479 6480 6378 6484 6503
refl 6476
law 6505
subst 6478 168 6378 6504 6506
* 1 246
= 6267 6508
refl 6313
law 6510
subst 6509 374 3314 3335 6511
subst 6377 6476 6379 6507 6512
subst 6377 6379 6375 6475 6513
subst 6376 6313 6375 6514 6511
+ 6373 3314
+ 112 112
+ 6517 3314
= 6518 1
+ 51 6378
+ 17 6520
+ 51 6380
+ 112 6522
= 6523 1
spec 6393 6378 6399
subst 6524 6387 6375 6403 6525
+ 17 3314
+ 17 6527
+ 112 3314
+ 112 6529
= 6530 113
= 6529 1
+ 51 6480
+ 51 6485
= 6534 341
refl 6533
law 6536
subst 6535 6480 6378 6484 6537
spec 6393 51 6399
subst 6532 6533 6520 6538 6539
refl 6528
law 6541
subst 6531 6527 6520 6540 6542
+ 6517 1
+ 112 113
= 6544 6545
+ 127 5
+ 6547 1
= 6548 6394
all 6549
spec 23 17 3264
spec 6550 17 6551
spec 6546 3314 6552
subst 6519 6528 6521 6543 6553
subst 6519 6521 6375 6526 6554
+ 6373 374
+ 6517 374
= 6557 6544
refl 6556
law 6559
subst 6558 374 3314 3335 6560
+ 1 374
= 6371 6562
= 6370 1
* 3314 17
* 3314 112
= 6566 1
+ 6425 6425
+ 6427 6427
= 6569 1
+ 17 6425
+ 112 6427
= 6572 113
refl 6571
law 6574
subst 6573 6425 17 6433 6575
= 6569 6437
refl 6568
law 6578
subst 6577 6425 17 6433 6579
subst 6570 6571 6373 6576 6580
spec 6466 17 6472
subst 6567 6568 6373 6581 6582
* 1 112
= 6370 6584
refl 4719
law 6586
subst 6585 374 3314 3335 6587
subst 6564 6565 6373 6583 6588
refl 6369
law 6590
subst 6563 4719 6373 6589 6591
subst 6372 6556 6516 6561 6592
subst 6372 6516 6375 6555 6593
subst 6372 6375 6313 6515 6594
= 6562 6371
refl 112
law 6597
subst 2242 112 4719 3264 6598
subst 6596 4719 112 6599 6591
subst 6368 6369 6313 6595 6600
= 4681 4838
imp 6602 89
all 6603
imp 6604 89
+ 4843 472
= 17 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 5017
imp 6614 89
imp 6615 89
imp 356 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
= 341 376
imp 6625 89
all 6626
imp 6627 89
+ 3051 1
= 6629 381
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6628 6634
imp 6635 89
* 381 112
+ 6637 397
= 6638 401
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 5405 6646
imp 6647 89
imp 6648 89
imp 6636 6649
imp 6650 89
imp 6651 89
imp 605 6652
imp 6653 89
imp 6654 89
imp 595 6655
imp 6656 89
imp 6657 89
imp 579 6658
imp 6659 89
= 169 376
imp 6661 89
all 6662
imp 6663 89
= 4751 5034
imp 6665 89
all 6666
imp 6667 89
+ 5039 699
= 17 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6668 6674
imp 6675 89
imp 6676 5153
imp 6677 89
imp 6678 89
imp 356 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
= 1 6367
imp 5225 6688
imp 6687 6689
imp 6633 6690
imp 6664 6691
imp 6660 6692
imp 579 6693
imp 2787 6694
imp 2745 6695
= 341 381
imp 6697 89
all 6698
imp 6699 89
+ 2492 1
= 6701 396
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
= 357 396
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 1673 6713
imp 6714 89
* 396 127
+ 6716 580
= 6717 584
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6715 6725
imp 6726 89
imp 6727 89
imp 6708 6728
imp 6729 89
imp 6730 89
imp 1852 6731
imp 6732 89
imp 6733 89
imp 1842 6734
imp 6735 89
imp 6736 89
imp 1830 6737
imp 6738 89
= 357 381
imp 6740 89
all 6741
imp 6742 89
* 4764 5
s 6744
= 224 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 127
= 17 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
imp 4059 5331
all 6759
imp 6760 89
imp 6758 6761
imp 6762 89
imp 6763 89
imp 356 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
= 357 6745
imp 6773 89
all 6774
imp 6775 89
+ 6750 112
= 17 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6776 6782
imp 6783 89
imp 4059 5380
all 6785
imp 6786 89
imp 6784 6787
imp 6788 89
imp 6789 89
imp 356 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 2775
imp 6772 6799
imp 6705 6800
imp 6743 6801
imp 6739 6802
imp 1830 6803
imp 2787 6804
imp 2745 6805
all 6806
= 341 396
imp 6808 89
all 6809
imp 6810 89
+ 4836 1
= 6812 399
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6811 6817
imp 6818 89
= 357 399
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 1673 6824
imp 6825 89
* 399 127
+ 6827 736
= 6828 763
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
imp 6826 6836
imp 6837 89
imp 6838 89
imp 6819 6839
imp 6840 89
imp 6841 89
imp 747 6842
imp 6843 89
imp 6844 89
imp 735 6845
imp 6846 89
imp 6847 89
imp 718 6848
imp 6849 89
* 4980 5
s 6851
= 224 6852
imp 6853 89
all 6854
imp 6855 89
* 1 6852
+ 6857 127
= 17 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
imp 5273 5281
imp 6866 89
imp 6867 89
imp 5512 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 386
imp 6873 89
imp 6875 191
imp 6876 89
imp 6874 6877
imp 6878 89
imp 6879 514
imp 6880 89
imp 6881 89
imp 321 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 4902 6890
all 6891
imp 6892 89
imp 6865 6893
imp 6894 89
imp 6895 89
imp 356 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
= 357 6852
imp 6905 89
all 6906
imp 6907 89
+ 6857 112
= 17 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
s 3793
= 224 6917
imp 6918 89
all 6919
imp 6920 89
= 7 6917
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6921 6926
imp 6927 89
imp 6928 89
imp 5512 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 386
imp 6934 89
imp 6936 191
imp 6937 89
imp 6935 6938
imp 6939 89
imp 6940 514
imp 6941 89
imp 6942 89
imp 321 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 4902 6951
all 6952
imp 6953 89
imp 6916 6954
imp 6955 89
imp 6956 89
imp 356 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 2775
imp 6904 6966
imp 6816 6967
imp 6712 6968
imp 6850 6969
imp 718 6970
imp 2787 6971
imp 2745 6972
all 6973
all 6974
= 357 582
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 1673 6980
imp 6981 89
+ 2644 720
= 6983 724
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6982 6991
imp 6992 89
imp 6993 89
imp 3722 6994
imp 6995 89
imp 6996 89
imp 3715 6997
imp 6998 89
imp 6999 89
imp 3705 7000
imp 7001 89
imp 7002 89
imp 3689 7003
imp 7004 89
* 5177 5
s 7006
= 224 7007
imp 7008 89
all 7009
imp 7010 89
* 1 7007
+ 7012 127
= 17 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
= 375 5065
imp 7021 89
all 7022
imp 7023 89
= 59 5246
imp 7025 89
all 7026
imp 7027 89
= 1 5065
imp 387 7029
imp 7028 7030
all 7031
imp 7032 89
imp 7024 7033
imp 7034 89
* 5452 5
+ 395 7036
* 5452 1
+ 5642 7038
= 7037 7039
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
+ 5452 5450
+ 0 5453
= 7051 7052
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
= 224 5065
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 428 7065
imp 7066 89
= 7 5065
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 439 7072
imp 7073 89
+ 447 5450
= 7075 5454
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7074 7083
imp 7084 89
imp 7085 89
imp 7067 7086
imp 7087 89
imp 7088 89
imp 7060 7089
imp 7090 89
imp 7091 89
imp 7050 7092
imp 7093 89
imp 7094 89
imp 7035 7095
imp 7096 89
imp 7097 1883
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 386
imp 7102 89
imp 7104 191
imp 7105 89
imp 7103 7106
imp 7107 89
imp 7108 514
imp 7109 89
imp 7110 89
imp 321 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 5099 7119
all 7120
imp 7121 89
imp 7020 7122
imp 7123 89
imp 7124 89
imp 356 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
= 357 7007
imp 7134 89
all 7135
imp 7136 89
+ 7012 112
= 17 7138
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 7137 7143
imp 7144 89
imp 7097 2504
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 386
imp 7150 89
imp 7152 191
imp 7153 89
imp 7151 7154
imp 7155 89
imp 7156 514
imp 7157 89
imp 7158 89
imp 321 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 5099 7167
all 7168
imp 7169 89
imp 7145 7170
imp 7171 89
imp 7172 89
imp 356 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 2775
imp 7133 7182
imp 3719 7183
imp 2332 7184
imp 7005 7185
imp 3689 7186
imp 2787 7187
imp 2745 7188
all 7189
all 7190
all 7191
+ 3793 1949
= 2612 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
+ 3692 2249
= 7205 2625
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
+ 3692 2251
= 2645 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 2643 7222
imp 7223 89
imp 7224 89
imp 2636 7225
imp 7226 89
imp 7227 89
imp 7213 7228
imp 7229 89
imp 7230 89
imp 7204 7231
imp 7232 89
imp 7233 89
imp 2398 7234
imp 7235 89
v n23
+ 7237 738
= 1831 7238
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
+ 5642 580
= 7250 1844
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
+ 5642 583
= 1858 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
imp 1857 7267
imp 7268 89
imp 7269 89
imp 1855 7270
imp 7271 89
imp 7272 89
imp 7258 7273
imp 7274 89
imp 7275 89
imp 7249 7276
imp 7277 89
imp 7278 89
imp 1830 7279
imp 7280 89
imp 7281 1883
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 386
imp 7286 89
imp 7288 191
imp 7289 89
imp 7287 7290
imp 7291 89
imp 7292 514
imp 7293 89
imp 7294 89
imp 321 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 480 7303
all 7304
imp 7305 89
imp 2683 7306
imp 7307 89
imp 7308 89
imp 356 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7281 2504
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 386
imp 7322 89
imp 7324 191
imp 7325 89
imp 7323 7326
imp 7327 89
imp 7328 514
imp 7329 89
imp 7330 89
imp 321 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 480 7339
all 7340
imp 7341 89
imp 2709 7342
imp 7343 89
imp 7344 89
imp 356 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 2775
imp 7317 7354
imp 1995 7355
imp 2332 7356
imp 7236 7357
imp 2398 7358
imp 2787 7359
imp 2745 7360
all 7361
all 7362
all 7363
all 7364
spec 2794 376 3264
spec 7365 472 7366
spec 7192 699 7367
spec 6975 1 7368
spec 6807 112 7369
spec 6696 225 7370
mp 2745 7371 3264
mp 2787 7372 3264
mp 394 7373 3264
mp 4712 7374 3264
mp 480 7375 3264
mp 4685 7376 3264
mp 4967 7377 3264
mp 6624 7378 3264
subst 6365 6366 6313 6601 7379
mp 6314 3264 7380
imp 1815 89
imp 4727 7382
imp 7383 89
imp 7384 89
imp 1137 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
= 169 472
imp 7394 89
all 7395
imp 7396 89
imp 7397 4548
all 7398
all 7399
imp 2978 89
imp 7400 7401
imp 7402 89
imp 7403 89
imp 1137 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
* 112 582
s 7413
+ 7414 1
= 7415 6278
imp 7416 89
all 7417
imp 7418 89
+ 6283 7413
= 17 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7419 7425
imp 7426 89
imp 7427 89
imp 6275 7428
imp 7429 89
imp 7430 89
imp 1137 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7412 7439
imp 2866 6231
all 7441
all 7442
* 112 719
s 7444
+ 7445 1
= 7446 547
imp 7447 89
all 7448
imp 7449 89
+ 552 7444
= 17 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
imp 7458 89
imp 7443 7459
imp 7460 89
imp 7461 89
imp 1137 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
imp 6245 7470
all 7471
spec 2899 376 3264
spec 7472 17 7473
spec 7440 5 7474
mp 7393 7475 3264
mp 6348 3264 7476
* 682 396
+ 7478 413
= 7479 6350
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
+ 7478 415
= 4636 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
* 699 399
+ 7495 400
= 4657 7496
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
+ 7495 397
= 7504 4564
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 4664
imp 7503 7512
+ 112 583
= 6246 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
+ 112 580
= 7522 6247
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 6254
imp 7521 7530
all 7531
* 127 376
+ 127 736
+ 112 738
= 7534 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
+ 112 736
+ 17 738
= 7543 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
= 7534 7544
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7551 7558
imp 7542 7559
all 7560
all 7561
spec 2930 472 3264
spec 7562 682 7563
spec 7532 7533 7564
spec 7513 3224 7565
= 6629 4838
imp 7567 89
all 7568
imp 7569 89
+ 4843 376
= 17 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
imp 7578 5917
imp 7579 89
imp 7580 89
imp 1137 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 89
all 7587
imp 7588 89
= 4681 5034
imp 7590 89
all 7591
imp 7592 89
+ 5039 472
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 5950
imp 7602 89
imp 7603 89
imp 1137 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
+ 17 397
= 7613 7496
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 5991 7620
imp 7612 7621
imp 6633 7622
imp 6664 7623
imp 6660 7624
imp 579 7625
imp 2787 7626
imp 2745 7627
imp 4059 6010
all 7629
imp 7630 89
imp 6758 7631
imp 7632 89
imp 7633 89
imp 1137 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 4059 6040
all 7643
imp 7644 89
imp 6784 7645
imp 7646 89
imp 7647 89
imp 1137 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
+ 17 580
+ 7413 583
= 7657 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
imp 7656 7665
imp 7642 7666
imp 6705 7667
imp 6743 7668
imp 6739 7669
imp 1830 7670
imp 2787 7671
imp 2745 7672
all 7673
imp 6873 1174
imp 6875 386
imp 7676 89
imp 7675 7677
imp 7678 89
imp 7679 1194
imp 7680 89
imp 7681 89
imp 321 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 4902 7690
all 7691
imp 7692 89
imp 6865 7693
imp 7694 89
imp 7695 89
imp 1137 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 6934 1174
imp 6936 386
imp 7706 89
imp 7705 7707
imp 7708 89
imp 7709 1194
imp 7710 89
imp 7711 89
imp 321 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 4902 7720
all 7721
imp 7722 89
imp 6916 7723
imp 7724 89
imp 7725 89
imp 1137 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
+ 17 736
+ 7444 738
= 7735 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7734 7743
imp 7704 7744
imp 6816 7745
imp 6712 7746
imp 6850 7747
imp 718 7748
imp 2787 7749
imp 2745 7750
all 7751
all 7752
imp 7102 1174
imp 7104 386
imp 7755 89
imp 7754 7756
imp 7757 89
imp 7758 1194
imp 7759 89
imp 7760 89
imp 321 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 5099 7769
all 7770
imp 7771 89
imp 7020 7772
imp 7773 89
imp 7774 89
imp 1137 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7150 1174
imp 7152 386
imp 7785 89
imp 7784 7786
imp 7787 89
imp 7788 1194
imp 7789 89
imp 7790 89
imp 321 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 5099 7799
all 7800
imp 7801 89
imp 7145 7802
imp 7803 89
imp 7804 89
imp 1137 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
all 7811
imp 7812 89
+ 17 720
* 112 722
+ 7815 723
= 7814 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
imp 7813 7823
imp 7783 7824
imp 3719 7825
imp 2332 7826
imp 7005 7827
imp 3689 7828
imp 2787 7829
imp 2745 7830
all 7831
all 7832
all 7833
imp 7286 1174
imp 7288 386
imp 7836 89
imp 7835 7837
imp 7838 89
imp 7839 1194
imp 7840 89
imp 7841 89
imp 321 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 480 7850
all 7851
imp 7852 89
imp 2683 7853
imp 7854 89
imp 7855 89
imp 1137 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7322 1174
imp 7324 386
imp 7866 89
imp 7865 7867
imp 7868 89
imp 7869 1194
imp 7870 89
imp 7871 89
imp 321 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 480 7880
all 7881
imp 7882 89
imp 2709 7883
imp 7884 89
imp 7885 89
imp 1137 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
* 112 3692
+ 7895 2251
= 2724 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7894 7903
imp 7864 7904
imp 1995 7905
imp 2332 7906
imp 7236 7907
imp 2398 7908
imp 2787 7909
imp 2745 7910
all 7911
all 7912
all 7913
all 7914
spec 2938 376 3264
spec 7915 472 7916
spec 7834 699 7917
spec 7753 1 7918
spec 7674 127 7919
spec 7628 682 7920
mp 2745 7921 3264
mp 2787 7922 3264
mp 394 7923 3264
mp 4712 7924 3264
mp 480 7925 3264
mp 4685 7926 3264
mp 5898 7927 3264
mp 7589 7928 3264
mp 7494 7566 7929
= 4414 5784
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
+ 699 397
+ 127 400
= 7938 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
all 7944
imp 7945 89
* 699 17
+ 7947 397
+ 146 400
= 7948 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7946 7956
+ 472 580
= 7958 7514
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
* 472 17
+ 7966 580
+ 1018 583
= 7967 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7965 7975
all 7976
+ 146 736
+ 1018 738
= 7978 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7542 7986
all 7987
all 7988
spec 2951 472 3264
spec 7989 127 7990
spec 7977 5 7991
spec 7957 376 7992
mp 7937 7993 3264
mp 7486 7930 7994
mp 6357 7477 7995
intro 7996
mp 6360 7381 7997
intro 7998
mp 6363 6364 7999
intro 8000
mp 6311 6312 8001
intro 8002
intro 8003
mp 480 3264 3264
intro 8005
intro 8006
mp 4713 3264 8007
intro 8008
dne 8009
mp 480 8004 8010
intro 8011
mp 4712 3264 3264
intro 8013
intro 8014
mp 4713 3264 8015
intro 8016
dne 8017
mp 4712 8012 8018
intro 8019
mp 4714 8020 3264
mp 6266 3264 8021
intro 8022
gen 8023
mp 4716 3264 8024
intro 8025
dne 8026
mp 4676 3264 8027
intro 8028
mp 4718 6214 8029
intro 8030
dne 8031
intro 8032
mp 4275 3264 3264
intro 8034
intro 8035
mp 4277 3264 8036
intro 8037
dne 8038
mp 4275 8033 8039
intro 8040
intro 5782
intro 8042
mp 4277 3264 8043
intro 8044
dne 8045
mp 4246 8041 8046
intro 8047
mp 4278 3264 3264
intro 8049
intro 8050
mp 4280 3264 8051
intro 8052
dne 8053
mp 4278 8048 8054
intro 8055
mp 2994 3264 3264
intro 8057
intro 8058
mp 4280 3264 8059
intro 8060
dne 8061
mp 2994 8056 8062
intro 8063
mp 4281 8064 3264
mp 4676 3264 8065
intro 8066
gen 8067
mp 4283 3264 8068
intro 8069
dne 8070
mp 4655 3264 8071
intro 8072
gen 8073
mp 4286 4634 8074
intro 8075
dne 8076
mp 4267 3264 8077
intro 8078
gen 8079
mp 3966 4215 8080
intro 8081
dne 8082
mp 3934 3264 8083
intro 8084
gen 8085
mp 3657 3882 8086
intro 8087
dne 8088
intro 8089
intro 8090
gen 8091
gen 8092
intro 8093
intro 8094
gen 8095
mp 3136 3644 8096
intro 8097
intro 8098
intro 8099
gen 8100
gen 8101
intro 8102
* 225 112
+ 8104 2249
+ 2011 2251
= 8105 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
* 682 127
+ 8114 1947
+ 2644 1949
= 8115 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
* 682 1018
+ 8104 8124
= 8125 8106
imp 8126 89
all 8127
imp 8128 89
spec 8121 69 3264
* 225 69
+ 146 8131
* 225 70
+ 1018 8133
= 8132 8134
spec 8127 70 3264
= 8125 1
* 2901 17
+ 225 891
* 8139 112
= 8140 1
* 2902 17
+ 127 2249
* 8143 112
= 8144 1
* 17 225
* 1 8146
+ 8147 2203
* 682 148
+ 2011 8149
= 1 8150
= 8150 1
+ 2203 8147
* 112 127
+ 8154 1
+ 1 8154
= 8155 8156
spec 15 2203 3264
spec 8157 8147 8158
+ 2203 8133
+ 8154 8149
= 8161 8155
= 8149 1
* 1 17
* 225 8164
* 5 112
* 682 8166
= 8167 1
* 1 447
* 682 112
* 5 8170
= 8171 59
* 1 682
= 2251 8173
spec 66 225 3264
spec 8174 17 8175
refl 8169
law 8177
subst 8172 447 8146 8176 8178
* 1 225
* 8180 17
* 5 682
* 8182 1
* 5 2251
= 8183 8184
spec 86 1 3264
spec 85 225 8186
spec 8185 17 8187
* 975 17
* 2249 112
= 8190 6584
spec 8174 1 8175
refl 8189
law 8193
subst 8191 975 8180 8192 8194
= 1 8190
* 2249 1
* 682 59
= 8197 8198
* 1947 1
* 699 59
= 8200 8201
all 8202
spec 86 225 3264
spec 8203 1 8204
spec 8199 17 8205
subst 8196 8189 8165 8206 8194
subst 8168 8189 8181 8195 8207
subst 8168 8181 8169 8188 8208
subst 8168 8169 8147 8179 8209
= 8149 2251
= 1345 6584
spec 66 17 3264
spec 8212 1 8213
refl 8133
law 8215
subst 8211 70 8164 8214 8216
subst 8163 8165 8147 8210 8217
refl 8160
law 8219
subst 8162 8133 8147 8218 8220
+ 1 8149
= 8150 8222
* 1 127
= 990 8224
spec 66 112 3264
spec 8225 17 8226
refl 8134
law 8228
subst 8223 1018 2203 8227 8229
subst 8152 8160 8153 8221 8230
subst 8152 8153 8148 8159 8231
subst 8151 8134 8148 8232 8229
+ 8180 112
* 8234 17
+ 8182 127
* 8236 112
= 8237 1
+ 8181 1018
* 8182 112
+ 8240 2011
= 8241 1
+ 8147 1018
* 112 682
* 5 8244
+ 8245 2011
+ 8245 1
= 8246 8247
refl 8243
law 8249
subst 8248 1018 2203 8227 8250
+ 1 2011
= 8241 8252
= 8240 1
subst 8254 8169 8147 8179 8188
refl 8239
law 8256
subst 8253 8181 8147 8255 8257
subst 8242 8243 8148 8251 8258
* 8236 1
+ 8183 990
= 8260 8261
* 17 699
+ 8263 5
* 8264 1
* 8263 1
+ 8266 59
= 8265 8267
all 8268
spec 80 8180 3264
spec 8269 112 8270
spec 8262 17 8271
subst 8238 8239 8148 8259 8272
= 8144 6584
= 8143 1
+ 112 8180
+ 1 127
= 128 8277
spec 15 112 3264
spec 8278 8180 8279
= 8143 128
refl 2902
law 8282
subst 8281 975 8180 8192 8283
subst 8275 8276 8234 8280 8284
refl 8142
law 8286
subst 8274 2902 8234 8285 8287
subst 8145 8235 8148 8273 8288
subst 8145 8148 8134 8233 8289
= 8140 6584
refl 8138
law 8292
subst 8291 2901 2902 3264 8293
subst 8141 8142 8134 8290 8294
* 5 8146
* 17 127
+ 8296 8297
= 1 8140
+ 1138 127
* 8300 17
* 17 682
+ 8302 225
* 8303 112
= 8304 1
* 1138 17
+ 8306 146
* 8302 112
+ 8308 8104
= 8309 1
+ 8296 146
* 17 8244
+ 8312 8104
+ 8312 1
= 8313 8314
= 975 8180
spec 66 127 3264
spec 8316 17 8317
refl 8311
law 8319
subst 8315 146 8297 8318 8320
+ 1 8104
= 8309 8322
= 8308 1
* 5 447
* 17 8170
= 8326 70
refl 8325
law 8328
subst 8327 447 8146 8176 8329
* 8302 1
* 17 2251
= 8331 8332
* 148 1
* 112 59
= 8334 8335
all 8336
spec 86 5 3264
spec 8337 225 8338
spec 8333 17 8339
subst 8324 8325 8296 8330 8340
refl 8307
law 8342
subst 8323 8306 8296 8341 8343
subst 8310 8311 8298 8321 8344
* 8303 1
+ 8331 975
= 8346 8347
+ 2725 5
* 8349 1
* 2725 1
+ 8351 59
= 8350 8352
all 8353
spec 80 1138 3264
spec 8354 127 8355
spec 8348 17 8356
subst 8305 8307 8298 8345 8357
= 8139 1
+ 127 1138
+ 1 225
= 4587 8361
spec 15 127 3264
spec 8362 1138 8363
= 8139 4587
spec 8174 5 8175
refl 2901
law 8367
subst 8365 973 1138 8366 8368
subst 8359 8360 8300 8364 8369
subst 8291 2901 8300 8370 8293
subst 8141 8301 8298 8358 8371
subst 8299 8138 8298 8372 8293
+ 8297 8296
+ 2870 1
+ 1 2870
= 8375 8376
spec 15 8297 3264
spec 8377 8296 8378
+ 8297 8131
+ 2870 8124
= 8381 8375
= 8124 1
* 5 17
* 225 8384
* 682 2203
= 8386 1
* 973 17
* 891 112
= 8389 6584
refl 8388
law 8391
subst 8390 973 1138 8366 8392
= 1 8389
* 891 1
* 682 70
= 8395 8396
spec 8203 5 8204
spec 8397 17 8398
subst 8394 8388 8385 8399 8392
subst 8387 8388 8306 8393 8400
subst 8387 8306 8325 8340 8401
subst 8387 8325 8296 8330 8402
= 8124 2251
spec 8212 5 8213
refl 8131
law 8406
subst 8404 69 8384 8405 8407
subst 8383 8385 8296 8403 8408
refl 8380
law 8410
subst 8382 8131 8296 8409 8411
+ 1 8124
= 8125 8413
refl 8132
law 8415
subst 8414 146 8297 8318 8416
subst 8137 8380 8374 8412 8417
subst 8137 8374 8298 8379 8418
subst 8137 8298 8138 8373 8419
subst 8137 8138 8134 8295 8420
mp 8135 8136 8421
intro 8422
mp 8129 8130 8423
intro 8424
mp 8123 3264 8425
intro 8426
gen 8427
mp 2905 3264 8428
intro 8429
dne 8430
mp 8113 3264 8431
intro 8432
gen 8433
mp 2908 3264 8434
intro 8435
dne 8436
intro 8437
gen 8438
gen 8439
gen 8440
gen 8441
mp 2952 8103 8442
intro 8443
* 682 225
+ 8445 1947
= 8446 1969
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 1965 8454
imp 8455 89
imp 8456 89
imp 2401 8457
imp 8458 89
imp 8459 89
imp 1958 8460
imp 8461 89
imp 8462 89
imp 1946 8463
imp 8464 89
imp 8465 89
imp 1934 8466
imp 8467 89
= 880 3937
imp 8469 89
all 8470
imp 8471 89
+ 3942 225
= 17 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
imp 8480 4301
imp 8481 89
imp 8482 89
imp 1137 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
= 224 4836
imp 8492 89
all 8493
imp 8494 89
= 7 4836
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 8495 8500
imp 8501 89
imp 8502 89
imp 785 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
imp 8508 1174
imp 8508 89
imp 8510 386
imp 8511 89
imp 8509 8512
imp 8513 89
imp 8514 1194
imp 8515 89
imp 8516 89
imp 321 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 443 8525
all 8526
imp 8527 89
imp 3950 8528
imp 8529 89
imp 8530 89
imp 1137 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
+ 17 1947
* 127 472
+ 8541 1949
= 8540 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 8539 8549
imp 8491 8550
imp 919 8551
imp 1995 8552
imp 8468 8553
imp 1934 8554
= 341 682
imp 8556 89
all 8557
imp 8558 89
= 4601 699
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8559 8564
imp 8565 89
* 699 682
+ 8567 864
= 8568 893
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 887 8576
imp 8577 89
imp 8578 89
imp 8566 8579
imp 8580 89
imp 8581 89
imp 875 8582
imp 8583 89
imp 8584 89
imp 863 8585
imp 8586 89
imp 8587 89
imp 848 8588
imp 8589 89
= 224 4314
imp 8591 89
all 8592
imp 8593 89
+ 4319 127
= 17 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
imp 8602 4346
imp 8603 89
imp 8604 89
imp 1137 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
= 224 5032
imp 8614 89
all 8615
imp 8616 89
= 7 5032
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8617 8622
imp 8623 89
imp 8624 89
imp 3752 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 1174
imp 8630 89
imp 8632 386
imp 8633 89
imp 8631 8634
imp 8635 89
imp 8636 1194
imp 8637 89
imp 8638 89
imp 321 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 616 8647
all 8648
imp 8649 89
imp 4369 8650
imp 8651 89
imp 8652 89
imp 1137 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
+ 17 864
* 112 376
+ 8663 866
= 8662 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
imp 8661 8671
imp 8613 8672
imp 8563 8673
imp 919 8674
imp 8590 8675
imp 848 8676
all 8677
= 341 699
imp 8679 89
all 8680
imp 8681 89
= 4751 472
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8682 8687
imp 8688 89
= 357 472
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 1673 8694
imp 8695 89
* 472 127
+ 8697 849
= 8698 852
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8696 8706
imp 8707 89
imp 8708 89
imp 8689 8709
imp 8710 89
imp 8711 89
imp 1392 8712
imp 8713 89
imp 8714 89
imp 1382 8715
imp 8716 89
imp 8717 89
imp 1370 8718
imp 8719 89
= 357 699
imp 8721 89
all 8722
imp 8723 89
imp 4502 5822
imp 8725 89
imp 8726 89
imp 1137 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
+ 17 849
* 112 381
+ 8737 851
= 8736 8738
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8735 8745
imp 4490 8746
imp 8686 8747
imp 8724 8748
imp 8720 8749
imp 1370 8750
all 8751
all 8752
= 357 376
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 1673 8758
imp 8759 89
+ 2644 413
= 8761 449
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 8768 89
imp 8760 8769
imp 8770 89
imp 8771 89
imp 435 8772
imp 8773 89
imp 8774 89
imp 424 8775
imp 8776 89
imp 8777 89
imp 412 8778
imp 8779 89
imp 8780 89
imp 394 8781
imp 8782 89
= 224 4838
imp 8784 89
all 8785
imp 8786 89
+ 4843 127
= 17 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
imp 8787 8793
imp 8794 89
imp 4928 1883
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 1174
imp 8800 89
imp 8802 386
imp 8803 89
imp 8801 8804
imp 8805 89
imp 8806 1194
imp 8807 89
imp 8808 89
imp 321 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 758 8817
all 8818
imp 8819 89
imp 8795 8820
imp 8821 89
imp 8822 89
imp 1137 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 4928 2504
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 1174
imp 8836 89
imp 8838 386
imp 8839 89
imp 8837 8840
imp 8841 89
imp 8842 1194
imp 8843 89
imp 8844 89
imp 321 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
imp 758 8853
all 8854
imp 8855 89
imp 4979 8856
imp 8857 89
imp 8858 89
imp 1137 8859
imp 8860 89
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
= 5783 6350
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8867 8874
imp 8831 8875
imp 432 8876
imp 2332 8877
imp 8783 8878
imp 394 8879
all 8880
all 8881
all 8882
+ 582 1949
= 2612 8884
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
+ 399 2249
= 8896 2625
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
+ 399 2251
= 2645 8905
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 2643 8913
imp 8914 89
imp 8915 89
imp 2636 8916
imp 8917 89
imp 8918 89
imp 8904 8919
imp 8920 89
imp 8921 89
imp 8895 8922
imp 8923 89
imp 8924 89
imp 2398 8925
imp 8926 89
+ 5065 738
= 1831 8928
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
+ 4126 580
= 8940 1844
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
= 1858 4127
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
imp 8955 89
imp 1857 8956
imp 8957 89
imp 8958 89
imp 1855 8959
imp 8960 89
imp 8961 89
imp 8948 8962
imp 8963 89
imp 8964 89
imp 8939 8965
imp 8966 89
imp 8967 89
imp 1830 8968
imp 8969 89
imp 8970 1883
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
imp 8975 1174
imp 8975 89
imp 8977 386
imp 8978 89
imp 8976 8979
imp 8980 89
imp 8981 1194
imp 8982 89
imp 8983 89
imp 321 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 480 8992
all 8993
imp 8994 89
imp 2683 8995
imp 8996 89
imp 8997 89
imp 1137 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 8970 2504
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 1174
imp 9011 89
imp 9013 386
imp 9014 89
imp 9012 9015
imp 9016 89
imp 9017 1194
imp 9018 89
imp 9019 89
imp 321 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 480 9028
all 9029
imp 9030 89
imp 2709 9031
imp 9032 89
imp 9033 89
imp 1137 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
* 112 399
+ 9043 2251
= 2724 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 9042 9051
imp 9006 9052
imp 1995 9053
imp 2332 9054
imp 8927 9055
imp 2398 9056
all 9057
all 9058
all 9059
all 9060
spec 2744 225 3264
spec 9061 127 9062
spec 8883 112 9063
spec 8753 17 9064
spec 8678 5 9065
spec 8555 1 9066
intro 9067
intro 9068
gen 9069
gen 9070
gen 9071
gen 9072
gen 9073
gen 9074
mp 2939 8444 9075
intro 9076
+ 112 2251
= 3195 9078
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
+ 682 1947
+ 127 1949
= 9086 9087
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
= 3025 9087
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
+ 699 864
+ 225 866
= 9101 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
+ 472 849
+ 682 851
= 9110 9111
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
* 472 133
+ 699 9119
= 9120 9102
imp 9121 89
all 9122
imp 9123 89
spec 9116 135 3264
* 699 135
+ 682 9126
* 699 25
+ 127 9128
= 9127 9129
spec 9122 25 3264
= 9120 1
* 699 112
+ 682 9133
+ 9134 1947
+ 699 8697
+ 9136 7966
= 9137 1
+ 225 7947
+ 9139 1947
* 472 112
+ 682 9141
+ 9142 7966
= 9143 1
+ 3025 7947
+ 682 7966
+ 9146 9141
= 9147 1
+ 9087 7947
+ 225 864
+ 9150 9141
= 9151 1
* 1 699
+ 8263 127
+ 9153 9154
* 472 135
+ 225 9156
= 1 9157
= 9157 1
+ 9153 8263
+ 127 9160
* 112 472
+ 3267 9162
+ 225 9163
= 9164 1
+ 127 8263
+ 9153 9166
+ 225 9162
+ 3267 9168
+ 3267 1
= 9169 9170
spec 8362 8263 8363
refl 9167
law 9173
subst 9171 9166 9154 9172 9174
+ 225 9170
+ 3267 4587
= 9176 9177
+ 682 8
+ 5 4596
= 9179 9180
all 9181
spec 34 127 3264
spec 9182 9153 9183
spec 9178 8263 9184
subst 9165 9167 9155 9175 9185
= 9157 4587
= 9156 1
* 699 42
+ 5 112
* 472 9190
= 9191 1
+ 1949 7947
+ 864 9141
= 9194 1
+ 9153 7947
+ 3267 9141
= 9197 9170
* 1 472
= 866 9199
spec 66 699 3264
spec 9200 17 9201
refl 9196
law 9203
subst 9198 7947 8263 9202 9204
+ 1 9141
= 9194 9206
spec 9200 1 9201
refl 9193
law 9209
subst 9207 1949 9153 9208 9210
subst 9195 9196 9160 9205 9211
* 472 8
+ 864 866
= 9213 9214
* 376 8
+ 849 851
= 9216 9217
all 9218
spec 74 699 3264
spec 9219 1 9220
spec 9215 17 9221
subst 9192 9193 9160 9212 9222
= 9156 866
spec 6482 1 6483
refl 9128
law 9226
subst 9224 25 42 9225 9227
subst 9188 9189 9160 9223 9228
refl 9129
law 9230
subst 9187 9128 9160 9229 9231
subst 9159 9161 9155 9186 9232
subst 9158 9129 9155 9233 9231
+ 9153 127
+ 9235 8263
+ 3267 225
+ 9237 9162
= 9238 1
+ 9237 1
= 9240 9177
* 17 376
+ 9242 5
+ 9243 1
+ 9242 8
= 9244 9245
all 9246
spec 23 9153 3264
spec 9247 127 9248
spec 9241 8263 9249
subst 9239 9167 9155 9175 9250
+ 9235 7947
+ 9237 9141
= 9253 9240
refl 9252
law 9255
subst 9254 7947 8263 9202 9256
= 9151 9206
= 9150 1
+ 127 9153
spec 8362 9153 8363
= 9150 4587
refl 9087
law 9263
subst 9262 1949 9153 9208 9264
subst 9259 9260 9235 9261 9265
refl 9149
law 9267
subst 9258 9087 9235 9266 9268
subst 9152 9252 9236 9257 9269
subst 9152 9236 9155 9251 9270
subst 9152 9155 9129 9234 9271
= 9147 9206
refl 9145
law 9274
subst 9273 3025 9087 3264 9275
subst 9148 9149 9129 9272 9276
+ 8263 225
+ 2832 9278
= 1 9147
+ 2832 225
+ 9281 8263
* 17 472
+ 9283 682
+ 9284 9162
= 9285 1
+ 225 8263
+ 2832 9287
+ 682 9162
+ 9283 9289
+ 9283 1
= 9290 9291
+ 1 682
= 4596 9293
spec 15 225 3264
spec 9294 8263 9295
refl 9288
law 9297
subst 9292 9287 9278 9296 9298
+ 9284 1
+ 9283 4596
= 9300 9301
+ 8663 5
+ 9303 1
+ 8663 8
= 9304 9305
all 9306
spec 23 2832 3264
spec 9307 225 9308
spec 9302 8263 9309
subst 9286 9288 9279 9299 9310
+ 9281 7947
+ 9284 9141
= 9313 9300
refl 9312
law 9315
subst 9314 7947 8263 9202 9316
= 9146 1
+ 225 2832
spec 9294 2832 9295
= 9146 4596
spec 9200 5 9201
refl 3025
law 9323
subst 9321 1947 2832 9322 9324
subst 9318 9319 9281 9320 9325
subst 9273 3025 9281 9326 9275
subst 9148 9312 9282 9317 9327
subst 9148 9282 9279 9311 9328
subst 9280 9145 9279 9329 9275
+ 9278 2832
+ 9162 682
+ 9332 9283
= 9333 1
+ 8263 9281
+ 9162 9291
+ 9162 1
+ 9283 9337
= 9336 9338
+ 7533 8
+ 7533 1
+ 5 9341
= 9340 9342
all 9343
spec 34 8263 3264
spec 9344 2832 9345
spec 9339 225 9346
+ 8263 9319
+ 682 9283
+ 9162 9349
= 9350 9337
refl 9348
law 9352
subst 9351 9319 9281 9320 9353
+ 9332 1
+ 9162 4596
= 9355 9356
+ 7533 5
+ 9358 1
= 9359 9340
all 9360
spec 23 8263 3264
spec 9361 225 9362
spec 9357 2832 9363
subst 9334 9348 9335 9354 9364
subst 9334 9335 9279 9347 9365
+ 9278 1947
+ 9332 7966
= 9368 9355
refl 9367
law 9370
subst 9369 1947 2832 9322 9371
+ 1 7966
= 9143 9373
= 9142 1
= 9142 4596
refl 9139
law 9377
subst 9376 7947 8263 9202 9378
subst 9375 9287 9278 9296 9379
refl 9140
law 9381
subst 9374 9139 9278 9380 9382
subst 9144 9367 9331 9372 9383
subst 9144 9331 9279 9366 9384
subst 9144 9279 9145 9330 9385
subst 9144 9145 9129 9277 9386
= 9137 9373
refl 9135
law 9389
subst 9388 9134 9139 3264 9390
subst 9138 9140 9129 9387 9391
+ 2725 682
+ 2832 9393
= 1 9137
+ 9393 2832
+ 8541 699
+ 9397 9283
= 9398 1
+ 2832 682
+ 2725 9400
+ 8541 9291
+ 8541 1
+ 9283 9403
= 9402 9404
* 225 376
+ 9406 8
+ 9406 1
+ 5 9408
= 9407 9409
all 9410
spec 34 2725 3264
spec 9411 2832 9412
spec 9405 682 9413
+ 682 2832
+ 2725 9415
+ 699 9283
+ 8541 9417
= 9418 9403
+ 1 699
= 4612 9420
spec 15 682 3264
spec 9421 2832 9422
refl 9416
law 9424
subst 9419 9415 9400 9423 9425
+ 9397 1
+ 8541 4612
= 9427 9428
+ 9406 5
+ 9430 1
= 9431 9407
all 9432
spec 23 2725 3264
spec 9433 682 9434
spec 9429 2832 9435
subst 9399 9416 9401 9426 9436
subst 9399 9401 9394 9414 9437
+ 9393 1947
+ 9397 7966
= 9440 9427
refl 9439
law 9442
subst 9441 1947 2832 9322 9443
= 9136 1
+ 682 2725
spec 9421 2725 9422
= 9136 4612
spec 9200 112 9201
refl 9134
law 9450
subst 9448 9133 2725 9449 9451
subst 9445 9446 9393 9447 9452
subst 9388 9134 9393 9453 9390
subst 9138 9439 9396 9444 9454
subst 9138 9396 9394 9438 9455
subst 9395 9135 9394 9456 9390
+ 2832 2725
+ 682 9458
+ 9283 8541
+ 699 9460
= 9461 1
+ 2832 9446
+ 699 8541
+ 9283 9464
= 9465 9291
refl 9463
law 9467
subst 9466 9446 9393 9447 9468
+ 699 9291
+ 9283 4612
= 9470 9471
+ 472 8
+ 472 1
+ 5 9474
= 9473 9475
all 9476
spec 34 682 3264
spec 9477 2832 9478
spec 9472 2725 9479
subst 9462 9463 9394 9469 9480
= 9120 4612
= 9119 1
* 699 9190
+ 17 127
* 472 9485
= 9486 1
+ 1947 9133
+ 7966 8697
= 9489 1
+ 2832 9133
+ 9283 8697
= 9492 9291
refl 9491
law 9494
subst 9493 9133 2725 9449 9495
+ 1 8697
= 9489 9497
refl 9488
law 9499
subst 9498 1947 2832 9322 9500
subst 9490 9491 9458 9496 9501
* 472 25
+ 7966 866
= 9503 9504
spec 9219 5 9220
spec 9505 112 9506
subst 9487 9488 9458 9502 9507
= 9119 866
spec 8278 5 8279
refl 9126
law 9511
subst 9509 135 9190 9510 9512
subst 9483 9484 9458 9508 9513
refl 9127
law 9515
subst 9482 9126 9458 9514 9516
subst 9132 9459 9394 9481 9517
subst 9132 9394 9135 9457 9518
subst 9132 9135 9129 9392 9519
mp 9130 9131 9520
intro 9521
mp 9124 9125 9522
intro 9523
mp 9118 3264 9524
intro 9525
gen 9526
mp 9097 3264 9527
intro 9528
dne 9529
mp 9109 3264 9530
intro 9531
gen 9532
mp 9100 3264 9533
intro 9534
dne 9535
mp 9094 3264 9536
intro 9537
gen 9538
mp 2905 3264 9539
intro 9540
dne 9541
mp 9085 3264 9542
intro 9543
gen 9544
mp 2908 3264 9545
intro 9546
dne 9547
intro 9548
intro 9549
gen 9550
gen 9551
gen 9552
gen 9553
mp 2931 9077 9554
intro 9555
imp 6318 3282
all 9557
all 9558
* 127 682
s 9560
+ 9561 1
= 9562 2016
imp 9563 89
all 9564
imp 9565 89
+ 2021 9560
= 17 9567
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
imp 9566 9572
imp 9573 89
imp 9574 89
imp 9559 9575
imp 9576 89
imp 9577 89
imp 1137 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 6272 3239
all 9587
all 9588
* 225 699
s 9590
+ 9591 1
= 9592 6278
imp 9593 89
all 9594
imp 9595 89
+ 6283 9590
= 17 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9596 9602
imp 9603 89
imp 9604 89
imp 9589 9605
imp 9606 89
imp 9607 89
imp 1137 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
= 7 1581
imp 9617 89
all 9618
imp 9619 89
* 1 1581
+ 9621 5
= 682 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9620 9627
imp 9628 89
imp 9629 292
imp 6272 9630
all 9631
all 9632
imp 9633 89
imp 9604 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
s 2668
* 9642 5
s 9643
= 357 9644
imp 9645 89
all 9646
imp 9647 89
* 1 9644
+ 9649 112
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9648 9655
imp 9656 89
= 169 3051
imp 9658 89
all 9659
imp 9660 89
imp 1702 292
imp 9661 9662
all 9663
all 9664
imp 9665 89
imp 9657 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
= 376 1776
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 1774 9679
imp 9680 89
imp 9681 292
imp 1768 9682
all 9683
all 9684
imp 9685 89
imp 1073 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
all 9694
all 9695
spec 1799 5 3264
spec 9696 1 9697
spec 1797 246 9698
spec 9674 8297 9699
imp 9661 3180
all 9701
all 9702
* 682 472
s 9704
+ 9705 1
= 9706 9644
imp 9707 89
all 9708
imp 9709 89
+ 9649 9704
= 17 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 89
imp 9703 9719
imp 9720 89
imp 9721 89
imp 1137 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
= 169 2492
imp 9731 89
all 9732
imp 9733 89
imp 9734 3010
all 9735
all 9736
* 699 376
s 9738
+ 9739 1
s 3935
* 9741 5
s 9742
= 9740 9743
imp 9744 89
all 9745
imp 9746 89
* 1 9743
+ 9748 9738
= 17 9749
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
imp 9747 9754
imp 9755 89
imp 9756 89
imp 9737 9757
imp 9758 89
imp 9759 89
imp 1137 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
= 112 1130
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 1129 9773
imp 9774 89
= 225 285
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 283 9780
imp 9781 89
= 225 3172
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
imp 3171 9787
imp 9788 89
imp 9782 9789
imp 9661 9790
all 9791
all 9792
= 112 9711
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 9710 9798
imp 9799 89
imp 9800 89
imp 9793 9801
imp 9802 89
imp 9803 89
imp 9775 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
spec 9766 5 3264
spec 9807 1 3264
s 6427
= 375 9812
imp 9813 89
all 9814
imp 9815 89
* 1 9812
+ 9817 51
= 127 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9816 9823
imp 9824 89
= 341 683
imp 9826 89
all 9827
imp 9828 89
= 341 2668
imp 9830 89
all 9831
imp 9832 89
* 51 127
s 9834
= 7 9835
imp 9836 89
all 9837
imp 9838 89
* 1 9835
+ 9840 5
= 225 9841
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
imp 9839 9846
imp 9847 89
s 6425
= 7 9849
imp 9850 89
all 9851
imp 9852 89
* 1 9849
+ 9854 5
= 112 9855
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 9853 9860
imp 9861 89
imp 9848 9862
imp 9833 9863
spec 9632 0 3264
spec 9864 51 9865
spec 1470 225 3264
mp 9829 9866 9867
mp 9825 9868 3264
mp 1137 3264 9869
= 5 699
imp 9871 89
* 1141 225
s 9873
= 3226 9874
imp 9875 89
all 9876
imp 9877 89
* 1 9874
+ 9879 3224
= 682 9880
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 9878 9885
imp 9886 89
+ 1141 1
= 9888 3935
imp 9889 89
all 9890
imp 9891 89
+ 498 1
= 9893 3051
imp 9894 89
all 9895
imp 9896 89
* 498 682
s 9898
= 7 9899
imp 9900 89
all 9901
imp 9902 89
* 1 9899
+ 9904 5
= 699 9905
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
imp 9903 9910
imp 9911 89
= 7 500
imp 9913 89
all 9914
imp 9915 89
+ 505 5
= 225 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9916 9922
imp 9923 89
imp 9912 9924
imp 9897 9925
imp 1783 9629
imp 9734 9927
all 9928
spec 9929 6 3264
spec 9926 9199 9930
= 357 5
imp 9932 89
all 9933
imp 9934 89
= 9893 6
imp 9936 89
all 9937
imp 9938 89
imp 9935 9939
spec 175 6 3264
spec 9940 699 9941
mp 7397 9942 3264
mp 9892 9931 9943
* 246 682
s 9945
= 7 9946
imp 9947 89
all 9948
imp 9949 89
* 1 9946
+ 9951 5
= 699 9952
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9950 9957
imp 9958 89
= 3167 9899
imp 9960 89
all 9961
imp 9962 89
+ 9904 3165
= 699 9964
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 9963 9969
imp 9970 89
imp 9959 9971
imp 8757 9972
* 1141 699
s 9974
= 2997 9975
imp 9976 89
all 9977
imp 9978 89
* 1 9975
+ 9980 2995
= 472 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9979 9986
imp 9987 89
imp 1783 9988
imp 5402 9989
all 9990
spec 9991 5 3264
spec 9973 1 9992
mp 7397 9993 3264
all 9929
= 169 4836
imp 9996 89
all 9997
imp 9998 89
imp 9999 2811
all 10000
all 10001
= 357 3051
imp 10003 89
all 10004
imp 10005 89
imp 333 9959
imp 10006 10007
imp 10002 10008
= 169 5032
imp 10010 89
all 10011
imp 10012 89
* 168 376
s 10014
= 7 10015
imp 10016 89
all 10017
imp 10018 89
* 1 10015
+ 10020 5
= 381 10021
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
imp 10019 10026
imp 10027 89
imp 10028 1783
imp 10013 10029
all 10030
all 10031
imp 9629 1783
imp 9734 10033
imp 10032 10034
all 10035
* 168 381
s 10037
= 7 10038
imp 10039 89
all 10040
imp 10041 89
* 1 10038
+ 10043 5
= 396 10044
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 10042 10049
imp 10050 89
imp 10051 2810
imp 1687 10052
all 10053
all 10054
imp 1702 2810
imp 1007 10056
imp 10055 10057
all 10058
all 10059
* 168 396
s 10061
= 7 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 5
= 399 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
= 381 1695
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 1693 10080
imp 10081 89
imp 10075 10082
imp 1687 10083
all 10084
all 10085
= 472 1743
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 1741 10091
imp 10092 89
imp 10093 10028
imp 1007 10094
imp 10086 10095
all 10096
all 10097
all 10098
* 168 399
s 10100
= 7 10101
imp 10102 89
all 10103
imp 10104 89
* 1 10101
+ 10106 5
= 582 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 10105 10112
imp 10113 89
imp 10114 1702
imp 1687 10115
all 10116
all 10117
imp 2821 10051
imp 1007 10119
imp 10118 10120
all 10121
all 10122
all 10123
all 10124
= 719 2803
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
imp 2801 10130
imp 10131 89
imp 10132 1702
imp 1687 10133
all 10134
all 10135
= 399 1695
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 1693 10141
imp 10142 89
imp 2821 10143
imp 1007 10144
imp 10136 10145
all 10146
all 10147
all 10148
all 10149
all 10150
spec 2830 225 3264
spec 10151 127 10152
spec 10125 112 10153
spec 10099 17 10154
spec 10060 2668 10155
spec 10036 5 10156
spec 10009 1 10157
mp 9995 10158 3264
mp 6272 10159 3264
mp 292 10160 3264
mp 9629 9994 10161
mp 9887 9944 10162
intro 10163
= 25 472
imp 10165 89
all 10166
imp 10167 89
= 17 1
imp 10169 89
imp 10170 9935
imp 121 10171
spec 210 5 3264
spec 10172 699 10173
= 357 6
imp 10175 89
all 10176
imp 10177 89
imp 10178 121
spec 1493 5 3264
spec 10179 699 10180
mp 6272 10181 3264
mp 10168 10174 10182
mp 9872 10183 3264
mp 7397 10164 10184
mp 3238 3264 10185
intro 10186
* 17 381
s 10188
+ 10189 1
s 6
* 10191 127
s 10192
= 10190 10193
imp 10194 89
all 10195
imp 10196 89
* 1 10193
+ 10198 10188
= 225 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 10197 10204
imp 10205 89
subst 1174 5 699 3264 3619
s 3051
* 10208 127
s 10209
= 3167 10210
imp 10211 89
all 10212
imp 10213 89
* 1 10210
+ 10215 3165
= 225 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10214 10221
imp 10222 89
* 3935 112
s 10224
= 7 10225
imp 10226 89
all 10227
imp 10228 89
* 1 10225
+ 10230 5
= 127 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 10229 10236
imp 10237 89
= 4751 10225
imp 10239 89
all 10240
imp 10241 89
+ 10230 699
= 127 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
* 3051 127
s 10251
= 4681 10252
imp 10253 89
all 10254
imp 10255 89
* 1 10252
+ 10257 472
= 225 10258
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 10256 10263
imp 10264 89
= 7 10252
imp 10266 89
all 10267
imp 10268 89
+ 10257 5
= 225 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10269 10275
imp 10276 89
= 699 1
imp 10277 10278
imp 10265 10279
* 2492 225
s 10281
= 169 10282
imp 10283 89
all 10284
imp 10285 89
* 1 10282
+ 10287 17
= 682 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10286 10293
imp 10294 89
= 7 10282
imp 10296 89
all 10297
imp 10298 89
+ 10287 5
= 682 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10299 10305
imp 10306 89
imp 10307 104
imp 10295 10308
all 10309
= 169 9946
imp 10311 89
all 10312
imp 10313 89
+ 9951 17
= 699 10315
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
imp 10314 10320
imp 10321 89
imp 9959 104
imp 10322 10323
all 10324
all 10325
= 472 314
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 312 10331
imp 10332 89
= 472 326
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 325 10338
imp 10339 89
imp 10340 104
imp 10333 10341
all 10342
all 10343
all 10344
spec 339 112 3264
spec 10345 17 10346
spec 10326 699 10347
spec 10310 682 10348
spec 10280 1 10349
* 3935 225
s 10351
= 4751 10352
imp 10353 89
all 10354
imp 10355 89
* 1 10352
+ 10357 699
= 682 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10356 10363
imp 10364 89
= 4681 3935
imp 10366 89
all 10367
imp 10368 89
= 6629 3051
imp 10370 89
all 10371
imp 10372 89
* 3051 682
s 10374
= 7 10375
imp 10376 89
all 10377
imp 10378 89
* 1 10375
+ 10380 5
= 699 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10379 10386
imp 10387 89
imp 10388 10277
imp 10373 10389
spec 9929 699 3264
spec 10390 682 10391
spec 92 2668 3264
mp 10369 10392 10393
mp 10365 10394 3264
mp 10250 10350 10395
= 169 1620
imp 10397 89
all 10398
imp 10399 89
* 1 1620
+ 10401 17
= 225 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10400 10407
imp 10408 89
subst 10409 5 699 3264 3264
mp 10238 10396 10410
subst 10223 682 1 10411 3264
subst 10206 699 5 10207 10412
mp 3238 3264 10413
intro 10414
mp 9872 10187 10415
intro 10416
dne 10417
intro 10418
intro 10419
gen 10420
gen 10421
mp 9589 3264 10422
mp 9604 10423 3264
intro 10424
mp 9607 9870 10425
intro 10426
mp 9610 9811 10427
intro 10428
mp 9809 9810 10429
intro 10430
intro 10431
mp 9633 3264 3264
intro 10433
intro 10434
mp 9635 3264 10435
intro 10436
dne 10437
mp 9633 10432 10438
intro 10439
mp 9604 3264 3264
intro 10441
intro 10442
mp 9635 3264 10443
intro 10444
dne 10445
mp 9604 10440 10446
intro 10447
mp 9636 10448 3264
mp 9768 3264 10449
intro 10450
gen 10451
mp 9638 3264 10452
intro 10453
dne 10454
mp 9730 3264 10455
intro 10456
gen 10457
mp 9641 9700 10458
intro 10459
dne 10460
intro 10461
mp 1073 3264 3264
intro 10463
intro 10464
mp 2852 3264 10465
intro 10466
dne 10467
mp 1073 10462 10468
intro 10469
mp 2850 3264 3264
intro 10471
intro 10472
mp 2852 3264 10473
intro 10474
dne 10475
mp 2850 10470 10476
intro 10477
mp 2853 3264 3264
intro 10479
intro 10480
mp 2855 3264 10481
intro 10482
dne 10483
mp 2853 10478 10484
intro 10485
mp 1137 3264 3264
intro 10487
intro 10488
mp 2855 3264 10489
intro 10490
dne 10491
mp 1137 10486 10492
intro 10493
mp 2856 10494 3264
mp 9616 3264 10495
intro 10496
gen 10497
mp 2858 3264 10498
intro 10499
dne 10500
mp 9586 3264 10501
intro 10502
gen 10503
mp 2861 3264 10504
intro 10505
dne 10506
intro 10507
gen 10508
gen 10509
gen 10510
mp 2900 9556 10511
intro 10512
* 246 699
s 10514
= 7 10515
imp 10516 89
all 10517
imp 10518 89
* 1 10515
+ 10520 5
= 472 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10519 10526
imp 10527 89
imp 10528 89
all 10529
imp 2810 89
all 10531
imp 10532 89
= 381 285
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 283 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
all 10543
spec 1545 682 3264
spec 10544 225 10545
spec 10533 5 10546
= 169 10515
imp 10548 89
all 10549
imp 10550 89
+ 10520 17
= 472 10552
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10551 10557
imp 10558 89
* 223 472
s 10560
= 7 10561
imp 10562 89
all 10563
imp 10564 89
* 1 10561
+ 10566 5
= 376 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10565 10572
imp 10573 89
= 169 1584
imp 10575 89
all 10576
imp 10577 89
* 1 1584
+ 10579 17
= 682 10580
imp 10581 89
all 10582
imp 10583 89
imp 10584 89
imp 10578 10585
imp 10586 89
= 7 1584
imp 10588 89
all 10589
imp 10590 89
+ 10579 5
= 682 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 10591 10597
imp 10598 89
* 223 682
s 10600
= 169 10601
imp 10602 89
all 10603
imp 10604 89
* 1 10601
+ 10606 17
= 699 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10605 10612
imp 10613 89
= 7 10601
imp 10615 89
all 10616
imp 10617 89
+ 10606 5
= 699 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10618 10624
imp 10625 89
imp 10626 104
imp 10614 10627
* 226 699
s 10629
= 169 10630
imp 10631 89
all 10632
imp 10633 89
* 1 10630
+ 10635 17
= 472 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 10634 10641
imp 10642 89
= 7 10630
imp 10644 89
all 10645
imp 10646 89
+ 10635 5
= 472 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10647 10653
imp 10654 89
imp 10655 104
imp 10643 10656
all 10657
* 246 472
s 10659
= 169 10660
imp 10661 89
all 10662
imp 10663 89
* 1 10660
+ 10665 17
= 376 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10664 10671
imp 10672 89
= 7 10660
imp 10674 89
all 10675
imp 10676 89
+ 10665 5
= 376 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
imp 10685 104
imp 10673 10686
all 10687
all 10688
= 381 314
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
imp 312 10694
imp 10695 89
= 381 326
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 325 10701
imp 10702 89
imp 10703 104
imp 10696 10704
all 10705
all 10706
all 10707
spec 339 225 3264
spec 10708 127 10709
spec 10689 17 10710
spec 10658 1 10711
spec 10628 5 10712
imp 10574 10626
imp 1995 10714
imp 1768 10029
all 10716
spec 10717 17 3264
spec 10715 1 10718
mp 2332 10719 3264
mp 10528 10720 3264
mp 10599 10713 10721
mp 10587 10722 3264
subst 10574 1 5 10723 3264
mp 10559 3264 10724
intro 10725
gen 10726
mp 10530 10547 10727
intro 10728
dne 10729
intro 10730
intro 10731
intro 10732
gen 10733
gen 10734
gen 10735
gen 10736
gen 10737
gen 10738
gen 10739
mp 2831 10513 10740
intro 10741
imp 8480 3953
imp 10743 89
imp 10744 89
imp 356 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
imp 8508 386
imp 8510 191
imp 10755 89
imp 10754 10756
imp 10757 89
imp 10758 514
imp 10759 89
imp 10760 89
imp 321 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 443 10769
all 10770
imp 10771 89
imp 3950 10772
imp 10773 89
imp 10774 89
imp 356 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
+ 17 374
= 1 10784
imp 10783 10785
imp 10753 10786
imp 919 10787
imp 1995 10788
imp 8468 10789
imp 1934 10790
imp 8602 4372
imp 10792 89
imp 10793 89
imp 356 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 8630 386
imp 8632 191
imp 10804 89
imp 10803 10805
imp 10806 89
imp 10807 514
imp 10808 89
imp 10809 89
imp 321 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 616 10818
all 10819
imp 10820 89
imp 4369 10821
imp 10822 89
imp 10823 89
imp 356 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 2775
imp 10802 10833
imp 8563 10834
imp 919 10835
imp 8590 10836
imp 848 10837
all 10838
imp 4451 4521
imp 10840 89
imp 10841 89
imp 356 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
all 10848
imp 10849 89
imp 4502 4801
imp 10851 89
imp 10852 89
imp 356 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 10861 2775
imp 10850 10862
imp 8686 10863
imp 8724 10864
imp 8720 10865
imp 1370 10866
all 10867
all 10868
imp 8800 386
imp 8802 191
imp 10871 89
imp 10870 10872
imp 10873 89
imp 10874 514
imp 10875 89
imp 10876 89
imp 321 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 758 10885
all 10886
imp 10887 89
imp 8795 10888
imp 10889 89
imp 10890 89
imp 356 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 8836 386
imp 8838 191
imp 10901 89
imp 10900 10902
imp 10903 89
imp 10904 514
imp 10905 89
imp 10906 89
imp 321 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
imp 758 10915
all 10916
imp 10917 89
imp 4979 10918
imp 10919 89
imp 10920 89
imp 356 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 2775
imp 10899 10930
imp 432 10931
imp 2332 10932
imp 8783 10933
imp 394 10934
all 10935
all 10936
all 10937
imp 8975 386
imp 8977 191
imp 10940 89
imp 10939 10941
imp 10942 89
imp 10943 514
imp 10944 89
imp 10945 89
imp 321 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 480 10954
all 10955
imp 10956 89
imp 2683 10957
imp 10958 89
imp 10959 89
imp 356 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 9011 386
imp 9013 191
imp 10970 89
imp 10969 10971
imp 10972 89
imp 10973 514
imp 10974 89
imp 10975 89
imp 321 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 480 10984
all 10985
imp 10986 89
imp 2709 10987
imp 10988 89
imp 10989 89
imp 356 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
all 10996
imp 10997 89
imp 10998 2775
imp 10968 10999
imp 1995 11000
imp 2332 11001
imp 8927 11002
imp 2398 11003
all 11004
all 11005
all 11006
all 11007
spec 2786 225 3264
spec 11008 127 11009
spec 10938 112 11010
spec 10869 17 11011
spec 10839 5 11012
spec 10791 1 11013
intro 11014
intro 11015
gen 11016
gen 11017
gen 11018
gen 11019
gen 11020
gen 11021
mp 2795 10742 11022
intro 11023
= 224 2016
imp 11025 89
all 11026
imp 11027 89
+ 2021 127
= 17 11029
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
imp 11028 11034
imp 11035 89
imp 11036 2036
imp 11037 89
imp 11038 89
imp 1137 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
= 357 2016
imp 11048 89
all 11049
imp 11050 89
+ 2021 112
= 17 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11051 11057
imp 11058 89
imp 2033 2587
all 11060
imp 11061 89
imp 11059 11062
imp 11063 89
imp 11064 89
imp 1137 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 104
imp 11047 11074
all 11075
all 11076
imp 2605 11077
all 11078
= 224 343
imp 11080 89
all 11081
imp 11082 89
+ 348 127
= 17 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11083 11089
imp 11090 89
imp 373 1240
all 11092
imp 11093 89
imp 11091 11094
imp 11095 89
imp 11096 89
imp 1137 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 373 3085
all 11106
imp 11107 89
imp 369 11108
imp 11109 89
imp 11110 89
imp 1137 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
all 11117
imp 11118 89
imp 11119 104
imp 11105 11120
all 11121
all 11122
ind 2605
= 1 5
imp 373 2587
all 11126
imp 11127 89
imp 369 11128
imp 11129 89
imp 11130 89
imp 1137 11131
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
imp 11138 89
imp 11139 386
imp 785 484
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 1174
imp 11145 89
imp 11147 386
imp 11148 89
imp 11146 11149
imp 11150 89
imp 11151 1194
imp 11152 89
imp 11153 89
imp 321 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 373 11162
all 11163
imp 11164 89
imp 369 11165
imp 11166 89
imp 11167 89
imp 1137 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
all 11174
imp 11175 89
imp 11176 386
all 11177
= 398 3815
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
+ 722 413
= 11190 416
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
+ 722 415
= 448 11199
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 446 11207
imp 11208 89
imp 11209 89
imp 435 11210
imp 11211 89
imp 11212 89
imp 11198 11213
imp 11214 89
imp 11215 89
imp 11189 11216
imp 11217 89
imp 11218 89
imp 394 11219
imp 11220 89
imp 11221 484
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 1174
imp 11226 89
imp 11228 386
imp 11229 89
imp 11227 11230
imp 11231 89
imp 11232 1194
imp 11233 89
imp 11234 89
imp 321 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
all 11241
imp 11242 89
imp 373 11243
all 11244
imp 11245 89
imp 369 11246
imp 11247 89
imp 11248 89
imp 1137 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11257 386
all 11258
all 11259
spec 1223 127 3264
spec 11260 112 11261
spec 11178 168 11262
spec 11140 1 11263
mp 11119 11264 3264
refl 1
law 11266
subst 11125 1 51 11265 11267
imp 373 1905
all 11269
imp 11270 89
imp 369 11271
imp 11272 89
imp 11273 89
imp 1137 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 386
spec 11178 17 11262
spec 11283 5 11284
mp 11105 11285 3264
subst 10169 51 1 11268 11286
intro 11287
intro 11288
gen 11289
gen 11290
mp 11123 11124 11291
imp 480 4343
all 11293
imp 11294 89
imp 2683 11295
imp 11296 89
imp 11297 89
imp 1137 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
= 4601 472
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 8559 11311
imp 11312 89
+ 7947 849
= 11314 852
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 1397 11322
imp 11323 89
imp 11324 89
imp 11313 11325
imp 11326 89
imp 11327 89
imp 1392 11328
imp 11329 89
imp 11330 89
imp 1382 11331
imp 11332 89
imp 11333 89
imp 1370 11334
imp 11335 89
imp 8563 888
imp 11337 89
imp 11338 89
imp 11336 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 2242
imp 11344 89
imp 11346 386
imp 11347 89
imp 11345 11348
imp 11349 89
= 112 59
imp 11351 89
imp 11350 11352
imp 11353 89
imp 11354 89
imp 11306 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
= 7 2668
imp 11363 89
all 11364
imp 11365 89
imp 11366 1270
all 11367
imp 11368 89
imp 6291 11369
imp 11370 89
imp 11371 89
imp 1137 11372
imp 11373 89
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
all 11378
imp 11379 89
imp 443 4476
all 11381
imp 11382 89
imp 4298 11383
imp 11384 89
imp 11385 89
imp 1137 11386
imp 11387 89
imp 11388 89
all 11389
imp 11390 89
imp 11391 89
all 11392
imp 11393 89
= 4751 376
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 8682 11399
imp 11400 89
+ 7966 413
= 11402 449
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 446 11410
imp 11411 89
imp 11412 89
imp 11401 11413
imp 11414 89
imp 11415 89
imp 424 11416
imp 11417 89
imp 11418 89
imp 412 11419
imp 11420 89
imp 11421 89
imp 394 11422
imp 11423 89
imp 8686 481
imp 11425 89
imp 11426 89
imp 11424 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 11432 2392
imp 11432 89
imp 11434 386
imp 11435 89
imp 11433 11436
imp 11437 89
imp 11438 1291
imp 11439 89
imp 11440 89
imp 11394 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
imp 11380 11449
imp 564 4343
all 11451
imp 11452 89
imp 560 11453
imp 11454 89
imp 11455 89
imp 1137 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 703 5884
all 11465
imp 11466 89
imp 698 11467
imp 11468 89
imp 11469 89
imp 1137 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
= 880 381
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 879 11483
imp 11484 89
+ 891 397
= 11486 401
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 619 11494
imp 11495 89
imp 11496 89
imp 11485 11497
imp 11498 89
imp 11499 89
imp 605 11500
imp 11501 89
imp 11502 89
imp 595 11503
imp 11504 89
imp 11505 89
imp 579 11506
imp 11507 89
= 880 376
imp 11509 89
all 11510
imp 11511 89
imp 11512 444
imp 11513 89
imp 11514 89
imp 11508 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 966
imp 11520 89
imp 11522 386
imp 11523 89
imp 11521 11524
imp 11525 89
imp 11526 1291
imp 11527 89
imp 11528 89
imp 11478 11529
imp 11530 89
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 11464 11537
all 11538
imp 4090 1174
imp 4092 386
imp 11541 89
imp 11540 11542
imp 11543 89
imp 11544 1194
imp 11545 89
imp 11546 89
imp 321 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 564 11555
all 11556
imp 11557 89
imp 560 11558
imp 11559 89
imp 11560 89
imp 1137 11561
imp 11562 89
imp 11563 89
all 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 5125 797
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 1174
imp 11574 89
imp 11576 386
imp 11577 89
imp 11575 11578
imp 11579 89
imp 11580 1194
imp 11581 89
imp 11582 89
imp 321 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
imp 703 11591
all 11592
imp 11593 89
imp 698 11594
imp 11595 89
imp 11596 89
imp 1137 11597
imp 11598 89
imp 11599 89
all 11600
imp 11601 89
imp 11602 89
all 11603
imp 11604 89
= 880 396
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
imp 879 11610
imp 11611 89
+ 891 580
= 11613 584
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 1857 11621
imp 11622 89
imp 11623 89
imp 11612 11624
imp 11625 89
imp 11626 89
imp 1852 11627
imp 11628 89
imp 11629 89
imp 1842 11630
imp 11631 89
imp 11632 89
imp 1830 11633
imp 11634 89
imp 11635 927
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 966
imp 11640 89
imp 11642 386
imp 11643 89
imp 11641 11644
imp 11645 89
imp 11646 1291
imp 11647 89
imp 11648 89
imp 11605 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
imp 11569 11657
all 11658
all 11659
imp 4175 1174
imp 4177 386
imp 11662 89
imp 11661 11663
imp 11664 89
imp 11665 1194
imp 11666 89
imp 11667 89
imp 321 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
imp 11675 89
imp 564 11676
all 11677
imp 11678 89
imp 560 11679
imp 11680 89
imp 11681 89
imp 1137 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
+ 5246 723
= 721 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
+ 5065 736
= 11703 739
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
= 762 8928
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 761 11719
imp 11720 89
imp 11721 89
imp 754 11722
imp 11723 89
imp 11724 89
imp 11711 11725
imp 11726 89
imp 11727 89
imp 11702 11728
imp 11729 89
imp 11730 89
imp 718 11731
imp 11732 89
imp 11733 797
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 1174
imp 11738 89
imp 11740 386
imp 11741 89
imp 11739 11742
imp 11743 89
imp 11744 1194
imp 11745 89
imp 11746 89
imp 321 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
imp 703 11755
all 11756
imp 11757 89
imp 698 11758
imp 11759 89
imp 11760 89
imp 1137 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
+ 722 851
= 850 11770
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
+ 719 864
= 11782 867
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
imp 11789 89
+ 719 866
= 892 11791
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
imp 11798 89
imp 890 11799
imp 11800 89
imp 11801 89
imp 887 11802
imp 11803 89
imp 11804 89
imp 11790 11805
imp 11806 89
imp 11807 89
imp 11781 11808
imp 11809 89
imp 11810 89
imp 848 11811
imp 11812 89
imp 11813 927
imp 11814 89
imp 11815 89
all 11816
imp 11817 89
imp 11818 966
imp 11818 89
imp 11820 386
imp 11821 89
imp 11819 11822
imp 11823 89
imp 11824 1291
imp 11825 89
imp 11826 89
imp 11769 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11690 11835
all 11836
all 11837
all 11838
spec 1307 225 3264
spec 11839 127 11840
spec 11660 112 11841
spec 11539 17 11842
spec 11450 5 11843
mp 11047 11844 3264
= 112 17
imp 616 5914
all 11847
imp 11848 89
imp 8602 11849
imp 11850 89
imp 11851 89
imp 1137 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
= 4681 381
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 4680 11865
imp 11866 89
+ 4689 397
= 11868 401
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 619 11876
imp 11877 89
imp 11878 89
imp 11867 11879
imp 11880 89
imp 11881 89
imp 605 11882
imp 11883 89
imp 11884 89
imp 595 11885
imp 11886 89
imp 11887 89
imp 579 11888
imp 11889 89
= 4681 3051
imp 11891 89
all 11892
imp 11893 89
imp 11894 3060
imp 11895 89
imp 11896 89
imp 11890 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 11902 1928
imp 11902 89
imp 11904 386
imp 11905 89
imp 11903 11906
imp 11907 89
= 127 59
imp 11909 89
imp 11908 11910
imp 11911 89
imp 11912 89
imp 11860 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
all 11919
= 880 9644
imp 11921 89
all 11922
imp 11923 89
+ 9649 225
= 17 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11924 11930
imp 11931 89
= 7 3935
imp 11933 89
all 11934
imp 11935 89
imp 11936 8647
all 11937
imp 11938 89
imp 11932 11939
imp 11940 89
imp 11941 89
imp 1137 11942
imp 11943 89
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
= 357 9743
imp 11951 89
all 11952
imp 11953 89
+ 9748 112
= 17 11955
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 11954 11960
imp 11961 89
imp 3059 5819
all 11963
imp 11964 89
imp 11962 11965
imp 11966 89
imp 11967 89
imp 1137 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 793 5977
all 11977
imp 11978 89
imp 4451 11979
imp 11980 89
imp 11981 89
imp 1137 11982
imp 11983 89
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
= 6629 396
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
imp 6628 11995
imp 11996 89
* 381 17
+ 11998 580
= 11999 584
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 1857 12007
imp 12008 89
imp 12009 89
imp 11997 12010
imp 12011 89
imp 12012 89
imp 1852 12013
imp 12014 89
imp 12015 89
imp 1842 12016
imp 12017 89
imp 12018 89
imp 1830 12019
imp 12020 89
= 6629 2492
imp 12022 89
all 12023
imp 12024 89
imp 12025 2501
imp 12026 89
imp 12027 89
imp 12021 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
imp 12033 842
imp 12033 89
imp 12035 386
imp 12036 89
imp 12034 12037
imp 12038 89
imp 12039 1291
imp 12040 89
imp 12041 89
imp 11990 12042
imp 12043 89
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
all 12048
imp 12049 89
imp 11976 12050
imp 564 5914
all 12052
imp 12053 89
imp 560 12054
imp 12055 89
imp 12056 89
imp 1137 12057
imp 12058 89
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 703 6040
all 12066
imp 12067 89
imp 698 12068
imp 12069 89
imp 12070 89
imp 1137 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
= 880 399
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 879 12084
imp 12085 89
+ 891 736
= 12087 763
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 761 12095
imp 12096 89
imp 12097 89
imp 12086 12098
imp 12099 89
imp 12100 89
imp 747 12101
imp 12102 89
imp 12103 89
imp 735 12104
imp 12105 89
imp 12106 89
imp 718 12107
imp 12108 89
= 880 4836
imp 12110 89
all 12111
imp 12112 89
imp 12113 8500
imp 12114 89
imp 12115 89
imp 12109 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 966
imp 12121 89
imp 12123 386
imp 12124 89
imp 12122 12125
imp 12126 89
imp 12127 1291
imp 12128 89
imp 12129 89
imp 12079 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12065 12138
all 12139
imp 5125 645
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
imp 12145 1174
imp 12145 89
imp 12147 386
imp 12148 89
imp 12146 12149
imp 12150 89
imp 12151 1194
imp 12152 89
imp 12153 89
imp 321 12154
imp 12155 89
imp 12156 89
all 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 564 12162
all 12163
imp 12164 89
imp 560 12165
imp 12166 89
imp 12167 89
imp 1137 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
imp 5512 797
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 1174
imp 12181 89
imp 12183 386
imp 12184 89
imp 12182 12185
imp 12186 89
imp 12187 1194
imp 12188 89
imp 12189 89
imp 321 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 703 12198
all 12199
imp 12200 89
imp 698 12201
imp 12202 89
imp 12203 89
imp 1137 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
all 12210
imp 12211 89
= 880 582
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 879 12217
imp 12218 89
+ 891 720
= 12220 724
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
imp 3729 12228
imp 12229 89
imp 12230 89
imp 12219 12231
imp 12232 89
imp 12233 89
imp 3715 12234
imp 12235 89
imp 12236 89
imp 3705 12237
imp 12238 89
imp 12239 89
imp 3689 12240
imp 12241 89
imp 12242 927
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
imp 12247 966
imp 12247 89
imp 12249 386
imp 12250 89
imp 12248 12251
imp 12252 89
imp 12253 1291
imp 12254 89
imp 12255 89
imp 12212 12256
imp 12257 89
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
all 12262
imp 12263 89
imp 12176 12264
all 12265
all 12266
+ 5246 583
= 581 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
+ 5065 397
= 12280 597
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
+ 5065 400
= 620 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 619 12297
imp 12298 89
imp 12299 89
imp 612 12300
imp 12301 89
imp 12302 89
imp 12288 12303
imp 12304 89
imp 12305 89
imp 12279 12306
imp 12307 89
imp 12308 89
imp 579 12309
imp 12310 89
imp 12311 645
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 12316 1174
imp 12316 89
imp 12318 386
imp 12319 89
imp 12317 12320
imp 12321 89
imp 12322 1194
imp 12323 89
imp 12324 89
imp 321 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
imp 564 12333
all 12334
imp 12335 89
imp 560 12336
imp 12337 89
imp 12338 89
imp 1137 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
all 12345
imp 12346 89
+ 5642 723
= 721 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
+ 5452 736
= 12360 739
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
+ 5452 738
= 762 12369
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
imp 761 12377
imp 12378 89
imp 12379 89
imp 754 12380
imp 12381 89
imp 12382 89
imp 12368 12383
imp 12384 89
imp 12385 89
imp 12359 12386
imp 12387 89
imp 12388 89
imp 718 12389
imp 12390 89
imp 12391 797
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 12396 1174
imp 12396 89
imp 12398 386
imp 12399 89
imp 12397 12400
imp 12401 89
imp 12402 1194
imp 12403 89
imp 12404 89
imp 321 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 703 12413
all 12414
imp 12415 89
imp 698 12416
imp 12417 89
imp 12418 89
imp 1137 12419
imp 12420 89
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
all 12425
imp 12426 89
+ 3793 851
= 850 12428
imp 12429 89
all 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
+ 3692 864
= 12440 867
imp 12441 89
all 12442
imp 12443 89
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
+ 3692 866
= 892 12449
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
imp 890 12457
imp 12458 89
imp 12459 89
imp 887 12460
imp 12461 89
imp 12462 89
imp 12448 12463
imp 12464 89
imp 12465 89
imp 12439 12466
imp 12467 89
imp 12468 89
imp 848 12469
imp 12470 89
imp 12471 927
imp 12472 89
imp 12473 89
all 12474
imp 12475 89
imp 12476 966
imp 12476 89
imp 12478 386
imp 12479 89
imp 12477 12480
imp 12481 89
imp 12482 1291
imp 12483 89
imp 12484 89
imp 12427 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12347 12493
all 12494
all 12495
all 12496
spec 1307 699 3264
spec 12497 682 12498
spec 12267 226 12499
spec 12140 127 12500
spec 12051 17 12501
mp 11950 12502 3264
= 127 112
= 225 127
refl 225
law 12506
subst 1928 225 1018 3264 12507
= 2011 1
refl 127
law 12510
subst 2392 127 59 3264 12511
= 6584 69
= 4601 4314
imp 12514 89
all 12515
imp 12516 89
+ 4319 682
= 17 12518
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 12517 12523
imp 12524 89
imp 616 5884
all 12526
imp 12527 89
imp 12525 12528
imp 12529 89
imp 12530 89
imp 1137 12531
imp 12532 89
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
all 12537
imp 12538 89
imp 793 5947
all 12540
imp 12541 89
imp 4763 12542
imp 12543 89
imp 12544 89
imp 1137 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 4502 11979
imp 12554 89
imp 12555 89
imp 1137 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 12564 5929
imp 12553 12565
imp 758 6010
all 12567
imp 12568 89
imp 8795 12569
imp 12570 89
imp 12571 89
imp 1137 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 758 6040
all 12581
imp 12582 89
imp 4979 12583
imp 12584 89
imp 12585 89
imp 1137 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 104
imp 12580 12595
all 12596
spec 12597 112 3264
spec 12566 5 12598
mp 12539 12599 3264
mp 11860 12600 3264
subst 2242 112 5 12601 6598
= 70 69
imp 4685 444
imp 12604 89
imp 12605 89
imp 11890 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
= 17 682
imp 12611 12612
imp 12611 89
= 17 51
imp 12614 12615
imp 12616 89
imp 12613 12617
imp 12618 89
+ 11998 397
= 12620 401
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 619 12628
imp 12629 89
imp 12630 89
imp 6636 12631
imp 12632 89
imp 12633 89
imp 605 12634
imp 12635 89
imp 12636 89
imp 595 12637
imp 12638 89
imp 12639 89
imp 579 12640
imp 12641 89
imp 12642 444
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
* 396 17
+ 12649 580
= 12650 584
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 1857 12658
imp 12659 89
imp 12660 89
imp 6708 12661
imp 12662 89
imp 12663 89
imp 1852 12664
imp 12665 89
imp 12666 89
imp 1842 12667
imp 12668 89
imp 12669 89
imp 1830 12670
imp 12671 89
imp 12672 617
imp 12673 89
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 6633 617
imp 12679 89
imp 12680 89
imp 12021 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
= 112 699
imp 12686 12687
imp 12686 89
= 112 51
imp 12689 12690
imp 12691 89
imp 12688 12692
imp 12693 89
imp 12039 5029
imp 12694 12695
imp 12678 12696
imp 579 12697
* 399 17
+ 12699 736
= 12700 763
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 761 12708
imp 12709 89
imp 12710 89
imp 6819 12711
imp 12712 89
imp 12713 89
imp 747 12714
imp 12715 89
imp 12716 89
imp 735 12717
imp 12718 89
imp 12719 89
imp 718 12720
imp 12721 89
imp 12722 794
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
= 6701 399
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 6700 12733
imp 12734 89
+ 12649 736
= 12736 763
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
all 12741
imp 12742 89
imp 12743 89
imp 761 12744
imp 12745 89
imp 12746 89
imp 12735 12747
imp 12748 89
imp 12749 89
imp 747 12750
imp 12751 89
imp 12752 89
imp 735 12753
imp 12754 89
imp 12755 89
imp 718 12756
imp 12757 89
imp 6705 794
imp 12759 89
imp 12760 89
imp 12758 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
= 5 472
imp 12766 12767
imp 12766 89
imp 12769 2431
imp 12770 89
imp 12768 12771
imp 12772 89
= 6701 4836
imp 12774 89
all 12775
imp 12776 89
imp 12777 8500
imp 12778 89
imp 12779 89
imp 12758 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 12785 1364
imp 12785 89
imp 12787 386
imp 12788 89
imp 12786 12789
imp 12790 89
imp 12791 104
imp 12773 12792
imp 12728 12793
imp 1830 12794
all 12795
= 341 399
imp 12797 89
all 12798
imp 12799 89
+ 5032 1
= 12801 582
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 12800 12806
imp 12807 89
* 582 17
+ 12809 720
= 12810 724
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
all 12815
imp 12816 89
imp 12817 89
imp 3729 12818
imp 12819 89
imp 12820 89
imp 12808 12821
imp 12822 89
imp 12823 89
imp 3715 12824
imp 12825 89
imp 12826 89
imp 3705 12827
imp 12828 89
imp 12829 89
imp 3689 12830
imp 12831 89
imp 12832 759
imp 12833 89
imp 12834 89
all 12835
imp 12836 89
imp 12837 89
imp 3974 2551
imp 3976 2431
imp 12840 89
imp 12839 12841
imp 12842 89
imp 8636 104
imp 12843 12844
imp 12838 12845
imp 718 12846
all 12847
all 12848
= 880 719
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 879 12854
imp 12855 89
+ 891 3690
= 12857 3694
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 4062 12865
imp 12866 89
imp 12867 89
imp 12856 12868
imp 12869 89
imp 12870 89
imp 4048 12871
imp 12872 89
imp 12873 89
imp 4038 12874
imp 12875 89
imp 12876 89
imp 4023 12877
imp 12878 89
imp 12879 1996
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 4085 1999
imp 12886 89
imp 12887 89
all 12888
imp 12889 89
imp 12890 2551
imp 12890 89
imp 12892 2431
imp 12893 89
imp 12891 12894
imp 12895 89
imp 4085 2441
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 1174
imp 12901 89
imp 12903 386
imp 12904 89
imp 12902 12905
imp 12906 89
imp 12907 104
imp 12896 12908
imp 12885 12909
imp 3689 12910
all 12911
all 12912
all 12913
+ 4126 866
= 1935 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
+ 3793 1947
= 12927 1950
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
= 2402 7193
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 1967 12943
imp 12944 89
imp 12945 89
imp 2401 12946
imp 12947 89
imp 12948 89
imp 12935 12949
imp 12950 89
imp 12951 89
imp 12926 12952
imp 12953 89
imp 12954 89
imp 1934 12955
imp 12956 89
imp 12957 1996
imp 12958 89
imp 12959 89
all 12960
imp 12961 89
imp 12962 89
= 1968 7193
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
imp 12970 89
imp 1967 12971
imp 12972 89
imp 12973 89
imp 1965 12974
imp 12975 89
imp 12976 89
imp 12935 12977
imp 12978 89
imp 12979 89
imp 12926 12980
imp 12981 89
imp 12982 89
imp 1934 12983
imp 12984 89
imp 12985 1999
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 2551
imp 12990 89
imp 12992 2431
imp 12993 89
imp 12991 12994
imp 12995 89
imp 12985 2441
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 13001 1174
imp 13001 89
imp 13003 386
imp 13004 89
imp 13002 13005
imp 13006 89
imp 13007 104
imp 12996 13008
imp 12963 13009
imp 2398 13010
all 13011
all 13012
all 13013
all 13014
spec 2570 376 3264
spec 13015 472 13016
spec 12914 699 13017
spec 12849 682 13018
spec 12796 17 13019
spec 12698 1 13020
mp 394 13021 3264
mp 12648 13022 3264
mp 12619 13023 3264
mp 11908 13024 3264
subst 966 17 1 13025 5778
refl 59
law 13027
subst 12603 1 17 13026 13028
subst 12513 5 112 12602 13029
subst 12509 59 127 12512 13030
subst 2392 1018 225 12508 13031
intro 13032
mp 11909 3264 3264
intro 13034
intro 13035
mp 11911 3264 13036
intro 13037
dne 13038
mp 11909 13033 13039
intro 13040
mp 11908 3264 3264
intro 13042
intro 13043
mp 11911 3264 13044
intro 13045
dne 13046
mp 11908 13041 13047
intro 13048
mp 11912 3264 3264
intro 13050
intro 13051
mp 11914 3264 13052
intro 13053
dne 13054
mp 11912 13049 13055
intro 13056
mp 11860 3264 3264
intro 13058
intro 13059
mp 11914 3264 13060
intro 13061
dne 13062
mp 11860 13057 13063
intro 13064
mp 11915 13065 3264
mp 12505 3264 13066
intro 13067
gen 13068
mp 11917 3264 13069
intro 13070
dne 13071
mp 12504 3264 13072
intro 13073
gen 13074
mp 11920 12503 13075
intro 13076
dne 13077
intro 13078
mp 11351 3264 3264
intro 13080
intro 13081
mp 11353 3264 13082
intro 13083
dne 13084
mp 11351 13079 13085
intro 13086
mp 11350 3264 3264
intro 13088
intro 13089
mp 11353 3264 13090
intro 13091
dne 13092
mp 11350 13087 13093
intro 13094
mp 11354 3264 3264
intro 13096
intro 13097
mp 11356 3264 13098
intro 13099
dne 13100
mp 11354 13095 13101
intro 13102
mp 11306 3264 3264
intro 13104
intro 13105
mp 11356 3264 13106
intro 13107
dne 13108
mp 11306 13103 13109
intro 13110
mp 11357 13111 3264
mp 11846 3264 13112
intro 13113
gen 13114
mp 11359 3264 13115
intro 13116
dne 13117
mp 37 3264 13118
intro 13119
gen 13120
mp 11362 11845 13121
intro 13122
dne 13123
intro 13124
intro 13125
gen 13126
gen 13127
intro 13128
gen 13129
mp 11079 11292 13130
intro 13131
intro 13132
gen 13133
gen 13134
gen 13135
mp 2611 11024 13136
intro 13137
mp 2558 3264 3264
intro 13139
intro 13140
mp 2560 3264 13141
intro 13142
dne 13143
+ 7947 864
= 13145 893
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 890 13153
imp 13154 89
imp 13155 89
imp 8566 13156
imp 13157 89
imp 13158 89
imp 875 13159
imp 13160 89
imp 13161 89
imp 863 13162
imp 13163 89
imp 13164 89
imp 848 13165
imp 13166 89
imp 13167 924
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
imp 4724 89
imp 1003 13174
imp 13175 89
+ 1018 864
= 13177 893
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 890 13185
imp 13186 89
imp 13187 89
imp 13176 13188
imp 13189 89
imp 13190 89
imp 875 13191
imp 13192 89
imp 13193 89
imp 863 13194
imp 13195 89
imp 13196 89
imp 848 13197
imp 13198 89
imp 2033 89
imp 2866 13200
imp 13201 89
imp 13202 89
imp 13199 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 1768 924
imp 13209 89
imp 13210 89
imp 13199 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
imp 13208 13216
imp 13173 13217
imp 1934 13218
+ 146 849
= 13220 852
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 1397 13228
imp 13229 89
imp 13230 89
imp 8696 13231
imp 13232 89
imp 13233 89
imp 1392 13234
imp 13235 89
imp 13236 89
imp 1382 13237
imp 13238 89
imp 13239 89
imp 1370 13240
imp 13241 89
imp 13242 1015
imp 13243 89
imp 13244 89
all 13245
imp 13246 89
imp 13247 89
imp 7397 89
imp 1003 13249
imp 13250 89
+ 1018 849
= 13252 852
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 1397 13260
imp 13261 89
imp 13262 89
imp 13251 13263
imp 13264 89
imp 13265 89
imp 1392 13266
imp 13267 89
imp 13268 89
imp 1382 13269
imp 13270 89
imp 13271 89
imp 1370 13272
imp 13273 89
imp 13274 2314
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 13274 2322
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13279 13284
imp 13248 13285
imp 848 13286
all 13287
= 2250 8905
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
+ 396 973
= 13300 2265
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
+ 396 975
= 2336 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 2287 13317
imp 13318 89
imp 13319 89
imp 2335 13320
imp 13321 89
imp 13322 89
imp 13308 13323
imp 13324 89
imp 13325 89
imp 13299 13326
imp 13327 89
imp 13328 89
imp 2248 13329
imp 13330 89
imp 13331 1015
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
= 2288 13309
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 2287 13345
imp 13346 89
imp 13347 89
imp 2280 13348
imp 13349 89
imp 13350 89
imp 13308 13351
imp 13352 89
imp 13353 89
imp 13299 13354
imp 13355 89
imp 13356 89
imp 2248 13357
imp 13358 89
imp 13359 2314
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 13359 2322
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13364 13369
imp 13337 13370
imp 972 13371
all 13372
all 13373
spec 2377 225 3264
spec 13374 127 13375
spec 13288 112 13376
spec 13219 17 13377
mp 2398 13378 3264
mp 2430 13379 3264
mp 2446 13380 3264
mp 2004 3264 13381
intro 13382
mp 2448 13144 13383
subst 11125 1 51 13384 11267
mp 2553 3264 3264
intro 13386
intro 13387
mp 2555 3264 13388
intro 13389
dne 13390
mp 2006 13391 3264
subst 10169 51 1 13385 13392
mp 104 3264 13393
intro 13394
mp 2557 3264 3264
intro 13396
intro 13397
mp 2560 3264 13398
intro 13399
dne 13400
imp 13216 13208
imp 13284 13279
all 13403
imp 13369 13364
all 13405
all 13406
spec 2382 225 3264
spec 13407 127 13408
spec 13404 112 13409
spec 13402 17 13410
mp 2004 13411 3264
mp 2446 13401 13412
subst 11125 1 17 13413 11267
mp 2552 3264 3264
intro 13415
intro 13416
mp 2555 3264 13417
intro 13418
dne 13419
mp 2004 13420 3264
subst 10169 17 1 13414 13421
mp 104 3264 13422
intro 13423
mp 2006 13395 13424
intro 13425
dne 13426
intro 13427
intro 13428
intro 13429
intro 13430
gen 13431
gen 13432
gen 13433
gen 13434
gen 13435
gen 13436
mp 2571 13138 13437
intro 13438
imp 11036 2162
imp 13440 89
imp 13441 89
imp 356 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 2033 2526
all 13451
imp 13452 89
imp 11059 13453
imp 13454 89
imp 13455 89
imp 356 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 104
imp 13450 13465
all 13466
all 13467
imp 2544 13468
all 13469
imp 373 667
all 13471
imp 13472 89
imp 11091 13473
imp 13474 89
imp 13475 89
imp 356 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
imp 373 3115
all 13485
imp 13486 89
imp 369 13487
imp 13488 89
imp 13489 89
imp 356 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 104
imp 13484 13499
all 13500
all 13501
ind 2544
imp 373 2526
all 13504
imp 13505 89
imp 369 13506
imp 13507 89
imp 13508 89
imp 356 13509
imp 13510 89
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
all 13515
imp 13516 89
imp 13517 191
imp 11145 386
imp 11147 191
imp 13520 89
imp 13519 13521
imp 13522 89
imp 13523 514
imp 13524 89
imp 13525 89
imp 321 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
imp 13531 89
all 13532
imp 13533 89
imp 373 13534
all 13535
imp 13536 89
imp 369 13537
imp 13538 89
imp 13539 89
imp 356 13540
imp 13541 89
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
all 13546
imp 13547 89
imp 13548 191
all 13549
imp 11226 386
imp 11228 191
imp 13552 89
imp 13551 13553
imp 13554 89
imp 13555 514
imp 13556 89
imp 13557 89
imp 321 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
all 13564
imp 13565 89
imp 373 13566
all 13567
imp 13568 89
imp 369 13569
imp 13570 89
imp 13571 89
imp 356 13572
imp 13573 89
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
all 13578
imp 13579 89
imp 13580 191
all 13581
all 13582
spec 543 127 3264
spec 13583 112 13584
spec 13550 168 13585
spec 13518 1 13586
mp 13498 13587 3264
subst 11125 1 0 13588 11267
imp 373 2125
all 13590
imp 13591 89
imp 369 13592
imp 13593 89
imp 13594 89
imp 356 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13603 191
spec 13550 17 13585
spec 13604 5 13605
mp 13484 13606 3264
subst 10169 0 1 13589 13607
intro 13608
intro 13609
gen 13610
gen 13611
mp 13502 13503 13612
imp 480 3991
all 13614
imp 13615 89
imp 2683 13616
imp 13617 89
imp 13618 89
imp 356 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 11344 386
imp 11346 191
imp 13629 89
imp 13628 13630
imp 13631 89
= 112 8
imp 13633 89
imp 13632 13634
imp 13635 89
imp 13636 89
imp 13627 13637
imp 13638 89
imp 13639 89
all 13640
imp 13641 89
imp 13642 89
all 13643
imp 11366 819
all 13645
imp 13646 89
imp 6291 13647
imp 13648 89
imp 13649 89
imp 356 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 443 4518
all 13659
imp 13660 89
imp 4298 13661
imp 13662 89
imp 13663 89
imp 356 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 11432 386
imp 11434 191
imp 13674 89
imp 13673 13675
imp 13676 89
imp 13677 940
imp 13678 89
imp 13679 89
imp 13672 13680
imp 13681 89
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13658 13688
imp 564 3991
all 13690
imp 13691 89
imp 560 13692
imp 13693 89
imp 13694 89
imp 356 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 703 4953
all 13704
imp 13705 89
imp 698 13706
imp 13707 89
imp 13708 89
imp 356 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 11520 386
imp 11522 191
imp 13719 89
imp 13718 13720
imp 13721 89
imp 13722 940
imp 13723 89
imp 13724 89
imp 13717 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13703 13733
all 13734
imp 564 4107
all 13736
imp 13737 89
imp 560 13738
imp 13739 89
imp 13740 89
imp 356 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 11574 386
imp 11576 191
imp 13751 89
imp 13750 13752
imp 13753 89
imp 13754 514
imp 13755 89
imp 13756 89
imp 321 13757
imp 13758 89
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
all 13763
imp 13764 89
imp 703 13765
all 13766
imp 13767 89
imp 698 13768
imp 13769 89
imp 13770 89
imp 356 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
all 13777
imp 13778 89
imp 11640 386
imp 11642 191
imp 13781 89
imp 13780 13782
imp 13783 89
imp 13784 940
imp 13785 89
imp 13786 89
imp 13779 13787
imp 13788 89
imp 13789 89
all 13790
imp 13791 89
imp 13792 89
all 13793
imp 13794 89
imp 13749 13795
all 13796
all 13797
imp 564 4192
all 13799
imp 13800 89
imp 560 13801
imp 13802 89
imp 13803 89
imp 356 13804
imp 13805 89
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 11738 386
imp 11740 191
imp 13814 89
imp 13813 13815
imp 13816 89
imp 13817 514
imp 13818 89
imp 13819 89
imp 321 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 703 13828
all 13829
imp 13830 89
imp 698 13831
imp 13832 89
imp 13833 89
imp 356 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
all 13840
imp 13841 89
imp 11818 386
imp 11820 191
imp 13844 89
imp 13843 13845
imp 13846 89
imp 13847 940
imp 13848 89
imp 13849 89
imp 13842 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
all 13856
imp 13857 89
imp 13812 13858
all 13859
all 13860
all 13861
spec 956 225 3264
spec 13862 127 13863
spec 13798 112 13864
spec 13735 17 13865
spec 13689 5 13866
mp 13450 13867 3264
imp 616 5014
all 13869
imp 13870 89
imp 8602 13871
imp 13872 89
imp 13873 89
imp 356 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 11902 386
imp 11904 191
imp 13884 89
imp 13883 13885
imp 13886 89
= 127 8
imp 13888 89
imp 13887 13889
imp 13890 89
imp 13891 89
imp 13882 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
all 13898
imp 11936 10818
all 13900
imp 13901 89
imp 11932 13902
imp 13903 89
imp 13904 89
imp 356 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 3059 4798
all 13914
imp 13915 89
imp 11962 13916
imp 13917 89
imp 13918 89
imp 356 13919
imp 13920 89
imp 13921 89
all 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 793 5211
all 13928
imp 13929 89
imp 4451 13930
imp 13931 89
imp 13932 89
imp 356 13933
imp 13934 89
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
all 13939
imp 13940 89
imp 12033 386
imp 12035 191
imp 13943 89
imp 13942 13944
imp 13945 89
imp 13946 940
imp 13947 89
imp 13948 89
imp 13941 13949
imp 13950 89
imp 13951 89
all 13952
imp 13953 89
imp 13954 89
all 13955
imp 13956 89
imp 13927 13957
imp 564 5014
all 13959
imp 13960 89
imp 560 13961
imp 13962 89
imp 13963 89
imp 356 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
all 13970
imp 13971 89
imp 703 5380
all 13973
imp 13974 89
imp 698 13975
imp 13976 89
imp 13977 89
imp 356 13978
imp 13979 89
imp 13980 89
all 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
imp 12121 386
imp 12123 191
imp 13988 89
imp 13987 13989
imp 13990 89
imp 13991 940
imp 13992 89
imp 13993 89
imp 13986 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 13972 14002
all 14003
imp 12145 386
imp 12147 191
imp 14006 89
imp 14005 14007
imp 14008 89
imp 14009 514
imp 14010 89
imp 14011 89
imp 321 14012
imp 14013 89
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 564 14020
all 14021
imp 14022 89
imp 560 14023
imp 14024 89
imp 14025 89
imp 356 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 12181 386
imp 12183 191
imp 14036 89
imp 14035 14037
imp 14038 89
imp 14039 514
imp 14040 89
imp 14041 89
imp 321 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 703 14050
all 14051
imp 14052 89
imp 698 14053
imp 14054 89
imp 14055 89
imp 356 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
imp 12247 386
imp 12249 191
imp 14066 89
imp 14065 14067
imp 14068 89
imp 14069 940
imp 14070 89
imp 14071 89
imp 14064 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 14034 14080
all 14081
all 14082
imp 12316 386
imp 12318 191
imp 14085 89
imp 14084 14086
imp 14087 89
imp 14088 514
imp 14089 89
imp 14090 89
imp 321 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 564 14099
all 14100
imp 14101 89
imp 560 14102
imp 14103 89
imp 14104 89
imp 356 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 12396 386
imp 12398 191
imp 14115 89
imp 14114 14116
imp 14117 89
imp 14118 514
imp 14119 89
imp 14120 89
imp 321 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
all 14127
imp 14128 89
imp 703 14129
all 14130
imp 14131 89
imp 698 14132
imp 14133 89
imp 14134 89
imp 356 14135
imp 14136 89
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 12476 386
imp 12478 191
imp 14145 89
imp 14144 14146
imp 14147 89
imp 14148 940
imp 14149 89
imp 14150 89
imp 14143 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14113 14159
all 14160
all 14161
all 14162
spec 956 699 3264
spec 14163 682 14164
spec 14083 226 14165
spec 14004 127 14166
spec 13958 17 14167
mp 13913 14168 3264
+ 112 17
subst 1928 225 14170 3264 12507
= 2145 1
subst 2392 127 8 3264 12511
= 6481 18
imp 616 4953
all 14175
imp 14176 89
imp 12525 14177
imp 14178 89
imp 14179 89
imp 356 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
all 14186
imp 14187 89
imp 793 5150
all 14189
imp 14190 89
imp 4763 14191
imp 14192 89
imp 14193 89
imp 356 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 4502 13930
imp 14203 89
imp 14204 89
imp 356 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 14213 5929
imp 14202 14214
imp 758 5331
all 14216
imp 14217 89
imp 8795 14218
imp 14219 89
imp 14220 89
imp 356 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 758 5380
all 14230
imp 14231 89
imp 4979 14232
imp 14233 89
imp 14234 89
imp 356 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 14243 104
imp 14229 14244
all 14245
spec 14246 112 3264
spec 14215 5 14247
mp 14188 14248 3264
mp 13882 14249 3264
subst 2242 112 5 14250 6598
= 25 18
imp 12611 12615
= 17 0
imp 12614 14254
imp 14255 89
imp 14253 14256
imp 14257 89
imp 12686 12690
= 112 0
imp 12689 14260
imp 14261 89
imp 14259 14262
imp 14263 89
imp 13946 5029
imp 14264 14265
imp 12678 14266
imp 579 14267
imp 12766 2431
imp 12769 2433
imp 14270 89
imp 14269 14271
imp 14272 89
imp 12785 386
imp 12787 191
imp 14275 89
imp 14274 14276
imp 14277 89
imp 14278 104
imp 14273 14279
imp 12728 14280
imp 1830 14281
all 14282
imp 3974 2431
imp 3976 2433
imp 14285 89
imp 14284 14286
imp 14287 89
imp 10807 104
imp 14288 14289
imp 12838 14290
imp 718 14291
all 14292
all 14293
imp 12890 2431
imp 12892 2433
imp 14296 89
imp 14295 14297
imp 14298 89
imp 12901 386
imp 12903 191
imp 14301 89
imp 14300 14302
imp 14303 89
imp 14304 104
imp 14299 14305
imp 12885 14306
imp 3689 14307
all 14308
all 14309
all 14310
imp 12990 2431
imp 12992 2433
imp 14313 89
imp 14312 14314
imp 14315 89
imp 13001 386
imp 13003 191
imp 14318 89
imp 14317 14319
imp 14320 89
imp 14321 104
imp 14316 14322
imp 12963 14323
imp 2398 14324
all 14325
all 14326
all 14327
all 14328
spec 2461 376 3264
spec 14329 472 14330
spec 14311 699 14331
spec 14294 682 14332
spec 14283 17 14333
spec 14268 1 14334
mp 394 14335 3264
mp 12648 14336 3264
mp 14258 14337 3264
mp 13887 14338 3264
subst 966 17 1 14339 5778
refl 8
law 14341
subst 14252 1 17 14340 14342
subst 14174 5 112 14251 14343
subst 14172 8 127 14173 14344
subst 2392 14170 225 14171 14345
intro 14346
mp 13888 3264 3264
intro 14348
intro 14349
mp 13890 3264 14350
intro 14351
dne 14352
mp 13888 14347 14353
intro 14354
mp 13887 3264 3264
intro 14356
intro 14357
mp 13890 3264 14358
intro 14359
dne 14360
mp 13887 14355 14361
intro 14362
mp 13891 3264 3264
intro 14364
intro 14365
mp 13893 3264 14366
intro 14367
dne 14368
mp 13891 14363 14369
intro 14370
mp 13882 3264 3264
intro 14372
intro 14373
mp 13893 3264 14374
intro 14375
dne 14376
mp 13882 14371 14377
intro 14378
mp 13894 14379 3264
mp 12505 3264 14380
intro 14381
gen 14382
mp 13896 3264 14383
intro 14384
dne 14385
mp 12504 3264 14386
intro 14387
gen 14388
mp 13899 14169 14389
intro 14390
dne 14391
intro 14392
mp 13633 3264 3264
intro 14394
intro 14395
mp 13635 3264 14396
intro 14397
dne 14398
mp 13633 14393 14399
intro 14400
mp 13632 3264 3264
intro 14402
intro 14403
mp 13635 3264 14404
intro 14405
dne 14406
mp 13632 14401 14407
intro 14408
mp 13636 3264 3264
intro 14410
intro 14411
mp 13638 3264 14412
intro 14413
dne 14414
mp 13636 14409 14415
intro 14416
mp 13627 3264 3264
intro 14418
intro 14419
mp 13638 3264 14420
intro 14421
dne 14422
mp 13627 14417 14423
intro 14424
mp 13639 14425 3264
mp 11846 3264 14426
intro 14427
gen 14428
mp 13641 3264 14429
intro 14430
dne 14431
mp 37 3264 14432
intro 14433
gen 14434
mp 13644 13868 14435
intro 14436
dne 14437
intro 14438
intro 14439
gen 14440
gen 14441
intro 14442
gen 14443
mp 13470 13613 14444
intro 14445
intro 14446
gen 14447
gen 14448
gen 14449
mp 2550 13439 14450
intro 14451
mp 2449 3264 3264
intro 14453
intro 14454
mp 2451 3264 14455
intro 14456
dne 14457
mp 2448 14458 13383
subst 11125 1 0 14459 11267
mp 2434 3264 3264
intro 14461
intro 14462
mp 2436 3264 14463
intro 14464
dne 14465
mp 2006 14466 3264
subst 10169 0 1 14460 14467
mp 104 3264 14468
intro 14469
mp 2447 3264 3264
intro 14471
intro 14472
mp 2451 3264 14473
intro 14474
dne 14475
mp 2446 14476 13412
subst 11125 1 51 14477 11267
mp 2432 3264 3264
intro 14479
intro 14480
mp 2436 3264 14481
intro 14482
dne 14483
mp 2004 14484 3264
subst 10169 51 1 14478 14485
mp 104 3264 14486
intro 14487
mp 2006 14470 14488
intro 14489
dne 14490
intro 14491
intro 14492
intro 14493
intro 14494
gen 14495
gen 14496
gen 14497
gen 14498
gen 14499
gen 14500
mp 2462 14452 14501
intro 14502
imp 439 1996
imp 14504 89
+ 146 2249
= 14506 2252
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 89
imp 14505 14514
imp 14515 89
imp 14516 89
imp 2643 14517
imp 14518 89
imp 14519 89
imp 2633 14520
imp 14521 89
imp 14522 89
imp 2623 14523
imp 14524 89
imp 14525 89
imp 2398 14526
imp 14527 89
= 357 223
imp 14529 89
all 14530
imp 14531 89
= 7 223
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14532 14537
imp 14538 89
imp 14539 89
imp 14528 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
spec 14543 1 3264
mp 2310 3264 3264
= 113 246
imp 14548 89
all 14549
imp 14550 89
imp 1735 9935
imp 2332 14552
= 224 17
imp 14554 89
all 14555
imp 14556 89
= 224 5
imp 14558 89
all 14559
imp 14560 89
imp 108 14561
imp 14557 14562
all 14563
spec 125 6 3264
spec 14564 17 14565
spec 14553 168 14566
mp 1007 14567 3264
spec 102 17 3264
mp 14551 14568 14569
mp 250 3264 14570
imp 1735 186
imp 2277 14572
= 357 17
imp 14574 89
all 14575
imp 14576 89
imp 108 9935
imp 14577 14578
all 14579
spec 125 193 3264
spec 14580 17 14581
spec 14573 168 14582
mp 1014 14583 3264
mp 14551 14584 14569
mp 263 14571 14585
intro 14586
mp 2313 14547 14587
intro 14588
mp 2316 14546 14589
intro 14590
intro 14591
mp 1014 3264 3264
intro 14593
intro 14594
mp 2320 3264 14595
intro 14596
dne 14597
mp 1014 14592 14598
intro 14599
mp 1007 3264 3264
intro 14601
intro 14602
mp 2320 3264 14603
intro 14604
dne 14605
mp 1007 14600 14606
intro 14607
mp 2321 3264 3264
intro 14609
intro 14610
mp 2323 3264 14611
intro 14612
dne 14613
mp 2321 14608 14614
intro 14615
intro 14547
intro 14617
mp 2323 3264 14618
intro 14619
dne 14620
mp 2310 14616 14621
intro 14622
mp 2324 14623 3264
mp 14545 3264 14624
intro 14625
gen 14626
mp 2326 3264 14627
intro 14628
dne 14629
intro 14630
gen 14631
gen 14632
gen 14633
gen 14634
mp 2383 14503 14635
intro 14636
imp 1687 89
imp 1003 14638
imp 14639 89
+ 1018 2249
= 14641 2252
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 14505 14649
imp 14650 89
imp 14651 89
imp 14640 14652
imp 14653 89
imp 14654 89
imp 2633 14655
imp 14656 89
imp 14657 89
imp 2623 14658
imp 14659 89
imp 14660 89
imp 2398 14661
imp 14662 89
= 169 223
imp 14664 89
all 14665
imp 14666 89
imp 14667 14537
imp 14668 89
imp 14669 89
imp 14663 14670
imp 14671 89
imp 14672 89
all 14673
imp 14674 89
imp 2277 2285
imp 14676 89
imp 14677 89
imp 14663 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 14683 89
+ 447 2249
= 14685 2252
imp 14686 89
all 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
imp 14505 14693
imp 14694 89
imp 14695 89
imp 2636 14696
imp 14697 89
imp 14698 89
imp 2633 14699
imp 14700 89
imp 14701 89
imp 2623 14702
imp 14703 89
imp 14704 89
imp 2398 14705
imp 14706 89
imp 14707 2285
imp 14708 89
imp 14709 89
all 14710
imp 14711 89
imp 14684 14712
imp 14675 14713
imp 2248 14714
imp 1768 89
imp 1003 14716
imp 14717 89
+ 1018 1947
= 14719 1969
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 1967 14727
imp 14728 89
imp 14729 89
imp 14718 14730
imp 14731 89
imp 14732 89
imp 1958 14733
imp 14734 89
imp 14735 89
imp 1946 14736
imp 14737 89
imp 14738 89
imp 1934 14739
imp 14740 89
imp 14741 2314
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14741 2322
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
= 357 682
imp 14753 89
all 14754
imp 14755 89
imp 14756 89
imp 1673 14757
imp 14758 89
+ 146 1947
= 14760 1969
imp 14761 89
all 14762
imp 14763 89
imp 14764 89
all 14765
imp 14766 89
imp 14767 89
imp 1967 14768
imp 14769 89
imp 14770 89
imp 14759 14771
imp 14772 89
imp 14773 89
imp 1958 14774
imp 14775 89
imp 14776 89
imp 1946 14777
imp 14778 89
imp 14779 89
imp 1934 14780
imp 14781 89
imp 14782 1015
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
imp 14752 14787
imp 14746 14788
imp 2398 14789
all 14790
+ 381 2251
= 2250 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
+ 376 973
= 14804 2265
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
+ 376 975
= 2288 14813
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 2287 14821
imp 14822 89
imp 14823 89
imp 2280 14824
imp 14825 89
imp 14826 89
imp 14812 14827
imp 14828 89
imp 14829 89
imp 14803 14830
imp 14831 89
imp 14832 89
imp 2248 14833
imp 14834 89
imp 14835 2314
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14835 2322
imp 14841 89
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
= 2336 14813
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
all 14851
imp 14852 89
imp 14853 89
imp 2287 14854
imp 14855 89
imp 14856 89
imp 2335 14857
imp 14858 89
imp 14859 89
imp 14812 14860
imp 14861 89
imp 14862 89
imp 14803 14863
imp 14864 89
imp 14865 89
imp 2248 14866
imp 14867 89
imp 14868 1015
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14846 14873
imp 14840 14874
imp 972 14875
all 14876
all 14877
spec 2369 112 3264
spec 14878 17 14879
spec 14791 5 14880
spec 14715 1 14881
mp 972 14882 3264
mp 2319 14883 3264
mp 2328 14884 3264
mp 2363 3264 14885
intro 14886
dne 14887
intro 14888
intro 14889
intro 14890
gen 14891
gen 14892
gen 14893
gen 14894
mp 2378 14637 14895
intro 14896
imp 2551 89
imp 1174 89
imp 2332 2285
imp 14900 89
imp 14901 89
imp 14528 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
spec 14905 1 3264
spec 10172 17 10173
spec 10179 17 10180
mp 250 14910 3264
mp 1579 14909 14911
mp 14898 14912 3264
mp 1007 3264 14913
spec 210 1 3264
spec 209 17 14915
spec 1493 1 3264
spec 1492 17 14917
mp 263 14918 3264
mp 1505 14916 14919
mp 14899 14920 3264
mp 1014 14914 14921
intro 14922
mp 2321 14547 14923
intro 14924
mp 2324 14908 14925
intro 14926
mp 14907 3264 14927
intro 14928
dne 14929
mp 14712 3264 14930
intro 14931
imp 14741 2473
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
+ 2203 973
= 14938 976
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 2280 14946
imp 14947 89
imp 14948 89
imp 2287 14949
imp 14950 89
imp 14951 89
imp 2273 14952
imp 14953 89
imp 14954 89
imp 2263 14955
imp 14956 89
imp 14957 89
imp 2248 14958
imp 14959 89
imp 186 89
imp 14960 14961
imp 14962 89
imp 14663 2473
imp 14964 89
imp 14965 89
spec 14966 5 3264
+ 8297 2249
= 14968 2252
imp 14969 89
all 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 2643 14976
imp 14977 89
imp 14978 89
imp 14505 14979
imp 14980 89
imp 14981 89
imp 2633 14982
imp 14983 89
imp 14984 89
imp 2623 14985
imp 14986 89
imp 14987 89
imp 2398 14988
imp 14989 89
imp 14528 14990
+ 2203 1947
= 14992 1969
imp 14993 89
all 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14718 15000
imp 15001 89
imp 15002 89
imp 1967 15003
imp 15004 89
imp 15005 89
imp 1958 15006
imp 15007 89
imp 15008 89
imp 1946 15009
imp 15010 89
imp 15011 89
imp 1934 15012
imp 15013 89
imp 14741 15014
all 15015
+ 381 975
= 974 15017
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
+ 376 988
= 15029 991
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
+ 376 990
= 1019 15038
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
all 15043
imp 15044 89
imp 15045 89
imp 1017 15046
imp 15047 89
imp 15048 89
imp 1010 15049
imp 15050 89
imp 15051 89
imp 15037 15052
imp 15053 89
imp 15054 89
imp 15028 15055
imp 15056 89
imp 15057 89
imp 972 15058
imp 15059 89
= 2204 15038
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 1010 15068
imp 15069 89
imp 15070 89
imp 1017 15071
imp 15072 89
imp 15073 89
imp 15037 15074
imp 15075 89
imp 15076 89
imp 15028 15077
imp 15078 89
imp 15079 89
imp 972 15080
imp 15081 89
imp 15060 15082
all 15083
all 15084
spec 2230 127 3264
spec 15085 112 15086
spec 15016 5 15087
spec 14991 1 15088
mp 2310 15089 3264
mp 14960 3264 15090
spec 10172 1 10173
spec 10179 1 10180
subst 11125 1 17 3264 11267
subst 10178 17 1 15094 3264
mp 173 15093 15095
mp 108 15092 15096
imp 14528 10170
imp 2398 15098
imp 14741 187
imp 1934 15100
all 15101
imp 15060 187
imp 972 15103
all 15104
all 15105
spec 2236 127 3264
spec 15106 112 15107
spec 15102 5 15108
spec 15099 1 15109
mp 2248 15110 3264
mp 2310 15111 3264
mp 187 15097 15112
mp 186 15091 15113
intro 15114
mp 14963 14967 15115
intro 15116
subst 14937 1 17 3264 15117
mp 14712 3264 15118
intro 15119
mp 14899 14932 15120
intro 15121
dne 15122
mp 14712 3264 15123
intro 15124
imp 2310 2473
imp 15126 89
imp 14528 1015
imp 15128 89
imp 15129 89
spec 15130 1 3264
imp 11125 89
spec 209 5 14915
= 7 168
imp 15134 89
all 15135
imp 15136 89
spec 1492 5 14917
subst 1174 5 17 3264 3619
subst 173 17 5 15139 3264
mp 15137 15138 15140
mp 204 15133 15141
subst 11125 1 5 3264 11267
mp 104 15112 15143
intro 15144
mp 15132 15142 15145
mp 219 14547 15146
intro 15147
mp 15127 15131 15148
intro 15149
subst 14937 5 17 3264 15150
mp 14712 3264 15151
intro 15152
mp 14898 15125 15153
intro 15154
dne 15155
intro 15156
mp 263 3264 3264
intro 15158
intro 15159
mp 2312 3264 15160
intro 15161
dne 15162
mp 263 15157 15163
intro 15164
mp 250 3264 3264
intro 15166
intro 15167
mp 2312 3264 15168
intro 15169
dne 15170
mp 250 15165 15171
intro 15172
mp 2313 3264 3264
intro 15174
intro 15175
mp 2315 3264 15176
intro 15177
dne 15178
mp 2313 15173 15179
intro 15180
mp 2315 3264 14618
intro 15182
dne 15183
mp 2310 15181 15184
intro 15185
mp 2316 15186 3264
mp 14712 3264 15187
intro 15188
gen 15189
mp 2318 3264 15190
intro 15191
dne 15192
intro 15193
intro 15194
intro 15195
gen 15196
gen 15197
gen 15198
gen 15199
mp 2370 14897 15200
intro 15201
* 112 112
+ 15203 988
= 15204 1020
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
spec 984 5 3264
subst 1174 5 1 3264 3619
subst 2343 1 5 15213 3264
mp 15211 15212 15214
intro 15215
mp 986 3264 15216
intro 15217
mp 1027 3264 3264
intro 15219
intro 15220
mp 1029 3264 15221
intro 15222
dne 15223
mp 1027 15218 15224
intro 15225
mp 1017 3264 3264
intro 15227
intro 15228
mp 1029 3264 15229
intro 15230
dne 15231
mp 1017 15226 15232
intro 15233
mp 1030 3264 3264
intro 15235
intro 15236
mp 1032 3264 15237
intro 15238
dne 15239
mp 1030 15234 15240
intro 15241
mp 1010 3264 3264
intro 15243
intro 15244
mp 1032 3264 15245
intro 15246
dne 15247
mp 1010 15242 15248
intro 15249
mp 1033 3264 3264
intro 15251
intro 15252
mp 1035 3264 15253
intro 15254
dne 15255
mp 1033 15250 15256
intro 15257
mp 999 3264 3264
intro 15259
intro 15260
mp 1035 3264 15261
intro 15262
dne 15263
mp 999 15258 15264
intro 15265
mp 1036 3264 3264
intro 15267
intro 15268
mp 1038 3264 15269
intro 15270
dne 15271
mp 1036 15266 15272
intro 15273
mp 987 3264 3264
intro 15275
intro 15276
mp 1038 3264 15277
intro 15278
dne 15279
mp 987 15274 15280
intro 15281
mp 1039 3264 3264
intro 15283
intro 15284
mp 1041 3264 15285
intro 15286
dne 15287
mp 1039 15282 15288
intro 15289
mp 972 3264 3264
intro 15291
intro 15292
mp 1041 3264 15293
intro 15294
dne 15295
mp 972 15290 15296
intro 15297
mp 1042 15298 3264
intro 15299
intro 15300
intro 15301
gen 15302
gen 15303
gen 15304
gen 15305
mp 2237 15202 15306
intro 15307
+ 8154 973
= 15309 2911
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
all 15314
imp 15315 89
= 3508 976
imp 15317 89
all 15318
imp 15319 89
imp 15320 89
all 15321
imp 15322 89
= 70 8164
spec 66 5 3264
spec 15324 1 15325
subst 15323 59 64 15326 3264
subst 15316 112 112 6598 15327
mp 2211 15243 15328
intro 15329
mp 2214 15227 15330
intro 15331
mp 2217 15259 15332
intro 15333
mp 2220 15275 15334
intro 15335
mp 2223 15291 15336
intro 15337
intro 15338
mp 1027 15339 15224
intro 15340
mp 1017 15341 15232
intro 15342
mp 1030 15343 15240
intro 15344
mp 1010 15345 15248
intro 15346
mp 1033 15347 15256
intro 15348
mp 999 15349 15264
intro 15350
mp 1036 15351 15272
intro 15352
mp 987 15353 15280
intro 15354
mp 1039 15355 15288
intro 15356
mp 972 15357 15296
intro 15358
mp 1042 15359 3264
intro 15360
gen 15361
gen 15362
gen 15363
gen 15364
mp 2231 15308 15365
intro 15366
imp 681 89
all 15368
imp 15369 89
imp 2198 15370
all 15371
imp 539 89
all 15373
imp 15374 89
ind 2198
spec 15373 0 3264
imp 471 1427
imp 15378 89
imp 15379 89
all 15380
imp 15381 89
imp 15382 386
imp 15382 89
imp 15384 191
imp 15385 89
imp 15383 15386
imp 15387 89
imp 15388 514
imp 15389 89
imp 15390 89
imp 321 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 373 15399
all 15400
imp 15401 89
imp 356 15402
imp 15403 89
imp 15404 89
imp 356 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
imp 15410 89
all 15411
imp 15412 89
+ 582 415
= 1371 15414
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
+ 399 849
= 15426 1384
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
+ 399 851
= 1398 15435
imp 15436 89
all 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
imp 1397 15443
imp 15444 89
imp 15445 89
imp 1395 15446
imp 15447 89
imp 15448 89
imp 15434 15449
imp 15450 89
imp 15451 89
imp 15425 15452
imp 15453 89
imp 15454 89
imp 1370 15455
imp 15456 89
imp 15457 1427
imp 15458 89
imp 15459 89
all 15460
imp 15461 89
imp 15462 386
imp 15462 89
imp 15464 191
imp 15465 89
imp 15463 15466
imp 15467 89
imp 15468 514
imp 15469 89
imp 15470 89
imp 321 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 373 15479
all 15480
imp 15481 89
imp 356 15482
imp 15483 89
imp 15484 89
imp 356 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
all 15493
spec 2108 17 3264
spec 15494 5 15495
spec 15413 1 15496
mp 2106 15377 15497
intro 15498
mp 15375 15376 15499
imp 11059 2162
imp 15501 89
imp 15502 89
imp 356 15503
imp 15504 89
imp 15505 89
all 15506
imp 15507 89
imp 15508 89
all 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 2144 89
all 15515
imp 14907 89
imp 15516 89
= 0 51
imp 14907 15519
= 0 0
imp 15517 15521
imp 15522 89
imp 15520 15523
imp 15524 89
spec 15515 0 3264
mp 14907 3264 3264
intro 15527
dne 15528
intro 15529
mp 15520 3264 15530
refl 0
law 15532
intro 15533
mp 15522 15531 15534
intro 15535
mp 15525 15526 15536
intro 15537
mp 15518 3264 15538
intro 15539
= 51 51
imp 14907 15541
= 51 0
imp 15517 15543
imp 15544 89
imp 15542 15545
imp 15546 89
spec 15515 51 3264
refl 51
law 15549
intro 15550
mp 15542 3264 15551
mp 15544 15552 15530
intro 15553
mp 15547 15548 15554
intro 15555
mp 15518 3264 15556
intro 15557
mp 15517 15540 15558
intro 15559
dne 15560
imp 13658 89
all 15562
imp 15563 89
spec 15562 8 3264
= 880 685
imp 15566 89
all 15567
imp 15568 89
+ 690 225
= 17 15570
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 15569 15575
imp 15576 89
imp 15577 822
imp 15578 89
imp 15579 89
imp 356 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
+ 225 112
s 15589
+ 15590 1
= 15591 6278
imp 15592 89
all 15593
imp 15594 89
+ 6283 15589
= 17 15596
imp 15597 89
all 15598
imp 15599 89
imp 15600 89
imp 15595 15601
imp 15602 89
imp 15603 13647
imp 15604 89
imp 15605 89
imp 356 15606
imp 15607 89
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 938 15614
imp 15588 15615
= 2147 9644
imp 15617 89
all 15618
imp 15619 89
+ 9649 2145
= 17 15621
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 15620 15626
imp 15627 89
imp 11936 3991
all 15629
imp 15630 89
imp 15628 15631
imp 15632 89
imp 15633 89
imp 356 15634
imp 15635 89
imp 15636 89
all 15637
imp 15638 89
imp 15639 89
all 15640
imp 15641 89
imp 13632 15642
imp 13627 15643
all 15644
imp 923 4518
all 15646
imp 15647 89
imp 1815 15648
imp 15649 89
imp 15650 89
imp 356 15651
imp 15652 89
imp 15653 89
all 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 2033 4518
all 15660
imp 15661 89
imp 2159 15662
imp 15663 89
imp 15664 89
imp 356 15665
imp 15666 89
imp 15667 89
all 15668
imp 15669 89
imp 15670 89
all 15671
imp 15672 89
imp 495 15673
imp 15659 15674
all 15675
all 15676
imp 923 10885
all 15678
imp 15679 89
imp 1815 15680
imp 15681 89
imp 15682 89
imp 356 15683
imp 15684 89
imp 15685 89
all 15686
imp 15687 89
imp 15688 89
all 15689
imp 15690 89
imp 642 1999
imp 15692 89
imp 15693 89
all 15694
imp 15695 89
imp 15696 386
imp 15696 89
imp 15698 191
imp 15699 89
imp 15697 15700
imp 15701 89
imp 2033 10885
all 15703
imp 15704 89
imp 2159 15705
imp 15706 89
imp 15707 89
imp 356 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15702 15716
imp 15691 15717
all 15718
all 15719
all 15720
imp 923 10954
all 15722
imp 15723 89
imp 1815 15724
imp 15725 89
imp 15726 89
imp 356 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
= 1935 11791
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
all 15743
imp 15744 89
imp 15745 89
+ 582 1947
= 15747 1950
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
all 15752
imp 15753 89
imp 15754 89
= 1968 8884
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
imp 15762 89
imp 1967 15763
imp 15764 89
imp 15765 89
imp 1965 15766
imp 15767 89
imp 15768 89
imp 15755 15769
imp 15770 89
imp 15771 89
imp 15746 15772
imp 15773 89
imp 15774 89
imp 1934 15775
imp 15776 89
imp 15777 1999
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 386
imp 15782 89
imp 15784 191
imp 15785 89
imp 15783 15786
imp 15787 89
imp 2033 10954
all 15789
imp 15790 89
imp 2159 15791
imp 15792 89
imp 15793 89
imp 356 15794
imp 15795 89
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
all 15800
imp 15801 89
imp 15788 15802
imp 15735 15803
all 15804
all 15805
all 15806
all 15807
spec 2180 225 3264
spec 15808 127 15809
spec 15721 112 15810
spec 15677 17 15811
spec 15645 5 15812
spec 15616 1 15813
mp 2139 15814 3264
mp 2144 15815 3264
mp 2173 15565 15816
intro 15817
mp 15564 3264 15818
intro 15819
gen 15820
mp 15516 15561 15821
intro 15822
dne 15823
mp 15514 3264 15824
intro 15825
gen 15826
mp 2197 3264 15827
intro 15828
dne 15829
intro 15830
gen 15831
mp 15372 15500 15832
gen 15833
gen 15834
gen 15835
mp 2202 15367 15836
intro 15837
+ 225 127
s 15839
+ 15840 1
= 15841 6278
imp 15842 89
all 15843
imp 15844 89
+ 6283 15839
= 17 15846
imp 15847 89
all 15848
imp 15849 89
imp 15850 89
imp 15845 15851
imp 15852 89
imp 15853 13647
imp 15854 89
imp 15855 89
imp 356 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
+ 682 225
s 15865
+ 15866 1
= 15867 9644
imp 15868 89
all 15869
imp 15870 89
+ 9649 15865
= 17 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15871 15877
imp 15878 89
imp 15879 15631
imp 15880 89
imp 15881 89
imp 356 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 9661 9630
all 15891
all 15892
imp 15893 89
imp 15879 15894
imp 15895 89
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
all 15900
imp 9734 9662
all 15902
all 15903
imp 15904 89
imp 11962 15905
imp 15906 89
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
spec 1797 223 9698
spec 15913 14170 15914
+ 699 682
s 15916
+ 15917 1
= 15918 9743
imp 15919 89
all 15920
imp 15921 89
+ 9748 15916
= 17 15923
imp 15924 89
all 15925
imp 15926 89
imp 15927 89
imp 15922 15928
imp 15929 89
imp 3059 4518
all 15931
imp 15932 89
imp 15930 15933
imp 15934 89
imp 15935 89
imp 356 15936
imp 15937 89
imp 15938 89
all 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
+ 472 699
s 15945
+ 15946 1
* 10208 5
s 15948
= 15947 15949
imp 15950 89
all 15951
imp 15952 89
* 1 15949
+ 15954 15945
= 17 15955
imp 15956 89
all 15957
imp 15958 89
imp 15959 89
imp 15953 15960
imp 15961 89
imp 2500 4953
all 15963
imp 15964 89
imp 15962 15965
imp 15966 89
imp 15967 89
imp 356 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
= 112 349
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 347 15981
imp 15982 89
= 112 15923
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15922 15988
imp 15989 89
= 682 314
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
imp 312 15995
imp 15996 89
= 682 506
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 504 16002
imp 16003 89
imp 16004 89
imp 4507 16005
imp 16006 89
imp 16007 89
imp 15997 16008
imp 16009 89
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
all 16014
imp 16015 89
imp 3059 16016
all 16017
imp 16018 89
imp 15990 16019
imp 16020 89
imp 16021 89
imp 15983 16022
imp 16023 89
imp 16024 89
all 16025
imp 16026 89
spec 15974 5 3264
spec 16025 1 3264
= 341 9812
imp 16030 89
all 16031
imp 16032 89
+ 9817 0
= 127 16034
imp 16035 89
all 16036
imp 16037 89
imp 16038 89
imp 16033 16039
imp 16040 89
= 341 3935
imp 16042 89
all 16043
imp 16044 89
imp 16045 9863
spec 15892 0 3264
spec 16046 0 16047
spec 1470 682 3264
mp 9833 16048 16049
mp 16041 16050 3264
mp 356 3264 16051
mp 15879 3264 3264
imp 842 89
= 497 9899
imp 16055 89
all 16056
imp 16057 89
+ 9904 18
= 699 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16058 16064
imp 16065 89
imp 16066 89
imp 3980 16067
imp 16068 89
imp 16069 89
imp 10322 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
* 498 699
s 16078
= 497 16079
imp 16080 89
all 16081
imp 16082 89
* 1 16079
+ 16084 18
= 472 16085
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 16083 16090
imp 16091 89
imp 16092 89
imp 4507 16093
imp 16094 89
imp 16095 89
imp 10559 16096
imp 16097 89
imp 16098 89
all 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 443 16104
spec 16105 1 3264
mp 480 16106 3264
* 223 225
s 16108
= 169 16109
imp 16110 89
all 16111
imp 16112 89
* 1 16109
+ 16114 17
= 682 16115
imp 16116 89
all 16117
imp 16118 89
imp 16119 89
imp 16113 16120
imp 16121 89
imp 12216 3727
imp 16123 89
imp 16124 89
imp 12879 16125
imp 16126 89
imp 16127 89
all 16128
imp 16129 89
imp 16130 386
imp 16130 89
imp 16132 191
imp 16133 89
imp 16131 16134
imp 16135 89
* 545 225
s 16137
= 497 16138
imp 16139 89
all 16140
imp 16141 89
* 1 16138
+ 16143 18
= 682 16144
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16142 16149
imp 16150 89
imp 16151 89
imp 16136 16152
imp 16153 89
imp 16154 89
imp 16122 16155
imp 16156 89
imp 16157 89
all 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
* 226 682
s 16164
= 169 16165
imp 16166 89
all 16167
imp 16168 89
* 1 16165
+ 16170 17
= 699 16171
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 16169 16176
imp 16177 89
= 4601 722
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 8559 16183
imp 16184 89
+ 7947 4024
= 16186 4027
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
imp 4905 16194
imp 16195 89
imp 16196 89
imp 16185 16197
imp 16198 89
imp 16199 89
imp 4891 16200
imp 16201 89
imp 16202 89
imp 4881 16203
imp 16204 89
imp 16205 89
imp 4866 16206
imp 16207 89
= 4601 719
imp 16209 89
all 16210
imp 16211 89
imp 16212 4060
imp 16213 89
imp 16214 89
imp 16208 16215
imp 16216 89
imp 16217 89
all 16218
imp 16219 89
imp 16220 386
imp 16220 89
imp 16222 191
imp 16223 89
imp 16221 16224
imp 16225 89
* 2014 682
s 16227
= 497 16228
imp 16229 89
all 16230
imp 16231 89
* 1 16228
+ 16233 18
= 699 16234
imp 16235 89
all 16236
imp 16237 89
imp 16238 89
imp 16232 16239
imp 16240 89
imp 16241 89
imp 16226 16242
imp 16243 89
imp 16244 89
imp 16178 16245
imp 16246 89
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
all 16251
imp 16252 89
= 357 16109
imp 16254 89
all 16255
imp 16256 89
+ 16114 112
= 682 16258
imp 16259 89
all 16260
imp 16261 89
imp 16262 89
imp 16257 16263
imp 16264 89
s 135
+ 16266 1
= 16267 16138
imp 16268 89
all 16269
imp 16270 89
+ 16143 135
= 682 16272
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 16271 16277
imp 16278 89
imp 16279 89
imp 16136 16280
imp 16281 89
imp 16282 89
imp 16265 16283
imp 16284 89
imp 16285 89
all 16286
imp 16287 89
spec 16251 5 3264
spec 16286 1 3264
= 357 2492
imp 16291 89
all 16292
imp 16293 89
* 223 699
s 16295
= 7 16296
imp 16297 89
all 16298
imp 16299 89
* 1 16296
+ 16301 5
= 472 16302
imp 16303 89
all 16304
imp 16305 89
imp 16306 89
imp 16300 16307
imp 16308 89
= 7 16109
imp 16310 89
all 16311
imp 16312 89
+ 16114 5
= 682 16314
imp 16315 89
all 16316
imp 16317 89
imp 16318 89
imp 16313 16319
imp 16320 89
imp 16309 16321
imp 8495 16322
imp 10013 2811
all 16324
spec 16325 17 3264
spec 16323 5 16326
mp 16294 16327 3264
mp 10322 16328 3264
mp 321 3264 16329
mp 3980 3264 3264
= 9893 2492
imp 16332 89
all 16333
imp 16334 89
+ 545 1
= 16336 4836
imp 16337 89
all 16338
imp 16339 89
* 545 699
s 16341
= 7 16342
imp 16343 89
all 16344
imp 16345 89
* 1 16342
+ 16347 5
= 472 16348
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 16346 16353
imp 16354 89
= 7 16138
imp 16356 89
all 16357
imp 16358 89
+ 16143 5
= 682 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16359 16365
imp 16366 89
imp 16355 16367
imp 16340 16368
spec 16325 168 3264
spec 16369 8 16370
= 16336 6
imp 16372 89
all 16373
imp 16374 89
imp 14561 16375
spec 175 168 3264
spec 16376 376 16377
mp 6743 16378 3264
mp 16335 16371 16379
mp 16066 16380 3264
mp 513 16331 16381
intro 16382
mp 3982 16330 16383
intro 16384
mp 3985 16290 16385
intro 16386
mp 16288 16289 16387
intro 16388
intro 16389
mp 16066 3264 3264
intro 16391
intro 16392
mp 16068 3264 16393
intro 16394
dne 16395
mp 16066 16390 16396
intro 16397
intro 16331
intro 16399
mp 16068 3264 16400
intro 16401
dne 16402
mp 3980 16398 16403
intro 16404
mp 16069 3264 3264
intro 16406
intro 16407
mp 16071 3264 16408
intro 16409
dne 16410
mp 16069 16405 16411
intro 16412
mp 10322 3264 3264
intro 16414
intro 16415
mp 16071 3264 16416
intro 16417
dne 16418
mp 10322 16413 16419
intro 16420
mp 16072 16421 3264
mp 16253 3264 16422
intro 16423
gen 16424
mp 16074 3264 16425
intro 16426
dne 16427
mp 16163 3264 16428
intro 16429
gen 16430
mp 16077 16107 16431
intro 16432
dne 16433
intro 16434
= 8 472
imp 16436 89
all 16437
imp 16438 89
spec 209 699 14915
spec 1492 699 14917
mp 11936 16441 3264
mp 16439 16440 16442
mp 16054 16443 3264
mp 480 16435 16444
mp 3991 3264 16445
intro 16446
* 498 225
s 16448
= 497 16449
imp 16450 89
all 16451
imp 16452 89
* 1 16449
+ 16454 18
= 682 16455
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 16453 16460
imp 16461 89
imp 16462 89
imp 4507 16463
imp 16464 89
imp 16465 89
imp 10587 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 89
all 16472
imp 16473 89
subst 11125 1 699 3264 11267
* 3051 112
s 16476
= 4681 16477
imp 16478 89
all 16479
imp 16480 89
* 1 16477
+ 16482 472
= 127 16483
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 16481 16488
imp 16489 89
imp 12766 386
imp 12769 191
imp 16492 89
imp 16491 16493
imp 16494 89
+ 472 5
s 16496
+ 16497 1
* 10208 112
s 16499
= 16498 16500
imp 16501 89
all 16502
imp 16503 89
* 1 16500
+ 16505 16496
= 127 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16504 16511
imp 16512 89
imp 16513 89
imp 16495 16514
imp 16515 89
imp 16516 89
imp 16490 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
* 2492 127
s 16523
= 169 16524
imp 16525 89
all 16526
imp 16527 89
* 1 16524
+ 16529 17
= 225 16530
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
imp 16528 16535
imp 16536 89
= 6812 582
imp 16538 89
all 16539
imp 16540 89
imp 16541 89
imp 6811 16542
imp 16543 89
+ 12699 720
= 16545 724
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 3729 16553
imp 16554 89
imp 16555 89
imp 16544 16556
imp 16557 89
imp 16558 89
imp 3715 16559
imp 16560 89
imp 16561 89
imp 3705 16562
imp 16563 89
imp 16564 89
imp 3689 16565
imp 16566 89
imp 6816 759
imp 16568 89
imp 16569 89
imp 16567 16570
imp 16571 89
imp 16572 89
all 16573
imp 16574 89
imp 16575 386
imp 16575 89
imp 16577 191
imp 16578 89
imp 16576 16579
imp 16580 89
s 2492
* 16582 127
s 16583
= 497 16584
imp 16585 89
all 16586
imp 16587 89
* 1 16584
+ 16589 18
= 225 16590
imp 16591 89
all 16592
imp 16593 89
imp 16594 89
imp 16588 16595
imp 16596 89
imp 16597 89
imp 16581 16598
imp 16599 89
imp 16600 89
imp 16537 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
spec 16607 682 3264
* 3935 17
s 16609
= 4751 16610
imp 16611 89
all 16612
imp 16613 89
* 1 16610
+ 16615 699
= 112 16616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
imp 16614 16621
imp 16622 89
= 225 51
imp 12686 16624
= 225 0
imp 12689 16626
imp 16627 89
imp 16625 16628
imp 16629 89
* 9741 17
s 16631
= 15918 16632
imp 16633 89
all 16634
imp 16635 89
* 1 16632
+ 16637 15916
= 112 16638
imp 16639 89
all 16640
imp 16641 89
imp 16642 89
imp 16636 16643
imp 16644 89
imp 16645 89
imp 16630 16646
imp 16647 89
imp 16648 89
imp 16623 16649
imp 16650 89
spec 16520 225 3264
* 3935 127
s 16653
= 4751 16654
imp 16655 89
all 16656
imp 16657 89
* 1 16654
+ 16659 699
= 225 16660
imp 16661 89
all 16662
imp 16663 89
imp 16664 89
imp 16658 16665
imp 16666 89
* 3051 225
s 16668
= 7 16669
imp 16670 89
all 16671
imp 16672 89
* 1 16669
+ 16674 5
= 682 16675
imp 16676 89
all 16677
imp 16678 89
imp 16679 89
imp 16673 16680
imp 16681 89
= 7 16477
imp 16683 89
all 16684
imp 16685 89
+ 16482 5
= 127 16687
imp 16688 89
all 16689
imp 16690 89
imp 16691 89
imp 16686 16692
imp 16693 89
imp 16682 16694
imp 10373 16695
imp 1702 2821
imp 9734 16697
all 16698
spec 16699 699 3264
spec 16696 682 16700
mp 10369 16701 10393
mp 16667 16702 3264
mp 16623 3264 16703
mp 16630 3264 3264
mp 16645 16705 3264
intro 16706
mp 16648 16704 16707
intro 16708
mp 16651 16652 16709
intro 16710
mp 16522 16608 16711
intro 16712
subst 16474 699 1 16475 16713
mp 3991 3264 16714
intro 16715
mp 16054 16447 16716
intro 16717
dne 16718
intro 16719
gen 16720
mp 15630 16053 16721
intro 16722
mp 15881 16052 16723
intro 16724
mp 15884 16029 16725
intro 16726
mp 16027 16028 16727
intro 16728
intro 16729
mp 15893 3264 3264
intro 16731
intro 16732
mp 15895 3264 16733
intro 16734
dne 16735
mp 15893 16730 16736
intro 16737
intro 16053
intro 16739
mp 15895 3264 16740
intro 16741
dne 16742
mp 15879 16738 16743
intro 16744
mp 15896 16745 3264
mp 15976 3264 16746
intro 16747
gen 16748
mp 15898 3264 16749
intro 16750
dne 16751
mp 15944 3264 16752
intro 16753
gen 16754
mp 15901 15915 16755
intro 16756
dne 16757
intro 16758
mp 2127 3264 3264
intro 16760
intro 16761
mp 2129 3264 16762
intro 16763
dne 16764
mp 2127 16759 16765
intro 16766
mp 1815 3264 3264
intro 16768
intro 16769
mp 2129 3264 16770
intro 16771
dne 16772
mp 1815 16767 16773
intro 16774
mp 2130 3264 3264
intro 16776
intro 16777
mp 2132 3264 16778
intro 16779
dne 16780
mp 2130 16775 16781
intro 16782
mp 356 3264 3264
intro 16784
intro 16785
mp 2132 3264 16786
intro 16787
dne 16788
mp 356 16783 16789
intro 16790
mp 2133 16791 3264
mp 15890 3264 16792
intro 16793
gen 16794
mp 2135 3264 16795
intro 16796
dne 16797
mp 15864 3264 16798
intro 16799
gen 16800
mp 2138 3264 16801
intro 16802
dne 16803
intro 16804
intro 16805
gen 16806
gen 16807
gen 16808
gen 16809
gen 16810
gen 16811
mp 2181 15838 16812
intro 16813
= 0 349
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
imp 347 16819
imp 16820 89
= 0 314
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 312 16826
imp 16827 89
imp 1424 89
imp 428 16829
imp 16830 89
+ 447 864
= 16832 893
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
imp 890 16840
imp 16841 89
imp 16842 89
imp 16831 16843
imp 16844 89
imp 16845 89
imp 875 16846
imp 16847 89
imp 16848 89
imp 863 16849
imp 16850 89
imp 16851 89
imp 848 16852
imp 16853 89
imp 1962 924
imp 16855 89
imp 16856 89
imp 16854 16857
imp 16858 89
imp 16859 89
all 16860
imp 16861 89
imp 16862 386
imp 16862 89
imp 16864 191
imp 16865 89
imp 16863 16866
imp 16867 89
= 0 506
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
imp 504 16873
imp 16874 89
imp 16875 89
imp 16868 16876
imp 16877 89
imp 16878 89
imp 16828 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 373 16887
all 16888
imp 16889 89
imp 16821 16890
imp 16891 89
imp 16892 89
imp 16821 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
spec 2104 0 3264
* 51 0
s 16900
= 341 16901
imp 16902 89
all 16903
imp 16904 89
* 1 16901
+ 16906 0
= 0 16907
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
imp 16905 16912
imp 16913 89
* 246 0
s 16915
= 169 16916
imp 16917 89
all 16918
imp 16919 89
* 1 16916
+ 16921 17
= 0 16922
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
imp 16920 16927
imp 16928 89
* 498 0
s 16930
= 497 16931
imp 16932 89
all 16933
imp 16934 89
* 1 16931
+ 16936 18
= 0 16937
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
imp 16935 16942
imp 16943 89
imp 16944 89
imp 2144 16945
imp 16946 89
imp 16947 89
imp 16929 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 373 16956
all 16957
imp 16958 89
imp 16914 16959
imp 16960 89
imp 16961 89
imp 16914 16962
imp 16963 89
spec 16896 0 3264
spec 1470 16900 3264
mp 16905 3264 16966
* 0 16901
+ 16968 0
= 0 16969
spec 16909 0 3264
= 1 16969
= 16969 1
+ 0 0
add0 0
law 16975
+ 1 0
= 16969 16977
= 16968 1
* 0 51
spec 49 51 3264
= 16968 48
= 16901 193
mul0 51
law 16984
refl 16901
law 16986
subst 16983 16900 0 16985 16987
refl 16968
law 16989
subst 16982 16901 51 16988 16990
subst 16979 16980 0 16981 16991
refl 16969
law 16993
subst 16978 16968 0 16992 16994
subst 16973 16974 0 16976 16995
subst 16972 16969 0 16996 16994
mp 16970 16971 16997
intro 16998
mp 16911 16967 16999
intro 17000
mp 16914 3264 17001
spec 181 1 3264
imp 97 186
imp 1046 17004
spec 14580 0 14581
spec 17005 1 17006
mp 373 17007 3264
spec 97 1 3264
mp 97 17008 17009
mp 180 17003 17010
intro 17011
dne 17012
intro 17013
gen 17014
mp 16958 17002 17015
intro 17016
mp 16961 17002 17017
intro 17018
mp 16964 16965 17019
intro 17020
mp 16898 16899 17021
intro 17022
gen 17023
gen 17024
gen 17025
mp 2109 16814 17026
intro 17027
imp 1254 89
all 17029
imp 17030 89
imp 2072 17031
all 17032
imp 1219 89
all 17034
imp 17035 89
ind 2072
spec 17034 51 3264
imp 15382 1174
imp 15384 386
imp 17040 89
imp 17039 17041
imp 17042 89
imp 17043 1194
imp 17044 89
imp 17045 89
imp 321 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
imp 373 17054
all 17055
imp 17056 89
imp 1137 17057
imp 17058 89
imp 17059 89
imp 1137 17060
imp 17061 89
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
imp 15462 1174
imp 15464 386
imp 17070 89
imp 17069 17071
imp 17072 89
imp 17073 1194
imp 17074 89
imp 17075 89
imp 321 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 373 17084
all 17085
imp 17086 89
imp 1137 17087
imp 17088 89
imp 17089 89
imp 1137 17090
imp 17091 89
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
all 17098
spec 1465 17 3264
spec 17099 5 17100
spec 17068 1 17101
mp 1463 17038 17102
intro 17103
mp 17036 17037 17104
imp 11059 2036
imp 17106 89
imp 17107 89
imp 1137 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 17116 89
all 17117
imp 17118 89
imp 2010 89
all 17120
imp 17121 89
= 51 5
imp 14907 17123
imp 15517 15541
imp 17125 89
imp 17124 17126
imp 17127 89
spec 17120 51 3264
mp 17124 3264 15530
mp 17125 17130 15551
intro 17131
mp 17128 17129 17132
intro 17133
mp 17122 3264 17134
intro 17135
= 5 5
imp 14907 17137
imp 15517 2431
imp 17139 89
imp 17138 17140
imp 17141 89
spec 17120 5 3264
intro 3619
mp 17138 3264 17144
mp 17139 17145 15530
intro 17146
mp 17142 17143 17147
intro 17148
mp 17122 3264 17149
intro 17150
mp 15517 17136 17151
intro 17152
dne 17153
imp 11380 89
all 17155
imp 17156 89
spec 17155 59 3264
imp 15577 1273
imp 17159 89
imp 17160 89
imp 1137 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
s 8104
+ 17170 1
= 17171 6278
imp 17172 89
all 17173
imp 17174 89
+ 6283 8104
= 17 17176
imp 17177 89
all 17178
imp 17179 89
imp 17180 89
imp 17175 17181
imp 17182 89
imp 17183 11369
imp 17184 89
imp 17185 89
imp 1137 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 1289 17194
imp 17169 17195
= 2013 9644
imp 17197 89
all 17198
imp 17199 89
+ 9649 2011
= 17 17201
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
imp 17200 17206
imp 17207 89
imp 11936 4343
all 17209
imp 17210 89
imp 17208 17211
imp 17212 89
imp 17213 89
imp 1137 17214
imp 17215 89
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
all 17220
imp 17221 89
imp 11350 17222
imp 11306 17223
all 17224
imp 923 4476
all 17226
imp 17227 89
imp 1815 17228
imp 17229 89
imp 17230 89
imp 1137 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
imp 2033 4476
all 17240
imp 17241 89
imp 2029 17242
imp 17243 89
imp 17244 89
imp 1137 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 1179 17253
imp 17239 17254
all 17255
all 17256
imp 923 8817
all 17258
imp 17259 89
imp 1815 17260
imp 17261 89
imp 17262 89
imp 1137 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
imp 15696 1174
imp 15698 386
imp 17273 89
imp 17272 17274
imp 17275 89
imp 2033 8817
all 17277
imp 17278 89
imp 2029 17279
imp 17280 89
imp 17281 89
imp 1137 17282
imp 17283 89
imp 17284 89
all 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17276 17290
imp 17271 17291
all 17292
all 17293
all 17294
imp 923 8992
all 17296
imp 17297 89
imp 1815 17298
imp 17299 89
imp 17300 89
imp 1137 17301
imp 17302 89
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
all 17307
imp 17308 89
imp 15782 1174
imp 15784 386
imp 17311 89
imp 17310 17312
imp 17313 89
imp 2033 8992
all 17315
imp 17316 89
imp 2029 17317
imp 17318 89
imp 17319 89
imp 1137 17320
imp 17321 89
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
imp 17314 17328
imp 17309 17329
all 17330
all 17331
all 17332
all 17333
spec 2054 225 3264
spec 17334 127 17335
spec 17295 112 17336
spec 17257 17 17337
spec 17225 5 17338
spec 17196 1 17339
mp 1919 17340 3264
mp 2010 17341 3264
mp 2047 17158 17342
intro 17343
mp 17157 3264 17344
intro 17345
gen 17346
mp 17121 17154 17347
intro 17348
dne 17349
mp 17119 3264 17350
intro 17351
gen 17352
mp 2071 3264 17353
intro 17354
dne 17355
intro 17356
gen 17357
mp 17033 17105 17358
gen 17359
gen 17360
gen 17361
mp 2076 17028 17362
intro 17363
s 2644
+ 17365 1
= 17366 6278
imp 17367 89
all 17368
imp 17369 89
+ 6283 2644
= 17 17371
imp 17372 89
all 17373
imp 17374 89
imp 17375 89
imp 17370 17376
imp 17377 89
imp 17378 11369
imp 17379 89
imp 17380 89
imp 1137 17381
imp 17382 89
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
s 8445
+ 17390 1
= 17391 9644
imp 17392 89
all 17393
imp 17394 89
+ 9649 8445
= 17 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17395 17401
imp 17402 89
imp 17403 17211
imp 17404 89
imp 17405 89
imp 1137 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
imp 17403 15894
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 17419 89
all 17420
spec 15913 1018 15914
s 8567
+ 17423 1
= 17424 9743
imp 17425 89
all 17426
imp 17427 89
+ 9748 8567
= 17 17429
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
imp 17428 17434
imp 17435 89
imp 3059 4476
all 17437
imp 17438 89
imp 17436 17439
imp 17440 89
imp 17441 89
imp 1137 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
* 472 699
s 17451
+ 17452 1
= 17453 15949
imp 17454 89
all 17455
imp 17456 89
+ 15954 17451
= 17 17458
imp 17459 89
all 17460
imp 17461 89
imp 17462 89
imp 17457 17463
imp 17464 89
imp 2500 5884
all 17466
imp 17467 89
imp 17465 17468
imp 17469 89
imp 17470 89
imp 1137 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
= 112 17429
imp 17480 89
all 17481
imp 17482 89
imp 17483 89
imp 17428 17484
imp 17485 89
= 682 1186
imp 17487 89
all 17488
imp 17489 89
imp 17490 89
imp 1185 17491
imp 17492 89
imp 17493 89
imp 4465 17494
imp 17495 89
imp 17496 89
imp 15997 17497
imp 17498 89
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 3059 17505
all 17506
imp 17507 89
imp 17486 17508
imp 17509 89
imp 17510 89
imp 9775 17511
imp 17512 89
imp 17513 89
all 17514
imp 17515 89
spec 17477 5 3264
spec 17514 1 3264
spec 16046 51 16047
mp 9833 17519 16049
mp 9825 17520 3264
mp 1137 3264 17521
mp 17403 3264 3264
= 1181 9899
imp 17524 89
all 17525
imp 17526 89
+ 9904 69
= 699 17528
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 17527 17533
imp 17534 89
imp 17535 89
imp 4332 17536
imp 17537 89
imp 17538 89
imp 10322 17539
imp 17540 89
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
all 17545
= 1181 16079
imp 17547 89
all 17548
imp 17549 89
+ 16084 69
= 472 17551
imp 17552 89
all 17553
imp 17554 89
imp 17555 89
imp 17550 17556
imp 17557 89
imp 17558 89
imp 4465 17559
imp 17560 89
imp 17561 89
imp 10559 17562
imp 17563 89
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 443 17570
spec 17571 1 3264
mp 480 17572 3264
imp 16130 966
imp 16132 386
imp 17575 89
imp 17574 17576
imp 17577 89
= 1181 16138
imp 17579 89
all 17580
imp 17581 89
+ 16143 69
= 682 17583
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
imp 17582 17588
imp 17589 89
imp 17590 89
imp 17578 17591
imp 17592 89
imp 17593 89
imp 16122 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 16220 2242
imp 16222 386
imp 17604 89
imp 17603 17605
imp 17606 89
= 1181 16228
imp 17608 89
all 17609
imp 17610 89
+ 16233 69
= 699 17612
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
imp 17611 17617
imp 17618 89
imp 17619 89
imp 17607 17620
imp 17621 89
imp 17622 89
imp 16178 17623
imp 17624 89
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
all 17629
imp 17630 89
s 148
+ 17632 1
= 17633 16138
imp 17634 89
all 17635
imp 17636 89
+ 16143 148
= 682 17638
imp 17639 89
all 17640
imp 17641 89
imp 17642 89
imp 17637 17643
imp 17644 89
imp 17645 89
imp 17578 17646
imp 17647 89
imp 17648 89
imp 16265 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
spec 17629 5 3264
spec 17652 1 3264
mp 4332 3264 3264
spec 16369 59 16370
mp 16335 17658 16379
mp 17535 17659 3264
mp 1193 17657 17660
intro 17661
mp 4334 16330 17662
intro 17663
mp 4337 17656 17664
intro 17665
mp 17654 17655 17666
intro 17667
intro 17668
mp 17535 3264 3264
intro 17670
intro 17671
mp 17537 3264 17672
intro 17673
dne 17674
mp 17535 17669 17675
intro 17676
intro 17657
intro 17678
mp 17537 3264 17679
intro 17680
dne 17681
mp 4332 17677 17682
intro 17683
mp 17538 3264 3264
intro 17685
intro 17686
mp 17540 3264 17687
intro 17688
dne 17689
mp 17538 17684 17690
intro 17691
mp 17540 3264 16416
intro 17693
dne 17694
mp 10322 17692 17695
intro 17696
mp 17541 17697 3264
mp 17631 3264 17698
intro 17699
gen 17700
mp 17543 3264 17701
intro 17702
dne 17703
mp 17602 3264 17704
intro 17705
gen 17706
mp 17546 17573 17707
intro 17708
dne 17709
intro 17710
mp 480 17711 16444
mp 4343 3264 17712
intro 17713
= 1181 16449
imp 17715 89
all 17716
imp 17717 89
+ 16454 69
= 682 17719
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
imp 17718 17724
imp 17725 89
imp 17726 89
imp 4465 17727
imp 17728 89
imp 17729 89
imp 10587 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
all 17736
imp 17737 89
imp 12766 1364
imp 12769 386
imp 17740 89
imp 17739 17741
imp 17742 89
s 864
+ 17744 1
= 17745 16500
imp 17746 89
all 17747
imp 17748 89
+ 16505 864
= 127 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17749 17755
imp 17756 89
imp 17757 89
imp 17743 17758
imp 17759 89
imp 17760 89
imp 16490 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 16575 388
imp 16577 386
imp 17768 89
imp 17767 17769
imp 17770 89
= 1181 16584
imp 17772 89
all 17773
imp 17774 89
+ 16589 69
= 225 17776
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
imp 17775 17781
imp 17782 89
imp 17783 89
imp 17771 17784
imp 17785 89
imp 17786 89
imp 16537 17787
imp 17788 89
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
spec 17793 682 3264
= 225 699
imp 12686 17795
imp 12689 16624
imp 17797 89
imp 17796 17798
imp 17799 89
= 17424 16632
imp 17801 89
all 17802
imp 17803 89
+ 16637 8567
= 112 17805
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 17804 17810
imp 17811 89
imp 17812 89
imp 17800 17813
imp 17814 89
imp 17815 89
imp 16623 17816
imp 17817 89
spec 17764 225 3264
mp 17800 3264 3264
mp 17812 17820 3264
intro 17821
mp 17815 16704 17822
intro 17823
mp 17818 17819 17824
intro 17825
mp 17766 17794 17826
intro 17827
subst 17738 699 1 16475 17828
mp 4343 3264 17829
intro 17830
mp 16054 17714 17831
intro 17832
dne 17833
intro 17834
gen 17835
mp 17210 17523 17836
intro 17837
mp 17405 17522 17838
intro 17839
mp 17408 17518 17840
intro 17841
mp 17516 17517 17842
intro 17843
intro 17844
mp 17415 3264 16733
intro 17846
dne 17847
mp 15893 17845 17848
intro 17849
intro 17523
intro 17851
mp 17415 3264 17852
intro 17853
dne 17854
mp 17403 17850 17855
intro 17856
mp 17416 17857 3264
mp 17479 3264 17858
intro 17859
gen 17860
mp 17418 3264 17861
intro 17862
dne 17863
mp 17450 3264 17864
intro 17865
gen 17866
mp 17421 17422 17867
intro 17868
dne 17869
intro 17870
mp 1907 3264 3264
intro 17872
intro 17873
mp 1909 3264 17874
intro 17875
dne 17876
mp 1907 17871 17877
intro 17878
mp 1909 3264 16770
intro 17880
dne 17881
mp 1815 17879 17882
intro 17883
mp 1910 3264 3264
intro 17885
intro 17886
mp 1912 3264 17887
intro 17888
dne 17889
mp 1910 17884 17890
intro 17891
mp 1912 3264 10489
intro 17893
dne 17894
mp 1137 17892 17895
intro 17896
mp 1913 17897 3264
mp 17414 3264 17898
intro 17899
gen 17900
mp 1915 3264 17901
intro 17902
dne 17903
mp 17389 3264 17904
intro 17905
gen 17906
mp 1918 3264 17907
intro 17908
dne 17909
intro 17910
intro 17911
gen 17912
gen 17913
gen 17914
gen 17915
gen 17916
gen 17917
mp 2055 17364 17918
intro 17919
imp 1568 1509
imp 439 17921
all 17922
+ 225 17
+ 17924 1
= 17925 5
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 17923 17930
imp 17931 89
imp 17932 89
imp 439 17933
imp 17934 89
imp 17935 89
all 17936
+ 682 112
+ 17938 1
= 17939 5
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 1512 17944
imp 17945 89
imp 17946 89
imp 439 17947
imp 17948 89
imp 17949 89
all 17950
imp 17951 89
spec 1522 113 3264
spec 17952 5 17953
imp 2810 292
imp 4724 17955
all 17956
all 17957
imp 17958 89
imp 1815 17959
imp 17960 89
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
imp 1783 1750
imp 1768 17968
all 17969
all 17970
imp 17971 89
all 17972
= 4587 5
imp 17974 89
all 17975
imp 17976 89
= 8 225
imp 17978 89
all 17979
imp 17980 89
imp 17981 1509
imp 439 17982
all 17983
imp 2810 1750
imp 4724 17985
all 17986
all 17987
imp 17988 89
all 17989
imp 17990 89
imp 4609 17991
imp 17984 17992
imp 439 17993
imp 10028 1750
imp 1687 17995
all 17996
all 17997
imp 17998 89
all 17999
imp 18000 89
imp 4620 18001
imp 1512 18002
imp 439 18003
all 18004
= 9474 5
imp 18006 89
all 18007
imp 18008 89
= 396 1695
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
imp 1693 18014
imp 18015 89
imp 18016 1750
imp 1687 18017
all 18018
all 18019
imp 18020 89
all 18021
imp 18022 89
imp 18009 18023
imp 1512 18024
imp 439 18025
all 18026
all 18027
spec 1763 127 3264
spec 18028 112 18029
spec 18005 17 18030
spec 17994 1 18031
mp 439 18032 3264
mp 17923 18033 3264
= 4587 17924
imp 18035 89
all 18036
imp 18037 89
= 4596 17938
imp 18039 89
all 18040
imp 18041 89
imp 17943 4609
imp 18042 18043
spec 4623 6547 4624
spec 18044 1 18045
= 6547 6547
spec 18036 5 3264
refl 6547
law 18049
mp 18047 18048 18050
intro 18051
mp 18038 18046 18052
mp 17929 18053 3264
mp 17977 18034 18054
imp 10028 292
imp 7397 18056
all 18057
all 18058
imp 18059 89
imp 15577 18060
imp 18061 89
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
* 226 112
s 18069
= 224 18070
imp 18071 89
all 18072
imp 18073 89
* 1 18070
+ 18075 127
= 5 18076
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
imp 18074 18081
imp 18082 89
= 127 9622
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 9620 18088
imp 18089 89
= 112 9622
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
imp 9620 18095
imp 18096 89
imp 18090 18097
imp 4724 18098
all 18099
all 18100
imp 18101 89
imp 18083 18102
imp 18103 89
imp 18104 89
all 18105
imp 17981 1615
imp 439 18107
all 18108
= 8 682
imp 18110 89
all 18111
imp 18112 89
imp 18113 965
imp 439 18114
all 18115
* 683 127
s 18117
= 169 18118
imp 18119 89
all 18120
imp 18121 89
* 1 18118
+ 18123 17
= 5 18124
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
imp 18122 18129
imp 18130 89
= 225 1695
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
imp 1693 18136
imp 18137 89
imp 18138 1709
imp 7397 18139
all 18140
all 18141
imp 18142 89
imp 18131 18143
imp 18144 89
imp 18145 89
all 18146
imp 18147 89
imp 1505 18148
imp 18116 18149
imp 1673 18150
imp 1505 1572
imp 439 18152
all 18153
= 5 10580
imp 18155 89
all 18156
imp 18157 89
imp 18158 89
imp 10578 18159
imp 18160 89
= 682 1776
imp 18162 89
all 18163
imp 18164 89
imp 18165 89
imp 1774 18166
imp 18167 89
= 112 1776
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
imp 1774 18173
imp 18174 89
imp 18168 18175
imp 1687 18176
all 18177
all 18178
imp 18179 89
imp 18161 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 1568 18185
imp 18154 18186
imp 428 18187
all 18188
spec 1725 1 3264
spec 1724 5 18190
spec 18189 112 18191
spec 18151 17 18192
mp 1003 18193 3264
mp 18109 18194 3264
= 17939 17
imp 18196 89
all 18197
imp 18198 89
= 113 17938
imp 18200 89
all 18201
imp 18202 89
+ 699 127
= 128 18204
imp 18205 89
all 18206
imp 18207 89
+ 18204 1
= 18209 5
imp 18210 89
all 18211
imp 18212 89
imp 18213 1735
imp 18208 18214
= 4587 17
imp 18216 89
all 18217
imp 18218 89
imp 108 17977
imp 18219 18220
all 18221
spec 125 17 3264
spec 18222 17924 18223
spec 18215 5 18224
+ 17 225
= 18226 17924
spec 18201 225 3264
spec 6482 225 6483
mp 18227 18228 18229
intro 18230
mp 18203 18225 18231
mp 18199 18232 3264
mp 117 18195 18233
= 4601 2670
imp 18235 89
all 18236
imp 18237 89
+ 2675 682
= 17 18239
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
imp 18238 18244
imp 18245 89
imp 10051 292
imp 6664 18247
all 18248
all 18249
imp 18250 89
imp 18246 18251
imp 18252 89
imp 18253 89
all 18254
imp 18255 89
imp 18256 89
all 18257
imp 18258 89
spec 18257 1 3264
imp 2810 18097
imp 4724 18261
all 18262
all 18263
imp 18264 89
imp 18083 18265
imp 18266 89
spec 18063 17 3264
mp 18083 3264 3264
= 225 9952
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
imp 9950 18274
imp 18275 89
= 127 9952
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
imp 9950 18281
imp 18282 89
imp 18276 18283
imp 8693 18284
= 225 1776
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
imp 1774 18290
imp 18291 89
imp 18168 18292
imp 6664 18293
all 18294
spec 18295 5 3264
spec 18285 1 18296
mp 4724 18297 3264
* 246 376
s 18299
= 7 18300
imp 18301 89
all 18302
imp 18303 89
* 1 18300
+ 18305 5
= 381 18306
imp 18307 89
all 18308
imp 18309 89
imp 18310 89
imp 18304 18311
imp 18312 89
imp 18313 18276
imp 8693 18314
imp 10051 18168
imp 6664 18316
all 18317
spec 18318 5 3264
spec 18315 1 18319
mp 4724 18320 3264
mp 2810 18321 3264
mp 18090 18298 18322
intro 18323
intro 18324
gen 18325
gen 18326
mp 18264 18269 18327
intro 18328
mp 18267 18268 18329
intro 18330
mp 18065 18260 18331
intro 18332
intro 18333
mp 18101 3264 3264
intro 18335
intro 18336
mp 18103 3264 18337
intro 18338
dne 18339
mp 18101 18334 18340
intro 18341
intro 18269
intro 18343
mp 18103 3264 18344
intro 18345
dne 18346
mp 18083 18342 18347
intro 18348
mp 18104 18349 3264
mp 18259 3264 18350
intro 18351
gen 18352
mp 18106 18234 18353
intro 18354
dne 18355
mp 18068 3264 18356
intro 18357
gen 18358
mp 17973 18055 18359
intro 18360
dne 18361
intro 18362
mp 17929 3264 3264
intro 18364
intro 18365
mp 17931 3264 18366
intro 18367
dne 18368
mp 17929 18363 18369
intro 18370
mp 17923 3264 3264
intro 18372
intro 18373
mp 17931 3264 18374
intro 18375
dne 18376
mp 17923 18371 18377
intro 18378
mp 17932 3264 3264
intro 18380
intro 18381
mp 17934 3264 18382
intro 18383
dne 18384
mp 17932 18379 18385
intro 18386
mp 439 3264 3264
intro 18388
intro 18389
mp 17934 3264 18390
intro 18391
dne 18392
mp 439 18387 18393
intro 18394
mp 17935 18395 3264
mp 17967 3264 18396
intro 18397
gen 18398
mp 17937 17954 18399
intro 18400
dne 18401
gen 18402
gen 18403
gen 18404
gen 18405
mp 1800 17920 18406
intro 18407
imp 1783 18097
imp 2277 18409
all 18410
all 18411
imp 18412 89
all 18413
imp 18414 89
imp 1505 18415
all 18416
= 25 17
imp 18418 89
all 18419
imp 18420 89
spec 18416 5 3264
spec 92 5 3264
mp 18421 18422 18423
intro 18424
imp 14667 18409
all 18426
all 18427
imp 18428 89
all 18429
imp 18430 89
imp 1014 18431
imp 18416 18432
all 18433
= 2 17
imp 18435 89
all 18436
imp 18437 89
imp 1046 1751
all 18439
all 18440
imp 18441 89
all 18442
imp 18443 89
imp 18438 18444
ind 18416
= 0 285
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 283 18451
imp 18452 89
imp 9629 18453
imp 1046 18454
all 18455
all 18456
spec 18442 0 3264
= 169 17
imp 18459 89
all 18460
imp 18461 89
spec 181 5 3264
= 357 0
imp 18464 89
all 18465
imp 18466 89
imp 97 9935
imp 18467 18468
spec 14564 0 14565
spec 18469 5 18470
mp 1046 18471 3264
spec 97 5 3264
mp 18438 18472 18473
mp 18462 18463 18474
intro 18475
dne 18476
intro 18477
intro 18478
gen 18479
gen 18480
mp 18457 18458 18481
intro 18482
intro 18483
mp 18445 18446 18484
mp 1505 3264 3264
= 169 226
imp 18487 89
all 18488
imp 18489 89
imp 2810 1709
imp 18490 18491
all 18492
all 18493
imp 18494 89
all 18495
imp 18496 89
imp 9959 89
all 18498
imp 1783 89
all 18500
imp 18501 89
= 376 285
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
imp 283 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
all 18512
spec 1545 225 3264
spec 18513 127 18514
spec 18502 5 18515
imp 10028 18175
imp 2866 18517
all 18518
all 18519
imp 18520 89
all 18521
imp 18522 89
= 5 16115
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
imp 16113 18528
imp 18529 89
imp 18292 18175
imp 1768 18531
all 18532
all 18533
imp 18534 89
imp 18530 18535
imp 18536 89
imp 18537 89
all 18538
imp 17981 2391
imp 439 18540
all 18541
= 5 16171
imp 18543 89
all 18544
imp 18545 89
imp 18546 89
imp 16169 18547
imp 18548 89
= 682 2803
imp 18550 89
all 18551
imp 18552 89
imp 18553 89
imp 2801 18554
imp 18555 89
= 112 2803
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
imp 2801 18561
imp 18562 89
imp 18556 18563
imp 4724 18564
all 18565
all 18566
imp 18567 89
imp 18549 18568
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
imp 17981 18573
imp 18542 18574
imp 879 18575
imp 1505 1927
imp 439 18577
all 18578
= 5 10552
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 10551 18584
imp 18585 89
= 699 10021
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 10019 18591
imp 18592 89
= 112 10021
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 10019 18598
imp 18599 89
imp 18593 18600
imp 1687 18601
all 18602
all 18603
imp 18604 89
imp 18586 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 18113 18610
imp 18579 18611
imp 8559 18612
all 18613
= 472 1695
imp 18615 89
all 18616
imp 18617 89
imp 18618 89
imp 1693 18619
imp 18620 89
imp 18621 1709
imp 1687 18622
all 18623
all 18624
imp 18625 89
imp 1683 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 1505 18631
imp 1676 18632
imp 1673 18633
all 18634
all 18635
spec 1725 5 3264
spec 18636 112 18637
spec 18614 17 18638
spec 18576 1 18639
mp 428 18640 3264
= 8 699
imp 18642 89
all 18643
imp 18644 89
imp 18645 2391
imp 439 18646
spec 18647 1 3264
mp 439 18648 3264
= 128 682
imp 18650 89
all 18651
imp 18652 89
= 25 225
imp 18654 89
all 18655
imp 18656 89
imp 17977 108
imp 18657 18658
spec 125 1 3264
spec 124 112 18660
spec 18659 225 18661
mp 1568 18662 3264
mp 18653 18663 3264
mp 18113 18649 18664
intro 18665
intro 18666
gen 18667
mp 1575 18641 18668
= 4612 127
imp 18670 89
all 18671
imp 18672 89
imp 18009 108
imp 10168 18674
spec 124 682 18660
spec 18675 112 18676
imp 16309 16439
= 8 376
imp 18679 89
all 18680
imp 18681 89
imp 2810 18682
all 18683
= 8 381
imp 18685 89
all 18686
imp 18687 89
imp 10540 18688
all 18689
all 18690
spec 1730 682 3264
spec 18691 225 18692
spec 18684 17 18693
spec 18678 1 18694
mp 9959 18695 3264
mp 18645 18677 18696
mp 18673 18697 3264
mp 1568 18669 18698
imp 10051 18563
imp 6318 18700
all 18701
all 18702
imp 18703 89
all 18704
imp 18705 89
spec 18704 1 3264
= 5 225
imp 18708 89
= 682 10678
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
imp 10677 18714
imp 18715 89
= 127 10678
imp 18717 89
all 18718
imp 18719 89
imp 18720 89
imp 10677 18721
imp 18722 89
imp 18716 18723
imp 8724 18724
= 225 10021
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
imp 10019 18730
imp 18731 89
imp 18593 18732
imp 7397 18733
all 18734
spec 18735 5 3264
spec 18725 1 18736
mp 1768 18737 3264
* 246 381
s 18739
= 7 18740
imp 18741 89
all 18742
imp 18743 89
* 1 18740
+ 18745 5
= 396 18746
imp 18747 89
all 18748
imp 18749 89
imp 18750 89
imp 18744 18751
imp 18752 89
imp 18753 18716
imp 8724 18754
imp 10075 18593
imp 7397 18756
all 18757
spec 18758 5 3264
spec 18755 1 18759
mp 1768 18760 3264
mp 10028 18761 3264
mp 18292 18738 18762
intro 18763
= 25 682
imp 18765 89
all 18766
imp 18767 89
spec 10172 225 10173
spec 10179 225 10180
mp 2866 18770 3264
mp 18768 18769 18771
mp 18709 18772 3264
mp 1768 18764 18773
mp 18175 3264 18774
intro 18775
* 6 472
s 18777
= 169 18778
imp 18779 89
all 18780
imp 18781 89
* 1 18778
+ 18783 17
= 127 18784
imp 18785 89
all 18786
imp 18787 89
imp 18788 89
imp 18782 18789
imp 18790 89
subst 1174 5 225 3264 3619
* 683 376
s 18793
= 7 18794
imp 18795 89
all 18796
imp 18797 89
* 1 18794
+ 18799 5
= 381 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
imp 18798 18805
imp 18806 89
* 2668 472
s 18808
= 7 18809
imp 18810 89
all 18811
imp 18812 89
* 1 18809
+ 18814 5
= 127 18815
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
imp 18813 18820
imp 18821 89
= 224 18794
imp 18823 89
all 18824
imp 18825 89
+ 18799 127
= 381 18827
imp 18828 89
all 18829
imp 18830 89
imp 18831 89
imp 18826 18832
imp 18833 89
* 2668 381
s 18835
= 880 18836
imp 18837 89
all 18838
imp 18839 89
* 1 18836
+ 18841 225
= 396 18842
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
imp 18840 18847
imp 18848 89
= 7 18836
imp 18850 89
all 18851
imp 18852 89
+ 18841 5
= 396 18854
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
imp 18853 18859
imp 18860 89
imp 18861 5929
imp 18849 18862
* 3935 396
s 18864
= 169 18865
imp 18866 89
all 18867
imp 18868 89
* 1 18865
+ 18870 17
= 399 18871
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18869 18876
imp 18877 89
= 7 18865
imp 18879 89
all 18880
imp 18881 89
+ 18870 5
= 399 18883
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
imp 18882 18888
imp 18889 89
imp 18890 104
imp 18878 18891
all 18892
* 246 399
s 18894
= 169 18895
imp 18896 89
all 18897
imp 18898 89
* 1 18895
+ 18900 17
= 582 18901
imp 18902 89
all 18903
imp 18904 89
imp 18905 89
imp 18899 18906
imp 18907 89
= 7 18895
imp 18909 89
all 18910
imp 18911 89
+ 18900 5
= 582 18913
imp 18914 89
all 18915
imp 18916 89
imp 18917 89
imp 18912 18918
imp 18919 89
imp 18920 104
imp 18908 18921
all 18922
all 18923
= 719 314
imp 18925 89
all 18926
imp 18927 89
imp 18928 89
imp 312 18929
imp 18930 89
= 719 326
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
imp 325 18936
imp 18937 89
imp 18938 104
imp 18931 18939
all 18940
all 18941
all 18942
spec 339 376 3264
spec 18943 472 18944
spec 18924 225 18945
spec 18893 112 18946
spec 18863 1 18947
mp 18834 18948 3264
mp 18807 18949 3264
subst 18822 112 1 18950 3264
intro 18951
* 6 381
s 18953
= 169 18954
imp 18955 89
all 18956
imp 18957 89
* 1 18954
+ 18959 17
= 396 18960
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 18958 18965
imp 18966 89
subst 1928 225 5 18792 12507
subst 18967 5 225 18968 3264
mp 18807 18952 18969
subst 18791 225 5 18792 18970
mp 18175 3264 18971
intro 18972
mp 18709 18776 18973
intro 18974
dne 18975
intro 18976
intro 18977
gen 18978
gen 18979
mp 18520 18707 18980
intro 18981
intro 18982
mp 18534 3264 3264
intro 18984
intro 18985
mp 18536 3264 18986
intro 18987
dne 18988
mp 18534 18983 18989
intro 18990
mp 18530 3264 3264
intro 18992
intro 18993
mp 18536 3264 18994
intro 18995
dne 18996
mp 18530 18991 18997
intro 18998
mp 18537 18999 3264
mp 18706 3264 19000
intro 19001
gen 19002
mp 18539 18699 19003
intro 19004
dne 19005
mp 18523 3264 19006
intro 19007
gen 19008
mp 18499 18516 19009
intro 19010
dne 19011
mp 18497 3264 19012
intro 19013
gen 19014
mp 18414 18486 19015
intro 19016
dne 19017
intro 19018
= 25 168
imp 19020 89
all 19021
imp 19022 89
imp 186 108
imp 19023 19024
spec 124 193 18660
spec 19025 17 19026
spec 102 1 3264
mp 102 19027 19028
mp 1014 19029 3264
mp 1505 19019 19030
intro 19031
intro 19032
gen 19033
mp 18434 18485 19034
mp 18417 18425 19035
intro 19036
intro 19037
intro 19038
gen 19039
gen 19040
gen 19041
gen 19042
mp 1764 18408 19043
intro 19044
mp 289 3264 3264
intro 19046
intro 19047
mp 291 3264 19048
intro 19049
dne 19050
+ 5 284
= 19052 127
spec 18655 284 3264
* 5 308
+ 17 19055
= 19056 1
subst 2392 127 285 3264 12511
= 25 42
spec 15 5 3264
spec 19059 284 19060
subst 19057 285 127 19058 19061
mp 19053 19054 19062
intro 19063
mp 18657 3264 19064
intro 19065
gen 19066
mp 288 19051 19067
intro 19068
dne 19069
intro 19070
gen 19071
gen 19072
gen 19073
gen 19074
mp 1731 19045 19075
intro 19076
* 6 225
s 19078
* 19079 1
* 16109 17
s 19081
= 19080 19082
imp 19083 89
all 19084
imp 19085 89
imp 2284 19086
all 19087
imp 19088 89
all 19089
imp 204 1572
imp 439 19091
all 19092
* 6 682
s 19094
* 19095 1
* 9946 17
s 19097
= 19096 19098
imp 19099 89
all 19100
imp 19101 89
imp 1014 19102
all 19103
imp 19104 89
all 19105
imp 19106 89
imp 19093 19107
imp 428 19108
spec 1635 17 3264
spec 19109 5 19110
mp 1673 19111 3264
mp 1676 19112 3264
= 5 16258
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 16257 19118
imp 19119 89
imp 1783 18175
imp 1768 19121
all 19122
all 19123
imp 19124 89
imp 19120 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
* 308 5
s 19131
* 307 225
+ 19133 17
* 19132 19134
+ 225 19135
= 19136 314
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 312 19141
imp 19142 89
* 16165 112
s 19144
* 16164 699
+ 19146 127
* 19145 19147
+ 699 19148
= 19149 1695
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
imp 1693 19154
imp 19155 89
imp 1702 19156
imp 1687 19157
all 19158
all 19159
imp 19160 89
imp 19143 19161
imp 19162 89
s 293
* 278 127
+ 19165 5
* 19164 19166
+ 127 19167
spec 19128 19168 3264
= 25 307
imp 19170 89
all 19171
imp 19172 89
imp 121 10178
spec 175 5 3264
spec 19174 278 19175
= 128 307
imp 19177 89
all 19178
imp 19179 89
= 25 127
imp 19181 89
all 19182
imp 19183 89
= 113 225
imp 19185 89
all 19186
imp 19187 89
imp 17977 121
imp 19188 19189
= 128 17
imp 19191 89
all 19192
imp 19193 89
imp 108 1735
imp 19194 19195
all 19196
spec 125 5 3264
spec 19197 112 19198
spec 19190 278 19199
mp 19184 19200 3264
+ 9834 1
= 19202 307
imp 19203 89
all 19204
imp 19205 89
= 128 9834
imp 19207 89
all 19208
imp 19209 89
* 51 225
= 4587 19211
imp 19212 89
all 19213
imp 19214 89
+ 19211 1
= 19216 5
imp 19217 89
all 19218
imp 19219 89
imp 19220 17977
imp 19215 19221
= 4596 17
imp 19223 89
all 19224
imp 19225 89
imp 108 4609
imp 19226 19227
all 19228
spec 125 112 3264
spec 19229 6427 19230
spec 19222 278 19231
= 112 6427
imp 5929 17977
spec 110 112 3264
spec 19234 6427 19235
= 1 9834
spec 56 112 3264
refl 6427
law 19239
subst 19237 6427 112 19238 19240
mp 19233 19236 19241
mp 19210 19232 19242
= 128 127
imp 19244 89
all 19245
imp 19246 89
= 341 246
imp 19248 89
all 19249
imp 19250 89
= 341 223
imp 19252 89
all 19253
imp 19254 89
= 19216 231
imp 19256 89
all 19257
imp 19258 89
imp 17977 19259
imp 19255 19260
= 341 226
imp 19262 89
all 19263
imp 19264 89
+ 6425 1
= 19266 1801
imp 19267 89
all 19268
imp 19269 89
imp 108 19270
imp 19265 19271
all 19272
= 19266 148
imp 19274 89
all 19275
imp 19276 89
imp 108 19277
imp 1673 19278
all 19279
all 19280
spec 157 51 3264
spec 19281 168 19282
spec 19273 112 19283
spec 19261 112 19284
spec 1470 17 3264
mp 19251 19285 19286
spec 92 112 3264
mp 19247 19287 19288
mp 19206 19243 19289
mp 19180 19201 19290
mp 19173 19176 19291
mp 312 3264 19292
* 1 19166
+ 19294 127
* 19295 279
+ 19296 5
= 19168 19297
spec 19138 19295 3264
s 1650
* 19300 19134
+ 225 19301
* 1 19134
+ 19303 225
* 19304 308
+ 19305 17
= 19302 19306
* 16109 1
s 19308
* 16108 682
+ 19310 5
* 19309 19311
+ 682 19312
* 1 19311
+ 19314 682
* 19315 16109
+ 19316 5
= 19313 19317
all 19318
* 16165 1
s 19320
* 16164 17
+ 19322 5
* 19321 19323
+ 17 19324
* 1 19323
+ 19326 17
* 19327 16165
+ 19328 5
= 19325 19329
all 19330
all 19331
spec 1648 278 3264
spec 19332 127 19333
spec 19319 5 19334
spec 19307 1 19335
mp 19298 19299 19336
intro 19337
mp 19140 19293 19338
intro 19339
mp 19143 3264 19340
* 1689 1
= 19342 19148
imp 19343 89
all 19344
imp 19345 89
* 10515 1
= 19347 5
imp 19348 89
all 19349
imp 19350 89
= 16496 10552
imp 19352 89
all 19353
imp 19354 89
imp 19355 89
imp 10551 19356
imp 19357 89
imp 19351 19358
imp 10559 19359
+ 19310 112
* 19082 19361
= 169 10561
imp 19363 89
all 19364
imp 19365 89
+ 10566 17
= 376 19367
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 19366 19372
imp 19373 89
* 10561 1
= 19375 5
imp 19376 89
all 19377
imp 19378 89
+ 376 5
= 19380 19367
imp 19381 89
all 19382
imp 19383 89
imp 19384 89
imp 19366 19385
imp 19386 89
imp 19379 19387
imp 19374 19388
all 19389
= 169 18300
imp 19391 89
all 19392
imp 19393 89
+ 18305 17
= 381 19395
imp 19396 89
all 19397
imp 19398 89
imp 19399 89
imp 19394 19400
imp 19401 89
* 18300 1
= 19403 5
imp 19404 89
all 19405
imp 19406 89
+ 381 5
= 19408 19395
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
imp 19394 19413
imp 19414 89
imp 19407 19415
imp 19402 19416
all 19417
all 19418
= 396 314
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
imp 312 19424
imp 19425 89
+ 396 5
= 19427 314
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
imp 312 19432
imp 19433 89
imp 1654 19434
imp 19426 19435
all 19436
all 19437
all 19438
spec 1668 682 3264
spec 19439 225 19440
spec 19419 5 19441
spec 19390 1 19442
spec 19360 19362 19443
mp 1702 19444 3264
= 19342 19145
imp 19446 89
all 19447
imp 19448 89
* 683 699
s 19450
* 19451 127
s 19452
= 19347 19453
imp 19454 89
all 19455
imp 19456 89
* 19453 5
= 19347 19458
imp 19459 89
all 19460
imp 19461 89
imp 19457 19462
= 19375 17
imp 19464 89
all 19465
imp 19466 89
= 19375 69
imp 19468 89
all 19469
imp 19470 89
imp 19467 19471
all 19472
spec 1490 19079 3264
spec 19473 19082 19474
spec 19463 19361 19475
* 6 699
s 19477
* 19478 1
= 19479 19453
imp 19480 89
all 19481
imp 19482 89
imp 923 19483
spec 19484 5 3264
mp 1687 19485 3264
mp 19449 19476 19486
mp 19346 19445 19487
intro 19488
intro 19489
gen 19490
gen 19491
mp 19160 19341 19492
intro 19493
mp 19163 19169 19494
intro 19495
mp 19130 3264 19496
intro 19497
gen 19498
mp 19090 19113 19499
intro 19500
dne 19501
intro 19502
intro 19503
intro 19504
gen 19505
gen 19506
gen 19507
gen 19508
mp 1726 19077 19509
intro 19510
mp 312 3264 3264
intro 19512
intro 19513
mp 320 3264 19514
intro 19515
dne 19516
mp 312 3264 19517
mp 318 3264 3264
intro 19519
intro 19520
mp 320 3264 19521
intro 19522
dne 19523
+ 682 17
= 19525 16258
imp 19526 89
all 19527
imp 19528 89
= 19308 17
imp 19530 89
all 19531
+ 699 112
+ 16170 127
= 19533 19534
imp 19535 89
all 19536
imp 19537 89
* 8 16109
+ 19539 112
= 19525 19540
spec 19536 8 3264
* 18 16165
+ 19543 127
= 6481 19544
* 5 16109
+ 19546 112
refl 682
law 19548
subst 842 682 19547 3264 19549
* 17 16165
+ 19551 127
+ 19552 1
= 19553 19544
* 16165 5
= 1 19555
refl 19308
law 19557
subst 19556 19308 17 3264 19558
subst 966 17 19308 19559 5778
+ 19552 19555
= 19561 1
* 127 225
* 1 19563
* 5 19563
+ 1138 112
+ 19565 19566
+ 5 19567
+ 8180 19568
+ 19564 19569
+ 1 19570
= 1 19544
= 19544 1
+ 19565 1138
+ 5 19574
+ 8180 19575
+ 19564 19576
+ 1 19577
+ 19578 112
* 225 682
* 5 19580
* 17 19580
+ 19582 8302
+ 17 19583
+ 8182 19584
+ 19581 19585
+ 5 19586
+ 19587 127
= 19588 1
+ 19577 112
+ 1 19590
+ 19586 127
+ 5 19592
= 19593 8
= 19592 1
+ 19576 112
+ 19564 19596
+ 19585 127
+ 19581 19598
+ 19581 1
= 19599 19600
= 19598 1
+ 19575 112
+ 8180 19603
+ 19584 127
+ 8182 19605
+ 8182 1
= 19606 19607
= 19605 1
+ 19574 112
+ 5 19610
+ 19583 127
+ 17 19612
= 19613 25
+ 19583 1
+ 8302 1
+ 19582 19616
= 19615 19617
* 682 699
* 112 19619
+ 19620 5
+ 19621 1
+ 19620 8
= 19622 19623
all 19624
spec 23 19565 3264
spec 19625 1138 19626
spec 19618 112 19627
refl 19611
law 19629
subst 19614 19610 19567 19628 19630
+ 19584 1
+ 17 19615
= 19632 19633
+ 112 8
= 159 19635
all 19636
spec 23 5 3264
spec 19637 19574 19638
spec 19634 112 19639
subst 19609 19611 19568 19631 19640
refl 19604
law 19642
subst 19608 19603 19568 19641 19643
+ 19585 1
+ 8182 19632
= 19645 19646
+ 8264 1
+ 8263 8
= 19648 19649
all 19650
spec 23 8180 3264
spec 19651 19575 19652
spec 19647 112 19653
subst 19602 19604 19569 19644 19654
refl 19597
law 19656
subst 19601 19596 19569 19655 19657
+ 19586 1
+ 19581 19645
= 19659 19660
* 17 19619
+ 19662 5
+ 19663 1
+ 19662 8
= 19664 19665
all 19666
spec 23 19564 3264
spec 19667 19576 19668
spec 19661 112 19669
subst 19595 19597 19570 19658 19670
refl 19591
law 19672
subst 19594 19590 19570 19671 19673
+ 19587 1
+ 5 19659
= 19675 19676
spec 23 1 3264
spec 22 19577 19678
spec 19677 112 19679
subst 19589 19591 19571 19674 19680
= 19544 8277
= 19543 1
+ 19563 225
+ 51 19684
* 13 19685
+ 5 17
+ 19580 682
+ 51 19688
* 19687 19689
= 19690 1
+ 19564 8180
+ 1 19692
+ 19693 19575
+ 19581 8182
+ 5 19695
+ 19696 19584
= 19697 1
+ 19692 19575
+ 1 19699
+ 19695 19584
+ 5 19701
= 19702 8
+ 19695 1
+ 19581 19607
= 19704 19705
spec 19667 8180 19668
spec 19706 19575 19707
refl 19700
law 19709
subst 19703 19699 19577 19708 19710
+ 19696 1
+ 5 19704
= 19712 19713
spec 22 19692 19678
spec 19714 19575 19715
subst 19698 19700 19578 19711 19716
* 1 19685
* 5 19685
+ 19718 19719
* 5 19689
* 17 19689
+ 19721 19722
= 19723 1
+ 19693 19719
+ 19696 19722
= 19726 19712
= 19722 1
* 5 51
* 5 19684
+ 19729 19730
* 17 51
* 17 19688
+ 19732 19733
= 19734 1
+ 5 19730
+ 17 19733
= 19737 25
+ 19580 1
* 17 19739
+ 19582 70
= 19740 19741
* 112 8
+ 148 1345
= 19743 19744
all 19745
spec 74 5 3264
spec 19746 19563 19747
spec 19742 225 19748
refl 19736
law 19750
subst 19738 19730 19574 19749 19751
+ 1 19733
= 19734 19753
spec 53 5 3264
refl 19731
law 19756
subst 19754 19729 5 19755 19757
subst 19735 19736 19575 19752 19758
* 17 341
+ 19732 70
= 19760 19761
spec 19746 51 19747
spec 19762 19684 19763
subst 19728 19731 19575 19759 19764
refl 19725
law 19766
subst 19727 19719 19575 19765 19767
+ 1 19722
= 19723 19769
= 19721 1
* 1 19684
+ 52 19772
* 5 19688
+ 19729 19774
= 19775 1
+ 1 19772
+ 5 19774
= 19778 8
* 5 19739
+ 19581 59
= 19780 19781
spec 74 1 3264
spec 73 19563 19783
spec 19782 225 19784
refl 19777
law 19786
subst 19779 19772 19692 19785 19787
+ 1 19774
= 19775 19789
spec 53 1 3264
refl 19773
law 19792
subst 19790 52 1 19791 19793
subst 19776 19777 19693 19788 19794
* 5 341
+ 19729 59
= 19796 19797
spec 73 51 19783
spec 19798 19684 19799
subst 19771 19773 19693 19795 19800
refl 19720
law 19802
subst 19770 19718 19693 19801 19803
subst 19724 19725 19694 19768 19804
* 19687 1
+ 59 70
= 19806 19807
spec 80 1 3264
spec 79 5 19809
spec 19808 19685 19810
subst 19691 19720 19694 19805 19811
subst 19691 19694 19578 19717 19812
* 13 16109
* 19687 16165
= 19815 19806
= 16165 1
+ 19684 51
+ 19688 51
= 19819 1
+ 51 225
+ 19563 19821
+ 19580 341
+ 51 19739
= 19823 19824
+ 19619 8
+ 19619 1
+ 5 19827
= 19826 19828
all 19829
spec 34 19563 3264
spec 19830 51 19831
spec 19825 225 19832
+ 225 51
+ 19563 19834
+ 682 51
+ 19580 19836
= 19837 19739
spec 9294 51 9295
refl 19835
law 19840
subst 19838 19834 19821 19839 19841
+ 19688 1
+ 19580 4596
= 19843 19844
+ 19619 5
+ 19846 1
= 19847 19826
all 19848
spec 23 19563 3264
spec 19849 225 19850
spec 19845 51 19851
subst 19820 19835 19822 19842 19852
subst 19820 19822 19685 19833 19853
s 19684
= 1 19819
+ 19684 0
s 19857
+ 19688 0
s 19859
= 19860 193
add0 19684
law 19862
refl 19858
law 19864
subst 19861 19857 19684 19863 19865
addS 19684 0
law 19867
subst 19820 19858 19855 19866 19868
refl 19818
law 19870
subst 19856 19818 19855 19869 19871
= 16165 193
= 16164 1
+ 51 127
* 19875 225
* 19821 682
= 19877 1
+ 225 19563
spec 9294 19563 9295
+ 19211 19563
* 51 682
+ 19882 19580
+ 1 19580
= 19883 19884
spec 56 225 3264
refl 19881
law 19887
subst 19885 19211 225 19886 19888
* 19821 1
+ 55 975
= 19890 19891
spec 6470 127 6471
spec 19892 225 19893
subst 19878 19881 19879 19889 19894
subst 19878 19879 19684 19880 19895
= 16164 8173
= 226 1
+ 127 51
spec 8362 51 8363
= 1 19834
= 19834 1
+ 127 0
s 19903
+ 225 0
s 19905
= 19906 193
add0 127
law 19908
refl 19904
law 19910
subst 19907 19903 127 19909 19911
addS 127 0
law 19913
subst 19902 19904 223 19912 19914
refl 19899
law 19916
subst 19901 19899 223 19915 19917
subst 19898 19899 19875 19900 19918
refl 16108
law 19920
subst 19897 223 19875 19919 19921
subst 19874 19876 19684 19896 19922
refl 16109
law 19924
subst 19873 16108 19684 19923 19925
subst 19817 19855 19818 19872 19926
subst 19817 19818 19685 19854 19927
refl 19814
law 19929
subst 19816 16109 19685 19928 19930
= 19543 16170
spec 19059 1 19060
refl 19539
law 19934
subst 19932 8 13 19933 19935
subst 19683 19814 19686 19931 19936
subst 19683 19686 19578 19813 19937
refl 19540
law 19939
subst 19682 19539 19578 19938 19940
subst 19573 19579 19571 19681 19941
subst 19572 19540 19571 19942 19940
+ 19568 19693
+ 8302 127
+ 19582 19945
+ 17 19946
+ 19947 19696
= 19948 1
+ 8180 19567
+ 19564 19950
+ 1 19951
+ 5 19952
+ 8182 19946
+ 19581 19954
+ 5 19955
+ 17 19956
= 19957 1
+ 5 19951
+ 1 19959
+ 17 19955
+ 5 19961
= 19962 8
= 19961 1
+ 5 19950
+ 19564 19965
+ 17 19954
+ 19581 19967
= 19968 19600
+ 17 19607
+ 8182 25
= 19970 19971
+ 5 113
= 19635 19973
all 19974
spec 34 5 3264
spec 19975 8180 19976
spec 19972 19567 19977
refl 19966
law 19979
subst 19969 19965 19569 19978 19980
+ 17 19600
+ 19581 25
= 19982 19983
spec 19975 19564 19976
spec 19984 19950 19985
subst 19964 19966 19570 19981 19986
refl 19960
law 19988
subst 19963 19959 19570 19987 19989
spec 19975 1 19976
spec 32 19951 19991
subst 19958 19960 19571 19990 19992
+ 19567 19693
+ 5 19994
+ 19946 19696
+ 17 19996
= 19997 25
= 19996 1
+ 8180 19566
+ 19564 20000
+ 1 20001
+ 19565 20002
+ 8182 19945
+ 19581 20004
+ 5 20005
+ 19582 20006
= 20007 1
+ 19565 20001
+ 1 20009
+ 19582 20005
+ 5 20011
= 20012 8
= 20011 1
+ 19565 20000
+ 19564 20015
+ 19582 20004
+ 19581 20017
= 20018 19600
+ 19582 19607
+ 19582 1
+ 8182 20021
= 20020 20022
+ 19620 1
+ 5 20024
= 19623 20025
all 20026
spec 34 19565 3264
spec 20027 8180 20028
spec 20023 19566 20029
refl 20016
law 20031
subst 20019 20015 19950 20030 20032
+ 19582 19600
+ 19581 20021
= 20034 20035
spec 20027 19564 20028
spec 20036 20000 20037
subst 20014 20016 19951 20033 20038
refl 20010
law 20040
subst 20013 20009 19951 20039 20041
+ 19582 8
+ 5 20021
= 20043 20044
spec 20027 1 20028
spec 20045 20001 20046
subst 20008 20010 19952 20042 20047
+ 19566 19693
+ 19565 20049
+ 19945 19696
+ 19582 20051
= 20052 20021
= 20051 1
+ 19564 8234
+ 1 20055
+ 1138 20056
+ 19581 8236
+ 5 20058
+ 8302 20059
= 20060 1
+ 1138 20055
+ 1 20062
+ 8302 20058
+ 5 20064
= 20065 8
= 20064 1
+ 1138 8234
+ 19564 20068
+ 8302 8236
+ 19581 20070
= 20071 19600
+ 8302 19607
+ 8182 19616
= 20073 20074
+ 2725 8
+ 2725 1
+ 5 20077
= 20076 20078
all 20079
spec 34 1138 3264
spec 20080 8180 20081
spec 20075 112 20082
refl 20069
law 20084
subst 20072 20068 20000 20083 20085
+ 8302 19600
+ 19581 19616
= 20087 20088
spec 20080 19564 20081
spec 20089 8234 20090
subst 20067 20069 20001 20086 20091
refl 20063
law 20093
subst 20066 20062 20001 20092 20094
+ 8302 8
+ 5 19616
= 20096 20097
spec 20080 1 20081
spec 20098 20055 20099
subst 20061 20063 20002 20095 20100
+ 112 19693
+ 1138 20102
+ 127 19696
+ 8302 20104
= 20105 19616
= 20104 1
+ 112 19692
+ 1 20108
+ 127 19695
+ 5 20110
= 20111 8
= 20110 1
+ 19564 8276
+ 127 8182
+ 19581 20115
= 20116 19600
refl 20114
law 20118
subst 20117 8276 8234 8280 20119
+ 127 19600
+ 19581 128
= 20121 20122
+ 225 8
+ 5 4587
= 20124 20125
all 20126
spec 34 112 3264
spec 20127 19564 20128
spec 20123 8180 20129
subst 20113 20114 20055 20120 20130
refl 20109
law 20132
subst 20112 20108 20055 20131 20133
spec 20127 1 20128
spec 6396 19692 20135
subst 20107 20109 20056 20134 20136
refl 20103
law 20138
subst 20106 20102 20056 20137 20139
+ 19945 1
+ 8302 128
= 20141 20142
+ 8349 1
= 20144 20076
all 20145
spec 23 1138 3264
spec 20146 112 20147
spec 20143 19693 20148
subst 20054 20103 20057 20140 20149
subst 20054 20057 20002 20101 20150
refl 20050
law 20152
subst 20053 20049 20002 20151 20153
+ 19946 1
+ 19582 20141
= 20155 20156
spec 19625 19566 19626
spec 20157 19693 20158
subst 19999 20050 20003 20154 20159
subst 19999 20003 19952 20048 20160
refl 19995
law 20162
subst 19998 19994 19952 20161 20163
+ 19947 1
+ 17 20155
= 20165 20166
spec 19637 19567 19638
spec 20167 19693 20168
subst 19949 19995 19953 20164 20169
subst 19949 19953 19571 19993 20170
+ 19568 19308
+ 19947 19555
= 20173 20165
= 19555 1
* 19685 1
* 19689 5
= 20177 1
* 19684 1
+ 55 20179
* 19688 5
+ 342 20181
= 20182 1
+ 1 20179
+ 5 20181
= 20185 8
= 20181 1
* 19563 1
+ 20188 975
* 19580 5
+ 20190 2249
= 20191 1
+ 19564 975
+ 19581 2249
= 20194 19600
refl 20193
law 20196
subst 20195 975 8180 8192 20197
+ 1 2249
= 20191 20199
= 20190 1
* 127 8180
* 225 8182
= 20203 1
* 8224 225
* 1138 1
* 5 975
= 20206 20207
spec 85 127 8186
spec 20208 225 20209
* 990 225
* 973 682
= 20212 8173
spec 8316 1 8317
refl 20211
law 20215
subst 20213 990 8224 20214 20216
= 1 20212
* 973 1
* 225 59
= 20219 20220
all 8199
spec 86 127 3264
spec 20222 1 20223
spec 20221 225 20224
subst 20218 20211 20202 20225 20216
subst 20204 20211 20205 20217 20226
subst 20204 20205 19564 20210 20227
* 127 975
* 225 2249
= 20230 975
refl 20229
law 20232
subst 20231 975 8180 8192 20233
* 19580 1
* 225 2251
= 20235 20236
spec 20222 225 20223
spec 20237 1 20238
subst 20201 20229 20202 20234 20239
subst 20201 20202 19564 20228 20240
refl 20189
law 20242
subst 20200 20188 19564 20241 20243
subst 20192 20193 19692 20198 20244
* 19688 1
+ 20235 2251
= 20246 20247
* 19846 1
* 19619 1
+ 20250 59
= 20249 20251
all 20252
spec 80 19563 3264
spec 20253 225 20254
spec 20248 1 20255
subst 20187 20189 19692 20245 20256
refl 20184
law 20258
subst 20186 20179 19692 20257 20259
+ 1 20181
= 20182 20261
spec 56 1 3264
refl 20180
law 20264
subst 20262 55 1 20263 20265
subst 20183 20184 19693 20260 20266
* 19689 1
+ 55 20246
= 20268 20269
spec 6470 19684 6471
spec 20270 1 20271
subst 20178 20180 19693 20267 20272
= 19555 64
subst 20274 16109 19685 19928 19558
subst 20175 20176 19693 20273 20275
refl 20172
law 20277
subst 20174 19308 19693 20276 20278
+ 1 19555
= 19561 20280
= 19552 1
= 19552 8277
= 19551 1
= 19551 70
refl 19546
law 20286
subst 20285 16109 19685 19928 20287
subst 20284 19719 19575 19765 20288
refl 19547
law 20290
subst 20283 19546 19575 20289 20291
subst 20282 19603 19568 19641 20292
+ 19547 19308
refl 20294
law 20295
subst 20281 19547 19568 20293 20296
subst 19562 20172 19944 20279 20297
subst 19562 19944 19571 20171 20298
subst 19562 19571 19540 19943 20299
subst 19554 19308 17 19560 20300
subst 19545 19547 682 19550 20301
mp 19541 19542 20302
intro 20303
mp 19538 3264 20304
intro 20305
gen 20306
mp 19532 3264 20307
intro 20308
dne 20309
mp 19529 3264 20310
intro 20311
gen 20312
mp 317 19524 20313
intro 20314
dne 20315
mp 1659 19518 20316
intro 20317
intro 20318
intro 20319
gen 20320
gen 20321
gen 20322
gen 20323
gen 20324
mp 1669 19511 20325
intro 20326
+ 2011 17
* 1060 20328
+ 112 20329
= 20330 1
* 1 8166
* 1 2203
* 17 15203
* 1 20334
+ 17 2203
+ 5 20336
+ 20335 20337
+ 20333 20338
+ 20332 20339
+ 64 20340
* 5 20328
+ 20342 112
* 20343 223
+ 20344 17
= 1 20345
= 20345 1
+ 20335 20336
+ 20333 20348
+ 20332 20349
+ 64 20350
+ 20351 5
* 5 8297
* 5 8154
* 127 127
* 112 20355
* 5 20356
+ 112 8154
+ 20357 20358
+ 20354 20359
+ 20353 20360
+ 8384 20361
+ 20362 17
= 20363 1
+ 20350 5
+ 64 20365
+ 20361 17
+ 8384 20367
+ 8384 1
= 20368 20369
= 20367 1
+ 20349 5
+ 20332 20372
+ 20360 17
+ 20353 20374
+ 20353 1
= 20375 20376
= 20374 1
+ 20348 5
+ 20333 20379
+ 20359 17
+ 20354 20381
+ 20354 1
= 20382 20383
= 20381 1
+ 20336 5
+ 20335 20386
+ 20358 17
+ 20357 20388
+ 20357 1
= 20389 20390
= 20388 1
+ 5 2203
+ 17 20393
+ 112 25
+ 17 113
= 20395 20396
spec 6397 5 6398
spec 20397 2203 20398
+ 2203 5
+ 17 20400
+ 8154 17
+ 112 20402
= 20403 113
spec 8157 5 8158
refl 20401
law 20406
subst 20404 20400 20393 20405 20407
+ 20358 1
+ 112 8155
= 20409 20410
spec 6550 2203 6551
spec 20411 5 20412
subst 20392 20401 20394 20408 20413
subst 20392 20394 20337 20399 20414
refl 20387
law 20416
subst 20391 20386 20337 20415 20417
+ 20359 1
+ 20357 20409
= 20419 20420
* 225 225
* 127 20422
* 17 20423
+ 20424 5
+ 20425 1
+ 20424 8
= 20426 20427
all 20428
spec 23 20335 3264
spec 20429 20336 20430
spec 20421 5 20431
subst 20385 20387 20338 20418 20432
refl 20380
law 20434
subst 20384 20379 20338 20433 20435
+ 20360 1
+ 20354 20419
= 20437 20438
* 17 19563
+ 20440 5
+ 20441 1
+ 20440 8
= 20442 20443
all 20444
spec 23 20333 3264
spec 20445 20348 20446
spec 20439 5 20447
subst 20378 20380 20339 20436 20448
refl 20373
law 20450
subst 20377 20372 20339 20449 20451
+ 20361 1
+ 20353 20437
= 20453 20454
* 17 2870
+ 20456 5
+ 20457 1
+ 20456 8
= 20458 20459
all 20460
spec 23 20332 3264
spec 20461 20349 20462
spec 20455 5 20463
subst 20371 20373 20340 20452 20464
refl 20366
law 20466
subst 20370 20365 20340 20465 20467
+ 20362 1
+ 8384 20453
= 20469 20470
+ 20400 1
+ 2203 8
= 20472 20473
all 20474
spec 23 64 3264
spec 20475 20350 20476
spec 20471 5 20477
subst 20364 20366 20341 20468 20478
= 20345 42
= 20344 1
+ 20333 17
+ 64 20482
* 20483 6380
+ 20354 112
+ 8384 20485
* 20486 19875
= 20487 1
+ 64 20332
+ 20489 20349
+ 8384 20353
+ 20491 1
+ 8384 20376
= 20492 20493
spec 20475 20332 20476
spec 20494 20349 20495
* 64 6380
* 20482 6380
+ 20497 20498
* 8384 19875
* 20485 19875
+ 20500 20501
= 20502 1
+ 20489 20498
+ 20491 20501
= 20505 20492
= 20501 1
+ 20333 20335
+ 20508 20336
+ 20354 20357
+ 20510 1
+ 20354 20390
= 20511 20512
spec 20445 20335 20446
spec 20513 20336 20514
* 20333 6380
* 17 6380
+ 20516 20517
* 20354 19875
* 112 19875
+ 20519 20520
= 20521 1
+ 20508 20517
+ 20510 20520
= 20524 20511
= 20520 1
+ 19732 2203
* 112 51
+ 20528 8154
= 20529 8156
spec 53 17 3264
refl 20527
law 20532
subst 20530 19732 17 20531 20533
* 112 341
+ 20528 1345
= 20535 20536
* 127 8
+ 988 990
= 20538 20539
all 20540
spec 74 17 3264
spec 20541 51 20542
spec 20537 112 20543
subst 20526 20527 20336 20534 20544
refl 20523
law 20546
subst 20525 20517 20336 20545 20547
+ 1 20520
= 20521 20549
= 20519 1
* 20333 51
* 20333 112
+ 20552 20553
* 20354 51
* 20354 127
+ 20555 20556
= 20557 1
+ 20333 20553
+ 20354 20556
= 20560 20383
= 20556 1
* 2203 112
* 1 20563
* 8154 127
* 5 20565
= 20566 59
* 8154 1
* 112 990
= 20568 20569
* 988 1
* 127 59
= 20571 20572
all 20573
spec 86 17 3264
spec 20574 112 20575
spec 20570 112 20576
refl 20564
law 20578
subst 20567 20563 20334 20577 20579
* 20354 1
* 5 20568
= 20581 20582
spec 85 2203 8186
spec 20583 112 20584
subst 20562 20564 20335 20580 20585
refl 20559
law 20587
subst 20561 20553 20335 20586 20588
+ 1 20556
= 20557 20590
spec 53 20333 3264
refl 20554
law 20593
subst 20591 20552 20333 20592 20594
subst 20558 20559 20508 20589 20595
* 20354 341
+ 20555 20581
= 20597 20598
* 20440 8
* 20440 5
* 20440 1
+ 20601 20602
= 20600 20603
all 20604
spec 74 20333 3264
spec 20605 51 20606
spec 20599 112 20607
subst 20551 20554 20508 20596 20608
refl 20518
law 20610
subst 20550 20516 20508 20609 20611
subst 20522 20523 20509 20548 20612
* 20485 1
+ 20581 1345
= 20614 20615
* 20441 1
+ 20602 59
= 20617 20618
all 20619
spec 80 20333 3264
spec 20620 17 20621
spec 20616 6380 20622
subst 20507 20518 20509 20613 20623
subst 20507 20509 20349 20515 20624
refl 20504
law 20626
subst 20506 20498 20349 20625 20627
+ 1 20501
= 20502 20629
= 20500 1
* 64 51
* 64 112
+ 20632 20633
* 8384 51
* 8384 127
+ 20635 20636
= 20637 1
+ 64 20633
+ 8384 20636
= 20640 20369
* 8384 1
* 5 70
= 20642 20643
spec 85 5 8186
spec 20644 112 20645
refl 20639
law 20647
subst 20641 20633 20332 20646 20648
+ 1 20636
= 20637 20650
spec 53 64 3264
refl 20634
law 20653
subst 20651 20632 64 20652 20654
subst 20638 20639 20489 20649 20655
* 8384 341
+ 20635 20642
= 20657 20658
* 2203 8
* 2203 5
* 2203 1
+ 20661 20662
= 20660 20663
all 20664
spec 74 64 3264
spec 20665 51 20666
spec 20659 112 20667
subst 20631 20634 20489 20656 20668
refl 20499
law 20670
subst 20630 20497 20489 20669 20671
subst 20503 20504 20490 20628 20672
* 20486 1
+ 20642 20614
= 20674 20675
* 20400 1
+ 20662 59
= 20677 20678
all 20679
spec 80 64 3264
spec 20680 20482 20681
spec 20676 6380 20682
subst 20488 20499 20490 20673 20683
subst 20488 20490 20351 20496 20684
* 20483 246
* 20486 223
= 20687 20674
= 223 1
spec 8278 51 8279
= 1 19899
= 19899 1
= 19904 193
add0 112
law 20694
refl 6491
law 20696
subst 20693 6490 112 20695 20697
addS 112 0
law 20699
subst 20692 6491 246 20698 20700
refl 6485
law 20702
subst 20691 6485 246 20701 20703
subst 20689 6485 6380 20690 20704
refl 20686
law 20706
subst 20688 246 6380 20705 20707
* 1 223
= 20344 20709
= 20343 1
+ 64 20333
+ 20712 17
+ 8384 20354
+ 20714 1
+ 8384 20383
= 20715 20716
spec 20475 20333 20476
spec 20717 17 20718
= 20343 6481
= 20342 1
* 1 20393
* 5 25
+ 8384 59
= 20723 20724
spec 73 5 19783
spec 20725 2203 20726
= 20342 59
= 20328 1
= 20328 42
refl 1638
law 20731
subst 20730 1018 2203 8227 20732
subst 20729 20400 20393 20405 20733
refl 1641
law 20735
subst 20728 1638 20393 20734 20736
subst 20721 20722 20712 20727 20737
refl 1642
law 20739
subst 20720 1641 20712 20738 20740
subst 20711 20713 20483 20719 20741
refl 1643
law 20743
subst 20710 1642 20483 20742 20744
subst 20481 20686 20484 20708 20745
subst 20481 20484 20351 20685 20746
refl 1644
law 20748
subst 20480 1643 20351 20747 20749
subst 20347 20352 20341 20479 20750
subst 20346 1644 20341 20751 20749
+ 20335 20393
+ 20333 20753
+ 20332 20754
+ 64 20755
+ 17 20756
+ 17 8154
+ 20357 20758
+ 20354 20759
+ 20353 20760
+ 8384 20761
+ 112 20762
= 20763 1
+ 17 20755
+ 64 20765
+ 112 20761
+ 8384 20767
= 20768 20369
= 20767 1
+ 17 20754
+ 20332 20771
+ 112 20760
+ 20353 20773
= 20774 20376
= 20773 1
+ 17 20753
+ 20333 20777
+ 112 20759
+ 20354 20779
= 20780 20383
= 20779 1
+ 20335 20394
+ 112 20758
+ 20357 20784
= 20785 20390
refl 20783
law 20787
subst 20786 20394 20337 20399 20788
+ 112 20390
+ 20357 113
= 20790 20791
spec 6397 20335 6398
spec 20792 20393 20793
subst 20782 20783 20338 20789 20794
refl 20778
law 20796
subst 20781 20777 20338 20795 20797
+ 112 20383
+ 20354 113
= 20799 20800
spec 6397 20333 6398
spec 20801 20753 20802
subst 20776 20778 20339 20798 20803
refl 20772
law 20805
subst 20775 20771 20339 20804 20806
+ 112 20376
+ 20353 113
= 20808 20809
spec 6397 20332 6398
spec 20810 20754 20811
subst 20770 20772 20340 20807 20812
refl 20766
law 20814
subst 20769 20765 20340 20813 20815
+ 112 20369
+ 8384 113
= 20817 20818
spec 6397 64 6398
spec 20819 20755 20820
subst 20764 20766 20341 20816 20821
= 20330 113
= 20329 1
+ 1 6584
+ 51 20825
* 20826 20393
* 5 127
+ 5 20828
+ 51 20829
* 20830 20758
= 20831 1
+ 20332 20508
+ 64 20833
+ 20393 20834
+ 20353 20510
+ 8384 20836
+ 20758 20837
= 20838 1
+ 20335 2203
+ 20333 20840
+ 20332 20841
+ 64 20842
+ 5 20843
+ 20357 8154
+ 20354 20845
+ 20353 20846
+ 8384 20847
+ 17 20848
= 20849 1
+ 5 20842
+ 64 20851
+ 17 20847
+ 8384 20853
= 20854 20369
= 20853 1
+ 5 20841
+ 20332 20857
+ 17 20846
+ 20353 20859
= 20860 20376
= 20859 1
+ 5 20840
+ 20333 20863
+ 17 20845
+ 20354 20865
= 20866 20383
+ 17 20390
+ 20357 25
= 20868 20869
spec 19975 20335 19976
spec 20870 2203 20871
refl 20864
law 20873
subst 20867 20863 20753 20872 20874
+ 17 20383
+ 20354 25
= 20876 20877
spec 19975 20333 19976
spec 20878 20840 20879
subst 20862 20864 20754 20875 20880
refl 20858
law 20882
subst 20861 20857 20754 20881 20883
+ 17 20376
+ 20353 25
= 20885 20886
spec 19975 20332 19976
spec 20887 20841 20888
subst 20856 20858 20755 20884 20889
refl 20852
law 20891
subst 20855 20851 20755 20890 20892
+ 17 20369
+ 8384 25
= 20894 20895
spec 19975 64 19976
spec 20896 20842 20897
subst 20850 20852 20756 20893 20898
+ 2203 20834
+ 5 20900
+ 8154 20837
+ 17 20902
= 20903 25
= 20902 1
+ 2203 20833
+ 64 20906
+ 8154 20836
+ 8384 20908
= 20909 20369
= 20908 1
+ 2203 20508
+ 20332 20912
+ 8154 20510
+ 20353 20914
= 20915 20376
= 20914 1
+ 2203 20335
+ 20333 20918
+ 8154 20357
+ 20354 20920
= 20921 20383
spec 8157 20335 8158
refl 20919
law 20924
subst 20922 20918 20840 20923 20925
+ 8154 20383
+ 20354 8155
= 20927 20928
+ 19563 8
+ 19563 1
+ 5 20931
= 20930 20932
all 20933
spec 34 2203 3264
spec 20934 20333 20935
spec 20929 20335 20936
subst 20917 20919 20841 20926 20937
refl 20913
law 20939
subst 20916 20912 20841 20938 20940
+ 8154 20376
+ 20353 8155
= 20942 20943
spec 20934 20332 20935
spec 20944 20508 20945
subst 20911 20913 20842 20941 20946
refl 20907
law 20948
subst 20910 20906 20842 20947 20949
+ 8154 20369
+ 8384 8155
= 20951 20952
spec 20934 64 20935
spec 20953 20833 20954
subst 20905 20907 20843 20950 20955
refl 20901
law 20957
subst 20904 20900 20843 20956 20958
+ 20758 1
+ 17 8155
= 20960 20961
spec 19637 2203 19638
spec 20962 20834 20963
subst 20839 20901 20844 20959 20964
subst 20839 20844 20756 20899 20965
* 51 20393
* 20825 20393
+ 20967 20968
* 51 20758
* 20829 20758
+ 20970 20971
= 20972 1
+ 20393 20968
+ 20758 20971
= 20975 20960
= 20971 1
+ 20332 20335
+ 20712 20978
+ 20353 20357
+ 20714 20980
= 20981 1
+ 20333 20978
+ 64 20983
+ 20354 20980
+ 8384 20985
= 20986 20369
+ 20354 20376
+ 20353 20383
= 20988 20989
+ 20440 1
+ 5 20991
= 20443 20992
all 20993
spec 34 20333 3264
spec 20994 20332 20995
spec 20990 20335 20996
refl 20984
law 20998
subst 20987 20983 20833 20997 20999
spec 20717 20978 20718
subst 20982 20984 20834 21000 21001
* 6584 20393
+ 20722 21003
* 5 20758
* 20828 20758
+ 21005 21006
= 21007 1
+ 20712 21003
+ 20714 21006
= 21010 20715
= 21006 1
* 6584 5
* 6584 2203
+ 21013 21014
* 20828 17
* 20828 8154
+ 21016 21017
= 21018 1
+ 20332 21014
+ 20353 21017
= 21021 20376
= 21017 1
* 112 2203
* 1 21024
* 127 8154
* 5 21026
= 21027 59
= 21026 1
* 1018 112
* 2011 127
= 21031 8224
refl 21030
law 21033
subst 21032 1018 2203 8227 21034
= 1 21031
* 2011 1
* 127 1345
= 21037 21038
all 20221
spec 86 112 3264
spec 21040 17 21041
spec 21039 112 21042
subst 21036 21030 21024 21043 21034
subst 21029 21030 20563 21035 21044
subst 21029 20563 20334 20577 21045
refl 21025
law 21047
subst 21028 21024 20334 21046 21048
* 20828 1
* 5 990
= 21050 21051
spec 85 112 8186
spec 21052 2203 21053
subst 21023 21025 20335 21049 21054
refl 21020
law 21056
subst 21022 21014 20335 21055 21057
+ 1 21017
= 21018 21059
= 21016 1
* 1 148
* 5 146
= 21063 59
spec 8225 5 8226
refl 21062
law 21066
subst 21064 148 8166 21065 21067
spec 21052 5 21053
subst 21061 21062 20332 21068 21069
refl 21015
law 21071
subst 21060 21013 20332 21070 21072
subst 21019 21020 20978 21058 21073
* 20828 25
+ 21016 21050
= 21075 21076
* 8146 8
* 8146 5
* 8146 1
+ 21079 21080
= 21078 21081
all 21082
spec 74 6584 3264
spec 21083 5 21084
spec 21077 2203 21085
subst 21012 21015 20978 21074 21086
refl 21009
law 21088
subst 21011 21003 20978 21087 21089
+ 1 21006
= 21007 21091
refl 21004
law 21093
subst 21092 20722 20712 20727 21094
subst 21008 21009 20979 21090 21095
* 20829 1
+ 59 21050
= 21097 21098
spec 79 6584 19809
spec 21099 20393 21100
subst 20977 21004 20979 21096 21101
subst 20977 20979 20834 21002 21102
refl 20974
law 21104
subst 20976 20968 20834 21103 21105
+ 1 20971
= 20972 21107
= 20970 1
* 51 2203
+ 342 21110
* 51 8154
+ 6425 21112
= 21113 1
+ 5 21110
+ 17 21112
= 21116 25
spec 56 2203 3264
refl 21115
law 21119
subst 21117 21110 2203 21118 21120
+ 1 21112
= 21113 21122
spec 56 5 3264
refl 21111
law 21125
subst 21123 342 5 21124 21126
subst 21114 21115 20393 21121 21127
* 51 25
+ 6425 55
= 21129 21130
spec 6450 5 6451
spec 21131 2203 21132
subst 21109 21111 20393 21128 21133
refl 20969
law 21135
subst 21108 20967 20393 21134 21136
subst 20973 20974 20835 21106 21137
* 20830 1
+ 55 21097
= 21139 21140
spec 6470 20825 6471
spec 21141 20393 21142
subst 20832 20969 20835 21138 21143
subst 20832 20835 20756 20966 21144
* 20826 1638
* 20830 20328
= 21147 21139
refl 21146
law 21149
subst 21148 1638 20393 20734 21150
* 1 20328
= 20329 21152
= 1060 1
+ 20825 51
+ 20829 51
= 21156 1
+ 51 6584
+ 1 21158
+ 5 341
= 21160 6408
spec 34 1 3264
spec 33 51 21162
spec 21161 6584 21163
+ 6584 51
+ 1 21165
+ 20828 51
+ 5 21167
= 21168 8
+ 20828 1
+ 1 20828
= 21170 21171
spec 15 6584 3264
spec 21172 51 21173
refl 21166
law 21175
subst 21169 21165 21158 21174 21176
+ 20829 1
+ 5 21170
= 21178 21179
spec 22 6584 19678
spec 21180 51 21181
subst 21157 21166 21159 21177 21182
subst 21157 21159 20826 21164 21183
s 20825
= 1 21156
+ 20825 0
s 21187
+ 20829 0
s 21189
= 21190 193
add0 20825
law 21192
refl 21188
law 21194
subst 21191 21187 20825 21193 21195
addS 20825 0
law 21197
subst 21157 21188 21185 21196 21198
refl 21155
law 21200
subst 21186 21155 21185 21199 21201
= 1060 193
= 231 1
* 6380 1
* 19875 5
= 21206 1
+ 55 1345
+ 342 988
= 21209 1
+ 1 1345
+ 5 988
= 21212 8
spec 8225 1 8226
refl 21211
law 21215
subst 21213 1345 6584 21214 21216
+ 1 988
= 21209 21218
refl 21208
law 21220
subst 21219 55 1 20263 21221
subst 21210 21211 20825 21217 21222
* 19875 1
+ 55 990
= 21224 21225
spec 6470 112 6471
spec 21226 1 21227
subst 21207 21208 20825 21223 21228
= 231 64
refl 251
law 21231
subst 21230 246 6380 20705 21232
subst 21204 21205 20825 21229 21233
refl 1637
law 21235
subst 21203 251 20825 21234 21236
subst 21154 21185 21155 21202 21237
subst 21154 21155 20826 21184 21238
refl 1639
law 21240
subst 21153 1637 20826 21239 21241
subst 20824 21146 20827 21151 21242
subst 20824 20827 20756 21145 21243
refl 1640
law 21245
subst 20823 1639 20756 21244 21246
subst 20331 20757 20341 20822 21247
subst 20331 20341 1644 20752 21248
gen 21249
gen 21250
gen 21251
gen 21252
mp 1649 20327 21253
intro 21254
imp 1014 19086
all 21256
imp 21257 89
all 21258
imp 21259 89
imp 204 21260
all 21261
spec 21261 1 3264
spec 92 1 3264
mp 92 21263 21264
intro 21265
imp 263 19086
all 21267
imp 21268 89
all 21269
imp 21270 89
imp 219 21271
imp 21261 21272
all 21273
imp 373 1627
all 21275
imp 21276 89
all 21277
imp 21278 89
imp 97 21279
ind 21261
* 6 112
s 21282
* 21283 1
* 279 0
s 21285
= 21284 21286
imp 21287 89
all 21288
imp 21289 89
imp 373 21290
all 21291
spec 21277 0 3264
mp 21292 21293 17015
intro 21294
intro 21295
mp 21280 21281 21296
spec 19025 5 19026
mp 102 21298 19028
mp 219 21299 3264
mp 204 3264 21300
* 16165 17
s 21302
= 19096 21303
imp 21304 89
all 21305
imp 21306 89
imp 14536 21307
all 21308
imp 21309 89
all 21310
imp 21311 89
* 1584 5
= 21313 19309
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
all 21318
= 113 112
imp 21320 89
all 21321
imp 21322 89
* 1689 5
= 21324 19321
imp 21325 89
all 21326
imp 21327 89
imp 21328 89
all 21329
imp 21330 89
imp 2284 21331
imp 19247 21332
imp 18542 21333
imp 879 21334
imp 18113 1927
imp 439 21336
all 21337
* 1770 5
s 19347
= 21339 21340
imp 21341 89
all 21342
imp 21343 89
imp 21344 89
all 21345
imp 21346 89
imp 219 21347
imp 18657 21348
imp 21338 21349
imp 8559 21350
all 21351
imp 1568 841
imp 439 21353
all 21354
* 2797 5
* 10660 1
s 21357
= 21356 21358
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
all 21363
imp 21364 89
imp 219 21365
imp 1579 21366
imp 21355 21367
imp 8682 21368
all 21369
all 21370
spec 1600 112 3264
spec 21371 17 21372
spec 21352 17 21373
spec 21335 5 21374
mp 428 21375 3264
mp 1575 21376 3264
spec 92 17 3264
mp 21323 21377 21378
mp 1007 21379 3264
* 19451 17
s 21381
= 19479 21382
imp 21383 89
all 21384
imp 21385 89
imp 564 21386
all 21387
imp 21388 89
all 21389
imp 21390 89
* 18778 1
* 18809 17
s 21393
= 21392 21394
imp 21395 89
all 21396
imp 21397 89
imp 2033 21398
all 21399
imp 21400 89
all 21401
imp 21402 89
* 127 21382
+ 21404 17
* 19451 21405
s 21406
= 19479 21407
imp 21408 89
all 21409
imp 21410 89
imp 564 21411
all 21412
* 17 19309
+ 21414 1
spec 21401 21415 3264
* 2797 1
= 21417 5
imp 21418 89
all 21419
imp 21420 89
s 19555
* 19145 21422
* 112 21422
+ 21424 5
* 16165 21425
s 21426
= 1 21407
* 19451 1
s 21429
* 127 21430
+ 21431 1
* 19451 21432
s 21433
* 19453 21430
= 21434 21435
* 18809 1
s 21437
* 5 21438
+ 21439 1
* 18809 21440
s 21441
* 18809 5
s 21443
* 21444 21438
= 21442 21445
all 21446
spec 1610 16165 3264
spec 21447 112 21448
spec 21436 5 21449
refl 21427
law 21451
subst 21428 21427 21423 21450 21452
imp 2242 89
* 19453 21382
= 19479 21455
imp 21456 89
all 21457
imp 21458 89
* 18809 225
s 21460
= 21417 21461
imp 21462 89
all 21463
imp 21464 89
* 21461 5
= 21417 21466
imp 21467 89
all 21468
imp 21469 89
imp 21465 21470
= 19403 17
imp 21472 89
all 21473
imp 21474 89
= 19403 69
imp 21476 89
all 21477
imp 21478 89
imp 21475 21479
all 21480
* 193 682
s 21482
spec 1490 21483 3264
spec 21481 19145 21484
spec 21471 21422 21485
= 21392 21461
imp 21487 89
all 21488
imp 21489 89
imp 923 21490
spec 21491 1 3264
spec 209 127 14915
spec 1492 127 14917
mp 564 21494 3264
mp 17981 21493 21495
mp 21454 21496 3264
mp 1077 21492 21497
mp 19483 21486 21498
mp 21459 3264 21499
intro 21500
* 18809 112
s 21502
* 21461 21503
= 21392 21504
imp 21505 89
all 21506
imp 21507 89
subst 11125 1 127 3264 11267
* 683 472
s 21510
* 21511 1
= 21512 5
imp 21513 89
all 21514
imp 21515 89
* 21422 19145
= 1 21455
* 19453 1
* 1 19453
= 21519 21520
spec 66 19145 3264
spec 21521 21422 21522
refl 21423
law 21524
subst 21518 21423 21517 21523 21525
* 10630 1
= 21527 21382
imp 21528 89
all 21529
imp 21530 89
= 21512 21503
imp 21532 89
all 21533
imp 21534 89
* 21503 5
= 21512 21536
imp 21537 89
all 21538
imp 21539 89
imp 21535 21540
* 2668 376
s 21542
* 21543 1
= 21544 17
imp 21545 89
all 21546
imp 21547 89
= 21544 69
imp 21549 89
all 21550
imp 21551 89
imp 21548 21552
all 21553
spec 1490 10601 3264
spec 21554 21422 21555
spec 21541 19145 21556
* 10601 17
= 21558 21422
spec 21529 17 3264
mp 21559 21560 3264
intro 21561
mp 21531 21557 21562
subst 21516 21517 21423 21526 21563
subst 21508 127 1 21509 21564
mp 21459 3264 21565
intro 21566
mp 21454 21501 21567
intro 21568
dne 21569
subst 21421 21423 21427 21453 21570
intro 21571
gen 21572
mp 21413 21416 21573
intro 21574
mp 21403 3264 21575
intro 21576
gen 21577
mp 21316 3264 21578
intro 21579
dne 21580
mp 21391 3264 21581
intro 21582
gen 21583
mp 21319 21380 21584
intro 21585
dne 21586
mp 21312 3264 21587
intro 21588
gen 21589
mp 21259 21301 21590
intro 21591
dne 21592
intro 21593
intro 21594
gen 21595
mp 21274 21297 21596
mp 21262 21266 21597
intro 21598
intro 21599
gen 21600
gen 21601
mp 1636 21255 21602
intro 21603
* 17 17632
+ 21605 5
* 112 21606
s 21607
= 21608 1
* 5 395
* 1 21610
+ 8164 8384
+ 21611 21612
+ 51 21613
s 1018
* 21615 17632
= 1 21616
= 21616 1
+ 51 8384
+ 51 8164
* 21619 21620
+ 51 2203
+ 51 8166
* 21622 21623
= 21624 1
+ 21611 8384
+ 21620 21626
* 5 20334
+ 21628 2203
+ 21623 21629
= 21630 1
+ 8164 21626
+ 51 21632
+ 8166 21629
+ 51 21634
= 21635 341
+ 21628 1
+ 8166 21637
+ 8166 1
+ 21628 21639
= 21638 21640
+ 8297 8
+ 8297 1
+ 5 21643
= 21642 21644
all 21645
spec 34 8164 3264
spec 21646 21611 21647
spec 21641 8384 21648
refl 21633
law 21650
subst 21636 21632 21613 21649 21651
+ 21623 1
+ 51 21639
= 21653 21654
spec 6410 8164 6411
spec 21655 21626 21656
subst 21631 21633 21614 21652 21657
* 51 21620
* 8384 21620
+ 21659 21660
* 51 21623
* 2203 21623
+ 21662 21663
= 21664 1
+ 21620 21660
+ 21623 21663
= 21667 21653
= 21663 1
+ 8384 21611
+ 2203 1
+ 1 2203
= 21671 21672
spec 15 8384 3264
spec 21673 21611 21674
* 8384 8164
+ 20635 21676
* 2203 51
* 2203 8166
+ 21678 21679
= 21680 1
+ 8384 21676
+ 2203 21679
= 21683 21671
= 21679 1
* 1 395
* 5 21686
* 5 15203
* 17 21688
= 21689 1
* 64 395
spec 20644 395 20645
* 59 395
* 69 15203
* 1 15203
= 21694 21695
refl 21693
law 21697
subst 21696 59 64 15326 21698
= 1 21694
spec 8337 1 8338
spec 84 395 21701
subst 21700 21693 21687 21702 21698
subst 21690 21693 21691 21699 21703
subst 21690 21691 21611 21692 21704
* 17 8164
* 5 21706
* 112 8166
* 17 21708
= 21709 70
= 21708 1
* 8164 17
* 8166 1
* 5 1345
= 21713 21714
spec 85 17 8186
spec 21715 17 21716
* 70 17
* 148 112
= 21719 6584
refl 21718
law 21721
subst 21720 70 8164 8214 21722
= 1 21719
spec 20574 1 20575
spec 8336 17 21725
subst 21724 21718 21706 21726 21722
subst 21711 21718 21712 21723 21727
subst 21711 21712 21686 21717 21728
refl 21707
law 21730
subst 21710 21706 21686 21729 21731
* 17 1345
= 20662 21733
spec 8337 17 8338
spec 21734 8164 21735
subst 21685 21707 21687 21732 21736
subst 21685 21687 21611 21705 21737
refl 21682
law 21739
subst 21684 21676 21611 21738 21740
+ 1 21679
= 21680 21742
spec 53 8384 3264
refl 21677
law 21745
subst 21743 20635 8384 21744 21746
subst 21681 21682 21670 21741 21747
* 2203 341
+ 21678 20662
= 21749 21750
* 8154 8
* 8154 5
+ 21753 20568
= 21752 21754
all 21755
spec 74 8384 3264
spec 21756 51 21757
spec 21751 8164 21758
subst 21669 21677 21670 21748 21759
subst 21669 21670 21626 21675 21760
refl 21666
law 21762
subst 21668 21660 21626 21761 21763
+ 1 21663
= 21664 21765
= 21662 1
* 51 8164
+ 6424 21768
* 51 8166
+ 6424 21770
= 21771 1
+ 51 21768
+ 51 21770
= 21774 341
spec 56 8164 3264
refl 21773
law 21777
subst 21775 21768 8164 21776 21778
+ 1 21770
= 21771 21780
refl 21769
law 21782
subst 21781 6424 51 6439 21783
subst 21772 21773 21620 21779 21784
spec 6446 8164 6452
subst 21767 21769 21620 21785 21786
refl 21661
law 21788
subst 21766 21659 21620 21787 21789
subst 21665 21666 21627 21764 21790
* 21622 1
+ 55 20662
= 21792 21793
spec 6470 8384 6471
spec 21794 21620 21795
subst 21625 21661 21627 21791 21796
subst 21625 21627 21614 21658 21797
* 21619 1602
* 21622 17632
= 21800 21792
= 17632 1
+ 8164 51
+ 1 8166
= 21639 21804
spec 15 8164 3264
spec 21805 51 21806
s 8164
+ 8166 51
= 1 21809
= 21809 1
+ 8164 0
s 21812
+ 8166 0
s 21814
= 21815 193
add0 8164
law 21817
refl 21813
law 21819
subst 21816 21812 8164 21818 21820
addS 8164 0
law 21822
subst 21811 21813 21808 21821 21823
refl 21803
law 21825
subst 21810 21803 21808 21824 21826
= 17632 193
refl 1602
law 21829
subst 21828 70 8164 8214 21830
subst 21802 21808 21803 21827 21831
subst 21802 21803 21620 21807 21832
refl 21799
law 21834
subst 21801 1602 21620 21833 21835
* 1 17632
= 21616 21837
= 21615 1
+ 8384 51
spec 21673 51 21674
s 8384
+ 2203 51
= 1 21843
= 21843 1
+ 8384 0
s 21846
+ 2203 0
s 21848
= 21849 193
add0 8384
law 21851
refl 21847
law 21853
subst 21850 21846 8384 21852 21854
addS 8384 0
law 21856
subst 21845 21847 21842 21855 21857
refl 21840
law 21859
subst 21844 21840 21842 21858 21860
= 21615 193
refl 1180
law 21863
subst 21862 69 8384 8405 21864
subst 21839 21842 21840 21861 21865
subst 21839 21840 21619 21841 21866
refl 1607
law 21868
subst 21838 1180 21619 21867 21869
subst 21618 21799 21621 21836 21870
subst 21618 21621 21614 21798 21871
subst 21617 1607 21614 21872 21869
+ 21613 51
+ 8166 2203
+ 21628 21875
+ 21876 51
= 21877 1
+ 51 21612
+ 21611 21879
+ 21628 341
+ 51 21637
= 21881 21882
* 17 20356
+ 21884 8
+ 21884 1
+ 5 21886
= 21885 21887
all 21888
spec 34 21611 3264
spec 21889 51 21890
spec 21883 21612 21891
+ 21612 51
+ 21611 21893
+ 21875 51
+ 21628 21895
= 21896 21637
= 21895 1
+ 8164 21619
+ 8166 341
= 21900 21654
spec 21646 51 21647
spec 21901 8384 21902
+ 8164 21840
+ 8166 21843
= 21905 21639
refl 21904
law 21907
subst 21906 21840 21619 21841 21908
+ 21875 1
+ 8166 21671
= 21910 21911
+ 8297 5
+ 21913 1
= 21914 21642
all 21915
spec 23 8164 3264
spec 21916 8384 21917
spec 21912 51 21918
subst 21898 21904 21899 21909 21919
subst 21898 21899 21879 21903 21920
refl 21894
law 21922
subst 21897 21893 21879 21921 21923
+ 21876 1
+ 21628 21910
= 21925 21926
+ 21884 5
+ 21928 1
= 21929 21885
all 21930
spec 23 21611 3264
spec 21931 21612 21932
spec 21927 51 21933
subst 21878 21894 21880 21924 21934
subst 21878 21880 21614 21892 21935
s 21613
= 1 21877
+ 21613 0
s 21939
+ 21876 0
s 21941
= 21942 193
add0 21613
law 21944
refl 21940
law 21946
subst 21943 21939 21613 21945 21947
addS 21613 0
law 21949
subst 21878 21940 21937 21948 21950
refl 21874
law 21952
subst 21938 21874 21937 21951 21953
= 21608 193
= 21607 1
* 1 8384
+ 21957 5
+ 1 21958
* 17 21959
* 5 2203
+ 21961 17
+ 5 21962
* 112 21963
= 21964 1
* 17 21958
+ 70 21966
* 112 21962
+ 148 21968
= 21969 1
+ 8164 21966
+ 8166 21968
= 21972 21639
= 21968 1
* 17 21957
+ 21975 69
* 112 21961
+ 21977 1018
= 21978 1
+ 21611 69
+ 21628 1018
= 21981 21637
refl 21980
law 21983
subst 21982 69 8384 8405 21984
+ 1 1018
= 21978 21986
= 21977 1
* 17 8384
* 1 21989
* 5 21024
= 21991 59
= 21024 1
* 8384 17
spec 21734 17 21735
* 69 17
= 21030 6584
refl 21996
law 21998
subst 21997 69 8384 8405 21999
= 1 21030
* 1018 1
* 112 70
= 22002 22003
spec 20574 5 20575
spec 22004 17 22005
subst 22001 21996 21989 22006 21999
subst 21993 21996 21994 22000 22007
subst 21993 21994 21610 21995 22008
refl 21990
law 22010
subst 21992 21989 21610 22009 22011
* 8164 8384
spec 21715 8384 21716
* 70 8384
* 148 2203
= 22016 20333
refl 22015
law 22018
subst 22017 70 8164 8214 22019
= 1 22016
spec 8336 8384 21725
subst 22021 22015 21975 22022 22019
subst 21988 22015 22013 22020 22023
subst 21988 22013 21990 22014 22024
subst 21988 21990 21611 22012 22025
refl 21976
law 22027
subst 21987 21975 21611 22026 22028
subst 21979 21980 21626 21985 22029
+ 21961 1
* 112 22031
+ 21977 1345
= 22032 22033
spec 20541 21957 20542
spec 22034 5 22035
subst 21974 21976 21626 22030 22036
refl 21971
law 22038
subst 21973 21966 21626 22037 22039
+ 1 21968
= 21969 22041
refl 21967
law 22043
subst 22042 70 8164 8214 22044
subst 21970 21971 21632 22040 22045
spec 20541 1 20542
spec 19745 21958 22047
subst 21965 21967 21632 22046 22048
subst 21965 21632 21613 21649 22049
= 21607 1345
= 21606 1
+ 21958 1
+ 21962 5
= 22054 1
+ 21957 13
+ 21961 8
+ 5 22031
= 22057 22058
* 17 8154
+ 22060 8
+ 22060 1
+ 5 22062
= 22061 22063
all 22064
spec 34 21957 3264
spec 22065 1 22066
spec 22059 5 22067
+ 21957 8
+ 21961 18
= 22070 22031
refl 22069
law 22072
subst 22071 8 13 19933 22073
+ 21962 1
+ 21961 25
= 22075 22076
+ 22060 5
+ 22078 1
= 22079 22061
all 22080
spec 23 21957 3264
spec 22081 5 22082
spec 22077 1 22083
subst 22055 22069 22056 22074 22084
subst 22055 22056 21959 22068 22085
= 21606 13
= 21605 1
* 5 21620
* 17 21623
= 22090 1
+ 5 21957
spec 19059 21957 19060
* 5 8164
+ 19729 22094
* 17 8166
+ 19732 22096
= 22097 1
+ 5 22094
+ 17 22096
= 22100 25
= 22096 1
* 64 17
spec 20644 17 20645
* 59 17
* 69 112
= 22106 6584
refl 22105
law 22108
subst 22107 59 64 15326 22109
= 1 22106
spec 84 17 21701
subst 22111 22105 22094 22112 22109
subst 22102 22105 22103 22110 22113
subst 22102 22103 21957 22104 22114
refl 22099
law 22116
subst 22101 22094 21957 22115 22117
+ 1 22096
= 22097 22119
refl 22095
law 22121
subst 22120 19729 5 19755 22122
subst 22098 22099 22092 22118 22123
spec 19762 8164 19763
subst 22091 22095 22092 22124 22125
subst 22091 22092 21958 22093 22126
= 21605 70
refl 1603
law 22129
subst 22128 1602 21620 21833 22130
subst 22088 22089 21958 22127 22131
refl 1604
law 22133
subst 22087 1603 21958 22132 22134
subst 22052 22053 21959 22086 22135
refl 1605
law 22137
subst 22051 1604 21959 22136 22138
subst 21956 21960 21613 22050 22139
refl 1606
law 22141
subst 21955 1605 21613 22140 22142
subst 21609 21937 21874 21954 22143
subst 21609 21874 21614 21936 22144
subst 21609 21614 1607 21873 22145
gen 22146
gen 22147
gen 22148
mp 1611 21604 22149
intro 22150
* 9946 5
* 10601 1
s 22153
= 22152 22154
imp 22155 89
all 22156
imp 22157 89
imp 22158 89
all 22159
imp 22160 89
= 58 225
imp 22162 89
all 22163
spec 18541 193 3264
spec 1470 1 3264
mp 1470 22165 22166
= 113 127
imp 22168 89
all 22169
imp 22170 89
spec 14573 112 14582
+ 193 5
= 22173 17
spec 1012 5 3264
+ 6 17
= 22176 1
+ 51 13
+ 168 5
= 1 22179
= 22179 1
+ 6378 5
= 22182 1
+ 51 18
= 22184 341
refl 6408
law 22186
subst 22185 8 13 19933 22187
+ 6378 1
+ 51 25
= 22189 22190
spec 6410 5 6411
spec 22191 1 22192
subst 22183 6408 22178 22188 22193
= 22179 13
= 168 1
+ 5 51
spec 19059 51 19060
= 1 6480
= 6480 1
+ 5 0
s 22201
= 6489 193
add0 5
law 22204
refl 22202
law 22206
subst 22203 22201 5 22205 22207
addS 5 0
law 22209
subst 22200 22202 6 22208 22210
refl 22197
law 22212
subst 22199 22197 6 22211 22213
subst 22196 22197 6406 22198 22214
refl 7
law 22216
subst 22195 6 6406 22215 22217
subst 22181 6407 22178 22194 22218
subst 22180 7 22178 22219 22217
+ 341 5
spec 6410 1 6411
spec 6409 5 22222
= 22176 42
= 6 1
+ 1 51
spec 15 1 3264
spec 14 51 22227
= 1 22197
= 22197 1
s 16977
= 22202 193
add0 1
law 22233
refl 22231
law 22235
subst 22232 16977 1 22234 22236
addS 1 0
law 22238
subst 22230 22231 193 22237 22239
refl 22226
law 22241
subst 22229 22226 193 22240 22242
subst 22225 22226 341 22228 22243
refl 22173
law 22245
subst 22224 193 341 22244 22246
subst 22177 22221 22178 22223 22247
subst 22177 22178 7 22220 22248
subst 22177 7 17 3264 22249
mp 22174 22175 22250
intro 22251
mp 1014 22172 22252
mp 22171 22253 3264
mp 2284 22167 22254
* 16296 5
s 21527
= 22256 22257
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
* 9946 1
* 9945 9945
* 9945 22266
s 22267
= 22265 22268
imp 22269 89
all 22270
= 341 9945
imp 22272 89
all 22273
imp 22274 89
spec 1556 1580 3264
= 341 231
imp 22277 89
all 22278
imp 22279 89
imp 439 22280
imp 19255 22281
spec 1478 168 3264
spec 22282 225 22283
mp 19251 22284 19286
mp 8559 22285 3264
mp 22275 22276 22286
* 226 472
s 22288
* 22289 5
s 21512
= 22290 22291
imp 22292 89
all 22293
imp 22294 89
imp 22295 89
all 22296
imp 22297 89
* 223 17
* 223 16295
* 22299 22300
+ 22301 5
* 16296 22302
= 22303 22257
imp 22304 89
all 22305
imp 22306 89
* 246 5
* 246 9945
* 22308 22309
+ 22310 1
spec 22296 22311 3264
* 9946 22311
* 10601 22310
s 22314
= 22313 22315
spec 22305 22310 3264
= 22303 1
* 9946 22310
+ 22319 22265
* 16296 22301
+ 22321 22256
= 22322 1
+ 22319 22268
* 16295 16295
* 16295 22325
s 22326
+ 22321 22327
= 22328 1
* 1688 22310
s 22330
+ 22319 22331
* 10514 22301
s 22333
+ 22321 22334
= 22335 1
+ 9946 1688
* 22337 22310
s 22338
+ 16296 10514
* 22340 22301
s 22341
* 1 22301
s 22343
= 22342 22344
= 1 10630
= 10630 1
+ 246 168
* 22348 682
s 22349
+ 223 246
* 22351 699
s 22352
= 22353 1
+ 9945 1688
s 22355
= 1 22340
+ 16296 1
+ 16295 1
s 22359
= 22358 22360
spec 11 9945 3264
spec 22361 1688 22362
refl 22337
law 22364
subst 22357 22337 22356 22363 22365
= 22353 193
* 22351 1
+ 234 251
= 22368 22369
+ 226 5
* 22371 1
* 226 1
+ 22373 59
= 22372 22374
all 22375
spec 80 246 3264
spec 22376 168 22377
spec 22370 682 22378
refl 22350
law 22380
subst 22367 22349 22355 22379 22381
subst 22354 22356 22337 22366 22382
s 9153
= 10630 22384
+ 246 17
s 22386
= 1 22351
addS 246 17
law 22389
refl 22348
law 22391
subst 22388 22348 22387 22390 22392
= 226 193
+ 223 112
= 1 22395
refl 22386
law 22397
subst 22396 22386 127 3264 22398
refl 223
law 22400
subst 22394 127 22386 22399 22401
subst 19898 22387 22348 22393 22402
refl 10601
law 22404
subst 22385 223 22348 22403 22405
subst 22347 22350 22337 22383 22406
subst 22346 10601 22337 22407 22405
refl 22339
law 22409
subst 22345 22337 10601 22408 22410
+ 22319 22330
s 22412
+ 22321 22333
s 22414
= 22415 193
= 1 22341
* 22340 1
* 16296 1
* 10514 1
+ 22419 22420
= 22418 22421
+ 22289 5
* 22423 1
* 22289 1
+ 22425 59
= 22424 22426
all 22427
spec 80 9946 3264
spec 22428 1688 22429
spec 22422 22310 22430
refl 22338
law 22432
subst 22417 22338 22412 22431 22433
refl 22413
law 22435
subst 22416 22412 22338 22434 22436
addS 22319 22330
law 22438
subst 22336 22413 22339 22437 22439
subst 22336 22339 22315 22411 22440
+ 22321 193
= 22328 22442
= 1 22333
= 22333 1
* 168 22308
* 682 22309
* 22446 22447
* 699 22300
* 1 22449
= 22450 22326
* 246 22299
= 1 22452
= 22452 1
* 168 5
* 246 22455
* 246 17
* 223 22457
= 22458 234
refl 22456
law 22460
subst 22459 22455 682 3264 22461
+ 21961 8166
+ 8384 22463
+ 5 22464
= 1 22458
= 22458 1
+ 5 8384
* 6380 22468
* 19875 20336
= 22470 1
+ 22468 22463
+ 20336 1
+ 17 21671
= 22473 22474
spec 19637 8384 19638
spec 22475 22463 22476
* 51 22468
* 112 22468
+ 22478 22479
* 51 20336
* 127 20336
+ 22481 22482
= 22483 1
+ 22468 22479
+ 20336 22482
= 22486 22473
= 22482 1
+ 8166 21961
+ 1 8297
= 21643 22490
spec 15 8166 3264
spec 22491 21961 22492
* 112 8384
+ 148 22494
* 127 2203
+ 146 22496
= 22497 1
+ 8166 22494
+ 8297 22496
= 22500 21643
= 22496 1
* 5 1018
* 17 2011
= 22504 70
refl 22503
law 22506
subst 22505 1018 2203 8227 22507
* 8166 17
* 8297 1
* 17 990
= 22510 22511
spec 8337 112 8338
spec 22512 17 22513
* 148 17
* 146 112
= 22516 6584
refl 22515
law 22518
subst 22517 148 8166 21065 22519
= 1 22516
* 146 1
* 127 70
= 22522 22523
spec 21040 5 21041
spec 22524 17 22525
subst 22521 22515 22494 22526 22519
subst 22502 22515 22509 22520 22527
subst 22502 22509 22503 22514 22528
subst 22502 22503 21961 22508 22529
refl 22499
law 22531
subst 22501 22494 21961 22530 22532
+ 1 22496
= 22497 22534
refl 22495
law 22536
subst 22535 148 8166 21065 22537
subst 22498 22499 22489 22533 22538
* 127 25
+ 146 990
= 22540 22541
* 225 8
+ 973 975
= 22543 22544
all 22545
spec 74 112 3264
spec 22546 5 22547
spec 22542 8384 22548
subst 22488 22495 22489 22539 22549
subst 22488 22489 22463 22493 22550
refl 22485
law 22552
subst 22487 22479 22463 22551 22553
+ 1 22482
= 22483 22555
= 22481 1
* 51 8384
+ 342 22558
+ 6425 21110
= 22560 1
+ 5 22558
+ 17 21110
= 22563 25
spec 56 8384 3264
refl 22562
law 22566
subst 22564 22558 8384 22565 22567
+ 1 21110
= 22560 22569
refl 22559
law 22571
subst 22570 342 5 21124 22572
subst 22561 22562 22468 22568 22573
spec 21131 8384 21132
subst 22557 22559 22468 22574 22575
refl 22480
law 22577
subst 22556 22478 22468 22576 22578
subst 22484 22485 22472 22554 22579
spec 21226 22468 21227
subst 22471 22480 22472 22580 22581
subst 22471 22472 22465 22477 22582
* 6380 22455
* 19875 22457
= 22585 21224
= 22457 1
* 6378 5
* 6380 17
= 22589 1
+ 342 69
+ 6425 1018
= 22592 1
+ 5 69
+ 17 1018
= 22595 25
refl 22594
law 22597
subst 22596 69 8384 8405 22598
= 22592 21986
refl 22591
law 22601
subst 22600 342 5 21124 22602
subst 22593 22594 22468 22599 22603
= 21205 21208
spec 6470 17 6471
spec 22605 5 22606
subst 22590 22591 22468 22604 22607
= 22457 8164
refl 22455
law 22610
subst 22609 168 6378 6504 22611
subst 22587 22588 22468 22608 22612
refl 22584
law 22614
subst 22586 22455 22468 22613 22615
* 1 22457
= 22458 22617
subst 22618 246 6380 20705 22461
subst 22467 22584 22469 22616 22619
subst 22467 22469 22465 22583 22620
subst 22466 22456 22465 22621 22461
+ 5 8166
* 6378 22623
+ 17 8297
* 6380 22625
= 22626 1
+ 8384 21961
+ 22623 22628
+ 2203 22060
+ 22625 22630
= 22631 1
+ 8166 22628
+ 5 22633
+ 8297 22630
+ 17 22635
= 22636 25
= 22635 1
+ 8384 22489
+ 8297 22060
+ 2203 22640
= 22641 21671
refl 22639
law 22643
subst 22642 22489 22463 22493 22644
+ 8297 21671
+ 2203 21643
= 22646 22647
+ 2870 8
+ 5 8375
= 22649 22650
all 22651
spec 34 8166 3264
spec 22652 8384 22653
spec 22648 21961 22654
subst 22638 22639 22464 22645 22655
refl 22634
law 22657
subst 22637 22633 22464 22656 22658
+ 22625 1
+ 17 21643
= 22660 22661
spec 19637 8166 19638
spec 22662 22628 22663
subst 22632 22634 22465 22659 22664
* 51 22623
* 17 22623
+ 22666 22667
* 51 22625
* 112 22625
+ 22669 22670
= 22671 1
+ 22623 22667
+ 22625 22670
= 22674 22660
= 22670 1
+ 69 22096
* 112 8297
+ 1018 22678
= 22679 1
+ 8384 22096
+ 2203 22678
= 22682 21671
= 22678 1
* 8384 112
spec 21734 112 21735
* 1018 127
= 22687 8224
refl 22106
law 22689
subst 22688 69 8384 8405 22690
= 1 22687
spec 22004 112 22005
subst 22692 22106 22096 22693 22690
subst 22684 22106 22685 22691 22694
subst 22684 22685 21961 22686 22695
refl 22681
law 22697
subst 22683 22096 21961 22696 22698
+ 1 22678
= 22679 22700
refl 22677
law 22702
subst 22701 69 8384 8405 22703
subst 22680 22681 22628 22699 22704
* 112 25
+ 1018 1345
= 22706 22707
spec 20541 5 20542
spec 22708 8166 22709
subst 22676 22677 22628 22705 22710
refl 22673
law 22712
subst 22675 22667 22628 22711 22713
+ 1 22670
= 22671 22715
= 22669 1
+ 342 21770
* 51 8297
+ 6425 22719
= 22720 1
+ 5 21770
+ 17 22719
= 22723 25
spec 56 8166 3264
refl 22722
law 22726
subst 22724 21770 8166 22725 22727
+ 1 22719
= 22720 22729
refl 22718
law 22731
subst 22730 342 5 21124 22732
subst 22721 22722 22623 22728 22733
spec 21131 8166 21132
subst 22717 22718 22623 22734 22735
refl 22668
law 22737
subst 22716 22666 22623 22736 22738
subst 22672 22673 22629 22714 22739
spec 22605 22623 22606
subst 22627 22668 22629 22740 22741
subst 22627 22629 22465 22665 22742
* 6378 22308
* 6380 22299
= 22745 21205
= 22299 1
* 6380 5
* 19875 17
= 22749 1
+ 342 148
+ 6425 146
= 22752 1
+ 5 148
+ 17 146
= 22755 25
refl 22754
law 22757
subst 22756 148 8166 21065 22758
+ 1 146
= 22752 22760
refl 22751
law 22762
subst 22761 342 5 21124 22763
subst 22753 22754 22623 22759 22764
spec 21226 5 21227
subst 22750 22751 22623 22765 22766
= 22299 8164
refl 22308
law 22769
subst 22768 246 6380 20705 22770
subst 22747 22748 22623 22767 22771
refl 22744
law 22773
subst 22746 22308 22623 22772 22774
* 1 22299
= 22452 22776
refl 22446
law 22778
subst 22777 168 6378 6504 22779
subst 22454 22744 22624 22775 22780
subst 22454 22624 22465 22743 22781
subst 22454 22465 22456 22622 22782
subst 22454 22456 9945 22462 22783
subst 22453 22446 9945 22784 22779
* 16295 1
= 22786 22326
= 1 22449
= 22449 1
* 682 246
* 22790 9945
* 699 223
* 22792 16295
* 1 16295
= 22793 22794
= 1949 9153
spec 66 682 3264
spec 22796 246 22797
refl 22791
law 22799
subst 22795 22790 9945 22798 22800
= 1 22793
* 22792 1
* 699 234
= 22803 22804
* 864 1
* 472 59
= 22806 22807
all 22808
spec 86 682 3264
spec 22809 246 22810
spec 22805 9945 22811
subst 22802 22791 22447 22812 22800
subst 22789 22791 22266 22801 22813
refl 22447
law 22815
subst 22788 22447 22266 22814 22816
refl 22267
law 22818
subst 22787 22266 22447 22817 22819
subst 22451 9945 22446 22785 22820
* 22299 1
* 10514 22822
* 22452 1949
= 22823 22824
* 10560 59
* 231 866
= 22826 22827
all 22828
* 226 17
* 22830 59
* 1801 70
= 22831 22832
all 22833
all 22834
spec 1563 168 3264
spec 22835 682 22836
spec 22829 22308 22837
spec 22825 22309 22838
subst 22445 22448 22267 22821 22839
refl 22330
law 22841
subst 22444 22330 22267 22840 22842
refl 22324
law 22844
subst 22443 22267 22330 22843 22845
subst 22329 22332 22315 22441 22846
+ 22321 1
= 22322 22848
refl 22320
law 22850
subst 22849 22265 22268 3264 22851
subst 22323 22324 22315 22847 22852
+ 22301 1
* 16296 22854
+ 22321 22419
= 22855 22856
* 22289 8
+ 22290 22425
= 22858 22859
all 22860
spec 74 9946 3264
spec 22861 22310 22862
spec 22857 1 22863
subst 22318 22320 22315 22853 22864
mp 22316 22317 22865
intro 22866
mp 22307 22312 22867
intro 22868
mp 22298 3264 22869
intro 22870
gen 22871
mp 22271 22287 22872
intro 22873
dne 22874
mp 22264 3264 22875
intro 22876
gen 22877
mp 22164 22255 22878
intro 22879
dne 22880
mp 22161 3264 22881
intro 22882
gen 22883
mp 218 3264 22884
intro 22885
dne 22886
intro 22887
intro 22888
intro 22889
intro 22890
gen 22891
gen 22892
gen 22893
gen 22894
mp 1601 22151 22895
intro 22896
* 2011 69
= 22898 1
* 112 83
* 112 69
* 127 22901
= 22902 1
* 112 20643
* 146 148
= 1 22905
spec 22524 70 22525
refl 1559
law 22908
subst 22906 1559 22904 22907 22909
= 22902 990
= 22901 1
* 17 148
= 1 22913
= 22913 1
= 22913 70
refl 20643
law 22917
subst 22916 70 8164 8214 22918
subst 22915 22094 21957 22115 22919
subst 22914 20643 21957 22920 22918
* 17 64
= 22494 1
* 1 69
= 22503 59
refl 22924
law 22926
subst 22925 69 8384 8405 22927
* 8164 5
spec 21715 5 21716
* 70 5
= 22515 8164
refl 22931
law 22933
subst 22932 70 8164 8214 22934
= 1 22515
spec 8336 5 21725
subst 22936 22931 22922 22937 22934
subst 22923 22931 22929 22935 22938
subst 22923 22929 22924 22930 22939
subst 22923 22924 21957 22928 22940
= 22901 1345
refl 83
law 22943
subst 22942 59 64 15326 22944
subst 22912 22922 21957 22941 22945
subst 22912 21957 20643 22921 22946
refl 22900
law 22948
subst 22911 83 20643 22947 22949
subst 22903 22904 1559 22910 22950
spec 21039 59 21042
subst 22899 22900 1559 22951 22952
gen 22953
gen 22954
gen 22955
gen 22956
mp 1564 22897 22957
intro 22958
spec 1547 1 3264
mp 439 22960 3264
* 168 1
* 17 395
s 22963
= 22962 22964
imp 22965 89
all 22966
imp 22967 89
s 59
* 6 22969
= 22970 1551
spec 22966 22969 3264
s 64
* 193 22973
* 1 1
* 1 22975
s 22976
= 22974 22977
subst 1174 5 193 3264 3619
* 6 5
s 22980
* 10191 22981
= 22982 1
+ 22975 22976
+ 22975 22984
+ 22975 22985
+ 1 22986
+ 1 22987
+ 1 22988
+ 51 22989
+ 51 22990
* 193 193
* 193 22992
s 22993
* 6 6
* 6 22995
s 22996
= 1 22997
= 22997 1
+ 22990 51
+ 1549 1550
+ 1549 23001
+ 1549 23002
+ 5 23003
+ 5 23004
+ 5 23005
+ 51 23006
+ 23007 51
= 23008 1
+ 22989 51
+ 51 23010
+ 23006 51
+ 51 23012
= 23013 341
= 23012 1
+ 51 22988
+ 1 23016
spec 21161 22988 21163
+ 22988 51
+ 1 23019
+ 23005 51
+ 5 23021
= 23022 8
= 23021 1
+ 51 22987
+ 1 23025
spec 21161 22987 21163
+ 22987 51
+ 1 23028
+ 23004 51
+ 5 23030
= 23031 8
= 23030 1
+ 51 22986
+ 1 23034
spec 21161 22986 21163
+ 22986 51
+ 1 23037
+ 23003 51
+ 5 23039
= 23040 8
= 23039 1
+ 51 22985
+ 22975 23043
+ 1549 341
+ 1549 1
+ 51 23046
= 23045 23047
+ 395 8
+ 395 1
+ 5 23050
= 23049 23051
all 23052
spec 34 22975 3264
spec 23053 51 23054
spec 23048 22985 23055
+ 22985 51
+ 22975 23057
+ 23002 51
+ 1549 23059
= 23060 23046
= 23059 1
+ 51 22984
+ 22975 23063
spec 23048 22984 23055
+ 22984 51
+ 22975 23066
+ 23001 51
+ 1549 23068
= 23069 23046
= 23068 1
+ 51 22976
+ 22975 23072
spec 23048 22976 23055
+ 22976 51
+ 22975 23075
+ 1550 51
+ 1549 23077
= 23078 23046
+ 1550 1
+ 1 1550
= 23080 23081
spec 15 22976 3264
spec 23082 51 23083
refl 23076
law 23085
subst 23079 23075 23072 23084 23086
+ 23001 1
+ 1549 23080
= 23088 23089
+ 395 5
+ 23091 1
= 23092 23049
all 23093
spec 23 22975 3264
spec 23094 22976 23095
spec 23090 51 23096
subst 23071 23076 23073 23087 23097
subst 23071 23073 23063 23074 23098
refl 23067
law 23100
subst 23070 23066 23063 23099 23101
+ 23002 1
+ 1549 23088
= 23103 23104
spec 23094 22984 23095
spec 23105 51 23106
subst 23062 23067 23064 23102 23107
subst 23062 23064 23043 23065 23108
refl 23058
law 23110
subst 23061 23057 23043 23109 23111
+ 23003 1
+ 1549 23103
= 23113 23114
spec 23094 22985 23095
spec 23115 51 23116
subst 23042 23058 23044 23112 23117
subst 23042 23044 23034 23056 23118
refl 23038
law 23120
subst 23041 23037 23034 23119 23121
+ 23004 1
+ 5 23113
= 23123 23124
spec 22 22986 19678
spec 23125 51 23126
subst 23033 23038 23035 23122 23127
subst 23033 23035 23025 23036 23128
refl 23029
law 23130
subst 23032 23028 23025 23129 23131
+ 23005 1
+ 5 23123
= 23133 23134
spec 22 22987 19678
spec 23135 51 23136
subst 23024 23029 23026 23132 23137
subst 23024 23026 23016 23027 23138
refl 23020
law 23140
subst 23023 23019 23016 23139 23141
+ 23006 1
+ 5 23133
= 23143 23144
spec 22 22988 19678
spec 23145 51 23146
subst 23015 23020 23017 23142 23147
subst 23015 23017 22990 23018 23148
refl 23011
law 23150
subst 23014 23010 22990 23149 23151
+ 23007 1
+ 51 23143
= 23153 23154
spec 6410 22989 6411
spec 23155 51 23156
subst 23009 23011 22991 23152 23157
s 22990
= 1 23008
+ 22990 0
s 23161
+ 23007 0
s 23163
= 23164 193
add0 22990
law 23166
refl 23162
law 23168
subst 23165 23161 22990 23167 23169
addS 22990 0
law 23171
subst 23009 23162 23159 23170 23172
refl 23000
law 23174
subst 23160 23000 23159 23173 23175
= 22997 193
= 22996 1
+ 1 22975
+ 1 23179
+ 51 23180
* 341 23181
+ 5 1549
+ 5 23183
+ 51 23184
* 6406 23185
= 23186 1
+ 1 22985
+ 23181 23188
+ 5 23002
+ 23185 23190
= 23191 1
+ 23180 23188
+ 51 23193
+ 23184 23190
+ 51 23195
= 23196 341
= 23195 1
+ 23179 23188
+ 1 23199
+ 23183 23190
+ 5 23201
= 23202 8
= 23201 1
+ 22975 23188
+ 1 23205
+ 1549 23190
+ 5 23207
= 23208 8
+ 1549 8
+ 5 23046
= 23210 23211
spec 23053 1 23054
spec 23212 22985 23213
refl 23206
law 23215
subst 23209 23205 22987 23214 23216
+ 23183 1
= 23218 23211
spec 22 22975 19678
spec 23219 23188 23220
subst 23204 23206 22988 23217 23221
refl 23200
law 23223
subst 23203 23199 22988 23222 23224
+ 23184 1
+ 5 23218
= 23226 23227
spec 22 23179 19678
spec 23228 23188 23229
subst 23198 23200 22989 23225 23230
refl 23194
law 23232
subst 23197 23193 22989 23231 23233
+ 23185 1
+ 51 23226
= 23235 23236
spec 6410 23180 6411
spec 23237 23188 23238
subst 23192 23194 22990 23234 23239
* 51 23181
* 1 23181
+ 23241 23242
* 51 23185
* 5 23185
+ 23244 23245
= 23246 1
+ 23181 23242
+ 23185 23245
= 23249 23235
= 23245 1
* 1 23180
+ 52 23252
* 5 23184
+ 19729 23254
= 23255 1
+ 1 23252
+ 5 23254
= 23258 8
= 23254 1
* 1 23179
+ 22975 23261
* 5 23183
+ 1549 23263
= 23264 23046
* 5 8
+ 1549 59
= 23266 23267
spec 73 1 19783
spec 23268 22975 23269
refl 23262
law 23271
subst 23265 23261 22984 23270 23272
spec 23268 23179 23269
subst 23260 23262 22985 23273 23274
refl 23257
law 23276
subst 23259 23252 22985 23275 23277
+ 1 23254
= 23255 23279
refl 23253
law 23281
subst 23280 52 1 19791 23282
subst 23256 23257 23188 23278 23283
spec 19798 23180 19799
subst 23251 23253 23188 23284 23285
refl 23248
law 23287
subst 23250 23242 23188 23286 23288
+ 1 23245
= 23246 23290
= 23244 1
* 51 23180
+ 6424 23293
* 51 23184
+ 6424 23295
= 23296 1
+ 51 23293
+ 51 23295
= 23299 341
= 23295 1
* 51 23179
+ 55 23302
* 51 23183
+ 342 23304
= 23305 1
+ 1 23302
+ 5 23304
= 23308 8
= 23304 1
* 51 22975
+ 55 23311
* 51 1549
+ 342 23313
= 23314 1
+ 1 23311
+ 5 23313
= 23317 8
spec 56 22975 3264
refl 23316
law 23320
subst 23318 23311 22975 23319 23321
+ 1 23313
= 23314 23323
refl 23312
law 23325
subst 23324 55 1 20263 23326
subst 23315 23316 23179 23322 23327
spec 6450 1 6451
spec 6449 22975 23329
subst 23310 23312 23179 23328 23330
refl 23307
law 23332
subst 23309 23302 23179 23331 23333
+ 1 23304
= 23305 23335
refl 23303
law 23337
subst 23336 55 1 20263 23338
subst 23306 23307 23180 23334 23339
spec 6449 23179 23329
subst 23301 23303 23180 23340 23341
refl 23298
law 23343
subst 23300 23293 23180 23342 23344
+ 1 23295
= 23296 23346
refl 23294
law 23348
subst 23347 6424 51 6439 23349
subst 23297 23298 23181 23345 23350
spec 6446 23180 6452
subst 23292 23294 23181 23351 23352
refl 23243
law 23354
subst 23291 23241 23181 23353 23355
subst 23247 23248 23189 23289 23356
spec 6470 1 6471
spec 6469 23181 23358
subst 23187 23243 23189 23357 23359
subst 23187 23189 22990 23240 23360
* 341 22992
* 6406 22995
= 23363 6467
= 22995 1
* 341 341
* 6406 6406
= 23367 1
+ 341 23179
spec 6409 23179 22222
* 1 341
+ 6444 23371
* 51 6406
* 5 6406
+ 23373 23374
= 23375 1
+ 341 23371
+ 6406 23374
= 23378 6407
= 23374 1
+ 52 22975
+ 19729 1549
+ 1 1549
= 23382 23383
refl 23381
law 23385
subst 23384 52 1 19791 23386
spec 19798 1 19799
subst 23380 23381 23179 23387 23388
refl 23377
law 23390
subst 23379 23371 23179 23389 23391
+ 1 23374
= 23375 23393
= 23373 1
+ 6424 342
= 23396 1
+ 51 55
+ 51 342
= 23399 341
refl 23398
law 23401
subst 23400 55 1 20263 23402
+ 1 342
= 23396 23404
refl 6445
law 23406
subst 23405 6424 51 6439 23407
subst 23397 23398 341 23403 23408
spec 6446 1 6452
subst 23395 6445 341 23409 23410
refl 23372
law 23412
subst 23394 6444 341 23411 23413
subst 23376 23377 23369 23392 23414
spec 6469 341 23358
subst 23368 23372 23369 23415 23416
subst 23368 23369 23181 23370 23417
* 341 193
* 6406 6
= 23420 6467
refl 23419
law 23422
subst 23421 193 341 22244 23423
* 1 6
= 22995 23425
refl 22992
law 23427
subst 23426 193 341 22244 23428
subst 23365 23419 23366 23424 23429
subst 23365 23366 23181 23418 23430
refl 23362
law 23432
subst 23364 22992 23181 23431 23433
* 1 22995
= 22996 23435
refl 22993
law 23437
subst 23436 193 341 22244 23438
subst 23178 23362 23182 23434 23439
subst 23178 23182 22990 23361 23440
refl 22994
law 23442
subst 23177 22993 22990 23441 23443
subst 22999 23159 23000 23176 23444
subst 22999 23000 22991 23158 23445
subst 22998 22994 22991 23446 23443
+ 51 341
+ 51 23179
* 23448 23449
+ 51 6406
+ 51 23183
* 23451 23452
= 23453 1
+ 1 23188
+ 51 23455
+ 23449 23456
+ 5 23190
+ 51 23458
+ 23452 23459
= 23460 1
+ 23179 23456
+ 51 23462
+ 23183 23459
+ 51 23464
= 23465 341
= 23464 1
+ 22975 23456
+ 1 23468
+ 1549 23459
+ 5 23470
= 23471 8
= 23470 1
+ 22975 23455
+ 51 23474
+ 1549 23458
+ 51 23476
= 23477 341
= 23476 1
spec 23212 23188 23213
subst 23479 23206 22988 23217 23480
refl 23475
law 23482
subst 23478 23474 22988 23481 23483
spec 23048 23455 23055
subst 23473 23475 23016 23484 23485
refl 23469
law 23487
subst 23472 23468 23016 23486 23488
spec 23219 23456 23220
subst 23467 23469 23017 23489 23490
subst 23467 23017 22990 23018 23491
refl 23463
law 23493
subst 23466 23462 22990 23492 23494
+ 23452 1
+ 51 23218
= 23496 23497
spec 6410 23179 6411
spec 23498 23456 23499
subst 23461 23463 22991 23495 23500
* 51 23449
* 341 23449
+ 23502 23503
* 51 23452
* 6406 23452
+ 23505 23506
= 23507 1
+ 23449 23503
+ 23452 23506
= 23510 23496
= 23506 1
+ 1 22984
+ 23449 23513
+ 5 23001
+ 23452 23515
= 23516 1
+ 23179 23513
+ 51 23518
+ 23183 23515
+ 51 23520
= 23521 341
= 23520 1
+ 22975 23513
+ 1 23524
+ 1549 23515
+ 5 23526
= 23527 8
spec 23212 22984 23213
refl 23525
law 23530
subst 23528 23524 23188 23529 23531
spec 23219 23513 23220
subst 23523 23525 23455 23532 23533
refl 23519
law 23535
subst 23522 23518 23455 23534 23536
spec 23498 23513 23499
subst 23517 23519 23456 23537 23538
* 1 23449
+ 23502 23540
* 5 23452
+ 23505 23542
= 23543 1
+ 23449 23540
+ 23452 23542
= 23546 23496
= 23542 1
+ 52 23261
+ 19729 23263
= 23550 1
+ 1 23261
+ 5 23263
= 23553 8
refl 23552
law 23555
subst 23554 23261 22984 23270 23556
+ 1 23263
= 23550 23558
refl 23549
law 23560
subst 23559 52 1 19791 23561
subst 23551 23552 23513 23557 23562
spec 19798 23179 19799
subst 23548 23549 23513 23563 23564
refl 23545
law 23566
subst 23547 23540 23513 23565 23567
+ 1 23542
= 23543 23569
= 23505 1
+ 6424 23302
+ 6424 23304
= 23573 1
+ 51 23302
+ 51 23304
= 23576 341
refl 23575
law 23578
subst 23577 23302 23179 23331 23579
= 23573 23335
refl 23572
law 23582
subst 23581 6424 51 6439 23583
subst 23574 23575 23449 23580 23584
spec 6446 23179 6452
subst 23571 23572 23449 23585 23586
refl 23541
law 23588
subst 23570 23502 23449 23587 23589
subst 23544 23545 23514 23568 23590
spec 6469 23449 23358
subst 23512 23541 23514 23591 23592
subst 23512 23514 23456 23539 23593
refl 23509
law 23595
subst 23511 23503 23456 23594 23596
+ 1 23506
= 23507 23598
refl 23504
law 23600
subst 23599 23502 23449 23587 23601
subst 23508 23509 23457 23597 23602
* 23451 1
+ 55 6467
= 23604 23605
spec 6470 341 6471
spec 23606 23449 23607
subst 23454 23504 23457 23603 23608
subst 23454 23457 22991 23501 23609
* 193 1
s 23611
* 23448 23612
* 23451 22981
= 23614 23604
= 22981 1
+ 23179 51
+ 23183 51
= 23618 1
+ 51 22975
+ 1 23620
spec 21161 22975 21163
+ 22975 51
+ 1 23623
+ 1549 51
+ 5 23625
= 23626 8
= 23046 23383
spec 15 22975 3264
spec 23628 51 23629
refl 23624
law 23631
subst 23627 23623 23620 23630 23632
spec 23219 51 23220
subst 23619 23624 23621 23633 23634
subst 23619 23621 23449 23622 23635
s 23179
= 1 23618
+ 23179 0
s 23639
+ 23183 0
s 23641
= 23642 193
add0 23179
law 23644
refl 23640
law 23646
subst 23643 23639 23179 23645 23647
addS 23179 0
law 23649
subst 23619 23640 23637 23648 23650
refl 23617
law 23652
subst 23638 23617 23637 23651 23653
= 22981 193
= 22980 1
* 341 1
* 6406 5
= 23658 1
+ 55 22975
+ 342 1549
= 23661 23383
refl 23660
law 23663
subst 23662 55 1 20263 23664
spec 6469 1 23358
subst 23659 23660 23179 23665 23666
= 22980 64
refl 23611
law 23669
subst 23668 193 341 22244 23670
subst 23656 23657 23179 23667 23671
refl 23612
law 23673
subst 23655 23611 23179 23672 23674
subst 23616 23637 23617 23654 23675
subst 23616 23617 23449 23636 23676
refl 23613
law 23678
subst 23615 23612 23449 23677 23679
* 1 22981
= 22982 23681
s 193
= 10191 1
+ 341 51
+ 6406 51
= 23686 1
+ 51 22226
+ 51 22197
= 23689 341
refl 23688
law 23691
subst 23690 22226 341 22228 23692
spec 6409 51 22222
subst 23687 23688 23448 23693 23694
s 341
= 1 23686
+ 341 0
s 23698
+ 6406 0
s 23700
= 23701 193
add0 341
law 23703
refl 23699
law 23705
subst 23702 23698 341 23704 23706
addS 341 0
law 23708
subst 23687 23699 23696 23707 23709
refl 23685
law 23711
subst 23697 23685 23696 23710 23712
= 10191 193
refl 23683
law 23715
subst 23714 193 341 22244 23716
subst 23684 23696 23685 23713 23717
subst 23684 23685 23448 23695 23718
* 23683 23612
refl 23720
law 23721
subst 23682 23683 23448 23719 23722
subst 22983 23613 23450 23680 23723
subst 22983 23450 22991 23610 23724
subst 22983 22991 22994 23447 23725
subst 22978 193 5 22979 23726
mp 22971 22972 23727
intro 23728
mp 22968 3264 23729
intro 23730
gen 23731
mp 196 22961 23732
intro 23733
dne 23734
intro 23735
gen 23736
mp 1557 22959 23737
intro 23738
spec 198 1 3264
= 0 1
imp 23741 89
imp 439 23742
spec 189 0 3264
spec 23743 1 23744
mp 439 23745 3264
subst 11125 1 0 3264 11267
mp 23741 23746 23747
intro 23748
mp 192 23740 23749
intro 23750
gen 23751
mp 1548 23739 23752
intro 23753
imp 301 89
all 23755
+ 1650 5
= 23757 17
imp 23758 89
all 23759
imp 23760 89
imp 23761 89
imp 325 23762
imp 23763 89
imp 23764 89
all 23765
imp 23766 89
* 193 5
spec 1534 23768 3264
spec 23767 17 23769
imp 333 89
all 23771
imp 23772 89
spec 23771 1 3264
= 23757 225
imp 23775 89
all 23776
imp 23777 89
imp 23778 89
imp 325 23779
imp 23780 89
imp 23781 333
* 1581 1
+ 23783 5
= 23784 682
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
imp 9620 23789
imp 23790 89
imp 23791 9629
all 23792
= 294 699
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
imp 283 23798
imp 23799 89
= 699 285
imp 23801 89
all 23802
imp 23803 89
imp 23804 89
imp 283 23805
imp 23806 89
imp 23800 23807
all 23808
all 23809
spec 1539 112 3264
spec 23810 17 23811
spec 23793 5 23812
spec 23782 1 23813
mp 301 23814 3264
mp 292 23774 23815
intro 23816
mp 23773 3264 23817
intro 23818
gen 23819
mp 23756 23770 23820
intro 23821
dne 23822
gen 23823
gen 23824
gen 23825
mp 1546 23754 23826
intro 23827
mp 283 3264 3264
intro 23829
intro 23830
mp 300 3264 23831
intro 23832
dne 23833
mp 283 3264 23834
mp 298 3264 3264
intro 23836
intro 23837
mp 300 3264 23838
intro 23839
dne 23840
spec 316 1 3264
+ 19131 17
= 23843 42
= 1650 313
spec 66 279 3264
spec 23845 1 23846
refl 294
law 23848
subst 23844 293 284 23847 23849
= 1 23843
subst 23851 294 127 3264 23849
subst 4750 294 285 23850 23852
mp 286 23842 23853
intro 23854
mp 318 3264 23855
intro 23856
gen 23857
mp 297 23841 23858
intro 23859
dne 23860
mp 289 23835 23861
intro 23862
intro 23863
gen 23864
gen 23865
gen 23866
gen 23867
mp 1540 23828 23868
intro 23869
= 264 168
imp 23871 89
all 23872
imp 23873 89
imp 23874 89
imp 263 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
imp 1533 23880
all 23881
+ 22962 5
= 23883 0
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 15137 23888
imp 23889 89
imp 23890 89
all 23891
imp 23892 89
ind 1533
+ 58 0
= 23895 0
imp 23896 89
all 23897
imp 23898 89
imp 23899 89
imp 1470 23900
imp 23901 89
spec 23891 0 3264
mp 1470 3264 22166
* 193 0
+ 23905 0
= 23906 0
spec 23897 0 3264
* 6 0
+ 23909 0
= 23910 1
mul0 193
law 23912
add0 23905
law 23914
subst 23911 23905 0 23913 23915
mp 23907 23908 23916
intro 23917
mp 23899 23904 23918
intro 23919
mp 23902 23903 23920
intro 23921
mp 23893 23894 23922
+ 234 5
= 23924 246
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
imp 14536 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
mp 1527 3264 3264
intro 23935
intro 23936
mp 1529 3264 23937
intro 23938
dne 23939
+ 22373 5
= 23941 223
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
imp 564 23946
imp 23947 89
imp 23948 89
all 23949
imp 23950 89
= 6 246
imp 23952 89
= 9888 223
imp 23954 89
all 23955
imp 23956 89
+ 234 168
= 23958 246
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
imp 23957 23963
imp 23964 89
spec 23949 6 3264
imp 22196 89
= 9893 5
imp 23968 89
all 23969
imp 23970 89
imp 23967 23971
imp 9935 23972
spec 210 6 3264
spec 23973 246 23974
mp 14667 23975 3264
mp 23953 23976 3264
mp 23957 3264 23977
+ 251 6
= 23979 168
spec 23960 1 3264
+ 231 168
= 23982 1
s 264
+ 231 17
s 23985
= 23986 193
refl 23984
law 23988
subst 23987 264 17 3264 23989
addS 251 5
law 23991
subst 23983 23984 168 23990 23992
mp 23980 23981 23993
intro 23994
mp 23962 23978 23995
intro 23996
mp 23965 23966 23997
intro 23998
mp 23951 3264 23999
intro 24000
+ 234 0
= 24002 246
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 19255 24007
imp 24008 89
spec 23949 0 3264
spec 1470 112 3264
mp 19255 3264 24011
* 246 193
+ 24013 0
= 24014 168
spec 24004 193 3264
* 223 6
+ 24017 0
= 24018 1
+ 251 246
+ 231 223
= 24021 1
+ 64 1
+ 64 168
= 24023 24024
= 1 223
= 1 168
refl 6
law 24028
subst 24027 6 246 3264 24029
refl 246
law 24031
subst 24026 246 6 24030 24032
+ 58 6
refl 24034
law 24035
subst 24025 6 246 24033 24036
subst 24022 23979 168 23993 24037
mulS 246 1
law 24039
add0 24013
law 24041
subst 24019 24013 24020 24040 24042
subst 24019 24020 168 24038 24043
mp 24015 24016 24044
intro 24045
mp 24006 24012 24046
intro 24047
mp 24009 24010 24048
intro 24049
mp 23951 3264 24050
intro 24051
mp 23953 24001 24052
intro 24053
dne 24054
mp 23951 3264 24055
intro 24056
gen 24057
mp 1526 23940 24058
intro 24059
dne 24060
intro 24061
mp 1529 3264 15160
intro 24063
dne 24064
mp 263 24062 24065
mp 23934 3264 24066
intro 24067
gen 24068
mp 1532 3264 24069
intro 24070
dne 24071
intro 24072
gen 24073
mp 23882 23923 24074
gen 24075
mp 1535 23870 24076
intro 24077
= 8 246
imp 24079 89
all 24080
imp 24081 89
imp 24082 1509
imp 439 24083
all 24084
imp 24085 1513
imp 24086 89
imp 24087 89
imp 439 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 1521 24093
all 24094
= 8 0
imp 24096 89
all 24097
imp 24098 89
imp 24099 1509
imp 439 24100
all 24101
imp 24102 200
imp 24103 89
imp 24104 89
imp 439 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
ind 1521
= 59 168
imp 24112 89
all 24113
imp 24114 89
imp 24099 24115
imp 439 24116
all 24117
imp 102 89
imp 24118 24119
imp 24120 89
imp 24121 89
imp 1470 24122
imp 24123 89
spec 24108 193 3264
= 341 0
imp 24126 89
all 24127
imp 24128 89
spec 181 0 3264
imp 108 439
imp 1003 24131
all 24132
spec 125 51 3264
spec 24133 1 24134
spec 24132 0 24135
mp 439 24136 3264
mp 24099 24137 3264
mp 24129 24130 24138
intro 24139
dne 24140
intro 24141
intro 24142
gen 24143
mp 24118 3264 24144
mp 102 24145 19028
intro 24146
mp 24121 23904 24147
intro 24148
mp 24124 24125 24149
intro 24150
mp 24110 24111 24151
= 8 223
imp 24153 89
all 24154
imp 24155 89
imp 24156 1509
imp 439 24157
all 24158
imp 1735 89
imp 24159 24160
imp 24161 89
imp 24162 89
imp 439 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
* 5 168
= 341 24169
imp 24170 89
all 24171
imp 24172 89
* 17 246
= 59 24174
imp 24175 89
all 24176
imp 24177 89
imp 24082 24178
imp 439 24179
all 24180
= 113 24169
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
imp 24181 24186
imp 24187 89
imp 24188 89
imp 24173 24189
imp 24190 89
spec 24166 23425 3264
= 341 168
imp 24193 89
all 24194
imp 24195 89
spec 1478 1 3264
spec 1477 6 24197
mp 439 24198 3264
spec 1470 5 3264
mp 24196 24199 24200
mp 24173 3264 24201
imp 24027 89
= 70 112
imp 24204 89
all 24205
imp 24206 89
= 70 148
imp 24208 89
all 24209
imp 24210 89
imp 24207 24211
spec 1490 1 3264
spec 1489 5 24213
spec 24212 168 24214
imp 1568 1615
imp 439 24216
spec 24217 1 3264
mp 439 24218 3264
spec 209 168 14915
mp 24082 24220 3264
mp 24203 24221 3264
mp 263 14918 24222
mp 1505 24219 24223
mp 1509 24215 24224
mp 24178 3264 24225
intro 24226
= 64 24169
spec 24176 5 3264
= 8164 24174
subst 11125 1 168 3264 11267
= 251 6508
spec 66 168 3264
spec 24232 5 24233
subst 24230 168 1 24231 24234
mp 24228 24229 24235
intro 24236
mp 24178 3264 24237
intro 24238
mp 24203 24227 24239
intro 24240
dne 24241
intro 24242
intro 24243
gen 24244
mp 24181 3264 24245
= 8 24169
imp 24247 89
all 24248
imp 24249 89
spec 18222 1 18223
spec 19196 23425 24251
mp 121 24252 3264
spec 1500 1 3264
spec 1499 6 24254
mp 24196 24255 24200
mp 24250 24253 24256
mp 24185 24246 24257
intro 24258
mp 24188 24202 24259
intro 24260
mp 24191 24192 24261
intro 24262
intro 24263
mp 121 3264 3264
intro 24265
intro 24266
mp 1514 3264 24267
intro 24268
dne 24269
mp 121 24264 24270
intro 24271
mp 1512 3264 3264
intro 24273
intro 24274
mp 1514 3264 24275
intro 24276
dne 24277
mp 1512 24272 24278
intro 24279
mp 1515 3264 3264
intro 24281
intro 24282
mp 1517 3264 24283
intro 24284
dne 24285
mp 1515 24280 24286
intro 24287
mp 1517 3264 18390
intro 24289
dne 24290
mp 439 24288 24291
intro 24292
mp 1518 24293 3264
mp 24168 3264 24294
intro 24295
gen 24296
mp 1520 3264 24297
intro 24298
dne 24299
intro 24300
gen 24301
mp 24095 24152 24302
gen 24303
mp 1523 24078 24304
intro 24305
+ 19732 1
= 24307 69
imp 24308 89
all 24309
imp 24310 89
= 25 19732
imp 24312 89
all 24313
imp 24314 89
= 113 20528
imp 24316 89
all 24317
imp 24318 89
+ 20528 1
= 24320 5
imp 24321 89
all 24322
imp 24323 89
imp 24324 121
imp 24319 24325
spec 19197 19729 19198
spec 24326 59 24327
= 5 19729
imp 10169 121
spec 110 5 3264
spec 24330 19729 24331
= 1 19732
refl 19729
law 24334
subst 24333 19729 5 19755 24335
mp 24329 24332 24336
mp 24315 24328 24337
= 24320 148
imp 24339 89
all 24340
imp 24341 89
imp 439 24342
imp 21323 24343
= 147 988
imp 24345 89
all 24346
imp 24347 89
imp 108 24348
imp 19247 24349
all 24350
= 4587 112
imp 24352 89
all 24353
imp 24354 89
+ 447 1
= 24356 148
imp 24357 89
all 24358
imp 24359 89
imp 108 24360
imp 24355 24361
all 24362
all 24363
spec 157 5 3264
spec 24364 5 24365
spec 24351 51 24366
spec 24344 1 24367
mp 18421 24368 18423
mp 439 24369 3264
mp 24311 24338 24370
intro 24371
gen 24372
gen 24373
mp 1501 24306 24374
intro 24375
+ 6480 1
= 24377 22197
imp 24378 89
all 24379
imp 24380 89
= 6548 18
imp 24382 89
all 24383
imp 24384 89
imp 24385 19194
all 24386
spec 166 5 3264
spec 24387 1 24388
spec 164 51 24389
= 169 22197
imp 24391 89
all 24392
imp 24393 89
= 24377 168
imp 24395 89
all 24396
imp 24397 89
+ 6485 1
= 24399 246
imp 24400 89
all 24401
imp 24402 89
= 24399 5
imp 24404 89
all 24405
imp 24406 89
imp 9935 24407
imp 24403 24408
+ 19899 1
= 24410 17
imp 24411 89
all 24412
imp 24413 89
= 24410 5
imp 24415 89
all 24416
imp 24417 89
imp 108 24418
imp 24414 24419
all 24420
spec 125 22197 3264
spec 24421 6 24422
spec 24409 22226 24423
= 22197 6
imp 22200 24407
spec 110 22197 3264
spec 24426 6 24427
subst 24027 6 6406 22215 24029
subst 22200 6406 6 24429 22198
mp 24425 24428 24430
mp 24398 24424 24431
= 7 22197
imp 24433 89
all 24434
imp 24435 89
= 357 168
imp 24437 89
all 24438
imp 24439 89
imp 186 9935
imp 24440 24441
spec 14564 193 14565
spec 24442 22226 24443
mp 173 24444 3264
= 193 22226
imp 22225 186
spec 110 193 3264
spec 24447 22226 24448
subst 22229 22226 341 22228 22242
subst 22225 341 22226 24450 22244
mp 24446 24449 24451
mp 24436 24445 24452
mp 24394 24432 24453
mp 24381 24390 24454
intro 24455
gen 24456
gen 24457
mp 1494 24376 24458
intro 24459
= 990 1018
imp 24461 89
all 24462
imp 24463 89
* 112 64
= 24465 69
spec 24462 64 3264
* 127 8384
= 24468 1
* 1345 5
* 988 17
= 24471 8164
refl 24470
law 24473
subst 24472 1345 17 3264 24474
= 1 24471
spec 21040 1 21041
spec 20573 5 24477
subst 24476 24470 24465 24478 24474
subst 24469 24470 69 24475 24479
mp 24466 24467 24480
intro 24481
mp 24464 3264 24482
intro 24483
gen 24484
mp 1482 3264 24485
intro 24486
dne 24487
intro 24488
gen 24489
gen 24490
gen 24491
mp 1491 24460 24492
intro 24493
+ 6424 1
= 24495 69
imp 24496 89
all 24497
imp 24498 89
= 341 6424
imp 24500 89
all 24501
imp 24502 89
= 24495 5
imp 24504 89
all 24505
imp 24506 89
imp 24507 439
imp 24503 24508
spec 24133 6424 24134
spec 24509 59 24510
= 51 6424
= 51 1
imp 24513 439
spec 110 51 3264
spec 24514 6424 24515
= 1 6424
refl 6424
law 24518
subst 24517 6424 51 6439 24519
mp 24512 24516 24520
mp 24503 24511 24521
= 24495 148
imp 24523 89
all 24524
imp 24525 89
imp 439 24526
imp 1673 24527
= 19266 988
imp 24529 89
all 24530
imp 24531 89
imp 108 24532
imp 428 24533
all 24534
spec 19281 5 19282
spec 24535 51 24536
spec 24528 1 24537
mp 1003 24538 3264
mp 439 24539 3264
mp 24499 24522 24540
intro 24541
intro 24542
gen 24543
gen 24544
mp 1479 24494 24545
intro 24546
imp 97 1470
spec 175 0 3264
spec 24548 1 24549
mp 97 24550 17009
gen 24551
mp 1471 24547 24552
intro 24553
= 51 1130
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
imp 1129 24559
imp 24560 89
= 51 314
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
imp 312 24566
imp 24567 89
imp 16862 1174
imp 16864 386
imp 24570 89
imp 24569 24571
imp 24572 89
= 51 1186
imp 24574 89
all 24575
imp 24576 89
imp 24577 89
imp 1185 24578
imp 24579 89
imp 24580 89
imp 24573 24581
imp 24582 89
imp 24583 89
imp 24568 24584
imp 24585 89
imp 24586 89
all 24587
imp 24588 89
imp 24589 89
all 24590
imp 24591 89
imp 373 24592
all 24593
imp 24594 89
imp 24561 24595
imp 24596 89
imp 24597 89
imp 24561 24598
imp 24599 89
imp 24600 89
all 24601
imp 24602 89
spec 1461 51 3264
s 6424
= 375 24605
imp 24606 89
all 24607
imp 24608 89
* 1 24605
+ 24610 51
= 51 24611
imp 24612 89
all 24613
imp 24614 89
imp 24615 89
imp 24609 24616
imp 24617 89
* 246 51
s 24619
= 169 24620
imp 24621 89
all 24622
imp 24623 89
* 1 24620
+ 24625 17
= 51 24626
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
imp 24624 24631
imp 24632 89
* 498 51
s 24634
= 1181 24635
imp 24636 89
all 24637
imp 24638 89
* 1 24635
+ 24640 69
= 51 24641
imp 24642 89
all 24643
imp 24644 89
imp 24645 89
imp 24639 24646
imp 24647 89
imp 24648 89
imp 2010 24649
imp 24650 89
imp 24651 89
imp 24633 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 24657 89
all 24658
imp 24659 89
imp 373 24660
all 24661
imp 24662 89
imp 24618 24663
imp 24664 89
imp 24665 89
imp 24618 24666
imp 24667 89
spec 24601 51 3264
= 374 24605
= 374 1
= 375 5
imp 24672 89
all 24673
imp 24674 89
imp 24671 24675
spec 110 374 3264
spec 24676 24605 24677
= 1 24605
= 24605 1
= 24605 193
refl 24605
law 24682
subst 24681 6424 51 6439 24683
subst 24680 374 3314 3335 24684
subst 24679 24605 3314 24685 24683
subst 24671 3314 24605 24686 3335
mp 24670 24678 24687
mp 24609 3264 24688
* 0 24605
+ 24690 51
= 51 24691
spec 24613 0 3264
= 1 24691
= 24691 1
+ 0 51
spec 3 51 3264
= 24691 22226
= 24690 1
* 0 3314
spec 49 3314 3264
= 24690 48
refl 24690
law 24703
subst 24702 24605 3314 24685 24704
subst 24699 24700 0 24701 24705
refl 24691
law 24707
subst 24698 24690 0 24706 24708
subst 24695 24696 51 24697 24709
subst 24694 24691 51 24710 24708
mp 24692 24693 24711
intro 24712
mp 24615 24689 24713
intro 24714
mp 24618 3264 24715
mp 24662 24716 17015
intro 24717
mp 24665 24716 24718
intro 24719
mp 24668 24669 24720
intro 24721
mp 24603 24604 24722
intro 24723
gen 24724
gen 24725
gen 24726
mp 1466 24554 24727
intro 24728
* 17 0
+ 5 24730
+ 5 70
= 24731 24732
imp 24733 89
all 24734
imp 24735 89
spec 1351 0 3264
* 5 0
+ 1 24738
= 24739 24739
spec 24734 0 3264
refl 24739
law 24742
mp 24740 24741 24743
intro 24744
mp 24736 24737 24745
intro 24746
gen 24747
gen 24748
mp 1355 24729 24749
intro 24750
imp 564 1324
all 24752
imp 24753 89
imp 560 24754
imp 24755 89
imp 24756 89
imp 1137 24757
imp 24758 89
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
all 24763
imp 24764 89
imp 24765 386
all 24766
imp 1340 24767
all 24768
imp 1420 1084
imp 24770 89
imp 24771 89
all 24772
imp 24773 89
imp 24774 1174
imp 24774 89
imp 24776 386
imp 24777 89
imp 24775 24778
imp 24779 89
imp 24780 1194
imp 24781 89
imp 24782 89
imp 321 24783
imp 24784 89
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 373 24791
all 24792
imp 24793 89
imp 369 24794
imp 24795 89
imp 24796 89
imp 1137 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
imp 24802 89
all 24803
imp 24804 89
imp 24805 386
all 24806
ind 1340
imp 373 1324
all 24809
imp 24810 89
imp 369 24811
imp 24812 89
imp 24813 89
imp 1137 24814
imp 24815 89
imp 24816 89
all 24817
imp 24818 89
imp 24819 89
all 24820
imp 24821 89
imp 24822 386
imp 642 484
imp 24824 89
imp 24825 89
all 24826
imp 24827 89
imp 24828 1174
imp 24828 89
imp 24830 386
imp 24831 89
imp 24829 24832
imp 24833 89
imp 24834 1194
imp 24835 89
imp 24836 89
imp 321 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 373 24845
all 24846
imp 24847 89
imp 369 24848
imp 24849 89
imp 24850 89
imp 1137 24851
imp 24852 89
imp 24853 89
all 24854
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
imp 24859 386
all 24860
+ 719 400
= 398 24862
imp 24863 89
all 24864
imp 24865 89
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
all 24870
imp 24871 89
imp 24872 89
+ 582 413
= 24874 416
imp 24875 89
all 24876
imp 24877 89
imp 24878 89
all 24879
imp 24880 89
imp 24881 89
= 448 15414
imp 24883 89
all 24884
imp 24885 89
imp 24886 89
all 24887
imp 24888 89
imp 24889 89
imp 446 24890
imp 24891 89
imp 24892 89
imp 435 24893
imp 24894 89
imp 24895 89
imp 24882 24896
imp 24897 89
imp 24898 89
imp 24873 24899
imp 24900 89
imp 24901 89
imp 394 24902
imp 24903 89
imp 24904 484
imp 24905 89
imp 24906 89
all 24907
imp 24908 89
imp 24909 1174
imp 24909 89
imp 24911 386
imp 24912 89
imp 24910 24913
imp 24914 89
imp 24915 1194
imp 24916 89
imp 24917 89
imp 321 24918
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
all 24924
imp 24925 89
imp 373 24926
all 24927
imp 24928 89
imp 369 24929
imp 24930 89
imp 24931 89
imp 1137 24932
imp 24933 89
imp 24934 89
all 24935
imp 24936 89
imp 24937 89
all 24938
imp 24939 89
imp 24940 386
all 24941
all 24942
spec 1223 17 3264
spec 24943 5 24944
spec 24861 0 24945
spec 24823 1 24946
mp 24805 24947 3264
intro 24948
gen 24949
mp 24807 24808 24950
imp 703 3563
all 24952
imp 24953 89
imp 698 24954
imp 24955 89
imp 24956 89
imp 1137 24957
imp 24958 89
imp 24959 89
all 24960
imp 24961 89
imp 24962 89
all 24963
imp 24964 89
= 880 0
imp 24966 89
all 24967
imp 24968 89
imp 24969 1047
imp 24970 89
imp 24971 89
imp 2424 24972
imp 24973 89
imp 24974 89
all 24975
imp 24976 89
imp 24977 966
imp 24977 89
imp 24979 386
imp 24980 89
imp 24978 24981
imp 24982 89
imp 24983 1291
imp 24984 89
imp 24985 89
imp 24965 24986
imp 24987 89
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
all 24992
imp 2033 3532
all 24994
imp 24995 89
imp 11059 24996
imp 24997 89
imp 24998 89
imp 1137 24999
imp 25000 89
imp 25001 89
all 25002
imp 25003 89
imp 25004 89
all 25005
imp 25006 89
imp 785 1084
imp 25008 89
imp 25009 89
all 25010
imp 25011 89
imp 25012 1174
imp 25012 89
imp 25014 386
imp 25015 89
imp 25013 25016
imp 25017 89
imp 25018 1194
imp 25019 89
imp 25020 89
imp 321 25021
imp 25022 89
imp 25023 89
all 25024
imp 25025 89
imp 25026 89
all 25027
imp 25028 89
imp 480 25029
all 25030
imp 25031 89
imp 2683 25032
imp 25033 89
imp 25034 89
imp 1137 25035
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
imp 25040 89
all 25041
imp 25042 89
= 4601 0
imp 25044 89
all 25045
imp 25046 89
imp 25047 1047
imp 25048 89
imp 25049 89
imp 13167 25050
imp 25051 89
imp 25052 89
all 25053
imp 25054 89
imp 25055 2242
imp 25055 89
imp 25057 386
imp 25058 89
imp 25056 25059
imp 25060 89
imp 25061 1291
imp 25062 89
imp 25063 89
imp 25043 25064
imp 25065 89
imp 25066 89
all 25067
imp 25068 89
imp 25069 89
all 25070
imp 25071 89
imp 25007 25072
imp 564 3563
all 25074
imp 25075 89
imp 560 25076
imp 25077 89
imp 25078 89
imp 1137 25079
imp 25080 89
imp 25081 89
all 25082
imp 25083 89
imp 25084 89
all 25085
imp 25086 89
imp 3752 1084
imp 25088 89
imp 25089 89
all 25090
imp 25091 89
imp 25092 1174
imp 25092 89
imp 25094 386
imp 25095 89
imp 25093 25096
imp 25097 89
imp 25098 1194
imp 25099 89
imp 25100 89
imp 321 25101
imp 25102 89
imp 25103 89
all 25104
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
imp 703 25109
all 25110
imp 25111 89
imp 698 25112
imp 25113 89
imp 25114 89
imp 1137 25115
imp 25116 89
imp 25117 89
all 25118
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
= 880 472
imp 25124 89
all 25125
imp 25126 89
imp 25127 89
imp 879 25128
imp 25129 89
+ 891 849
= 25131 852
imp 25132 89
all 25133
imp 25134 89
imp 25135 89
all 25136
imp 25137 89
imp 25138 89
imp 1397 25139
imp 25140 89
imp 25141 89
imp 25130 25142
imp 25143 89
imp 25144 89
imp 1392 25145
imp 25146 89
imp 25147 89
imp 1382 25148
imp 25149 89
imp 25150 89
imp 1370 25151
imp 25152 89
imp 25153 24972
imp 25154 89
imp 25155 89
all 25156
imp 25157 89
imp 25158 966
imp 25158 89
imp 25160 386
imp 25161 89
imp 25159 25162
imp 25163 89
imp 25164 1291
imp 25165 89
imp 25166 89
imp 25123 25167
imp 25168 89
imp 25169 89
all 25170
imp 25171 89
imp 25172 89
all 25173
imp 25174 89
imp 25087 25175
all 25176
imp 785 645
imp 25178 89
imp 25179 89
all 25180
imp 25181 89
imp 25182 1174
imp 25182 89
imp 25184 386
imp 25185 89
imp 25183 25186
imp 25187 89
imp 25188 1194
imp 25189 89
imp 25190 89
imp 321 25191
imp 25192 89
imp 25193 89
all 25194
imp 25195 89
imp 25196 89
all 25197
imp 25198 89
imp 564 25199
all 25200
imp 25201 89
imp 560 25202
imp 25203 89
imp 25204 89
imp 1137 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 25210 89
all 25211
imp 25212 89
imp 4085 797
imp 25214 89
imp 25215 89
all 25216
imp 25217 89
imp 25218 1174
imp 25218 89
imp 25220 386
imp 25221 89
imp 25219 25222
imp 25223 89
imp 25224 1194
imp 25225 89
imp 25226 89
imp 321 25227
imp 25228 89
imp 25229 89
all 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 703 25235
all 25236
imp 25237 89
imp 698 25238
imp 25239 89
imp 25240 89
imp 1137 25241
imp 25242 89
imp 25243 89
all 25244
imp 25245 89
imp 25246 89
all 25247
imp 25248 89
imp 11512 89
imp 879 25250
imp 25251 89
+ 891 413
= 25253 449
imp 25254 89
all 25255
imp 25256 89
imp 25257 89
all 25258
imp 25259 89
imp 25260 89
imp 446 25261
imp 25262 89
imp 25263 89
imp 25252 25264
imp 25265 89
imp 25266 89
imp 424 25267
imp 25268 89
imp 25269 89
imp 412 25270
imp 25271 89
imp 25272 89
imp 394 25273
imp 25274 89
imp 25275 927
imp 25276 89
imp 25277 89
all 25278
imp 25279 89
imp 25280 966
imp 25280 89
imp 25282 386
imp 25283 89
imp 25281 25284
imp 25285 89
imp 25286 1291
imp 25287 89
imp 25288 89
imp 25249 25289
imp 25290 89
imp 25291 89
all 25292
imp 25293 89
imp 25294 89
all 25295
imp 25296 89
imp 25213 25297
all 25298
all 25299
+ 3692 583
= 581 25301
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
all 25306
imp 25307 89
imp 25308 89
all 25309
imp 25310 89
imp 25311 89
+ 722 397
= 25313 597
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
= 620 3416
imp 25322 89
all 25323
imp 25324 89
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
imp 619 25329
imp 25330 89
imp 25331 89
imp 612 25332
imp 25333 89
imp 25334 89
imp 25321 25335
imp 25336 89
imp 25337 89
imp 25312 25338
imp 25339 89
imp 25340 89
imp 579 25341
imp 25342 89
imp 25343 645
imp 25344 89
imp 25345 89
all 25346
imp 25347 89
imp 25348 1174
imp 25348 89
imp 25350 386
imp 25351 89
imp 25349 25352
imp 25353 89
imp 25354 1194
imp 25355 89
imp 25356 89
imp 321 25357
imp 25358 89
imp 25359 89
all 25360
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 564 25365
all 25366
imp 25367 89
imp 560 25368
imp 25369 89
imp 25370 89
imp 1137 25371
imp 25372 89
imp 25373 89
all 25374
imp 25375 89
imp 25376 89
all 25377
imp 25378 89
+ 4126 723
= 721 25380
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
all 25385
imp 25386 89
imp 25387 89
all 25388
imp 25389 89
imp 25390 89
+ 3793 736
= 25392 739
imp 25393 89
all 25394
imp 25395 89
imp 25396 89
all 25397
imp 25398 89
imp 25399 89
+ 3793 738
= 762 25401
imp 25402 89
all 25403
imp 25404 89
imp 25405 89
all 25406
imp 25407 89
imp 25408 89
imp 761 25409
imp 25410 89
imp 25411 89
imp 754 25412
imp 25413 89
imp 25414 89
imp 25400 25415
imp 25416 89
imp 25417 89
imp 25391 25418
imp 25419 89
imp 25420 89
imp 718 25421
imp 25422 89
imp 25423 797
imp 25424 89
imp 25425 89
all 25426
imp 25427 89
imp 25428 1174
imp 25428 89
imp 25430 386
imp 25431 89
imp 25429 25432
imp 25433 89
imp 25434 1194
imp 25435 89
imp 25436 89
imp 321 25437
imp 25438 89
imp 25439 89
all 25440
imp 25441 89
imp 25442 89
all 25443
imp 25444 89
imp 703 25445
all 25446
imp 25447 89
imp 698 25448
imp 25449 89
imp 25450 89
imp 1137 25451
imp 25452 89
imp 25453 89
all 25454
imp 25455 89
imp 25456 89
all 25457
imp 25458 89
+ 582 851
= 850 25460
imp 25461 89
all 25462
imp 25463 89
imp 25464 89
all 25465
imp 25466 89
imp 25467 89
all 25468
imp 25469 89
imp 25470 89
+ 399 864
= 25472 867
imp 25473 89
all 25474
imp 25475 89
imp 25476 89
all 25477
imp 25478 89
imp 25479 89
+ 399 866
= 892 25481
imp 25482 89
all 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
imp 890 25489
imp 25490 89
imp 25491 89
imp 887 25492
imp 25493 89
imp 25494 89
imp 25480 25495
imp 25496 89
imp 25497 89
imp 25471 25498
imp 25499 89
imp 25500 89
imp 848 25501
imp 25502 89
imp 25503 927
imp 25504 89
imp 25505 89
all 25506
imp 25507 89
imp 25508 966
imp 25508 89
imp 25510 386
imp 25511 89
imp 25509 25512
imp 25513 89
imp 25514 1291
imp 25515 89
imp 25516 89
imp 25459 25517
imp 25518 89
imp 25519 89
all 25520
imp 25521 89
imp 25522 89
all 25523
imp 25524 89
imp 25379 25525
all 25526
all 25527
all 25528
spec 1307 112 3264
spec 25529 17 25530
spec 25300 0 25531
spec 25177 5 25532
spec 25073 1 25533
mp 24765 25534 3264
= 69 1
= 64 6424
imp 2709 25032
imp 25538 89
imp 25539 89
imp 1137 25540
imp 25541 89
imp 25542 89
all 25543
imp 25544 89
imp 25545 89
all 25546
imp 25547 89
imp 25548 386
spec 25549 5 3264
mp 24965 25550 3264
subst 1174 5 51 25551 3619
= 55 6424
mp 24980 3264 3264
intro 25554
intro 25555
mp 24982 3264 25556
intro 25557
dne 25558
imp 13199 1050
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
= 974 13309
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
all 25570
imp 25571 89
imp 25572 89
all 25573
imp 25574 89
imp 25575 89
+ 381 988
= 25577 991
imp 25578 89
all 25579
imp 25580 89
imp 25581 89
all 25582
imp 25583 89
imp 25584 89
+ 381 990
= 1019 25586
imp 25587 89
all 25588
imp 25589 89
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
imp 1017 25594
imp 25595 89
imp 25596 89
imp 1010 25597
imp 25598 89
imp 25599 89
imp 25585 25600
imp 25601 89
imp 25602 89
imp 25576 25603
imp 25604 89
imp 25605 89
imp 972 25606
imp 25607 89
imp 25608 1050
imp 25609 89
imp 25610 89
all 25611
imp 25612 89
imp 25613 89
all 25614
spec 1058 225 3264
spec 25615 127 25616
spec 25565 112 25617
mp 24979 25559 25618
subst 11125 1 51 25619 11267
subst 25553 51 1 25620 24519
subst 25537 51 5 25552 25621
subst 25536 6424 51 6439 25622
subst 5029 59 51 25623 3264
intro 25624
mp 1290 3264 3264
intro 25626
intro 25627
mp 24984 3264 25628
intro 25629
dne 25630
mp 1290 25625 25631
intro 25632
mp 24983 3264 3264
intro 25634
intro 25635
mp 24984 3264 25636
intro 25637
dne 25638
mp 24983 25633 25639
intro 25640
mp 24985 3264 3264
intro 25642
intro 25643
mp 24987 3264 25644
intro 25645
dne 25646
mp 24985 25641 25647
intro 25648
mp 24965 3264 3264
intro 25650
intro 25651
mp 24987 3264 25652
intro 25653
dne 25654
mp 24965 25649 25655
intro 25656
mp 24988 25657 3264
mp 12615 3264 25658
intro 25659
gen 25660
mp 24990 3264 25661
intro 25662
dne 25663
mp 2431 3264 25664
intro 25665
gen 25666
mp 24993 25535 25667
intro 25668
dne 25669
intro 25670
gen 25671
intro 25672
gen 25673
mp 24769 24951 25674
gen 25675
gen 25676
mp 1343 24751 25677
intro 25678
imp 11362 89
imp 11438 11910
imp 25681 89
imp 25682 89
imp 11394 25683
imp 25684 89
imp 25685 89
all 25686
imp 25687 89
imp 25688 89
all 25689
imp 25690 89
* 683 112
s 25692
= 169 25693
imp 25694 89
all 25695
imp 25696 89
* 1 25693
+ 25698 17
= 127 25699
imp 25700 89
all 25701
imp 25702 89
imp 25703 89
imp 25697 25704
imp 25705 89
* 6276 112
s 25707
= 1181 25708
imp 25709 89
all 25710
imp 25711 89
* 1 25708
+ 25713 69
= 127 25714
imp 25715 89
all 25716
imp 25717 89
imp 25718 89
imp 25712 25719
imp 25720 89
imp 25721 89
imp 11438 25722
imp 25723 89
imp 25724 89
imp 25706 25725
imp 25726 89
imp 25727 89
all 25728
imp 25729 89
imp 25730 89
all 25731
= 224 223
imp 25733 89
all 25734
imp 25735 89
spec 1241 112 3264
spec 92 246 3264
mp 25736 25737 25738
imp 8602 12528
imp 25740 89
imp 25741 89
imp 1137 25742
imp 25743 89
imp 25744 89
all 25745
imp 25746 89
imp 25747 89
all 25748
imp 25749 89
imp 12611 1928
imp 12614 386
imp 25752 89
imp 25751 25753
imp 25754 89
= 225 59
imp 25756 89
imp 25755 25757
imp 25758 89
imp 25759 89
imp 25750 25760
imp 25761 89
imp 25762 89
all 25763
imp 25764 89
imp 25765 89
all 25766
imp 25767 89
imp 4451 12542
imp 25769 89
imp 25770 89
imp 1137 25771
imp 25772 89
imp 25773 89
all 25774
imp 25775 89
imp 25776 89
all 25777
imp 25778 89
imp 12686 842
imp 12689 386
imp 25781 89
imp 25780 25782
imp 25783 89
= 682 59
imp 25785 89
imp 25784 25786
imp 25787 89
imp 25788 89
imp 25779 25789
imp 25790 89
imp 25791 89
all 25792
imp 25793 89
imp 25794 89
all 25795
imp 25796 89
imp 4327 12528
imp 25798 89
imp 25799 89
imp 1137 25800
imp 25801 89
imp 25802 89
all 25803
imp 25804 89
imp 25805 89
all 25806
imp 25807 89
= 225 70
imp 25809 89
imp 25755 25810
imp 25811 89
imp 25812 89
imp 25808 25813
imp 25814 89
imp 25815 89
all 25816
imp 25817 89
spec 25795 5 3264
spec 25816 1 3264
= 225 1130
imp 25821 89
all 25822
imp 25823 89
imp 25824 89
imp 1129 25825
imp 25826 89
= 225 2702
imp 25828 89
all 25829
imp 25830 89
imp 25831 89
imp 2701 25832
imp 25833 89
= 472 1186
imp 25835 89
all 25836
imp 25837 89
imp 25838 89
imp 1185 25839
imp 25840 89
imp 25841 89
imp 4332 25842
imp 25843 89
imp 25844 89
imp 10333 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
imp 25850 89
all 25851
imp 25852 89
imp 480 25853
all 25854
imp 25855 89
imp 25834 25856
imp 25857 89
imp 25858 89
imp 25827 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
spec 11392 112 3264
imp 1259 17536
imp 25866 89
imp 25867 89
imp 10322 25868
imp 25869 89
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
all 25874
imp 25875 89
imp 703 25876
all 25877
imp 25878 89
imp 25706 25879
imp 25880 89
imp 25881 89
imp 9825 25882
imp 25883 89
spec 25862 17 3264
mp 9825 3264 3264
mp 25706 3264 3264
imp 4332 17559
imp 25888 89
imp 25889 89
imp 10559 25890
imp 25891 89
imp 25892 89
all 25893
imp 25894 89
imp 25895 89
all 25896
imp 25897 89
imp 11936 25898
spec 25899 1 3264
= 4612 2668
imp 25901 89
all 25902
imp 25903 89
imp 18009 186
imp 7397 25905
spec 14580 682 14581
spec 25906 683 25907
mp 703 25908 3264
spec 102 682 3264
mp 25904 25909 25910
mp 11366 25900 25911
intro 25912
gen 25913
mp 25878 25887 25914
intro 25915
mp 25881 25886 25916
intro 25917
mp 25884 25885 25918
intro 25919
mp 25864 25865 25920
intro 25921
mp 11394 3264 25922
mp 11438 3264 3264
= 880 25708
imp 25925 89
all 25926
imp 25927 89
+ 25713 225
= 127 25929
imp 25930 89
all 25931
imp 25932 89
imp 25933 89
imp 25928 25934
imp 25935 89
* 9642 127
s 25937
= 4601 25938
imp 25939 89
all 25940
imp 25941 89
* 1 25938
+ 25943 682
= 225 25944
imp 25945 89
all 25946
imp 25947 89
imp 25948 89
imp 25942 25949
imp 25950 89
= 7 25938
imp 25952 89
all 25953
imp 25954 89
+ 25943 5
= 225 25956
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
imp 25955 25961
imp 25962 89
imp 25963 4750
imp 25951 25964
* 9741 225
s 25966
= 169 25967
imp 25968 89
all 25969
imp 25970 89
* 1 25967
+ 25972 17
= 682 25973
imp 25974 89
all 25975
imp 25976 89
imp 25977 89
imp 25971 25978
imp 25979 89
= 7 25967
imp 25981 89
all 25982
imp 25983 89
+ 25972 5
= 682 25985
imp 25986 89
all 25987
imp 25988 89
imp 25989 89
imp 25984 25990
imp 25991 89
imp 25992 104
imp 25980 25993
all 25994
spec 10326 226 10347
spec 25995 127 25996
spec 25965 59 25997
mp 25936 25998 3264
mp 25721 25999 3264
mp 11909 25924 26000
intro 26001
mp 25682 25923 26002
intro 26003
mp 25685 25820 26004
intro 26005
mp 25818 25819 26006
intro 26007
intro 26008
mp 25721 3264 3264
intro 26010
intro 26011
mp 25723 3264 26012
intro 26013
dne 26014
mp 25721 26009 26015
intro 26016
intro 25924
intro 26018
mp 25723 3264 26019
intro 26020
dne 26021
mp 11438 26017 26022
intro 26023
mp 25724 3264 3264
intro 26025
intro 26026
mp 25726 3264 26027
intro 26028
dne 26029
mp 25724 26024 26030
intro 26031
intro 25887
intro 26033
mp 25726 3264 26034
intro 26035
dne 26036
mp 25706 26032 26037
intro 26038
mp 25727 26039 3264
mp 25797 3264 26040
intro 26041
gen 26042
mp 25729 3264 26043
intro 26044
dne 26045
mp 25768 3264 26046
intro 26047
gen 26048
mp 25732 25739 26049
intro 26050
dne 26051
intro 26052
mp 1242 3264 3264
intro 26054
intro 26055
mp 1244 3264 26056
intro 26057
dne 26058
mp 1242 26053 26059
intro 26060
mp 560 3264 3264
intro 26062
intro 26063
mp 1244 3264 26064
intro 26065
dne 26066
mp 560 26061 26067
intro 26068
mp 1245 3264 3264
intro 26070
intro 26071
mp 1247 3264 26072
intro 26073
dne 26074
mp 1245 26069 26075
intro 26076
mp 1247 3264 10489
intro 26078
dne 26079
mp 1137 26077 26080
intro 26081
mp 1248 26082 3264
mp 25691 3264 26083
intro 26084
gen 26085
mp 1250 3264 26086
intro 26087
dne 26088
mp 25680 3264 26089
intro 26090
gen 26091
mp 1253 3264 26092
intro 26093
dne 26094
intro 26095
gen 26096
gen 26097
gen 26098
gen 26099
gen 26100
mp 1308 25679 26101
intro 26102
= 224 9849
imp 26104 89
all 26105
imp 26106 89
+ 9854 127
= 112 26108
imp 26109 89
all 26110
imp 26111 89
imp 26112 89
imp 26107 26113
imp 26114 89
imp 9862 5029
imp 26115 26116
= 169 9812
imp 26118 89
all 26119
imp 26120 89
+ 9817 17
= 127 26122
imp 26123 89
all 26124
imp 26125 89
imp 26126 89
imp 26121 26127
imp 26128 89
= 7 9812
imp 26130 89
all 26131
imp 26132 89
+ 9817 5
= 127 26134
imp 26135 89
all 26136
imp 26137 89
imp 26138 89
imp 26133 26139
imp 26140 89
imp 26141 104
imp 26129 26142
all 26143
= 682 326
imp 26145 89
all 26146
imp 26147 89
imp 26148 89
imp 325 26149
imp 26150 89
imp 26151 104
imp 15997 26152
all 26153
all 26154
all 26155
spec 339 5 3264
spec 26156 1 26157
spec 337 0 26158
spec 26144 17 26159
spec 26117 51 26160
mp 369 26161 3264
mp 1137 26162 3264
intro 26163
mp 1207 3264 3264
intro 26165
intro 26166
mp 1209 3264 26167
intro 26168
dne 26169
mp 1207 26164 26170
intro 26171
mp 369 3264 3264
intro 26173
intro 26174
mp 1209 3264 26175
intro 26176
dne 26177
mp 369 26172 26178
intro 26179
mp 1210 3264 3264
intro 26181
intro 26182
mp 1212 3264 26183
intro 26184
dne 26185
mp 1210 26180 26186
intro 26187
mp 1212 3264 10489
intro 26189
dne 26190
mp 1137 26188 26191
intro 26192
mp 1213 26193 3264
mp 12615 3264 26194
intro 26195
gen 26196
mp 1215 3264 26197
intro 26198
dne 26199
mp 2431 3264 26200
intro 26201
gen 26202
mp 1218 3264 26203
intro 26204
dne 26205
intro 26206
gen 26207
gen 26208
gen 26209
gen 26210
mp 1224 26103 26211
intro 26212
= 51 285
imp 26214 89
all 26215
imp 26216 89
imp 26217 89
imp 283 26218
imp 26219 89
s 20828
+ 26221 1
= 26222 1143
imp 26223 89
all 26224
imp 26225 89
+ 1148 20828
= 51 26227
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
imp 26226 26232
imp 26233 89
imp 26220 26234
imp 1046 26235
all 26236
all 26237
imp 24561 89
imp 26238 26239
imp 26240 89
imp 26241 89
imp 24561 26242
imp 26243 89
imp 26244 89
all 26245
imp 26246 89
spec 1170 51 3264
* 168 51
s 26249
= 7 26250
imp 26251 89
all 26252
imp 26253 89
* 1 26250
+ 26255 5
= 51 26256
imp 26257 89
all 26258
imp 26259 89
imp 26260 89
imp 26254 26261
imp 26262 89
s 8166
+ 26264 1
* 1141 51
s 26266
= 26265 26267
imp 26268 89
all 26269
imp 26270 89
* 1 26267
+ 26272 8166
= 51 26273
imp 26274 89
all 26275
imp 26276 89
imp 26277 89
imp 26271 26278
imp 26279 89
imp 26263 26280
imp 1046 26281
all 26282
all 26283
imp 24618 89
imp 26284 26285
imp 26286 89
imp 26287 89
imp 24618 26288
imp 26289 89
spec 26245 51 3264
+ 374 0
= 26292 24605
spec 24607 0 3264
= 26292 1
+ 3314 0
add0 3314
law 26297
= 26292 16977
refl 26292
law 26300
subst 26299 374 3314 3335 26301
subst 26295 26296 3314 26298 26302
subst 26295 3314 24605 24686 26303
mp 26293 26294 26304
intro 26305
mp 24609 3264 26306
mp 24615 26307 24713
intro 26308
mp 24618 3264 26309
mp 26284 3264 18481
mp 24618 26311 26309
intro 26312
mp 26287 26310 26313
intro 26314
mp 26290 26291 26315
intro 26316
mp 26247 26248 26317
intro 26318
gen 26319
mp 1173 26213 26320
intro 26321
imp 564 1106
all 26323
imp 26324 89
imp 560 26325
imp 26326 89
imp 26327 89
imp 356 26328
imp 26329 89
imp 26330 89
all 26331
imp 26332 89
imp 26333 89
all 26334
imp 26335 89
imp 26336 191
all 26337
imp 1122 26338
all 26339
imp 24774 386
imp 24776 191
imp 26342 89
imp 26341 26343
imp 26344 89
imp 26345 514
imp 26346 89
imp 26347 89
imp 321 26348
imp 26349 89
imp 26350 89
all 26351
imp 26352 89
imp 26353 89
all 26354
imp 26355 89
imp 373 26356
all 26357
imp 26358 89
imp 369 26359
imp 26360 89
imp 26361 89
imp 356 26362
imp 26363 89
imp 26364 89
all 26365
imp 26366 89
imp 26367 89
all 26368
imp 26369 89
imp 26370 191
all 26371
ind 1122
imp 373 1106
all 26374
imp 26375 89
imp 369 26376
imp 26377 89
imp 26378 89
imp 356 26379
imp 26380 89
imp 26381 89
all 26382
imp 26383 89
imp 26384 89
all 26385
imp 26386 89
imp 26387 191
imp 24828 386
imp 24830 191
imp 26390 89
imp 26389 26391
imp 26392 89
imp 26393 514
imp 26394 89
imp 26395 89
imp 321 26396
imp 26397 89
imp 26398 89
all 26399
imp 26400 89
imp 26401 89
all 26402
imp 26403 89
imp 373 26404
all 26405
imp 26406 89
imp 369 26407
imp 26408 89
imp 26409 89
imp 356 26410
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
all 26416
imp 26417 89
imp 26418 191
all 26419
imp 24909 386
imp 24911 191
imp 26422 89
imp 26421 26423
imp 26424 89
imp 26425 514
imp 26426 89
imp 26427 89
imp 321 26428
imp 26429 89
imp 26430 89
all 26431
imp 26432 89
imp 26433 89
all 26434
imp 26435 89
imp 373 26436
all 26437
imp 26438 89
imp 369 26439
imp 26440 89
imp 26441 89
imp 356 26442
imp 26443 89
imp 26444 89
all 26445
imp 26446 89
imp 26447 89
all 26448
imp 26449 89
imp 26450 191
all 26451
all 26452
spec 543 17 3264
spec 26453 5 26454
spec 26420 0 26455
spec 26388 1 26456
mp 26370 26457 3264
intro 26458
gen 26459
mp 26372 26373 26460
imp 703 3399
all 26462
imp 26463 89
imp 698 26464
imp 26465 89
imp 26466 89
imp 356 26467
imp 26468 89
imp 26469 89
all 26470
imp 26471 89
imp 26472 89
all 26473
imp 26474 89
imp 24977 386
imp 24979 191
imp 26477 89
imp 26476 26478
imp 26479 89
imp 26480 940
imp 26481 89
imp 26482 89
imp 26475 26483
imp 26484 89
imp 26485 89
all 26486
imp 26487 89
imp 26488 89
all 26489
imp 2033 3362
all 26491
imp 26492 89
imp 11059 26493
imp 26494 89
imp 26495 89
imp 356 26496
imp 26497 89
imp 26498 89
all 26499
imp 26500 89
imp 26501 89
all 26502
imp 26503 89
imp 25012 386
imp 25014 191
imp 26506 89
imp 26505 26507
imp 26508 89
imp 26509 514
imp 26510 89
imp 26511 89
imp 321 26512
imp 26513 89
imp 26514 89
all 26515
imp 26516 89
imp 26517 89
all 26518
imp 26519 89
imp 480 26520
all 26521
imp 26522 89
imp 2683 26523
imp 26524 89
imp 26525 89
imp 356 26526
imp 26527 89
imp 26528 89
all 26529
imp 26530 89
imp 26531 89
all 26532
imp 26533 89
imp 25055 386
imp 25057 191
imp 26536 89
imp 26535 26537
imp 26538 89
imp 26539 940
imp 26540 89
imp 26541 89
imp 26534 26542
imp 26543 89
imp 26544 89
all 26545
imp 26546 89
imp 26547 89
all 26548
imp 26549 89
imp 26504 26550
imp 564 3399
all 26552
imp 26553 89
imp 560 26554
imp 26555 89
imp 26556 89
imp 356 26557
imp 26558 89
imp 26559 89
all 26560
imp 26561 89
imp 26562 89
all 26563
imp 26564 89
imp 25092 386
imp 25094 191
imp 26567 89
imp 26566 26568
imp 26569 89
imp 26570 514
imp 26571 89
imp 26572 89
imp 321 26573
imp 26574 89
imp 26575 89
all 26576
imp 26577 89
imp 26578 89
all 26579
imp 26580 89
imp 703 26581
all 26582
imp 26583 89
imp 698 26584
imp 26585 89
imp 26586 89
imp 356 26587
imp 26588 89
imp 26589 89
all 26590
imp 26591 89
imp 26592 89
all 26593
imp 26594 89
imp 25158 386
imp 25160 191
imp 26597 89
imp 26596 26598
imp 26599 89
imp 26600 940
imp 26601 89
imp 26602 89
imp 26595 26603
imp 26604 89
imp 26605 89
all 26606
imp 26607 89
imp 26608 89
all 26609
imp 26610 89
imp 26565 26611
all 26612
imp 25182 386
imp 25184 191
imp 26615 89
imp 26614 26616
imp 26617 89
imp 26618 514
imp 26619 89
imp 26620 89
imp 321 26621
imp 26622 89
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
all 26627
imp 26628 89
imp 564 26629
all 26630
imp 26631 89
imp 560 26632
imp 26633 89
imp 26634 89
imp 356 26635
imp 26636 89
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
all 26641
imp 26642 89
imp 25218 386
imp 25220 191
imp 26645 89
imp 26644 26646
imp 26647 89
imp 26648 514
imp 26649 89
imp 26650 89
imp 321 26651
imp 26652 89
imp 26653 89
all 26654
imp 26655 89
imp 26656 89
all 26657
imp 26658 89
imp 703 26659
all 26660
imp 26661 89
imp 698 26662
imp 26663 89
imp 26664 89
imp 356 26665
imp 26666 89
imp 26667 89
all 26668
imp 26669 89
imp 26670 89
all 26671
imp 26672 89
imp 25280 386
imp 25282 191
imp 26675 89
imp 26674 26676
imp 26677 89
imp 26678 940
imp 26679 89
imp 26680 89
imp 26673 26681
imp 26682 89
imp 26683 89
all 26684
imp 26685 89
imp 26686 89
all 26687
imp 26688 89
imp 26643 26689
all 26690
all 26691
imp 25348 386
imp 25350 191
imp 26694 89
imp 26693 26695
imp 26696 89
imp 26697 514
imp 26698 89
imp 26699 89
imp 321 26700
imp 26701 89
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
all 26706
imp 26707 89
imp 564 26708
all 26709
imp 26710 89
imp 560 26711
imp 26712 89
imp 26713 89
imp 356 26714
imp 26715 89
imp 26716 89
all 26717
imp 26718 89
imp 26719 89
all 26720
imp 26721 89
imp 25428 386
imp 25430 191
imp 26724 89
imp 26723 26725
imp 26726 89
imp 26727 514
imp 26728 89
imp 26729 89
imp 321 26730
imp 26731 89
imp 26732 89
all 26733
imp 26734 89
imp 26735 89
all 26736
imp 26737 89
imp 703 26738
all 26739
imp 26740 89
imp 698 26741
imp 26742 89
imp 26743 89
imp 356 26744
imp 26745 89
imp 26746 89
all 26747
imp 26748 89
imp 26749 89
all 26750
imp 26751 89
imp 25508 386
imp 25510 191
imp 26754 89
imp 26753 26755
imp 26756 89
imp 26757 940
imp 26758 89
imp 26759 89
imp 26752 26760
imp 26761 89
imp 26762 89
all 26763
imp 26764 89
imp 26765 89
all 26766
imp 26767 89
imp 26722 26768
all 26769
all 26770
all 26771
spec 956 112 3264
spec 26772 17 26773
spec 26692 0 26774
spec 26613 5 26775
spec 26551 1 26776
mp 26336 26777 3264
= 18 1
= 13 16974
imp 2709 26523
imp 26781 89
imp 26782 89
imp 356 26783
imp 26784 89
imp 26785 89
all 26786
imp 26787 89
imp 26788 89
all 26789
imp 26790 89
imp 26791 191
spec 26792 5 3264
mp 26475 26793 3264
subst 1174 5 0 26794 3619
= 2 16974
mp 26477 3264 3264
intro 26797
intro 26798
mp 26479 3264 26799
intro 26800
dne 26801
mp 24979 26802 25618
subst 11125 1 0 26803 11267
refl 16974
law 26805
subst 26796 0 1 26804 26806
subst 26780 0 5 26795 26807
subst 26779 16974 0 16976 26808
subst 5029 8 0 26809 3264
intro 26810
mp 939 3264 3264
intro 26812
intro 26813
mp 26481 3264 26814
intro 26815
dne 26816
mp 939 26811 26817
intro 26818
mp 26480 3264 3264
intro 26820
intro 26821
mp 26481 3264 26822
intro 26823
dne 26824
mp 26480 26819 26825
intro 26826
mp 26482 3264 3264
intro 26828
intro 26829
mp 26484 3264 26830
intro 26831
dne 26832
mp 26482 26827 26833
intro 26834
mp 26475 3264 3264
intro 26836
intro 26837
mp 26484 3264 26838
intro 26839
dne 26840
mp 26475 26835 26841
intro 26842
mp 26485 26843 3264
mp 14254 3264 26844
intro 26845
gen 26846
mp 26487 3264 26847
intro 26848
dne 26849
mp 2433 3264 26850
intro 26851
gen 26852
mp 26490 26778 26853
intro 26854
dne 26855
intro 26856
gen 26857
intro 26858
gen 26859
mp 26340 26461 26860
gen 26861
gen 26862
mp 1125 26322 26863
intro 26864
mp 373 3264 3264
intro 26866
intro 26867
mp 1048 3264 26868
intro 26869
dne 26870
mp 373 18476 26871
intro 26872
mp 1046 3264 3264
intro 26874
intro 26875
mp 1048 3264 26876
intro 26877
dne 26878
mp 1046 26873 26879
intro 26880
mp 1049 3264 3264
intro 26882
intro 26883
mp 1051 3264 26884
intro 26885
dne 26886
mp 1049 26881 26887
intro 26888
mp 1042 3264 3264
intro 26890
intro 26891
mp 1051 3264 26892
intro 26893
dne 26894
mp 1042 26889 26895
intro 26896
mp 1052 26897 3264
mp 89 3264 26898
intro 26899
gen 26900
mp 1054 3264 26901
intro 26902
dne 26903
intro 26904
gen 26905
gen 26906
gen 26907
mp 1059 26865 26908
intro 26909
imp 13644 89
imp 13677 13889
imp 26912 89
imp 26913 89
imp 13672 26914
imp 26915 89
imp 26916 89
all 26917
imp 26918 89
imp 26919 89
all 26920
imp 26921 89
= 497 25708
imp 26923 89
all 26924
imp 26925 89
+ 25713 18
= 127 26927
imp 26928 89
all 26929
imp 26930 89
imp 26931 89
imp 26926 26932
imp 26933 89
imp 26934 89
imp 13677 26935
imp 26936 89
imp 26937 89
imp 25706 26938
imp 26939 89
imp 26940 89
all 26941
imp 26942 89
imp 26943 89
all 26944
spec 668 112 3264
mp 25736 26946 25738
imp 8602 14177
imp 26948 89
imp 26949 89
imp 356 26950
imp 26951 89
imp 26952 89
all 26953
imp 26954 89
imp 26955 89
all 26956
imp 26957 89
imp 12611 386
imp 12614 191
imp 26960 89
imp 26959 26961
imp 26962 89
= 225 8
imp 26964 89
imp 26963 26965
imp 26966 89
imp 26967 89
imp 26958 26968
imp 26969 89
imp 26970 89
all 26971
imp 26972 89
imp 26973 89
all 26974
imp 26975 89
imp 4451 14191
imp 26977 89
imp 26978 89
imp 356 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
imp 26984 89
all 26985
imp 26986 89
imp 12686 386
imp 12689 191
imp 26989 89
imp 26988 26990
imp 26991 89
= 682 8
imp 26993 89
imp 26992 26994
imp 26995 89
imp 26996 89
imp 26987 26997
imp 26998 89
imp 26999 89
all 27000
imp 27001 89
imp 27002 89
all 27003
imp 27004 89
imp 4327 14177
imp 27006 89
imp 27007 89
imp 356 27008
imp 27009 89
imp 27010 89
all 27011
imp 27012 89
imp 27013 89
all 27014
imp 27015 89
= 225 25
imp 27017 89
imp 26963 27018
imp 27019 89
imp 27020 89
imp 27016 27021
imp 27022 89
imp 27023 89
all 27024
imp 27025 89
spec 27003 5 3264
spec 27024 1 3264
= 225 349
imp 27029 89
all 27030
imp 27031 89
imp 27032 89
imp 347 27033
imp 27034 89
= 472 506
imp 27036 89
all 27037
imp 27038 89
imp 27039 89
imp 504 27040
imp 27041 89
imp 27042 89
imp 3980 27043
imp 27044 89
imp 27045 89
imp 10333 27046
imp 27047 89
imp 27048 89
all 27049
imp 27050 89
imp 27051 89
all 27052
imp 27053 89
imp 480 27054
all 27055
imp 27056 89
imp 25834 27057
imp 27058 89
imp 27059 89
imp 27035 27060
imp 27061 89
imp 27062 89
all 27063
imp 27064 89
spec 13670 112 3264
imp 808 16067
imp 27067 89
imp 27068 89
imp 10322 27069
imp 27070 89
imp 27071 89
all 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
imp 703 27077
all 27078
imp 27079 89
imp 25706 27080
imp 27081 89
imp 27082 89
imp 16041 27083
imp 27084 89
spec 27063 17 3264
mp 16041 3264 3264
imp 3980 16093
imp 27088 89
imp 27089 89
imp 10559 27090
imp 27091 89
imp 27092 89
all 27093
imp 27094 89
imp 27095 89
all 27096
imp 27097 89
imp 11936 27098
spec 27099 1 3264
mp 11366 27100 25911
intro 27101
gen 27102
mp 27079 25887 27103
intro 27104
mp 27082 27087 27105
intro 27106
mp 27085 27086 27107
intro 27108
mp 27065 27066 27109
intro 27110
mp 13672 3264 27111
mp 13677 3264 3264
spec 25965 8 25997
mp 25936 27114 3264
mp 26934 27115 3264
mp 13888 27113 27116
intro 27117
mp 26913 27112 27118
intro 27119
mp 26916 27028 27120
intro 27121
mp 27026 27027 27122
intro 27123
intro 27124
mp 26934 3264 3264
intro 27126
intro 27127
mp 26936 3264 27128
intro 27129
dne 27130
mp 26934 27125 27131
intro 27132
intro 27113
intro 27134
mp 26936 3264 27135
intro 27136
dne 27137
mp 13677 27133 27138
intro 27139
mp 26937 3264 3264
intro 27141
intro 27142
mp 26939 3264 27143
intro 27144
dne 27145
mp 26937 27140 27146
intro 27147
mp 26939 3264 26034
intro 27149
dne 27150
mp 25706 27148 27151
intro 27152
mp 26940 27153 3264
mp 27005 3264 27154
intro 27155
gen 27156
mp 26942 3264 27157
intro 27158
dne 27159
mp 26976 3264 27160
intro 27161
gen 27162
mp 26945 26947 27163
intro 27164
dne 27165
intro 27166
mp 669 3264 3264
intro 27168
intro 27169
mp 671 3264 27170
intro 27171
dne 27172
mp 669 27167 27173
intro 27174
mp 671 3264 26064
intro 27176
dne 27177
mp 560 27175 27178
intro 27179
mp 672 3264 3264
intro 27181
intro 27182
mp 674 3264 27183
intro 27184
dne 27185
mp 672 27180 27186
intro 27187
mp 674 3264 16786
intro 27189
dne 27190
mp 356 27188 27191
intro 27192
mp 675 27193 3264
mp 26922 3264 27194
intro 27195
gen 27196
mp 677 3264 27197
intro 27198
dne 27199
mp 26911 3264 27200
intro 27201
gen 27202
mp 680 3264 27203
intro 27204
dne 27205
intro 27206
gen 27207
gen 27208
gen 27209
gen 27210
gen 27211
mp 957 26910 27212
intro 27213
spec 26117 0 26160
mp 369 27215 3264
mp 356 27216 3264
intro 27217
mp 527 3264 3264
intro 27219
intro 27220
mp 529 3264 27221
intro 27222
dne 27223
mp 527 27218 27224
intro 27225
mp 529 3264 26175
intro 27227
dne 27228
mp 369 27226 27229
intro 27230
mp 530 3264 3264
intro 27232
intro 27233
mp 532 3264 27234
intro 27235
dne 27236
mp 530 27231 27237
intro 27238
mp 532 3264 16786
intro 27240
dne 27241
mp 356 27239 27242
intro 27243
mp 533 27244 3264
mp 14254 3264 27245
intro 27246
gen 27247
mp 535 3264 27248
intro 27249
dne 27250
mp 2433 3264 27251
intro 27252
gen 27253
mp 538 3264 27254
intro 27255
dne 27256
intro 27257
gen 27258
gen 27259
gen 27260
gen 27261
mp 544 27214 27262
intro 27263
+ 1650 17
= 27265 225
imp 27266 89
all 27267
imp 27268 89
imp 27269 89
imp 312 27270
imp 27271 89
+ 19308 112
= 27273 682
imp 27274 89
all 27275
imp 27276 89
imp 27277 89
imp 16257 27278
imp 27279 89
+ 19308 5
= 27281 682
imp 27282 89
all 27283
imp 27284 89
imp 27285 89
imp 16313 27286
imp 27287 89
imp 27288 10169
imp 27280 27289
+ 19320 17
= 27291 699
imp 27292 89
all 27293
imp 27294 89
imp 27295 89
imp 16169 27296
imp 27297 89
= 7 16165
imp 27299 89
all 27300
imp 27301 89
+ 19320 5
= 27303 699
imp 27304 89
all 27305
imp 27306 89
imp 27307 89
imp 27302 27308
imp 27309 89
imp 27310 104
imp 27298 27311
all 27312
= 252 472
imp 27314 89
all 27315
imp 27316 89
imp 27317 89
imp 250 27318
imp 27319 89
= 264 472
imp 27321 89
all 27322
imp 27323 89
imp 27324 89
imp 263 27325
imp 27326 89
imp 27327 104
imp 27320 27328
all 27329
all 27330
spec 276 127 3264
spec 27331 278 27332
spec 27313 5 27333
spec 27290 1 27334
imp 16321 27288
+ 19342 5
= 27337 699
imp 27338 89
all 27339
imp 27340 89
imp 27341 89
imp 1693 27342
imp 27343 89
imp 1702 27344
all 27345
= 472 285
imp 27347 89
all 27348
imp 27349 89
imp 27350 89
imp 283 27351
imp 27352 89
= 294 472
imp 27354 89
all 27355
imp 27356 89
imp 27357 89
imp 283 27358
imp 27359 89
imp 27353 27360
all 27361
all 27362
spec 305 127 3264
spec 27363 112 27364
spec 27346 17 27365
spec 27336 5 27366
mp 321 27367 3264
mp 27272 27335 27368
spec 27336 1 27366
mp 333 27370 3264
mp 23781 27369 27371
intro 27372
intro 27373
gen 27374
gen 27375
gen 27376
gen 27377
gen 27378
mp 340 27264 27379
intro 27380
mp 291 3264 23831
intro 27382
dne 27383
mp 283 3264 27384
spec 27267 1 3264
= 23843 1
subst 27387 285 127 19058 23850
mp 295 27386 27388
intro 27389
mp 27269 3264 27390
intro 27391
gen 27392
mp 288 19051 27393
intro 27394
dne 27395
mp 298 27385 27396
intro 27397
intro 27398
gen 27399
gen 27400
gen 27401
gen 27402
mp 306 27381 27403
intro 27404
imp 236 89
all 27406
= 232 23985
= 8277 6481
imp 27409 12504
= 8361 13
= 225 5
imp 27411 27412
all 27413
spec 46 112 3264
spec 27414 17 27415
spec 27410 231 27416
+ 22830 127
= 27418 1
+ 22373 112
+ 22830 112
= 27420 27421
imp 1505 10169
imp 121 27423
spec 214 5 3264
spec 27424 1 27425
= 357 226
imp 27427 89
all 27428
imp 27429 89
= 224 683
imp 27431 89
all 27432
imp 27433 89
+ 1801 112
= 27435 682
+ 22373 127
= 27437 682
imp 27438 204
imp 27436 27439
imp 27434 27440
= 880 2668
imp 27442 89
all 27443
imp 27444 89
+ 684 127
= 27446 699
* 683 1
+ 27448 225
= 27449 699
imp 27450 204
imp 27447 27451
imp 27445 27452
all 27453
= 4601 3935
imp 27455 89
all 27456
imp 27457 89
+ 2669 225
= 27459 472
* 2668 1
+ 27461 17
= 27462 472
imp 27463 204
imp 27460 27464
imp 27458 27465
all 27466
all 27467
+ 3936 112
= 27469 376
* 3935 1
+ 27471 17
= 27472 376
imp 27473 204
imp 27470 27474
imp 3055 27475
all 27476
all 27477
all 27478
= 232 381
= 235 381
imp 27481 204
imp 27480 27482
imp 230 27483
all 27484
all 27485
all 27486
all 27487
spec 244 225 3264
spec 27488 127 27489
spec 27479 17 27490
spec 27468 112 27491
spec 27454 1 27492
spec 27441 5 27493
mp 27430 27494 3264
mp 236 27495 3264
mp 233 27496 3264
mp 108 27426 27497
= 880 683
imp 27499 89
all 27500
imp 27501 89
= 27418 682
= 27420 682
imp 27504 1505
imp 27503 27505
imp 27502 27506
= 4601 2668
imp 27508 89
all 27509
imp 27510 89
+ 684 225
= 27512 699
+ 27448 127
= 27514 699
imp 27515 204
imp 27513 27516
imp 27511 27517
all 27518
= 4751 3935
imp 27520 89
all 27521
imp 27522 89
+ 2669 682
= 27524 472
imp 27525 27464
imp 27523 27526
all 27527
all 27528
spec 27479 112 27490
spec 27529 17 27530
spec 27519 5 27531
spec 27507 1 27532
mp 230 27533 3264
mp 233 27534 3264
mp 236 27535 3264
mp 204 27498 27536
subst 1174 5 1 27537 3619
subst 11125 1 5 27538 11267
refl 23985
law 27540
subst 27422 5 1 27539 27541
= 1 27435
refl 235
law 27544
subst 27543 235 225 3264 27545
subst 6365 235 23985 27542 27546
subst 27419 225 23985 27547 3264
mp 27408 27417 27548
mp 11846 3264 27549
intro 27550
gen 27551
mp 27407 3264 27552
intro 27553
dne 27554
mp 37 3264 27555
intro 27556
gen 27557
mp 255 3264 27558
intro 27559
dne 27560
intro 27561
mp 268 3264 3264
intro 27563
intro 27564
mp 270 3264 27565
intro 27566
dne 27567
mp 268 27562 27568
intro 27569
mp 270 3264 15160
intro 27571
dne 27572
mp 263 27570 27573
intro 27574
mp 271 27575 3264
intro 27576
mp 256 3264 3264
intro 27578
intro 27579
mp 258 3264 27580
intro 27581
dne 27582
mp 256 27577 27583
intro 27584
mp 258 3264 15168
intro 27586
dne 27587
mp 250 27585 27588
intro 27589
mp 259 27590 3264
intro 27591
intro 27592
gen 27593
gen 27594
gen 27595
gen 27596
mp 277 27405 27597
intro 27598
s 27418
+ 27600 1
= 27601 27418
imp 27602 89
all 27603
imp 27604 89
spec 181 232 3264
+ 27435 1
= 27607 27418
imp 27608 89
all 27609
imp 27610 89
= 27601 27435
imp 27612 89
all 27613
imp 27614 89
+ 25692 225
s 27616
+ 27617 1
* 683 17
+ 27619 127
= 27618 27620
imp 27621 89
all 27622
imp 27623 89
+ 27620 1
= 27625 5
imp 27626 89
all 27627
imp 27628 89
= 27618 5
imp 27630 89
all 27631
imp 27632 89
imp 27629 27633
imp 27624 27634
* 2668 127
+ 27636 682
s 27637
+ 27638 1
= 27639 17
imp 27640 89
all 27641
imp 27642 89
= 27639 5
imp 27644 89
all 27645
imp 27646 89
imp 108 27647
imp 27643 27648
all 27649
s 232
spec 125 27651 3264
spec 27650 235 27652
spec 27635 232 27653
+ 22830 226
+ 27655 1
= 27656 27435
imp 27657 89
all 27658
imp 27659 89
= 27601 27655
imp 27661 89
all 27662
imp 27663 89
+ 25692 683
= 27618 27665
imp 27666 89
all 27667
imp 27668 89
+ 27665 1
= 27670 5
imp 27671 89
all 27672
imp 27673 89
imp 27674 27633
imp 27669 27675
spec 27650 24021 27652
spec 27676 235 27677
+ 22830 223
+ 27679 1
= 27680 27655
imp 27681 89
all 27682
imp 27683 89
= 27601 27679
imp 27685 89
all 27686
imp 27687 89
+ 25692 226
= 27618 27689
imp 27690 89
all 27691
imp 27692 89
+ 27689 1
= 27694 5
imp 27695 89
all 27696
imp 27697 89
imp 27698 27633
imp 27693 27699
+ 231 246
spec 27650 27701 27652
spec 27700 24021 27702
= 27651 27701
= 27600 1
imp 27705 27633
spec 110 27651 3264
spec 27706 27701 27707
= 1 27679
addS 231 112
law 27710
refl 27701
law 27712
subst 27709 27701 27651 27711 27713
mp 27704 27708 27714
mp 27688 27703 27715
+ 22830 1
= 27717 22830
imp 27718 89
all 27719
imp 27720 89
+ 25692 1
= 27722 25692
imp 27723 89
all 27724
imp 27725 89
= 880 5
imp 27727 89
all 27728
imp 27729 89
+ 25692 5
= 27694 27731
imp 27732 89
all 27733
imp 27734 89
imp 27730 27735
imp 27726 27736
+ 27636 1
= 27738 27636
imp 27739 89
all 27740
imp 27741 89
+ 27636 17
+ 27743 1
+ 27636 5
= 27744 27745
imp 27746 89
all 27747
imp 27748 89
imp 108 27749
imp 27742 27750
all 27751
+ 10351 1
= 27753 112
imp 27754 89
all 27755
imp 27756 89
+ 10351 17
+ 27758 1
= 27759 135
imp 27760 89
all 27761
imp 27762 89
imp 108 27763
imp 27757 27764
all 27765
all 27766
spec 144 231 3264
spec 27767 231 27768
spec 27752 246 27769
spec 27737 223 27770
spec 92 231 3264
mp 27721 27771 27772
mp 230 27773 3264
mp 27684 27716 27774
mp 27664 27678 27775
+ 1801 1
= 27777 27435
imp 27778 89
all 27779
imp 27780 89
= 27656 1801
imp 27782 89
all 27783
imp 27784 89
= 27670 27619
imp 27786 89
all 27787
imp 27788 89
+ 27619 1
= 27790 5
imp 27791 89
all 27792
imp 27793 89
imp 27794 27674
imp 27789 27795
+ 27636 2668
+ 27797 1
= 27798 17
imp 27799 89
all 27800
imp 27801 89
= 27798 5
imp 27803 89
all 27804
imp 27805 89
imp 108 27806
imp 27802 27807
all 27808
spec 125 24021 3264
spec 27809 234 27810
spec 27796 235 27811
* 226 168
+ 27813 1
= 27814 1801
imp 27815 89
all 27816
imp 27817 89
= 27656 27813
imp 27819 89
all 27820
imp 27821 89
* 683 246
= 27670 27823
imp 27824 89
all 27825
imp 27826 89
+ 27823 1
= 27828 5
imp 27829 89
all 27830
imp 27831 89
imp 27832 27674
imp 27827 27833
spec 27809 24017 27810
spec 27834 234 27835
= 24021 24017
= 27655 1
imp 27838 27674
spec 110 24021 3264
spec 27839 24017 27840
= 1 27813
mulS 223 5
law 27843
refl 24017
law 27845
subst 27842 24017 24021 27844 27846
mp 27837 27841 27847
mp 27822 27836 27848
= 880 226
imp 27850 89
all 27851
imp 27852 89
= 4601 683
imp 27854 89
all 27855
imp 27856 89
= 27828 684
imp 27858 89
all 27859
imp 27860 89
imp 9935 27861
imp 27857 27862
= 4751 2668
imp 27864 89
all 27865
imp 27866 89
* 2668 17
+ 27868 1
= 27869 2669
imp 27870 89
all 27871
imp 27872 89
imp 108 27873
imp 27867 27874
all 27875
= 4681 112
imp 27877 89
all 27878
imp 27879 89
+ 16609 1
= 27881 148
imp 27882 89
all 27883
imp 27884 89
imp 108 27885
imp 27880 27886
all 27887
all 27888
spec 157 223 3264
spec 27889 223 27890
spec 27876 6 27891
spec 27863 1 27892
spec 92 223 3264
mp 27853 27893 27894
mp 186 27895 3264
mp 27818 27849 27896
mp 27785 27812 27897
= 235 235
spec 27779 17 3264
mp 27899 27900 27545
intro 27901
mp 27781 27898 27902
mp 27660 27776 27903
mp 27615 27654 27904
= 235 232
= 27435 1
imp 27907 27629
spec 110 235 3264
spec 27908 232 27909
= 1 27418
refl 232
law 27912
subst 27911 232 225 3264 27913
subst 27907 225 232 27914 3264
mp 27906 27910 27915
mp 27611 27905 27916
mp 27605 27606 27917
intro 27918
imp 204 89
spec 221 1 3264
spec 220 5 27921
mp 27920 27922 3264
mp 186 27919 27923
intro 27924
dne 27925
intro 27926
intro 27927
intro 27928
gen 27929
gen 27930
gen 27931
gen 27932
gen 27933
gen 27934
mp 245 27599 27935
intro 27936
imp 1513 1505
spec 206 5 3264
spec 27938 1 27939
mp 200 27940 3264
mp 204 15133 27941
spec 24330 1 24331
mp 104 27943 15143
mp 108 3264 27944
intro 27945
mp 15132 27942 27946
intro 27947
gen 27948
gen 27949
mp 222 27937 27950
intro 27951
spec 14564 1 14565
spec 14579 5 27953
mp 108 15092 3264
mp 187 27955 3264
mp 186 27954 27956
mp 204 27957 3264
mp 18462 18463 27958
intro 27959
dne 27960
intro 27961
intro 27962
gen 27963
gen 27964
mp 215 27952 27965
intro 27966
mp 192 23740 3264
= 224 112
imp 27969 89
all 27970
imp 27971 89
spec 27970 1 3264
+ 223 5
= 27974 1
= 1 133
refl 135
law 27977
subst 27976 135 17 3264 27978
subst 966 17 135 27979 5778
= 27974 128
+ 51 6481
+ 112 193
+ 127 6
= 1 27984
= 27984 1
+ 127 6406
= 27987 1
+ 51 6547
= 27989 341
spec 8278 1 8279
refl 6392
law 27992
subst 27990 113 6481 27991 27993
+ 127 341
+ 51 128
= 27995 27996
spec 20127 51 20128
spec 27997 1 27998
subst 27988 6392 27982 27994 27999
= 27984 128
refl 27983
law 28002
subst 28001 193 341 22244 28003
subst 27986 6391 27982 28000 28004
subst 27985 27983 27982 28005 28003
+ 19875 5
= 28007 1
+ 19875 1
= 28009 27996
spec 6410 112 6411
spec 28010 1 28011
subst 28008 6392 27982 27994 28012
= 27974 13
refl 357
law 28015
subst 28014 246 6380 20705 28016
subst 27975 6404 27982 28013 28017
subst 27975 27982 27983 28006 28018
subst 27981 193 5 22979 28019
subst 27975 135 17 27980 28020
mp 14574 27973 28021
intro 28022
mp 27972 3264 28023
intro 28024
gen 28025
mp 196 27968 28026
intro 28027
dne 28028
mp 14577 3264 28029
intro 28030
= 112 113
= 1 6490
refl 6488
law 28034
subst 28033 6488 17 6494 28035
subst 28032 0 1 23747 28036
subst 5029 25 5 3264 28037
mp 37 3264 28038
intro 28039
dne 28040
mp 14577 3264 28041
intro 28042
mp 192 28031 28043
intro 28044
dne 28045
mp 14577 3264 28046
intro 28047
gen 28048
mp 107 3264 28049
intro 28050
dne 28051
intro 28052
intro 28053
gen 28054
gen 28055
mp 211 27967 28056
intro 28057
= 8 168
imp 28059 89
all 28060
imp 28061 89
imp 14961 28062
all 28063
imp 206 28064
all 28065
imp 97 89
imp 28067 24099
all 28068
ind 206
mp 97 3264 17009
intro 28071
dne 28072
intro 28073
gen 28074
mp 28069 28070 28075
= 25 246
imp 28077 89
all 28078
imp 28079 89
spec 175 1 3264
spec 174 17 28081
imp 24160 1568
spec 28083 1 3264
= 224 6
imp 28085 89
all 28086
imp 28087 89
imp 1735 28088
spec 175 17 3264
spec 28089 1 28090
mp 121 28091 3264
subst 14561 193 5 22979 28092
mp 14577 3264 28093
intro 28094
mp 1513 28084 28095
mp 1505 28082 28096
subst 24156 193 5 22979 28097
mp 28080 3264 28098
intro 28099
gen 28100
mp 196 27968 28101
intro 28102
dne 28103
mp 28062 3264 28104
intro 28105
spec 97 6 3264
subst 24082 0 1 23747 28107
mp 28062 3264 28108
intro 28109
mp 192 28106 28110
intro 28111
dne 28112
intro 28113
gen 28114
intro 28115
gen 28116
mp 28066 28076 28117
mp 207 28058 28118
intro 28119
= 193 0
imp 28121 89
= 6 193
imp 28123 89
all 28124
imp 28125 89
imp 28122 28126
imp 198 28127
all 28128
imp 15521 89
= 0 193
imp 28131 89
all 28132
imp 28133 89
imp 28130 28134
ind 198
mp 15521 3264 15533
intro 28137
dne 28138
intro 28139
mp 28135 28136 28140
= 193 193
spec 28124 1 3264
refl 193
law 28144
mp 28142 28143 28145
intro 28146
intro 28147
intro 28148
gen 28149
mp 28129 28141 28150
mp 199 28120 28151
intro 28152
mp 186 27954 3264
spec 110 1 3264
spec 109 5 28155
mp 11125 28156 15213
mp 204 28154 28157
mp 18462 18463 28158
intro 28159
intro 28160
gen 28161
gen 28162
mp 190 28153 28163
intro 28164
nz 1
law 28166
+ 5 193
= 28168 22201
+ 1 6
= 28170 16977
= 6 0
imp 28171 28172
+ 1 168
= 28174 13
= 168 5
imp 28175 28176
all 28177
spec 46 193 3264
spec 28178 0 28179
spec 28173 5 28180
+ 17 6
= 28182 1
= 1 6488
refl 22201
law 28185
subst 28184 22201 5 22205 28186
subst 22181 5 22201 28187 3264
+ 17 6406
= 28189 1
+ 17 341
= 28191 22190
spec 19975 51 19976
spec 28192 1 28193
subst 28190 6408 22178 22188 28194
= 28182 25
refl 28168
law 28197
subst 28196 193 341 22244 28198
subst 28183 21160 22178 28195 28199
subst 28183 22178 7 22220 28200
subst 28183 7 22201 28188 28201
mp 28169 28181 28202
mp 28121 28167 28203
mp 89 3264 28204
intro 28205
gen 28206
mp 179 3264 28207
intro 28208
dne 28209
intro 28210
gen 28211
mp 182 28165 28212
intro 28213
spec 24438 1 3264
+ 246 5
= 28216 193
= 1 135
refl 25
law 28219
subst 28218 25 5 3264 28220
subst 1174 5 25 28221 3619
= 28216 1
+ 51 42
s 25
= 1 16266
= 16266 1
+ 42 51
+ 9190 51
= 28229 1
+ 1 6378
spec 21161 17 21163
+ 1 6480
+ 5 6485
= 28234 8
refl 28233
law 28236
subst 28235 6480 6378 6484 28237
+ 9190 1
= 28239 19973
spec 22 17 19678
spec 28240 51 28241
subst 28230 28233 28231 28238 28242
subst 28230 28231 28224 28232 28243
s 42
= 1 28229
+ 42 0
s 28247
+ 9190 0
s 28249
= 28250 193
add0 42
law 28252
refl 28248
law 28254
subst 28251 28247 42 28253 28255
addS 42 0
law 28257
subst 28230 28248 28245 28256 28258
refl 28228
law 28260
subst 28246 28228 28245 28259 28261
= 16266 193
refl 28225
law 28264
subst 28263 25 42 9225 28265
subst 28227 28245 28228 28262 28266
subst 28227 28228 28224 28244 28267
subst 28226 28225 28224 28268 28265
+ 6380 5
= 28270 1
+ 51 135
= 28272 341
refl 22190
law 28274
subst 28273 25 42 9225 28275
spec 6405 1 6412
subst 28271 22190 28224 28276 28277
= 28216 13
refl 169
law 28280
subst 28279 168 6378 6504 28281
subst 28223 22189 28224 28278 28282
subst 28223 28224 28225 28269 28283
subst 28217 25 5 28222 28284
mp 170 28215 28285
intro 28286
mp 24440 3264 28287
intro 28288
gen 28289
mp 107 3264 28290
intro 28291
dne 28292
intro 28293
gen 28294
gen 28295
mp 176 28214 28296
intro 28297
spec 130 1 3264
+ 113 5
= 28300 18
= 6548 113
= 6547 112
imp 28302 28303
= 17925 8
= 17924 5
imp 28305 28306
all 28307
spec 40 113 3264
spec 28308 17 28309
spec 28304 5 28310
+ 6547 17
= 28312 1
+ 1 9190
+ 133 5
= 1 28315
= 28315 1
+ 9485 5
= 28318 1
+ 5 6481
spec 32 112 19991
+ 17 6547
= 28322 25
refl 19973
law 28324
subst 28323 113 6481 27991 28325
+ 9485 1
+ 17 128
= 28327 28328
spec 19637 112 19638
spec 28329 1 28330
subst 28319 19973 28320 28326 28331
subst 28319 28320 28314 28321 28332
= 28315 13
refl 159
law 28335
subst 28334 135 9190 9510 28336
subst 28317 28239 28314 28333 28337
subst 28316 159 28314 28338 28336
+ 6481 5
+ 5 127
+ 28341 17
= 28342 1
+ 1 135
+ 5 133
= 28345 8
refl 28344
law 28347
subst 28346 135 9190 9510 28348
+ 28341 1
= 28350 6395
spec 22 112 19678
spec 28351 5 28352
subst 28343 28344 28314 28349 28353
= 28312 42
refl 28300
law 28356
subst 28355 113 6481 27991 28357
subst 28313 28340 28314 28354 28358
subst 28313 28314 159 28339 28359
subst 28313 159 18 3264 28360
mp 28301 28311 28361
mp 114 28299 28362
intro 28363
mp 132 3264 28364
intro 28365
gen 28366
mp 162 3264 28367
intro 28368
dne 28369
intro 28370
gen 28371
gen 28372
gen 28373
mp 167 28298 28374
intro 28375
+ 8104 1
= 28377 146
imp 28378 89
all 28379
imp 28380 89
+ 8114 1
= 28382 8104
imp 28383 89
all 28384
imp 28385 89
+ 8166 990
+ 8104 28387
= 28388 146
spec 28384 28387 3264
+ 8297 64
+ 8114 28391
= 28392 6584
= 1 19525
refl 1655
law 28395
subst 28394 1655 127 3264 28396
subst 2392 127 1655 28397 12511
* 19525 5
+ 8297 28399
+ 8114 28400
* 19525 1
= 28401 28402
= 1 6547
refl 113
law 28405
subst 28404 113 17 3264 28406
subst 966 17 113 28407 5778
= 28401 1
+ 8166 2870
+ 8180 28410
+ 64 28411
* 1655 113
* 19525 6547
= 1 28414
= 28414 1
+ 5 225
* 28417 6481
+ 17 682
* 28419 28341
= 28420 1
+ 64 8166
+ 8180 2870
+ 28422 28423
+ 8384 8297
+ 8182 9560
+ 28425 28426
= 28427 1
+ 8166 28423
+ 64 28429
+ 8297 28426
+ 8384 28431
= 28432 20369
+ 8297 19607
+ 8182 21643
= 28434 28435
spec 22652 8180 22653
spec 28436 2870 28437
refl 28430
law 28439
subst 28433 28429 28411 28438 28440
+ 28425 1
+ 8384 21643
= 28442 28443
spec 20475 8166 20476
spec 28444 28423 28445
subst 28428 28430 28412 28441 28446
* 5 6481
* 225 6481
+ 28448 28449
* 17 28341
* 682 28341
+ 28451 28452
= 28453 1
+ 28422 28449
+ 28425 28452
= 28456 28442
= 28452 1
+ 975 8104
+ 2249 8114
= 28460 1
+ 8180 8104
+ 8182 8114
= 28463 19607
spec 8174 112 8175
refl 28462
law 28466
subst 28464 8104 2870 28465 28467
+ 1 8114
= 28460 28469
refl 28459
law 28471
subst 28470 975 8180 8192 28472
subst 28461 28462 28423 28468 28473
* 682 8
+ 2249 2251
= 28475 28476
* 699 8
+ 1947 1949
= 28478 28479
all 28480
spec 74 225 3264
spec 28481 1 28482
spec 28477 112 28483
subst 28458 28459 28423 28474 28484
refl 28455
law 28486
subst 28457 28449 28423 28485 28487
+ 1 28452
= 28453 28489
= 28451 1
+ 59 8166
+ 69 8297
= 28493 22490
refl 28492
law 28495
subst 28494 59 64 15326 28496
spec 19746 1 19747
spec 72 112 28498
subst 28491 28492 28422 28497 28499
refl 28450
law 28501
subst 28490 28448 28422 28500 28502
subst 28454 28455 28424 28488 28503
* 28419 1
+ 70 2251
= 28505 28506
* 135 1
+ 1345 59
= 28508 28509
all 28510
spec 80 5 3264
spec 28511 225 28512
spec 28507 6481 28513
subst 28421 28450 28424 28504 28514
subst 28421 28424 28412 28447 28515
* 28417 113
* 28419 6547
= 28518 28505
refl 28517
law 28520
subst 28519 113 6481 27991 28521
* 1 6547
= 28414 28523
spec 9294 5 9295
refl 28413
law 28526
subst 28524 1655 28417 28525 28527
subst 28416 28517 28418 28522 28528
subst 28416 28418 28412 28516 28529
subst 28415 28413 28412 28530 28527
+ 8180 8166
+ 64 28532
+ 2870 28533
+ 8182 8297
+ 8384 28535
+ 9560 28536
= 28537 1
+ 2870 28532
+ 64 28539
+ 9560 28535
+ 8384 28541
= 28542 20369
= 28541 1
+ 2870 8166
+ 8180 28545
+ 9560 8297
+ 8182 28547
= 28548 19607
+ 9560 1
+ 1 9560
= 28550 28551
spec 15 2870 3264
spec 28552 8166 28553
refl 28546
law 28555
subst 28549 28545 28410 28554 28556
+ 9560 19607
+ 8182 28550
= 28558 28559
+ 9590 8
+ 9590 1
+ 5 28562
= 28561 28563
all 28564
spec 34 2870 3264
spec 28565 8180 28566
spec 28560 8166 28567
subst 28544 28546 28411 28557 28568
refl 28540
law 28570
subst 28543 28539 28411 28569 28571
+ 9560 20369
+ 8384 28550
= 28573 28574
spec 28565 64 28566
spec 28575 28532 28576
subst 28538 28540 28412 28572 28577
* 1655 1
+ 8166 28579
+ 2870 28580
+ 9560 28400
= 28582 28550
= 28400 1
+ 64 8180
+ 8166 28585
+ 8384 8182
+ 8297 28587
= 28588 1
+ 8166 8180
+ 64 28590
+ 8297 8182
+ 8384 28592
= 28593 20369
spec 22491 8180 22492
refl 28591
law 28596
subst 28594 28590 28532 28595 28597
+ 8297 20369
= 28599 28443
spec 22652 64 22653
spec 28600 8180 28601
subst 28589 28591 28533 28598 28602
= 28400 21643
= 28399 1
* 28417 1
* 28419 5
= 28607 1
+ 59 975
+ 69 2249
= 28610 1
+ 64 975
+ 8384 2249
= 28613 20369
refl 28612
law 28615
subst 28614 975 8180 8192 28616
= 28610 20199
refl 28609
law 28619
subst 28618 59 64 15326 28620
subst 28611 28612 28585 28617 28621
spec 28507 1 28513
subst 28608 28609 28585 28622 28623
= 28399 64
refl 28579
law 28626
subst 28625 1655 28417 28525 28627
subst 28605 28606 28585 28624 28628
refl 28580
law 28630
subst 28604 28579 28585 28629 28631
subst 28584 28586 28533 28603 28632
refl 28581
law 28634
subst 28583 28580 28533 28633 28635
+ 1 28400
= 28401 28637
+ 8104 28580
refl 28639
law 28640
subst 28638 8104 2870 28465 28641
subst 28409 28581 28534 28636 28642
subst 28409 28534 28412 28578 28643
subst 28409 28412 28413 28531 28644
subst 28403 113 17 28408 28645
subst 28393 1655 127 28398 28646
mp 28389 28390 28647
intro 28648
mp 28386 3264 28649
intro 28650
gen 28651
mp 116 3264 28652
intro 28653
dne 28654
mp 28381 3264 28655
intro 28656
gen 28657
mp 131 3264 28658
intro 28659
dne 28660
intro 28661
intro 28662
gen 28663
gen 28664
gen 28665
gen 28666
mp 158 28376 28667
intro 28668
+ 15589 1
= 28670 133
imp 28671 89
all 28672
imp 28673 89
+ 682 127
+ 28675 1
= 28676 15589
imp 28677 89
all 28678
imp 28679 89
+ 15589 8
= 28681 133
spec 28678 8 3264
+ 28675 18
= 28684 6481
+ 19525 1
= 28684 28686
= 28684 1
+ 112 225
+ 5 28689
+ 1 28690
+ 1655 113
+ 19525 6547
= 1 28693
= 28693 1
+ 28417 6481
+ 28419 28341
= 28697 1
+ 1 28689
+ 5 28699
spec 32 28689 19991
+ 225 6481
+ 5 28702
+ 682 28341
+ 17 28704
= 28705 25
= 28704 1
+ 1 15589
+ 5 28675
= 28709 8
spec 9294 112 9295
refl 28708
law 28712
subst 28710 15589 28689 28711 28713
+ 699 8
+ 5 4612
= 28715 28716
all 28717
spec 34 225 3264
spec 28718 1 28719
spec 9181 112 28720
subst 28707 28708 28699 28714 28721
refl 28703
law 28723
subst 28706 28702 28699 28722 28724
+ 28419 1
+ 17 4596
= 28726 28727
spec 19637 225 19638
spec 28728 6481 28729
subst 28698 28703 28700 28725 28730
subst 28698 28700 28691 28701 28731
+ 28417 113
+ 28419 6547
= 28734 28726
refl 28733
law 28736
subst 28735 113 6481 27991 28737
+ 1 6547
= 28693 28739
refl 28692
law 28741
subst 28740 1655 28417 28525 28742
subst 28695 28733 28696 28738 28743
subst 28695 28696 28691 28732 28744
subst 28694 28692 28691 28745 28742
+ 28689 13
+ 127 682
+ 28748 19687
= 28749 1
+ 1 28417
+ 112 28751
+ 5 28419
+ 127 28753
= 28754 1
+ 112 28417
+ 1 28756
+ 127 28419
+ 5 28758
= 28759 8
+ 127 25
= 28761 28328
spec 20127 5 20128
spec 28762 225 28763
refl 28757
law 28765
subst 28760 28756 28690 28764 28766
spec 6396 28417 20135
subst 28755 28757 28691 28767 28768
+ 225 13
+ 112 28770
+ 682 19687
+ 127 28772
= 28773 128
= 28772 1
+ 1 1655
+ 5 19525
= 28777 8
refl 28776
law 28779
subst 28778 1655 28417 28525 28780
spec 9181 5 28720
subst 28775 28776 28751 28781 28782
refl 28771
law 28784
subst 28774 28770 28751 28783 28785
+ 28748 1
+ 127 4596
= 28787 28788
+ 1655 1
= 28790 20124
all 28791
spec 23 112 3264
spec 28792 225 28793
spec 28789 13 28794
subst 28750 28771 28752 28786 28795
subst 28750 28752 28691 28769 28796
+ 28689 8
+ 28748 18
= 28799 28787
refl 28798
law 28801
subst 28800 8 13 19933 28802
+ 1 18
= 28684 28804
refl 28681
law 28806
subst 28805 15589 28689 28711 28807
subst 28688 28798 28747 28803 28808
subst 28688 28747 28691 28797 28809
subst 28688 28691 28692 28746 28810
subst 28687 113 17 28408 28811
subst 28685 1655 127 28398 28812
mp 28682 28683 28813
intro 28814
mp 28680 3264 28815
intro 28816
gen 28817
mp 116 3264 28818
intro 28819
dne 28820
mp 28674 3264 28821
intro 28822
gen 28823
mp 131 3264 28824
intro 28825
dne 28826
intro 28827
intro 28828
gen 28829
gen 28830
gen 28831
gen 28832
mp 145 28669 28833
intro 28834
= 6394 17
spec 24353 8 3264
+ 225 18
= 28838 1
= 28838 13
= 1 17924
subst 28841 6547 112 3264 18050
subst 2242 112 6547 28842 6598
+ 1 28341
+ 17924 5
= 1 28845
= 28845 1
+ 18226 5
= 28848 1
+ 5 8277
spec 32 127 19991
+ 17 1655
= 28852 25
spec 8362 1 8363
refl 6395
law 28855
subst 28853 128 8277 28854 28856
+ 18226 1
+ 17 4587
= 28858 28859
spec 19637 127 19638
spec 28860 1 28861
subst 28849 6395 28850 28857 28862
subst 28849 28850 28844 28851 28863
= 28845 13
spec 8362 5 8363
refl 6548
law 28867
subst 28865 6547 28341 28866 28868
subst 28847 28350 28844 28864 28869
subst 28846 6548 28844 28870 28868
+ 127 13
+ 225 19687
= 28873 1
+ 5 17924
= 28875 8
refl 28739
law 28877
subst 28876 6547 28341 28866 28878
spec 9182 1 9183
spec 20126 5 28880
subst 28874 28739 28844 28879 28881
= 28838 4587
refl 6394
law 28884
subst 28883 8 13 19933 28885
subst 28839 28872 28844 28882 28886
subst 28839 28844 6548 28871 28887
subst 28840 6547 112 28843 28888
subst 28839 113 17 28408 28889
mp 28836 28837 28890
intro 28891
mp 24355 3264 28892
intro 28893
gen 28894
mp 116 3264 28895
intro 28896
dne 28897
mp 19194 3264 28898
intro 28899
gen 28900
mp 116 3264 28901
intro 28902
dne 28903
intro 28904
intro 28905
gen 28906
gen 28907
gen 28908
mp 126 28835 28909
intro 28910
= 22201 1
spec 106 0 3264
= 6488 1
subst 28914 5 1 3264 22205
mp 28912 28913 28915
intro 28916
intro 28917
gen 28918
gen 28919
mp 111 28911 28920
intro 28921
= 22226 193
spec 100 51 3264
= 1 6
subst 28925 193 341 22244 28145
subst 22230 341 193 28926 22228
mp 28923 28924 28927
intro 28928
gen 28929
mp 103 28922 28930
intro 28931
spec 95 1 3264
spec 3 1 3264
mp 3 28933 28934
intro 28935
gen 28936
mp 98 28932 28937
intro 28938
= 16977 1
spec 90 0 3264
mp 28940 28941 22234
intro 28942
gen 28943
mp 93 28939 28944
intro 28945
* 69 193
* 5 193
* 17 28948
= 28947 28949
imp 84 28950
all 28951
* 59 0
* 5 3318
= 28953 28954
ind 84
* 69 0
= 28957 1
= 24730 70
= 1 24738
mul0 1
law 28961
refl 3318
law 28963
subst 28960 3318 0 28962 28964
refl 24738
law 28966
subst 28959 0 3318 28965 28967
= 1 24730
mul0 5
law 28970
subst 28969 24738 0 28971 28967
subst 23741 24738 28954 28968 28972
mul0 59
law 28974
subst 28958 0 28954 28973 28975
mp 28955 28956 28976
* 1018 6
= 28978 1
+ 82 69
* 1018 5
+ 28981 1018
= 28982 1
+ 83 69
+ 22901 1018
= 28985 1
+ 59 5
* 17 28987
+ 69 17
* 112 28989
= 28990 1345
* 17 6
= 1 28992
mulS 5 1
law 28994
refl 28948
law 28996
subst 28993 28948 28987 28995 28997
refl 28988
law 28999
subst 28991 28987 28948 28998 29000
= 1 28990
+ 69 1
* 112 29003
+ 22901 1345
= 29004 29005
spec 20541 59 20542
spec 29006 5 29007
subst 29002 28988 28984 29008 29000
subst 28986 28988 28949 29001 29009
= 28982 21986
refl 28980
law 29012
subst 29011 82 83 3264 29013
subst 28983 28984 28949 29010 29014
mulS 69 1
law 29016
subst 28979 28980 28949 29015 29017
intro 29018
gen 29019
mp 28952 28977 29020
gen 29021
gen 29022
mp 87 28946 29023
intro 29024
* 14170 5
= 29026 1
* 1 18
* 5 14170
= 29029 1
+ 8164 64
+ 8166 8384
= 29032 1
+ 70 64
+ 148 8384
+ 148 1
= 29035 29036
spec 66 1 3264
spec 65 5 29038
refl 29034
law 29040
subst 29037 64 59 29039 29041
+ 1 8384
= 29032 29043
spec 65 17 29038
refl 29031
law 29046
subst 29044 8164 70 29045 29047
subst 29033 29034 77 29042 29048
* 5 113
+ 8166 59
= 29050 29051
spec 73 17 19783
spec 29052 5 29053
subst 29030 29031 77 29049 29054
* 14170 1
* 1 14170
= 29056 29057
spec 66 18 3264
spec 29058 1 29059
subst 29027 29028 77 29055 29060
gen 29061
gen 29062
gen 29063
mp 81 29025 29064
intro 29065
* 17 28168
* 17 193
+ 69 29068
= 29067 29069
imp 72 29070
all 29071
* 5 16977
+ 59 24738
= 29073 29074
ind 72
* 17 22201
= 29077 1
+ 59 0
+ 69 0
= 29080 29003
refl 29079
law 29082
subst 29081 0 24738 28972 29083
= 1 29080
add0 59
law 29086
subst 29085 29079 59 29087 29083
subst 25536 29079 29074 29084 29088
= 29077 70
refl 29073
law 29091
subst 29090 16977 1 22234 29092
subst 29078 59 29074 29089 29093
mp 29075 29076 29094
* 112 28182
= 29096 1
* 17 9
* 112 496
= 29099 1
+ 68 17
* 112 18
+ 29102 112
= 29103 1
+ 71 17
+ 1018 148
+ 29106 112
= 29107 1
+ 70 17
+ 69 29109
+ 148 112
+ 1018 29111
+ 1018 1
= 29112 29113
* 112 6
= 1 29115
mulS 17 1
law 29117
refl 29068
law 29119
subst 29116 29068 29109 29118 29120
refl 29110
law 29122
subst 29114 29109 29068 29121 29123
+ 29106 1
+ 1018 29036
= 29125 29126
+ 2011 5
+ 29128 1
+ 2011 8
= 29129 29130
all 29131
spec 23 69 3264
spec 29132 70 29133
spec 29127 17 29134
subst 29108 29110 29069 29124 29135
= 29103 6481
refl 29101
law 29138
subst 29137 68 71 3264 29139
subst 29104 29105 29069 29136 29140
mulS 17 8
law 29142
subst 29100 29101 29069 29141 29143
= 29096 1345
addS 5 1
law 29146
refl 29067
law 29148
subst 29145 28168 9 29147 29149
subst 29097 29098 29069 29144 29150
intro 29151
gen 29152
mp 29072 29095 29153
gen 29154
gen 29155
mp 75 29066 29156
intro 29157
= 28948 23768
imp 65 29159
all 29160
= 3318 48
ind 65
= 24738 1
* 0 5
= 1 29165
spec 49 1 3264
refl 48
law 29168
subst 29166 48 0 29167 29169
subst 29164 0 48 29170 28962
mp 29162 29163 29171
= 28992 1
= 28989 1
+ 64 5
* 6 17
= 1 29176
spec 62 1 3264
spec 61 5 29178
refl 23768
law 29180
subst 29177 23768 29175 29179 29181
= 28989 42
refl 28987
law 29184
subst 29183 59 64 3264 29185
subst 29174 29175 23768 29182 29186
subst 29173 28987 23768 29187 28995
intro 29188
gen 29189
mp 29161 29172 29190
gen 29191
mp 67 29158 29192
intro 29193
* 6 193
+ 28948 193
= 29195 29196
imp 61 29197
all 29198
+ 3318 0
= 23905 29200
ind 61
= 23909 1
+ 24738 0
= 1 29204
add0 3318
law 29206
refl 29200
law 29208
subst 29205 29200 3318 29207 29209
subst 23741 3318 29200 29210 28965
subst 29203 0 29200 29211 23913
mp 29201 29202 29212
* 168 6
= 29214 1
+ 22455 168
= 29216 1
+ 60 6
+ 69 5
+ 29219 168
= 29220 1
+ 60 5
s 29222
+ 29219 17
s 29224
= 29225 1
+ 28987 1
s 29227
+ 28989 5
s 29229
= 29230 1
+ 28987 193
+ 28989 6
= 29233 28170
refl 29232
law 29235
subst 29234 28987 28948 28998 29236
= 1 29233
addS 28987 1
law 29239
subst 29238 29232 29228 29240 29236
subst 29231 29232 29196 29237 29241
= 29225 193
+ 29219 1
+ 29003 5
= 29244 29245
+ 1638 1
+ 29113 5
= 29247 29248
all 29249
spec 29 59 3264
spec 29250 1 29251
spec 29246 5 29252
refl 29223
law 29254
subst 29243 29222 29227 29253 29255
subst 29226 29228 29196 29242 29256
addS 60 5
law 29258
subst 29221 29223 29196 29257 29259
= 29216 28174
subst 29261 58 60 3264 24036
subst 29217 29218 29196 29260 29262
mulS 6 1
law 29264
subst 29215 24034 29196 29263 29265
intro 29266
gen 29267
mp 29199 29213 29268
gen 29269
mp 63 29194 29270
intro 29271
* 51 193
= 29273 193
imp 56 29274
all 29275
= 16900 0
ind 56
mp 29277 29278 16985
* 51 6
= 29280 1
+ 55 51
+ 342 51
= 29283 1
+ 55 0
s 29285
+ 342 0
s 29287
= 29288 1
s 55
= 343 193
refl 29290
law 29292
subst 29291 55 1 3264 29293
= 29288 193
add0 55
law 29296
refl 29286
law 29298
subst 29295 29285 55 29297 29299
subst 29289 29290 193 29294 29300
addS 55 0
law 29302
subst 29284 29286 193 29301 29303
mulS 51 1
law 29305
subst 29281 29282 193 29304 29306
intro 29307
gen 29308
mp 29276 29279 29309
mp 57 29272 29310
intro 29311
= 19729 1
+ 3318 1
+ 24738 5
= 29315 1
= 29315 13
refl 29314
law 29318
subst 29317 3318 0 28962 29319
subst 29316 2 1 28934 29320
mulS 1 0
law 29322
subst 29313 29314 1 29321 29323
gen 29324
mp 54 29312 29325
intro 29326
* 0 193
= 29328 0
imp 49 29329
all 29330
* 0 0
= 29332 0
ind 49
mul0 0
law 29335
mp 29333 29334 29336
* 0 6
= 29338 1
+ 48 0
+ 29165 0
= 29341 1
add0 48
law 29343
subst 29342 48 0 3264 29344
mulS 0 1
law 29346
subst 29339 29340 0 29345 29347
intro 29348
gen 29349
mp 29331 29337 29350
mp 50 29327 29351
intro 29352
= 113 25
imp 29354 11846
= 128 8
= 127 5
imp 29356 29357
all 29358
spec 40 17 3264
spec 29359 5 29360
spec 29355 1 29361
= 135 1
= 9190 1
spec 14 5 22227
subst 29364 13 8 29365 3264
subst 29363 42 8 29366 9225
mp 36 29362 29367
intro 29368
gen 29369
gen 29370
gen 29371
mp 47 29353 29372
intro 29373
+ 17 193
= 29375 28168
imp 29376 37
imp 38 29377
all 29378
= 22201 16977
imp 29380 104
ind 38
subst 28914 16977 1 22234 3264
subst 10169 22201 1 29383 28187
intro 29384
mp 29381 29382 29385
= 28225 9
inj 25 8
law 29388
+ 112 6
= 29390 1
subst 29391 28168 9 29147 3264
= 1 29390
addS 17 1
law 29394
refl 29375
law 29396
subst 29393 29375 28225 29395 29397
subst 28227 29375 9 29392 29398
mp 29387 29389 29399
mp 36 3264 29400
intro 29401
intro 29402
gen 29403
mp 29379 29386 29404
gen 29405
gen 29406
mp 41 29374 29407
intro 29408
+ 112 18
= 29410 1
+ 14170 5
= 29412 1
+ 19687 1
+ 17 112
+ 29415 1
= 29416 20396
spec 19637 17 19638
spec 29417 1 29418
= 29412 13
spec 6482 5 6483
refl 19
law 29422
subst 29420 18 19687 29421 29423
subst 29413 29414 31 29419 29424
= 1 29412
+ 14170 1
= 29427 20395
spec 6550 5 6551
spec 29428 1 29429
subst 29426 19 20 29430 29423
subst 29411 19 31 29425 29431
gen 29432
gen 29433
gen 29434
mp 35 29409 29435
intro 29436
+ 17 13
+ 135 17
= 1 29439
spec 6550 1 6551
spec 19636 5 29441
refl 26
law 29443
subst 29440 26 29438 29442 29444
= 29410 113
refl 20
law 29447
subst 29446 8 13 19933 29448
subst 29411 29438 26 29445 29449
subst 29413 20 26 29450 29430
gen 29451
gen 29452
gen 29453
mp 30 29437 29454
intro 29455
+ 18 193
+ 17 28168
= 29457 29458
imp 21 29459
all 29460
+ 8 0
+ 5 16977
= 29462 29463
ind 21
+ 18 0
= 29466 1
= 18 25
= 1 22201
refl 16977
law 29470
subst 29469 16977 1 22234 29471
subst 29468 1 16977 29472 14342
add0 8
law 29474
subst 29467 8 29463 29473 29475
mp 29464 29465 29476
+ 14170 6
= 29478 1
s 19
s 29412
= 29481 1
s 20
s 29410
= 29484 1
+ 17 9
+ 112 496
= 29487 113
= 1 28182
subst 29489 28168 9 29147 28198
refl 29486
law 29491
subst 29488 9 28168 29490 29492
= 1 29487
addS 17 8
law 29495
subst 29494 29486 29483 29496 29492
subst 29485 29486 29458 29493 29497
= 29481 193
refl 29480
law 29500
subst 29499 19 20 3264 29501
subst 29482 29483 29458 29498 29502
addS 18 1
law 29504
subst 29479 29480 29458 29503 29505
intro 29506
gen 29507
mp 29461 29477 29508
gen 29509
gen 29510
mp 24 29456 29511
intro 29512
= 28168 22173
imp 14 29514
all 29515
= 16977 2
ind 14
+ 0 5
= 1 29519
refl 2
law 29521
subst 29520 2 1 28934 29522
subst 28912 1 2 29523 22234
mp 29517 29518 29524
= 496 1
s 13
= 1 22176
spec 11 1 3264
spec 10 5 29529
subst 29528 22173 29527 29530 22246
= 496 193
refl 9
law 29533
subst 29532 8 13 3264 29534
subst 29526 29527 22173 29531 29535
subst 28183 9 22173 29536 29147
intro 29537
gen 29538
mp 29516 29525 29539
gen 29540
mp 16 29513 29541
intro 29542
+ 6 193
s 28168
= 29544 29545
imp 10 29546
all 29547
+ 193 0
= 29549 22231
ind 10
+ 6 0
= 29552 1
subst 28123 1 16977 29472 28145
add0 193
law 29555
subst 29553 193 22231 29554 29556
mp 29550 29551 29557
+ 168 6
= 29559 1
s 7
s 22179
= 29562 1
s 9
s 496
= 29565 193
refl 29564
law 29567
subst 29566 9 28168 29490 29568
= 29562 193
refl 29561
law 29571
subst 29570 7 9 3264 29572
subst 29563 29564 29545 29569 29573
addS 6 1
law 29575
subst 29560 29561 29545 29574 29576
intro 29577
gen 29578
mp 29548 29558 29579
gen 29580
mp 12 29543 29581
intro 29582
+ 0 193
= 29584 193
imp 3 29585
all 29586
= 16974 0
ind 3
mp 29588 29589 16976
+ 0 6
= 29591 1
s 2
s 29519
= 29594 193
refl 29593
law 29596
subst 29595 2 1 3264 29597
addS 0 1
law 29599
subst 29592 29593 193 29598 29600
intro 29601
gen 29602
mp 29587 29590 29603
mp 4 29583 29604"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3)))) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3)))) → False)) → False) → ((((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n3 * n9)) = (n2 + (n3 * n10))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n3 * n8)) = (0 + (n3 * n9))) → False)) → False) → False)) → False) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n3) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, ((((n4 * n5) + (n3 * n8)) = (n2 + (n3 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n12 = n10)) → (((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n12 = (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ n4)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n12 = n10)) → (((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ n4)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n12 = (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n3 * n8)) = ((n6 * n2) + (n3 * n9))) → False)) → False) → False)) → False))))))))))))) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3)))) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3)))) → False)) → False) → ((((((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((n8 * n8) + (n3 * n9)) = (n2 + (n3 * n10))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + (n3 * n8)) = (0 + (n3 * n9))) → False)) → False) → False)) → False) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n5) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n3) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, ((((n4 * n5) + (n3 * n8)) = (n2 + (n3 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n12 = (Nat.succ 0))) → (((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n4) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n12 = 0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ n4)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n12 = (Nat.succ 0))) → (((((∀ n13 : Nat, (((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = n3) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = n3) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3)))) → False)) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n14 : Nat, (((∀ n15 : Nat, (((n2 + (n3 * n14)) = (0 + (n3 * n15))) → False)) → False) → False)) → False) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n10) + n14) = n3) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n3) → False)) → False) → False)) → False) → (((∀ n14 : Nat, (((∀ n15 : Nat, ((((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ n4)) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n12 = 0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n7 = (n6 + (Nat.succ (Nat.succ 0)))))))))))))))) → (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, (((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n1) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n1) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1)))) → False)) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((n0 + (n1 * n11)) = (0 + (n1 * n12))) → False)) → False) → False)) → False) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n7) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n9 = n7)) → (((((∀ n10 : Nat, (((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n1) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n1) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1)))) → False)) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((n0 + (n1 * n11)) = (0 + (n1 * n12))) → False)) → False) → False)) → False) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n7) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n9 = (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, (((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n1) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n1) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1)))) → False)) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((n0 + (n1 * n11)) = (0 + (n1 * n12))) → False)) → False) → False)) → False) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n7) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n9 = (Nat.succ 0))) → (((((∀ n10 : Nat, (((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n1) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n11 * n12) = n1) → False)) → False) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1)))) → False)) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((((∀ n11 : Nat, (((∀ n12 : Nat, (((n0 + (n1 * n11)) = (0 + (n1 * n12))) → False)) → False) → False)) → False) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n7) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n1) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n10) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n1) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, ((((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = n2) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (n9 = 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 = ((Nat.succ (Nat.succ 0)) * n5)) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n3 + (n1 * n7)) = (n6 + (n1 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3))))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3))))) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n3 * n9)) = (n2 + (n3 * n10)))))) → False) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n3 * n8)) = (0 + (n3 * n9))))) → False) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) ∧ (∃ n8 : Nat, (((Nat.succ n4) + n8) = n3))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, (((Nat.succ n5) + n8) = n3))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, (((n4 * n5) + (n3 * n8)) = (n2 + (n3 * n9)))))))))) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n3)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n4))))) → (n12 = n10)) ∧ (((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n4))))) → False) → (n12 = (Nat.succ 0)))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ n4))) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ n4)))))) → (n12 = n10)) ∧ (((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ n4))) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ n4)))))) → False) → (n12 = (Nat.succ 0)))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n12))))))))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n3 * n8)) = ((n6 * n2) + (n3 * n9))))))))))))))))) → ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3))))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n3))))) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n8 * n8) + (n3 * n9)) = (n2 + (n3 * n10)))))) → False) ∧ (((∃ n8 : Nat, (∃ n9 : Nat, ((n2 + (n3 * n8)) = (0 + (n3 * n9))))) → False) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = n4)) ∧ (∃ n8 : Nat, (((Nat.succ n4) + n8) = n3))) ∧ (((∃ n8 : Nat, (((Nat.succ 0) + n8) = n5)) ∧ (∃ n8 : Nat, (((Nat.succ n5) + n8) = n3))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, (((n4 * n5) + (n3 * n8)) = (n2 + (n3 * n9)))))))))) → ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n4)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n3)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n4))))) → (n12 = (Nat.succ 0))) ∧ (((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = n4)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n4))))) → False) → (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n3)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ n4))) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ n4)))))) → (n12 = (Nat.succ 0))) ∧ (((∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = n3)) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = n3)) → (((n14 = (Nat.succ 0)) → False) → (n14 = n3))))) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n14 * n14) + (n3 * n15)) = (n2 + (n3 * n16)))))) → False) ∧ (((∃ n14 : Nat, (∃ n15 : Nat, ((n2 + (n3 * n14)) = (0 + (n3 * n15))))) → False) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) ∧ (∃ n14 : Nat, (((Nat.succ n10) + n14) = n3))) ∧ (((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = n3))) ∧ (∃ n14 : Nat, (∃ n15 : Nat, (((n10 * n13) + (n3 * n14)) = (n2 + (n3 * n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ n4))) ∧ (∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ n4)))))) → False) → (n12 = 0))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (n7 = (n6 + (Nat.succ (Nat.succ 0)))))))))))))))) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n1)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n1)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1))))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))) → False) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, ((n0 + (n1 * n11)) = (0 + (n1 * n12))))) → False) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n7)) ∧ (∃ n11 : Nat, (((Nat.succ n7) + n11) = n1))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n1))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12)))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n2)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n2))))) → (n9 = n7)) ∧ (((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n1)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n1)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1))))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))) → False) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, ((n0 + (n1 * n11)) = (0 + (n1 * n12))))) → False) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n7)) ∧ (∃ n11 : Nat, (((Nat.succ n7) + n11) = n1))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n1))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12)))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n2)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n2))))) → False) → (n9 = (Nat.succ 0)))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n1)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n1)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1))))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))) → False) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, ((n0 + (n1 * n11)) = (0 + (n1 * n12))))) → False) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n7)) ∧ (∃ n11 : Nat, (((Nat.succ n7) + n11) = n1))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n1))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12)))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n2)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n2))))) → (n9 = (Nat.succ 0))) ∧ (((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n1)) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, ((n11 * n12) = n1)) → (((n11 = (Nat.succ 0)) → False) → (n11 = n1))))) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n11 * n11) + (n1 * n12)) = (n0 + (n1 * n13)))))) → False) ∧ (((∃ n11 : Nat, (∃ n12 : Nat, ((n0 + (n1 * n11)) = (0 + (n1 * n12))))) → False) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n7)) ∧ (∃ n11 : Nat, (((Nat.succ n7) + n11) = n1))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = n10)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n1))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, (((n7 * n10) + (n1 * n11)) = (n0 + (n1 * n12)))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = n2)) ∧ (∃ n11 : Nat, (((Nat.succ n10) + n11) = n2))))) → False) → (n9 = 0))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 = ((Nat.succ (Nat.succ 0)) * n5)) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n3 + (n1 * n7)) = (n6 + (n1 * n8)))))))))))))))))))) :=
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
