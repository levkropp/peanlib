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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
* 6 2
v n5
= 82 83
imp 84 10
all 85
imp 86 10
= 82 4
imp 88 10
all 89
imp 90 10
z
s 92
= 2 93
imp 91 94
imp 87 95
all 96
+ 93 2
* 93 6
s 99
= 98 100
imp 101 10
all 102
imp 103 10
* 2 100
+ 105 92
= 14 106
imp 107 10
all 108
imp 109 10
imp 110 10
imp 104 111
imp 112 10
= 25 40
imp 114 10
all 115
imp 116 10
v n9
= 82 118
imp 119 10
all 120
imp 121 10
= 82 0
imp 123 10
all 124
imp 125 10
imp 126 94
imp 122 127
all 128
s 31
+ 130 2
s 24
* 132 0
s 133
= 131 134
imp 135 10
all 136
imp 137 10
* 2 134
+ 139 31
= 4 140
imp 141 10
all 142
imp 143 10
imp 144 10
imp 138 145
imp 146 10
imp 129 147
imp 129 10
= 32 134
imp 150 10
all 151
imp 152 10
+ 139 6
= 4 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 153 159
imp 160 10
imp 149 161
imp 162 10
imp 148 163
imp 164 10
imp 64 165
imp 117 166
all 167
all 168
+ 5 2
s 26
* 171 6
s 172
= 170 173
imp 174 10
all 175
imp 176 10
* 2 173
+ 178 4
= 14 179
imp 180 10
all 181
imp 182 10
imp 183 10
imp 177 184
imp 185 10
imp 186 10
imp 169 187
imp 188 10
imp 189 10
imp 113 190
imp 191 10
imp 192 10
all 193
imp 194 10
imp 195 10
all 196
imp 197 10
s 93
+ 199 2
= 200 100
imp 201 10
all 202
imp 203 10
+ 105 93
= 14 205
imp 206 10
all 207
imp 208 10
imp 209 10
imp 204 210
imp 211 10
* 6 33
s 213
+ 214 2
= 215 134
imp 216 10
all 217
imp 218 10
+ 139 213
= 4 220
imp 221 10
all 222
imp 223 10
imp 224 10
imp 219 225
imp 226 10
imp 64 227
imp 30 228
all 229
all 230
imp 23 10
imp 231 232
imp 233 10
imp 234 10
imp 212 235
imp 236 10
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
* 83 6
+ 14 244
* 83 2
+ 93 246
= 245 247
imp 248 10
all 249
imp 250 10
imp 251 10
all 252
imp 253 10
imp 243 254
imp 198 255
imp 97 256
all 257
all 258
all 259
all 260
* 40 6
+ 4 262
* 40 2
+ 93 264
= 263 265
imp 266 10
all 267
imp 268 10
imp 269 10
all 270
imp 271 10
= 25 118
imp 273 10
all 274
imp 275 10
v n10
* 6 277
s 278
+ 279 2
= 280 134
imp 281 10
all 282
imp 283 10
+ 139 278
= 4 285
imp 286 10
all 287
imp 288 10
imp 289 10
imp 284 290
imp 291 10
imp 64 292
imp 276 293
all 294
all 295
s 83
+ 297 2
s 33
* 299 6
s 300
= 298 301
imp 302 10
all 303
imp 304 10
* 2 301
+ 306 83
= 14 307
imp 308 10
all 309
imp 310 10
imp 311 10
imp 305 312
imp 313 10
imp 314 10
imp 296 315
imp 316 10
imp 317 10
imp 212 318
imp 319 10
imp 320 10
all 321
imp 322 10
imp 323 10
all 324
imp 325 10
imp 117 293
all 327
all 328
imp 329 187
imp 330 10
imp 331 10
imp 212 332
imp 333 10
imp 334 10
all 335
imp 336 10
imp 337 10
all 338
imp 339 10
+ 40 118
= 25 341
imp 342 10
all 343
imp 344 10
imp 345 293
all 346
all 347
+ 26 33
s 349
* 350 6
s 351
= 3 352
imp 353 10
all 354
imp 355 10
* 2 352
+ 357 0
= 14 358
imp 359 10
all 360
imp 361 10
imp 362 10
imp 356 363
imp 364 10
imp 365 10
imp 348 366
imp 367 10
imp 368 10
imp 212 369
imp 370 10
imp 371 10
all 372
imp 373 10
imp 374 10
all 375
imp 376 10
+ 14 262
+ 0 264
= 378 379
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 377 386
imp 340 387
imp 326 388
imp 272 389
all 390
all 391
all 392
all 393
all 394
all 395
all 396
* 33 6
+ 0 398
* 33 2
+ 93 400
= 399 401
imp 402 10
all 403
imp 404 10
imp 405 10
all 406
imp 407 10
* 6 118
s 409
+ 410 2
= 411 134
imp 412 10
all 413
imp 414 10
+ 139 409
= 4 416
imp 417 10
all 418
imp 419 10
imp 420 10
imp 415 421
imp 422 10
imp 64 423
imp 117 424
all 425
all 426
imp 427 187
imp 428 10
imp 429 10
imp 212 430
imp 431 10
imp 432 10
all 433
imp 434 10
imp 435 10
all 436
imp 437 10
= 25 33
imp 439 10
all 440
imp 441 10
imp 442 424
all 443
all 444
* 297 6
s 446
= 3 447
imp 448 10
all 449
imp 450 10
* 2 447
+ 452 0
= 14 453
imp 454 10
all 455
imp 456 10
imp 457 10
imp 451 458
imp 459 10
imp 460 10
imp 445 461
imp 462 10
imp 463 10
imp 212 464
imp 465 10
imp 466 10
all 467
imp 468 10
imp 469 10
all 470
imp 471 10
* 26 277
+ 118 473
= 25 474
imp 475 10
all 476
imp 477 10
v n11
* 6 479
s 480
+ 481 2
= 482 134
imp 483 10
all 484
imp 485 10
+ 139 480
= 4 487
imp 488 10
all 489
imp 490 10
imp 491 10
imp 486 492
imp 493 10
imp 64 494
imp 478 495
all 496
all 497
* 4 40
+ 33 499
s 500
* 501 6
s 502
= 3 503
imp 504 10
all 505
imp 506 10
* 2 503
+ 508 0
= 14 509
imp 510 10
all 511
imp 512 10
imp 513 10
imp 507 514
imp 515 10
imp 516 10
imp 498 517
imp 518 10
imp 519 10
imp 212 520
imp 521 10
imp 522 10
all 523
imp 524 10
imp 525 10
all 526
imp 527 10
* 118 6
+ 14 529
* 118 2
+ 4 531
= 530 532
imp 533 10
all 534
imp 535 10
imp 536 10
all 537
imp 538 10
imp 528 539
all 540
all 541
imp 472 542
imp 438 543
imp 408 544
all 545
all 546
all 547
all 548
all 549
all 550
= 82 40
imp 552 10
all 553
imp 554 10
imp 555 94
imp 122 556
all 557
v n12
= 25 559
imp 560 10
all 561
imp 562 10
v n13
= 82 564
imp 565 10
all 566
imp 567 10
imp 568 127
all 569
imp 570 147
imp 570 10
imp 572 161
imp 573 10
imp 571 574
imp 575 10
imp 64 576
imp 563 577
all 578
all 579
s 40
+ 581 2
s 277
* 583 6
s 584
= 582 585
imp 586 10
all 587
imp 588 10
* 2 585
+ 590 40
= 14 591
imp 592 10
all 593
imp 594 10
imp 595 10
imp 589 596
imp 597 10
imp 598 10
imp 580 599
imp 600 10
imp 601 10
imp 113 602
imp 603 10
imp 604 10
all 605
imp 606 10
imp 607 10
all 608
imp 609 10
= 83 92
= 0 4
imp 611 612
= 98 26
imp 614 10
all 615
imp 616 10
= 170 26
imp 618 10
all 619
imp 620 10
* 26 2
+ 622 4
= 623 83
imp 624 10
all 625
imp 626 10
imp 627 10
imp 621 628
imp 629 10
imp 617 630
imp 631 10
imp 613 632
imp 633 10
= 25 277
imp 635 10
all 636
imp 637 10
imp 638 495
all 639
all 640
* 581 6
s 642
= 298 643
imp 644 10
all 645
imp 646 10
* 2 643
+ 648 83
= 14 649
imp 650 10
all 651
imp 652 10
imp 653 10
imp 647 654
imp 655 10
imp 656 10
imp 641 657
imp 658 10
imp 659 10
imp 212 660
imp 661 10
imp 662 10
all 663
imp 664 10
imp 665 10
all 666
imp 667 10
imp 276 495
all 669
all 670
= 170 301
imp 672 10
all 673
imp 674 10
+ 306 4
= 14 676
imp 677 10
all 678
imp 679 10
imp 680 10
imp 675 681
imp 682 10
imp 683 10
imp 671 684
imp 685 10
imp 686 10
imp 212 687
imp 688 10
imp 689 10
all 690
imp 691 10
imp 692 10
all 693
imp 694 10
imp 117 495
all 696
all 697
= 3 173
imp 699 10
all 700
imp 701 10
+ 178 0
= 14 703
imp 704 10
all 705
imp 706 10
imp 707 10
imp 702 708
imp 709 10
imp 710 10
imp 698 711
imp 712 10
imp 713 10
imp 212 714
imp 715 10
imp 716 10
all 717
imp 718 10
imp 719 10
all 720
imp 721 10
+ 0 529
+ 14 531
= 723 724
imp 725 10
all 726
imp 727 10
imp 728 10
all 729
imp 730 10
imp 722 731
imp 695 732
imp 668 733
imp 634 734
imp 610 735
imp 558 736
all 737
all 738
all 739
all 740
all 741
all 742
all 743
all 744
imp 745 10
imp 551 746
imp 747 10
imp 748 10
imp 397 749
imp 750 10
imp 751 10
imp 261 752
imp 753 10
imp 754 10
imp 81 755
imp 756 10
= 200 0
imp 758 10
all 759
imp 760 10
imp 94 10
= 2 0
imp 762 763
imp 91 764
all 765
imp 766 10
imp 761 767
imp 768 10
* 4 6
+ 83 770
* 4 2
+ 92 772
= 771 773
imp 774 10
all 775
imp 776 10
imp 777 10
all 778
imp 779 10
imp 780 10
= 199 92
= 6 92
imp 782 783
= 98 199
imp 785 10
all 786
imp 787 10
= 32 199
imp 789 10
all 790
imp 791 10
* 199 14
+ 793 2
= 794 0
imp 795 10
imp 792 796
imp 797 10
imp 798 10
all 799
imp 800 10
imp 788 801
imp 802 10
imp 784 803
imp 804 10
* 6 40
s 806
+ 807 2
= 808 134
imp 809 10
all 810
imp 811 10
+ 139 806
= 4 813
imp 814 10
all 815
imp 816 10
imp 817 10
imp 812 818
imp 819 10
imp 64 820
imp 30 821
all 822
all 823
imp 824 232
imp 825 10
imp 826 10
imp 212 827
imp 828 10
imp 829 10
all 830
imp 831 10
imp 832 10
all 833
imp 834 10
* 14 14
+ 836 244
+ 26 246
= 837 838
imp 839 10
all 840
imp 841 10
imp 842 10
all 843
imp 844 10
imp 845 10
all 846
imp 847 10
+ 14 770
+ 93 772
= 849 850
imp 851 10
all 852
imp 853 10
imp 854 10
all 855
imp 856 10
imp 848 857
imp 835 858
imp 805 859
imp 781 860
imp 769 861
imp 757 862
all 863
all 864
all 865
all 866"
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
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 1 127
imp 295 296
= 246 127
imp 298 89
all 299
imp 300 89
* 127 1
+ 302 5
= 303 142
imp 304 89
all 305
imp 306 89
imp 307 89
imp 280 308
imp 309 89
imp 301 310
imp 311 89
imp 297 312
imp 313 89
imp 285 314
all 315
all 316
all 317
all 318
= 5 0
= 1 17
imp 320 321
= 246 17
imp 323 89
all 324
imp 325 89
= 7 17
imp 327 89
all 328
imp 329 89
+ 70 5
= 331 127
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 326 338
imp 339 89
imp 322 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
all 346
* 51 5
s 348
= 246 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 0
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 184 0
imp 363 89
all 364
imp 365 89
* 183 127
s 367
= 7 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 5
= 142 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
v n6
= 59 382
imp 383 89
all 384
imp 385 89
= 59 127
imp 387 89
all 388
imp 389 89
= 1 51
imp 390 391
imp 386 392
all 393
s 6
+ 395 1
s 183
* 397 127
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 6
= 142 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 394 412
imp 394 89
= 7 399
imp 415 89
all 416
imp 417 89
+ 404 5
= 142 419
imp 420 89
all 421
imp 422 89
imp 423 89
imp 418 424
imp 425 89
imp 414 426
imp 427 89
imp 413 428
imp 429 89
imp 381 430
imp 366 431
all 432
all 433
imp 362 89
imp 434 435
imp 436 89
imp 437 89
imp 362 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
all 446
= 246 69
imp 448 89
all 449
imp 450 89
imp 250 451
imp 326 452
all 453
all 454
= 302 17
imp 456 89
all 457
imp 458 89
= 302 69
imp 460 89
all 461
imp 462 89
imp 459 463
all 464
all 465
all 466
imp 188 123
all 468
all 469
= 25 69
imp 471 89
all 472
imp 473 89
imp 250 474
all 475
all 476
= 8 127
imp 478 89
all 479
imp 480 89
= 59 17
imp 482 89
all 483
imp 484 89
imp 481 485
imp 250 486
all 487
imp 136 89
imp 488 489
imp 490 89
imp 491 89
imp 250 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 368 1
+ 500 5
= 501 142
imp 502 89
all 503
imp 504 89
imp 505 89
imp 372 506
imp 507 89
imp 508 381
all 509
all 510
all 511
all 512
imp 381 89
all 514
imp 515 89
all 516
all 517
all 518
* 5 5
* 5 520
s 521
= 58 522
imp 523 89
all 524
imp 525 89
imp 250 526
all 527
* 127 17
* 529 59
* 163 70
= 530 531
all 532
all 533
all 534
all 535
= 246 142
imp 537 89
all 538
imp 539 89
= 8 142
imp 541 89
all 542
imp 543 89
v n5
= 59 545
imp 546 89
all 547
imp 548 89
imp 544 549
imp 250 550
all 551
= 25 127
imp 553 89
all 554
imp 555 89
* 183 545
s 557
* 558 5
* 258 545
s 560
* 561 1
s 562
= 559 563
imp 564 89
all 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 330 570
imp 556 571
imp 552 572
imp 540 573
all 574
all 575
all 576
all 577
s 70
* 5 579
+ 580 1
* 17 581
s 582
s 69
* 584 579
= 583 585
all 586
all 587
all 588
imp 219 390
imp 250 590
all 591
* 6 142
s 593
* 594 1
* 258 142
s 596
* 597 17
s 598
= 595 599
imp 600 89
all 601
imp 602 89
imp 280 603
all 604
imp 605 89
all 606
imp 607 89
imp 592 608
imp 326 609
all 610
all 611
s 263
+ 529 5
* 613 614
+ 17 615
* 1 614
+ 617 17
* 618 258
+ 619 5
= 616 620
all 621
all 622
all 623
all 624
= 184 597
imp 626 89
all 627
imp 628 89
* 1 597
+ 630 17
= 545 631
imp 632 89
all 633
imp 634 89
imp 635 89
imp 629 636
imp 637 89
* 597 1
= 639 5
imp 640 89
all 641
imp 642 89
+ 545 5
= 644 631
imp 645 89
all 646
imp 647 89
imp 648 89
imp 629 649
imp 650 89
imp 643 651
imp 638 652
all 653
all 654
all 655
all 656
all 657
= 59 142
imp 659 89
all 660
imp 661 89
imp 481 662
imp 250 663
all 664
= 5 631
imp 666 89
all 667
imp 668 89
imp 669 89
imp 629 670
imp 671 89
= 184 545
imp 673 89
all 674
imp 675 89
* 183 382
s 677
= 7 678
imp 679 89
all 680
imp 681 89
v n7
* 1 678
+ 684 5
= 683 685
imp 686 89
all 687
imp 688 89
imp 689 89
imp 682 690
imp 691 89
= 127 685
imp 693 89
all 694
imp 695 89
imp 696 89
imp 682 697
imp 698 89
imp 692 699
imp 676 700
all 701
all 702
imp 703 89
imp 672 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 481 709
imp 665 710
imp 301 711
all 712
all 713
all 714
all 715
imp 381 544
all 717
all 718
all 719
all 720
imp 215 330
all 722
all 723
s 142
+ 725 1
s 545
= 726 727
imp 728 89
all 729
imp 730 89
* 725 5
+ 732 127
= 733 545
* 725 1
+ 735 17
= 736 545
imp 737 219
imp 734 738
imp 731 739
all 740
all 741
all 742
all 743
all 744
all 745
= 184 258
imp 747 89
all 748
imp 749 89
+ 263 17
= 751 142
imp 752 89
all 753
imp 754 89
imp 755 89
imp 750 756
imp 757 89
= 264 142
imp 759 89
all 760
imp 761 89
imp 762 89
imp 262 763
imp 764 89
imp 765 119
imp 758 766
all 767
all 768
all 769
all 770
imp 381 508
all 772
all 773
all 774
all 775
= 7 597
imp 777 89
all 778
imp 779 89
+ 630 5
= 545 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 780 786
imp 787 89
imp 788 119
imp 638 789
all 790
all 791
all 792
all 793
all 794
= 143 5
imp 796 89
all 797
imp 798 89
* 183 142
s 800
= 7 801
imp 802 89
all 803
imp 804 89
* 1 801
+ 806 5
= 127 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 805 812
imp 813 89
imp 692 814
imp 676 815
all 816
all 817
imp 818 89
all 819
imp 820 89
imp 799 821
imp 488 822
imp 250 823
all 824
all 825
all 826
all 827
+ 258 1
s 732
= 829 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 127
= 17 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
= 184 382
imp 844 89
all 845
imp 846 89
* 183 683
s 848
= 7 849
imp 850 89
all 851
imp 852 89
v n8
* 1 849
+ 855 5
= 854 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 853 861
imp 862 89
imp 863 381
imp 847 864
all 865
all 866
imp 867 89
imp 843 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
all 876
all 877
all 878
all 879
* 183 854
s 881
= 7 882
imp 883 89
all 884
imp 885 89
v n9
* 1 882
+ 888 5
= 887 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 886 894
imp 895 89
imp 896 692
imp 676 897
all 898
all 899
= 184 127
imp 901 89
all 902
imp 903 89
= 545 807
imp 905 89
all 906
imp 907 89
imp 908 89
imp 805 909
imp 910 89
imp 911 692
imp 904 912
imp 900 913
all 914
all 915
all 916
all 917
all 918
all 919
all 920
= 59 854
imp 922 89
all 923
imp 924 89
imp 925 392
all 926
imp 927 412
imp 927 89
imp 929 426
imp 930 89
imp 928 931
imp 932 89
imp 381 933
imp 847 934
all 935
all 936
imp 843 89
imp 937 938
imp 939 89
imp 940 89
imp 362 941
imp 942 89
imp 943 89
all 944
imp 945 89
imp 946 89
all 947
imp 948 89
imp 662 392
all 950
imp 951 89
s 382
= 184 953
imp 954 89
all 955
imp 956 89
imp 957 934
all 958
all 959
s 725
* 961 5
s 962
= 829 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 127
= 17 969
imp 970 89
all 971
imp 972 89
imp 973 89
imp 967 974
imp 975 89
imp 976 89
imp 960 977
imp 978 89
imp 979 89
imp 362 980
imp 981 89
imp 982 89
all 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 952 988
imp 949 989
all 990
all 991
all 992
s 258
+ 994 1
= 995 963
imp 996 89
all 997
imp 998 89
+ 968 258
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 999 1005
imp 1006 89
imp 1007 89
imp 960 1008
imp 1009 89
imp 1010 89
imp 362 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 951 1019
imp 949 1020
all 1021
all 1022
all 1023
imp 949 89
all 1025
imp 1026 89
all 1027
all 1028
s 51
+ 1030 1
= 1031 349
imp 1032 89
all 1033
imp 1034 89
+ 354 51
= 17 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1035 1041
imp 1042 89
* 5 545
s 1044
+ 1045 1
= 1046 399
imp 1047 89
all 1048
imp 1049 89
+ 404 1044
= 142 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
imp 381 1058
imp 366 1059
all 1060
all 1061
imp 1043 89
imp 1062 1063
imp 1064 89
imp 1065 89
imp 1043 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
all 1074
* 5 683
s 1076
+ 1077 1
= 1078 399
imp 1079 89
all 1080
imp 1081 89
+ 404 1076
= 142 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
imp 381 1090
imp 847 1091
all 1092
all 1093
imp 1094 938
imp 1095 89
imp 1096 89
imp 1043 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 957 1091
all 1106
all 1107
* 127 545
s 1109
+ 1110 1
= 1111 963
imp 1112 89
all 1113
imp 1114 89
+ 968 1109
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1115 1121
imp 1122 89
imp 1123 89
imp 1108 1124
imp 1125 89
imp 1126 89
imp 1043 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1105 1135
all 1136
all 1137
all 1138
imp 1105 89
all 1140
imp 1141 89
all 1142
all 1143
* 545 5
+ 142 1145
* 545 1
+ 127 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 127 1145
+ 17 1147
= 1156 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
= 1146 1157
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1164 1171
imp 1155 1172
all 1173
all 1174
all 1175
all 1176
* 142 5
+ 127 1178
* 142 1
+ 17 1180
= 1179 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
+ 17 1178
+ 127 1180
= 1189 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1188 1197
all 1198
all 1199
all 1200
* 5 382
s 1202
+ 1203 1
= 1204 399
imp 1205 89
all 1206
imp 1207 89
+ 404 1202
= 142 1209
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
imp 1208 1214
imp 1215 89
imp 381 1216
imp 366 1217
all 1218
all 1219
= 829 349
imp 1221 89
all 1222
imp 1223 89
+ 354 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 1232 89
imp 1220 1233
imp 1234 89
imp 1235 89
imp 1043 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 391
all 1245
all 1246
+ 17 163
+ 17 302
= 1248 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
all 1256
all 1257
imp 1108 977
imp 1259 89
imp 1260 89
imp 1043 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 184 683
imp 1270 89
all 1271
imp 1272 89
* 5 854
s 1274
+ 1275 1
= 1276 399
imp 1277 89
all 1278
imp 1279 89
+ 404 1274
= 142 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 381 1288
imp 1273 1289
all 1290
all 1291
* 727 5
s 1293
= 829 1294
imp 1295 89
all 1296
imp 1297 89
* 1 1294
+ 1299 127
= 17 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1298 1305
imp 1306 89
imp 1307 89
imp 1292 1308
imp 1309 89
imp 1310 89
imp 1043 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
* 1 127
= 5 1320
imp 1321 89
imp 1319 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1269 1327
all 1328
all 1329
all 1330
+ 161 1145
+ 529 1147
= 1332 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
all 1338
imp 1339 89
imp 1155 1340
all 1341
all 1342
all 1343
all 1344
* 17 142
+ 1346 1145
* 17 127
+ 1348 1147
= 1347 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1155 1356
all 1357
all 1358
all 1359
all 1360
* 382 5
+ 545 1362
* 382 1
+ 142 1364
= 1363 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
+ 127 1362
+ 17 1364
= 1373 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
* 545 127
+ 1382 1362
+ 161 1364
= 1383 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
imp 1381 1391
imp 1372 1392
all 1393
all 1394
all 1395
all 1396
all 1397
* 5 887
s 1399
+ 1400 1
= 1401 399
imp 1402 89
all 1403
imp 1404 89
+ 404 1399
= 142 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 381 1413
imp 1273 1414
all 1415
all 1416
= 726 1294
imp 1418 89
all 1419
imp 1420 89
+ 1299 142
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
imp 1429 89
imp 1417 1430
imp 1431 89
imp 1432 89
imp 1043 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
* 683 5
+ 127 1442
* 683 1
+ 17 1444
= 1443 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1319 1452
imp 1441 1453
all 1454
all 1455
all 1456
imp 1188 1457
all 1458
all 1459
all 1460
imp 662 391
imp 549 1462
all 1463
= 184 854
imp 1465 89
all 1466
imp 1467 89
= 59 887
imp 1469 89
all 1470
imp 1471 89
imp 1472 392
all 1473
imp 1474 412
imp 1474 89
imp 1476 426
imp 1477 89
imp 1475 1478
imp 1479 89
imp 381 1480
imp 1468 1481
all 1482
all 1483
* 953 5
s 1485
= 726 1486
imp 1487 89
all 1488
imp 1489 89
* 1 1486
+ 1491 142
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1490 1497
imp 1498 89
imp 1499 89
imp 1484 1500
imp 1501 89
imp 1502 89
imp 362 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
+ 17 1145
+ 51 1147
= 1512 1513
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1105 1520
imp 1511 1521
imp 1464 1522
all 1523
all 1524
all 1525
all 1526
* 854 5
+ 142 1528
* 854 1
+ 51 1530
= 1529 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 184 887
imp 1539 89
all 1540
imp 1541 89
v n10
* 5 1543
s 1544
+ 1545 1
= 1546 399
imp 1547 89
all 1548
imp 1549 89
+ 404 1544
= 142 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 381 1558
imp 1542 1559
all 1560
all 1561
+ 727 1
s 683
* 1564 5
s 1565
= 1563 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 545
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1562 1580
imp 1581 89
imp 1582 89
imp 1043 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1468 1559
all 1592
all 1593
imp 1594 1500
imp 1595 89
imp 1596 89
imp 1043 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
+ 854 887
= 184 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 1559
all 1611
all 1612
+ 382 683
s 1614
* 1615 5
s 1616
= 829 1617
imp 1618 89
all 1619
imp 1620 89
* 1 1617
+ 1622 127
= 17 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1621 1628
imp 1629 89
imp 1630 89
imp 1613 1631
imp 1632 89
imp 1633 89
imp 1043 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
+ 17 1528
+ 127 1530
= 1643 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1642 1651
imp 1605 1652
imp 1591 1653
imp 1538 1654
all 1655
all 1656
all 1657
all 1658
all 1659
all 1660
all 1661
+ 51 1444
= 1443 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1468 1414
all 1671
all 1672
imp 1673 1500
imp 1674 89
imp 1675 89
imp 1043 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1417 1308
imp 1685 89
imp 1686 89
imp 1043 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
* 382 1543
+ 887 1696
= 184 1697
imp 1698 89
all 1699
imp 1700 89
v n11
* 5 1702
s 1703
+ 1704 1
= 1705 399
imp 1706 89
all 1707
imp 1708 89
+ 404 1703
= 142 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 381 1717
imp 1701 1718
all 1719
all 1720
* 142 854
+ 683 1722
s 1723
* 1724 5
s 1725
= 829 1726
imp 1727 89
all 1728
imp 1729 89
* 1 1726
+ 1731 127
= 17 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
imp 1739 89
imp 1721 1740
imp 1741 89
imp 1742 89
imp 1043 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
* 887 5
+ 17 1752
* 887 1
+ 142 1754
= 1753 1755
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1751 1762
all 1763
all 1764
imp 1695 1765
imp 1684 1766
imp 1670 1767
all 1768
all 1769
all 1770
all 1771
all 1772
all 1773
imp 925 391
imp 1472 1775
all 1776
v n12
= 184 1778
imp 1779 89
all 1780
imp 1781 89
v n13
= 59 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 392
all 1788
imp 1789 412
imp 1789 89
imp 1791 426
imp 1792 89
imp 1790 1793
imp 1794 89
imp 381 1795
imp 1782 1796
all 1797
all 1798
s 854
+ 1800 1
s 1543
* 1802 5
s 1803
= 1801 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 854
= 17 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
imp 1817 89
imp 1799 1818
imp 1819 89
imp 1820 89
imp 362 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 545 0
= 127 142
imp 1830 1831
= 246 382
imp 1833 89
all 1834
imp 1835 89
= 726 382
imp 1837 89
all 1838
imp 1839 89
+ 1364 142
= 1841 545
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
imp 1840 1846
imp 1847 89
imp 1836 1848
imp 1849 89
imp 1832 1850
imp 1851 89
= 184 1543
imp 1853 89
all 1854
imp 1855 89
imp 1856 1718
all 1857
all 1858
* 1800 5
s 1860
= 1563 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 545
= 17 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
imp 1874 89
imp 1859 1875
imp 1876 89
imp 1877 89
imp 1043 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1542 1718
all 1887
all 1888
= 726 1566
imp 1890 89
all 1891
imp 1892 89
+ 1571 142
= 17 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1893 1899
imp 1900 89
imp 1901 89
imp 1889 1902
imp 1903 89
imp 1904 89
imp 1043 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1468 1718
all 1914
all 1915
= 829 1486
imp 1917 89
all 1918
imp 1919 89
+ 1491 127
= 17 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 1928 89
imp 1916 1929
imp 1930 89
imp 1931 89
imp 1043 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
+ 127 1752
+ 17 1754
= 1941 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1940 1949
imp 1913 1950
imp 1886 1951
imp 1852 1952
imp 1829 1953
imp 1777 1954
all 1955
all 1956
all 1957
all 1958
all 1959
all 1960
all 1961
all 1962
imp 1963 89
imp 1774 1964
imp 1965 89
imp 1966 89
imp 1662 1967
imp 1968 89
imp 1969 89
imp 1527 1970
imp 1971 89
imp 1972 89
imp 880 1973
imp 1974 89
imp 1975 1523
all 1976
all 1977
all 1978
all 1979
= 1031 17
imp 1981 89
all 1982
imp 1983 89
imp 391 89
imp 1985 321
imp 390 1986
all 1987
imp 1988 89
imp 1984 1989
imp 1990 89
imp 485 391
imp 390 1992
all 1993
= 70 5
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1994 1999
imp 1999 1994
imp 2001 89
imp 2000 2002
imp 2003 89
imp 1991 2004
all 2005
all 2006
+ 0 302
= 1248 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1998 2015
all 2016
all 2017
= 59 683
imp 2019 89
all 2020
imp 2021 89
imp 2022 392
all 2023
imp 2024 412
imp 2024 89
imp 2026 426
imp 2027 89
imp 2025 2028
imp 2029 89
imp 381 2030
imp 366 2031
all 2032
all 2033
imp 2034 1233
imp 2035 89
imp 2036 89
imp 362 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 206
all 2046
all 2047
imp 1273 1481
all 2049
all 2050
imp 2051 1308
imp 2052 89
imp 2053 89
imp 362 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 1464 209
imp 1464 89
imp 2064 119
imp 2065 89
imp 2063 2066
imp 2067 89
imp 2068 89
imp 2062 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 988 2074
all 2075
all 2076
all 2077
imp 2051 1430
imp 2079 89
imp 2080 89
imp 362 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2062 119
imp 2089 2090
all 2091
all 2092
all 2093
all 2094
= 184 1564
imp 2096 89
all 2097
imp 2098 89
imp 2099 1481
all 2100
all 2101
s 727
* 2103 5
s 2104
= 829 2105
imp 2106 89
all 2107
imp 2108 89
* 1 2105
+ 2110 127
= 17 2111
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
imp 2109 2116
imp 2117 89
imp 2118 89
imp 2102 2119
imp 2120 89
imp 2121 89
imp 362 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
= 1 6
imp 1464 2131
= 1 5
imp 2064 2133
imp 2134 89
imp 2132 2135
imp 2136 89
imp 2130 2137
imp 2089 2138
all 2139
all 2140
all 2141
all 2142
= 302 5
imp 2144 89
all 2145
imp 2146 89
imp 1998 2147
imp 459 2148
all 2149
all 2150
all 2151
imp 662 1992
all 2153
imp 1994 2154
imp 459 2155
all 2156
all 2157
all 2158
imp 485 392
all 2160
imp 1994 2161
all 2162
all 2163
imp 231 89
all 2165
imp 2166 89
imp 2167 206
all 2168
imp 485 485
imp 102 2170
all 2171
imp 2172 89
imp 92 2173
imp 2174 89
imp 2175 89
imp 102 2176
imp 2177 89
all 2178
imp 390 485
imp 662 2180
all 2181
imp 2182 89
imp 485 2183
imp 2184 89
imp 2185 89
imp 390 2186
imp 2187 89
imp 662 485
imp 390 2189
all 2190
imp 2191 89
imp 390 2192
imp 2193 89
imp 2194 89
imp 485 2195
imp 2196 89
imp 2188 2197
all 2198
all 2199
all 2200
= 302 18
imp 2202 89
all 2203
imp 2204 89
imp 2205 2147
imp 459 2206
all 2207
all 2208
all 2209
imp 2205 459
imp 2147 2211
all 2212
all 2213
all 2214
imp 2015 1998
all 2216
all 2217
= 1180 127
imp 2219 89
all 2220
imp 2221 89
imp 1188 1164
imp 2222 2223
all 2224
all 2225
all 2226
all 2227
imp 549 485
imp 662 2229
all 2230
imp 2231 89
imp 662 2232
imp 2233 89
imp 2234 89
imp 390 2235
imp 2236 89
imp 390 2229
all 2238
imp 2239 89
imp 662 2240
imp 2241 89
imp 2242 89
imp 485 2243
imp 2244 89
imp 2237 2245
imp 1155 2246
all 2247
all 2248
all 2249
all 2250
imp 295 320
= 7 142
imp 2253 89
all 2254
imp 2255 89
+ 529 1
= 2257 142
imp 2258 89
imp 2256 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 301 2264
imp 2265 89
imp 2252 2266
imp 2267 89
imp 285 2268
all 2269
all 2270
all 2271
all 2272
imp 320 206
imp 326 288
imp 2275 89
imp 2274 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
all 2281
all 2282
= 829 545
imp 2284 89
all 2285
imp 2286 89
* 142 127
+ 2288 17
= 2289 545
imp 2290 89
imp 2287 2291
imp 2292 89
= 7 545
imp 2294 89
all 2295
imp 2296 89
+ 1178 1
= 2298 545
imp 2299 89
imp 2297 2300
imp 2301 89
= 127 5
= 17 1
imp 2304 89
imp 2303 2305
imp 2306 89
imp 2302 2307
imp 2293 2308
all 2309
all 2310
all 2311
all 2312
all 2313
all 2314
imp 314 285
imp 2268 2316
imp 301 2317
all 2318
all 2319
all 2320
all 2321
imp 314 282
imp 2268 2323
all 2324
all 2325
all 2326
all 2327
+ 142 302
= 1248 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 342 2336
all 2337
all 2338
all 2339
= 127 0
= 5 17
imp 2341 2342
= 184 142
imp 2344 89
all 2345
imp 2346 89
+ 1180 17
= 2348 127
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 540 2355
imp 2356 89
imp 2343 2357
imp 2358 89
imp 549 2189
all 2360
imp 2361 89
imp 390 2362
imp 2363 89
imp 2364 89
imp 662 2365
imp 2366 89
imp 2245 2367
imp 2359 2368
all 2369
all 2370
all 2371
all 2372
imp 2188 89
all 2374
imp 2375 89
imp 556 2376
all 2377
all 2378
all 2379
all 2376
all 2381
* 529 1
= 2383 163
imp 2384 89
all 2385
imp 2386 89
imp 1998 2387
all 2388
all 2389
all 2390
imp 295 89
imp 2387 1998
imp 2392 2393
all 2394
all 2395
all 2396
= 302 545
imp 2398 89
all 2399
imp 2400 89
= 302 142
imp 2402 89
all 2403
imp 2404 89
imp 549 662
imp 386 2406
all 2407
imp 2408 89
imp 2405 2409
imp 2410 89
imp 2411 89
imp 2401 2412
imp 2413 89
* 17 545
= 59 2415
imp 2416 89
all 2417
imp 2418 89
= 59 1346
imp 2420 89
all 2421
imp 2422 89
= 59 1348
imp 2424 89
all 2425
imp 2426 89
imp 2423 2427
imp 2419 2428
imp 2414 2429
all 2430
all 2431
all 2432
all 2433
all 2434
imp 119 1998
all 2436
all 2437
= 55 17
imp 2439 89
all 2440
imp 2441 89
= 59 51
imp 2443 89
all 2444
imp 2445 89
imp 485 2446
imp 390 2447
all 2448
imp 2449 89
imp 97 2450
imp 2451 89
imp 2452 89
imp 2442 2453
imp 2454 89
imp 1994 2455
all 2456
all 2457
= 59 529
imp 2459 89
all 2460
imp 2461 89
imp 2462 390
imp 390 2462
imp 2464 89
imp 2463 2465
imp 2466 89
imp 2161 2467
all 2468
all 2469
all 2470
imp 485 1462
all 2472
imp 2462 485
imp 485 2462
imp 2475 89
imp 2474 2476
imp 2477 89
imp 2473 2478
all 2479
all 2480
all 2481
= 59 2288
imp 2483 89
all 2484
imp 2485 89
imp 2486 1992
all 2487
imp 1994 89
imp 2154 2489
imp 2490 89
imp 2488 2491
imp 2491 2488
imp 2493 89
imp 2492 2494
imp 2495 89
all 2496
all 2497
all 2498
= 1031 127
imp 2500 89
all 2501
imp 2502 89
imp 1985 296
imp 662 2504
all 2505
imp 2506 89
imp 2503 2507
imp 2508 89
imp 459 89
* 887 683
= 184 2511
imp 2512 89
all 2513
imp 2514 89
* 1543 887
= 59 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 392
all 2521
imp 2522 412
imp 2522 89
imp 2524 426
imp 2525 89
imp 2523 2526
imp 2527 89
imp 381 2528
imp 2515 2529
all 2530
all 2531
* 683 545
s 2533
* 2534 5
s 2535
= 726 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 142
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
imp 2532 2550
imp 2551 89
imp 2552 89
imp 362 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2515 1481
all 2562
all 2563
+ 142 127
s 2565
+ 2566 1
= 2567 2536
imp 2568 89
all 2569
imp 2570 89
+ 2541 2565
= 17 2572
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
imp 2571 2577
imp 2578 89
imp 2579 89
imp 2564 2580
imp 2581 89
imp 2582 89
imp 362 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2062 2591
imp 2561 2592
all 2593
all 2594
s 2511
= 184 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 2529
all 2601
all 2602
s 2534
* 2604 5
s 2605
= 726 2606
imp 2607 89
all 2608
imp 2609 89
* 1 2606
+ 2611 142
= 17 2612
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
imp 2610 2617
imp 2618 89
imp 2619 89
imp 2603 2620
imp 2621 89
imp 2622 89
imp 362 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2600 1481
all 2632
all 2633
= 2567 2606
imp 2635 89
all 2636
imp 2637 89
+ 2611 2565
= 17 2639
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 2638 2644
imp 2645 89
imp 2646 89
imp 2634 2647
imp 2648 89
imp 2649 89
imp 362 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2130 2658
imp 2631 2659
all 2660
all 2661
imp 2595 2662
imp 2510 2663
imp 2509 2664
all 2665
all 2666
all 2667
imp 549 392
all 2669
* 1702 1543
= 59 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 392
all 2676
imp 2677 412
imp 2677 89
imp 2679 426
imp 2680 89
imp 2678 2681
imp 2682 89
imp 381 2683
imp 1468 2684
all 2685
all 2686
imp 2687 1500
imp 2688 89
imp 2689 89
imp 362 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
= 59 1543
imp 2699 89
all 2700
imp 2701 89
imp 2702 392
all 2703
imp 2704 412
imp 2704 89
imp 2706 426
imp 2707 89
imp 2705 2708
imp 2709 89
imp 381 2710
imp 1273 2711
all 2712
all 2713
imp 2714 1308
imp 2715 89
imp 2716 89
imp 362 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 1468 2711
all 2726
all 2727
= 2567 1486
imp 2729 89
all 2730
imp 2731 89
+ 1491 2565
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 2728 2741
imp 2742 89
imp 2743 89
imp 362 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2725 2752
imp 2698 2753
all 2754
all 2755
= 184 1800
imp 2757 89
all 2758
imp 2759 89
imp 2760 2684
all 2761
all 2762
s 953
* 2764 5
s 2765
= 726 2766
imp 2767 89
all 2768
imp 2769 89
* 1 2766
+ 2771 142
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2770 2777
imp 2778 89
imp 2779 89
imp 2763 2780
imp 2781 89
imp 2782 89
imp 362 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2760 2711
all 2792
all 2793
= 2567 2766
imp 2795 89
all 2796
imp 2797 89
+ 2771 2565
= 17 2799
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2798 2804
imp 2805 89
imp 2806 89
imp 2794 2807
imp 2808 89
imp 2809 89
imp 362 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2725 2818
imp 2791 2819
all 2820
all 2821
imp 2756 2822
imp 2670 2823
all 2824
all 2825
all 2826
all 2827
imp 207 123
imp 1998 2829
all 2830
all 2831
* 1543 854
+ 2833 1564
= 184 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 2684
all 2839
all 2840
* 854 382
+ 2842 727
s 2843
* 2844 5
s 2845
= 726 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 142
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
imp 2859 89
imp 2841 2860
imp 2861 89
imp 2862 89
imp 362 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 829 2766
imp 2872 89
all 2873
imp 2874 89
+ 2771 127
= 17 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2875 2881
imp 2882 89
imp 2883 89
imp 2794 2884
imp 2885 89
imp 2886 89
imp 362 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2838 2711
all 2896
all 2897
= 2567 2846
imp 2899 89
all 2900
imp 2901 89
+ 2851 2565
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
imp 2898 2911
imp 2912 89
imp 2913 89
imp 362 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2895 2922
imp 2871 2923
all 2924
all 2925
imp 2256 2926
all 2927
imp 2595 2928
imp 2510 2929
imp 2509 2930
all 2931
all 2932
all 2933
all 2595
imp 1999 2935
imp 1991 2936
all 2937
all 2938
imp 2147 2205
imp 459 2940
all 2941
all 2942
all 2943
+ 127 17
= 59 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 391
imp 390 2950
all 2951
imp 2952 1994
imp 1994 2952
imp 2954 89
imp 2953 2955
imp 2956 89
all 2957
all 2958
imp 847 2031
all 2960
all 2961
imp 2962 938
imp 2963 89
imp 2964 89
imp 362 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 847 1481
all 2974
all 2975
imp 2976 938
imp 2977 89
imp 2978 89
imp 362 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
+ 854 382
= 184 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 1481
all 2993
all 2994
+ 545 127
s 2996
+ 2997 1
+ 382 142
s 2999
* 3000 5
s 3001
= 2998 3002
imp 3003 89
all 3004
imp 3005 89
* 1 3002
+ 3007 2996
= 17 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3006 3013
imp 3014 89
imp 3015 89
imp 2995 3016
imp 3017 89
imp 3018 89
imp 362 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 2987 3027
all 3028
all 3029
imp 2973 3030
all 3031
all 3032
* 545 683
= 184 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 934
all 3039
all 3040
* 127 142
s 3042
+ 3043 1
* 1110 5
s 3045
= 3044 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 3042
= 17 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
imp 3059 89
imp 3041 3060
imp 3061 89
imp 3062 89
imp 362 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
all 3071
imp 2973 3072
all 3073
all 3074
= 1031 142
imp 3076 89
all 3077
imp 3078 89
= 1 142
imp 1985 3080
imp 549 3081
all 3082
imp 3083 89
imp 3079 3084
imp 3085 89
imp 2222 89
imp 1273 934
all 3088
all 3089
imp 3090 1430
imp 3091 89
imp 3092 89
imp 362 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
* 854 683
= 184 3102
imp 3103 89
all 3104
imp 3105 89
* 887 854
= 59 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 392
all 3112
imp 3113 412
imp 3113 89
imp 3115 426
imp 3116 89
imp 3114 3117
imp 3118 89
imp 381 3119
imp 3106 3120
all 3121
all 3122
* 382 545
s 3124
* 3125 5
s 3126
= 829 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 127
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3123 3141
imp 3142 89
imp 3143 89
imp 362 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
= 13 163
imp 3152 3153
imp 3101 3154
imp 3087 3155
imp 3086 3156
all 3157
all 3158
all 3159
all 3160
= 208 127
= 3044 3127
imp 3163 89
all 3164
imp 3165 89
+ 3132 3042
= 17 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
imp 3166 3172
imp 3173 89
imp 3174 89
imp 3123 3175
imp 3176 89
imp 3177 89
imp 362 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3162 3186
imp 3101 3187
imp 3087 3188
imp 3086 3189
all 3190
all 3191
all 3192
all 3193
= 48 5
imp 3195 89
all 3196
imp 3197 89
imp 3198 206
all 3199
imp 485 119
imp 1998 3201
all 3202
all 3203
imp 2446 391
all 3205
= 1031 5
imp 3207 89
all 3208
imp 3209 89
imp 1985 2133
imp 485 3211
all 3212
imp 3213 89
imp 3210 3214
imp 3215 89
imp 2446 89
imp 3216 3217
all 3218
imp 2446 1992
all 3220
imp 89 89
imp 3221 3222
imp 3222 3221
imp 3224 89
imp 3223 3225
imp 3226 89
all 3227
imp 301 323
= 128 51
imp 3230 89
all 3231
imp 3232 89
imp 3233 206
imp 3234 89
imp 3229 3235
imp 3236 89
imp 3237 119
imp 3101 3238
all 3239
all 3240
imp 3216 3241
all 3242
imp 556 216
imp 132 206
imp 3245 89
imp 3244 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
all 3251
all 3252
imp 216 3248
all 3254
all 3255
all 3256
= 1030 0
imp 3258 2133
= 246 1030
imp 3260 89
all 3261
imp 3262 89
= 7 1030
imp 3264 89
all 3265
imp 3266 89
* 1030 1
+ 3268 5
= 3269 17
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
imp 3263 3276
imp 3277 89
imp 3259 3278
imp 3279 89
imp 207 391
imp 3280 3281
all 3282
all 3283
+ 1 1
= 5 3285
imp 3286 89
all 3287
imp 3288 89
= 3268 5
imp 3290 89
all 3291
imp 3292 89
imp 3289 3293
imp 3293 3289
imp 3295 89
imp 3294 3296
imp 3297 89
all 3298
+ 17 142
+ 3300 1145
+ 17 127
+ 3302 1147
= 3301 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 1155
all 3311
all 3312
all 3313
all 3314
imp 1155 3310
all 3316
all 3317
all 3318
all 3319
+ 2945 1180
= 1179 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 2147
imp 2147 3328
imp 3330 89
imp 3329 3331
imp 3332 89
all 3333
all 3334
all 3335
+ 3302 1
= 3337 5
imp 3338 89
all 3339
imp 3340 89
imp 201 3341
imp 1188 3342
all 3343
all 3344
all 3345
+ 5 127
= 184 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 123
imp 1188 3352
all 3353
all 3354
all 3355
imp 280 119
imp 904 3357
imp 1188 3358
all 3359
all 3360
all 3361
* 0 5
+ 127 3363
+ 17 48
= 3364 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 119
imp 119 3372
imp 3374 89
imp 3373 3375
imp 3376 89
all 3377
all 3378
= 142 0
= 5 127
imp 3380 3381
= 246 545
imp 3383 89
all 3384
imp 3385 89
+ 1147 17
= 3387 142
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 676 3392
imp 3393 89
imp 3386 3394
imp 3395 89
imp 3382 3396
imp 3397 89
imp 3380 321
+ 1147 5
= 3400 127
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 2297 3405
imp 3406 89
imp 3386 3407
imp 3408 89
imp 3399 3409
imp 3410 89
imp 1372 119
imp 119 1372
imp 3413 89
imp 3412 3414
imp 3415 89
imp 3411 3416
imp 3398 3417
all 3418
all 3419
all 3420
all 3421
all 3422
imp 295 3381
+ 302 17
= 3425 142
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 904 3430
imp 3431 89
imp 301 3432
imp 3433 89
imp 3424 3434
imp 3435 89
imp 314 119
imp 3436 3437
all 3438
all 3439
all 3440
all 3441
= 331 0
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 330 3447
imp 3448 89
imp 326 3449
imp 3450 89
imp 2274 3451
imp 3452 89
imp 3453 206
all 3454
all 3455
= 70 127
imp 3457 89
all 3458
imp 3459 89
imp 206 3460
imp 3460 206
imp 3462 89
imp 3461 3463
imp 3464 89
imp 342 3465
all 3466
all 3467
all 3468
+ 142 69
+ 127 70
= 3470 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 320 296
= 331 142
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 330 3484
imp 3485 89
imp 326 3486
imp 3487 89
imp 3479 3488
imp 3489 89
imp 3490 321
all 3491
imp 201 3492
imp 3478 3493
all 3494
all 3495
all 3496
imp 3280 206
all 3498
imp 3289 3499
imp 3499 3289
imp 3501 89
imp 3500 3502
imp 3503 89
all 3504
imp 3289 89
imp 3280 391
all 3507
imp 3506 3508
imp 3508 3506
imp 3510 89
imp 3509 3511
imp 3512 89
all 3513
* 1030 5
+ 3515 51
= 3268 3516
imp 3517 89
all 3518
all 3519
imp 3519 89
imp 3521 89
all 3522
= 3516 3285
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
+ 3268 51
= 5 3530
imp 3531 89
all 3532
imp 3533 89
imp 3506 3534
imp 3534 3506
imp 3536 89
imp 3535 3537
imp 3538 89
all 3539
imp 3293 89
imp 3534 3541
all 3542
= 5 1030
imp 3544 89
imp 1998 3545
imp 3534 3546
all 3547
all 3548
* 0 0
+ 3550 1
= 3551 0
imp 3552 89
all 3553
imp 3554 89
* 51 51
= 246 3556
imp 3557 89
all 3558
imp 3559 89
imp 3560 89
imp 3555 3561
imp 3562 89
imp 201 89
imp 3564 219
all 3565
all 3566
s 520
+ 3568 1
* 6 6
= 3569 3570
imp 3571 89
all 3572
imp 3573 89
all 3574
+ 520 1
= 3576 520
imp 3577 89
all 3578
imp 3579 89
imp 3574 89
imp 3580 3581
imp 3582 89
all 3583
= 3576 17
imp 3585 89
all 3586
imp 3587 89
= 184 3570
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3588 3593
imp 3594 89
= 3576 258
imp 3596 89
all 3597
imp 3598 89
= 995 3570
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3599 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3595 3609
all 3610
all 3611
imp 3595 89
all 3613
imp 3614 89
all 3615
= 5 51
imp 3617 89
imp 3216 89
imp 202 3619
imp 3618 3620
imp 1998 3621
all 3622
all 3623
imp 201 3619
imp 1984 3625
imp 1998 3626
all 3627
all 3628
= 726 127
imp 3630 89
all 3631
imp 3632 89
s 161
+ 3634 1
= 3635 163
imp 3636 89
all 3637
imp 3638 89
imp 123 3639
imp 326 3640
imp 3633 3641
all 3642
all 3643
all 3644
all 3645
= 7 520
imp 3647 89
all 3648
imp 3649 89
imp 3210 3650
all 3651
imp 3595 330
imp 1984 3653
all 3654
all 3655
all 3653
imp 3210 3657
all 3658
imp 2133 89
imp 3660 89
imp 1985 3661
imp 3662 89
imp 3663 89
imp 485 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3619 3669
imp 3210 3670
all 3671
imp 320 89
imp 207 3673
imp 1998 3674
all 3675
all 3676
imp 330 89
imp 3210 3678
imp 3679 89
imp 3680 89
imp 485 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3619 3686
imp 3210 3687
all 3688
* 17 17
+ 3690 1
= 3691 127
imp 3692 89
all 3693
imp 3694 89
= 3576 127
imp 3696 89
all 3697
imp 3698 89
= 829 3570
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3699 3704
imp 3705 89
imp 3706 123
imp 3695 3707
all 3708
all 3709
all 3710
all 3707
imp 485 89
imp 3712 3713
imp 3210 3714
all 3715
imp 3716 89
imp 3210 3717
imp 3718 89
imp 3216 3719
imp 3719 3216
imp 3721 89
imp 3720 3722
imp 3723 89
all 3724
imp 390 89
imp 219 3726
imp 3210 3727
all 3728
imp 3729 1991
imp 3592 3730
imp 1984 3731
all 3732
all 3733
= 1031 1030
imp 3735 89
all 3736
imp 3737 89
= 59 1030
imp 3739 89
all 3740
imp 3741 89
= 1 1030
imp 1985 3743
imp 3742 3744
all 3745
imp 3746 89
imp 3738 3747
imp 3748 89
imp 3743 89
imp 3508 3750
imp 3750 3508
imp 3752 89
imp 3751 3753
imp 3754 89
imp 3216 3755
all 3756
imp 847 1414
all 3758
all 3759
imp 3760 938
imp 3761 89
imp 3762 89
imp 1043 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 2992 1414
all 3772
all 3773
s 1382
+ 3775 1
= 3776 3002
imp 3777 89
all 3778
imp 3779 89
+ 3007 1382
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 89
imp 3774 3789
imp 3790 89
imp 3791 89
imp 1043 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3771 3800
all 3801
all 3802
imp 1105 3803
all 3804
all 3805
all 3806
= 184 2842
imp 3808 89
all 3809
imp 3810 89
imp 3811 1414
all 3812
all 3813
* 382 142
s 3815
* 3816 5
s 3817
= 829 3818
imp 3819 89
all 3820
imp 3821 89
* 1 3818
+ 3823 127
= 17 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3822 3829
imp 3830 89
imp 3831 89
imp 3814 3832
imp 3833 89
imp 3834 89
imp 1043 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 1105 3843
all 3844
all 3845
imp 1105 3846
all 3847
all 3848
all 3849
= 184 51
imp 3851 89
all 3852
imp 3853 89
imp 3854 1059
all 3855
all 3856
s 3515
= 829 3858
imp 3859 89
all 3860
imp 3861 89
* 1 3858
+ 3863 127
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3862 3869
imp 3870 89
imp 3871 89
imp 3857 3872
imp 3873 89
imp 3874 89
imp 1043 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
all 3883
= 184 1030
imp 3885 89
all 3886
imp 3887 89
imp 3888 1059
all 3889
all 3890
* 127 127
s 3892
+ 3893 1
s 1030
* 3895 5
s 3896
= 3894 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 3892
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
imp 3910 89
imp 3891 3911
imp 3912 89
imp 3913 89
imp 1043 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
all 3922
= 17 1030
imp 3924 89
+ 545 1178
+ 0 1180
= 3926 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3258 320
* 1030 17
+ 3937 1
= 3938 127
imp 3939 89
imp 3267 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3263 3945
imp 3946 89
imp 3936 3947
imp 3948 89
imp 847 1289
all 3950
all 3951
imp 3952 938
imp 3953 89
imp 3954 89
imp 1043 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
+ 3690 1145
+ 382 1147
= 3964 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
+ 51 1180
= 1189 3976
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3975 3983
imp 3963 3984
imp 3949 3985
imp 3935 3986
imp 3925 3987
imp 2509 3988
imp 1975 3989
all 3990
all 3991
all 3992
all 3993
imp 1292 1430
imp 3995 89
imp 3996 89
imp 1043 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 1319 119
imp 4005 4006
all 4007
all 4008
all 4009
all 4010
imp 295 206
+ 163 1
= 4013 142
imp 4014 89
imp 2256 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 301 4020
imp 4021 89
imp 4012 4022
imp 4023 89
imp 4024 119
imp 2268 4025
all 4026
all 4027
all 4028
all 4029
+ 17 3515
+ 0 3268
= 4031 4032
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
+ 51 3268
= 4031 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
imp 4040 4048
all 4049
+ 142 3515
= 4051 4032
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
= 3938 1030
imp 4060 89
imp 3267 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 3263 4066
imp 4067 89
imp 3936 4068
imp 4069 89
imp 1105 4048
imp 4070 4071
imp 4059 4072
all 4073
all 4074
all 4075
hyp
= 127 1030
imp 4078 89
+ 382 1145
+ 0 1147
= 4080 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
imp 3258 295
* 1030 127
+ 4091 1
= 4092 142
imp 4093 89
imp 3267 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 3263 4099
imp 4100 89
imp 4090 4101
imp 4102 89
+ 3690 1362
+ 683 1364
= 4104 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 1520
imp 1695 4116
imp 4103 4117
imp 4089 4118
imp 4079 4119
imp 3086 4120
imp 1975 4121
= 1031 545
imp 4123 89
all 4124
imp 4125 89
= 1 545
imp 1985 4127
imp 386 4128
all 4129
imp 4130 89
imp 4126 4131
imp 4132 89
= 142 1030
imp 4134 89
+ 683 1362
+ 0 1364
= 4136 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
= 3938 545
imp 4146 89
imp 3267 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 3263 4152
imp 4153 89
imp 3936 4154
imp 4155 89
imp 847 1559
all 4157
all 4158
imp 4159 938
imp 4160 89
imp 4161 89
imp 1043 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
+ 3690 1442
+ 854 1444
= 4171 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
+ 17 1362
+ 51 1364
= 4183 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4182 4191
imp 4170 4192
imp 4156 4193
imp 4145 4194
imp 4135 4195
imp 4133 4196
imp 1975 4197
all 4198
+ 854 1178
= 4200 3927
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 847 1718
all 4209
all 4210
imp 4211 938
imp 4212 89
imp 4213 89
imp 1043 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
+ 887 1147
= 3964 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 3983
imp 4222 4234
imp 3949 4235
imp 4208 4236
imp 3925 4237
imp 2509 4238
imp 1975 4239
all 4240
all 4241
spec 3993 127 4077
spec 4242 17 4243
spec 4199 5 4244
spec 4122 1 4245
mp 1975 4246 4077
mp 2509 4247 4077
mp 3925 4248 4077
mp 3935 4249 4077
mp 3949 4250 4077
mp 3963 4251 4077
mp 3975 4252 4077
mp 3983 4077 4253
intro 4254
+ 127 69
+ 51 70
= 4256 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
refl 17
law 4265
subst 296 17 1030 4077 4266
+ 545 3515
= 4268 4032
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
+ 382 3515
= 4277 4032
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
= 4092 1030
imp 4286 89
imp 3267 4287
imp 4288 89
imp 4289 89
all 4290
imp 4291 89
imp 3263 4292
imp 4293 89
imp 4090 4294
imp 4295 89
imp 1695 4048
imp 4296 4297
imp 4285 4298
+ 683 3515
= 4300 4032
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 4170 4048
imp 4070 4309
imp 4308 4310
all 4311
spec 4075 127 4077
spec 4312 5 4313
spec 4299 1 4314
+ 382 69
+ 0 70
= 4316 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
subst 4325 17 1030 4077 4077
mp 4276 4315 4326
= 4092 5
imp 4328 89
imp 3267 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 3263 4334
imp 4335 89
imp 4090 4336
imp 4337 89
subst 4338 17 1030 4077 4077
mp 4070 4327 4339
mp 3963 4340 4077
subst 4264 1030 17 4267 4341
mp 3983 4077 4342
intro 4343
mp 3925 4255 4344
intro 4345
dne 4346
intro 4347
intro 4348
intro 4349
intro 4350
intro 4351
intro 4352
gen 4353
gen 4354
gen 4355
gen 4356
intro 4357
imp 3854 1091
all 4359
all 4360
= 1563 3858
imp 4362 89
all 4363
imp 4364 89
+ 3863 545
= 17 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 4373 89
imp 4361 4374
imp 4375 89
imp 4376 89
imp 1043 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4361 3872
imp 4386 89
imp 4387 89
imp 1043 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 3854 1289
all 4397
all 4398
= 726 3858
imp 4400 89
all 4401
imp 4402 89
+ 3863 142
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 4399 4412
imp 4413 89
imp 4414 89
imp 1043 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4399 3872
imp 4424 89
imp 4425 89
imp 1043 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 119
imp 4423 4435
imp 3854 1414
all 4437
all 4438
imp 4439 4412
imp 4440 89
imp 4441 89
imp 1043 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4439 3872
imp 4451 89
imp 4452 89
imp 1043 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 119
imp 4450 4462
all 4463
imp 1273 1559
all 4465
all 4466
imp 4467 1430
imp 4468 89
imp 4469 89
imp 1043 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4467 1308
imp 4479 89
imp 4480 89
imp 1043 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 119
imp 4478 4490
all 4491
all 4492
spec 4010 17 4077
spec 4493 51 4494
spec 4464 1 4495
spec 4436 17 4496
imp 676 1289
all 4498
all 4499
* 258 5
s 4501
= 726 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 142
= 17 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
imp 4515 89
imp 4500 4516
imp 4517 89
imp 4518 89
imp 1043 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
= 51 0
imp 3258 4528
* 1030 51
+ 4530 1
= 4531 1030
imp 4532 89
imp 3267 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 3263 4538
imp 4539 89
imp 4529 4540
imp 4541 89
imp 3258 206
+ 3515 1
= 4544 1030
imp 4545 89
imp 3267 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 3263 4551
imp 4552 89
imp 4543 4553
imp 4554 89
imp 4555 2304
imp 4296 4556
imp 4555 119
imp 4070 4558
all 4559
= 2257 1030
imp 4561 89
imp 2256 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 301 4567
imp 4568 89
imp 2252 4569
imp 4570 89
= 4013 1030
imp 4572 89
imp 2256 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 301 4578
imp 4579 89
imp 4012 4580
imp 4581 89
imp 4582 119
imp 4571 4583
all 4584
all 4585
spec 4029 1030 4077
spec 4586 1030 4587
spec 4560 5 4588
spec 4557 51 4589
mp 4070 4590 4077
+ 4530 0
= 4592 1030
imp 4593 89
imp 3263 4594
imp 4595 89
imp 4535 4542
imp 4548 4070
all 4598
= 281 1030
imp 4600 89
imp 280 4601
imp 4602 89
imp 4603 4571
all 4604
all 4605
spec 2272 1030 4077
spec 4606 1030 4607
spec 4599 51 4608
spec 4597 0 4609
+ 51 51
= 4611 1030
spec 3261 51 4077
= 1 4611
= 4611 1
+ 51 0
s 4616
= 4617 208
add0 51
law 4619
refl 4617
law 4621
subst 4618 4616 51 4620 4622
addS 51 0
law 4624
subst 4615 4617 1030 4623 4625
refl 4611
law 4627
subst 4614 4611 1030 4626 4628
refl 1030
law 4630
subst 3743 1030 4611 4629 4631
mp 4612 4613 4632
intro 4633
mp 3263 4077 4634
= 4592 1
+ 4611 0
add0 4611
law 4638
+ 1 0
= 4592 4640
= 4530 1
* 4611 51
= 4643 1
+ 3556 3556
= 4645 1
+ 51 3556
= 4647 246
spec 56 51 4077
refl 4647
law 4650
subst 4648 3556 51 4649 4651
+ 1 3556
= 4645 4653
refl 4645
law 4655
subst 4654 3556 51 4649 4656
subst 4646 4647 4611 4652 4657
* 4611 1
+ 55 55
= 4659 4660
+ 51 5
* 4662 1
+ 55 59
= 4663 4664
all 4665
spec 80 51 4077
spec 4666 51 4667
spec 4661 51 4668
subst 4644 4645 4611 4658 4669
= 4530 52
refl 4530
law 4672
subst 4671 1030 4611 4629 4673
subst 4642 4643 4611 4670 4674
refl 4592
law 4676
subst 4641 4530 4611 4675 4677
subst 4636 4637 4611 4639 4678
subst 4636 4611 1030 4632 4679
mp 4593 4635 4680
intro 4681
mp 4596 4610 4682
mp 4542 4591 4683
subst 4527 5 51 4684 4077
mp 4396 4497 4685
spec 3883 17 4077
mp 4385 4686 4687
refl 1
law 4689
subst 2133 1 17 4688 4690
spec 4049 17 4077
mp 4059 4692 4077
subst 4048 17 1 4691 4693
intro 4694
intro 4695
intro 4696
gen 4697
gen 4698
gen 4699
mp 4076 4358 4700
intro 4701
imp 3280 89
all 4703
spec 346 1 4077
spec 345 1030 4705
+ 127 3515
= 4707 4041
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
+ 17 3268
= 4051 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
= 8 51
imp 4723 89
all 4724
imp 4725 89
spec 229 1 4077
spec 228 51 4727
spec 469 1 4077
spec 468 51 4729
mp 3277 4077 4077
intro 4731
intro 4732
mp 3279 4077 4733
intro 4734
dne 4735
mp 3263 4736 4634
mp 3267 4077 4077
intro 4738
intro 4739
mp 3275 4737 4740
intro 4741
dne 4742
mp 3267 4730 4743
mp 4726 4728 4744
= 0 1
imp 4746 89
imp 4747 250
imp 112 4748
spec 225 0 4077
spec 4749 1 4750
spec 112 1 4077
mp 112 4751 4752
= 4707 4032
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
+ 127 3268
= 4031 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
= 4707 4715
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 4768
all 4776
spec 1200 1030 4077
spec 4777 1 4778
spec 4776 5 4779
imp 3258 321
= 3269 127
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 3267 4786
imp 4787 89
imp 3263 4788
imp 4789 89
imp 4781 4790
imp 4791 89
+ 142 3268
= 4031 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4792 4800
+ 545 302
= 1248 4802
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 3490 4809
all 4810
spec 2339 5 4077
spec 4811 1030 4812
spec 4801 1 4813
mp 3280 4814 4077
mp 4768 4780 4815
subst 4722 1 0 4077 4816
mp 4760 4077 4817
intro 4818
refl 0
law 4820
subst 206 0 1 4077 4821
mp 206 4819 4822
intro 4823
mp 4747 4753 4824
mp 250 4745 4825
subst 4722 1 51 4826 4816
mp 4714 4077 4827
intro 4828
gen 4829
mp 4704 4706 4830
intro 4831
dne 4832
intro 4833
gen 4834
mp 4050 4702 4835
intro 4836
mp 2265 4077 4077
intro 4838
intro 4839
mp 2267 4077 4840
intro 4841
dne 4842
= 0 17
imp 4844 89
= 2 127
imp 4846 89
all 4847
imp 4848 89
spec 4749 17 4750
spec 112 17 4077
mp 4849 4850 4851
subst 206 0 17 4077 4821
mp 295 4077 4853
intro 4854
mp 4845 4852 4855
mp 301 4843 4856
= 162 545
imp 4858 89
imp 2297 4859
imp 4860 89
imp 4861 89
all 4862
imp 2341 320
imp 4863 89
imp 540 4865
imp 4866 89
imp 4864 4867
mp 4866 4077 4077
intro 4869
intro 4870
mp 4868 4077 4871
intro 4872
dne 4873
= 0 127
imp 4875 89
= 2 142
imp 4877 89
all 4878
imp 4879 89
spec 4749 127 4750
spec 112 127 4077
mp 4880 4881 4882
subst 206 0 127 4077 4821
mp 2341 4077 4884
intro 4885
mp 4876 4883 4886
mp 540 4874 4887
= 127 17
imp 4889 202
+ 2288 5
= 4891 545
imp 4892 89
imp 676 4893
imp 4894 89
= 829 382
imp 4896 89
all 4897
imp 4898 89
* 545 142
+ 4900 17
= 4901 382
imp 4902 89
imp 4899 4903
imp 4904 89
= 7 382
imp 4906 89
all 4907
imp 4908 89
+ 1382 1
= 4910 382
imp 4911 89
imp 4909 4912
imp 4913 89
= 142 127
imp 4915 2305
imp 4916 89
imp 4914 4917
imp 4905 4918
= 726 683
imp 4920 89
all 4921
imp 4922 89
+ 3124 127
= 4924 683
imp 4925 89
imp 4923 4926
imp 4927 89
= 7 683
imp 4929 89
all 4930
imp 4931 89
+ 1362 1
= 4933 683
imp 4934 89
imp 4932 4935
imp 4936 89
= 545 5
= 127 1
imp 4939 89
imp 4938 4940
imp 4941 89
imp 4937 4942
imp 4928 4943
all 4944
= 829 854
imp 4946 89
all 4947
imp 4948 89
* 683 382
+ 4950 17
= 4951 854
imp 4952 89
imp 4949 4953
imp 4954 89
= 7 854
imp 4956 89
all 4957
imp 4958 89
+ 1442 1
= 4960 854
imp 4961 89
imp 4959 4962
imp 4963 89
= 382 5
imp 4965 2305
imp 4966 89
imp 4964 4967
imp 4955 4968
all 4969
all 4970
= 829 887
imp 4972 89
all 4973
imp 4974 89
* 854 127
+ 4976 17
= 4977 887
imp 4978 89
imp 4975 4979
imp 4980 89
= 7 887
imp 4982 89
all 4983
imp 4984 89
+ 1528 1
= 4986 887
imp 4987 89
imp 4985 4988
imp 4989 89
imp 4990 2307
imp 4981 4991
all 4992
all 4993
all 4994
= 2289 1543
imp 4996 89
imp 2287 4997
imp 4998 89
= 2298 1543
imp 5000 89
imp 2297 5001
imp 5002 89
imp 5003 2307
imp 4999 5004
all 5005
all 5006
all 5007
all 5008
spec 2314 545 4077
spec 5009 142 5010
spec 4995 127 5011
spec 4971 5 5012
spec 4945 17 5013
spec 4919 1 5014
mp 4895 5015 4077
mp 4861 5016 4077
mp 4889 4077 4077
intro 5018
intro 5019
mp 4890 5017 5020
intro 5021
dne 5022
intro 5023
mp 4858 4077 4077
intro 5025
intro 5026
mp 4860 4077 5027
intro 5028
dne 5029
mp 4858 5024 5030
intro 5031
mp 2297 4077 4077
intro 5033
intro 5034
mp 4860 4077 5035
intro 5036
dne 5037
mp 2297 5032 5038
intro 5039
mp 4861 5040 4077
mp 4889 4077 5041
intro 5042
gen 5043
mp 4863 4888 5044
intro 5045
dne 5046
intro 5047
mp 2258 4077 4077
intro 5049
intro 5050
mp 2260 4077 5051
intro 5052
dne 5053
mp 2258 5048 5054
intro 5055
mp 2256 4077 4077
intro 5057
intro 5058
mp 2260 4077 5059
intro 5060
dne 5061
mp 2256 5056 5062
intro 5063
mp 2261 5064 4077
mp 37 4077 5065
intro 5066
gen 5067
mp 2263 4857 5068
intro 5069
dne 5070
mp 119 4077 5071
intro 5072
mp 4012 4077 4077
intro 5074
intro 5075
mp 4023 4077 5076
intro 5077
dne 5078
mp 295 5079 4077
subst 2133 1 0 5080 4690
mp 2252 4077 4077
intro 5082
intro 5083
mp 2267 4077 5084
intro 5085
dne 5086
mp 295 5087 4077
subst 2304 0 1 5081 5088
mp 119 4077 5089
intro 5090
mp 2392 5073 5091
intro 5092
dne 5093
intro 5094
intro 5095
gen 5096
gen 5097
gen 5098
gen 5099
mp 4030 4837 5100
intro 5101
imp 2099 1289
all 5103
all 5104
= 726 2105
imp 5106 89
all 5107
imp 5108 89
+ 2110 142
= 17 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5109 5115
imp 5116 89
imp 5117 89
imp 5105 5118
imp 5119 89
imp 5120 89
imp 1043 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5105 2119
imp 5130 89
imp 5131 89
imp 1043 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 119
imp 5129 5141
all 5142
all 5143
imp 4009 5144
all 5145
imp 366 1091
all 5147
all 5148
= 726 349
imp 5150 89
all 5151
imp 5152 89
+ 354 142
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 5161 89
imp 5149 5162
imp 5163 89
imp 5164 89
imp 1043 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5149 1233
imp 5174 89
imp 5175 89
imp 1043 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 119
imp 5173 5185
all 5186
all 5187
ind 4009
imp 366 1289
all 5190
all 5191
imp 5192 1233
imp 5193 89
imp 5194 89
imp 1043 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 391
spec 1246 17 4077
spec 5204 1 5205
mp 5184 5206 4077
subst 2133 1 51 5207 4690
spec 5204 5 5205
mp 5173 5209 4077
subst 2304 51 1 5208 5210
intro 5211
intro 5212
gen 5213
gen 5214
mp 5188 5189 5215
imp 1673 1929
imp 5217 89
imp 5218 89
imp 1043 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
* 1 142
= 17 5228
imp 5229 89
imp 5227 5230
imp 5231 89
imp 5232 89
all 5233
imp 2760 1414
all 5235
all 5236
imp 5237 2884
imp 5238 89
imp 5239 89
imp 1043 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
= 829 1566
imp 5249 89
all 5250
imp 5251 89
+ 1571 127
= 17 5253
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
imp 5252 5258
imp 5259 89
imp 5260 89
imp 1562 5261
imp 5262 89
imp 5263 89
imp 1043 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
* 1 545
= 5 5273
imp 5274 89
imp 5272 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5248 5280
imp 957 1559
all 5282
all 5283
imp 5284 977
imp 5285 89
imp 5286 89
imp 1043 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 1273 1718
all 5296
all 5297
imp 5298 1308
imp 5299 89
imp 5300 89
imp 1043 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
* 1 382
= 5 5310
imp 5311 89
imp 5309 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5295 5317
all 5318
spec 1330 127 4077
spec 5319 17 5320
spec 5281 5 5321
mp 5129 5322 4077
= 17 5273
imp 5324 89
imp 5272 5325
imp 5326 89
imp 5327 89
all 5328
imp 5237 2780
imp 5330 89
imp 5331 89
imp 1043 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
s 887
= 184 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 1559
all 5346
all 5347
s 1564
* 5349 5
s 5350
= 829 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 127
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
imp 5364 89
imp 5348 5365
imp 5366 89
imp 5367 89
imp 1043 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
= 829 1861
imp 5377 89
all 5378
imp 5379 89
+ 1866 127
= 17 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5380 5386
imp 5387 89
imp 5388 89
imp 1859 5389
imp 5390 89
imp 5391 89
imp 1043 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 5312
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5376 5405
imp 957 1718
all 5407
all 5408
imp 5409 977
imp 5410 89
imp 5411 89
imp 1043 5412
imp 5413 89
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
* 5 1778
s 5421
+ 5422 1
= 5423 399
imp 5424 89
all 5425
imp 5426 89
+ 404 5421
= 142 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5427 5433
imp 5434 89
imp 381 5435
imp 1273 5436
all 5437
all 5438
imp 5439 1308
imp 5440 89
imp 5441 89
imp 1043 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
* 1 683
= 5 5451
imp 5452 89
imp 5450 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5420 5458
all 5459
spec 1330 142 4077
spec 5460 127 5461
spec 5406 5 5462
mp 5340 5463 4077
= 142 1
* 17 382
= 5466 1
mp 5324 4077 4077
intro 5468
intro 5469
mp 5326 4077 5470
intro 5471
dne 5472
subst 296 17 5273 5473 4266
= 5466 5310
imp 1562 1902
imp 5476 89
imp 5477 89
imp 1043 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5400 2304
imp 1886 5487
= 184 1702
imp 5489 89
all 5490
imp 5491 89
imp 5492 5436
all 5493
all 5494
* 5341 5
s 5496
= 726 5497
imp 5498 89
all 5499
imp 5500 89
* 1 5497
+ 5502 142
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5501 5508
imp 5509 89
imp 5510 89
imp 5495 5511
imp 5512 89
imp 5513 89
imp 1043 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
= 829 5497
imp 5523 89
all 5524
imp 5525 89
+ 5502 127
= 17 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5534 89
imp 5495 5535
imp 5536 89
imp 5537 89
imp 1043 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 119
imp 5522 5547
all 5548
spec 5549 5 4077
spec 5488 1 5550
= 127 1044
imp 5552 89
imp 5486 5553
mp 5486 4077 4077
intro 5555
intro 5556
mp 5554 4077 5557
intro 5558
dne 5559
mp 5486 5551 5560
mp 5272 4077 4077
intro 5562
intro 5563
mp 5326 4077 5564
intro 5565
dne 5566
mp 5272 5561 5567
refl 1044
law 5569
subst 5475 5 1 5568 5570
subst 5467 5273 17 5474 5571
mp 5552 4077 4077
intro 5573
intro 5574
mp 5554 4077 5575
intro 5576
dne 5577
subst 5465 1044 17 5572 5578
mp 4889 4077 5579
intro 5580
gen 5581
mp 5329 5464 5582
intro 5583
dne 5584
mp 37 4077 5585
intro 5586
gen 5587
mp 5234 5323 5588
intro 5589
dne 5590
intro 5591
intro 5592
gen 5593
gen 5594
intro 5595
gen 5596
mp 5146 5216 5597
gen 5598
mp 4011 5102 5599
intro 5600
= 1156 1513
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 3258 3080
= 3269 545
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 3267 5614
imp 5615 89
imp 3263 5616
imp 5617 89
imp 5609 5618
imp 5619 89
imp 5620 89
all 5621
imp 320 4127
= 331 382
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 330 5628
imp 5629 89
imp 326 5630
imp 5631 89
imp 5623 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
spec 346 127 4077
spec 5637 1030 5638
+ 142 1362
= 5640 4184
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
= 59 1702
imp 5648 89
all 5649
imp 5650 89
imp 5651 392
all 5652
imp 5653 412
imp 5653 89
imp 5655 426
imp 5656 89
imp 5654 5657
imp 5658 89
imp 381 5659
imp 1856 5660
all 5661
all 5662
imp 5663 5389
imp 5664 89
imp 5665 89
imp 362 5666
imp 5667 89
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
= 59 1778
imp 5677 89
all 5678
imp 5679 89
imp 5680 392
all 5681
imp 5682 412
imp 5682 89
imp 5684 426
imp 5685 89
imp 5683 5686
imp 5687 89
imp 381 5688
imp 847 5689
all 5690
all 5691
imp 5692 938
imp 5693 89
imp 5694 89
imp 362 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
spec 1028 142 4077
spec 5706 142 5707
+ 545 1442
= 5709 1663
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
* 854 854
* 5 5717
s 5718
+ 5719 1
= 5720 399
imp 5721 89
all 5722
imp 5723 89
+ 404 5718
= 142 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5724 5730
imp 5731 89
imp 381 5732
imp 1856 5733
all 5734
all 5735
imp 5736 5389
imp 5737 89
imp 5738 89
imp 1043 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
* 887 887
* 5 5750
s 5751
+ 5752 1
= 5753 399
imp 5754 89
all 5755
imp 5756 89
+ 404 5751
= 142 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5757 5763
imp 5764 89
imp 381 5765
imp 847 5766
all 5767
all 5768
imp 5769 938
imp 5770 89
imp 5771 89
imp 1043 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
spec 1143 3690 4077
spec 5783 142 5784
+ 382 1528
= 5786 1531
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
= 1643 1531
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
+ 17 1530
= 5786 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
+ 683 1752
+ 127 1754
= 5809 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
= 5809 1942
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 1949 5824
imp 5817 5825
* 1543 5
+ 854 5827
* 1543 1
+ 127 5829
= 5828 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
+ 127 5827
+ 17 5829
= 5838 5839
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
= 5828 5839
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5846 5853
imp 5837 5854
all 5855
* 1702 5
+ 142 5857
* 1702 1
+ 127 5859
= 5858 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
+ 127 5857
+ 17 5859
= 5868 5869
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
= 5858 5869
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5876 5883
imp 5867 5884
all 5885
all 5886
spec 1176 382 4077
spec 5887 142 5888
spec 5856 1 5889
spec 5826 51 5890
+ 382 1530
= 1643 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
= 1753 5810
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 1949 5906
+ 17 5827
= 5908 5830
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5846 5915
all 5916
spec 1200 382 4077
spec 5917 1 5918
spec 5907 142 5919
imp 1856 5436
all 5921
all 5922
+ 1564 1
= 5924 1861
imp 5925 89
all 5926
imp 5927 89
+ 1866 683
= 17 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5928 5934
imp 5935 89
imp 5936 89
imp 5923 5937
imp 5938 89
imp 5939 89
imp 1043 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5492 5766
all 5949
all 5950
imp 5951 5511
imp 5952 89
imp 5953 89
imp 1043 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
* 5 1783
s 5963
+ 5964 1
= 5965 399
imp 5966 89
all 5967
imp 5968 89
+ 404 5963
= 142 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5969 5975
imp 5976 89
imp 381 5977
imp 5492 5978
all 5979
all 5980
imp 5981 5535
imp 5982 89
imp 5983 89
imp 1043 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5992 1949
imp 5962 5993
* 1543 1543
* 5 5995
s 5996
+ 5997 1
= 5998 399
imp 5999 89
all 6000
imp 6001 89
+ 404 5996
= 142 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 381 6010
imp 1782 6011
all 6012
all 6013
= 726 1804
imp 6015 89
all 6016
imp 6017 89
+ 1809 142
= 17 6019
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
imp 6018 6024
imp 6025 89
imp 6026 89
imp 6014 6027
imp 6028 89
imp 6029 89
imp 1043 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
v n14
* 5 6039
s 6040
+ 6041 1
= 6042 399
imp 6043 89
all 6044
imp 6045 89
+ 404 6040
= 142 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6046 6052
imp 6053 89
imp 381 6054
imp 1782 6055
all 6056
all 6057
= 829 1804
imp 6059 89
all 6060
imp 6061 89
+ 1809 127
= 17 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6062 6068
imp 6069 89
imp 6070 89
imp 6058 6071
imp 6072 89
imp 6073 89
imp 1043 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 5846
imp 6038 6083
all 6084
* 1702 1702
* 5 6086
s 6087
+ 6088 1
= 6089 399
imp 6090 89
all 6091
imp 6092 89
+ 404 6087
= 142 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6093 6099
imp 6100 89
imp 381 6101
imp 1273 6102
all 6103
all 6104
imp 6105 1430
imp 6106 89
imp 6107 89
imp 1043 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
v n15
* 5 6117
s 6118
+ 6119 1
= 6120 399
imp 6121 89
all 6122
imp 6123 89
+ 404 6118
= 142 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 381 6132
imp 1273 6133
all 6134
all 6135
imp 6136 1308
imp 6137 89
imp 6138 89
imp 1043 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 5876
imp 6116 6148
all 6149
all 6150
* 545 545
+ 6152 1528
+ 887 1530
= 6153 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
* 382 382
+ 6162 1752
= 6163 1942
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
* 1778 1778
* 5 6171
s 6172
+ 6173 1
= 6174 399
imp 6175 89
all 6176
imp 6177 89
+ 404 6172
= 142 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
imp 381 6186
imp 1273 6187
all 6188
all 6189
imp 6190 1430
imp 6191 89
imp 6192 89
imp 1043 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
* 1778 5
+ 127 6202
* 1778 1
+ 17 6204
= 6203 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 1319 6212
imp 6201 6213
all 6214
all 6215
all 6216
imp 6170 6217
* 1783 5
+ 127 6219
* 1783 1
+ 17 6221
= 6220 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 1319 6229
imp 1441 6230
all 6231
all 6232
all 6233
imp 5846 6234
all 6235
spec 1460 382 4077
spec 6236 3892 6237
spec 6218 683 6238
mp 6161 6239 4077
spec 6151 545 6240
spec 6085 1 6241
spec 5994 142 6242
mp 5747 6243 4077
mp 5948 6244 4077
mp 5899 5920 6245
mp 5808 5891 6246
imp 5492 5689
all 6248
all 6249
imp 6250 5511
imp 6251 89
imp 6252 89
imp 362 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 549 391
imp 925 6262
all 6263
imp 386 391
imp 1472 6265
all 6266
= 1563 1804
imp 6268 89
all 6269
imp 6270 89
+ 1809 545
= 17 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 6279 89
imp 1799 6280
imp 6281 89
imp 6282 89
imp 362 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
+ 51 1754
= 1753 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 1695 6299
imp 6291 6300
imp 6267 6301
imp 1975 6302
imp 2022 391
imp 2702 6304
all 6305
= 184 1783
imp 6307 89
all 6308
imp 6309 89
= 59 6039
imp 6311 89
all 6312
imp 6313 89
imp 6314 392
all 6315
imp 6316 412
imp 6316 89
imp 6318 426
imp 6319 89
imp 6317 6320
imp 6321 89
imp 381 6322
imp 6310 6323
all 6324
all 6325
s 1702
* 6327 5
s 6328
= 726 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 142
= 17 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
imp 6342 89
imp 6326 6343
imp 6344 89
imp 6345 89
imp 362 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
+ 51 5829
= 5908 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 4170 6362
imp 6354 6363
imp 6306 6364
imp 1975 6365
all 6366
imp 5651 1462
all 6368
= 184 6039
imp 6370 89
all 6371
imp 6372 89
= 59 6117
imp 6374 89
all 6375
imp 6376 89
imp 6377 392
all 6378
imp 6379 412
imp 6379 89
imp 6381 426
imp 6382 89
imp 6380 6383
imp 6384 89
imp 381 6385
imp 6373 6386
all 6387
all 6388
s 1778
* 6390 5
s 6391
= 726 6392
imp 6393 89
all 6394
imp 6395 89
* 1 6392
+ 6397 142
= 17 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6396 6403
imp 6404 89
imp 6405 89
imp 6389 6406
imp 6407 89
imp 6408 89
imp 362 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
+ 17 5857
+ 51 5859
= 6418 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 1105 6426
imp 6417 6427
imp 6369 6428
imp 1975 6429
all 6430
all 6431
spec 1979 382 4077
spec 6432 127 6433
spec 6367 5 6434
spec 6303 1 6435
mp 1975 6436 4077
= 1444 142
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6264 6442
imp 6442 6264
imp 6444 89
imp 6443 6445
= 1031 683
imp 6447 89
all 6448
imp 6449 89
= 1 683
imp 1985 6451
imp 925 6452
all 6453
imp 6454 89
imp 6450 6455
imp 6456 89
= 1031 854
imp 6458 89
all 6459
imp 6460 89
= 1 854
imp 1985 6462
imp 1472 6463
all 6464
imp 6465 89
imp 6461 6466
imp 6467 89
imp 1472 1992
all 6469
= 1530 5
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6470 6475
imp 6475 6470
imp 6477 89
imp 6476 6478
imp 6479 89
imp 6468 6480
spec 2006 382 4077
spec 6481 127 6482
mp 6457 6483 4077
mp 6444 4077 4077
intro 6485
intro 6486
mp 6446 6484 6487
intro 6488
dne 6489
+ 887 1528
+ 0 1530
= 6491 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
= 6153 6492
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
+ 6152 1530
= 6491 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
+ 1543 1752
+ 6162 1754
= 6515 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
= 6515 1942
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6170 6530
imp 6523 6531
+ 1702 5827
= 6533 5830
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
= 6533 5839
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 5846 6547
imp 6540 6548
all 6549
spec 5887 683 5888
spec 6550 3892 6551
spec 6532 0 6552
= 1753 6516
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6170 6560
spec 5917 3892 5918
spec 6561 683 6562
mp 6161 6563 4077
mp 6514 6553 6564
* 0 127
spec 49 127 4077
* 0 382
+ 6568 1754
= 1753 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
refl 3892
law 6577
+ 545 1528
= 6579 6492
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
+ 382 1752
+ 0 1754
= 6587 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
all 6593
imp 6594 89
* 382 17
+ 6596 1752
* 0 17
+ 6598 1754
= 6597 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6595 6606
+ 683 5827
= 6608 5830
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
* 683 17
+ 6616 5827
+ 529 5829
= 6617 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6615 6625
all 6626
+ 161 5857
+ 529 5859
= 6628 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 5867 6636
all 6637
all 6638
spec 1344 382 4077
spec 6639 127 6640
spec 6627 0 6641
spec 6607 127 6642
= 1753 6588
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6474 6650
spec 2017 382 4077
spec 6651 127 6652
mp 6441 6653 4077
mp 6586 6643 6654
subst 6576 3892 3892 6578 6655
subst 6170 6566 0 6567 6656
mp 6506 6565 6657
mp 6499 4077 6658
intro 6659
mp 6442 6490 6660
mp 6264 6437 6661
mp 6261 6662 4077
imp 676 1414
all 6664
all 6665
imp 6666 4516
imp 6667 89
imp 6668 89
imp 1043 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
* 1030 545
= 246 683
imp 6679 89
all 6680
imp 6681 89
+ 51 6678
= 6683 382
imp 6682 6684
+ 683 1
= 6686 51
imp 6687 89
all 6688
imp 6689 89
= 6678 0
imp 6690 6691
imp 6692 89
imp 6685 6693
imp 6694 89
= 246 854
imp 6696 89
all 6697
imp 6698 89
imp 6699 6679
+ 854 1
= 6701 51
imp 6702 89
all 6703
imp 6704 89
imp 6705 206
imp 6706 89
imp 6700 6707
imp 6708 89
imp 6709 2304
imp 6291 6710
= 246 887
imp 6712 89
all 6713
imp 6714 89
imp 6715 6696
+ 887 1
= 6717 51
imp 6718 89
all 6719
imp 6720 89
imp 6721 206
imp 6722 89
imp 6716 6723
imp 6724 89
imp 6725 119
imp 6354 6726
all 6727
spec 3242 382 4077
mp 6457 6729 4077
spec 6728 5 6730
spec 6711 6678 6731
mp 6261 6732 4077
imp 6679 6709
= 8 854
= 25 887
imp 6736 89
all 6737
imp 6738 89
imp 6739 6735
= 6717 17
imp 6741 89
all 6742
imp 6743 89
imp 6744 206
imp 6745 89
imp 6740 6746
imp 6747 89
imp 6735 6748
all 6749
spec 3256 382 4077
spec 6750 51 6751
spec 6734 6678 6752
* 1030 382
+ 51 6754
= 6755 1
+ 6678 17
= 17 382
imp 3258 6758
= 829 1030
imp 6760 89
all 6761
imp 6762 89
+ 3268 127
= 6764 683
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6763 6769
imp 6770 89
imp 3263 6771
imp 6772 89
imp 6759 6773
imp 6774 89
imp 3258 1830
+ 6754 1
= 6777 683
imp 6778 89
imp 3267 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 3263 6784
imp 6785 89
imp 6776 6786
imp 6787 89
= 382 0
imp 3258 6789
* 1030 683
+ 6791 1
= 6792 854
imp 6793 89
imp 3267 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
imp 3263 6799
imp 6800 89
imp 6790 6801
imp 6802 89
imp 3258 6451
= 3269 854
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 3267 6809
imp 6810 89
imp 3263 6811
imp 6812 89
imp 6804 6813
imp 6814 89
imp 6815 6778
imp 6803 6816
= 3938 887
imp 6818 89
imp 3267 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 3263 6824
imp 6825 89
imp 3936 6826
imp 6827 89
imp 3258 6462
= 3269 887
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
imp 3267 6834
imp 6835 89
imp 3263 6836
imp 6837 89
imp 6829 6838
imp 6839 89
= 4544 854
imp 6840 6841
imp 6828 6842
all 6843
= 2257 1543
imp 6845 89
imp 2256 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 301 6851
imp 6852 89
imp 2252 6853
imp 6854 89
= 1 887
imp 295 6856
= 303 1543
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 280 6862
imp 6863 89
imp 301 6864
imp 6865 89
imp 6857 6866
imp 6867 89
= 281 887
imp 6868 6869
imp 6855 6870
all 6871
all 6872
spec 2327 382 4077
spec 6873 1030 6874
spec 6844 545 6875
spec 6817 17 6876
mp 6788 6877 4077
mp 6775 6878 4077
= 6755 6777
imp 6815 391
= 382 1030
imp 6882 89
all 6881
imp 6884 6883
imp 6883 6884
imp 6886 89
imp 6885 6887
spec 3756 382 4077
mp 6457 6889 4077
mp 6886 4077 4077
intro 6891
intro 6892
mp 6888 6890 6893
intro 6894
dne 6895
mp 6883 6896 4077
spec 6881 17 6897
mp 6775 6898 4077
subst 296 17 51 6899 4266
+ 545 545
+ 51 6901
+ 6678 51
+ 6754 51
= 1 6904
= 6904 1
+ 6901 51
+ 382 382
+ 6908 51
= 6909 1
+ 51 545
+ 545 6911
+ 382 246
+ 382 1
+ 51 6914
= 6913 6915
+ 683 8
+ 5 6686
= 6917 6918
all 6919
spec 34 545 4077
spec 6920 51 6921
spec 6916 545 6922
+ 545 51
+ 545 6924
+ 382 51
+ 382 6926
= 6927 6914
+ 1 382
= 6914 6929
spec 15 545 4077
spec 6930 51 6931
refl 6925
law 6933
subst 6928 6924 6911 6932 6934
+ 6908 1
+ 382 6914
= 6936 6937
+ 683 5
+ 6939 1
= 6940 6917
all 6941
spec 23 545 4077
spec 6942 545 6943
spec 6938 51 6944
subst 6910 6925 6912 6935 6945
subst 6910 6912 6902 6923 6946
+ 1 51
= 6904 6948
= 6754 1
* 4611 545
* 4611 382
= 6952 1
* 51 545
+ 6954 6954
* 51 382
+ 6956 6956
= 6957 1
+ 545 6954
+ 382 6956
= 6960 6914
spec 56 545 4077
refl 6959
law 6963
subst 6961 6954 545 6962 6964
+ 1 6956
= 6957 6966
refl 6955
law 6968
subst 6967 6954 545 6962 6969
subst 6958 6959 6901 6965 6970
spec 4661 545 4668
subst 6953 6955 6901 6971 6972
= 6754 5310
refl 6678
law 6975
subst 6974 1030 4611 4629 6976
subst 6950 6951 6901 6973 6977
refl 6903
law 6979
subst 6949 6678 6901 6978 6980
subst 6906 6907 6902 6947 6981
subst 6905 6903 6902 6982 6980
= 6755 246
refl 6683
law 6985
subst 6984 6678 6901 6978 6986
subst 6756 6902 6903 6983 6987
subst 6880 51 17 6900 6988
subst 6756 6757 382 6879 6989
mp 6684 6753 6990
mp 6695 6733 6991
refl 5
law 6993
subst 321 5 6678 6992 6994
imp 5951 5535
imp 6996 89
imp 6997 89
imp 1043 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
* 1030 1702
= 184 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 1414
all 7012
all 7013
* 1030 887
s 7015
* 7016 5
s 7017
= 829 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 127
= 17 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
imp 7031 89
imp 7014 7032
imp 7033 89
imp 7034 89
imp 1043 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7006 7043
imp 847 6011
all 7045
all 7046
imp 7047 938
imp 7048 89
imp 7049 89
imp 1043 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
= 184 6754
imp 7059 89
all 7060
imp 7061 89
imp 7062 1559
all 7063
all 7064
* 1030 142
s 7066
* 7067 5
s 7068
= 829 7069
imp 7070 89
all 7071
imp 7072 89
* 1 7069
+ 7074 127
= 17 7075
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
imp 7073 7080
imp 7081 89
imp 7082 89
imp 7065 7083
imp 7084 89
imp 7085 89
imp 1043 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7058 7094
all 7095
imp 3888 1289
all 7097
all 7098
s 6162
+ 7100 1
= 7101 3897
imp 7102 89
all 7103
imp 7104 89
+ 3902 6162
= 17 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
imp 7113 89
imp 7099 7114
imp 7115 89
imp 7116 89
imp 1043 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 3888 1414
all 7126
all 7127
= 829 3897
imp 7129 89
all 7130
imp 7131 89
+ 3902 127
= 17 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7140 89
imp 7128 7141
imp 7142 89
imp 7143 89
imp 1043 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7062 1718
all 7153
all 7154
imp 7155 7083
imp 7156 89
imp 7157 89
imp 1043 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 1105 7166
all 7167
all 7168
imp 7152 7169
imp 3811 5436
all 7171
all 7172
imp 7173 3832
imp 7174 89
imp 7175 89
imp 1043 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 1105 7184
all 7185
all 7186
imp 4170 7187
all 7188
spec 3849 127 4077
spec 7189 1030 7190
spec 7170 3892 7191
spec 3922 127 4077
mp 7125 7192 7193
spec 7096 545 7194
spec 7044 1 7195
mp 5747 7196 4077
subst 6677 6678 5 6995 7197
mp 3963 6663 7198
mp 5800 6247 7199
mp 5793 4077 7200
intro 7201
gen 7202
mp 5749 5785 7203
intro 7204
dne 7205
mp 5716 4077 7206
intro 7207
gen 7208
mp 5676 5708 7209
intro 7210
dne 7211
mp 5647 4077 7212
intro 7213
gen 7214
mp 5622 5639 7215
intro 7216
dne 7217
mp 5608 4077 7218
intro 7219
gen 7220
mp 3974 4077 7221
intro 7222
dne 7223
intro 7224
intro 7225
intro 7226
intro 7227
intro 7228
intro 7229
intro 7230
gen 7231
gen 7232
gen 7233
gen 7234
mp 3994 5601 7235
intro 7236
imp 3854 1217
all 7238
all 7239
imp 7240 3872
imp 7241 89
imp 7242 89
imp 1043 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 3888 1217
all 7252
all 7253
= 3044 3897
imp 7255 89
all 7256
imp 7257 89
+ 3902 3042
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 89
imp 7254 7267
imp 7268 89
imp 7269 89
imp 1043 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7251 7278
spec 1138 1 4077
spec 1137 51 7280
spec 7279 1 7281
spec 3883 1 4077
mp 3883 7282 7283
gen 7284
mp 3923 7237 7285
intro 7286
spec 56 1 4077
= 3044 3858
imp 7289 89
all 7290
imp 7291 89
+ 3863 3042
= 17 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7292 7298
imp 7299 89
imp 7300 89
imp 7240 7301
imp 7302 89
imp 7303 89
imp 1043 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 1244 7312
spec 1137 0 7280
spec 7313 51 7314
spec 1074 1 4077
mp 1074 7315 7316
subst 7251 55 1 7288 7317
gen 7318
mp 3884 7287 7319
intro 7320
* 854 953
= 184 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 1414
all 7327
all 7328
* 382 725
s 7330
* 7331 5
s 7332
= 829 7333
imp 7334 89
all 7335
imp 7336 89
* 1 7333
+ 7338 127
= 17 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7337 7344
imp 7345 89
imp 7346 89
imp 7329 7347
imp 7348 89
imp 7349 89
imp 1043 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 1269 7358
all 7359
imp 3845 7360
all 7361
* 683 0
= 184 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 1289
all 7368
all 7369
* 545 0
s 7371
* 7372 5
s 7373
= 829 7374
imp 7375 89
all 7376
imp 7377 89
* 1 7374
+ 7379 127
= 17 7380
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 7378 7385
imp 7386 89
imp 7387 89
imp 7370 7388
imp 7389 89
imp 7390 89
imp 1043 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 1244 7399
all 7400
ind 3845
* 854 0
= 184 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 1414
all 7408
all 7409
* 382 0
s 7411
* 7412 5
s 7413
= 829 7414
imp 7415 89
all 7416
imp 7417 89
* 1 7414
+ 7419 127
= 17 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7418 7425
imp 7426 89
imp 7427 89
imp 7410 7428
imp 7429 89
imp 7430 89
imp 1043 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 5184 391
spec 1246 5 4077
spec 7440 1 7441
mp 1244 7442 4077
subst 2133 1 51 7443 4690
= 1031 4502
imp 7445 89
all 7446
imp 7447 89
+ 4507 51
= 17 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7448 7454
imp 7455 89
imp 7456 89
imp 6666 7457
imp 7458 89
imp 7459 89
imp 1043 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
* 17 0
* 127 0
= 1 7470
mul0 17
law 7472
refl 7469
law 7474
subst 7471 7469 0 7473 7475
spec 1074 127 4077
subst 7468 0 7469 7476 7477
subst 7439 51 1 7444 7478
intro 7479
gen 7480
mp 7401 7402 7481
= 5 5228
imp 7483 89
imp 5227 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 5140 7489
imp 957 1414
all 7491
all 7492
imp 7493 977
imp 7494 89
imp 7495 89
imp 1043 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 4489 5275
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7504 7509
all 7510
spec 1330 17 4077
spec 7511 5 7512
spec 7490 1 7513
mp 1269 7514 4077
* 887 1564
= 184 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 1559
all 7521
all 7522
* 683 727
s 7524
* 7525 5
s 7526
= 726 7527
imp 7528 89
all 7529
imp 7530 89
* 1 7527
+ 7532 142
= 17 7533
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7531 7538
imp 7539 89
imp 7540 89
imp 7523 7541
imp 7542 89
imp 7543 89
imp 1043 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
* 1543 1800
= 184 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 1718
all 7558
all 7559
s 7322
* 7561 5
s 7562
= 829 7563
imp 7564 89
all 7565
imp 7566 89
* 1 7563
+ 7568 127
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7567 7574
imp 7575 89
imp 7576 89
imp 7560 7577
imp 7578 89
imp 7579 89
imp 1043 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
subst 321 5 1320 4077 6994
imp 676 1718
all 7590
all 7591
* 142 683
s 7593
+ 7594 1
= 7595 4502
imp 7596 89
all 7597
imp 7598 89
+ 4507 7593
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
imp 7607 89
imp 7592 7608
imp 7609 89
imp 7610 89
imp 1043 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
+ 161 142
* 142 183
+ 1382 545
= 7622 1
+ 1346 142
* 545 258
= 1 7625
= 7625 1
+ 51 17
* 142 7628
+ 51 127
* 545 7630
= 7631 1
+ 142 1346
+ 545 1
+ 1 545
= 7634 7635
spec 15 142 4077
spec 7636 1346 7637
* 142 51
+ 7639 161
* 545 51
+ 7641 1382
= 7642 1
+ 142 161
+ 545 1382
= 7645 7634
= 1147 5273
spec 66 142 4077
spec 7647 17 7648
refl 7644
law 7650
subst 7646 161 1346 7649 7651
+ 1 1382
= 7642 7653
spec 53 142 4077
refl 7640
law 7656
subst 7654 7639 142 7655 7657
subst 7643 7644 7633 7652 7658
* 545 246
+ 7641 1147
= 7660 7661
* 382 8
+ 1362 1364
= 7663 7664
all 7665
spec 74 142 4077
spec 7666 51 7667
spec 7662 17 7668
subst 7632 7640 7633 7659 7669
subst 7632 7633 7624 7638 7670
= 7625 1147
= 258 1
+ 17 51
+ 1 127
= 128 7675
spec 15 17 4077
spec 7676 51 7677
+ 127 51
= 1 7679
= 7679 1
+ 17 0
s 7682
+ 127 0
s 7684
= 7685 208
add0 17
law 7687
refl 7683
law 7689
subst 7686 7682 17 7688 7690
addS 17 0
law 7692
subst 7681 7683 183 7691 7693
refl 7674
law 7695
subst 7680 7674 183 7694 7696
subst 7673 7674 7628 7678 7697
refl 7621
law 7699
subst 7672 183 7628 7698 7700
subst 7627 7629 7624 7671 7701
subst 7626 7621 7624 7702 7700
= 7622 7635
refl 7620
law 7705
subst 7704 161 1346 7649 7706
subst 7623 7624 7621 7703 7707
+ 953 1
= 7709 1566
imp 7710 89
all 7711
imp 7712 89
+ 1571 382
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
imp 7721 89
imp 1562 7722
imp 7723 89
imp 7724 89
imp 1043 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
+ 2833 1543
= 184 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 1718
all 7739
all 7740
s 2288
+ 7742 1
+ 2842 854
s 7744
* 7745 5
s 7746
= 7743 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 2288
= 17 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
imp 7760 89
imp 7741 7761
imp 7762 89
imp 7763 89
imp 1043 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 5400 7772
imp 847 5436
all 7774
all 7775
imp 7776 938
imp 7777 89
imp 7778 89
imp 1043 7779
imp 7780 89
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
all 7785
imp 7786 89
* 1702 887
+ 7788 382
= 184 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 5436
all 7794
all 7795
+ 2511 142
s 7797
* 7798 5
s 7799
= 3776 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 1382
= 17 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
imp 7813 89
imp 7796 7814
imp 7815 89
imp 7816 89
imp 1043 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7787 7825
all 7826
imp 2515 1559
all 7828
all 7829
= 829 2536
imp 7831 89
all 7832
imp 7833 89
+ 2541 127
= 17 7835
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 7834 7840
imp 7841 89
imp 7842 89
imp 7830 7843
imp 7844 89
imp 7845 89
imp 1043 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
= 184 2833
imp 7855 89
all 7856
imp 7857 89
imp 7858 1718
all 7859
all 7860
s 2842
* 7862 5
s 7863
= 829 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 127
= 17 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 89
imp 7861 7878
imp 7879 89
imp 7880 89
imp 1043 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 847 5978
all 7890
all 7891
imp 7892 938
imp 7893 89
imp 7894 89
imp 1043 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
* 1778 1543
+ 7904 382
= 184 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 5978
all 7910
all 7911
+ 2833 142
s 7913
* 7914 5
s 7915
= 3776 7916
imp 7917 89
all 7918
imp 7919 89
* 1 7916
+ 7921 1382
= 17 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7920 7927
imp 7928 89
imp 7929 89
imp 7912 7930
imp 7931 89
imp 7932 89
imp 1043 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7903 7941
all 7942
all 7943
imp 7889 7944
imp 847 6055
all 7946
all 7947
imp 7948 938
imp 7949 89
imp 7950 89
imp 1043 7951
imp 7952 89
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 2992 6055
all 7960
all 7961
imp 7962 3789
imp 7963 89
imp 7964 89
imp 1043 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7959 7973
all 7974
all 7975
imp 7787 7976
all 7977
spec 3806 545 4077
spec 7978 161 7979
spec 7945 1 7980
imp 5227 7889
spec 7982 1 4077
mp 1319 7983 4077
mp 7854 7981 7984
spec 7827 142 7985
spec 7773 127 7986
mp 7733 7987 4077
subst 7619 7620 7621 7708 7988
subst 7588 1320 5 7589 7989
intro 7990
mp 1321 4077 4077
intro 7992
intro 7993
mp 1323 4077 7994
intro 7995
dne 7996
mp 1321 7991 7997
intro 7998
mp 1319 4077 4077
intro 8000
intro 8001
mp 1323 4077 8002
intro 8003
dne 8004
mp 1319 7999 8005
intro 8006
mp 1324 8007 4077
mp 7552 4077 8008
intro 8009
gen 8010
mp 1326 7515 8011
intro 8012
dne 8013
intro 8014
gen 8015
intro 8016
gen 8017
mp 7362 7482 8018
intro 8019
gen 8020
gen 8021
gen 8022
mp 3850 7321 8023
intro 8024
+ 854 953
= 184 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 1414
all 8031
all 8032
+ 382 725
s 8034
* 8035 5
s 8036
= 3776 8037
imp 8038 89
all 8039
imp 8040 89
* 1 8037
+ 8042 1382
= 17 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
imp 8050 89
imp 8033 8051
imp 8052 89
imp 8053 89
imp 1043 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 7504 8062
all 8063
imp 3802 8064
all 8065
+ 683 0
= 184 8067
imp 8068 89
all 8069
imp 8070 89
imp 8071 1289
all 8072
all 8073
+ 545 0
s 8075
* 8076 5
s 8077
= 7743 8078
imp 8079 89
all 8080
imp 8081 89
* 1 8078
+ 8083 2288
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8082 8089
imp 8090 89
imp 8091 89
imp 8074 8092
imp 8093 89
imp 8094 89
imp 1043 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 5203 8103
all 8104
ind 3802
+ 854 0
= 184 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 1414
all 8112
all 8113
+ 382 0
s 8115
* 8116 5
s 8117
= 829 8118
imp 8119 89
all 8120
imp 8121 89
* 1 8118
+ 8123 127
= 17 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
imp 8131 89
imp 8114 8132
imp 8133 89
imp 8134 89
imp 1043 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
= 1 69
= 70 17
imp 366 1414
all 8146
all 8147
imp 8148 1233
imp 8149 89
imp 8150 89
imp 1043 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 391
spec 1246 127 4077
spec 8160 1 8161
mp 5203 8162 4077
subst 2133 1 51 8163 4690
spec 53 5 4077
subst 8145 51 1 8164 8165
refl 59
law 8167
subst 8144 59 5 8166 8168
= 1563 4502
imp 8170 89
all 8171
imp 8172 89
+ 4507 545
= 17 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8173 8179
imp 8180 89
imp 8181 89
imp 6666 8182
imp 8183 89
imp 8184 89
imp 1043 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
= 1 7684
refl 7682
law 8195
subst 8194 7682 17 7688 8196
subst 8193 17 7682 8197 4077
subst 8143 5 59 8169 8198
intro 8199
gen 8200
mp 8105 8106 8201
imp 2099 1559
all 8203
all 8204
imp 8205 2119
imp 8206 89
imp 8207 89
imp 1043 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 1940 5312
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8216 8221
spec 5460 5 5461
spec 8222 1 8223
mp 7504 8224 4077
+ 887 1564
= 184 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 1559
all 8231
all 8232
+ 3816 1
+ 683 727
s 8235
* 8236 5
s 8237
= 8234 8238
imp 8239 89
all 8240
imp 8241 89
* 1 8238
+ 8243 3815
= 17 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
imp 8251 89
imp 8233 8252
imp 8253 89
imp 8254 89
imp 1043 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
+ 1543 1800
= 184 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 1718
all 8269
all 8270
s 8026
* 8272 5
s 8273
= 829 8274
imp 8275 89
all 8276
imp 8277 89
* 1 8274
+ 8279 127
= 17 8280
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 8278 8285
imp 8286 89
imp 8287 89
imp 8271 8288
imp 8289 89
imp 8290 89
imp 1043 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
imp 8296 89
all 8297
imp 8298 89
* 302 545
* 1178 382
= 8301 1
* 127 5273
* 142 1202
= 8304 1180
subst 321 5 5273 4077 6994
refl 8303
law 8307
subst 8305 5273 5 8306 8308
* 1 1109
= 1 8304
= 8304 1
* 1320 545
* 5 142
* 8314 1
* 5 1180
= 8315 8316
spec 86 1 4077
spec 85 127 8318
spec 8317 545 8319
= 8301 5310
= 1180 5228
spec 66 127 4077
spec 8322 1 8323
refl 8300
law 8325
subst 8321 302 1320 8324 8326
= 1 8301
* 1178 1
* 142 59
= 8329 8330
* 1145 1
* 545 59
= 8332 8333
all 8334
spec 86 127 4077
spec 8335 1 8336
spec 8331 545 8337
subst 8328 8300 8303 8338 8326
subst 8312 8300 8313 8327 8339
subst 8312 8313 8310 8320 8340
subst 8311 8303 8310 8341 8308
subst 8302 8313 8310 8320 8327
subst 8302 8310 8303 8342 8343
subst 8302 8303 163 8309 8344
* 683 142
* 8346 887
s 8347
+ 8348 1
= 8349 4502
imp 8350 89
all 8351
imp 8352 89
+ 4507 8347
= 17 8354
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
imp 8353 8359
imp 8360 89
imp 8361 89
imp 7592 8362
imp 8363 89
imp 8364 89
imp 1043 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
s 148
+ 142 183
= 2997 1
+ 51 3300
+ 545 258
= 1 8378
= 8378 1
+ 142 7628
+ 545 7630
= 8382 1
+ 51 148
+ 51 2996
= 8385 246
spec 7636 17 7637
refl 8384
law 8388
subst 8386 148 3300 8387 8389
+ 545 246
+ 51 7634
= 8391 8392
+ 382 8
+ 5 6914
= 8394 8395
all 8396
spec 34 142 4077
spec 8397 51 8398
spec 8393 17 8399
subst 8383 8384 8377 8390 8400
= 8378 7634
refl 8375
law 8403
subst 8402 183 7628 7698 8404
subst 8380 8381 8377 8401 8405
subst 8379 8375 8377 8406 8404
+ 3300 51
+ 127 545
+ 8409 51
= 8410 1
+ 51 142
+ 17 8412
+ 127 246
+ 51 128
= 8414 8415
+ 142 8
+ 5 143
= 8417 8418
all 8419
spec 34 17 4077
spec 8420 51 8421
spec 8416 142 8422
+ 142 51
+ 17 8424
+ 127 6924
= 8426 128
spec 7636 51 7637
refl 8425
law 8429
subst 8427 8424 8412 8428 8430
+ 8409 1
+ 127 7634
= 8432 8433
+ 142 5
+ 8435 1
= 8436 8417
all 8437
spec 23 17 4077
spec 8438 142 8439
spec 8434 51 8440
subst 8411 8425 8413 8431 8441
subst 8411 8413 8377 8423 8442
s 3300
= 1 8410
+ 3300 0
s 8446
+ 8409 0
s 8448
= 8449 208
add0 3300
law 8451
refl 8447
law 8453
subst 8450 8446 3300 8452 8454
addS 3300 0
law 8456
subst 8411 8447 8444 8455 8457
refl 8408
law 8459
subst 8445 8408 8444 8458 8460
= 2997 208
refl 8374
law 8463
subst 8462 148 3300 8387 8464
subst 8376 8444 8408 8461 8465
subst 8376 8408 8377 8443 8466
subst 8376 8377 8375 8407 8467
+ 887 683
= 184 8469
imp 8470 89
all 8471
imp 8472 89
imp 8473 1559
all 8474
all 8475
* 382 127
s 8477
+ 8478 1
+ 683 545
s 8480
* 8481 5
s 8482
= 8479 8483
imp 8484 89
all 8485
imp 8486 89
* 1 8483
+ 8488 8477
= 17 8489
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 8487 8494
imp 8495 89
imp 8496 89
imp 8476 8497
imp 8498 89
imp 8499 89
imp 1043 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
+ 1543 854
= 184 8509
imp 8510 89
all 8511
imp 8512 89
imp 8513 1718
all 8514
all 8515
s 2988
* 8517 5
s 8518
= 829 8519
imp 8520 89
all 8521
imp 8522 89
* 1 8519
+ 8524 127
= 17 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8523 8530
imp 8531 89
imp 8532 89
imp 8516 8533
imp 8534 89
imp 8535 89
imp 1043 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
s 8509
= 184 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 1718
all 8550
all 8551
* 127 887
s 8553
+ 8554 1
s 8517
* 8556 5
s 8557
= 8555 8558
imp 8559 89
all 8560
imp 8561 89
* 1 8558
+ 8563 8553
= 17 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8562 8569
imp 8570 89
imp 8571 89
imp 8552 8572
imp 8573 89
imp 8574 89
imp 1043 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
imp 8582 89
imp 8544 8583
imp 957 5436
all 8585
all 8586
* 127 1543
s 8588
+ 8589 1
= 8590 963
imp 8591 89
all 8592
imp 8593 89
+ 968 8588
= 17 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
imp 8602 89
imp 8587 8603
imp 8604 89
imp 8605 89
imp 1043 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 7787 8614
all 8615
spec 1138 545 4077
spec 8616 148 8617
spec 8584 302 8618
* 683 127
s 8620
+ 8621 1
= 8622 8519
imp 8623 89
all 8624
imp 8625 89
+ 8524 8620
= 17 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8626 8632
imp 8633 89
imp 8634 89
imp 8516 8635
imp 8636 89
imp 8637 89
imp 1043 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 1940 8646
spec 8647 1 4077
mp 4489 8648 4077
mp 8508 8619 8649
subst 8373 8374 8375 8468 8650
subst 8299 8300 163 8345 8651
intro 8652
mp 5274 4077 4077
intro 8654
intro 8655
mp 7505 4077 8656
intro 8657
dne 8658
mp 5274 8653 8659
intro 8660
mp 4489 4077 4077
intro 8662
intro 8663
mp 7505 4077 8664
intro 8665
dne 8666
mp 4489 8661 8667
intro 8668
mp 7506 8669 4077
mp 8263 4077 8670
intro 8671
gen 8672
mp 7508 8225 8673
intro 8674
dne 8675
intro 8676
gen 8677
intro 8678
gen 8679
mp 8066 8202 8680
intro 8681
gen 8682
gen 8683
gen 8684
mp 3807 8025 8685
intro 8686
spec 3548 1 4077
spec 3547 1 8688
mp 3534 8689 4077
spec 92 1 4077
mp 92 8690 8691
intro 8692
spec 3539 1 4077
mp 3535 4077 4077
intro 8695
intro 8696
mp 3538 8694 8697
intro 8698
dne 8699
spec 3513 1 4077
mp 3510 4077 4077
intro 8702
intro 8703
mp 3512 8701 8704
intro 8705
dne 8706
mp 3508 8707 4077
mp 3506 8700 8708
mp 3534 8693 8709
intro 8710
mp 3751 4077 8711
mp 3509 4077 4077
intro 8713
intro 8714
mp 3512 8701 8715
intro 8716
dne 8717
mp 3536 4077 4077
intro 8719
intro 8720
mp 3538 8694 8721
intro 8722
dne 8723
= 1030 51
imp 8725 89
mp 3213 4077 4077
intro 8727
intro 8728
mp 3215 4077 8729
intro 8730
dne 8731
spec 3212 1030 8732
spec 3298 1 4077
mp 3294 4077 4077
intro 8735
intro 8736
mp 3297 8734 8737
intro 8738
dne 8739
mp 3289 8740 4077
mp 3293 8733 8741
= 51 1030
= 51 1
imp 8744 89
imp 3210 8745
spec 204 51 4077
spec 8746 1030 8747
mp 3738 4077 4077
intro 8749
intro 8750
mp 3748 4077 8751
intro 8752
dne 8753
mp 3738 8748 8754
subst 3743 1030 51 4077 4631
mp 8743 8755 8756
intro 8757
mp 8726 8742 8758
subst 3743 1030 1 8759 4631
mp 3743 4077 8760
intro 8761
mp 3506 8700 8762
mp 3534 8724 8763
mp 3506 8718 8764
intro 8765
mp 3752 8712 8766
intro 8767
intro 8768
gen 8769
mp 3757 8687 8770
intro 8771
imp 3742 89
imp 4726 8773
imp 3210 8774
all 8775
+ 3895 1
* 1030 1030
= 8777 8778
imp 8779 89
all 8780
imp 8781 89
= 8777 3570
imp 8783 89
all 8784
imp 8785 89
imp 219 8773
imp 3210 8787
all 8788
imp 8789 3749
imp 8786 8790
imp 3738 8791
spec 3733 1030 4077
spec 8792 51 8793
+ 1030 0
= 8795 1030
spec 3736 0 4077
= 8795 1
= 8795 4640
refl 8795
law 8800
subst 8799 1030 4611 4629 8801
subst 8798 4637 4611 4639 8802
subst 8798 4611 1030 4632 8803
mp 8796 8797 8804
intro 8805
mp 3738 8794 8806
+ 3895 51
= 8808 8778
spec 8780 51 4077
= 8808 1
+ 51 4611
+ 51 8812
= 1 8778
= 8778 1
* 4611 4611
= 8816 1
+ 4611 4611
+ 4611 1
+ 51 246
= 8819 8820
+ 4662 1
+ 51 8
= 8822 8823
all 8824
spec 23 51 4077
spec 8825 51 8826
spec 8821 4611 8827
* 51 4611
+ 8829 8829
= 8830 1
+ 4611 8829
= 8832 8819
= 8829 1
* 51 246
+ 3556 55
= 8835 8836
* 51 8
+ 348 55
= 8838 8839
all 8840
spec 74 51 4077
spec 8841 51 8842
spec 8837 51 8843
subst 8834 4645 4611 4658 8844
refl 8832
law 8846
subst 8833 8829 4611 8845 8847
+ 1 8829
= 8830 8849
refl 8830
law 8851
subst 8850 8829 4611 8845 8852
subst 8831 8832 8818 8848 8853
spec 4661 4611 4668
subst 8817 8830 8818 8854 8855
subst 8817 8818 8813 8828 8856
* 4611 1030
= 8858 4659
refl 8858
law 8860
subst 8859 1030 4611 4629 8861
* 1 1030
= 8778 8863
refl 8778
law 8865
subst 8864 1030 4611 4629 8866
subst 8815 8858 8816 8862 8867
subst 8815 8816 8813 8857 8868
subst 8814 8778 8813 8869 8866
+ 8812 51
= 8871 1
+ 4611 51
+ 51 8873
= 8874 246
spec 8821 51 8827
refl 8874
law 8877
subst 8875 8873 8812 8876 8878
+ 8812 1
+ 51 8819
= 8880 8881
spec 8825 4611 8826
spec 8882 51 8883
subst 8872 8874 8813 8879 8884
= 8808 6948
= 3895 1
s 4611
= 1 8873
= 8873 1
s 4637
= 8891 208
refl 8891
law 8893
subst 8892 4637 4611 4639 8894
addS 4611 0
law 8896
subst 8890 8891 8888 8895 8897
refl 8873
law 8899
subst 8889 8873 8888 8898 8900
= 3895 208
refl 3895
law 8903
subst 8902 1030 4611 4629 8904
subst 8887 8888 8873 8901 8905
subst 8887 8873 8812 8876 8906
refl 8808
law 8908
subst 8886 3895 8812 8907 8909
subst 8811 8871 8813 8885 8910
subst 8811 8813 8778 8870 8911
mp 8809 8810 8912
intro 8913
mp 8782 8807 8914
= 1031 51
imp 8916 89
all 8917
imp 8918 89
spec 196 51 4077
imp 123 3210
imp 1984 8921
all 8922
spec 140 1030 4077
spec 8923 1 8924
spec 8922 51 8925
mp 3210 8926 4077
mp 4726 8927 4077
mp 8919 8920 8928
intro 8929
intro 8930
intro 8931
gen 8932
mp 8776 8915 8933
mp 3749 8772 8934
intro 8935
= 3576 142
imp 8937 89
all 8938
imp 8939 89
= 726 3570
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8940 8945
imp 8946 89
imp 8947 123
all 8948
imp 8949 3726
imp 3210 8950
all 8951
imp 8952 89
imp 1984 8953
imp 8954 89
imp 1991 8955
imp 8955 1991
imp 8957 89
imp 8956 8958
spec 3724 5 4077
mp 8957 4077 4077
intro 8961
intro 8962
mp 8959 8960 8963
intro 8964
dne 8965
mp 1984 4077 4077
imp 662 89
imp 481 8968
imp 3210 8969
spec 8970 1 4077
mp 3210 8971 4077
= 829 5
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8977 481
spec 3566 5 4077
spec 8978 1 8979
imp 8947 89
all 8981
spec 3615 17 4077
= 726 142
imp 8984 89
all 8985
imp 8986 89
spec 196 127 4077
* 258 258
+ 8989 1
= 8990 142
imp 8991 89
all 8992
imp 8993 89
= 726 8989
imp 8995 89
all 8996
imp 8997 89
* 725 725
= 1563 8999
imp 9000 89
all 9001
imp 9002 89
+ 8999 1
= 9004 5
imp 9005 89
all 9006
imp 9007 89
= 1563 5
imp 9009 89
all 9010
imp 9011 89
imp 9008 9012
imp 9003 9013
= 7709 17
imp 9015 89
all 9016
imp 9017 89
= 7709 5
imp 9019 89
all 9020
imp 9021 89
imp 123 9022
imp 9018 9023
all 9024
* 183 183
spec 140 258 4077
spec 9025 9026 9027
spec 9014 127 9028
mp 8998 9029 4077
= 8990 520
imp 9031 89
all 9032
imp 9033 89
= 9004 3690
imp 9035 89
all 9036
imp 9037 89
= 3691 5
imp 9039 89
all 9040
imp 9041 89
imp 9042 9008
imp 9038 9043
* 727 727
+ 9045 1
= 9046 17
imp 9047 89
all 9048
imp 9049 89
= 9046 5
imp 9051 89
all 9052
imp 9053 89
imp 123 9054
imp 9050 9055
all 9056
* 1 1
spec 140 9026 4077
spec 9057 9058 9059
spec 9044 127 9060
= 726 17
imp 9062 89
all 9063
imp 9064 89
= 726 5
imp 9066 89
all 9067
imp 9068 89
= 9004 69
imp 9070 89
all 9071
imp 9072 89
imp 9069 9073
imp 9065 9074
= 1563 127
imp 9076 89
all 9077
imp 9078 89
* 727 17
+ 9080 1
= 9081 163
imp 9082 89
all 9083
imp 9084 89
imp 123 9085
imp 9079 9086
all 9087
= 7709 127
imp 9089 89
all 9090
imp 9091 89
* 953 17
+ 9093 1
= 9094 163
imp 9095 89
all 9096
imp 9097 89
imp 123 9098
imp 9092 9099
all 9100
all 9101
spec 172 183 4077
spec 9102 1 9103
spec 9088 183 9104
spec 9075 1 9105
= 829 17
imp 9107 89
all 9108
imp 9109 89
imp 136 9069
imp 3633 9111
= 1563 17
imp 9113 89
all 9114
imp 9115 89
imp 123 9012
imp 9116 9117
all 9118
spec 140 183 4077
spec 9119 5 9120
spec 9112 1 9121
mp 9110 9122 4077
= 3576 545
imp 9124 89
all 9125
imp 9126 89
= 1563 3570
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9127 9132
imp 9133 89
imp 9134 136
spec 9135 1 4077
mp 8947 9136 4077
mp 123 9123 9137
mp 8976 9106 9138
mp 8976 9139 9138
mp 9034 9061 9140
mp 8940 4077 4077
intro 9142
intro 9143
mp 8946 4077 9144
intro 9145
dne 9146
mp 8940 9141 9147
mp 8994 9030 9148
mp 8987 8988 9149
mp 89 4077 9150
intro 9151
gen 9152
mp 8982 8983 9153
intro 9154
dne 9155
intro 9156
mp 3564 8980 9157
mp 219 8972 9158
mp 390 9159 4077
intro 9160
intro 9161
intro 9162
gen 9163
mp 8952 8967 9164
intro 9165
mp 8955 8966 9166
intro 9167
intro 9168
intro 9169
gen 9170
gen 9171
mp 3734 8936 9172
intro 9173
mp 3210 4077 4077
intro 9175
intro 9176
mp 3215 4077 9177
intro 9178
dne 9179
mp 3210 4077 9180
imp 3706 89
all 9182
spec 3615 5 4077
imp 8976 3619
imp 2503 9185
imp 2147 9186
spec 3628 5 4077
spec 9187 17 9188
mp 3460 9189 4077
mp 1984 9190 4077
= 829 183
imp 9192 89
all 9193
imp 9194 89
imp 201 8976
imp 9195 9196
imp 123 9069
imp 9065 9198
all 9199
spec 140 6 4077
spec 9200 208 9201
spec 9197 17 9202
= 829 6
imp 9204 89
all 9205
imp 9206 89
imp 136 9207
spec 190 5 4077
spec 9208 1 9209
imp 8947 136
spec 9211 1 4077
mp 3706 9212 4077
mp 123 9210 9213
mp 188 9203 9214
imp 8947 2256
spec 3658 17 4077
mp 2503 4077 4077
intro 9218
intro 9219
mp 2508 4077 9220
intro 9221
dne 9222
mp 2503 9217 9223
spec 9216 1 9224
mp 3706 9225 4077
mp 280 9215 9226
mp 904 9191 9227
mp 2509 9228 4077
mp 89 4077 9229
intro 9230
gen 9231
mp 9183 9184 9232
intro 9233
dne 9234
intro 9235
intro 9236
intro 9237
gen 9238
mp 3716 9181 9239
intro 9240
intro 9241
mp 3720 4077 9242
spec 3688 1 4077
mp 3210 9244 4077
mp 3619 9245 4077
imp 9134 123
all 9247
imp 9248 8968
imp 3210 9249
spec 9250 1 4077
imp 8745 3210
imp 250 9252
spec 225 51 4077
spec 9253 1 9254
spec 3676 1 4077
spec 3675 17 9256
= 64 17
spec 388 5 4077
* 5 17
= 9260 1
* 1 17
= 70 9262
spec 66 5 4077
spec 9263 1 9264
subst 8144 59 64 9265 8168
subst 9261 59 17 4077 9266
mp 9258 9259 9267
intro 9268
mp 390 9257 9269
imp 250 4747
spec 204 0 4077
spec 9271 17 9272
imp 3210 250
imp 3263 9274
imp 123 250
imp 326 9276
all 9277
spec 140 51 4077
spec 9278 1030 9279
spec 9275 17 9280
spec 117 51 4077
mp 3263 9281 9282
mp 2503 9283 4077
mp 301 9273 9284
subst 296 17 0 4077 4266
mp 4844 9285 9286
intro 9287
mp 2392 9270 9288
mp 206 9289 4822
intro 9290
mp 4747 4753 9291
mp 250 9255 9292
imp 8976 2305
spec 204 5 4077
spec 9294 17 9295
mp 904 9296 4077
subst 2133 1 51 4077 4690
subst 8145 51 1 9298 8165
subst 8144 59 5 9299 8168
subst 2304 59 17 4077 9300
mp 2342 9297 9301
intro 9302
refl 51
law 9304
subst 391 51 1 4077 9305
mp 391 9303 9306
intro 9307
mp 8745 9293 9308
mp 3210 9251 9309
= 3691 142
imp 9311 89
all 9312
imp 9313 89
+ 3892 1
= 9315 545
imp 9316 89
all 9317
imp 9318 89
imp 9319 9135
= 3691 382
imp 9321 89
all 9322
imp 9323 89
= 3576 382
imp 9325 89
all 9326
imp 9327 89
= 7709 3570
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9328 9333
imp 9334 89
imp 9335 123
imp 9324 9336
all 9337
spec 3710 127 4077
spec 9338 5 9339
spec 9320 1 9340
all 2259
imp 9342 89
= 3691 529
imp 9344 89
all 9345
imp 9346 89
= 9315 2288
imp 9348 89
all 9349
imp 9350 89
+ 2288 1
= 9352 5
imp 9353 89
all 9354
imp 9355 89
= 9315 5
imp 9357 89
all 9358
imp 9359 89
imp 9356 9360
imp 9351 9361
* 142 142
+ 9363 1
= 9364 17
imp 9365 89
all 9366
imp 9367 89
= 9364 5
imp 9369 89
all 9370
imp 9371 89
imp 123 9372
imp 9368 9373
all 9374
spec 140 520 4077
spec 9375 69 9376
spec 9362 127 9377
= 25 17
imp 9379 89
all 9380
imp 9381 89
= 128 142
imp 9383 89
all 9384
imp 9385 89
= 9315 1178
imp 9387 89
all 9388
imp 9389 89
imp 136 9390
imp 9386 9391
= 143 545
imp 9393 89
all 9394
imp 9395 89
= 162 1145
imp 9397 89
all 9398
imp 9399 89
imp 123 9400
imp 9396 9401
all 9402
= 7634 127
imp 9404 89
all 9405
imp 9406 89
* 545 17
+ 9408 1
= 9409 163
imp 9410 89
all 9411
imp 9412 89
imp 123 9413
imp 9407 9414
all 9415
all 9416
spec 172 5 4077
spec 9417 17 9418
spec 9403 5 9419
spec 9392 5 9420
imp 132 89
imp 799 89
imp 9423 544
spec 221 17 4077
spec 9424 5 9425
mp 9422 9426 4077
mp 556 9421 9427
spec 107 5 4077
mp 9382 9428 9429
mp 9347 9378 9430
= 69 127
= 529 1
imp 9433 9356
spec 125 69 4077
spec 9434 127 9435
mp 9432 9436 4077
mp 9343 9431 9437
mp 9314 9341 9438
mp 8947 9439 4077
intro 9440
gen 9441
mp 8949 9310 9442
mp 390 9443 9269
mp 89 4077 9444
intro 9445
all 9211
spec 9250 5 4077
mp 1984 9448 4077
= 9315 142
imp 9450 89
all 9451
imp 9452 89
= 9364 545
imp 9454 89
all 9455
imp 9456 89
imp 9134 799
imp 9457 9458
spec 9338 17 9339
spec 9459 1 9460
= 9315 529
imp 9462 89
all 9463
imp 9464 89
= 9364 2288
imp 9466 89
all 9467
imp 9468 89
imp 9356 9372
imp 9469 9470
+ 6152 1
= 9472 17
imp 9473 89
all 9474
imp 9475 89
= 9472 5
imp 9477 89
all 9478
imp 9479 89
imp 123 9480
imp 9476 9481
all 9482
spec 140 3690 4077
spec 9483 69 9484
spec 9471 127 9485
= 128 127
imp 9487 89
all 9488
imp 9489 89
= 143 142
imp 9491 89
all 9492
imp 9493 89
= 9364 1178
imp 9495 89
all 9496
imp 9497 89
imp 799 9498
imp 9494 9499
= 7634 545
imp 9501 89
all 9502
imp 9503 89
= 9409 1145
imp 9505 89
all 9506
imp 9507 89
imp 123 9508
imp 9504 9509
all 9510
= 6914 127
imp 9512 89
all 9513
imp 9514 89
+ 6596 1
= 9516 163
imp 9517 89
all 9518
imp 9519 89
imp 123 9520
imp 9515 9521
all 9522
all 9523
spec 172 17 4077
spec 9524 17 9525
spec 9511 17 9526
spec 9500 5 9527
spec 107 17 4077
mp 9490 9528 9529
mp 132 9530 4077
mp 9465 9486 9531
mp 9343 9532 9437
mp 9453 9461 9533
mp 8947 9534 4077
intro 9535
gen 9536
mp 9447 9449 9537
mp 3460 9538 4077
mp 89 4077 9539
intro 9540
mp 215 9446 9541
intro 9542
dne 9543
mp 89 4077 9544
intro 9545
gen 9546
mp 484 4077 9547
intro 9548
dne 9549
intro 9550
mp 330 4077 4077
intro 9552
intro 9553
mp 3679 4077 9554
intro 9555
dne 9556
mp 330 9551 9557
intro 9558
mp 3679 4077 9177
intro 9560
dne 9561
mp 3210 9559 9562
intro 9563
mp 3680 4077 4077
intro 9565
intro 9566
mp 3682 4077 9567
intro 9568
dne 9569
mp 3680 9564 9570
intro 9571
mp 485 4077 4077
intro 9573
intro 9574
mp 3682 4077 9575
intro 9576
dne 9577
mp 485 9572 9578
intro 9579
mp 3683 9580 4077
mp 89 4077 9581
intro 9582
gen 9583
mp 3685 9246 9584
intro 9585
dne 9586
intro 9587
dne 9588
intro 9589
mp 3716 4077 4077
intro 9591
intro 9592
mp 3718 4077 9593
intro 9594
dne 9595
mp 3716 9590 9596
intro 9597
mp 3718 4077 9177
intro 9599
dne 9600
mp 3210 9598 9601
intro 9602
mp 3719 9603 4077
intro 9604
mp 3721 9243 9605
intro 9606
gen 9607
mp 3725 9174 9608
intro 9609
spec 3566 1 4077
spec 3565 5 9611
= 829 127
imp 9613 89
all 9614
imp 9615 89
spec 196 17 4077
+ 3570 1
= 9618 127
imp 9619 89
all 9620
imp 9621 89
= 726 9026
imp 9623 89
all 9624
imp 9625 89
+ 9026 1
= 9627 5
imp 9628 89
all 9629
imp 9630 89
imp 9631 9069
imp 9626 9632
* 208 208
spec 9119 9634 9120
spec 9633 17 9635
mp 3703 4077 4077
intro 9637
intro 9638
mp 3705 4077 9639
intro 9640
dne 9641
mp 3703 9636 9642
= 9618 3690
imp 9644 89
all 9645
imp 9646 89
= 9627 3892
imp 9648 89
all 9649
imp 9650 89
imp 9360 9631
imp 9651 9652
= 8990 17
imp 9654 89
all 9655
imp 9656 89
= 8990 5
imp 9658 89
all 9659
imp 9660 89
imp 123 9661
imp 9657 9662
all 9663
spec 140 9634 4077
spec 9664 520 9665
spec 9653 17 9666
= 9627 163
imp 9668 89
all 9669
imp 9670 89
imp 201 9671
imp 904 9672
= 829 142
imp 9674 89
all 9675
imp 9676 89
* 258 17
+ 9678 1
= 9679 1178
imp 9680 89
all 9681
imp 9682 89
imp 123 9683
imp 9677 9684
all 9685
* 725 17
+ 9687 1
= 9688 163
imp 9689 89
all 9690
imp 9691 89
imp 123 9692
imp 3633 9693
all 9694
all 9695
spec 172 208 4077
spec 9696 5 9697
spec 9686 208 9698
spec 9673 5 9699
mp 330 9700 4077
mp 330 9701 4077
mp 9647 9667 9702
mp 3695 9703 4077
mp 9622 9643 9704
mp 9616 9617 9705
intro 9706
mp 3678 9612 9707
intro 9708
intro 9709
gen 9710
gen 9711
gen 9712
mp 3711 9610 9713
intro 9714
spec 3671 1 4077
mp 3210 9716 4077
mp 3619 9717 4077
imp 280 89
imp 3210 9719
imp 9720 89
imp 9721 89
imp 390 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
spec 9725 1 4077
spec 3675 5 9256
mp 485 9729 4077
= 0 5
spec 9271 5 9272
spec 9275 5 9280
mp 3263 9733 9282
mp 1984 9734 4077
mp 326 9732 9735
subst 321 5 0 4077 6994
mp 9731 9736 9737
intro 9738
mp 3673 9730 9739
mp 206 9740 4822
intro 9741
mp 4747 4753 9742
mp 250 9255 9743
mp 391 4077 9306
intro 9745
mp 8745 9744 9746
mp 3210 4077 9747
spec 225 1 4077
spec 224 5 9749
spec 2831 1 4077
spec 2830 5 9751
mp 485 9752 4077
mp 3673 9753 9739
mp 219 9750 9754
mp 3660 9755 4077
mp 330 9748 9756
intro 9757
mp 3680 9573 9758
intro 9759
mp 3683 9728 9760
intro 9761
intro 9762
mp 3660 4077 4077
intro 9764
intro 9765
mp 3662 4077 9766
intro 9767
dne 9768
mp 3660 9763 9769
intro 9770
mp 1985 4077 4077
intro 9772
intro 9773
mp 3662 4077 9774
intro 9775
dne 9776
mp 1985 9771 9777
intro 9778
mp 3663 4077 4077
intro 9780
intro 9781
mp 3665 4077 9782
intro 9783
dne 9784
mp 3663 9779 9785
intro 9786
mp 3665 4077 9575
intro 9788
dne 9789
mp 485 9787 9790
intro 9791
mp 3666 9792 4077
mp 9727 4077 9793
intro 9794
gen 9795
mp 3668 9718 9796
intro 9797
dne 9798
intro 9799
intro 9800
gen 9801
mp 3689 9715 9802
intro 9803
spec 3199 1 4077
subst 485 5 0 4077 4077
mp 3198 9805 9806
mp 206 4077 9807
intro 9808
intro 9809
intro 9810
gen 9811
gen 9812
mp 3677 9804 9813
intro 9814
imp 321 89
imp 9816 89
imp 1985 9817
imp 9818 89
imp 9819 89
imp 390 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
spec 9823 1 4077
mp 3660 9772 4077
intro 9827
mp 3663 9573 9828
intro 9829
mp 3666 9826 9830
intro 9831
mp 9825 4077 9832
intro 9833
dne 9834
intro 9835
intro 9836
gen 9837
mp 3213 9175 9838
intro 9839
mp 3216 4077 9840
intro 9841
dne 9842
intro 9843
intro 9844
gen 9845
mp 3672 9815 9846
intro 9847
imp 3706 280
imp 2503 9849
spec 3655 5 4077
spec 9850 1 9851
mp 1984 9852 4077
mp 3595 9853 4077
intro 9854
gen 9855
intro 9856
gen 9857
mp 3659 9848 9858
intro 9859
imp 489 280
spec 723 5 4077
spec 9861 1 9862
= 184 17
imp 9864 89
all 9865
imp 9866 89
spec 196 5 4077
= 3691 17
imp 9869 89
all 9870
imp 9871 89
= 184 3690
imp 9873 89
all 9874
imp 9875 89
= 829 3892
imp 9877 89
all 9878
imp 9879 89
imp 9360 8976
imp 9880 9881
spec 9200 520 9201
spec 9882 5 9883
spec 3651 5 4077
mp 1984 9885 4077
mp 9876 9884 9886
= 3691 520
imp 9888 89
all 9889
imp 9890 89
= 9315 3690
imp 9892 89
all 9893
imp 9894 89
imp 9042 9360
imp 9895 9896
spec 9375 9058 9376
spec 9897 5 9898
= 9315 69
imp 9900 89
all 9901
imp 9902 89
imp 136 9903
imp 132 9904
spec 9417 1 9418
spec 170 5 9906
spec 9905 1 9907
mp 123 9908 4077
mp 123 9909 4077
mp 9891 9899 9910
mp 3588 4077 4077
intro 9912
intro 9913
mp 3594 4077 9914
intro 9915
dne 9916
mp 3588 9911 9917
mp 9872 9887 9918
mp 9867 9868 9919
intro 9920
mp 215 9863 9921
intro 9922
intro 9923
gen 9924
gen 9925
mp 3656 9860 9926
intro 9927
+ 349 1
= 9929 520
imp 9930 89
all 9931
imp 9932 89
= 7 349
imp 9934 89
all 9935
imp 9936 89
* 51 17
s 9938
= 184 9939
imp 9940 89
all 9941
imp 9942 89
+ 9939 1
= 9944 5
imp 9945 89
all 9946
imp 9947 89
imp 9948 201
imp 9943 9949
imp 123 8976
imp 9110 9951
all 9952
s 55
spec 140 208 4077
spec 9953 9954 9955
spec 9950 9058 9956
= 208 9954
= 6 1
imp 9959 201
spec 125 208 4077
spec 9960 9954 9961
= 1 349
= 349 1
spec 15 1 4077
spec 14 51 9965
+ 5 51
= 1 9967
= 9967 1
s 4640
+ 5 0
s 9971
= 9972 208
add0 1
law 9974
refl 9970
law 9976
subst 9973 4640 1 9975 9977
addS 1 0
law 9979
subst 9969 9970 208 9978 9980
refl 6948
law 9982
subst 9968 6948 208 9981 9983
= 349 208
refl 9954
law 9986
subst 9985 55 1 7288 9987
subst 9964 208 6948 9984 9988
subst 9964 6948 246 9966 9989
subst 9963 9954 246 9990 9987
subst 9959 6948 246 9966 9984
subst 9959 246 9954 9991 9992
mp 9958 9962 9993
mp 9937 9957 9994
= 9944 3690
imp 9996 89
all 9997
imp 9998 89
imp 9042 9948
imp 9999 10000
* 51 127
s 10002
+ 10003 1
= 10004 17
imp 10005 89
all 10006
imp 10007 89
= 10004 5
imp 10009 89
all 10010
imp 10011 89
imp 123 10012
imp 10008 10013
all 10014
spec 140 9954 4077
spec 10015 9058 10016
spec 10001 9058 10017
= 9944 69
imp 10019 89
all 10020
imp 10021 89
imp 123 10022
imp 326 10023
imp 1984 10024
= 9944 163
imp 10026 89
all 10027
imp 10028 89
imp 123 10029
imp 326 10030
imp 2503 10031
all 10032
all 10033
spec 3645 51 4077
spec 10034 1 10035
spec 10033 1 10036
spec 10025 1 10037
mp 3210 10038 4077
spec 9275 1 9280
mp 3263 10040 9282
mp 3210 10041 4077
mp 250 10039 10042
spec 107 1 4077
mp 107 10043 10044
mp 9933 10018 10045
= 9058 9058
= 520 1
imp 10048 9042
spec 125 9058 4077
spec 10049 9058 10050
refl 9058
law 10052
mp 10047 10051 10053
mp 3580 10046 10054
mp 9933 9995 10055
intro 10056
gen 10057
mp 3652 9928 10058
intro 10059
= 3635 9687
imp 10061 89
all 10062
imp 10063 89
* 727 127
= 3776 10065
imp 10066 89
all 10067
imp 10068 89
+ 10065 1
= 10070 5
imp 10071 89
all 10072
imp 10073 89
= 3776 5
imp 10075 89
all 10076
imp 10077 89
imp 10074 10078
imp 10069 10079
= 8234 17
imp 10081 89
all 10082
imp 10083 89
= 8234 5
imp 10085 89
all 10086
imp 10087 89
imp 123 10088
imp 10084 10089
all 10090
s 163
spec 140 10092 4077
spec 10091 4501 10093
spec 10080 70 10094
+ 161 51
+ 10096 1
= 10097 9687
imp 10098 89
all 10099
imp 10100 89
= 3635 10096
imp 10102 89
all 10103
imp 10104 89
+ 1382 51
= 3776 10106
imp 10107 89
all 10108
imp 10109 89
+ 10106 1
= 10111 5
imp 10112 89
all 10113
imp 10114 89
imp 10115 10078
imp 10110 10116
+ 163 51
spec 10091 10118 10093
spec 10117 4501 10119
= 10092 10118
= 3634 1
imp 10122 10078
spec 125 10092 4077
spec 10123 10118 10124
* 5 127
+ 51 10126
= 1 10096
= 10096 1
+ 10126 51
+ 1346 1
+ 1 1346
= 10131 10132
spec 15 10126 4077
spec 10133 51 10134
= 10096 6948
spec 8322 5 8323
refl 10118
law 10138
subst 10136 163 10126 10137 10139
subst 10129 10130 10127 10135 10140
subst 10128 10118 10127 10141 10139
s 10126
+ 1346 51
= 1 10144
= 10144 1
+ 10126 0
s 10147
+ 1346 0
s 10149
= 10150 208
add0 10126
law 10152
refl 10148
law 10154
subst 10151 10147 10126 10153 10155
addS 10126 0
law 10157
subst 10146 10148 10143 10156 10158
refl 10130
law 10160
subst 10145 10130 10143 10159 10161
= 3634 208
refl 10092
law 10164
subst 10163 163 10126 10137 10165
subst 10122 10143 10130 10162 10166
subst 10122 10130 10127 10135 10167
subst 10122 10127 10118 10142 10168
mp 10121 10125 10169
mp 10105 10120 10170
+ 161 17
+ 10172 1
= 10173 9687
imp 10174 89
all 10175
imp 10176 89
= 10097 10172
imp 10178 89
all 10179
imp 10180 89
+ 1382 127
= 10111 10182
imp 10183 89
all 10184
imp 10185 89
+ 10182 1
= 10187 5
imp 10188 89
all 10189
imp 10190 89
imp 10191 10115
imp 10186 10192
+ 3815 51
+ 10194 1
= 10195 17
imp 10196 89
all 10197
imp 10198 89
= 10195 5
imp 10200 89
all 10201
imp 10202 89
imp 123 10203
imp 10199 10204
all 10205
+ 163 5
spec 140 10118 4077
spec 10206 10207 10208
spec 10193 4501 10209
= 162 161
imp 10211 89
all 10212
imp 10213 89
= 4910 1382
imp 10215 89
all 10216
imp 10217 89
+ 1382 5
= 10111 10219
imp 10220 89
all 10221
imp 10222 89
imp 250 10223
imp 10218 10224
+ 3815 1
= 10226 3815
imp 10227 89
all 10228
imp 10229 89
+ 3815 17
+ 10231 1
+ 3815 5
= 10232 10233
imp 10234 89
all 10235
imp 10236 89
imp 123 10237
imp 10230 10238
all 10239
+ 2533 1
= 10241 127
imp 10242 89
all 10243
imp 10244 89
+ 2533 17
+ 10246 1
= 10247 150
imp 10248 89
all 10249
imp 10250 89
imp 123 10251
imp 10245 10252
all 10253
all 10254
spec 159 163 4077
spec 10255 163 10256
spec 10240 51 10257
spec 10225 5 10258
spec 107 163 4077
mp 10214 10259 10260
mp 326 10261 4077
mp 10181 10210 10262
= 10207 4501
= 10172 1
imp 10265 10191
spec 125 10207 4077
spec 10266 4501 10267
+ 5 10126
= 1 9687
= 9687 1
* 7630 5
* 8412 17
= 10273 1
+ 348 163
+ 9938 161
= 10276 1
+ 5 163
+ 17 161
= 10279 25
refl 10278
law 10281
subst 10280 163 10126 10137 10282
+ 1 161
= 10276 10284
spec 56 5 4077
refl 10275
law 10287
subst 10285 348 5 10286 10288
subst 10277 10278 10269 10283 10289
* 8412 1
+ 55 1180
= 10291 10292
spec 4666 127 4667
spec 10293 5 10294
subst 10274 10275 10269 10290 10295
= 9687 9262
= 725 1
+ 1 142
= 143 10299
spec 15 127 4077
spec 10300 51 10301
= 1 8424
= 8424 1
+ 142 0
s 10305
= 10306 208
add0 127
law 10308
refl 7685
law 10310
subst 10307 7684 127 10309 10311
addS 127 0
law 10313
subst 10304 7685 258 10312 10314
refl 7679
law 10316
subst 10303 7679 258 10315 10317
subst 10298 7679 7630 10302 10318
refl 4501
law 10320
subst 10297 258 7630 10319 10321
subst 10271 10272 10269 10296 10322
subst 10270 4501 10269 10323 10321
+ 10126 5
spec 10133 5 10134
= 10172 42
refl 10207
law 10328
subst 10327 163 10126 10137 10329
subst 10265 10325 10269 10326 10330
subst 10265 10269 4501 10324 10331
mp 10264 10268 10332
mp 10177 10263 10333
mp 10101 10171 10334
mp 10064 10095 10335
= 1563 142
imp 10337 89
all 10338
imp 10339 89
= 10070 1178
imp 10341 89
all 10342
imp 10343 89
imp 136 10344
imp 10340 10345
= 7709 545
imp 10347 89
all 10348
imp 10349 89
= 9094 1145
imp 10351 89
all 10352
imp 10353 89
imp 123 10354
imp 10350 10355
all 10356
= 5924 127
imp 10358 89
all 10359
imp 10360 89
* 1564 17
+ 10362 1
= 10363 163
imp 10364 89
all 10365
imp 10366 89
imp 123 10367
imp 10361 10368
all 10369
all 10370
spec 172 258 4077
spec 10371 17 10372
spec 10357 5 10373
spec 10346 1 10374
mp 3633 10375 4077
mp 123 10376 4077
mp 9692 10336 10377
intro 10378
intro 10379
intro 10380
gen 10381
gen 10382
gen 10383
gen 10384
mp 3646 10060 10385
intro 10386
= 17 51
imp 10388 89
imp 2305 3619
imp 10389 10390
imp 2147 10391
spec 3623 5 4077
spec 10392 1 10393
mp 1998 10394 4077
= 51 5
spec 8746 5 8747
mp 1984 10397 4077
subst 321 5 51 4077 6994
mp 10396 10398 10399
intro 10400
mp 3618 10395 10401
spec 9294 1 9295
mp 201 10403 4077
mp 202 10402 10404
intro 10405
intro 10406
intro 10407
gen 10408
gen 10409
mp 3629 10387 10410
intro 10411
spec 3212 5 8732
mp 1998 10413 4077
mp 3618 10414 4077
mp 119 4077 10415
intro 10416
intro 10417
intro 10418
intro 10419
gen 10420
gen 10421
mp 3624 10412 10422
intro 10423
= 3576 183
imp 10425 89
all 10426
imp 10427 89
+ 397 1
= 10429 3570
imp 10430 89
all 10431
imp 10432 89
imp 10433 89
imp 10428 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 3615 10439
all 10440
= 3576 0
imp 10442 89
all 10443
imp 10444 89
= 246 3570
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10445 10450
imp 10451 89
imp 10452 89
all 10453
imp 10454 89
ind 3615
spec 10453 0 4077
mp 3563 10457 4077
intro 10458
mp 10455 10456 10459
= 3576 725
imp 10461 89
all 10462
imp 10463 89
+ 961 1
= 10465 3570
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
imp 10464 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 3706 10475
spec 3611 5 4077
spec 10476 1 10477
mp 3595 10478 4077
mp 3609 4077 10479
intro 10480
gen 10481
mp 3614 4077 10482
intro 10483
dne 10484
intro 10485
gen 10486
mp 10441 10460 10487
mp 3616 10424 10488
intro 10489
= 9618 183
imp 10491 89
all 10492
imp 10493 89
* 395 395
= 10429 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
spec 3607 208 4077
* 397 397
= 7 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 9631 10509
imp 10510 89
= 8 9026
imp 10512 89
all 10513
imp 10514 89
= 3570 1
imp 10515 10516
imp 9631 10517
spec 229 9634 4077
spec 10518 6 10519
= 995 5
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
= 8 258
imp 10526 89
all 10527
imp 10528 89
imp 10525 10529
spec 3566 6 4077
spec 10530 9634 10531
mp 10434 10532 4077
mp 10494 10520 10533
mp 3592 4077 4077
intro 10535
intro 10536
mp 3594 4077 10537
intro 10538
dne 10539
mp 3592 10534 10540
spec 3583 208 4077
subst 10511 9634 6 10541 10542
mp 10502 10503 10543
intro 10544
mp 3609 4077 10545
intro 10546
spec 3607 1 4077
= 25 183
imp 10549 89
all 10550
imp 10551 89
imp 136 9042
imp 3695 10553
= 9315 17
imp 10555 89
all 10556
imp 10557 89
imp 123 9360
imp 10558 10559
all 10560
spec 140 9058 4077
spec 10561 5 10562
spec 10554 6 10563
mp 3588 10564 9917
spec 117 5 4077
mp 10552 10565 10566
mp 10428 4077 10567
mp 10433 10568 4077
intro 10569
mp 10436 10548 10570
intro 10571
mp 3609 4077 10572
intro 10573
mp 10434 10547 10574
intro 10575
dne 10576
intro 10577
gen 10578
gen 10579
mp 3612 10490 10580
intro 10581
spec 107 9058 4077
mp 3580 4077 10583
spec 3574 1 4077
mp 3574 10584 10585
intro 10586
gen 10587
mp 3584 10582 10588
intro 10589
s 9058
+ 10591 3285
= 10592 9634
spec 3572 3285 4077
+ 5 5
+ 3568 10595
= 10596 1
+ 1 9058
+ 1 10598
+ 51 10599
= 1 3570
* 246 246
* 4662 4662
= 10603 1
+ 246 10598
spec 8825 1 8826
spec 8824 10598 10606
* 1 246
+ 8835 10608
* 51 4662
* 5 4662
+ 10610 10611
= 10612 1
+ 246 10608
+ 4662 10611
= 10615 8822
= 10611 1
+ 52 9058
* 5 51
+ 10619 520
+ 1 520
= 10620 10621
spec 53 1 4077
refl 10618
law 10624
subst 10622 52 1 10623 10625
* 5 246
+ 10619 59
= 10627 10628
spec 74 1 4077
spec 73 51 10630
spec 10629 1 10631
subst 10617 10618 10598 10626 10632
refl 10614
law 10634
subst 10616 10608 10598 10633 10635
+ 1 10611
= 10612 10637
= 10610 1
+ 3556 348
= 10640 1
+ 51 55
+ 51 348
= 10643 246
refl 10642
law 10645
subst 10644 55 1 7288 10646
+ 1 348
= 10640 10648
refl 8836
law 10650
subst 10649 3556 51 4649 10651
subst 10641 10642 246 10647 10652
spec 8837 1 8843
subst 10639 8836 246 10653 10654
refl 10609
law 10656
subst 10638 8835 246 10655 10657
subst 10613 10614 10605 10636 10658
spec 4666 1 4667
spec 4665 246 10660
subst 10604 10609 10605 10659 10661
subst 10604 10605 10600 10607 10662
* 246 208
* 4662 6
= 10665 4663
refl 10664
law 10667
subst 10666 208 246 9992 10668
* 1 6
= 3570 10670
refl 9634
law 10672
subst 10671 208 246 9992 10673
subst 10516 10664 10602 10669 10674
subst 10516 10602 10600 10663 10675
subst 10601 9634 10600 10676 10673
+ 51 9058
+ 10678 3285
+ 51 520
+ 10680 10595
= 10681 1
+ 9058 3285
+ 51 10683
+ 520 10595
+ 51 10685
= 10686 246
= 10685 1
+ 9058 1
+ 1 10689
+ 520 5
+ 5 10691
= 10692 8
= 3576 10621
spec 15 9058 4077
spec 10694 1 10695
refl 10690
law 10697
subst 10693 10689 10598 10696 10698
+ 520 8
+ 5 3576
= 10700 10701
+ 3690 8
+ 5 3691
= 10703 10704
all 10705
spec 34 9058 4077
spec 10706 1 10707
spec 10702 1 10708
subst 10688 10690 10599 10699 10709
refl 10684
law 10711
subst 10687 10683 10599 10710 10712
+ 10680 1
+ 51 3576
= 10714 10715
spec 8825 9058 8826
spec 10716 3285 10717
subst 10682 10684 10600 10713 10718
+ 1 10595
= 10596 10720
= 3568 1
+ 9058 51
spec 10694 51 10695
+ 520 51
= 1 10725
= 10725 1
+ 9058 0
s 10728
+ 520 0
s 10730
= 10731 208
add0 9058
law 10733
refl 10729
law 10735
subst 10732 10728 9058 10734 10736
addS 9058 0
law 10738
subst 10727 10729 10591 10737 10739
refl 10723
law 10741
subst 10726 10723 10591 10740 10742
subst 10722 10723 10678 10724 10743
refl 10592
law 10745
subst 10721 10591 10678 10744 10746
subst 10597 10679 10600 10719 10747
subst 10597 10600 9634 10677 10748
mp 10593 10594 10749
intro 10750
gen 10751
mp 3575 10590 10752
intro 10753
imp 219 89
spec 723 1 4077
spec 722 5 10756
mp 10755 10757 4077
mp 201 4077 10758
intro 10759
dne 10760
intro 10761
gen 10762
gen 10763
mp 3567 10754 10764
intro 10765
+ 3550 0
= 10767 0
spec 3553 0 4077
= 10767 1
+ 0 0
add0 0
law 10772
= 10767 4640
mul0 0
law 10775
refl 10767
law 10777
subst 10774 3550 0 10776 10778
subst 10770 10771 0 10773 10779
mp 10768 10769 10780
intro 10781
mp 3555 4077 10782
= 4616 3556
spec 3558 0 4077
= 4616 1
= 1 3556
refl 3556
law 10788
subst 10787 3556 51 4649 10789
subst 10786 51 3556 10790 4620
mp 10784 10785 10791
intro 10792
mp 3560 10783 10793
intro 10794
mp 3563 10766 10795
intro 10796
spec 3542 1 4077
mp 3534 10798 4077
subst 485 5 1030 4077 4077
mp 3293 10799 10800
intro 10801
intro 10802
intro 10803
gen 10804
gen 10805
mp 3549 10797 10806
intro 10807
mp 3534 8724 4077
mp 3295 4077 4077
intro 10810
intro 10811
mp 3297 8734 10812
intro 10813
dne 10814
mp 3293 10815 4077
mp 3289 10809 10816
intro 10817
intro 10818
gen 10819
mp 3543 10808 10820
intro 10821
= 4544 17
imp 10823 89
imp 3267 10824
imp 10825 89
imp 10826 89
all 10827
imp 10828 89
imp 3263 10829
imp 10830 89
imp 4543 10831
imp 10832 89
imp 10833 89
all 10834
spec 2282 1 4077
spec 2281 1030 10836
= 17 3530
imp 10838 89
all 10839
imp 10840 89
imp 4792 89
all 10842
imp 3490 89
all 10844
imp 10845 89
spec 346 5 4077
spec 10846 1030 10847
= 127 3530
imp 10849 89
all 10850
imp 10851 89
= 17 3516
spec 10850 5 4077
+ 3937 51
= 1 10855
= 10855 1
imp 3258 296
= 3269 142
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 3267 10863
imp 10864 89
imp 3263 10865
imp 10866 89
imp 10858 10867
imp 10868 89
imp 10869 3939
imp 4103 10870
= 4544 142
imp 5620 10872
imp 4156 10873
all 10874
= 2257 382
imp 10876 89
imp 2256 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 301 10882
imp 10883 89
imp 2252 10884
imp 10885 89
imp 295 4127
= 303 382
imp 10888 89
all 10889
imp 10890 89
imp 10891 89
imp 280 10892
imp 10893 89
imp 301 10894
imp 10895 89
imp 10887 10896
imp 10897 89
= 281 545
imp 10898 10899
imp 10886 10900
all 10901
all 10902
spec 2327 17 4077
spec 10903 1030 10904
spec 10875 5 10905
spec 10871 1 10906
mp 3949 10907 4077
mp 4792 10908 4077
= 10855 3938
imp 10869 391
= 127 3285
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
all 10911
imp 10916 10917
imp 10917 10916
imp 10919 89
imp 10918 10920
spec 3513 17 4077
mp 10918 4077 4077
intro 10923
intro 10924
mp 10921 10922 10925
intro 10926
dne 10927
mp 10916 10928 4077
spec 10911 1 10929
mp 4792 10930 4077
subst 2133 1 51 10931 4690
refl 3516
law 10933
subst 10910 51 1 10932 10934
subst 10857 4544 17 10909 10935
subst 10856 3516 17 10936 10934
mp 10853 10854 10937
intro 10938
mp 10852 4077 10939
intro 10940
gen 10941
mp 10843 10848 10942
intro 10943
dne 10944
mp 10841 4077 10945
intro 10946
gen 10947
mp 10835 10837 10948
intro 10949
dne 10950
intro 10951
mp 3535 4077 10952
= 17 3285
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
subst 321 5 3530 4077 6994
spec 3528 1 4077
subst 3506 3530 5 10959 10960
mp 10958 4077 10961
intro 10962
gen 10963
mp 3533 4077 10964
intro 10965
dne 10966
intro 10967
mp 3536 10953 10968
intro 10969
gen 10970
mp 3540 10822 10971
intro 10972
spec 3522 1 4077
imp 3527 3521
imp 3521 3527
imp 10976 89
imp 10975 10977
spec 3298 3530 4077
mp 10975 4077 4077
intro 10980
intro 10981
mp 10978 10979 10982
intro 10983
dne 10984
mp 3527 10985 4077
mp 3521 10974 10986
intro 10987
gen 10988
mp 3529 10973 10989
intro 10990
= 3268 10855
imp 10992 89
spec 3519 5 4077
spec 10993 1 10994
mp 3517 10995 4077
mp 89 4077 10996
intro 10997
gen 10998
mp 3519 4077 10999
intro 11000
dne 11001
intro 11002
gen 11003
mp 3523 10991 11004
intro 11005
s 10855
+ 11007 1
= 11008 10855
imp 11009 89
all 11010
imp 11011 89
spec 196 3516 4077
+ 10855 1
= 11014 10855
imp 11015 89
all 11016
imp 11017 89
+ 4091 51
s 11019
+ 11020 1
= 11021 11019
imp 11022 89
all 11023
imp 11024 89
+ 11019 1
= 11026 5
imp 11027 89
all 11028
imp 11029 89
= 11021 5
imp 11031 89
all 11032
imp 11033 89
imp 11030 11034
imp 11025 11035
+ 7066 51
s 11037
+ 11038 1
= 11039 17
imp 11040 89
all 11041
imp 11042 89
= 11039 5
imp 11044 89
all 11045
imp 11046 89
imp 123 11047
imp 11043 11048
all 11049
s 3516
spec 140 11051 4077
spec 11050 3516 11052
spec 11036 3516 11053
* 1030 183
+ 11055 1
= 11056 10855
imp 11057 89
all 11058
imp 11059 89
= 11008 11055
imp 11061 89
all 11062
imp 11063 89
* 1030 258
= 11021 11065
imp 11066 89
all 11067
imp 11068 89
+ 11065 1
= 11070 5
imp 11071 89
all 11072
imp 11073 89
imp 11074 11034
imp 11069 11075
* 1030 6
spec 11050 11077 11052
spec 11076 3516 11078
= 11051 11077
= 11007 1
imp 11081 11034
spec 125 11051 4077
spec 11082 11077 11083
+ 51 10595
+ 51 11085
= 1 11055
= 11055 1
* 4611 4662
* 4611 7628
= 11090 1
+ 4662 4662
+ 7628 7628
= 11093 1
+ 5 4662
+ 51 11095
+ 17 7628
+ 51 11097
= 11098 246
+ 17 246
+ 51 25
= 11100 11101
+ 127 8
+ 5 128
= 11103 11104
all 11105
spec 34 5 4077
spec 11106 51 11107
spec 11102 5 11108
refl 11096
law 11110
subst 11099 11095 11085 11109 11111
+ 7628 1
= 11113 11101
spec 8825 5 8826
spec 11114 4662 11115
subst 11094 11096 11086 11112 11116
+ 10610 10610
* 51 7628
+ 11119 11119
= 11120 1
+ 4662 10610
+ 7628 11119
= 11123 11113
= 11119 1
+ 3556 9938
= 11126 1
+ 51 9938
= 11128 246
refl 10643
law 11130
subst 11129 348 5 10286 11131
+ 1 9938
= 11126 11133
refl 10640
law 11135
subst 11134 3556 51 4649 11136
subst 11127 10643 4662 11132 11137
spec 8837 5 8843
subst 11125 10640 4662 11138 11139
refl 11122
law 11141
subst 11124 10610 4662 11140 11142
+ 1 11119
= 11120 11144
refl 11118
law 11146
subst 11145 10610 4662 11140 11147
subst 11121 11122 11092 11143 11148
spec 4661 4662 4668
subst 11091 11118 11092 11149 11150
subst 11091 11092 11086 11117 11151
* 4611 6
* 4611 183
= 11154 4659
= 183 1
= 25 42
spec 15 5 4077
spec 11157 51 11158
= 1 7674
= 7674 1
= 7683 208
add0 5
law 11163
refl 9972
law 11165
subst 11162 9971 5 11164 11166
addS 5 0
law 11168
subst 11161 9972 6 11167 11169
refl 9967
law 11171
subst 11160 9967 6 11170 11172
subst 11156 9967 4662 11159 11173
refl 11153
law 11175
subst 11155 6 4662 11174 11176
* 1 183
= 11055 11178
refl 11077
law 11180
subst 11179 1030 4611 4629 11181
subst 11088 11153 11089 11177 11182
subst 11088 11089 11086 11152 11183
subst 11087 11077 11086 11184 11181
+ 11085 51
+ 17 17
+ 51 11187
+ 11188 51
= 11189 1
+ 10595 51
+ 51 11191
+ 11187 51
+ 51 11193
= 11194 246
= 11193 1
+ 5 9967
+ 17 7674
= 11198 25
refl 11197
law 11200
subst 11199 9967 4662 11159 11201
+ 11187 1
+ 17 25
= 11203 11204
= 174 11103
all 11206
spec 23 5 4077
spec 11207 5 11208
spec 11205 51 11209
subst 11196 11197 11095 11202 11210
subst 11196 11095 11085 11109 11211
refl 11192
law 11213
subst 11195 11191 11085 11212 11214
+ 11188 1
+ 51 11203
= 11216 11217
spec 8825 10595 8826
spec 11218 51 11219
subst 11190 11192 11086 11215 11220
s 11085
= 1 11189
+ 11085 0
s 11224
+ 11188 0
s 11226
= 11227 208
add0 11085
law 11229
refl 11225
law 11231
subst 11228 11224 11085 11230 11232
addS 11085 0
law 11234
subst 11190 11225 11222 11233 11235
refl 11186
law 11237
subst 11223 11186 11222 11236 11238
= 11007 208
= 10855 6948
= 3937 1
* 4611 5
* 4611 17
= 11244 1
+ 348 348
+ 9938 9938
= 11247 1
+ 5 348
+ 17 9938
= 11250 25
refl 11249
law 11252
subst 11251 348 5 10286 11253
= 11247 11133
refl 11246
law 11256
subst 11255 348 5 10286 11257
subst 11248 11249 10595 11254 11258
spec 4661 5 4668
subst 11245 11246 10595 11259 11260
= 3937 9262
refl 3515
law 11263
subst 11262 1030 4611 4629 11264
subst 11242 11243 10595 11261 11265
subst 11241 3515 10595 11266 10934
subst 10857 11191 11085 11212 11267
refl 11051
law 11269
subst 11240 3516 11085 11268 11270
subst 11081 11222 11186 11239 11271
subst 11081 11186 11086 11221 11272
subst 11081 11086 11077 11185 11273
mp 11080 11084 11274
mp 11064 11079 11275
= 4544 10855
imp 11277 89
all 11278
imp 11279 89
= 11056 3515
imp 11281 89
all 11282
imp 11283 89
= 11070 3937
imp 11285 89
all 11286
imp 11287 89
= 3938 5
imp 11289 89
all 11290
imp 11291 89
imp 11292 11074
imp 11288 11293
* 1030 725
+ 11295 1
= 11296 17
imp 11297 89
all 11298
imp 11299 89
= 11296 5
imp 11301 89
all 11302
imp 11303 89
imp 123 11304
imp 11300 11305
all 11306
spec 140 11077 4077
spec 11307 3268 11308
spec 11294 3516 11309
= 11070 3515
imp 11311 89
all 11312
imp 11313 89
imp 8976 11314
imp 3738 11315
= 3938 3515
imp 11317 89
all 11318
imp 11319 89
imp 123 11320
imp 3738 11321
all 11322
= 3938 163
imp 11324 89
all 11325
imp 11326 89
imp 123 11327
imp 2503 11328
all 11329
all 11330
spec 172 1030 4077
spec 11331 1030 11332
spec 11323 6 11333
spec 11316 1 11334
spec 107 1030 4077
mp 3738 11335 11336
mp 201 11337 10758
mp 11284 11310 11338
= 3515 1
imp 11340 11292
spec 125 3268 4077
spec 11341 3516 11342
mp 3517 11343 4077
mp 11280 11339 11344
mp 11060 11276 11345
mp 11012 11054 11346
spec 107 3516 4077
mp 11018 11347 11348
mp 11012 11013 11349
mp 89 4077 11350
intro 11351
s 3937
+ 11353 1
= 11354 3937
imp 11355 89
all 11356
imp 11357 89
spec 196 3515 4077
= 3938 3937
imp 11360 89
all 11361
imp 11362 89
s 4091
+ 11364 1
= 11365 4091
imp 11366 89
all 11367
imp 11368 89
all 4329
imp 11370 89
= 11365 5
imp 11372 89
all 11373
imp 11374 89
imp 11371 11375
imp 11369 11376
+ 7067 1
= 11378 17
imp 11379 89
all 11380
imp 11381 89
= 11378 5
imp 11383 89
all 11384
imp 11385 89
imp 123 11386
imp 11382 11387
all 11388
spec 140 3858 4077
spec 11389 3515 11390
spec 11377 3515 11391
= 4544 3937
imp 11393 89
all 11394
imp 11395 89
= 11354 3515
imp 11397 89
all 11398
imp 11399 89
= 11365 3937
imp 11401 89
all 11402
imp 11403 89
imp 11292 11375
imp 11404 11405
spec 11389 3268 11390
spec 11406 3515 11407
= 3858 3268
= 11353 1
imp 11410 11375
spec 125 3858 4077
spec 11411 3268 11412
= 1 3515
refl 3268
law 11415
subst 11414 3268 3516 4077 11416
subst 10856 3516 11085 11268 10934
s 10595
= 1 11193
+ 10595 0
s 11421
+ 11187 0
s 11423
= 11424 208
add0 10595
law 11426
refl 11422
law 11428
subst 11425 11421 10595 11427 11429
addS 10595 0
law 11431
subst 11196 11422 11419 11430 11432
refl 11191
law 11434
subst 11420 11191 11419 11433 11435
= 11353 208
refl 3858
law 11438
subst 11437 3515 10595 11266 11439
subst 11410 11419 11191 11436 11440
subst 11410 11191 11085 11212 11441
subst 11410 11085 3516 11418 11442
subst 11410 3516 3268 11417 11443
mp 11409 11413 11444
mp 11400 11408 11445
spec 11323 1 11333
spec 11322 5 11447
mp 3738 11448 11336
mp 219 11449 4077
mp 11396 11446 11450
mp 11358 11392 11451
spec 107 3515 4077
mp 11363 11452 11453
mp 11358 11359 11454
mp 89 4077 11455
intro 11456
mp 10755 11352 11457
intro 11458
dne 11459
intro 11460
gen 11461
gen 11462
mp 3520 11006 11463
intro 11464
imp 4792 3281
spec 3283 5 4077
spec 11466 1 11467
mp 3280 11468 4077
= 3268 17
imp 11470 89
all 11471
imp 11472 89
imp 10957 11473
imp 11473 10957
imp 11475 89
imp 11474 11476
spec 3298 5 4077
mp 11475 4077 4077
intro 11479
intro 11480
mp 11477 11478 11481
intro 11482
dne 11483
imp 206 11473
imp 11473 206
imp 11486 89
imp 11485 11487
= 3268 127
imp 11489 89
all 11490
imp 11491 89
imp 206 11492
imp 11492 206
imp 11494 89
imp 11493 11495
imp 11496 89
imp 4792 11497
= 70 142
imp 11499 89
all 11500
imp 11501 89
imp 206 11502
imp 11502 206
imp 11504 89
imp 11503 11505
imp 11506 89
imp 3490 11507
all 11508
spec 3468 5 4077
spec 11509 1030 11510
spec 11498 1 11511
mp 3280 11512 4077
mp 11485 4077 4077
intro 11514
intro 11515
mp 11488 11513 11516
intro 11517
dne 11518
mp 206 11519 4077
mp 11473 11484 11520
mp 10957 4077 11521
intro 11522
mp 207 11469 11523
intro 11524
gen 11525
intro 11526
mp 3509 4077 11527
= 0 51
= 246 51
imp 11530 89
all 11531
imp 11532 89
spec 9271 51 9272
spec 256 0 4077
mp 11533 11534 11535
imp 4792 391
spec 11537 1 4077
mp 3280 11538 4077
imp 4792 206
all 11540
imp 10957 11541
imp 11541 10957
imp 11543 89
imp 11542 11544
spec 3504 5 4077
mp 11542 4077 4077
intro 11547
intro 11548
mp 11545 11546 11549
intro 11550
dne 11551
mp 10957 11552 4077
spec 11540 1 11553
mp 3280 11554 4077
subst 2133 1 0 11555 4690
subst 4746 1 51 11539 11556
mp 11529 11536 11557
mp 89 4077 11558
intro 11559
gen 11560
mp 4704 4706 11561
intro 11562
dne 11563
intro 11564
intro 11565
mp 3510 11528 11566
intro 11567
gen 11568
mp 3514 11465 11569
intro 11570
= 4256 4317
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 342 206
all 11579
imp 250 11580
imp 11578 11581
spec 3496 1 4077
spec 3495 0 11583
spec 11582 1030 11584
imp 3293 4039
spec 2017 1030 4077
spec 11586 1 11587
mp 3293 11588 8741
mp 4039 11585 11589
mp 3263 11590 4634
intro 11591
mp 3500 4077 11592
imp 4039 3293
spec 2217 1030 4077
spec 11594 1 11595
spec 11540 1 4077
mp 3280 11597 4077
subst 4722 1 0 11598 4816
mp 4760 4077 11599
intro 11600
gen 11601
mp 4704 4706 11602
intro 11603
dne 11604
mp 4039 11596 11605
mp 3293 10815 11606
intro 11607
mp 3501 11593 11608
intro 11609
gen 11610
mp 3505 11571 11611
intro 11612
imp 2256 119
imp 2347 11614
imp 1164 11615
all 11616
spec 3361 5 4077
spec 11617 1 11618
spec 3359 17 11619
+ 545 163
= 11621 2329
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
+ 382 1180
= 1179 11629
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
+ 382 1178
= 11637 1181
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 1188
imp 11636 11645
+ 127 1364
= 5640 11647
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
= 5640 1374
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 1381 11661
imp 11654 11662
all 11663
all 11664
spec 1176 5 4077
spec 11665 1 11666
spec 1174 127 11667
spec 11646 17 11668
imp 295 3080
= 303 545
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 280 11675
imp 11676 89
imp 301 11677
imp 11678 89
imp 11670 11679
imp 11680 89
= 1189 11629
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11681 11688
+ 683 302
= 1248 11690
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 5634 11697
all 11698
spec 2339 127 4077
spec 11699 5 11700
spec 11689 1 11701
mp 3490 11702 4077
mp 4809 11669 11703
mp 11628 11704 4077
mp 2336 11620 11705
mp 3487 4077 4077
intro 11707
intro 11708
mp 3489 4077 11709
intro 11710
dne 11711
= 246 258
imp 11713 89
all 11714
imp 11715 89
= 246 725
imp 11717 89
all 11718
imp 11719 89
imp 9069 250
imp 11720 11721
spec 9278 183 9279
spec 11722 5 11723
imp 112 256
spec 190 0 4077
spec 11725 17 11726
mp 4849 11727 4851
mp 11716 11724 11728
mp 9110 11729 4077
mp 326 11712 11730
mp 3485 11731 9554
intro 11732
dne 11733
mp 330 11706 11734
mp 9110 11735 4077
intro 11736
gen 11737
intro 11738
intro 11739
gen 11740
gen 11741
gen 11742
mp 3497 11613 11743
intro 11744
+ 142 163
= 11746 2008
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
= 1189 3927
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 11760 2147
spec 2217 5 4077
spec 11761 17 11762
= 3926 1181
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
= 1512 1148
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 1164 11777
all 11778
spec 1200 5 4077
spec 11779 1 11780
spec 1198 17 11781
+ 545 1180
= 1189 11783
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
imp 314 11790
imp 320 3080
= 331 545
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
imp 330 11797
imp 11798 89
imp 326 11799
imp 11800 89
imp 11792 11801
imp 11802 89
+ 382 302
= 1248 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
imp 11803 11811
all 11812
spec 2339 17 4077
spec 11813 5 11814
spec 11791 1 11815
mp 342 11816 4077
mp 2336 11782 11817
subst 11770 1 0 4077 11818
mp 11753 11763 11819
intro 11820
mp 3461 4077 11821
= 303 0
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 280 11827
imp 11828 89
imp 301 11829
imp 11830 89
imp 4012 11831
imp 11832 89
imp 11833 89
all 11834
imp 3453 89
all 11836
imp 11837 89
spec 346 0 4077
spec 11838 5 11839
imp 2341 206
+ 1180 5
= 11842 0
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 2256 11847
imp 11848 89
imp 540 11849
imp 11850 89
imp 11841 11851
imp 11852 89
imp 11853 206
spec 3455 17 4077
spec 11854 1 11855
mp 11833 11856 4077
imp 3934 119
imp 119 3934
imp 11859 89
imp 11858 11860
= 17 142
imp 2341 11862
+ 1180 127
= 11864 545
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 9677 11869
imp 11870 89
imp 540 11871
imp 11872 89
imp 11863 11873
imp 11874 89
imp 4088 2304
imp 2304 4088
imp 11877 89
imp 11876 11878
imp 11879 89
imp 11853 11880
imp 11875 11881
= 5 545
imp 3380 11883
= 3387 382
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 676 11889
imp 11890 89
imp 3386 11891
imp 11892 89
imp 11884 11893
imp 11894 89
imp 3380 206
= 3400 0
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 2297 11901
imp 11902 89
imp 3386 11903
imp 11904 89
imp 11896 11905
imp 11906 89
imp 4144 119
imp 119 4144
imp 11909 89
imp 11908 11910
imp 11911 89
imp 11907 11912
imp 11895 11913
all 11914
= 5 382
imp 1830 11916
+ 1364 17
= 11918 683
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 847 11923
imp 11924 89
imp 1836 11925
imp 11926 89
imp 11917 11927
imp 11928 89
imp 1830 321
+ 1364 5
= 11931 127
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 4909 11936
imp 11937 89
imp 1836 11938
imp 11939 89
imp 11930 11940
imp 11941 89
+ 854 1442
+ 142 1444
= 11943 11944
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
imp 11951 119
imp 119 11951
imp 11953 89
imp 11952 11954
imp 11955 89
imp 11942 11956
imp 11929 11957
all 11958
all 11959
imp 6789 3381
+ 1444 17
= 11962 142
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 1273 11967
imp 11968 89
imp 6682 11969
imp 11970 89
imp 11961 11971
imp 11972 89
imp 6789 321
+ 1444 5
= 11975 127
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 4932 11980
imp 11981 89
imp 6682 11982
imp 11983 89
imp 11974 11984
imp 11985 89
+ 142 1530
= 6579 11987
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 119
imp 119 11994
imp 11996 89
imp 11995 11997
imp 11998 89
imp 11986 11999
imp 11973 12000
all 12001
all 12002
all 12003
spec 3422 17 4077
spec 12004 127 12005
spec 11960 0 12006
spec 11915 5 12007
spec 11882 1 12008
mp 3436 12009 4077
mp 11833 12010 4077
mp 11858 4077 4077
intro 12012
intro 12013
mp 11861 12011 12014
intro 12015
dne 12016
= 1180 5
imp 12018 89
all 12019
imp 12020 89
= 1512 4081
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12021 12028
spec 2017 17 4077
spec 12029 127 12030
mp 2405 12031 4077
mp 3934 12017 12032
subst 2304 1 0 11857 12033
mp 320 4077 12034
intro 12035
gen 12036
mp 11835 11840 12037
intro 12038
dne 12039
intro 12040
mp 3462 11822 12041
intro 12042
intro 12043
gen 12044
gen 12045
gen 12046
mp 3469 11745 12047
intro 12048
= 0 0
imp 320 12050
+ 70 0
= 12052 0
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
imp 326 12057
imp 12058 89
imp 326 12059
imp 12060 89
imp 12051 12061
imp 12062 89
= 3425 0
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 904 12068
imp 12069 89
imp 301 12070
imp 12071 89
imp 2252 12072
imp 12073 89
imp 11833 119
imp 12074 12075
= 2348 0
imp 12077 89
all 12078
imp 12079 89
imp 12080 89
imp 2347 12081
imp 12082 89
imp 540 12083
imp 12084 89
imp 4864 12085
imp 12086 89
imp 11853 119
imp 12087 12088
all 12089
all 12076
all 12091
spec 3441 0 4077
spec 12092 5 12093
spec 12090 1 12094
spec 12076 0 12095
mp 3453 12096 4077
intro 4821
mp 12051 4077 12098
mp 326 4077 4077
* 5 0
+ 12101 0
= 12102 0
spec 12054 0 4077
+ 7469 0
= 12105 1
= 12105 4640
mul0 5
law 12108
refl 12102
law 12110
subst 12107 12101 0 12109 12111
subst 12106 10771 0 10773 12112
mp 12103 12104 12113
intro 12114
mp 12056 12100 12115
intro 12116
intro 12117
mp 12060 12099 12118
intro 12119
mp 12063 12097 12120
intro 12121
gen 12122
gen 12123
mp 3456 12049 12124
intro 12125
imp 9677 3427
imp 12127 89
= 2348 545
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 2347 12133
imp 12134 89
imp 2287 12130
imp 12136 89
imp 4889 89
imp 119 12138
= 726 545
imp 12140 89
all 12141
imp 12142 89
+ 1178 127
= 12144 545
imp 12145 89
imp 12143 12146
imp 12147 89
= 1563 382
imp 12149 89
all 12150
imp 12151 89
+ 9408 142
= 12153 382
imp 12154 89
imp 12152 12155
imp 12156 89
+ 1145 1
= 12158 382
imp 12159 89
imp 4909 12160
imp 12161 89
imp 5465 89
imp 37 12163
imp 12164 89
imp 12162 12165
imp 12157 12166
= 7709 683
imp 12168 89
all 12169
imp 12170 89
+ 8477 545
= 12172 683
imp 12173 89
imp 12171 12174
imp 12175 89
= 545 1
imp 12177 89
imp 2303 12178
imp 12179 89
imp 4937 12180
imp 12176 12181
all 12182
+ 8346 17
= 12184 854
imp 12185 89
imp 4949 12186
imp 12187 89
= 142 5
imp 12189 2305
imp 12190 89
imp 4964 12191
imp 12188 12192
all 12193
all 12194
spec 4995 5 5011
spec 12195 127 12196
spec 12183 1 12197
spec 12167 17 12198
mp 12148 12199 4077
mp 12137 12200 4077
mp 12139 12201 5020
intro 12202
dne 12203
intro 12204
mp 2287 4077 4077
mp 12129 12206 4077
intro 12207
mp 12137 12205 12208
mp 4889 4077 12209
intro 12210
gen 12211
mp 12131 4077 12212
intro 12213
dne 12214
intro 12215
mp 12132 4077 4077
intro 12217
intro 12218
mp 12134 4077 12219
intro 12220
dne 12221
mp 12132 12216 12222
intro 12223
mp 2347 4077 4077
intro 12225
intro 12226
mp 12134 4077 12227
intro 12228
dne 12229
mp 2347 12224 12230
intro 12231
= 5 142
imp 2341 12233
imp 540 12135
imp 12235 89
imp 12234 12236
mp 12235 4077 4077
intro 12238
intro 12239
mp 12237 4077 12240
intro 12241
dne 12242
mp 540 12243 4887
mp 12135 12232 12244
intro 12245
mp 9677 4077 4077
mp 3426 12247 4077
intro 12248
mp 12128 12246 12249
mp 37 4077 12250
intro 12251
gen 12252
mp 3428 4077 12253
intro 12254
dne 12255
intro 12256
mp 3429 4077 4077
intro 12258
intro 12259
mp 3431 4077 12260
intro 12261
dne 12262
mp 3429 12257 12263
intro 12264
mp 904 4077 4077
intro 12266
intro 12267
mp 3431 4077 12268
intro 12269
dne 12270
mp 904 12265 12271
intro 12272
mp 3433 4077 4077
intro 12274
intro 12275
mp 3435 4077 12276
intro 12277
dne 12278
mp 301 12279 4856
mp 3432 12273 12280
mp 119 4077 12281
intro 12282
mp 297 4077 4077
intro 12284
intro 12285
mp 313 4077 12286
intro 12287
dne 12288
mp 295 12289 4077
subst 2133 1 127 12290 4690
mp 3424 4077 4077
intro 12292
intro 12293
mp 3435 4077 12294
intro 12295
dne 12296
mp 295 12297 4077
subst 2304 127 1 12291 12298
mp 119 4077 12299
intro 12300
mp 2392 12283 12301
intro 12302
dne 12303
intro 12304
intro 12305
gen 12306
gen 12307
gen 12308
gen 12309
mp 3442 12126 12310
intro 12311
imp 3380 89
+ 142 1442
= 12314 1445
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 4909 2304
imp 4899 12322
imp 12321 12323
+ 127 1528
= 12325 5801
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 4932 119
imp 1273 12333
imp 12332 12334
all 12335
spec 3361 142 4077
spec 12336 5 12337
spec 12324 1 12338
= 1363 1374
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
+ 545 1364
= 1373 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
all 12352
imp 12353 89
+ 382 1444
= 12314 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
+ 382 1442
= 12363 1445
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12370 12321
imp 12362 12371
= 6579 1644
imp 12373 89
all 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
= 6579 5801
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
all 12384
imp 12385 89
imp 12332 12386
imp 12379 12387
all 12388
+ 142 1752
= 12390 5810
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
= 12390 1942
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 1949 12404
imp 12397 12405
all 12406
all 12407
spec 1176 142 4077
spec 12408 5 12409
spec 12389 127 12410
spec 12372 1 12411
imp 1830 3080
= 11931 545
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 4909 12418
imp 12419 89
imp 1836 12420
imp 12421 89
imp 12413 12422
imp 12423 89
+ 17 1442
= 12425 12355
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
all 12430
imp 12431 89
imp 12424 12432
spec 11699 142 11700
spec 12433 5 12434
mp 3398 12435 4077
mp 12354 12412 12436
+ 545 1444
= 12363 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
= 5709 1445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
all 12450
imp 12451 89
imp 12452 12370
imp 12445 12453
+ 683 1528
= 12455 1644
imp 12456 89
all 12457
imp 12458 89
imp 12459 89
all 12460
imp 12461 89
= 12455 5801
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12332 12469
imp 12462 12470
all 12471
spec 12408 127 12409
spec 12472 17 12473
spec 12454 1 12474
mp 1372 12475 4077
= 4183 1365
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
+ 127 1444
= 12425 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 1452 12491
imp 12332 1651
all 12493
spec 1200 142 4077
spec 12494 1 12495
spec 12492 17 12496
imp 1830 296
= 11931 142
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 4909 12503
imp 12504 89
imp 1836 12505
imp 12506 89
imp 12498 12507
imp 12508 89
= 12425 12438
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
all 12514
imp 12515 89
imp 12509 12516
spec 11813 142 11814
spec 12517 1 12518
mp 3411 12519 4077
mp 12483 12497 12520
mp 11661 12476 12521
mp 12346 12437 12522
mp 1381 12339 12523
mp 3395 4077 4077
intro 12525
intro 12526
mp 3397 4077 12527
intro 12528
dne 12529
= 0 142
imp 12531 89
= 2 545
imp 12533 89
all 12534
imp 12535 89
spec 4749 142 4750
spec 112 142 4077
mp 12536 12537 12538
subst 206 0 142 4077 4821
mp 3380 4077 12540
intro 12541
mp 12532 12539 12542
mp 3386 12530 12543
mp 676 4077 4077
intro 12545
intro 12546
mp 3393 12544 12547
intro 12548
dne 12549
mp 676 12524 12550
mp 3408 4077 4077
intro 12552
intro 12553
mp 3410 4077 12554
intro 12555
dne 12556
mp 3386 12557 12543
mp 3406 12558 5035
intro 12559
dne 12560
mp 2297 12551 12561
mp 119 4077 12562
intro 12563
mp 3399 4077 4077
intro 12565
intro 12566
mp 3410 4077 12567
intro 12568
dne 12569
mp 3380 12570 4077
subst 2133 1 17 12571 4690
+ 545 3363
+ 142 48
= 12573 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 4889
imp 4889 12581
imp 12583 89
imp 12582 12584
+ 382 3363
= 12586 3365
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 12593 5465
imp 5465 12593
imp 12595 89
imp 12594 12596
imp 12597 89
spec 3378 127 4077
spec 12598 17 12599
mp 12582 4077 4077
intro 12601
intro 12602
mp 12585 12600 12603
intro 12604
dne 12605
+ 545 70
= 4316 12607
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
subst 12614 142 0 4077 4077
mp 12581 12606 12615
subst 5465 17 1 12572 12616
mp 3382 4077 4077
intro 12618
intro 12619
mp 3397 4077 12620
intro 12621
dne 12622
mp 3380 12623 4077
subst 2304 127 1 12617 12624
mp 119 4077 12625
intro 12626
mp 12313 12564 12627
intro 12628
dne 12629
intro 12630
mp 3412 4077 12631
= 1373 1365
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
= 1363 11647
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
= 12363 11944
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12321 12370
imp 12653 12654
spec 12472 5 12473
spec 12655 17 12656
= 12425 11944
imp 12658 89
all 12659
imp 12660 89
imp 12661 89
all 12662
imp 12663 89
imp 12321 12664
spec 12494 5 12495
spec 12665 127 12666
mp 12354 12667 12436
mp 12646 12657 12668
subst 321 5 1 4077 6994
subst 12516 1 5 12670 12520
mp 12639 12669 12671
intro 12672
mp 3413 12632 12673
intro 12674
intro 12675
intro 12676
gen 12677
gen 12678
gen 12679
gen 12680
gen 12681
mp 3423 12312 12682
intro 12683
+ 142 6598
= 12685 1
= 3364 1
= 3364 128
spec 49 1 4077
refl 3365
law 12690
subst 12688 48 0 12689 12691
subst 12687 7682 17 7688 12692
subst 12686 3365 17 12693 4077
= 1 12685
= 12685 143
spec 49 5 4077
refl 3364
law 12698
subst 12696 3363 0 12697 12699
subst 12686 7684 127 10309 12700
subst 12695 3364 127 12701 12699
subst 5465 3364 17 12694 12702
mp 4889 4077 12703
intro 12704
gen 12705
mp 3368 4077 12706
intro 12707
dne 12708
mp 37 4077 12709
intro 12710
gen 12711
mp 3371 4077 12712
intro 12713
dne 12714
intro 12715
mp 3373 4077 12716
+ 142 3363
= 12718 3365
imp 12719 89
all 12720
imp 12721 89
imp 12722 89
all 12723
imp 12724 89
+ 17 3363
= 12726 3365
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
all 12731
imp 12732 89
spec 1257 0 4077
spec 12733 5 12734
subst 12725 5 1 4077 12735
intro 12736
mp 3374 12717 12737
intro 12738
gen 12739
gen 12740
mp 3379 12684 12741
intro 12742
imp 481 2304
imp 136 12744
spec 229 5 4077
spec 12745 1 12746
+ 5 142
= 829 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 136
imp 1171 12753
+ 5 545
= 184 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 123
imp 1381 12760
all 12761
spec 3355 17 4077
spec 12762 5 12763
spec 12754 1 12764
mp 1188 12765 4077
= 128 3347
imp 12767 89
all 12768
imp 12769 89
imp 799 8976
imp 9677 12771
spec 9200 17 9201
spec 12772 42 12773
mp 904 12774 4077
spec 12768 1 4077
spec 7676 1 7677
mp 11157 12776 12777
intro 12778
mp 12770 12775 12779
mp 3351 12766 12780
mp 123 12747 12781
= 7 3302
imp 12783 89
all 12784
imp 12785 89
= 184 12748
imp 12787 89
all 12788
imp 12789 89
imp 12790 123
imp 1164 12791
spec 12762 1 12763
spec 12792 5 12793
+ 142 1147
= 1512 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
all 12800
imp 12801 89
imp 1171 12802
= 4183 11647
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 1381 12810
all 12811
spec 1200 17 4077
spec 12812 5 12813
spec 12803 1 12814
mp 1188 12815 4077
mp 1197 12794 12816
= 128 3302
imp 12818 89
all 12819
imp 12820 89
imp 799 201
imp 2347 12822
+ 5 17
spec 9953 17 9955
spec 12823 12824 12825
mp 280 12826 4077
= 18 12824
spec 12819 5 4077
spec 7676 5 7677
mp 12828 12829 12830
intro 12831
mp 12821 12827 12832
mp 12786 12817 12833
mp 219 12782 12834
intro 12835
intro 12836
intro 12837
gen 12838
gen 12839
gen 12840
mp 3362 12743 12841
intro 12842
+ 3347 1
= 12844 17
imp 12845 89
all 12846
imp 12847 89
= 829 3300
imp 12849 89
all 12850
imp 12851 89
+ 3300 1
= 12853 5
imp 12854 89
all 12855
imp 12856 89
imp 12857 8976
imp 12852 12858
spec 9200 42 9201
spec 12859 5 12860
mp 3351 12861 4077
imp 201 12857
imp 1164 12863
+ 17 545
+ 12865 1
= 12866 5
imp 12867 89
all 12868
imp 12869 89
imp 201 12870
imp 1381 12871
all 12872
spec 3345 17 4077
spec 12873 1 12874
spec 12864 5 12875
mp 1197 12876 12816
mp 215 9863 4077
mp 330 12877 12878
mp 12848 12862 12879
mp 9867 9868 12880
intro 12881
dne 12882
intro 12883
intro 12884
gen 12885
gen 12886
gen 12887
mp 3356 12843 12888
intro 12889
= 128 258
imp 12891 89
all 12892
imp 12893 89
imp 8976 136
imp 12894 12895
= 143 17
imp 12897 89
all 12898
imp 12899 89
imp 123 799
imp 12900 12901
all 12902
spec 140 5 4077
spec 12903 6 12904
spec 12896 1 12905
mp 10552 12906 10566
mp 201 12907 4077
+ 127 142
+ 12909 1
= 12910 17
imp 12911 89
all 12912
imp 12913 89
= 174 17
imp 12915 89
all 12916
imp 12917 89
= 12910 150
imp 12919 89
all 12920
imp 12921 89
+ 142 545
+ 12923 1
= 12924 148
imp 12925 89
all 12926
imp 12927 89
= 149 5
imp 12929 89
all 12930
imp 12931 89
= 12924 5
imp 12933 89
all 12934
imp 12935 89
imp 12932 12936
imp 12928 12937
+ 545 382
+ 12939 1
= 12940 17
imp 12941 89
all 12942
imp 12943 89
= 12940 5
imp 12945 89
all 12946
imp 12947 89
imp 123 12948
imp 12944 12949
all 12950
spec 140 3302 4077
spec 12951 25 12952
spec 12938 5 12953
= 7634 5
imp 12955 89
all 12956
imp 12957 89
= 12924 8435
imp 12959 89
all 12960
imp 12961 89
imp 12958 12962
imp 9494 12963
+ 545 17
+ 12965 1
= 12966 644
imp 12967 89
all 12968
imp 12969 89
imp 123 12970
imp 9504 12971
all 12972
+ 382 17
+ 12974 1
= 12975 150
imp 12976 89
all 12977
imp 12978 89
imp 123 12979
imp 9515 12980
all 12981
all 12982
spec 159 17 4077
spec 12983 17 12984
spec 12973 127 12985
spec 12964 1 12986
mp 9490 12987 9529
= 1147 5
imp 12989 89
all 12990
imp 12991 89
imp 207 12958
imp 12992 12993
spec 2831 127 4077
spec 12994 1 12995
+ 148 1147
= 1146 12997
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 12021
imp 12021 13004
imp 13006 89
imp 13005 13007
+ 12965 1364
= 1363 13009
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 12992
imp 12992 13016
imp 13018 89
imp 13017 13019
imp 13020 89
+ 2945 1444
= 1443 13022
imp 13023 89
all 13024
imp 13025 89
imp 13026 89
all 13027
imp 13028 89
= 1364 5
imp 13030 89
all 13031
imp 13032 89
imp 13029 13033
imp 13033 13029
imp 13035 89
imp 13034 13036
imp 13037 89
all 13038
spec 3335 127 4077
spec 13039 17 13040
spec 13021 1 13041
mp 13005 4077 4077
intro 13043
intro 13044
mp 13008 13042 13045
intro 13046
dne 13047
= 1 150
refl 25
law 13050
subst 13049 25 5 4077 13051
subst 12346 5 25 13052 4077
mp 13004 13048 13053
mp 12021 12996 13054
mp 207 13055 4077
mp 799 12988 13056
mp 12922 12954 13057
= 150 1
imp 13059 12932
spec 125 25 4077
spec 13060 5 13061
mp 120 13062 4077
mp 12918 13058 13063
intro 13064
imp 9069 4940
spec 204 17 4077
spec 13066 5 13067
mp 9110 13068 4077
= 7684 1
= 7684 128
subst 2133 1 0 4077 4690
subst 13071 0 1 13072 8196
subst 13070 25 5 4077 13073
subst 4939 7682 5 13074 8197
mp 37 13069 13075
intro 13076
mp 207 13065 13077
mp 12914 4077 13078
intro 13079
gen 13080
mp 122 12908 13081
intro 13082
dne 13083
intro 13084
intro 13085
gen 13086
gen 13087
gen 13088
mp 3346 12890 13089
intro 13090
imp 12028 12021
spec 2217 17 4077
spec 13092 1 13093
+ 2945 1178
+ 7684 1180
= 13095 13096
imp 13097 89
all 13098
imp 13099 89
imp 13100 89
all 13101
imp 13102 89
+ 3302 1145
+ 7682 1147
= 13104 13105
imp 13106 89
all 13107
imp 13108 89
imp 13109 89
all 13110
imp 13111 89
= 1156 4081
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13112 13119
+ 3300 1362
+ 3302 1364
= 13121 13122
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 13129 11654
all 13130
+ 3300 1442
+ 3302 1444
= 13132 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
= 12314 12484
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13140 13147
all 13148
all 13149
spec 3314 17 4077
spec 13150 1 13151
spec 13131 0 13152
spec 13120 5 13153
+ 2565 1145
= 13155 1157
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
= 1 7682
refl 9971
law 13164
subst 13163 9971 5 11164 13165
refl 8
law 13167
spec 12803 8 12814
mp 3328 13169 4077
subst 12802 8 8 13168 13170
subst 13162 5 9971 13166 13171
mp 13103 13154 13172
mp 11760 13094 13173
intro 13174
mp 3329 4077 13175
= 13095 1190
imp 13177 89
all 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
+ 2565 1147
= 1512 13184
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
all 13189
imp 13190 89
imp 13162 13191
spec 12812 8 12813
spec 13192 5 13193
+ 10305 1147
= 1512 13195
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13119 13112
imp 11654 13129
all 13204
imp 13147 13140
all 13206
all 13207
spec 3319 17 4077
spec 13208 1 13209
spec 13205 0 13210
spec 13203 5 13211
spec 12029 1 12030
mp 2147 13213 4077
mp 11760 13212 13214
subst 13202 8 8 13168 13215
subst 13162 9971 5 11164 13216
mp 13183 13194 13217
intro 13218
mp 3330 13176 13219
intro 13220
gen 13221
gen 13222
gen 13223
mp 3336 13091 13224
intro 13225
+ 8409 1362
+ 12909 1364
= 13227 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
all 13233
imp 13234 89
+ 142 382
+ 13236 1442
+ 12923 1444
= 13237 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
+ 8409 6596
= 13246 13228
imp 13247 89
all 13248
imp 13249 89
spec 13243 5 4077
spec 13248 1 4077
= 13246 1
+ 17 1146
+ 545 6596
+ 127 13255
= 13256 1
+ 17 1148
+ 127 5640
= 13259 1
+ 5273 3302
+ 12909 1362
= 1 13262
= 13262 1
+ 3302 5273
+ 12909 1202
= 13266 1
+ 5273 127
+ 17 13268
+ 1202 1
+ 127 13270
+ 1202 128
= 13271 13272
spec 8420 5273 8421
spec 13273 127 13274
+ 127 5273
+ 17 13276
+ 142 1202
+ 127 13278
= 13279 128
spec 10300 5273 10301
refl 13277
law 13282
subst 13280 13276 13268 13281 13283
+ 127 143
= 12910 13285
spec 8438 127 8439
spec 13286 5273 13287
subst 13267 13277 13269 13284 13288
subst 13267 13269 13261 13275 13289
= 13262 12910
= 1364 5310
spec 66 545 4077
spec 13292 1 13293
refl 3303
law 13295
subst 13291 1147 5273 13294 13296
subst 13264 13265 13261 13290 13297
subst 13263 3303 13261 13298 13296
= 13259 128
= 5640 1
= 5640 143
refl 1148
law 13303
subst 13302 1147 5273 13294 13304
subst 13301 13276 13268 13281 13305
refl 13258
law 13307
subst 13300 1148 13268 13306 13308
subst 13260 13269 13261 13275 13309
subst 13260 13261 3303 13299 13310
= 13256 128
refl 13254
law 13313
subst 13312 1146 1148 4077 13314
subst 13257 13258 3303 13311 13315
+ 1044 3300
= 1 13256
+ 1044 142
+ 17 13319
+ 5466 1
+ 127 13321
+ 5466 128
= 13322 13323
spec 8420 1044 8421
spec 13324 142 13325
= 13255 1
+ 142 1044
spec 7636 1044 7637
= 13255 7634
spec 13292 5 13293
refl 1146
law 13332
subst 13330 1145 1044 13331 13333
subst 13327 13328 13319 13329 13334
subst 13312 1146 13319 13335 13314
subst 13257 13320 13317 13326 13336
subst 13318 13254 13317 13337 13314
+ 3300 1044
+ 8409 5466
= 13340 1
+ 17 13328
+ 545 5466
+ 127 13343
= 13344 128
refl 13342
law 13346
subst 13345 13328 13319 13329 13347
spec 8434 1044 8440
subst 13341 13342 13320 13348 13349
subst 13341 13320 13317 13326 13350
= 13246 8432
refl 3301
law 13353
subst 13352 1145 1044 13331 13354
subst 13253 13339 13317 13351 13355
subst 13253 13317 13254 13338 13356
subst 13253 13254 3303 13316 13357
mp 3304 13252 13358
intro 13359
mp 13250 13251 13360
intro 13361
mp 13245 4077 13362
intro 13363
gen 13364
mp 1151 4077 13365
intro 13366
dne 13367
mp 13235 4077 13368
intro 13369
gen 13370
mp 1154 4077 13371
intro 13372
dne 13373
intro 13374
gen 13375
gen 13376
gen 13377
gen 13378
mp 3320 13226 13379
intro 13380
= 13255 1365
imp 13382 89
all 13383
imp 13384 89
spec 12443 5 4077
spec 13383 1 4077
= 13254 13258
+ 1 13255
+ 1 5640
= 13389 13390
= 13255 5640
imp 13391 13392
+ 382 8620
+ 1 13394
= 13395 13
= 13394 5
imp 13396 13397
all 13398
spec 46 1146 4077
spec 13399 1148 13400
spec 13393 17 13401
= 1 13259
subst 13403 13258 13261 13310 13308
subst 13264 13261 13258 13404 13298
subst 13253 3303 13258 13405 4077
= 1 13246
subst 13407 3301 13317 13356 13354
subst 13257 13317 3301 13408 13337
subst 13257 3301 13258 13406 13409
mp 13388 13402 13410
mp 1149 13387 13411
intro 13412
mp 13385 13386 13413
intro 13414
mp 12445 4077 13415
intro 13416
gen 13417
mp 3306 4077 13418
intro 13419
dne 13420
mp 1372 4077 13421
intro 13422
gen 13423
mp 3309 4077 13424
intro 13425
dne 13426
intro 13427
gen 13428
gen 13429
gen 13430
gen 13431
mp 3315 13381 13432
intro 13433
spec 11471 1 4077
subst 321 5 3285 4077 6994
= 11243 1
= 11246 1
+ 1 55
= 11249 8
refl 13439
law 13441
subst 13440 55 1 7288 13442
= 11246 10648
refl 4660
law 13445
subst 13444 55 1 7288 13446
subst 13438 13439 3285 13443 13447
spec 4661 1 4668
subst 13437 4660 3285 13448 13449
= 3515 64
subst 13451 1030 4611 4629 11416
subst 11340 4659 3285 13450 13452
subst 11340 3285 5 13436 13453
mp 3290 13435 13454
intro 13455
mp 11473 4077 13456
intro 13457
gen 13458
mp 3288 4077 13459
intro 13460
dne 13461
intro 13462
mp 3294 4077 13463
spec 10955 1 4077
subst 11414 3268 5 4077 11416
subst 2304 3268 3285 13453 13466
mp 3286 13465 13467
intro 13468
mp 10957 4077 13469
intro 13470
gen 13471
mp 3292 4077 13472
intro 13473
dne 13474
intro 13475
mp 3295 13464 13476
intro 13477
gen 13478
mp 3299 13434 13479
intro 13480
spec 256 51 4077
mp 3263 4736 13482
mp 3275 13483 4740
intro 13484
dne 13485
mp 3267 4730 13486
mp 4726 4728 13487
mp 206 4077 4822
intro 13489
mp 4747 4753 13490
mp 250 13488 13491
intro 13492
intro 13493
gen 13494
gen 13495
mp 3284 13481 13496
intro 13497
imp 9386 553
imp 147 206
imp 13500 89
imp 13499 13501
imp 13502 89
imp 13503 89
all 13504
= 25 545
imp 13506 89
all 13507
imp 13508 89
imp 13509 541
= 7634 17
imp 13511 89
all 13512
imp 13513 89
imp 13514 206
imp 13515 89
imp 13510 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
spec 3252 17 4077
spec 13521 5 13522
= 18 127
imp 9386 13524
imp 147 320
imp 13526 89
imp 13525 13527
imp 13528 89
imp 9396 9383
= 7634 142
imp 13531 89
all 13532
imp 13533 89
imp 13534 206
imp 13535 89
imp 13530 13536
imp 13537 89
= 25 18
= 13 42
imp 13540 2342
spec 46 1 4077
spec 45 5 13542
spec 13541 17 13543
= 1 2945
refl 18
law 13546
subst 13545 18 127 4077 13547
mp 13499 4077 4077
intro 13549
intro 13550
mp 13502 4077 13551
intro 13552
dne 13553
spec 9384 5 4077
mp 13524 13555 4077
intro 13556
mp 9386 13554 13557
subst 13059 127 18 13548 13558
mp 13539 13544 13559
subst 13538 1 5 13560 4077
mp 13529 4077 13561
intro 13562
gen 13563
mp 13505 13523 13564
intro 13565
dne 13566
intro 13567
gen 13568
gen 13569
gen 13570
mp 3257 13498 13571
intro 13572
imp 489 481
spec 221 5 4077
spec 13574 1 13575
mp 215 13576 4077
imp 13505 89
spec 13504 1 4077
intro 4077
mp 3244 4077 13580
mp 132 4077 4077
intro 13582
dne 13583
intro 13584
mp 3245 13581 13585
intro 13586
mp 3248 13579 13587
intro 13588
mp 13578 4077 13589
intro 13590
gen 13591
mp 218 13577 13592
intro 13593
dne 13594
mp 3251 4077 13595
intro 13596
= 4640 5
imp 219 13598
imp 123 12050
imp 13600 89
imp 13599 13601
imp 13602 89
spec 3249 0 4077
= 9971 1
spec 228 5 4727
mp 219 13606 4077
mp 123 13607 4077
subst 13605 1 5 13608 9975
intro 13609
mp 13599 4077 13610
mp 13600 13611 12098
intro 13612
mp 13603 13604 13613
intro 13614
mp 3251 4077 13615
intro 13616
mp 215 13597 13617
intro 13618
dne 13619
gen 13620
gen 13621
mp 3253 13573 13622
intro 13623
imp 3090 1308
imp 13625 89
imp 13626 89
imp 362 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
= 1563 1486
imp 13636 89
all 13637
imp 13638 89
+ 1491 545
= 17 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13639 13645
imp 13646 89
imp 13647 89
imp 1484 13648
imp 13649 89
imp 13650 89
imp 362 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
imp 1484 1929
imp 13660 89
imp 13661 89
imp 362 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
imp 13667 89
all 13668
imp 13669 89
imp 13670 2304
imp 13659 13671
imp 1542 2711
all 13673
all 13674
imp 13675 1902
imp 13676 89
imp 13677 89
imp 362 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13675 5261
imp 13687 89
imp 13688 89
imp 362 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
all 13695
imp 13696 89
imp 13697 119
imp 13686 13698
all 13699
imp 1273 5660
all 13701
all 13702
imp 13703 1430
imp 13704 89
imp 13705 89
imp 362 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 13703 1308
imp 13715 89
imp 13716 89
imp 362 13717
imp 13718 89
imp 13719 89
all 13720
imp 13721 89
imp 13722 89
all 13723
imp 13724 89
imp 13725 119
imp 13714 13726
all 13727
all 13728
spec 2094 17 4077
spec 13729 17 13730
spec 13700 5 13731
spec 13672 1 13732
mp 3101 13733 4077
imp 676 431
all 13735
all 13736
imp 13737 4516
imp 13738 89
imp 13739 89
imp 362 13740
imp 13741 89
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
* 17 51
spec 53 17 4077
* 854 51
= 184 13751
imp 13752 89
all 13753
imp 13754 89
* 887 51
= 59 13756
imp 13757 89
all 13758
imp 13759 89
imp 13760 392
all 13761
imp 13762 412
imp 13762 89
imp 13764 426
imp 13765 89
imp 13763 13766
imp 13767 89
imp 381 13768
imp 13755 13769
all 13770
all 13771
* 382 51
s 13773
* 13774 5
s 13775
= 829 13776
imp 13777 89
all 13778
imp 13779 89
* 1 13776
+ 13781 127
= 17 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13780 13787
imp 13788 89
imp 13789 89
imp 13772 13790
imp 13791 89
imp 13792 89
imp 362 13793
imp 13794 89
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
all 13799
imp 13800 89
= 208 17
imp 2446 392
all 13803
imp 13804 412
imp 13804 89
imp 13806 426
imp 13807 89
imp 13805 13808
imp 13809 89
imp 381 13810
imp 3854 13811
all 13812
all 13813
= 1031 3858
imp 13815 89
all 13816
imp 13817 89
+ 3863 51
= 17 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 13818 13824
imp 13825 89
imp 13826 89
imp 13814 13827
imp 13828 89
imp 13829 89
imp 362 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
= 302 51
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
= 1180 51
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
* 127 51
s 13849
+ 13850 1
= 13851 13776
imp 13852 89
all 13853
imp 13854 89
+ 13781 13849
= 17 13856
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 13855 13861
imp 13862 89
imp 13863 89
imp 13772 13864
imp 13865 89
imp 13866 89
imp 362 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
imp 3162 13875
imp 13838 13876
imp 13848 13877
imp 3086 13878
= 1147 51
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13814 4412
imp 13885 89
imp 13886 89
imp 362 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
= 208 142
= 184 13756
imp 13897 89
all 13898
imp 13899 89
* 1543 51
= 59 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 392
all 13906
imp 13907 412
imp 13907 89
imp 13909 426
imp 13910 89
imp 13908 13911
imp 13912 89
imp 381 13913
imp 13900 13914
all 13915
all 13916
* 683 51
s 13918
* 13919 5
s 13920
= 3044 13921
imp 13922 89
all 13923
imp 13924 89
* 1 13921
+ 13926 3042
= 17 13927
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
imp 13925 13932
imp 13933 89
imp 13934 89
imp 13917 13935
imp 13936 89
imp 13937 89
imp 362 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 13896 13946
imp 13895 13947
imp 13884 13948
imp 4133 13949
all 13950
= 1031 382
imp 13952 89
all 13953
imp 13954 89
= 1 382
imp 1985 13956
imp 2022 13957
all 13958
imp 13959 89
imp 13955 13960
imp 13961 89
= 1364 127
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
= 208 545
* 1543 683
= 184 13969
imp 13970 89
all 13971
imp 13972 89
* 1702 854
= 59 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 392
all 13979
imp 13980 412
imp 13980 89
imp 13982 426
imp 13983 89
imp 13981 13984
imp 13985 89
imp 381 13986
imp 13973 13987
all 13988
all 13989
* 854 545
s 13991
* 13992 5
s 13993
= 3044 13994
imp 13995 89
all 13996
imp 13997 89
* 1 13994
+ 13999 3042
= 17 14000
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
imp 13998 14005
imp 14006 89
imp 14007 89
imp 13990 14008
imp 14009 89
imp 14010 89
imp 362 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
imp 13968 14019
imp 3101 14020
imp 13967 14021
imp 13962 14022
all 14023
all 14024
spec 3193 17 4077
spec 14025 51 14026
spec 13951 51 14027
spec 13879 1 14028
mp 2509 14029 4077
spec 3218 17 4077
mp 2509 14031 4077
mp 13843 14030 14032
imp 102 391
imp 2446 14034
all 14035
imp 366 13811
all 14037
all 14038
imp 14039 435
imp 14040 89
imp 14041 89
imp 362 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14039 1233
imp 14051 89
imp 14052 89
imp 362 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
= 995 3858
imp 14062 89
all 14063
imp 14064 89
+ 3863 258
= 17 14066
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 14065 14071
imp 14072 89
imp 14073 89
imp 13814 14074
imp 14075 89
imp 14076 89
imp 362 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14036 14085
imp 14061 14086
imp 847 13811
all 14088
all 14089
imp 14090 938
imp 14091 89
imp 14092 89
imp 362 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 957 13811
all 14102
all 14103
imp 14104 1008
imp 14105 89
imp 14106 89
imp 362 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 13804 14115
imp 14101 14116
all 14117
spec 1023 51 4077
spec 14118 0 14119
spec 14087 0 14120
spec 446 51 4077
mp 14050 14121 14122
imp 14036 3222
imp 3222 14036
imp 14125 89
imp 14124 14126
spec 3227 0 4077
mp 14125 4077 4077
intro 14129
intro 14130
mp 14127 14128 14131
intro 14132
dne 14133
mp 3222 14134 13580
mp 14036 14123 14135
mp 13838 14033 14136
mp 3229 4077 4077
intro 14138
intro 14139
mp 3236 4077 14140
intro 14141
dne 14142
mp 2503 9283 9223
mp 301 14143 14144
subst 9959 246 17 14145 9992
mp 13802 14137 14146
subst 13801 52 1 10623 14147
subst 13748 13749 17 13750 14148
mp 13635 13734 14149
intro 14150
intro 14151
gen 14152
gen 14153
intro 14154
gen 14155
mp 3243 13624 14156
intro 14157
intro 13580
mp 3223 4077 14159
spec 3205 1 4077
mp 2446 14161 4077
intro 14162
intro 14163
gen 14164
intro 14165
mp 3224 14160 14166
intro 14167
gen 14168
mp 3228 14158 14169
intro 14170
spec 8746 1 8747
mp 3210 14172 9180
mp 8744 14173 9298
intro 14174
mp 391 14175 14162
intro 14176
intro 14177
gen 14178
mp 3219 14171 14179
intro 14180
spec 3203 1 4077
spec 3202 51 14182
mp 2446 14183 4077
spec 97 1 4077
mp 97 14184 14185
intro 14186
gen 14187
mp 3206 14181 14188
intro 14189
imp 207 136
imp 2147 14191
spec 2831 5 4077
spec 14192 1 14193
mp 1998 14194 4077
mp 207 14195 4077
mp 123 12747 14196
mp 3673 9753 4077
mp 219 14197 14198
mp 119 4077 14199
intro 14200
subst 119 0 5 9737 4077
intro 14202
= 48 17
imp 14204 89
all 14205
imp 14206 89
spec 3199 5 4077
subst 390 1 0 4077 4077
mp 14207 14208 14209
mp 320 14203 14210
subst 2133 1 5 14211 4690
mp 119 4077 14212
intro 14213
mp 207 14201 14214
intro 14215
dne 14216
mp 119 4077 14217
intro 14218
subst 2304 0 1 13072 4077
intro 14220
mp 206 14221 9807
mp 119 4077 14222
intro 14223
mp 3673 14219 14224
intro 14225
dne 14226
intro 14227
intro 14228
gen 14229
gen 14230
mp 3204 14190 14231
intro 14232
= 1 3363
refl 48
law 14235
subst 14234 48 5 4077 14236
subst 2304 48 0 12689 14237
mp 320 4077 14238
intro 14239
gen 14240
mp 3197 4077 14241
intro 14242
dne 14243
intro 14244
gen 14245
mp 3200 14233 14246
intro 14247
= 184 3107
imp 14249 89
all 14250
imp 14251 89
imp 14252 2529
all 14253
all 14254
s 4950
* 14256 5
s 14257
= 829 14258
imp 14259 89
all 14260
imp 14261 89
* 1 14258
+ 14263 127
= 17 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14262 14269
imp 14270 89
imp 14271 89
imp 14255 14272
imp 14273 89
imp 14274 89
imp 362 14275
imp 14276 89
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 847 2684
all 14286
all 14287
imp 14288 938
imp 14289 89
imp 14290 89
imp 362 14291
imp 14292 89
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
spec 1028 529 4077
spec 14302 529 14303
* 142 545
s 14305
+ 14306 1
= 14307 14258
imp 14308 89
all 14309
imp 14310 89
+ 14263 14305
= 17 14312
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 14311 14317
imp 14318 89
imp 14319 89
imp 14255 14320
imp 14321 89
imp 14322 89
imp 362 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
= 184 2516
imp 14332 89
all 14333
imp 14334 89
imp 14335 2684
all 14336
all 14337
s 3102
* 14339 5
s 14340
= 829 14341
imp 14342 89
all 14343
imp 14344 89
* 1 14341
+ 14346 127
= 17 14347
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 14345 14352
imp 14353 89
imp 14354 89
imp 14338 14355
imp 14356 89
imp 14357 89
imp 362 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
+ 9260 17
= 42 14367
+ 1348 1
= 8 14369
= 5 1348
imp 14370 14371
spec 40 1 4077
spec 39 9260 14373
spec 14372 17 14374
= 3347 1
+ 1348 127
= 1320 14377
= 1 183
refl 6
law 14380
subst 14379 6 142 4077 14381
refl 142
law 14383
subst 4127 142 6 14382 14384
= 367 1
* 4662 17
* 7628 127
= 14388 1
+ 17 9260
spec 7676 9260 7677
+ 9938 9260
+ 10002 1348
+ 1 1348
= 14393 14394
spec 56 17 4077
refl 14392
law 14397
subst 14395 9938 17 14396 14398
* 7628 1
+ 55 70
= 14400 14401
spec 4666 5 4667
spec 14402 17 14403
subst 14389 14392 14390 14399 14404
subst 14389 14390 14367 14391 14405
= 367 1320
* 6 17
refl 14408
law 14409
subst 14407 6 4662 11174 14410
subst 14386 14387 14367 14406 14411
subst 14378 6 142 14385 14412
= 1147 142
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
= 1364 545
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 13675 7722
imp 14424 89
imp 14425 89
imp 362 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
= 7675 1382
imp 14366 14435
imp 14434 14436
imp 14423 14437
imp 13962 14438
= 1444 382
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
= 726 1861
imp 14445 89
all 14446
imp 14447 89
+ 1866 142
= 17 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14448 14454
imp 14455 89
imp 14456 89
imp 5663 14457
imp 14458 89
imp 14459 89
imp 362 14460
imp 14461 89
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
= 184 2671
imp 14469 89
all 14470
imp 14471 89
* 1778 1702
= 59 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 392
all 14478
imp 14479 412
imp 14479 89
imp 14481 426
imp 14482 89
imp 14480 14483
imp 14484 89
imp 381 14485
imp 14472 14486
all 14487
all 14488
s 3107
* 14490 5
s 14491
= 829 14492
imp 14493 89
all 14494
imp 14495 89
* 1 14492
+ 14497 127
= 17 14498
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 14496 14503
imp 14504 89
imp 14505 89
imp 14489 14506
imp 14507 89
imp 14508 89
imp 362 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
= 13 1362
imp 14517 14518
imp 14468 14519
imp 14444 14520
imp 6457 14521
all 14522
= 1530 127
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
* 1778 683
= 184 14529
imp 14530 89
all 14531
imp 14532 89
* 1783 854
= 59 14534
imp 14535 89
all 14536
imp 14537 89
imp 14538 392
all 14539
imp 14540 412
imp 14540 89
imp 14542 426
imp 14543 89
imp 14541 14544
imp 14545 89
imp 381 14546
imp 14533 14547
all 14548
all 14549
* 1543 545
s 14551
* 14552 5
s 14553
= 829 14554
imp 14555 89
all 14556
imp 14557 89
* 1 14554
+ 14559 127
= 17 14560
imp 14561 89
all 14562
imp 14563 89
imp 14564 89
imp 14558 14565
imp 14566 89
imp 14567 89
imp 14550 14568
imp 14569 89
imp 14570 89
imp 362 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
= 13 1442
imp 14579 14580
imp 3101 14581
imp 14528 14582
imp 6468 14583
all 14584
all 14585
spec 3160 142 4077
spec 14586 127 14587
spec 14523 17 14588
spec 14439 1 14589
mp 4133 14590 4077
mp 14418 14591 4077
mp 13659 14592 4077
mp 14283 14593 4077
subst 14376 161 14367 14413 14594
mp 14368 14375 14595
subst 14366 1 9260 14596 4077
mp 14331 4077 14597
intro 14598
gen 14599
mp 14285 14304 14600
intro 14601
dne 14602
intro 14603
intro 14604
intro 14605
intro 14606
gen 14607
gen 14608
gen 14609
gen 14610
mp 3194 14248 14611
intro 14612
imp 3106 934
all 14614
all 14615
= 8234 3127
imp 14617 89
all 14618
imp 14619 89
+ 3132 3815
= 17 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14620 14626
imp 14627 89
imp 14628 89
imp 14616 14629
imp 14630 89
imp 14631 89
imp 362 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 89
all 14638
imp 14639 89
s 12909
+ 14641 1
= 14642 3127
imp 14643 89
all 14644
imp 14645 89
+ 3132 12909
= 17 14647
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 14646 14652
imp 14653 89
imp 14654 89
imp 14616 14655
imp 14656 89
imp 14657 89
imp 362 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
all 14664
imp 14665 89
imp 14252 1481
all 14667
all 14668
s 12923
+ 14670 1
= 14671 14258
imp 14672 89
all 14673
imp 14674 89
+ 14263 12923
= 17 14676
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 14675 14681
imp 14682 89
imp 14683 89
imp 14669 14684
imp 14685 89
imp 14686 89
imp 362 14687
imp 14688 89
imp 14689 89
all 14690
imp 14691 89
imp 14692 89
all 14693
imp 14694 89
imp 14669 14272
imp 14696 89
imp 14697 89
imp 362 14698
imp 14699 89
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
= 12824 1
imp 14706 14707
imp 14695 14708
imp 14335 2711
all 14710
all 14711
= 726 14341
imp 14713 89
all 14714
imp 14715 89
+ 14346 142
= 17 14717
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14716 14722
imp 14723 89
imp 14724 89
imp 14712 14725
imp 14726 89
imp 14727 89
imp 362 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
all 14734
imp 14735 89
imp 14712 14355
imp 14737 89
imp 14738 89
imp 362 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 119
imp 14736 14748
all 14749
spec 13729 529 13730
spec 14750 13 14751
spec 14709 163 14752
= 726 14258
imp 14754 89
all 14755
imp 14756 89
+ 14263 142
= 17 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 14757 14763
imp 14764 89
imp 14765 89
imp 14255 14766
imp 14767 89
imp 14768 89
imp 362 14769
imp 14770 89
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
all 14775
imp 14776 89
= 2567 14258
imp 14778 89
all 14779
imp 14780 89
+ 14263 2565
= 17 14782
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
imp 14781 14787
imp 14788 89
imp 14789 89
imp 14669 14790
imp 14791 89
imp 14792 89
imp 362 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14798 89
all 14799
imp 14800 89
imp 13670 14801
imp 14777 14802
imp 14338 14725
imp 14804 89
imp 14805 89
imp 362 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
= 2567 14341
imp 14815 89
all 14816
imp 14817 89
+ 14346 2565
= 17 14819
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
imp 14818 14824
imp 14825 89
imp 14826 89
imp 14712 14827
imp 14828 89
imp 14829 89
imp 362 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 13697 14838
imp 14814 14839
all 14840
* 1702 683
= 184 14842
imp 14843 89
all 14844
imp 14845 89
imp 14846 14486
all 14847
all 14848
* 887 545
s 14850
* 14851 5
s 14852
= 726 14853
imp 14854 89
all 14855
imp 14856 89
* 1 14853
+ 14858 142
= 17 14859
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 14857 14864
imp 14865 89
imp 14866 89
imp 14849 14867
imp 14868 89
imp 14869 89
imp 362 14870
imp 14871 89
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14846 5660
all 14879
all 14880
= 2567 14853
imp 14882 89
all 14883
imp 14884 89
+ 14858 2565
= 17 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 14885 14891
imp 14892 89
imp 14893 89
imp 14881 14894
imp 14895 89
imp 14896 89
imp 362 14897
imp 14898 89
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
all 14903
imp 14904 89
imp 13725 14905
imp 14878 14906
all 14907
all 14908
imp 12992 89
* 1783 887
= 59 14911
imp 14912 89
all 14913
imp 14914 89
imp 14915 392
all 14916
imp 14917 412
imp 14917 89
imp 14919 426
imp 14920 89
imp 14918 14921
imp 14922 89
imp 381 14923
imp 14533 14924
all 14925
all 14926
= 726 14554
imp 14928 89
all 14929
imp 14930 89
+ 14559 142
= 17 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14931 14937
imp 14938 89
imp 14939 89
imp 14927 14940
imp 14941 89
imp 14942 89
imp 362 14943
imp 14944 89
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 14533 1481
all 14952
all 14953
= 2567 14554
imp 14955 89
all 14956
imp 14957 89
+ 14559 2565
= 17 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
imp 14966 89
imp 14954 14967
imp 14968 89
imp 14969 89
imp 362 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
all 14976
imp 14977 89
imp 2062 14978
imp 14951 14979
all 14980
all 14981
all 14982
imp 14910 14983
imp 4133 14984
spec 2938 127 4077
spec 14985 17 14986
mp 3086 14987 4077
mp 3087 14988 4077
spec 14909 17 14989
spec 14841 1 14990
spec 14803 5 14991
mp 3152 14992 4077
mp 3101 14993 4077
mp 14666 14753 14994
* 545 854
= 184 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 1481
all 15001
all 15002
* 127 382
s 15004
* 15005 5
s 15006
= 1111 15007
imp 15008 89
all 15009
imp 15010 89
* 1 15007
+ 15012 1109
= 17 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15011 15018
imp 15019 89
imp 15020 89
imp 15003 15021
imp 15022 89
imp 15023 89
imp 362 15024
imp 15025 89
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
all 15030
imp 15031 89
* 545 887
= 184 15033
imp 15034 89
all 15035
imp 15036 89
imp 15037 2711
all 15038
all 15039
* 127 683
s 15041
* 15042 5
s 15043
= 3044 15044
imp 15045 89
all 15046
imp 15047 89
* 1 15044
+ 15049 3042
= 17 15050
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
imp 15048 15055
imp 15056 89
imp 15057 89
imp 15040 15058
imp 15059 89
imp 15060 89
imp 362 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
all 15069
imp 13670 15070
spec 3074 17 4077
spec 15071 5 15072
mp 3101 15073 4077
spec 15032 127 15074
mp 14640 14995 15075
intro 15076
intro 15077
intro 15078
intro 15079
gen 15080
gen 15081
gen 15082
gen 15083
mp 3161 14613 15084
intro 15085
* 727 683
= 184 15087
imp 15088 89
all 15089
imp 15090 89
imp 15091 934
all 15092
all 15093
+ 597 1
* 561 5
s 15096
= 15095 15097
imp 15098 89
all 15099
imp 15100 89
* 1 15097
+ 15102 596
= 17 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
imp 15101 15108
imp 15109 89
imp 15110 89
imp 15094 15111
imp 15112 89
imp 15113 89
imp 362 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
all 15120
imp 15121 89
imp 3071 15122
all 15123
= 184 6568
imp 15125 89
all 15126
imp 15127 89
imp 15128 2031
all 15129
all 15130
s 6566
+ 15132 1
* 0 142
s 15134
* 15135 5
s 15136
= 15133 15137
imp 15138 89
all 15139
imp 15140 89
* 1 15137
+ 15142 6566
= 17 15143
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 15141 15148
imp 15149 89
imp 15150 89
imp 15131 15151
imp 15152 89
imp 15153 89
imp 362 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
ind 3071
imp 676 934
all 15164
all 15165
+ 15135 1
= 15167 4502
imp 15168 89
all 15169
imp 15170 89
+ 4507 15134
= 17 15172
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
imp 15171 15177
imp 15178 89
imp 15179 89
imp 15166 15180
imp 15181 89
imp 15182 89
imp 362 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
= 1 6598
refl 3363
law 15193
subst 15192 3363 0 12697 15194
imp 366 934
all 15196
all 15197
imp 15198 1233
imp 15199 89
imp 15200 89
imp 362 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
subst 14234 48 0 12689 14236
spec 446 5 4077
subst 15209 0 48 15210 15211
subst 15191 0 3363 15195 15212
mp 15162 15163 15213
imp 676 1481
all 15215
all 15216
* 725 545
s 15218
+ 15219 1
= 15220 4502
imp 15221 89
all 15222
imp 15223 89
+ 4507 15218
= 17 15225
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
imp 15224 15230
imp 15231 89
imp 15232 89
imp 15217 15233
imp 15234 89
imp 15235 89
imp 362 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
+ 17 9262
* 208 17
+ 127 10126
= 15247 1
+ 9262 17
* 6 127
= 1 15250
= 15250 1
* 246 17
* 4662 127
= 15254 1
spec 7676 9262 7677
+ 9938 9262
+ 10002 10126
+ 1 10126
= 15258 15259
refl 15257
law 15261
subst 15260 9938 17 14396 15262
spec 4665 17 10660
subst 15255 15257 15245 15263 15264
subst 15255 15245 15249 15256 15265
= 15250 1320
refl 15246
law 15268
subst 15267 208 246 9992 15269
subst 15252 15253 15249 15266 15270
subst 15251 15246 15249 15271 15269
subst 15248 15249 15246 15272 15256
* 382 854
+ 854 15274
= 184 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 1481
all 15280
all 15281
* 142 382
+ 382 15283
s 15284
* 15285 5
s 15286
= 829 15287
imp 15288 89
all 15289
imp 15290 89
* 1 15287
+ 15292 127
= 17 15293
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 15291 15298
imp 15299 89
imp 15300 89
imp 15282 15301
imp 15302 89
imp 15303 89
imp 362 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
+ 5 64
* 208 5
= 14390 1
+ 64 5
= 1 14408
= 14408 1
* 246 5
= 14387 1
spec 11157 64 11158
+ 348 64
+ 1 9260
= 14392 15323
refl 15322
law 15325
subst 15324 348 5 10286 15326
spec 4665 5 10660
subst 15320 15322 15313 15327 15328
subst 15320 15313 15316 15321 15329
= 14408 9262
refl 15314
law 15332
subst 15331 208 246 9992 15333
subst 15318 15319 15316 15330 15334
subst 15317 15314 15316 15335 15333
subst 15315 15316 15314 15336 15321
= 184 15274
imp 15338 89
all 15339
imp 15340 89
imp 15341 1481
all 15342
all 15343
s 15283
* 15345 5
s 15346
= 829 15347
imp 15348 89
all 15349
imp 15350 89
* 1 15347
+ 15352 127
= 17 15353
imp 15354 89
all 15355
imp 15356 89
imp 15357 89
imp 15351 15358
imp 15359 89
imp 15360 89
imp 15344 15361
imp 15362 89
imp 15363 89
imp 362 15364
imp 15365 89
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
= 2998 15287
imp 15373 89
all 15374
imp 15375 89
+ 15292 2996
= 17 15377
imp 15378 89
all 15379
imp 15380 89
imp 15381 89
imp 15376 15382
imp 15383 89
imp 15384 89
imp 15282 15385
imp 15386 89
imp 15387 89
imp 362 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15372 15396
imp 847 2711
all 15398
all 15399
imp 15400 938
imp 15401 89
imp 15402 89
imp 362 15403
imp 15404 89
imp 15405 89
all 15406
imp 15407 89
imp 15408 89
all 15409
imp 15410 89
+ 887 382
= 184 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 2711
all 15417
all 15418
+ 382 127
s 15420
+ 15421 1
+ 683 142
s 15423
* 15424 5
s 15425
= 15422 15426
imp 15427 89
all 15428
imp 15429 89
* 1 15426
+ 15431 15420
= 17 15432
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 15430 15437
imp 15438 89
imp 15439 89
imp 15419 15440
imp 15441 89
imp 15442 89
imp 362 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
imp 15411 15451
all 15452
imp 847 5660
all 15454
all 15455
imp 15456 938
imp 15457 89
imp 15458 89
imp 362 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
+ 1543 382
= 184 15468
imp 15469 89
all 15470
imp 15471 89
imp 15472 5660
all 15473
all 15474
+ 854 142
s 15476
* 15477 5
s 15478
= 2998 15479
imp 15480 89
all 15481
imp 15482 89
* 1 15479
+ 15484 2996
= 17 15485
imp 15486 89
all 15487
imp 15488 89
imp 15489 89
imp 15483 15490
imp 15491 89
imp 15492 89
imp 15475 15493
imp 15494 89
imp 15495 89
imp 362 15496
imp 15497 89
imp 15498 89
all 15499
imp 15500 89
imp 15501 89
all 15502
imp 15503 89
imp 15467 15504
all 15505
all 15506
imp 13670 15507
spec 3032 17 4077
spec 15508 5 15509
mp 3101 15510 4077
spec 15453 9262 15511
spec 15397 64 15512
mp 3071 15513 4077
subst 15312 15313 15314 15337 15514
subst 15244 15245 15246 15273 15515
intro 15516
gen 15517
mp 15124 15214 15518
intro 15519
gen 15520
gen 15521
mp 3075 15086 15522
intro 15523
imp 957 1481
all 15525
all 15526
imp 15527 977
imp 15528 89
imp 15529 89
imp 362 15530
imp 15531 89
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
all 15536
imp 15537 89
imp 8030 1481
all 15539
all 15540
= 2998 8037
imp 15542 89
all 15543
imp 15544 89
+ 8042 2996
= 17 15546
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 15545 15551
imp 15552 89
imp 15553 89
imp 15541 15554
imp 15555 89
imp 15556 89
imp 362 15557
imp 15558 89
imp 15559 89
all 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 15538 15565
all 15566
imp 3029 15567
all 15568
imp 8071 934
all 15570
all 15571
= 2567 8078
imp 15573 89
all 15574
imp 15575 89
+ 8083 2565
= 17 15577
imp 15578 89
all 15579
imp 15580 89
imp 15581 89
imp 15576 15582
imp 15583 89
imp 15584 89
imp 15572 15585
imp 15586 89
imp 15587 89
imp 362 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15209 15596
all 15597
ind 3029
imp 8111 1481
all 15600
all 15601
= 2998 8118
imp 15603 89
all 15604
imp 15605 89
+ 8123 2996
= 17 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 15606 15612
imp 15613 89
imp 15614 89
imp 15602 15615
imp 15616 89
imp 15617 89
imp 362 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 89
all 15624
imp 15625 89
imp 15198 435
imp 15627 89
imp 15628 89
imp 362 15629
imp 15630 89
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 366 1481
all 15638
all 15639
imp 15640 435
imp 15641 89
imp 15642 89
imp 362 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15640 1233
imp 15652 89
imp 15653 89
imp 362 15654
imp 15655 89
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
imp 15661 89
imp 15662 4746
imp 15651 15663
imp 366 2711
all 15665
all 15666
imp 15667 5162
imp 15668 89
imp 15669 89
imp 362 15670
imp 15671 89
imp 15672 89
all 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15667 1233
imp 15679 89
imp 15680 89
imp 362 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15686 89
all 15687
imp 15688 89
imp 15689 119
imp 15678 15690
all 15691
spec 13729 0 13730
spec 15692 0 15693
spec 15664 1 15694
spec 446 17 4077
mp 15637 15695 15696
mp 15209 15697 4077
+ 8076 1
= 15699 4502
imp 15700 89
all 15701
imp 15702 89
+ 4507 8075
= 17 15704
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
imp 15703 15709
imp 15710 89
imp 15711 89
imp 15217 15712
imp 15713 89
imp 15714 89
imp 362 15715
imp 15716 89
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
all 15721
imp 15722 89
subst 13670 5 9971 13166 4077
subst 15723 17 7682 8197 15724
subst 15626 0 1 15698 15725
intro 15726
gen 15727
mp 15598 15599 15728
imp 2725 89
all 15730
imp 15467 89
all 15732
imp 15733 89
spec 1028 127 4077
spec 15734 5 15735
imp 8230 2711
all 15737
all 15738
+ 3000 1
= 15740 8238
imp 15741 89
all 15742
imp 15743 89
+ 8243 2999
= 17 15745
imp 15746 89
all 15747
imp 15748 89
imp 15749 89
imp 15744 15750
imp 15751 89
imp 15752 89
imp 15739 15753
imp 15754 89
imp 15755 89
imp 362 15756
imp 15757 89
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
imp 8473 2711
all 15765
all 15766
= 15422 8483
imp 15768 89
all 15769
imp 15770 89
+ 8488 15420
= 17 15772
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 15771 15777
imp 15778 89
imp 15779 89
imp 15767 15780
imp 15781 89
imp 15782 89
imp 362 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
all 15789
imp 15790 89
imp 386 1462
all 15792
imp 15793 89
imp 8268 5660
all 15795
all 15796
+ 683 127
s 15798
+ 15799 1
= 15800 8274
imp 15801 89
all 15802
imp 15803 89
+ 8279 15798
= 17 15805
imp 15806 89
all 15807
imp 15808 89
imp 15809 89
imp 15804 15810
imp 15811 89
imp 15812 89
imp 15797 15813
imp 15814 89
imp 15815 89
imp 362 15816
imp 15817 89
imp 15818 89
all 15819
imp 15820 89
imp 15821 89
all 15822
imp 15823 89
imp 15793 209
imp 15794 119
imp 15826 89
imp 15825 15827
imp 2099 2711
all 15829
all 15830
imp 15831 5118
imp 15832 89
imp 15833 89
imp 362 15834
imp 15835 89
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
imp 1468 5660
all 15843
all 15844
imp 15845 1500
imp 15846 89
imp 15847 89
imp 362 15848
imp 15849 89
imp 15850 89
all 15851
imp 15852 89
imp 15853 89
all 15854
imp 15855 89
imp 2760 5660
all 15857
all 15858
imp 15859 2884
imp 15860 89
imp 15861 89
imp 362 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
all 15868
imp 15869 89
imp 2022 6262
all 15871
imp 15872 2131
imp 15872 89
imp 15874 2133
imp 15875 89
imp 15873 15876
imp 15877 89
imp 15870 15878
imp 15856 15879
imp 1542 5689
all 15881
all 15882
imp 15883 1902
imp 15884 89
imp 15885 89
imp 362 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 5345 5689
all 15895
all 15896
imp 15897 5365
imp 15898 89
imp 15899 89
imp 362 15900
imp 15901 89
imp 15902 89
all 15903
imp 15904 89
imp 15905 89
all 15906
imp 15907 89
imp 925 6265
all 15909
imp 15910 2131
imp 15910 89
imp 15912 2133
imp 15913 89
imp 15911 15914
imp 15915 89
imp 15908 15916
imp 15894 15917
all 15918
imp 1273 1796
all 15920
all 15921
imp 15922 1430
imp 15923 89
imp 15924 89
imp 362 15925
imp 15926 89
imp 15927 89
all 15928
imp 15929 89
imp 15930 89
all 15931
imp 15932 89
imp 2099 1796
all 15934
all 15935
imp 15936 2119
imp 15937 89
imp 15938 89
imp 362 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
all 15945
imp 15946 89
imp 1472 1462
all 15948
imp 15949 2131
imp 15949 89
imp 15951 2133
imp 15952 89
imp 15950 15953
imp 15954 89
imp 15947 15955
imp 15933 15956
all 15957
all 15958
spec 2142 142 4077
spec 15959 17 15960
spec 15919 1 15961
spec 15880 5 15962
mp 2725 15963 4077
mp 15842 15964 4077
mp 15826 4077 4077
intro 15966
intro 15967
mp 15828 15965 15968
intro 15969
dne 15970
mp 15794 15971 4077
subst 321 5 1 15972 6994
imp 676 5660
all 15974
all 15975
+ 15424 1
= 15977 4502
imp 15978 89
all 15979
imp 15980 89
+ 4507 15423
= 17 15982
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 15981 15987
imp 15988 89
imp 15989 89
imp 15976 15990
imp 15991 89
imp 15992 89
imp 362 15993
imp 15994 89
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
all 15999
imp 16000 89
imp 8549 5660
all 16002
all 16003
= 829 8558
imp 16005 89
all 16006
imp 16007 89
+ 8563 127
= 17 16009
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 16008 16014
imp 16015 89
imp 16016 89
imp 16004 16017
imp 16018 89
imp 16019 89
imp 362 16020
imp 16021 89
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
refl 128
law 16029
= 59 2999
imp 16031 89
all 16032
imp 16033 89
imp 16034 391
imp 386 16035
all 16036
imp 16037 89
imp 8513 5660
all 16039
all 16040
imp 16041 8533
imp 16042 89
imp 16043 89
imp 362 16044
imp 16045 89
imp 16046 89
all 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
= 59 8480
imp 16053 89
all 16054
imp 16055 89
imp 16056 391
imp 2022 16057
all 16058
imp 16059 89
imp 16060 16028
imp 16052 16061
imp 957 5689
all 16063
all 16064
imp 16065 977
imp 16066 89
imp 16067 89
imp 362 16068
imp 16069 89
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
imp 929 16076
imp 5703 16077
all 16078
spec 992 142 4077
spec 16079 148 16080
spec 16062 128 16081
mp 15791 16082 4077
imp 16037 15793
imp 15793 16037
imp 16085 89
imp 16084 16086
+ 683 17
= 59 16088
imp 16089 89
all 16090
imp 16091 89
imp 16092 391
imp 2022 16093
all 16094
imp 2022 1992
all 16096
imp 16095 16097
imp 16097 16095
imp 16099 89
imp 16098 16100
imp 16101 89
spec 2958 142 4077
spec 16102 17 16103
mp 16084 4077 4077
intro 16105
intro 16106
mp 16087 16104 16107
intro 16108
dne 16109
mp 16037 16110 4077
mp 15793 4077 16111
intro 16112
mp 16038 16083 16113
subst 16028 128 128 16030 16114
subst 16001 8374 8375 8468 16115
subst 15824 1 5 15973 16116
mp 15764 4077 16117
intro 16118
mp 15825 4077 4077
intro 16120
intro 16121
mp 15828 15965 16122
intro 16123
dne 16124
mp 15793 16125 4077
subst 321 5 208 16126 6994
+ 683 725
s 16128
+ 16129 1
= 16130 4502
imp 16131 89
all 16132
imp 16133 89
+ 4507 16128
= 17 16135
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 16134 16140
imp 16141 89
imp 16142 89
imp 15976 16143
imp 16144 89
imp 16145 89
imp 362 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 89
all 16152
imp 16153 89
s 128
+ 127 208
s 8435
= 16157 1
+ 51 7675
+ 142 6
= 1 16160
= 16160 1
+ 142 4662
= 16163 1
+ 51 8435
= 16165 246
spec 10300 1 10301
refl 8415
law 16168
subst 16166 128 7675 16167 16169
+ 142 246
+ 51 143
= 16171 16172
+ 545 8
+ 5 7634
= 16174 16175
all 16176
spec 34 127 4077
spec 16177 51 16178
spec 16173 1 16179
subst 16164 8415 16159 16170 16180
= 16160 143
refl 16156
law 16183
subst 16182 208 246 9992 16184
subst 16162 8414 16159 16181 16185
subst 16161 16156 16159 16186 16184
+ 7675 51
+ 12748 51
= 16189 1
+ 1 7630
+ 5 246
= 16192 8823
spec 34 1 4077
spec 33 51 16194
spec 16193 127 16195
+ 1 7679
+ 5 8424
= 16198 8
refl 16197
law 16200
subst 16199 7679 7630 10302 16201
+ 12748 1
= 16203 8418
spec 23 1 4077
spec 22 127 16205
spec 16204 51 16206
subst 16190 16197 16191 16202 16207
subst 16190 16191 16159 16196 16208
s 7675
= 1 16189
+ 7675 0
s 16212
+ 12748 0
s 16214
= 16215 208
add0 7675
law 16217
refl 16213
law 16219
subst 16216 16212 7675 16218 16220
addS 7675 0
law 16222
subst 16190 16213 16210 16221 16223
refl 16188
law 16225
subst 16211 16188 16210 16224 16226
= 16157 208
refl 16155
law 16229
subst 16228 128 7675 16167 16230
subst 16158 16210 16188 16227 16231
subst 16158 16188 16159 16209 16232
subst 16158 16159 16156 16187 16233
= 995 8558
imp 16235 89
all 16236
imp 16237 89
+ 8563 258
= 17 16239
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
imp 16238 16244
imp 16245 89
imp 16246 89
imp 16004 16247
imp 16248 89
imp 16249 89
imp 362 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 16255 89
all 16256
imp 16257 89
imp 16059 16258
imp 16052 16259
imp 16065 1008
imp 16261 89
imp 16262 89
imp 362 16263
imp 16264 89
imp 16265 89
all 16266
imp 16267 89
imp 16268 89
all 16269
imp 16270 89
imp 927 16271
imp 5703 16272
all 16273
spec 1023 142 4077
spec 16274 148 16275
spec 16260 128 16276
mp 15791 16277 4077
mp 16085 4077 4077
intro 16279
intro 16280
mp 16087 16104 16281
intro 16282
dne 16283
mp 15793 16284 4077
mp 16037 16278 16285
subst 16028 16155 16156 16234 16286
subst 16154 8374 8375 8468 16287
subst 15824 208 5 16127 16288
mp 15764 4077 16289
intro 16290
mp 15794 16119 16291
intro 16292
dne 16293
intro 16294
imp 15845 1929
imp 16296 89
imp 16297 89
imp 362 16298
imp 16299 89
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
= 15800 8519
imp 16307 89
all 16308
imp 16309 89
+ 8524 15798
= 17 16311
imp 16312 89
all 16313
imp 16314 89
imp 16315 89
imp 16310 16316
imp 16317 89
imp 16318 89
imp 16041 16319
imp 16320 89
imp 16321 89
imp 362 16322
imp 16323 89
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
imp 16306 16330
spec 16331 1 4077
mp 2725 16332 4077
mp 15791 16295 16333
mp 15764 4077 16334
intro 16335
gen 16336
mp 15731 15736 16337
intro 16338
dne 16339
intro 16340
gen 16341
intro 16342
gen 16343
mp 15569 15729 16344
intro 16345
gen 16346
gen 16347
mp 3033 15524 16348
intro 16349
= 59 2565
imp 16351 89
all 16352
imp 16353 89
imp 16354 391
imp 662 16355
spec 16356 1 4077
mp 390 16357 4077
= 70 8435
imp 16359 89
all 16360
imp 16361 89
imp 1998 16362
imp 11502 16363
spec 2943 1 4077
spec 2942 17 16365
spec 16364 5 16366
mp 390 16367 4077
mp 485 16368 4077
mp 2949 16358 16369
intro 16370
intro 16371
gen 16372
intro 16373
mp 2953 4077 16374
spec 950 1 4077
mp 390 16376 4077
imp 16362 1998
imp 11502 16378
spec 2209 1 4077
spec 2208 17 16380
spec 16379 5 16381
mp 390 16382 4077
mp 2949 16383 4077
mp 485 16377 16384
intro 16385
intro 16386
gen 16387
intro 16388
mp 2954 16375 16389
intro 16390
gen 16391
gen 16392
mp 2959 16350 16393
intro 16394
= 1180 2945
imp 16396 89
all 16397
imp 16398 89
= 1180 17
imp 16400 89
all 16401
= 1147 2565
imp 16403 89
all 16404
imp 16405 89
* 142 8
= 16407 2945
spec 16404 8 4077
* 545 18
= 16410 1
+ 1178 1180
+ 9408 1145
= 16413 1
= 1146 143
refl 1190
law 16416
subst 16415 1180 17 4077 16417
+ 1 1145
= 16413 16419
refl 16412
law 16421
subst 16420 1178 127 4077 16422
subst 16414 1190 2945 16418 16423
* 545 25
+ 9408 1147
= 16425 16426
spec 7666 5 7667
spec 16427 1 16428
subst 16411 16412 2945 16424 16429
mp 16408 16409 16430
intro 16431
mp 16406 4077 16432
intro 16433
gen 16434
mp 16402 4077 16435
intro 16436
dne 16437
mp 16399 4077 16438
intro 16439
gen 16440
mp 458 4077 16441
intro 16442
dne 16443
intro 16444
intro 16445
gen 16446
gen 16447
gen 16448
mp 2944 16395 16449
intro 16450
imp 7520 2529
all 16452
all 16453
imp 16454 7541
imp 16455 89
imp 16456 89
imp 362 16457
imp 16458 89
imp 16459 89
all 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 7520 1481
all 16466
all 16467
= 2567 7527
imp 16469 89
all 16470
imp 16471 89
+ 7532 2565
= 17 16473
imp 16474 89
all 16475
imp 16476 89
imp 16477 89
imp 16472 16478
imp 16479 89
imp 16480 89
imp 16468 16481
imp 16482 89
imp 16483 89
imp 362 16484
imp 16485 89
imp 16486 89
all 16487
imp 16488 89
imp 16489 89
all 16490
imp 16491 89
imp 2130 16492
imp 16465 16493
all 16494
all 16495
imp 2595 16496
all 16497
imp 7407 3120
all 16499
all 16500
= 726 7414
imp 16502 89
all 16503
imp 16504 89
+ 7419 142
= 17 16506
imp 16507 89
all 16508
imp 16509 89
imp 16510 89
imp 16505 16511
imp 16512 89
imp 16513 89
imp 16501 16514
imp 16515 89
imp 16516 89
imp 362 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 7407 934
all 16526
all 16527
= 2567 7414
imp 16529 89
all 16530
imp 16531 89
+ 7419 2565
= 17 16533
imp 16534 89
all 16535
imp 16536 89
imp 16537 89
imp 16532 16538
imp 16539 89
imp 16540 89
imp 16528 16541
imp 16542 89
imp 16543 89
imp 362 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
all 16550
imp 16551 89
imp 15209 16552
imp 16525 16553
all 16554
all 16555
ind 2595
imp 1273 2529
all 16558
all 16559
imp 16560 1430
imp 16561 89
imp 16562 89
imp 362 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
= 2567 1294
imp 16572 89
all 16573
imp 16574 89
+ 1299 2565
= 17 16576
imp 16577 89
all 16578
imp 16579 89
imp 16580 89
imp 16575 16581
imp 16582 89
imp 16583 89
imp 2051 16584
imp 16585 89
imp 16586 89
imp 362 16587
imp 16588 89
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
imp 15662 16595
imp 16571 16596
all 16597
all 16598
= 1 7469
refl 12101
law 16601
subst 16600 12101 0 12109 16602
= 1 18
= 13 5
imp 366 3120
all 16606
all 16607
imp 16608 5162
imp 16609 89
imp 16610 89
imp 362 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 366 2529
all 16620
all 16621
imp 16622 1233
imp 16623 89
imp 16624 89
imp 362 16625
imp 16626 89
imp 16627 89
all 16628
imp 16629 89
imp 16630 89
all 16631
imp 16632 89
imp 16633 206
spec 2047 529 4077
spec 16634 5 16635
mp 16619 16636 4077
subst 321 5 0 16637 6994
spec 3 1 4077
subst 16605 0 5 16638 16639
subst 16604 8 1 16640 13168
subst 15662 1 8 16641 4077
intro 16642
intro 16643
gen 16644
gen 16645
subst 16599 0 12101 16603 16646
mp 16556 16557 16647
= 127 208
imp 16649 89
all 16650
spec 213 17 4077
mp 301 9273 14144
mp 4844 16653 9286
intro 16654
mp 2392 16652 16655
imp 7557 2684
all 16657
all 16658
= 726 7563
imp 16660 89
all 16661
imp 16662 89
+ 7568 142
= 17 16664
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
imp 16663 16669
imp 16670 89
imp 16671 89
imp 16659 16672
imp 16673 89
imp 16674 89
imp 362 16675
imp 16676 89
imp 16677 89
all 16678
imp 16679 89
imp 16680 89
all 16681
imp 16682 89
imp 7557 2711
all 16684
all 16685
= 2567 7563
imp 16687 89
all 16688
imp 16689 89
+ 7568 2565
= 17 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
imp 16690 16696
imp 16697 89
imp 16698 89
imp 16686 16699
imp 16700 89
imp 16701 89
imp 362 16702
imp 16703 89
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
all 16708
imp 16709 89
imp 2895 16710
imp 16683 16711
all 16712
all 16713
imp 1273 14486
all 16715
all 16716
imp 16717 1430
imp 16718 89
imp 16719 89
imp 362 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 5345 5660
all 16729
all 16730
imp 16731 5365
imp 16732 89
imp 16733 89
imp 362 16734
imp 16735 89
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
imp 13703 16584
imp 16743 89
imp 16744 89
imp 362 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 16742 16753
imp 16728 16754
all 16755
all 16756
+ 163 208
* 127 6
+ 9262 6
= 16760 11178
refl 127
law 16762
subst 3080 127 208 4077 16763
+ 14408 6
= 16765 1
+ 1 15316
+ 51 16767
* 208 6
* 6 183
= 1 16770
= 16770 1
* 246 4662
* 4662 7628
= 16774 1
+ 1 64
+ 4662 16776
+ 5 9260
+ 7628 16778
= 16779 1
+ 5 16776
+ 51 16781
+ 17 16778
+ 51 16783
= 16784 246
= 16783 1
+ 1 15313
+ 5 14390
= 16788 8
refl 16787
law 16790
subst 16789 15313 15316 15321 16791
spec 11106 1 11107
spec 32 64 16793
subst 16786 16787 16767 16792 16794
refl 16782
law 16796
subst 16785 16781 16767 16795 16797
spec 11114 16776 11115
subst 16780 16782 16768 16798 16799
* 1 4662
+ 10610 16801
* 5 7628
+ 11119 16803
= 16804 1
+ 4662 16801
+ 7628 16803
= 16807 11113
= 16803 1
+ 52 64
+ 10619 9260
= 16811 15323
refl 16810
law 16813
subst 16812 52 1 10623 16814
spec 10629 5 10631
subst 16809 16810 16776 16815 16816
refl 16806
law 16818
subst 16808 16801 16776 16817 16819
+ 1 16803
= 16804 16821
refl 16802
law 16823
subst 16822 10610 4662 11140 16824
subst 16805 16806 16777 16820 16825
spec 4665 4662 10660
subst 16775 16802 16777 16826 16827
subst 16775 16777 16768 16800 16828
* 246 6
* 4662 183
= 16831 4663
refl 16830
law 16833
subst 16832 6 4662 11174 16834
= 16770 11178
refl 16769
law 16837
subst 16836 208 246 9992 16838
subst 16772 16830 16773 16835 16839
subst 16772 16773 16768 16829 16840
subst 16771 16769 16768 16841 16838
+ 15316 246
+ 14367 4662
= 16844 1
+ 51 13
+ 64 16846
+ 51 12824
+ 9260 16848
= 16849 1
+ 64 13
+ 51 16851
+ 9260 12824
+ 51 16853
= 16854 246
+ 9260 8
+ 9260 1
+ 5 16857
= 16856 16858
+ 1348 8
+ 5 14369
= 16860 16861
all 16862
spec 34 64 4077
spec 16863 1 16864
spec 16859 5 16865
refl 16852
law 16867
subst 16855 16851 16767 16866 16868
+ 9260 246
+ 51 16857
= 16870 16871
spec 16863 51 16864
spec 16872 13 16873
subst 16850 16852 16768 16869 16874
+ 64 16192
+ 17 4662
+ 9260 16877
= 16878 16857
= 16877 1
+ 51 18
= 16881 246
spec 11157 1 11158
refl 8823
law 16884
subst 16882 8 13 16883 16885
spec 11102 1 11108
subst 16880 8823 16846 16886 16887
refl 16876
law 16889
subst 16879 16192 16846 16888 16890
+ 14367 1
+ 9260 25
= 16892 16893
+ 1348 5
+ 16895 1
= 16896 16860
all 16897
spec 23 64 4077
spec 16898 5 16899
spec 16894 246 16900
subst 16845 16876 16847 16891 16901
subst 16845 16847 16768 16875 16902
+ 15316 208
+ 14367 6
= 16905 16892
refl 16904
law 16907
subst 16906 208 246 9992 16908
+ 1 6
= 16765 16910
+ 15314 208
refl 16912
law 16913
subst 16911 15314 15316 15335 16914
subst 16766 16904 16843 16909 16915
subst 16766 16843 16768 16903 16916
subst 16766 16768 16769 16842 16917
subst 16761 208 127 16764 16918
+ 7788 1564
= 184 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 14486
all 16925
all 16926
+ 2511 727
s 16928
* 16929 5
s 16930
= 726 16931
imp 16932 89
all 16933
imp 16934 89
* 1 16931
+ 16936 142
= 17 16937
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
imp 16935 16942
imp 16943 89
imp 16944 89
imp 16927 16945
imp 16946 89
imp 16947 89
imp 362 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
all 16954
imp 16955 89
imp 16924 5660
all 16957
all 16958
= 2567 16931
imp 16960 89
all 16961
imp 16962 89
+ 16936 2565
= 17 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16963 16969
imp 16970 89
imp 16971 89
imp 16959 16972
imp 16973 89
imp 16974 89
imp 362 16975
imp 16976 89
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
all 16981
imp 16982 89
imp 16742 16983
imp 16956 16984
all 16985
all 16986
imp 2297 16987
imp 7858 2684
all 16989
all 16990
= 726 7864
imp 16992 89
all 16993
imp 16994 89
+ 7869 142
= 17 16996
imp 16997 89
all 16998
imp 16999 89
imp 17000 89
imp 16995 17001
imp 17002 89
imp 17003 89
imp 16991 17004
imp 17005 89
imp 17006 89
imp 362 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 2728 1929
imp 17016 89
imp 17017 89
imp 362 17018
imp 17019 89
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
all 17024
imp 17025 89
imp 7858 2711
all 17027
all 17028
= 2567 7864
imp 17030 89
all 17031
imp 17032 89
+ 7869 2565
= 17 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
imp 17033 17039
imp 17040 89
imp 17041 89
imp 17029 17042
imp 17043 89
imp 17044 89
imp 362 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
imp 17050 89
all 17051
imp 17052 89
imp 17026 17053
imp 17015 17054
all 17055
all 17056
* 1778 854
+ 17058 1564
= 184 17059
imp 17060 89
all 17061
imp 17062 89
* 1783 1778
= 59 17064
imp 17065 89
all 17066
imp 17067 89
imp 17068 392
all 17069
imp 17070 412
imp 17070 89
imp 17072 426
imp 17073 89
imp 17071 17074
imp 17075 89
imp 381 17076
imp 17063 17077
all 17078
all 17079
* 1543 382
+ 17081 727
s 17082
* 17083 5
s 17084
= 726 17085
imp 17086 89
all 17087
imp 17088 89
* 1 17085
+ 17090 142
= 17 17091
imp 17092 89
all 17093
imp 17094 89
imp 17095 89
imp 17089 17096
imp 17097 89
imp 17098 89
imp 17080 17099
imp 17100 89
imp 17101 89
imp 362 17102
imp 17103 89
imp 17104 89
all 17105
imp 17106 89
imp 17107 89
all 17108
imp 17109 89
imp 2760 5689
all 17111
all 17112
imp 17113 2884
imp 17114 89
imp 17115 89
imp 362 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17063 5689
all 17125
all 17126
= 2567 17085
imp 17128 89
all 17129
imp 17130 89
+ 17090 2565
= 17 17132
imp 17133 89
all 17134
imp 17135 89
imp 17136 89
imp 17131 17137
imp 17138 89
imp 17139 89
imp 17127 17140
imp 17141 89
imp 17142 89
imp 362 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17124 17151
imp 17110 17152
all 17153
all 17154
imp 4909 17155
all 17156
imp 14909 17157
imp 14418 17158
imp 4133 17159
= 1364 17
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
+ 14534 1564
= 184 17166
imp 17167 89
all 17168
imp 17169 89
* 6039 1543
= 59 17171
imp 17172 89
all 17173
imp 17174 89
imp 17175 392
all 17176
imp 17177 412
imp 17177 89
imp 17179 426
imp 17180 89
imp 17178 17181
imp 17182 89
imp 381 17183
imp 17170 17184
all 17185
all 17186
* 1702 382
+ 17188 727
s 17189
* 17190 5
s 17191
= 726 17192
imp 17193 89
all 17194
imp 17195 89
* 1 17192
+ 17197 142
= 17 17198
imp 17199 89
all 17200
imp 17201 89
imp 17202 89
imp 17196 17203
imp 17204 89
imp 17205 89
imp 17187 17206
imp 17207 89
imp 17208 89
imp 362 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17170 2711
all 17218
all 17219
= 2567 17192
imp 17221 89
all 17222
imp 17223 89
+ 17197 2565
= 17 17225
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
imp 17224 17230
imp 17231 89
imp 17232 89
imp 17220 17233
imp 17234 89
imp 17235 89
imp 362 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 2895 17244
imp 17217 17245
all 17246
all 17247
imp 4932 17248
all 17249
imp 14982 17250
imp 17165 17251
imp 13962 17252
all 17253
spec 2933 127 4077
spec 17254 17 17255
spec 17160 5 17256
mp 3086 17257 4077
mp 3087 17258 4077
mp 17057 17259 4077
spec 16988 1 17260
spec 9960 127 9961
mp 3162 17262 16764
mp 2256 17261 17263
subst 16757 16758 16759 16919 17264
mp 16714 4077 17265
intro 17266
gen 17267
mp 16651 16656 17268
intro 17269
dne 17270
intro 17271
gen 17272
mp 16498 16648 17273
intro 17274
intro 17275
gen 17276
gen 17277
mp 2939 16451 17278
intro 17279
= 396 142
imp 17281 89
all 17282
imp 17283 89
+ 2833 5349
= 184 17285
imp 17286 89
all 17287
imp 17288 89
imp 17289 2684
all 17290
all 17291
+ 2842 2103
s 17293
* 17294 5
s 17295
= 726 17296
imp 17297 89
all 17298
imp 17299 89
* 1 17296
+ 17301 142
= 17 17302
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 17300 17307
imp 17308 89
imp 17309 89
imp 17292 17310
imp 17311 89
imp 17312 89
imp 362 17313
imp 17314 89
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 17289 2711
all 17322
all 17323
= 2567 17296
imp 17325 89
all 17326
imp 17327 89
+ 17301 2565
= 17 17329
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 17328 17334
imp 17335 89
imp 17336 89
imp 17324 17337
imp 17338 89
imp 17339 89
imp 362 17340
imp 17341 89
imp 17342 89
all 17343
imp 17344 89
imp 17345 89
all 17346
imp 17347 89
imp 2895 17348
imp 17321 17349
all 17350
all 17351
imp 17284 17352
imp 2927 17353
all 17354
+ 2511 51
= 184 17356
imp 17357 89
all 17358
imp 17359 89
imp 17360 2529
all 17361
all 17362
+ 2533 51
s 17364
* 17365 5
s 17366
= 726 17367
imp 17368 89
all 17369
imp 17370 89
* 1 17367
+ 17372 142
= 17 17373
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
imp 17371 17378
imp 17379 89
imp 17380 89
imp 17363 17381
imp 17382 89
imp 17383 89
imp 362 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17360 1481
all 17393
all 17394
= 2567 17367
imp 17396 89
all 17397
imp 17398 89
+ 17372 2565
= 17 17400
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
imp 17399 17405
imp 17406 89
imp 17407 89
imp 17395 17408
imp 17409 89
imp 17410 89
imp 362 17411
imp 17412 89
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
imp 2130 17419
imp 17392 17420
all 17421
all 17422
imp 301 17423
ind 2927
imp 1273 2684
all 17426
all 17427
imp 17428 1430
imp 17429 89
imp 17430 89
imp 362 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
all 17437
imp 17438 89
imp 2714 16584
imp 17440 89
imp 17441 89
imp 362 17442
imp 17443 89
imp 17444 89
all 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 2895 17450
imp 17439 17451
all 17452
all 17453
+ 70 51
= 10092 1
+ 51 9262
= 1 10118
= 10118 1
+ 9262 51
+ 10126 1
= 17461 15259
spec 15 9262 4077
spec 17462 51 17463
= 10118 6948
= 302 1320
spec 66 17 4077
spec 17466 1 17467
refl 17455
law 17469
subst 17465 70 9262 17468 17470
subst 17459 17460 17457 17464 17471
subst 17458 17455 17457 17472 17470
s 9262
= 1 10130
= 10130 1
+ 9262 0
s 17477
= 10148 208
add0 9262
law 17480
refl 17478
law 17482
subst 17479 17477 9262 17481 17483
addS 9262 0
law 17485
subst 17476 17478 17474 17484 17486
refl 17460
law 17488
subst 17475 17460 17474 17487 17489
= 10092 208
refl 579
law 17492
subst 17491 70 9262 17468 17493
subst 17456 17474 17460 17490 17494
subst 17456 17460 17457 17464 17495
subst 17456 17457 17455 17473 17496
imp 13973 2684
all 17498
all 17499
= 726 13994
imp 17501 89
all 17502
imp 17503 89
+ 13999 142
= 17 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17504 17510
imp 17511 89
imp 17512 89
imp 17500 17513
imp 17514 89
imp 17515 89
imp 362 17516
imp 17517 89
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 13973 2711
all 17525
all 17526
= 2567 13994
imp 17528 89
all 17529
imp 17530 89
+ 13999 2565
= 17 17532
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 17531 17537
imp 17538 89
imp 17539 89
imp 17527 17540
imp 17541 89
imp 17542 89
imp 362 17543
imp 17544 89
imp 17545 89
all 17546
imp 17547 89
imp 17548 89
all 17549
imp 17550 89
imp 2725 17551
imp 17524 17552
all 17553
all 17554
s 13969
= 184 17556
imp 17557 89
all 17558
imp 17559 89
imp 17560 2684
all 17561
all 17562
s 13992
* 17564 5
s 17565
= 726 17566
imp 17567 89
all 17568
imp 17569 89
* 1 17566
+ 17571 142
= 17 17572
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 17570 17577
imp 17578 89
imp 17579 89
imp 17563 17580
imp 17581 89
imp 17582 89
imp 362 17583
imp 17584 89
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
all 17589
imp 17590 89
imp 15831 2119
imp 17592 89
imp 17593 89
imp 362 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 17560 2711
all 17603
all 17604
= 2567 17566
imp 17606 89
all 17607
imp 17608 89
+ 17571 2565
= 17 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17609 17615
imp 17616 89
imp 17617 89
imp 17605 17618
imp 17619 89
imp 17620 89
imp 362 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
all 17627
imp 17628 89
imp 17602 17629
imp 17591 17630
all 17631
all 17632
imp 17555 17633
imp 3087 17634
imp 3086 17635
= 1147 17
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
* 1778 887
= 59 17642
imp 17643 89
all 17644
imp 17645 89
imp 17646 392
all 17647
imp 17648 412
imp 17648 89
imp 17650 426
imp 17651 89
imp 17649 17652
imp 17653 89
imp 381 17654
imp 14846 17655
all 17656
all 17657
imp 17658 14867
imp 17659 89
imp 17660 89
imp 362 17661
imp 17662 89
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
all 17667
imp 17668 89
imp 14846 1481
all 17670
all 17671
imp 17672 14894
imp 17673 89
imp 17674 89
imp 362 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
all 17681
imp 17682 89
imp 2062 17683
imp 17669 17684
all 17685
all 17686
s 14842
= 184 17688
imp 17689 89
all 17690
imp 17691 89
imp 17692 17655
all 17693
all 17694
s 14851
* 17696 5
s 17697
= 726 17698
imp 17699 89
all 17700
imp 17701 89
* 1 17698
+ 17703 142
= 17 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 17702 17709
imp 17710 89
imp 17711 89
imp 17695 17712
imp 17713 89
imp 17714 89
imp 362 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
all 17721
imp 17722 89
imp 17692 1481
all 17724
all 17725
= 2567 17698
imp 17727 89
all 17728
imp 17729 89
+ 17703 2565
= 17 17731
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 17730 17736
imp 17737 89
imp 17738 89
imp 17726 17739
imp 17740 89
imp 17741 89
imp 362 17742
imp 17743 89
imp 17744 89
all 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 2130 17750
imp 17723 17751
all 17752
all 17753
imp 17687 17754
imp 17641 17755
imp 4133 17756
all 17757
spec 2667 17 4077
spec 17758 5 17759
spec 17636 1 17760
mp 2509 17761 4077
mp 2510 17762 4077
mp 2595 17763 4077
subst 17454 579 17455 17497 17764
intro 17765
mp 17424 17425 17766
s 16758
s 208
+ 163 17769
+ 161 6
s 17771
= 17772 1
+ 51 15259
+ 51 17774
+ 161 395
= 1 17776
= 17776 1
+ 10126 8820
+ 51 4662
+ 1346 17780
= 17781 1
+ 10126 246
+ 51 17783
+ 1346 4662
+ 51 17785
= 17786 246
= 17785 1
+ 51 17461
+ 1346 5
+ 51 17790
= 17791 246
spec 10133 1 10134
refl 17789
law 17794
subst 17792 17461 15259 17793 17795
+ 1346 246
+ 51 10131
= 17797 17798
+ 1109 8
+ 1109 1
+ 5 17801
= 17800 17802
all 17803
spec 34 10126 4077
spec 17804 51 17805
spec 17799 1 17806
subst 17788 17789 17774 17796 17807
refl 17784
law 17809
subst 17787 17783 17774 17808 17810
spec 17799 246 17806
subst 17782 17784 17775 17811 17812
+ 10126 17769
+ 1346 395
= 17815 10131
= 395 1
+ 246 51
+ 4662 51
= 17819 1
+ 51 6948
+ 51 9967
= 17822 246
refl 17821
law 17824
subst 17823 6948 246 9966 17825
spec 8824 51 10606
subst 17820 17821 8820 17826 17827
s 246
= 1 17819
+ 246 0
s 17831
+ 4662 0
s 17833
= 17834 208
add0 246
law 17836
refl 17832
law 17838
subst 17835 17831 246 17837 17839
addS 246 0
law 17841
subst 17820 17832 17829 17840 17842
refl 17818
law 17844
subst 17830 17818 17829 17843 17845
= 395 208
refl 17769
law 17848
subst 17847 208 246 9992 17849
subst 17817 17829 17818 17846 17850
subst 17817 17818 8820 17828 17851
refl 17814
law 17853
subst 17816 17769 8820 17852 17854
+ 1 395
= 17776 17856
refl 17770
law 17858
subst 17857 163 10126 10137 17859
subst 17778 17814 17779 17855 17860
subst 17778 17779 17775 17813 17861
subst 17777 17770 17775 17862 17859
+ 17774 51
+ 5 1346
+ 51 17865
+ 17866 51
= 17867 1
+ 15259 51
+ 51 17869
+ 17865 51
+ 51 17871
= 17872 246
= 17871 1
+ 1 10127
spec 16193 10126 16195
+ 1 10130
+ 5 10144
= 17878 8
refl 17877
law 17880
subst 17879 10130 10127 10135 17881
+ 17865 1
+ 5 10131
= 17883 17884
spec 22 10126 16205
spec 17885 51 17886
subst 17874 17877 17875 17882 17887
subst 17874 17875 17774 17876 17888
refl 17870
law 17890
subst 17873 17869 17774 17889 17891
+ 17866 1
+ 51 17883
= 17893 17894
spec 8825 15259 8826
spec 17895 51 17896
subst 17868 17870 17775 17892 17897
s 17774
= 1 17867
+ 17774 0
s 17901
+ 17866 0
s 17903
= 17904 208
add0 17774
law 17906
refl 17902
law 17908
subst 17905 17901 17774 17907 17909
addS 17774 0
law 17911
subst 17868 17902 17899 17910 17912
refl 17864
law 17914
subst 17900 17864 17899 17913 17915
= 17772 208
= 17771 1
+ 10126 208
+ 1346 6
= 17920 10131
refl 17919
law 17922
subst 17921 208 246 9992 17923
= 17771 16910
refl 16758
law 17926
subst 17925 163 10126 10137 17927
subst 17918 17919 17783 17924 17928
subst 17918 17783 17774 17808 17929
refl 17768
law 17931
subst 17917 16758 17774 17930 17932
subst 17773 17899 17864 17916 17933
subst 17773 17864 17775 17898 17934
subst 17773 17775 17770 17863 17935
+ 1382 183
= 59 17937
imp 17938 89
all 17939
imp 17940 89
imp 17941 391
imp 549 17942
all 17943
+ 3815 258
= 59 17945
imp 17946 89
all 17947
imp 17948 89
imp 17949 391
imp 386 17950
all 17951
+ 7788 1800
= 184 17953
imp 17954 89
all 17955
imp 17956 89
imp 17957 14486
all 17958
all 17959
+ 2511 953
s 17961
* 17962 5
s 17963
= 726 17964
imp 17965 89
all 17966
imp 17967 89
* 1 17964
+ 17969 142
= 17 17970
imp 17971 89
all 17972
imp 17973 89
imp 17974 89
imp 17968 17975
imp 17976 89
imp 17977 89
imp 17960 17978
imp 17979 89
imp 17980 89
imp 362 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
all 17987
imp 17988 89
imp 17957 5660
all 17990
all 17991
= 2567 17964
imp 17993 89
all 17994
imp 17995 89
+ 17969 2565
= 17 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
imp 17996 18002
imp 18003 89
imp 18004 89
imp 17992 18005
imp 18006 89
imp 18007 89
imp 362 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
all 18014
imp 18015 89
imp 13725 18016
imp 17989 18017
all 18018
all 18019
s 17953
= 184 18021
imp 18022 89
all 18023
imp 18024 89
imp 18025 14486
all 18026
all 18027
s 17962
* 18029 5
s 18030
= 726 18031
imp 18032 89
all 18033
imp 18034 89
* 1 18031
+ 18036 142
= 17 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18035 18042
imp 18043 89
imp 18044 89
imp 18028 18045
imp 18046 89
imp 18047 89
imp 362 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
imp 18025 5660
all 18057
all 18058
= 2567 18031
imp 18060 89
all 18061
imp 18062 89
+ 18036 2565
= 17 18064
imp 18065 89
all 18066
imp 18067 89
imp 18068 89
imp 18063 18069
imp 18070 89
imp 18071 89
imp 18059 18072
imp 18073 89
imp 18074 89
imp 362 18075
imp 18076 89
imp 18077 89
all 18078
imp 18079 89
imp 18080 89
all 18081
imp 18082 89
imp 13725 18083
imp 18056 18084
all 18085
all 18086
imp 18020 18087
imp 17952 18088
imp 1468 17077
all 18090
all 18091
imp 18092 1500
imp 18093 89
imp 18094 89
imp 362 18095
imp 18096 89
imp 18097 89
all 18098
imp 18099 89
imp 18100 89
all 18101
imp 18102 89
imp 1273 5689
all 18104
all 18105
imp 18106 1308
imp 18107 89
imp 18108 89
imp 362 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
imp 1468 5689
all 18118
all 18119
imp 18120 2741
imp 18121 89
imp 18122 89
imp 362 18123
imp 18124 89
imp 18125 89
all 18126
imp 18127 89
imp 18128 89
all 18129
imp 18130 89
imp 18117 18131
imp 18103 18132
all 18133
all 18134
imp 2760 17077
all 18136
all 18137
imp 18138 2780
imp 18139 89
imp 18140 89
imp 362 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
imp 17113 2807
imp 18150 89
imp 18151 89
imp 362 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
all 18158
imp 18159 89
imp 18117 18160
imp 18149 18161
all 18162
all 18163
imp 18135 18164
imp 2024 18165
all 18166
imp 1468 17184
all 18168
all 18169
imp 18170 1500
imp 18171 89
imp 18172 89
imp 362 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
imp 18178 89
all 18179
imp 18180 89
imp 18181 2753
all 18182
all 18183
imp 2760 17184
all 18185
all 18186
imp 18187 2780
imp 18188 89
imp 18189 89
imp 362 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 2819
all 18199
all 18200
imp 18184 18201
imp 927 18202
all 18203
all 18204
spec 2827 127 4077
spec 18205 17 18206
spec 18167 16758 18207
spec 18089 6 18208
= 1147 17937
imp 18210 89
all 18211
imp 18212 89
= 10429 183
imp 18214 89
all 18215
imp 18216 89
spec 196 6 4077
= 7634 183
imp 18219 89
all 18220
imp 18221 89
= 10429 545
imp 18223 89
all 18224
imp 18225 89
= 995 382
imp 18227 89
all 18228
imp 18229 89
= 6914 5
imp 18231 89
all 18232
imp 18233 89
imp 18234 10524
imp 18230 18235
= 10465 17
imp 18237 89
all 18238
imp 18239 89
= 10465 5
imp 18241 89
all 18242
imp 18243 89
imp 123 18244
imp 18240 18245
all 18246
spec 140 395 4077
spec 18247 142 18248
spec 18236 6 18249
mp 18226 18250 4077
= 6 0
imp 18252 89
= 1147 183
imp 18254 89
all 18255
imp 18256 89
imp 207 18234
imp 13033 18258
spec 2831 142 4077
spec 18259 6 18260
= 1147 1382
imp 18262 89
all 18263
imp 18264 89
= 1364 3815
imp 18266 89
all 18267
imp 18268 89
= 1364 10233
imp 18270 89
all 18271
imp 18272 89
imp 18273 13033
imp 18269 18274
= 1444 17
imp 18276 89
all 18277
imp 18278 89
= 1444 18
imp 18280 89
all 18281
imp 18282 89
= 1444 5
imp 18284 89
all 18285
imp 18286 89
imp 18283 18287
imp 18279 18288
all 18289
spec 2209 142 4077
spec 18290 161 18291
spec 18275 6 18292
= 161 161
spec 18263 17 4077
refl 161
law 18296
mp 18294 18295 18297
intro 18298
mp 18265 18293 18299
mp 18213 18300 4077
mp 18257 18261 18301
nz 5
law 18303
mp 18253 18302 18304
mp 18222 18251 18305
mp 18217 18218 18306
intro 18307
mp 4130 4077 4077
intro 18309
intro 18310
mp 4132 4077 18311
intro 18312
dne 18313
spec 4129 1 18314
mp 549 18315 4077
mp 1985 18316 4077
subst 17949 1 142 18317 4077
mp 18213 18308 18318
intro 18319
dne 18320
intro 18321
intro 18322
gen 18323
mp 17944 18209 18324
= 7 395
imp 18326 89
all 18327
imp 18328 89
= 184 397
imp 18330 89
all 18331
imp 18332 89
= 10429 5
imp 18334 89
all 18335
imp 18336 89
imp 18337 201
imp 18333 18338
spec 9953 17769 9955
spec 18339 127 18340
spec 190 1 4077
spec 189 208 18342
spec 117 1 4077
mp 117 18343 18344
mp 18329 18341 18345
mp 17284 18346 4077
mp 2256 4077 18347
mp 2926 18325 18348
subst 16757 17768 17770 17936 18349
intro 18350
intro 18351
gen 18352
mp 17355 17767 18353
intro 18354
intro 18355
intro 18356
gen 18357
gen 18358
gen 18359
mp 2934 17280 18360
intro 18361
= 4013 17
imp 18363 89
all 18364
imp 18365 89
= 128 163
imp 18367 89
all 18368
imp 18369 89
= 143 161
imp 18371 89
all 18372
imp 18373 89
= 162 5
imp 18375 89
all 18376
imp 18377 89
imp 18378 799
imp 18374 18379
imp 123 12958
imp 13514 18381
all 18382
spec 140 17 4077
spec 18383 70 18384
spec 18380 5 18385
= 143 1178
imp 18387 89
all 18388
imp 18389 89
imp 250 18390
spec 476 17 4077
spec 18391 1 18392
mp 250 18393 13491
mp 18370 18386 18394
= 163 1
imp 18396 18378
spec 125 70 4077
spec 18397 5 18398
mp 1995 18399 4077
mp 18366 18395 18400
intro 18401
= 163 302
refl 70
law 18404
subst 18403 1 0 4077 18405
subst 18396 7469 0 7473 18406
= 1 163
subst 18408 70 5 4077 18405
subst 2304 70 0 18407 18409
mp 320 4077 18410
intro 18411
mp 207 18402 18412
mp 132 4077 18413
intro 18414
gen 18415
mp 1997 4077 18416
intro 18417
dne 18418
intro 18419
intro 18420
gen 18421
gen 18422
mp 2832 18362 18423
intro 18424
imp 1542 14486
all 18426
all 18427
imp 18428 5261
imp 18429 89
imp 18430 89
imp 362 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
imp 18439 89
all 18440
imp 847 17077
all 18442
all 18443
imp 18444 938
imp 18445 89
imp 18446 89
imp 362 18447
imp 18448 89
imp 18449 89
all 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
spec 1028 4900 4077
spec 18458 127 18459
+ 545 142
s 18461
+ 18462 1
= 18463 5351
imp 18464 89
all 18465
imp 18466 89
+ 5356 18461
= 17 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 18467 18473
imp 18474 89
imp 18475 89
imp 16731 18476
imp 18477 89
imp 18478 89
imp 362 18479
imp 18480 89
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
all 18485
imp 18486 89
imp 1542 5660
all 18488
all 18489
= 14642 1566
imp 18491 89
all 18492
imp 18493 89
+ 1571 12909
= 17 18495
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
imp 18494 18500
imp 18501 89
imp 18502 89
imp 18490 18503
imp 18504 89
imp 18505 89
imp 362 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
all 18512
imp 18513 89
imp 2022 6265
all 18515
imp 18516 89
= 184 1802
imp 18518 89
all 18519
imp 18520 89
imp 18521 5689
all 18522
all 18523
s 1800
* 18525 5
s 18526
= 829 18527
imp 18528 89
all 18529
imp 18530 89
* 1 18527
+ 18532 127
= 17 18533
imp 18534 89
all 18535
imp 18536 89
imp 18537 89
imp 18531 18538
imp 18539 89
imp 18540 89
imp 18524 18541
imp 18542 89
imp 18543 89
imp 362 18544
imp 18545 89
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
all 18550
imp 18551 89
= 12824 42
= 59 3102
imp 18554 89
all 18555
imp 18556 89
imp 18557 6265
all 18558
imp 18559 89
= 17 208
imp 18559 18561
imp 18560 2304
imp 18563 89
imp 18562 18564
imp 5345 14486
all 18566
all 18567
= 1563 5351
imp 18569 89
all 18570
imp 18571 89
+ 5356 545
= 17 18573
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
imp 18572 18578
imp 18579 89
imp 18580 89
imp 18568 18581
imp 18582 89
imp 18583 89
imp 362 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 1856 17077
all 18593
all 18594
imp 18595 14457
imp 18596 89
imp 18597 89
imp 362 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 18521 17077
all 18607
all 18608
imp 18609 18541
imp 18610 89
imp 18611 89
imp 362 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
all 18618
imp 18619 89
imp 3111 6304
all 18621
imp 18622 2131
imp 18622 89
imp 18624 2133
imp 18625 89
imp 18623 18626
imp 18627 89
imp 18620 18628
imp 18606 18629
* 6039 1783
= 59 18631
imp 18632 89
all 18633
imp 18634 89
imp 18635 392
all 18636
imp 18637 412
imp 18637 89
imp 18639 426
imp 18640 89
imp 18638 18641
imp 18642 89
imp 381 18643
imp 5492 18644
all 18645
all 18646
imp 18647 5511
imp 18648 89
imp 18649 89
imp 362 18650
imp 18651 89
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
= 184 6327
imp 18659 89
all 18660
imp 18661 89
imp 18662 18644
all 18663
all 18664
s 5341
* 18666 5
s 18667
= 829 18668
imp 18669 89
all 18670
imp 18671 89
* 1 18668
+ 18673 127
= 17 18674
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 18672 18679
imp 18680 89
imp 18681 89
imp 18665 18682
imp 18683 89
imp 18684 89
imp 362 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 2520 1775
all 18694
imp 18695 2131
imp 18695 89
imp 18697 2133
imp 18698 89
imp 18696 18699
imp 18700 89
imp 18693 18701
imp 18658 18702
all 18703
* 6117 6039
= 59 18705
imp 18706 89
all 18707
imp 18708 89
imp 18709 392
all 18710
imp 18711 412
imp 18711 89
imp 18713 426
imp 18714 89
imp 18712 18715
imp 18716 89
imp 381 18717
imp 1273 18718
all 18719
all 18720
imp 18721 1430
imp 18722 89
imp 18723 89
imp 362 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 2099 18718
all 18733
all 18734
imp 18735 2119
imp 18736 89
imp 18737 89
imp 362 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 2675 1462
all 18747
imp 18748 2131
imp 18748 89
imp 18750 2133
imp 18751 89
imp 18749 18752
imp 18753 89
imp 18746 18754
imp 18732 18755
all 18756
all 18757
spec 2142 3124 4077
spec 18758 142 18759
spec 18704 1 18760
spec 18630 17 18761
mp 18439 18762 4077
mp 18592 18763 4077
mp 18563 4077 4077
intro 18765
intro 18766
mp 18565 18764 18767
intro 18768
dne 18769
= 1364 4950
imp 18771 89
all 18772
imp 18773 89
= 1444 3102
imp 18775 89
all 18776
imp 18777 89
imp 3111 1992
all 18779
imp 925 1992
all 18781
imp 18780 18782
imp 18778 18783
= 1530 17
imp 18785 89
all 18786
imp 18787 89
imp 1994 6470
imp 18788 18789
all 18790
spec 2158 545 4077
spec 18791 3124 18792
spec 18784 142 18793
* 545 382
= 18795 3124
spec 18772 382 4077
= 1 4950
= 1444 5451
spec 66 382 4077
spec 18799 545 18800
refl 3124
law 18802
subst 18798 3124 18795 18801 18803
mp 18796 18797 18804
intro 18805
mp 18774 18794 18806
mp 18559 18807 4077
mp 18516 4077 18808
intro 18809
mp 18560 18770 18810
subst 296 17 1 18811 4266
refl 13
law 18813
subst 18553 1 17 18812 18814
imp 1856 5689
all 18816
all 18817
imp 18818 5389
imp 18819 89
imp 18820 89
imp 362 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 925 6304
all 18830
imp 18831 89
imp 18832 18552
imp 18829 18833
imp 847 1796
all 18835
all 18836
imp 18837 938
imp 18838 89
imp 18839 89
imp 362 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 957 1796
all 18849
all 18850
imp 18851 977
imp 18852 89
imp 18853 89
imp 362 18854
imp 18855 89
imp 18856 89
all 18857
imp 18858 89
imp 18859 89
all 18860
imp 18861 89
imp 1476 18862
imp 18848 18863
all 18864
spec 992 545 4077
spec 18865 142 18866
spec 18834 13 18867
mp 18514 18868 4077
mp 18517 18869 4077
subst 18552 13 18 18815 18870
mp 18487 4077 18871
intro 18872
s 13
s 12824
= 18875 42
mp 18562 4077 4077
intro 18877
intro 18878
mp 18565 18764 18879
intro 18880
dne 18881
imp 15910 18517
imp 18883 89
imp 18559 18884
imp 18884 18559
imp 18886 89
imp 18885 18887
imp 18782 89
imp 6470 18889
imp 18890 89
imp 18780 18891
imp 18891 18780
imp 18893 89
imp 18892 18894
imp 18895 89
* 1543 127
= 59 18897
imp 18898 89
all 18899
imp 18900 89
imp 18901 1992
all 18902
imp 2702 1992
all 18904
imp 18905 2489
imp 18906 89
imp 18903 18907
imp 18907 18903
imp 18909 89
imp 18908 18910
imp 18911 89
all 18912
spec 2498 382 4077
spec 18913 545 18914
spec 18896 142 18915
mp 18886 4077 4077
intro 18917
intro 18918
mp 18888 18916 18919
intro 18920
dne 18921
mp 15910 4077 4077
mp 18516 18923 4077
intro 18924
mp 18884 18922 18925
mp 18559 18882 18926
subst 296 17 208 18927 4266
= 18875 1
+ 208 5
+ 6 17
= 1 18931
= 18931 1
+ 246 5
spec 8824 5 10606
= 18931 42
refl 18930
law 18937
subst 18936 208 246 9992 18938
subst 18933 18934 16846 18935 18939
subst 18932 18930 16846 18940 18938
+ 13 51
+ 12824 51
= 18943 1
+ 1 4662
spec 16193 5 16195
+ 1 9967
+ 5 7674
= 18948 8
refl 18947
law 18950
subst 18949 9967 4662 11159 18951
+ 12824 1
= 18953 31
spec 22 5 16205
spec 18954 51 18955
subst 18944 18947 18945 18952 18956
subst 18944 18945 16846 18946 18957
= 1 18943
+ 13 0
s 18960
+ 12824 0
s 18962
= 18963 208
add0 13
law 18965
refl 18961
law 18967
subst 18964 18960 13 18966 18968
addS 13 0
law 18970
subst 18944 18961 18874 18969 18971
refl 18942
law 18973
subst 18959 18942 18874 18972 18974
subst 18929 18942 16846 18958 18975
subst 18929 16846 18930 18941 18976
subst 18876 208 17 18928 18977
= 995 18527
imp 18979 89
all 18980
imp 18981 89
+ 18532 258
= 17 18983
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
imp 18982 18988
imp 18989 89
imp 18990 89
imp 18524 18991
imp 18992 89
imp 18993 89
imp 362 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 18831 19002
imp 18829 19003
imp 18851 1008
imp 19005 89
imp 19006 89
imp 362 19007
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 1474 19015
imp 18848 19016
all 19017
spec 1023 545 4077
spec 19018 142 19019
spec 19004 13 19020
mp 18514 19021 4077
mp 18516 19022 4077
subst 18552 18874 18 18978 19023
mp 18487 4077 19024
intro 19025
mp 18517 18873 19026
intro 19027
dne 19028
intro 19029
imp 15883 5261
imp 19031 89
imp 19032 89
imp 362 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
= 2567 1861
imp 19042 89
all 19043
imp 19044 89
+ 1866 2565
= 17 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 19045 19051
imp 19052 89
imp 19053 89
imp 18818 19054
imp 19055 89
imp 19056 89
imp 362 19057
imp 19058 89
imp 19059 89
all 19060
imp 19061 89
imp 19062 89
all 19063
imp 19064 89
imp 19041 19065
imp 18606 19066
imp 1856 1796
all 19068
all 19069
imp 19070 5389
imp 19071 89
imp 19072 89
imp 362 19073
imp 19074 89
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 5492 1796
all 19082
all 19083
= 2567 5497
imp 19085 89
all 19086
imp 19087 89
+ 5502 2565
= 17 19089
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
imp 19088 19094
imp 19095 89
imp 19096 89
imp 19084 19097
imp 19098 89
imp 19099 89
imp 362 19100
imp 19101 89
imp 19102 89
all 19103
imp 19104 89
imp 19105 89
all 19106
imp 19107 89
imp 19081 19108
imp 18658 19109
all 19110
spec 19111 1 4077
spec 19067 5 19112
mp 18439 19113 4077
mp 15856 19114 4077
mp 18514 19030 19115
mp 18487 4077 19116
intro 19117
gen 19118
mp 18441 18460 19119
intro 19120
dne 19121
intro 19122
intro 19123
gen 19124
gen 19125
intro 19126
intro 19127
gen 19128
gen 19129
gen 19130
gen 19131
mp 2828 18425 19132
intro 19133
imp 16991 7878
imp 19135 89
imp 19136 89
imp 362 19137
imp 19138 89
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
all 19143
imp 19144 89
imp 19145 89
all 19146
imp 847 14486
all 19148
all 19149
imp 19150 938
imp 19151 89
imp 19152 89
imp 362 19153
imp 19154 89
imp 19155 89
all 19156
imp 19157 89
imp 19158 89
all 19159
imp 19160 89
imp 19161 89
all 19162
imp 19163 89
spec 1028 2288 4077
spec 19164 161 19165
s 2833
= 184 19167
imp 19168 89
all 19169
imp 19170 89
imp 19171 2711
all 19172
all 19173
s 7862
* 19175 5
s 19176
= 18463 19177
imp 19178 89
all 19179
imp 19180 89
* 1 19177
+ 19182 18461
= 17 19183
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
imp 19181 19188
imp 19189 89
imp 19190 89
imp 19174 19191
imp 19192 89
imp 19193 89
imp 362 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 18490 5261
imp 19203 89
imp 19204 89
imp 362 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
spec 5706 127 5707
s 7788
= 184 19217
imp 19218 89
all 19219
imp 19220 89
imp 19221 5660
all 19222
all 19223
+ 382 545
s 19225
+ 19226 1
s 2596
* 19228 5
s 19229
= 19227 19230
imp 19231 89
all 19232
imp 19233 89
* 1 19230
+ 19235 19225
= 17 19236
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
imp 19234 19241
imp 19242 89
imp 19243 89
imp 19224 19244
imp 19245 89
imp 19246 89
imp 362 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
= 184 7788
imp 19256 89
all 19257
imp 19258 89
imp 19259 5660
all 19260
all 19261
* 2596 5
s 19263
= 2567 19264
imp 19265 89
all 19266
imp 19267 89
* 1 19264
+ 19269 2565
= 17 19270
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
imp 19268 19275
imp 19276 89
imp 19277 89
imp 19262 19278
imp 19279 89
imp 19280 89
imp 362 19281
imp 19282 89
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
s 7904
= 184 19290
imp 19291 89
all 19292
imp 19293 89
imp 19294 5689
all 19295
all 19296
s 19167
* 19298 5
s 19299
= 829 19300
imp 19301 89
all 19302
imp 19303 89
* 1 19300
+ 19305 127
= 17 19306
imp 19307 89
all 19308
imp 19309 89
imp 19310 89
imp 19304 19311
imp 19312 89
imp 19313 89
imp 19297 19314
imp 19315 89
imp 19316 89
imp 362 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
all 19323
imp 19324 89
= 18 7675
= 59 2842
imp 19327 89
all 19328
imp 19329 89
imp 19330 391
imp 18557 19331
all 19332
imp 19333 89
= 127 6
imp 19333 19335
imp 19334 2303
imp 19337 89
imp 19336 19338
imp 19221 14486
all 19340
all 19341
= 7709 19230
imp 19343 89
all 19344
imp 19345 89
+ 19235 382
= 17 19347
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 19346 19352
imp 19353 89
imp 19354 89
imp 19342 19355
imp 19356 89
imp 19357 89
imp 362 19358
imp 19359 89
imp 19360 89
all 19361
imp 19362 89
imp 19363 89
all 19364
imp 19365 89
imp 19259 14486
all 19367
all 19368
= 726 19264
imp 19370 89
all 19371
imp 19372 89
+ 19269 142
= 17 19374
imp 19375 89
all 19376
imp 19377 89
imp 19378 89
imp 19373 19379
imp 19380 89
imp 19381 89
imp 19369 19382
imp 19383 89
imp 19384 89
imp 362 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
= 184 7904
imp 19394 89
all 19395
imp 19396 89
imp 19397 17077
all 19398
all 19399
* 19167 5
s 19401
= 1563 19402
imp 19403 89
all 19404
imp 19405 89
* 1 19402
+ 19407 545
= 17 19408
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
imp 19406 19413
imp 19414 89
imp 19415 89
imp 19400 19416
imp 19417 89
imp 19418 89
imp 362 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19294 17077
all 19428
all 19429
imp 19430 19314
imp 19431 89
imp 19432 89
imp 362 19433
imp 19434 89
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
all 19439
imp 19440 89
= 59 2511
imp 19442 89
all 19443
imp 19444 89
imp 19445 391
imp 3111 19446
all 19447
imp 19448 14379
imp 19448 89
imp 19450 321
imp 19451 89
imp 19449 19452
imp 19453 89
imp 19441 19454
imp 19427 19455
* 1783 1702
= 184 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 18644
all 19462
all 19463
* 19217 5
s 19465
= 726 19466
imp 19467 89
all 19468
imp 19469 89
* 1 19466
+ 19471 142
= 17 19472
imp 19473 89
all 19474
imp 19475 89
imp 19476 89
imp 19470 19477
imp 19478 89
imp 19479 89
imp 19464 19480
imp 19481 89
imp 19482 89
imp 362 19483
imp 19484 89
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
all 19489
imp 19490 89
s 19457
= 184 19492
imp 19493 89
all 19494
imp 19495 89
imp 19496 18644
all 19497
all 19498
s 19217
* 19500 5
s 19501
= 829 19502
imp 19503 89
all 19504
imp 19505 89
* 1 19502
+ 19507 127
= 17 19508
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
imp 19506 19513
imp 19514 89
imp 19515 89
imp 19499 19516
imp 19517 89
imp 19518 89
imp 362 19519
imp 19520 89
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
all 19525
imp 19526 89
= 59 2833
imp 19528 89
all 19529
imp 19530 89
imp 19531 391
imp 2520 19532
all 19533
imp 19534 2131
imp 19534 89
imp 19536 2133
imp 19537 89
imp 19535 19538
imp 19539 89
imp 19527 19540
imp 19491 19541
all 19542
spec 18758 3815 18759
spec 19543 5 19544
spec 19456 127 19545
mp 19393 19546 4077
mp 19366 19547 4077
mp 19337 4077 4077
intro 19549
intro 19550
mp 19339 19548 19551
intro 19552
dne 19553
= 1444 2533
imp 19555 89
all 19556
imp 19557 89
= 382 51
= 51 382
spec 8746 382 8747
mp 6450 4077 4077
intro 19562
intro 19563
mp 6456 4077 19564
intro 19565
dne 19566
mp 6450 19561 19567
refl 382
law 19569
subst 6451 382 51 4077 19570
mp 19560 19568 19571
intro 19572
= 1444 683
imp 19574 89
all 19575
imp 19576 89
imp 925 19331
= 1444 4950
imp 19579 89
all 19580
imp 19581 89
= 1530 3102
imp 19583 89
all 19584
imp 19585 89
imp 18780 6470
imp 19586 19587
= 1754 17
imp 19589 89
all 19590
imp 19591 89
imp 1994 18905
imp 19592 19593
all 19594
spec 2158 382 4077
spec 19595 3124 19596
spec 19588 3815 19597
= 3124 3124
spec 19580 545 4077
mp 19599 19600 18803
intro 19601
mp 19582 19598 19602
mp 19333 19603 4077
spec 19578 382 19604
spec 92 382 4077
mp 19577 19605 19606
mp 19558 19607 4077
mp 19559 19573 19608
intro 19609
= 3815 3815
spec 19556 142 4077
refl 3815
law 19613
mp 19611 19612 19614
intro 19615
mp 19558 19610 19616
intro 19617
mp 19334 19554 19618
subst 3080 127 5 19619 16763
= 18 25
imp 18516 18561
imp 18517 2304
imp 19623 89
imp 19622 19624
imp 16731 18581
imp 19626 89
imp 19627 89
imp 362 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
all 19634
imp 19635 89
imp 18818 14457
imp 19637 89
imp 19638 89
imp 362 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
all 19645
imp 19646 89
imp 18831 2131
imp 18832 2133
imp 19649 89
imp 19648 19650
imp 19651 89
imp 18552 19652
imp 19647 19653
imp 19084 5511
imp 19655 89
imp 19656 89
imp 362 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
all 19663
imp 19664 89
imp 18662 1796
all 19666
all 19667
imp 19668 18682
imp 19669 89
imp 19670 89
imp 362 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
all 19677
imp 19678 89
imp 1777 2131
imp 1777 89
imp 19681 2133
imp 19682 89
imp 19680 19683
imp 19684 89
imp 19679 19685
imp 19665 19686
all 19687
imp 1273 6323
all 19689
all 19690
imp 19691 1430
imp 19692 89
imp 19693 89
imp 362 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
imp 2099 6323
all 19703
all 19704
imp 19705 2119
imp 19706 89
imp 19707 89
imp 362 19708
imp 19709 89
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 2702 1462
all 19717
imp 19718 2131
imp 19718 89
imp 19720 2133
imp 19721 89
imp 19719 19722
imp 19723 89
imp 19716 19724
imp 19702 19725
all 19726
all 19727
spec 2142 545 4077
spec 19728 142 19729
spec 19688 1 19730
spec 19654 17 19731
mp 19213 19732 4077
mp 19636 19733 4077
mp 19623 4077 4077
intro 19735
intro 19736
mp 19625 19734 19737
intro 19738
dne 19739
mp 18517 19740 4077
subst 296 17 1 19741 4266
subst 19621 1 17 19742 13168
subst 19326 5 127 19620 19743
imp 2022 19331
all 19745
imp 19746 89
imp 19397 5689
all 19748
all 19749
= 829 19402
imp 19751 89
all 19752
imp 19753 89
+ 19407 127
= 17 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 89
imp 19754 19760
imp 19761 89
imp 19762 89
imp 19750 19763
imp 19764 89
imp 19765 89
imp 362 19766
imp 19767 89
imp 19768 89
all 19769
imp 19770 89
imp 19771 89
all 19772
imp 19773 89
imp 925 19446
all 19775
imp 19776 89
imp 19777 19325
imp 19774 19778
spec 18865 3815 18866
spec 19779 8 19780
mp 19289 19781 4077
imp 386 6304
all 19783
imp 485 6304
all 19785
imp 16097 19786
spec 2163 142 4077
spec 19787 545 19788
imp 19330 6304
all 19790
= 1147 2533
imp 19792 89
all 19793
imp 19794 89
= 1364 2842
imp 19796 89
all 19797
imp 19798 89
imp 19445 1992
all 19800
imp 19801 16097
imp 19799 19802
imp 1994 18782
imp 18279 19804
all 19805
spec 2158 142 4077
spec 19806 3815 19807
spec 19803 545 19808
= 15283 3815
spec 19793 382 4077
= 1 2533
spec 18799 142 18800
subst 19812 3815 15283 19813 19614
mp 19810 19811 19814
intro 19815
mp 19795 19809 19816
imp 485 1775
all 19818
imp 18782 19819
spec 2163 545 4077
spec 19820 3815 19821
mp 19746 19822 4077
mp 19791 19817 19823
mp 19784 19789 19824
mp 18516 4077 19825
intro 19826
mp 19747 19782 19827
subst 19325 8 2945 19744 19828
mp 19255 4077 19829
intro 19830
s 18
= 19832 7675
= 19832 25
mp 19622 4077 4077
intro 19835
intro 19836
mp 19625 19734 19837
intro 19838
dne 19839
mp 18516 19840 4077
subst 296 17 208 19841 4266
= 19832 1
+ 5 208
+ 17 6
= 1 19845
= 19845 1
= 19845 25
refl 19844
law 19849
subst 19848 208 246 9992 19850
subst 19847 16192 16846 16888 19851
subst 19846 19844 16846 19852 19850
= 19832 208
refl 9
law 19855
subst 19854 8 13 16883 19856
subst 19843 18874 18942 18975 19857
subst 19843 18942 16846 18958 19858
subst 19843 16846 19844 19853 19859
subst 19834 208 17 19842 19860
subst 19833 5 127 19620 19861
= 995 19300
imp 19863 89
all 19864
imp 19865 89
+ 19305 258
= 17 19867
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
imp 19866 19872
imp 19873 89
imp 19874 89
imp 19297 19875
imp 19876 89
imp 19877 89
imp 362 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 19883 89
all 19884
imp 19885 89
imp 19776 19886
imp 19774 19887
spec 19018 3815 19019
spec 19888 8 19889
mp 19289 19890 4077
imp 485 19446
all 19892
imp 19801 19893
spec 2163 3815 4077
spec 19894 545 19895
imp 19784 89
imp 18831 19897
imp 19898 89
imp 19791 19899
imp 19899 19791
imp 19901 89
imp 19900 19902
imp 16097 89
imp 6470 19904
imp 19905 89
imp 19801 19906
imp 19906 19801
imp 19908 89
imp 19907 19909
imp 19910 89
spec 18913 142 18914
spec 19911 545 19912
mp 19901 4077 4077
intro 19914
intro 19915
mp 19903 19913 19916
intro 19917
dne 19918
= 1530 683
imp 19920 89
all 19921
imp 19922 89
mp 6465 4077 4077
intro 19924
intro 19925
mp 6467 4077 19926
intro 19927
dne 19928
spec 6464 1 19929
mp 925 19930 4077
mp 1985 19931 4077
subst 925 1 683 19932 4077
mp 19923 4077 19933
intro 19934
dne 19935
intro 19936
intro 19937
gen 19938
mp 18831 4077 19939
spec 19820 142 19821
mp 18516 19941 4077
mp 19784 19940 19942
intro 19943
mp 19899 19919 19944
mp 19791 19896 19945
mp 19746 19891 19946
subst 19325 9 2945 19862 19947
mp 19255 4077 19948
intro 19949
mp 18517 19831 19950
intro 19951
dne 19952
intro 19953
= 2998 19402
imp 19955 89
all 19956
imp 19957 89
+ 19407 2996
= 17 19959
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
imp 19958 19964
imp 19965 89
imp 19966 89
imp 19750 19967
imp 19968 89
imp 19969 89
imp 362 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
imp 19975 89
all 19976
imp 19977 89
imp 18829 19978
imp 19427 19979
imp 19084 5535
imp 19981 89
imp 19982 89
imp 362 19983
imp 19984 89
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19461 1796
all 19992
all 19993
= 2567 19466
imp 19995 89
all 19996
imp 19997 89
+ 19471 2565
= 17 19999
imp 20000 89
all 20001
imp 20002 89
imp 20003 89
imp 19998 20004
imp 20005 89
imp 20006 89
imp 19994 20007
imp 20008 89
imp 20009 89
imp 362 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 19991 20018
imp 19491 20019
all 20020
spec 20021 5 4077
spec 19980 1 20022
mp 19393 20023 4077
mp 19213 20024 4077
mp 19289 19954 20025
mp 19255 4077 20026
intro 20027
gen 20028
mp 19215 19216 20029
intro 20030
dne 20031
mp 19202 4077 20032
intro 20033
gen 20034
mp 19147 19166 20035
intro 20036
dne 20037
intro 20038
intro 20039
gen 20040
gen 20041
intro 20042
intro 20043
intro 20044
gen 20045
gen 20046
gen 20047
mp 2668 19134 20048
intro 20049
= 302 529
imp 20051 89
all 20052
imp 20053 89
= 1180 2288
imp 20055 89
all 20056
imp 20057 89
= 59 4900
imp 20059 89
all 20060
imp 20061 89
imp 20062 1992
all 20063
imp 549 1992
all 20065
imp 20064 20066
imp 20058 20067
imp 386 1992
all 20069
imp 1994 20070
imp 17640 20071
all 20072
spec 2158 17 4077
spec 20073 69 20074
spec 20068 1 20075
= 69 69
spec 20052 5 4077
refl 69
law 20079
mp 20077 20078 20080
intro 20081
mp 20054 20076 20082
mp 2488 20083 4077
mp 2154 4077 20084
= 70 529
imp 20086 89
all 20087
imp 20088 89
= 302 2288
imp 20090 89
all 20091
imp 20092 89
imp 20064 2154
imp 20093 20094
imp 16402 89
imp 1994 20066
imp 20096 20097
all 20098
spec 2158 5 4077
spec 20099 69 20100
spec 20095 1 20101
= 9260 69
spec 20087 17 4077
= 1 529
spec 17466 5 17467
subst 20105 69 9260 20106 20080
mp 20103 20104 20107
intro 20108
mp 20089 20102 20109
mp 2488 20110 4077
mp 1994 20085 20111
intro 20112
intro 20113
mp 2492 4077 20114
imp 2486 390
imp 390 2486
imp 20117 89
imp 20116 20118
imp 485 6262
all 20120
imp 485 6265
all 20122
imp 20062 662
imp 662 20062
imp 20125 89
imp 20124 20126
imp 20127 89
imp 20123 20128
= 59 6596
imp 20130 89
all 20131
imp 20132 89
imp 20133 485
imp 485 20133
imp 20135 89
imp 20134 20136
imp 20137 89
imp 19786 20138
all 20139
spec 2481 127 4077
spec 20140 17 20141
spec 20129 1 20142
imp 390 6262
all 20144
imp 2154 1994
imp 3460 20146
spec 2158 1 4077
spec 2157 5 20148
spec 20147 127 20149
mp 485 20150 4077
imp 20070 20123
spec 2163 127 4077
spec 20152 5 20153
mp 2670 20154 4077
mp 20145 20151 20155
mp 20121 20143 20156
mp 20116 4077 4077
intro 20158
intro 20159
mp 20119 20157 20160
intro 20161
dne 20162
mp 2486 20163 4077
mp 390 16376 20164
mp 485 20165 4077
intro 20166
intro 20167
gen 20168
intro 20169
mp 1994 4077 4077
intro 20171
intro 20172
mp 2490 4077 20173
intro 20174
dne 20175
mp 1994 20170 20176
intro 20177
mp 2154 4077 4077
intro 20179
intro 20180
mp 2490 4077 20181
intro 20182
dne 20183
mp 2154 20178 20184
intro 20185
mp 2491 20186 4077
intro 20187
mp 2493 20115 20188
intro 20189
gen 20190
gen 20191
gen 20192
mp 2499 20050 20193
intro 20194
imp 2427 485
imp 485 2427
imp 20197 89
imp 20196 20198
= 59 3042
imp 20200 89
all 20201
imp 20202 89
imp 20203 390
imp 390 20203
imp 20205 89
imp 20204 20206
imp 20207 89
imp 20121 20208
= 59 161
imp 20210 89
all 20211
imp 20212 89
imp 20213 662
imp 662 20213
imp 20215 89
imp 20214 20216
imp 20217 89
imp 2161 20218
all 20219
spec 2470 5 4077
spec 20220 17 20221
spec 20209 1 20222
mp 2473 20223 4077
mp 20196 4077 4077
intro 20225
intro 20226
mp 20199 20224 20227
intro 20228
dne 20229
subst 1998 69 9260 20106 4077
mp 2427 20230 20231
intro 20232
mp 2474 4077 20233
= 70 163
imp 20235 89
all 20236
imp 20237 89
imp 3460 20238
spec 466 1 4077
spec 465 5 20240
spec 20239 17 20241
mp 485 20242 4077
subst 1998 9260 69 20107 20243
intro 20244
mp 2475 20234 20245
intro 20246
intro 20247
gen 20248
gen 20249
gen 20250
mp 2482 20195 20251
intro 20252
= 59 163
imp 20254 89
all 20255
imp 20256 89
imp 390 2446
imp 485 20258
all 20259
imp 20260 89
imp 2442 20261
imp 20262 89
imp 20263 89
imp 97 20264
imp 20265 89
= 55 127
imp 20267 89
all 20268
imp 20269 89
imp 662 2446
imp 390 20271
all 20272
imp 20273 89
imp 20270 20274
imp 20275 89
imp 20276 89
imp 2442 20277
imp 20278 89
= 59 7639
imp 20280 89
all 20281
imp 20282 89
imp 2486 20283
imp 20213 20284
imp 20279 20285
= 55 142
imp 20287 89
all 20288
imp 20289 89
imp 549 2446
imp 662 20291
all 20292
imp 20293 89
imp 20290 20294
imp 20295 89
imp 20296 89
imp 20270 20297
imp 20298 89
= 59 13749
imp 20300 89
all 20301
imp 20302 89
imp 2423 20303
imp 2427 20304
imp 20299 20305
all 20306
imp 386 662
imp 549 20308
all 20309
imp 20310 89
imp 2401 20311
imp 20312 89
imp 20313 89
imp 2405 20314
imp 20315 89
imp 2419 2427
imp 2423 20317
imp 20316 20318
all 20319
all 20320
spec 2434 1 4077
spec 2433 5 20322
spec 20321 51 20323
spec 20307 17 20324
spec 20286 1 20325
spec 2457 1 4077
spec 2456 5 20327
mp 2161 20328 4077
mp 20266 20326 20329
= 9262 70
spec 20255 17 4077
subst 18408 70 9262 17468 18405
mp 20331 20332 20333
intro 20334
mp 20257 20330 20335
mp 2462 20336 4077
subst 1998 13749 17 13750 20337
intro 20338
mp 2463 4077 20339
= 70 1178
imp 20341 89
all 20342
imp 20343 89
imp 11502 20344
spec 465 17 20240
spec 20345 5 20346
mp 390 20347 4077
intro 20348
mp 2464 20340 20349
intro 20350
intro 20351
gen 20352
gen 20353
gen 20354
mp 2471 20253 20355
intro 20356
spec 97 5 4077
mp 2442 4077 20358
mp 97 4077 14185
spec 2437 1 4077
spec 2436 51 20361
mp 485 16377 4077
mp 391 20362 20363
intro 20364
intro 20365
gen 20366
mp 2449 20360 20367
intro 20368
mp 2452 20359 20369
intro 20370
intro 20371
gen 20372
gen 20373
mp 2458 20357 20374
intro 20375
spec 92 5 4077
subst 2147 5 1 4077 20377
intro 20378
gen 20379
gen 20380
mp 2438 20376 20381
intro 20382
= 59 15004
imp 20384 89
all 20385
imp 20386 89
= 59 1109
imp 20388 89
all 20389
imp 20390 89
= 59 7593
imp 20392 89
all 20393
imp 20394 89
= 59 15283
imp 20396 89
all 20397
imp 20398 89
imp 20399 485
imp 20395 20400
all 20401
imp 20402 89
imp 20391 20403
imp 20404 89
imp 20405 89
imp 20387 20406
imp 20407 89
imp 20408 89
all 20409
= 59 14996
imp 20411 89
all 20412
imp 20413 89
imp 20414 2180
all 20415
imp 20416 89
imp 485 20417
imp 20418 89
imp 20419 89
imp 20395 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
spec 2381 8314 4077
spec 20425 10126 20426
= 70 3042
imp 20428 89
all 20429
imp 20430 89
= 302 1109
imp 20432 89
all 20433
imp 20434 89
= 302 15004
imp 20436 89
all 20437
imp 20438 89
mp 20405 4077 4077
intro 20440
intro 20441
mp 20407 4077 20442
intro 20443
dne 20444
mp 20402 4077 4077
intro 20446
intro 20447
mp 20404 20445 20448
intro 20449
dne 20450
spec 20401 17 20451
= 2415 2415
spec 20437 545 4077
refl 2415
law 20455
mp 20453 20454 20456
intro 20457
mp 20439 20452 20458
= 1346 1346
spec 20433 142 4077
refl 1346
law 20462
mp 20460 20461 20463
intro 20464
mp 20435 20459 20465
= 302 14305
imp 20467 89
all 20468
imp 20469 89
= 70 14305
imp 20471 89
all 20472
imp 20473 89
imp 2147 12021
imp 2222 20475
imp 1998 12992
imp 17640 20477
all 20478
spec 2151 17 4077
spec 20479 5 20480
spec 20476 3042 20481
= 302 15283
imp 20483 89
all 20484
imp 20485 89
= 302 7593
imp 20487 89
all 20488
imp 20489 89
= 59 3034
imp 20491 89
all 20492
imp 20493 89
imp 20494 390
imp 20414 20495
= 70 15283
imp 20497 89
all 20498
imp 20499 89
all 20496
imp 20501 89
imp 20500 20502
= 70 7593
imp 20504 89
all 20505
imp 20506 89
imp 20503 89
imp 20508 89
imp 20507 20509
mp 20508 4077 4077
intro 20511
intro 20512
mp 20510 4077 20513
intro 20514
dne 20515
mp 20501 4077 4077
intro 20517
intro 20518
mp 20503 20516 20519
intro 20520
dne 20521
spec 20496 17 20522
mp 20490 20523 4077
mp 20486 20524 4077
mp 459 20482 20525
= 59 18795
imp 20527 89
all 20528
imp 20529 89
* 9408 1
= 20531 1145
imp 20532 89
all 20533
imp 20534 89
imp 1998 20535
* 6596 1
= 20537 1362
imp 20538 89
all 20539
imp 20540 89
imp 1998 20541
all 20542
spec 2390 127 4077
spec 20543 1 20544
spec 20536 142 20545
imp 2022 386
imp 925 20547
= 1147 382
imp 20549 89
all 20550
imp 20551 89
all 20548
imp 20553 89
imp 20552 20554
= 1147 683
imp 20556 89
all 20557
imp 20558 89
imp 20555 89
imp 20560 89
imp 20559 20561
mp 20560 4077 4077
intro 20563
intro 20564
mp 20562 4077 20565
intro 20566
dne 20567
mp 20553 4077 4077
intro 20569
intro 20570
mp 20555 20568 20571
intro 20572
dne 20573
spec 20548 1 20574
= 8329 7593
imp 20576 89
all 20577
imp 20578 89
imp 2341 89
imp 20535 1998
imp 12313 20581
imp 1830 89
imp 20541 1998
imp 20583 20584
all 20585
spec 2396 127 4077
spec 20586 1 20587
spec 20582 382 20588
mp 20580 20589 4077
= 1 1178
refl 302
law 20592
subst 20591 302 5 4077 20593
mp 20507 4077 4077
intro 20595
intro 20596
mp 20510 4077 20597
intro 20598
dne 20599
subst 20414 5 302 20594 20600
mp 20579 20590 20601
mp 2022 20575 20602
= 8329 15283
imp 20604 89
all 20605
imp 20606 89
spec 20582 545 20588
mp 20580 20608 4077
mp 20500 4077 4077
intro 20610
intro 20611
mp 20503 20516 20612
intro 20613
dne 20614
subst 20494 5 302 20594 20615
mp 20607 20609 20616
mp 386 20603 20617
mp 549 20546 20618
subst 20530 302 5 4077 20619
mp 20474 20526 20620
mp 20470 4077 20621
intro 20622
gen 20623
mp 2146 20466 20624
intro 20625
dne 20626
mp 20431 4077 20627
intro 20628
gen 20629
mp 20410 20427 20630
intro 20631
dne 20632
mp 2427 4077 20633
intro 20634
= 1 1348
= 1320 0
spec 49 17 4077
subst 20637 0 5 9737 20638
refl 9260
law 20640
subst 20636 9260 0 20639 20641
spec 102 1 4077
subst 1998 0 9260 20642 20643
mp 2427 4077 20644
intro 20645
mp 3673 20635 20646
intro 20647
dne 20648
intro 20649
intro 20650
intro 20651
gen 20652
gen 20653
gen 20654
gen 20655
gen 20656
mp 2435 20383 20657
intro 20658
spec 457 1 4077
= 142 208
imp 20661 89
all 20662
spec 213 127 4077
mp 20580 20664 4077
= 163 17
* 163 208
= 20667 235
* 161 208
* 127 208
= 20669 20670
= 161 127
imp 20671 20672
* 1382 208
= 20674 236
= 1382 5
imp 20675 20676
all 20677
spec 244 163 4077
spec 20678 17 20679
spec 20673 1 20680
* 161 1
= 20682 302
* 161 545
= 20684 1
* 2288 5
* 4900 17
= 20687 1
subst 20688 161 1346 7649 4077
* 5 3042
= 1 20687
* 3042 5
* 14305 17
= 20693 1
* 127 8314
* 142 2415
= 20696 1
* 10126 142
* 1346 1
* 17 1180
= 20699 20700
* 163 1
* 127 59
= 20702 20703
all 20704
spec 86 5 4077
spec 20705 127 20706
spec 20701 142 20707
* 163 142
= 20684 5273
refl 20709
law 20711
subst 20710 163 10126 10137 20712
= 1 20684
* 142 70
= 20682 20715
spec 8335 5 8336
spec 20716 142 20717
subst 20714 20709 20695 20718 20712
subst 20697 20709 20698 20713 20719
subst 20697 20698 20690 20708 20720
* 127 1178
* 142 9408
= 20723 1180
spec 7647 5 7648
refl 20722
law 20726
subst 20724 1178 8314 20725 20727
* 14305 1
* 142 1147
= 20729 20730
spec 8335 142 8336
spec 20731 5 20732
subst 20694 20722 20695 20728 20733
subst 20694 20695 20690 20721 20734
= 20687 9262
spec 7647 127 7648
refl 20686
law 20738
subst 20736 2288 3042 20737 20739
subst 20688 20692 20690 20735 20740
subst 20691 20686 20690 20741 20739
subst 20685 20698 20690 20708 20713
subst 20685 20690 20686 20742 20743
subst 20685 20686 1346 20689 20744
subst 20683 142 208 4077 20745
mp 20668 20681 20746
mp 20666 4077 20747
intro 20748
gen 20749
mp 20663 20665 20750
intro 20751
dne 20752
mp 1995 20660 20753
intro 20754
mp 459 4077 20755
intro 20756
gen 20757
mp 2386 4077 20758
intro 20759
dne 20760
intro 20761
intro 20762
gen 20763
gen 20764
gen 20765
mp 2397 20659 20766
intro 20767
* 2288 1
= 20769 161
imp 20770 89
all 20771
imp 20772 89
spec 20771 1 4077
= 20686 1
* 127 70
* 142 163
= 20777 1180
refl 20776
law 20779
subst 20778 70 5 4077 20780
* 1 1348
= 1 20777
= 20777 1
* 127 9262
* 142 10126
= 20786 1
* 1 529
* 5 2288
= 20789 59
spec 8322 17 8323
refl 20788
law 20792
subst 20790 529 1348 20791 20793
* 1320 17
spec 8317 17 8319
* 302 17
* 1178 127
= 20798 1320
refl 20797
law 20800
subst 20799 302 1320 8324 20801
= 1 20798
spec 8331 17 8337
subst 20803 20797 20785 20804 20801
subst 20787 20797 20795 20802 20805
subst 20787 20795 20788 20796 20806
subst 20787 20788 20782 20794 20807
subst 20778 70 9262 17468 20780
subst 20784 20785 20782 20808 20809
subst 20783 20776 20782 20810 20780
* 1348 1
= 20692 1
* 17 1320
= 20695 1
* 9262 127
* 10126 1
* 5 302
= 20817 20818
spec 85 17 8318
spec 20819 127 20820
* 70 127
= 20709 5228
refl 20822
law 20824
subst 20823 70 9262 17468 20825
= 1 20709
all 8331
spec 86 17 4077
spec 20828 1 20829
spec 20704 127 20830
subst 20827 20822 20814 20831 20825
subst 20815 20822 20816 20826 20832
subst 20815 20816 20782 20821 20833
* 17 302
= 20722 302
refl 20835
law 20837
subst 20836 302 1320 8324 20838
* 3042 1
* 127 1180
= 20840 20841
spec 20828 127 20829
spec 20842 1 20843
subst 20813 20835 20814 20839 20844
subst 20813 20814 20782 20834 20845
= 20686 64
refl 2383
law 20848
subst 20847 529 1348 20791 20849
subst 20775 20812 20782 20846 20850
subst 20775 20782 20776 20811 20851
subst 20775 20776 163 20781 20852
mp 2384 20774 20853
intro 20854
mp 20773 4077 20855
intro 20856
gen 20857
mp 1997 4077 20858
intro 20859
dne 20860
intro 20861
gen 20862
gen 20863
gen 20864
mp 2391 20768 20865
intro 20866
imp 549 2180
all 20868
imp 20869 89
imp 485 20870
imp 20871 89
imp 20872 89
imp 662 20873
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 9490 20878
= 25 142
imp 20880 89
all 20881
imp 20882 89
imp 20883 2376
all 20884
spec 2379 5 4077
spec 20885 5 20886
spec 20879 1 20887
mp 9382 20888 9429
gen 20889
gen 20890
mp 2382 20867 20891
intro 20892
= 25 258
imp 20894 89
all 20895
imp 20896 89
imp 20897 2376
all 20898
all 20899
imp 2379 20900
all 20901
= 25 0
imp 20903 89
all 20904
imp 20905 89
imp 20906 2376
all 20907
all 20908
ind 2379
imp 390 2170
all 20911
imp 20912 89
imp 92 20913
imp 20914 89
imp 20915 89
imp 485 20916
imp 20917 89
spec 2374 1 4077
imp 8145 89
all 20920
imp 20921 89
imp 390 390
imp 485 20923
all 20924
imp 20925 89
imp 20922 20926
imp 20927 89
imp 20928 89
imp 1998 20929
imp 20930 89
spec 2168 5 4077
mp 20906 20932 4077
subst 321 5 0 20933 6994
spec 2178 1 4077
subst 20931 0 5 20934 20935
mp 20918 20919 20936
intro 20937
intro 20938
gen 20939
gen 20940
mp 20909 20910 20941
imp 295 2133
= 303 17
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
imp 280 20948
imp 20949 89
imp 301 20950
imp 20951 89
imp 20943 20952
imp 20953 89
imp 20954 89
all 20955
spec 345 5 4705
imp 2367 89
all 20958
imp 20959 89
imp 2245 89
all 20961
imp 13509 2376
= 25 382
imp 20964 89
all 20965
imp 20966 89
imp 20967 2376
all 20968
spec 20969 1 4077
spec 20963 17 20970
= 7 725
imp 20972 89
all 20973
imp 20974 89
spec 468 127 4729
= 128 725
imp 20977 89
all 20978
imp 20979 89
spec 12823 258 12825
mp 20951 4077 4077
intro 20982
intro 20983
mp 20953 4077 20984
intro 20985
dne 20986
mp 301 20987 4856
mp 280 4077 4077
intro 20989
intro 20990
mp 20949 20988 20991
intro 20992
dne 20993
mp 280 20981 20994
mp 20980 20995 4077
mp 20975 20976 20996
mp 544 20971 20997
imp 386 2229
all 20999
imp 21000 89
imp 662 21001
imp 21002 89
imp 21003 89
imp 549 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
spec 21007 1 4077
= 17 127
imp 3380 21011
+ 1147 127
= 21013 142
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
imp 2287 21018
imp 21019 89
imp 3386 21020
imp 21021 89
imp 21012 21022
imp 21023 89
imp 386 485
imp 662 21025
all 21026
imp 21027 89
imp 549 21028
imp 21029 89
imp 21030 89
imp 390 21031
imp 21032 89
imp 21033 21006
imp 21024 21034
imp 1830 12233
= 11918 545
imp 21037 89
all 21038
imp 21039 89
imp 21040 89
imp 847 21041
imp 21042 89
imp 1836 21043
imp 21044 89
imp 21036 21045
imp 21046 89
imp 2022 485
imp 390 21048
all 21049
imp 21050 89
imp 386 21051
imp 21052 89
imp 21053 89
imp 485 21054
imp 21055 89
imp 2022 21025
all 21057
imp 21058 89
imp 549 21059
imp 21060 89
imp 21061 89
imp 386 21062
imp 21063 89
imp 21056 21064
imp 21047 21065
all 21066
imp 6789 2342
= 11962 127
imp 21069 89
all 21070
imp 21071 89
imp 21072 89
imp 1273 21073
imp 21074 89
imp 6682 21075
imp 21076 89
imp 21068 21077
imp 21078 89
imp 925 485
imp 390 21080
all 21081
imp 21082 89
imp 2022 21083
imp 21084 89
imp 21085 89
imp 485 21086
imp 21087 89
imp 925 2189
all 21089
imp 21090 89
imp 390 21091
imp 21092 89
imp 21093 89
imp 2022 21094
imp 21095 89
imp 21088 21096
imp 21079 21097
all 21098
all 21099
spec 2372 127 4077
spec 21100 17 21101
spec 21067 5 21102
spec 21035 1 21103
mp 2359 21104 4077
mp 2245 21105 4077
mp 2367 21010 21106
intro 21107
mp 21009 4077 21108
intro 21109
gen 21110
mp 20962 20998 21111
intro 21112
dne 21113
mp 20960 4077 21114
intro 21115
gen 21116
mp 20956 20957 21117
intro 21118
dne 21119
mp 2376 4077 21120
intro 21121
subst 20931 0 5 9737 20935
mp 20918 20919 21123
intro 21124
mp 2376 4077 21125
intro 21126
mp 3673 21122 21127
intro 21128
dne 21129
intro 21130
gen 21131
gen 21132
intro 21133
gen 21134
mp 20902 20942 21135
mp 2380 20893 21136
intro 21137
imp 549 21025
all 21139
imp 21140 89
imp 549 21141
imp 21142 89
imp 21143 89
imp 662 21144
imp 21145 89
imp 21146 21006
imp 386 2180
all 21148
imp 21149 89
imp 485 21150
imp 21151 89
imp 21152 89
imp 549 21153
imp 21154 89
imp 390 21025
all 21156
imp 21157 89
imp 549 21158
imp 21159 89
imp 21160 89
imp 485 21161
imp 21162 89
imp 21155 21163
all 21164
spec 2200 17 4077
spec 21165 127 21166
spec 21147 1 21167
= 1156 12795
imp 21169 89
all 21170
imp 21171 89
imp 21172 89
all 21173
imp 21174 89
= 5640 12347
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
all 21180
imp 21181 89
imp 21033 21146
imp 21182 21183
= 5709 12484
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 549 21048
all 21192
imp 21193 89
imp 386 21194
imp 21195 89
imp 21196 89
imp 662 21197
imp 21198 89
imp 21199 21056
imp 21191 21200
all 21201
= 1529 1644
imp 21203 89
all 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 662 21080
all 21210
imp 21211 89
imp 2022 21212
imp 21213 89
imp 21214 89
imp 390 21215
imp 21216 89
imp 21217 21088
imp 21209 21218
all 21219
all 21220
spec 2250 127 4077
spec 21221 5 21222
spec 21202 17 21223
spec 21184 1 21224
imp 3380 296
= 3400 142
imp 21227 89
all 21228
imp 21229 89
imp 21230 89
imp 2297 21231
imp 21232 89
imp 3386 21233
imp 21234 89
imp 21226 21235
imp 21236 89
= 4183 12347
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
all 21242
imp 21243 89
imp 21237 21244
spec 11813 127 11814
spec 21245 5 21246
mp 2359 21247 4077
mp 21175 21225 21248
mp 2245 21249 4077
mp 2237 21168 21250
intro 21251
intro 21252
gen 21253
gen 21254
gen 21255
gen 21256
mp 2373 21138 21257
intro 21258
imp 4024 89
all 21260
imp 10899 89
imp 280 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 326 21267
imp 21268 89
imp 2274 21269
imp 21270 89
imp 21271 89
all 21272
imp 21273 89
spec 2282 17 4077
spec 21274 5 21275
= 1179 11783
imp 21277 89
all 21278
imp 21279 89
imp 21280 89
all 21281
imp 21282 89
spec 21281 1 4077
+ 5 70
+ 127 7469
= 21285 21286
spec 2331 0 4077
= 1248 1
+ 163 17
= 21290 1
+ 142 7470
= 1 21292
= 21292 1
= 21292 143
refl 21286
law 21296
subst 21295 7469 0 7473 21297
subst 21294 7684 127 10309 21298
subst 21293 21286 127 21299 21297
imp 4868 89
imp 2341 3080
= 11842 545
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 2256 21307
imp 21308 89
imp 540 21309
imp 21310 89
imp 21302 21311
imp 21312 89
imp 21313 4014
imp 21301 21314
imp 3380 320
= 9409 382
imp 21317 89
imp 4909 21318
imp 21319 89
imp 21320 89
all 21321
imp 21322 89
imp 3386 21323
imp 21324 89
imp 21316 21325
imp 21326 89
imp 3380 4127
= 3400 382
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
imp 2297 21333
imp 21334 89
imp 3386 21335
imp 21336 89
imp 21328 21337
imp 21338 89
imp 21339 2299
imp 21327 21340
all 21341
= 2257 683
imp 21343 89
imp 2256 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 301 21349
imp 21350 89
imp 2252 21351
imp 21352 89
imp 295 13956
= 303 683
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
imp 280 21359
imp 21360 89
imp 301 21361
imp 21362 89
imp 21354 21363
imp 21364 89
= 281 382
imp 21365 21366
imp 21353 21367
all 21368
all 21369
spec 2327 127 4077
spec 21370 17 21371
spec 21342 1 21372
spec 21315 5 21373
mp 4024 21374 4077
mp 3436 21375 4077
subst 21291 127 21286 21300 21376
+ 9262 5
= 1 21290
= 21290 42
refl 331
law 21381
subst 21380 70 9262 17468 21382
subst 21379 331 21378 21383 21382
+ 5 9262
spec 11157 9262 11158
= 1248 25
refl 21285
law 21388
subst 21387 70 9262 17468 21389
subst 21289 21385 21378 21386 21390
subst 21289 21378 331 21384 21391
subst 21289 331 21286 21377 21392
mp 21287 21288 21393
intro 21394
mp 2333 21284 21395
intro 21396
mp 21283 4077 21397
intro 21398
gen 21399
mp 21261 21276 21400
intro 21401
dne 21402
intro 21403
gen 21404
gen 21405
gen 21406
mp 2340 21259 21407
intro 21408
imp 2341 295
= 9352 545
imp 21411 89
imp 2297 21412
imp 21413 89
imp 21414 89
all 21415
imp 21416 89
imp 540 21417
imp 21418 89
imp 21410 21419
imp 21420 89
imp 21313 2261
imp 21421 21422
imp 540 21423
imp 21339 2302
imp 21327 21425
imp 3386 21426
all 21427
imp 21366 89
imp 280 21429
imp 21430 89
imp 21365 21431
imp 21353 21432
imp 301 21433
all 21434
all 21435
spec 2321 127 4077
spec 21436 17 21437
spec 21428 5 21438
spec 21424 1 21439
mp 301 21440 4856
mp 2268 21441 4077
mp 314 21442 4077
mp 282 4077 4077
intro 21444
intro 21445
mp 284 21443 21446
intro 21447
dne 21448
mp 282 4077 21449
intro 21450
= 614 1
= 614 13
= 529 9262
subst 21454 17 0 4077 20080
subst 9433 3363 0 12697 21455
refl 281
law 21457
subst 21453 69 0 21456 21458
subst 21452 2 1 16639 21459
subst 21452 1 127 12290 21460
mp 282 4077 21461
intro 21462
mp 2392 21451 21463
intro 21464
dne 21465
intro 21466
intro 21467
gen 21468
gen 21469
gen 21470
gen 21471
mp 2328 21409 21472
intro 21473
mp 301 4843 4077
= 614 142
imp 21476 89
imp 2347 21477
imp 21478 89
+ 4900 1
= 21480 382
imp 21481 89
imp 4909 21482
imp 21483 89
imp 2342 89
imp 4939 21485
imp 12162 12191
imp 4905 21487
spec 4945 1 5013
spec 21488 17 21489
mp 4895 21490 4077
mp 12137 21491 4077
mp 2342 4077 4077
intro 21493
intro 21494
mp 21486 21492 21495
intro 21496
dne 21497
subst 21484 5 17 21498 4077
intro 21499
mp 12137 21500 12208
mp 2293 4077 21501
intro 21502
gen 21503
mp 12131 4077 21504
intro 21505
dne 21506
intro 21507
mp 12132 21508 12222
intro 21509
mp 2347 21510 12230
intro 21511
mp 540 12243 4077
mp 12135 21512 21513
intro 21514
mp 2258 21515 5054
intro 21516
mp 2256 21517 5062
intro 21518
mp 2261 21519 4077
mp 21479 4077 21520
intro 21521
gen 21522
mp 2263 21475 21523
intro 21524
dne 21525
intro 21526
intro 21527
intro 21528
gen 21529
gen 21530
gen 21531
gen 21532
mp 2322 21474 21533
intro 21534
= 545 208
imp 21536 89
all 21537
spec 251 142 4077
spec 11722 142 11723
mp 11716 21540 11728
intro 12206
intro 21542
mp 2292 4077 21543
intro 21544
dne 21545
mp 2287 21541 21546
mp 3386 21539 21547
= 142 17
imp 2303 89
imp 21549 21550
imp 21551 89
= 726 6
imp 21553 89
all 21554
imp 21555 89
* 208 142
+ 21557 127
= 21558 382
imp 21559 89
imp 21556 21560
imp 21561 89
+ 15246 5
= 21563 382
imp 21564 89
imp 188 21565
imp 21566 89
= 128 545
imp 21568 89
all 21569
imp 21570 89
= 8 382
imp 21572 89
all 21573
imp 21574 89
imp 21575 12177
imp 18234 21576
spec 229 142 4077
spec 21577 17 21578
+ 15250 17
= 21580 683
+ 58 142
= 21582 683
imp 21583 544
imp 21581 21584
imp 9195 21585
= 726 258
imp 21587 89
all 21588
imp 21589 89
* 183 5
+ 21591 127
= 21592 854
* 183 1
+ 21594 545
= 21595 854
imp 21596 219
imp 21593 21597
imp 21590 21598
all 21599
= 1563 725
imp 21601 89
all 21602
imp 21603 89
+ 4501 142
= 21605 887
= 751 887
imp 21607 219
imp 21606 21608
imp 21604 21609
all 21610
all 21611
= 733 1543
= 736 1543
imp 21614 219
imp 21613 21615
imp 731 21616
all 21617
all 21618
all 21619
= 733 1702
= 736 1702
imp 21622 219
imp 21621 21623
imp 731 21624
all 21625
all 21626
all 21627
all 21628
spec 745 382 4077
spec 21629 1 21630
spec 21620 5 21631
spec 21612 127 21632
spec 21600 17 21633
spec 21586 142 21634
mp 188 21635 4077
mp 21564 21636 4077
mp 21559 21637 4077
mp 9407 21579 21638
= 1563 183
imp 21640 89
all 21641
imp 21642 89
* 6 545
+ 21644 142
= 21645 683
+ 58 17
= 21647 683
imp 21648 21575
imp 21646 21649
imp 21643 21650
= 7709 258
imp 21652 89
all 21653
imp 21654 89
+ 21591 545
= 21656 854
+ 21594 127
= 21658 854
imp 21659 219
imp 21657 21660
imp 21655 21661
all 21662
= 5924 725
imp 21664 89
all 21665
imp 21666 89
+ 4501 382
= 21668 887
imp 21669 21608
imp 21667 21670
all 21671
all 21672
spec 21620 127 21631
spec 21673 5 21674
spec 21663 142 21675
spec 21651 17 21676
mp 21556 21677 4077
mp 21559 21678 4077
mp 21564 21679 4077
mp 21571 21639 21680
mp 21549 4077 21681
+ 21557 5
= 21558 21683
= 10299 42
imp 21685 21549
= 7635 13
imp 21687 4938
all 21688
spec 46 127 4077
spec 21689 5 21690
spec 21686 21557 21691
= 21645 1
= 683 1
= 21580 21647
subst 4127 142 17 21681 14384
refl 21563
law 21697
subst 21695 17 142 21696 21698
= 1 21580
subst 21700 21563 382 4077 21698
subst 21694 21563 21683 21699 21701
subst 21693 382 21683 21702 4077
mp 21684 21692 21703
mp 2303 21682 21704
intro 21705
intro 21706
mp 21564 4077 4077
intro 21708
intro 21709
mp 21566 4077 21710
intro 21711
dne 21712
mp 21564 21707 21713
intro 21714
mp 188 4077 4077
intro 21716
intro 21717
mp 21566 4077 21718
intro 21719
dne 21720
mp 188 21715 21721
intro 21722
+ 1320 17
= 21724 683
imp 21725 89
imp 8976 21726
imp 21727 89
subst 21728 545 208 4077 4077
mp 21567 21723 21729
intro 21730
mp 21559 4077 4077
intro 21732
intro 21733
mp 21561 4077 21734
intro 21735
dne 21736
mp 21559 21731 21737
intro 21738
mp 21556 4077 4077
intro 21740
intro 21741
mp 21561 4077 21742
intro 21743
dne 21744
mp 21556 21739 21745
intro 21746
+ 5273 142
= 21748 683
imp 21749 89
imp 9012 21750
imp 21751 89
subst 21752 545 208 4077 4077
mp 21562 21747 21753
mp 21552 4077 21754
intro 21755
gen 21756
mp 21538 21548 21757
intro 21758
dne 21759
intro 21760
intro 21761
gen 21762
gen 21763
gen 21764
gen 21765
gen 21766
gen 21767
mp 2315 21535 21768
intro 21769
= 281 142
imp 21771 89
imp 280 21772
imp 21773 89
imp 21774 89
all 21775
imp 21776 89
imp 21777 89
all 21778
imp 21779 89
imp 250 21780
spec 293 5 4077
spec 21781 1 21782
mp 250 21783 13491
imp 21261 89
imp 2302 89
all 21786
imp 21787 89
imp 540 21788
imp 21789 89
imp 11841 21790
imp 21791 89
imp 21792 89
all 21793
imp 21794 89
spec 21793 5 4077
imp 2261 21421
imp 2302 21327
all 21798
imp 21431 21353
all 21800
all 21801
spec 2272 127 4077
spec 21802 17 21803
spec 21799 5 21804
spec 21797 1 21805
mp 285 21806 4077
mp 2268 21796 21807
intro 21808
mp 21795 4077 21809
intro 21810
gen 21811
mp 287 4077 21812
intro 21813
dne 21814
mp 21785 4077 21815
intro 21816
gen 21817
mp 290 21784 21818
intro 21819
dne 21820
mp 2281 4077 21821
intro 21822
imp 206 12050
+ 12101 1
= 21825 17
imp 21826 89
imp 330 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
imp 250 21832
imp 21833 89
imp 21824 21834
imp 21835 89
spec 2279 0 4077
mp 21824 4077 12098
spec 9271 1 9272
mp 250 21839 4077
mp 4746 21840 13072
intro 21841
dne 21842
intro 21843
mp 21833 21838 21844
intro 21845
mp 21836 21837 21846
intro 21847
mp 2281 4077 21848
intro 21849
mp 207 21823 21850
intro 21851
dne 21852
gen 21853
gen 21854
mp 2283 21770 21855
intro 21856
= 246 183
imp 21858 89
all 21859
imp 21860 89
imp 201 250
imp 21861 21862
spec 9278 208 9279
spec 21863 17 21864
spec 11725 1 11726
mp 112 21866 4752
mp 256 21865 21867
mp 284 4077 20991
intro 21869
dne 21870
mp 280 21868 21871
mp 301 9273 21872
mp 4844 21873 9286
intro 21874
dne 21875
intro 21876
mp 2252 4077 21877
spec 2262 1 4077
mp 285 21879 4077
intro 21880
intro 21881
mp 2265 21878 21882
intro 21883
intro 21884
gen 21885
gen 21886
gen 21887
gen 21888
mp 2273 21857 21889
intro 21890
spec 2217 1 4077
spec 2216 5 21892
= 3470 4317
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
all 21898
imp 21899 89
+ 142 70
= 4256 21901
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
= 11746 4802
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
= 11621 1249
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
= 11746 1249
imp 21923 89
all 21924
imp 21925 89
imp 21926 89
all 21927
imp 21928 89
imp 21922 21929
imp 21915 21930
= 3926 1190
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
all 21936
imp 21937 89
imp 1188 11770
imp 21938 21939
all 21940
spec 1176 1 4077
spec 1175 5 21942
spec 21941 17 21943
spec 21931 0 21944
imp 21922 4809
spec 1200 1 4077
spec 1199 17 21947
spec 21946 5 21948
= 70 545
imp 21950 89
all 21951
imp 21952 89
imp 12346 21922
imp 21953 21954
= 302 382
imp 21956 89
all 21957
imp 21958 89
imp 1452 1188
imp 21959 21960
all 21961
spec 2227 1 4077
spec 2226 127 21963
spec 21962 17 21964
spec 21955 5 21965
mp 2234 4077 4077
intro 21967
intro 21968
mp 2236 4077 21969
intro 21970
dne 21971
mp 662 4077 4077
intro 21973
intro 21974
mp 2233 21972 21975
intro 21976
dne 21977
mp 662 21966 21978
mp 1155 21979 4077
mp 3478 21949 21980
mp 21908 21945 21981
spec 2017 1 4077
spec 2016 17 21983
mp 390 4077 4077
intro 21985
intro 21986
mp 2236 4077 21987
intro 21988
dne 21989
mp 390 21984 21990
mp 21900 21982 21991
mp 11578 21893 21992
mp 485 4077 21993
mp 662 4077 21978
imp 386 390
imp 549 21996
all 21997
imp 21998 89
imp 21953 21999
imp 22000 89
imp 22001 89
imp 11502 22002
mp 22001 4077 4077
intro 22004
intro 22005
mp 22003 4077 22006
intro 22007
dne 22008
mp 21998 4077 4077
intro 22010
intro 22011
mp 22000 22009 22012
intro 22013
dne 22014
spec 21997 1 22015
+ 545 69
= 22017 4317
imp 22018 89
all 22019
imp 22020 89
imp 22021 89
all 22022
imp 22023 89
spec 2216 127 21892
= 22017 21901
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
+ 382 163
= 22033 4802
imp 22034 89
all 22035
imp 22036 89
imp 22037 89
all 22038
imp 22039 89
= 22033 1249
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
imp 21922 22047
imp 22040 22048
+ 683 1178
= 22050 1190
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
all 22055
imp 22056 89
= 22050 1181
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
imp 1188 22064
imp 22057 22065
all 22066
spec 1175 127 21942
spec 22067 17 22068
spec 22049 0 22069
= 3470 12607
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
spec 21946 127 21948
= 70 382
imp 22079 89
all 22080
imp 22081 89
imp 12452 21922
imp 22082 22083
= 302 683
imp 22085 89
all 22086
imp 22087 89
imp 12332 1188
imp 22088 22089
all 22090
spec 2226 142 21963
spec 22091 17 22092
spec 22084 127 22093
mp 549 22094 4077
imp 12370 12432
spec 12494 127 12495
spec 22096 17 22097
mp 1372 22098 4077
mp 21182 22095 22099
mp 22077 22078 22100
mp 22032 22070 22101
mp 390 21984 4077
mp 21900 22102 22103
mp 22024 22025 22104
mp 662 22016 22105
mp 549 22106 4077
intro 22107
intro 22108
gen 22109
mp 2239 21995 22110
intro 22111
mp 2242 21994 22112
intro 22113
intro 22114
intro 22115
gen 22116
gen 22117
gen 22118
gen 22119
mp 2251 21891 22120
intro 22121
= 5709 11944
imp 22123 89
all 22124
imp 22125 89
imp 22126 89
all 22127
imp 22128 89
+ 545 1530
= 5786 22130
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
* 683 529
+ 545 22138
= 22139 11944
imp 22140 89
all 22141
imp 22142 89
spec 22135 69 4077
* 382 69
+ 142 22145
* 382 70
+ 127 22147
= 22146 22148
spec 22141 70 4077
= 22139 1
* 6596 5
+ 142 22152
* 8620 17
+ 545 22154
= 22155 1
+ 127 20537
* 8620 5
+ 142 22158
= 22159 1
* 1 5466
+ 22161 127
* 683 163
+ 142 22163
= 1 22164
= 22164 1
+ 127 22161
spec 10300 22161 10301
= 22164 143
= 22163 1
* 382 9262
* 683 10126
= 22172 1
* 1 6596
* 5 8620
= 22175 59
spec 18799 17 18800
refl 22174
law 22178
subst 22176 6596 5466 22177 22179
* 5310 17
* 1076 1
* 5 1444
= 22182 22183
spec 85 382 8318
spec 22184 17 22185
* 1364 17
* 1442 127
= 22188 1320
spec 18799 1 18800
refl 22187
law 22191
subst 22189 1364 5310 22190 22192
= 1 22188
* 1442 1
* 683 59
= 22195 22196
* 1528 1
* 854 59
= 22198 22199
all 22200
spec 86 382 4077
spec 22201 1 22202
spec 22197 17 22203
subst 22194 22187 22171 22204 22192
subst 22173 22187 22181 22193 22205
subst 22173 22181 22174 22186 22206
subst 22173 22174 22161 22180 22207
= 22163 1444
refl 22147
law 22210
subst 22209 70 9262 17468 22211
subst 22170 22171 22161 22208 22212
refl 22148
law 22214
subst 22169 22147 22161 22213 22215
subst 22166 22167 22162 22168 22216
subst 22165 22148 22162 22217 22215
= 22159 143
= 22158 1
* 5466 1
* 15041 5
= 22222 1
* 17 5310
* 127 1076
= 22225 1
* 9262 382
spec 20819 382 20820
* 70 382
* 163 683
= 22230 5451
refl 22229
law 22232
subst 22231 70 9262 17468 22233
= 1 22230
spec 20704 382 20830
subst 22235 22229 22224 22236 22233
subst 22226 22229 22227 22234 22237
subst 22226 22227 22161 22228 22238
* 17 1364
* 127 1442
= 22241 302
refl 22240
law 22243
subst 22242 1364 5310 22190 22244
* 15041 1
* 127 1444
= 22246 22247
spec 20828 382 20829
spec 22248 1 22249
subst 22223 22240 22224 22245 22250
subst 22223 22224 22161 22239 22251
= 22158 64
refl 20537
law 22254
subst 22253 6596 5466 22177 22255
subst 22220 22221 22161 22252 22256
refl 22157
law 22258
subst 22219 20537 22161 22257 22259
subst 22160 22167 22162 22168 22260
subst 22160 22162 22148 22218 22261
+ 142 64
= 5640 22263
= 1 8620
refl 6596
law 22266
subst 22265 6596 545 4077 22267
subst 22264 545 6596 22268 13304
subst 13301 22157 22148 22262 22269
subst 13327 1148 22148 22270 4077
+ 545 9262
= 22155 22272
refl 22153
law 22274
subst 22273 6596 545 4077 22275
subst 22156 1146 22148 22271 22276
* 5 5466
+ 22278 142
= 1 22155
+ 142 22278
spec 7636 22278 7637
= 22155 7634
= 22154 1
* 5466 5
* 15041 17
= 22286 1
* 17 1202
* 17 683
* 127 22289
= 22290 1
* 9260 382
= 20812 20835
spec 20705 17 20706
spec 22293 382 22294
* 69 382
* 529 683
= 22297 5451
refl 22296
law 22299
subst 22298 69 9260 20106 22300
= 1 22297
= 2383 20776
spec 20828 5 20829
spec 22303 382 22304
subst 22302 22296 22288 22305 22300
subst 22291 22296 22292 22301 22306
subst 22291 22292 22278 22295 22307
* 17 1362
* 127 6616
= 22310 302
spec 18799 5 18800
refl 22309
law 22313
subst 22311 1362 1202 22312 22314
spec 22248 5 22249
subst 22287 22309 22288 22315 22316
subst 22287 22288 22278 22308 22317
= 22154 9262
refl 22152
law 22320
subst 22319 6596 5466 22177 22321
subst 22284 22285 22278 22318 22322
subst 22283 22152 22278 22323 22275
subst 22156 22281 22279 22282 22324
subst 22280 22153 22279 22325 22275
= 22139 7634
= 22138 1
* 382 9260
* 683 1348
= 22330 1
* 5 6596
* 17 8620
= 22333 70
refl 22332
law 22335
subst 22334 6596 5466 22177 22336
* 1202 17
* 22289 1
* 17 1444
= 22339 22340
spec 20705 382 20706
spec 22341 17 22342
* 1362 17
* 6616 127
= 22345 1320
refl 22344
law 22347
subst 22346 1362 1202 22312 22348
= 1 22345
* 6616 1
* 683 70
= 22351 22352
spec 22201 5 22202
spec 22353 17 22354
subst 22350 22344 22329 22355 22348
subst 22331 22344 22338 22349 22356
subst 22331 22338 22332 22343 22357
subst 22331 22332 22278 22337 22358
= 22138 1444
refl 22145
law 22361
subst 22360 69 9260 20106 22362
subst 22328 22329 22278 22359 22363
refl 22146
law 22365
subst 22327 22145 22278 22364 22366
subst 22151 22281 22279 22282 22367
subst 22151 22279 22153 22326 22368
subst 22151 22153 22148 22277 22369
mp 22149 22150 22370
intro 22371
mp 22143 22144 22372
intro 22373
mp 22137 4077 22374
intro 22375
gen 22376
mp 1151 4077 22377
intro 22378
dne 22379
mp 22129 4077 22380
intro 22381
gen 22382
mp 1154 4077 22383
intro 22384
dne 22385
mp 11654 4077 22386
intro 22387
gen 22388
mp 2221 4077 22389
intro 22390
dne 22391
intro 22392
intro 22393
gen 22394
gen 22395
gen 22396
gen 22397
mp 2228 22122 22398
intro 22399
+ 127 161
= 1180 22401
imp 22402 89
all 22403
imp 22404 89
= 1180 161
imp 22406 89
all 22407
imp 22408 89
= 1147 8435
imp 22410 89
all 22411
imp 22412 89
imp 22413 14417
imp 12992 22414
= 1364 18
imp 22416 89
all 22417
imp 22418 89
imp 22419 17164
imp 13033 22420
all 22421
spec 2214 127 4077
spec 22422 17 22423
spec 22415 163 22424
= 163 163
spec 22407 5 4077
refl 163
law 22428
mp 22426 22427 22429
intro 22430
mp 22409 22425 22431
= 302 1248
spec 22403 1 4077
= 1178 1
= 1 22401
refl 1248
law 22437
subst 22436 1248 2008 4077 22438
+ 0 1178
= 1 22440
= 22440 1
+ 0 1320
spec 3 1320 4077
= 22440 2
refl 2008
law 22446
subst 22445 302 1320 8324 22447
subst 22442 22443 1320 22444 22448
subst 22441 2008 1320 22449 22447
subst 22435 1320 2008 22450 8324
subst 22435 2008 1248 22439 22451
mp 22433 22434 22452
intro 22453
mp 22405 22432 22454
mp 2222 4077 22455
intro 22456
gen 22457
mp 2011 4077 22458
intro 22459
dne 22460
mp 459 4077 22461
intro 22462
gen 22463
mp 2014 4077 22464
intro 22465
dne 22466
intro 22467
gen 22468
gen 22469
mp 2218 22400 22470
intro 22471
= 302 12824
imp 22473 89
all 22474
imp 22475 89
= 1180 18
imp 22477 89
all 22478
imp 22479 89
imp 22480 12021
imp 20096 22481
= 1147 18
imp 22483 89
all 22484
imp 22485 89
imp 22486 12992
imp 17640 22487
all 22488
spec 2209 17 4077
spec 22489 1 22490
spec 22482 5 22491
mp 2147 22492 4077
subst 12021 8 13 16883 4077
mp 22476 22493 22494
intro 22495
intro 22496
gen 22497
gen 22498
gen 22499
mp 2215 22472 22500
intro 22501
= 1147 127
imp 22503 89
all 22504
imp 22505 89
+ 2565 1
= 22507 142
imp 22508 89
all 22509
imp 22510 89
spec 102 142 4077
subst 13033 0 17 9286 22512
intro 22513
= 128 0
imp 22515 89
all 22516
imp 22517 89
spec 2168 17 4077
+ 0 142
= 12910 22520
imp 22521 89
all 22522
imp 22523 89
+ 0 5
= 8436 22525
imp 22526 89
all 22527
imp 22528 89
= 143 0
imp 22530 89
all 22531
imp 22532 89
imp 22529 22533
+ 644 1
= 22535 18
imp 22536 89
all 22537
imp 22538 89
imp 22539 13514
all 22540
spec 181 17 4077
spec 22541 0 22542
spec 22534 127 22543
= 22507 22520
imp 22545 89
all 22546
imp 22547 89
= 12910 2565
imp 22549 89
all 22550
imp 22551 89
= 12924 18461
imp 22553 89
all 22554
imp 22555 89
+ 18461 1
= 22557 5
imp 22558 89
all 22559
imp 22560 89
imp 22561 12936
imp 22556 22562
+ 0 127
spec 12951 2945 12952
spec 22563 22564 22565
= 3302 2945
= 12909 1
imp 22568 12936
spec 125 3302 4077
spec 22569 2945 22570
= 1 2565
spec 10300 17 10301
refl 2945
law 22574
subst 22572 2945 3302 22573 22575
mp 22567 22571 22576
mp 22552 22566 22577
= 143 22520
imp 22579 89
all 22580
imp 22581 89
= 22557 545
imp 22583 89
all 22584
imp 22585 89
imp 12958 22561
imp 22586 22587
+ 19225 1
= 22589 17
imp 22590 89
all 22591
imp 22592 89
= 22589 5
imp 22594 89
all 22595
imp 22596 89
imp 123 22597
imp 22593 22598
all 22599
spec 140 2945 4077
spec 22600 127 22601
spec 22588 22564 22602
mp 22511 22603 4077
= 127 22564
imp 5465 12958
spec 125 127 4077
spec 22606 22564 22607
= 1 22520
spec 3 127 4077
refl 22564
law 22611
subst 22609 22564 127 22610 22612
mp 22605 22608 22613
mp 22582 22604 22614
mp 22548 22578 22615
mp 22524 22544 22616
mp 22518 22519 22617
mp 295 22514 22618
intro 22619
= 12158 142
imp 22621 89
all 22622
imp 22623 89
= 22507 1145
imp 22625 89
all 22626
imp 22627 89
= 22557 6596
imp 22629 89
all 22630
imp 22631 89
= 9516 5
imp 22633 89
all 22634
imp 22635 89
imp 22636 22561
imp 22632 22637
spec 22600 1180 22601
spec 22638 127 22639
= 2945 1180
= 2565 1
imp 22642 22561
spec 125 2945 4077
spec 22643 1180 22644
= 1 1145
refl 1180
law 22647
subst 22646 1180 2945 4077 22648
mp 22641 22645 22649
mp 22628 22640 22650
= 9409 142
imp 22652 89
all 22653
imp 22654 89
= 12158 9408
imp 22656 89
all 22657
imp 22658 89
= 9516 8477
imp 22660 89
all 22661
imp 22662 89
+ 8477 1
= 22664 5
imp 22665 89
all 22666
imp 22667 89
imp 22668 22636
imp 22663 22669
+ 8620 1
= 22671 17
imp 22672 89
all 22673
imp 22674 89
= 22671 5
imp 22676 89
all 22677
imp 22678 89
imp 123 22679
imp 22675 22680
all 22681
spec 140 1180 4077
spec 22682 1178 22683
spec 22670 127 22684
= 6914 382
imp 22686 89
all 22687
imp 22688 89
= 9516 1362
imp 22690 89
all 22691
imp 22692 89
imp 123 22693
imp 22689 22694
= 6686 683
imp 22696 89
all 22697
imp 22698 89
+ 6616 1
= 22700 1442
imp 22701 89
all 22702
imp 22703 89
imp 123 22704
imp 22699 22705
all 22706
= 6701 127
imp 22708 89
all 22709
imp 22710 89
* 854 17
+ 22712 1
= 22713 163
imp 22714 89
all 22715
imp 22716 89
imp 123 22717
imp 22711 22718
all 22719
all 22720
spec 172 142 4077
spec 22721 142 22722
spec 22707 1 22723
spec 22695 5 22724
spec 107 142 4077
mp 9504 22725 22726
mp 219 22727 13577
mp 22659 22685 22728
= 1178 127
= 9408 1
imp 22731 22668
spec 125 1178 4077
spec 22732 127 22733
mp 22730 22734 4077
mp 22655 22729 22735
mp 22624 22651 22736
mp 22511 22620 22737
mp 22506 4077 22738
intro 22739
= 1364 142
imp 22741 89
all 22742
imp 22743 89
spec 22742 1 4077
= 12795 2565
+ 1 1362
= 22747 10299
= 1362 142
imp 22748 22749
+ 1 6616
= 22751 13
= 6616 5
imp 22752 22753
all 22754
spec 46 1147 4077
spec 22755 127 22756
spec 22750 142 22757
= 1363 1
+ 8477 1362
= 22760 1
* 382 150
= 22762 1
= 22762 1364
refl 16425
law 22765
subst 22764 25 5 4077 22766
subst 22763 1145 2565 4077 22767
= 1 22762
* 382 128
+ 8477 1364
= 22770 22771
* 683 8
+ 1442 1444
= 22773 22774
all 22775
spec 74 545 4077
spec 22776 17 22777
spec 22772 1 22778
subst 22769 16425 16426 22779 22766
subst 22761 16425 2565 22768 22780
= 1363 22747
= 1 8477
refl 9408
law 22784
subst 22783 9408 142 4077 22785
refl 12795
law 22787
subst 22782 142 9408 22786 22788
subst 22759 16426 2565 22781 22789
mp 22746 22758 22790
mp 22503 22745 22791
intro 22792
mp 22744 4077 22793
intro 22794
gen 22795
mp 122 4077 22796
intro 22797
dne 22798
mp 22506 4077 22799
intro 22800
mp 215 22740 22801
intro 22802
dne 22803
mp 22506 4077 22804
intro 22805
gen 22806
mp 16398 4077 22807
intro 22808
dne 22809
mp 20096 4077 22810
intro 22811
gen 22812
mp 458 4077 22813
intro 22814
dne 22815
intro 22816
intro 22817
gen 22818
gen 22819
gen 22820
mp 2210 22502 22821
intro 22822
mp 2185 4077 4077
intro 22824
intro 22825
mp 2187 4077 22826
intro 22827
dne 22828
mp 2184 22829 9575
intro 22830
dne 22831
mp 485 4077 22832
mp 2187 4077 21987
intro 22834
dne 22835
mp 390 4077 22836
imp 662 390
imp 549 22838
all 22839
imp 22840 89
imp 3460 22841
imp 22842 89
imp 22843 89
imp 11502 22844
mp 22843 4077 4077
intro 22846
intro 22847
mp 22845 4077 22848
intro 22849
dne 22850
mp 22840 4077 4077
intro 22852
intro 22853
mp 22842 22851 22854
intro 22855
dne 22856
spec 22839 1 22857
mp 662 22858 4077
mp 390 22859 4077
intro 22860
intro 22861
gen 22862
mp 2191 22837 22863
intro 22864
mp 2194 22833 22865
intro 22866
intro 22867
gen 22868
gen 22869
gen 22870
mp 2201 22823 22871
intro 22872
mp 102 4077 20643
mp 92 4077 8691
gen 14159
mp 2172 22875 22876
intro 22877
mp 2175 22874 22878
intro 22879
gen 22880
mp 2179 22873 22881
intro 22882
spec 228 0 4727
mp 2167 22884 4077
mp 112 22885 4752
intro 22886
gen 22887
mp 2169 22883 22888
intro 22889
intro 20363
intro 22891
gen 22892
intro 22893
gen 22894
gen 22895
mp 2164 22890 22896
intro 22897
imp 12992 1998
imp 21953 22899
spec 2151 1 4077
spec 2150 127 22901
spec 22900 17 22902
mp 662 22903 4077
mp 2222 22904 4077
mp 390 16376 22905
mp 485 22906 4077
intro 22907
intro 22908
gen 22909
intro 22910
intro 22911
gen 22912
gen 22913
gen 22914
mp 2159 22898 22915
intro 22916
= 8330 17
spec 22504 59 4077
* 545 69
= 22920 1
* 9408 5
= 22922 1
= 22922 64
refl 8329
law 22925
subst 22924 1178 127 4077 22926
subst 22923 302 17 4077 22927
= 1 22922
* 545 70
= 20531 22930
* 1362 1
* 382 59
= 22932 22933
all 22934
spec 86 142 4077
spec 22935 5 22936
spec 22931 1 22937
subst 22929 8329 8330 22938 22926
subst 22921 8329 17 22928 22939
mp 22918 22919 22940
intro 22941
mp 22506 4077 22942
intro 22943
gen 22944
mp 458 4077 22945
intro 22946
dne 22947
mp 20096 4077 22948
intro 22949
gen 22950
mp 458 4077 22951
intro 22952
dne 22953
intro 22954
intro 22955
gen 22956
gen 22957
gen 22958
mp 2152 22917 22959
intro 22960
= 10465 2105
imp 22962 89
all 22963
imp 22964 89
+ 2110 725
= 17 22966
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
imp 22965 22971
imp 22972 89
imp 22973 89
imp 2102 22974
imp 22975 89
imp 22976 89
imp 362 22977
imp 22978 89
imp 22979 89
all 22980
imp 22981 89
imp 22982 89
all 22983
imp 22984 89
imp 2794 2780
imp 22986 89
imp 22987 89
imp 362 22988
imp 22989 89
imp 22990 89
all 22991
imp 22992 89
imp 22993 89
all 22994
imp 22995 89
imp 2895 119
imp 22996 22997
= 726 5351
imp 22999 89
all 23000
imp 23001 89
+ 5356 142
= 17 23003
imp 23004 89
all 23005
imp 23006 89
imp 23007 89
imp 23002 23008
imp 23009 89
imp 23010 89
imp 16731 23011
imp 23012 89
imp 23013 89
imp 362 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 16742 119
imp 23022 23023
all 23024
imp 18106 1430
imp 23026 89
imp 23027 89
imp 362 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 18117 119
imp 23036 23037
all 23038
all 23039
spec 2094 127 4077
spec 23040 183 23041
spec 23025 1 23042
spec 22998 6 23043
mp 2130 23044 4077
imp 386 6262
all 23046
= 995 2766
imp 23048 89
all 23049
imp 23050 89
+ 2771 258
= 17 23052
imp 23053 89
all 23054
imp 23055 89
imp 23056 89
imp 23051 23057
imp 23058 89
imp 23059 89
imp 2794 23060
imp 23061 89
imp 23062 89
imp 362 23063
imp 23064 89
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
all 23069
imp 23070 89
imp 23047 23071
imp 17026 23072
imp 957 5660
all 23074
all 23075
imp 23076 1008
imp 23077 89
imp 23078 89
imp 362 23079
imp 23080 89
imp 23081 89
all 23082
imp 23083 89
imp 23084 89
all 23085
imp 23086 89
imp 2024 23087
imp 15467 23088
all 23089
spec 1023 127 4077
spec 23090 17 23091
spec 23073 5 23092
mp 2089 23093 4077
mp 1464 23094 4077
mp 22985 23045 23095
intro 23096
mp 2132 4077 23097
imp 2102 5118
imp 23099 89
imp 23100 89
imp 362 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
spec 22998 5 23043
mp 2130 23110 4077
imp 23047 89
imp 23112 2895
imp 17026 23113
imp 23076 977
imp 23115 89
imp 23116 89
imp 362 23117
imp 23118 89
imp 23119 89
all 23120
imp 23121 89
imp 23122 89
all 23123
imp 23124 89
imp 2026 23125
imp 15467 23126
all 23127
spec 992 127 4077
spec 23128 17 23129
spec 23114 5 23130
mp 2089 23131 4077
mp 2064 23132 4077
mp 23109 23111 23133
intro 23134
mp 2134 23098 23135
intro 23136
intro 23137
intro 23138
gen 23139
gen 23140
gen 23141
gen 23142
mp 2143 22961 23143
intro 23144
imp 2130 119
imp 23109 23146
all 23147
all 23148
imp 2093 23149
all 23150
imp 15198 5162
imp 23152 89
imp 23153 89
imp 362 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
imp 15209 119
imp 23162 23163
all 23164
all 23165
ind 2093
imp 15662 206
spec 2047 17 4077
spec 23168 1 23169
mp 15209 23170 4077
subst 2133 1 0 23171 4690
spec 23168 5 23169
mp 23162 23173 4077
subst 2304 0 1 23172 23174
intro 23175
intro 23176
gen 23177
gen 23178
mp 23166 23167 23179
imp 23047 18561
imp 23112 2304
imp 23182 89
imp 23181 23183
imp 23184 89
imp 23185 89
imp 17026 23186
imp 23187 89
imp 23188 89
all 23189
imp 18516 209
imp 18517 119
imp 23192 89
imp 23191 23193
imp 23194 89
imp 23195 89
imp 19213 23196
imp 23197 89
imp 23198 89
all 23199
imp 23200 89
imp 2895 23201
imp 925 1462
all 23203
imp 23204 209
imp 23204 89
imp 23206 119
imp 23207 89
imp 23205 23208
imp 23209 89
imp 23210 89
imp 18117 23211
imp 23212 89
imp 23213 89
all 23214
imp 23215 89
imp 23125 23216
all 23217
spec 2077 127 4077
spec 23218 17 23219
spec 23202 5 23220
mp 23109 23221 4077
imp 19625 89
imp 23223 89
imp 19213 23224
imp 23225 89
imp 23226 89
all 23227
imp 18831 209
imp 18832 119
imp 23230 89
imp 23229 23231
imp 23232 89
imp 23233 89
imp 18829 23234
imp 23235 89
imp 23236 89
all 23237
imp 23238 89
imp 16742 23239
imp 15922 1308
imp 23241 89
imp 23242 89
imp 362 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 15949 209
imp 15951 119
imp 23253 89
imp 23252 23254
imp 23255 89
imp 23256 89
imp 23251 23257
imp 23258 89
imp 23259 89
all 23260
imp 23261 89
imp 16076 23262
all 23263
spec 2077 142 4077
spec 23264 127 23265
spec 23240 5 23266
mp 22996 23267 4077
mp 19625 4077 19737
intro 23269
dne 23270
mp 18517 23271 4077
subst 296 17 1 23272 4266
imp 18490 1902
imp 23274 89
imp 23275 89
imp 362 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 23281 89
all 23282
imp 23283 89
imp 18818 1875
imp 23285 89
imp 23286 89
imp 362 23287
imp 23288 89
imp 23289 89
all 23290
imp 23291 89
imp 23292 89
all 23293
imp 23294 89
imp 18829 2304
imp 23295 23296
imp 19991 119
imp 19665 23298
all 23299
spec 23300 5 4077
spec 23297 1 23301
mp 23284 23302 4077
mp 19213 23303 4077
subst 2304 1 17 23273 23304
imp 18516 19335
imp 18517 2303
imp 23307 89
imp 23306 23308
mp 23307 4077 4077
intro 23310
intro 23311
mp 23309 4077 23312
intro 23313
dne 23314
mp 18517 23315 4077
subst 5465 5 17 23305 23316
mp 4889 4077 23317
intro 23318
mp 19625 4077 19837
intro 23320
dne 23321
mp 18516 23322 4077
subst 296 17 208 23323 4266
= 183 208
subst 23325 5 1 23304 14381
subst 11156 208 17 23324 23326
mp 23306 4077 4077
intro 23328
intro 23329
mp 23309 4077 23330
intro 23331
dne 23332
mp 18516 23333 4077
subst 5465 6 17 23327 23334
mp 4889 4077 23335
intro 23336
mp 18517 23319 23337
intro 23338
dne 23339
intro 23340
mp 23223 4077 4077
intro 23342
intro 23343
mp 23225 4077 23344
intro 23345
dne 23346
mp 23223 23341 23347
intro 23348
mp 19213 4077 4077
intro 23350
intro 23351
mp 23225 4077 23352
intro 23353
dne 23354
mp 19213 23349 23355
intro 23356
mp 23226 23357 4077
mp 4889 4077 23358
intro 23359
gen 23360
mp 23228 23268 23361
intro 23362
dne 23363
intro 23364
mp 23185 4077 4077
intro 23366
intro 23367
mp 23187 4077 23368
intro 23369
dne 23370
mp 23185 23365 23371
intro 23372
mp 17026 4077 4077
intro 23374
intro 23375
mp 23187 4077 23376
intro 23377
dne 23378
mp 17026 23373 23379
intro 23380
mp 23188 23381 4077
mp 37 4077 23382
intro 23383
gen 23384
mp 23190 23222 23385
intro 23386
dne 23387
intro 23388
intro 23389
gen 23390
gen 23391
intro 23392
gen 23393
mp 23151 23180 23394
gen 23395
mp 2095 23145 23396
intro 23397
imp 23190 89
imp 18516 16649
imp 18517 4939
imp 23401 89
imp 23400 23402
imp 23403 89
imp 23404 89
imp 19213 23405
imp 23406 89
imp 23407 89
all 23408
imp 23409 89
s 9080
= 7 23411
imp 23412 89
all 23413
imp 23414 89
* 1 23411
+ 23416 5
= 127 23417
imp 23418 89
all 23419
imp 23420 89
imp 23421 89
imp 23415 23422
imp 23423 89
imp 23424 89
all 23425
= 545 374
imp 23427 89
all 23428
imp 23429 89
imp 23430 89
imp 372 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
all 23436
spec 518 5 4077
spec 23437 1 23438
spec 516 127 23439
imp 18831 20661
imp 18832 5465
imp 23442 89
imp 23441 23443
imp 23444 89
imp 23445 89
imp 18829 23446
imp 23447 89
imp 23448 89
all 23449
imp 23450 89
spec 23449 1 4077
= 142 355
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
imp 353 23457
imp 23458 89
= 382 374
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 372 23464
imp 23465 89
= 382 405
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
imp 403 23471
imp 23472 89
imp 2704 23473
= 382 419
imp 23475 89
all 23476
imp 23477 89
imp 23478 89
imp 418 23479
imp 23480 89
imp 2706 23481
imp 23482 89
imp 23474 23483
imp 23484 89
imp 23466 23485
imp 1468 23486
all 23487
all 23488
= 184 1486
imp 23490 89
all 23491
imp 23492 89
+ 1491 17
= 142 23494
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
imp 23493 23499
imp 23500 89
imp 23501 89
imp 23489 23502
imp 23503 89
imp 23504 89
imp 23459 23505
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
spec 19211 17 4077
= 246 9939
imp 23512 89
all 23513
imp 23514 89
* 1 9939
+ 23516 0
= 127 23517
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
imp 23515 23522
imp 23523 89
* 397 142
s 23525
= 396 23526
imp 23527 89
all 23528
imp 23529 89
* 1 23526
+ 23531 6
= 545 23532
imp 23533 89
all 23534
imp 23535 89
imp 23536 89
imp 23530 23537
imp 23538 89
imp 1474 23539
= 7 23526
imp 23541 89
all 23542
imp 23543 89
+ 23531 5
= 545 23545
imp 23546 89
all 23547
imp 23548 89
imp 23549 89
imp 23544 23550
imp 23551 89
imp 1476 23552
imp 23553 89
imp 23540 23554
imp 23555 89
imp 911 23556
imp 1273 23557
all 23558
all 23559
imp 23560 23425
imp 23561 89
imp 23562 89
imp 23524 23563
imp 23564 89
spec 23508 5 4077
mp 23524 4077 4077
= 829 1800
imp 23568 89
all 23569
imp 23570 89
= 7 561
imp 23572 89
all 23573
imp 23574 89
* 1 561
+ 23576 5
= 382 23577
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
imp 23575 23582
imp 23583 89
* 994 545
s 23585
= 396 23586
imp 23587 89
all 23588
imp 23589 89
* 1 23586
+ 23591 6
= 382 23592
imp 23593 89
all 23594
imp 23595 89
imp 23596 89
imp 23590 23597
imp 23598 89
imp 19718 23599
= 7 23586
imp 23601 89
all 23602
imp 23603 89
+ 23591 5
= 382 23605
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
imp 23604 23610
imp 23611 89
imp 19720 23612
imp 23613 89
imp 23600 23614
imp 23615 89
imp 23584 23616
imp 23571 23617
* 397 382
s 23619
= 396 23620
imp 23621 89
all 23622
imp 23623 89
* 1 23620
+ 23625 6
= 683 23626
imp 23627 89
all 23628
imp 23629 89
imp 23630 89
imp 23624 23631
imp 23632 89
imp 5653 23633
= 7 23620
imp 23635 89
all 23636
imp 23637 89
+ 23625 5
= 683 23639
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
imp 23638 23644
imp 23645 89
imp 5655 23646
imp 23647 89
imp 23634 23648
imp 23649 89
imp 692 23650
imp 5345 23651
all 23652
spec 23653 5 4077
spec 23618 1 23654
= 6686 1564
imp 23656 89
all 23657
imp 23658 89
= 6701 5
imp 23660 89
all 23661
imp 23662 89
imp 23663 8976
imp 4949 23664
spec 9200 382 9201
spec 23665 953 23666
mp 1273 23667 4077
spec 117 382 4077
mp 23659 23668 23669
mp 2099 23655 23670
mp 911 23671 4077
intro 23672
intro 23673
gen 23674
gen 23675
mp 23560 4077 23676
mp 23424 23677 4077
intro 23678
mp 23562 23567 23679
intro 23680
mp 23565 23566 23681
intro 23682
mp 23510 23511 23683
intro 23684
mp 19213 4077 23685
* 2103 17
s 23687
= 396 23688
imp 23689 89
all 23690
imp 23691 89
* 1 23688
+ 23693 6
= 127 23694
imp 23695 89
all 23696
imp 23697 89
imp 23698 89
imp 23692 23699
imp 23700 89
= 726 23688
imp 23702 89
all 23703
imp 23704 89
+ 23693 142
= 127 23706
imp 23707 89
all 23708
imp 23709 89
imp 23710 89
imp 23705 23711
imp 23712 89
* 2764 127
s 23714
= 1563 23715
imp 23716 89
all 23717
imp 23718 89
* 1 23715
+ 23720 545
= 142 23721
imp 23722 89
all 23723
imp 23724 89
imp 23725 89
imp 23719 23726
imp 23727 89
= 7 23715
imp 23729 89
all 23730
imp 23731 89
+ 23720 5
= 142 23733
imp 23734 89
all 23735
imp 23736 89
imp 23737 89
imp 23732 23738
imp 23739 89
imp 23740 5465
imp 23728 23741
* 5349 142
s 23743
= 184 23744
imp 23745 89
all 23746
imp 23747 89
* 1 23744
+ 23749 17
= 545 23750
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
imp 23748 23755
imp 23756 89
= 7 23744
imp 23758 89
all 23759
imp 23760 89
+ 23749 5
= 545 23762
imp 23763 89
all 23764
imp 23765 89
imp 23766 89
imp 23761 23767
imp 23768 89
imp 23769 119
imp 23757 23770
all 23771
= 184 561
imp 23773 89
all 23774
imp 23775 89
+ 23576 17
= 382 23777
imp 23778 89
all 23779
imp 23780 89
imp 23781 89
imp 23776 23782
imp 23783 89
imp 23584 119
imp 23784 23785
all 23786
all 23787
= 683 631
imp 23789 89
all 23790
imp 23791 89
imp 23792 89
imp 629 23793
imp 23794 89
= 683 781
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
imp 780 23800
imp 23801 89
imp 23802 119
imp 23795 23803
all 23804
all 23805
all 23806
spec 794 17 4077
spec 23807 5 23808
spec 23788 725 23809
spec 23772 127 23810
spec 23742 208 23811
mp 23713 23812 4077
imp 18516 23701
= 7 23688
imp 23815 89
all 23816
imp 23817 89
+ 23693 5
= 127 23819
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
imp 23818 23824
imp 23825 89
imp 18517 23826
imp 23827 89
imp 23814 23828
= 1563 727
imp 23830 89
all 23831
imp 23832 89
= 7709 953
imp 23834 89
all 23835
imp 23836 89
* 953 127
s 23838
= 7 23839
imp 23840 89
all 23841
imp 23842 89
* 1 23839
+ 23844 5
= 142 23845
imp 23846 89
all 23847
imp 23848 89
imp 23849 89
imp 23843 23850
imp 23851 89
= 396 23715
imp 23853 89
all 23854
imp 23855 89
+ 23720 6
= 142 23857
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
imp 23856 23862
imp 23863 89
imp 18831 23864
imp 18832 23740
imp 23866 89
imp 23865 23867
imp 23868 89
imp 23852 23869
imp 23837 23870
imp 2099 23557
all 23872
spec 23873 142 4077
spec 23871 1 23874
spec 107 725 4077
mp 23833 23875 23876
mp 23424 23877 4077
mp 23814 4077 4077
intro 23879
intro 23880
mp 23829 23878 23881
intro 23882
dne 23883
mp 18516 23884 4077
mp 23701 23813 23885
intro 23886
mp 23400 4077 23887
spec 23742 1 23811
mp 23713 23889 4077
mp 23827 4077 4077
intro 23891
intro 23892
mp 23829 23878 23893
intro 23894
dne 23895
mp 18517 23896 4077
mp 23826 23890 23897
intro 23898
mp 23401 23888 23899
intro 23900
mp 23404 23686 23901
intro 23902
mp 23407 23452 23903
intro 23904
mp 23451 4077 23905
intro 23906
gen 23907
mp 23426 23440 23908
intro 23909
dne 23910
intro 23911
mp 976 4077 4077
intro 23913
intro 23914
mp 978 4077 23915
intro 23916
dne 23917
mp 976 23912 23918
intro 23919
mp 960 4077 4077
intro 23921
intro 23922
mp 978 4077 23923
intro 23924
dne 23925
mp 960 23920 23926
intro 23927
mp 979 4077 4077
intro 23929
intro 23930
mp 981 4077 23931
intro 23932
dne 23933
mp 979 23928 23934
intro 23935
mp 362 4077 4077
intro 23937
intro 23938
mp 981 4077 23939
intro 23940
dne 23941
mp 362 23936 23942
intro 23943
mp 982 23944 4077
mp 23410 4077 23945
intro 23946
gen 23947
mp 984 4077 23948
intro 23949
dne 23950
mp 23399 4077 23951
intro 23952
gen 23953
mp 987 4077 23954
intro 23955
dne 23956
intro 23957
gen 23958
gen 23959
gen 23960
mp 2078 23398 23961
intro 23962
= 726 9939
imp 23964 89
all 23965
imp 23966 89
+ 23516 142
= 127 23968
imp 23969 89
all 23970
imp 23971 89
imp 23972 89
imp 23967 23973
imp 23974 89
= 7 9939
imp 23976 89
all 23977
imp 23978 89
+ 23516 5
= 127 23980
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
imp 23979 23985
imp 23986 89
imp 23987 4939
imp 23975 23988
= 184 10003
imp 23990 89
all 23991
imp 23992 89
* 1 10003
+ 23994 17
= 142 23995
imp 23996 89
all 23997
imp 23998 89
imp 23999 89
imp 23993 24000
imp 24001 89
= 7 10003
imp 24003 89
all 24004
imp 24005 89
+ 23994 5
= 142 24007
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
imp 24006 24012
imp 24013 89
imp 24014 119
imp 24002 24015
all 24016
= 382 631
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 629 24022
imp 24023 89
= 382 781
imp 24025 89
all 24026
imp 24027 89
imp 24028 89
imp 780 24029
imp 24030 89
imp 24031 119
imp 24024 24032
all 24033
all 24034
all 24035
spec 794 5 4077
spec 24036 1 24037
spec 792 0 24038
spec 24017 17 24039
spec 23989 0 24040
mp 1232 24041 4077
mp 362 24042 4077
intro 24043
mp 1232 4077 4077
intro 24045
intro 24046
mp 2035 4077 24047
intro 24048
dne 24049
mp 1232 24044 24050
intro 24051
mp 2034 4077 4077
intro 24053
intro 24054
mp 2035 4077 24055
intro 24056
dne 24057
mp 2034 24052 24058
intro 24059
mp 2036 4077 4077
intro 24061
intro 24062
mp 2038 4077 24063
intro 24064
dne 24065
mp 2036 24060 24066
intro 24067
mp 2038 4077 23939
intro 24069
dne 24070
mp 362 24068 24071
intro 24072
mp 2039 24073 4077
mp 295 4077 24074
intro 24075
gen 24076
mp 2041 4077 24077
intro 24078
dne 24079
mp 320 4077 24080
intro 24081
gen 24082
mp 2044 4077 24083
intro 24084
dne 24085
intro 24086
gen 24087
gen 24088
mp 2048 23963 24089
intro 24090
= 1179 3927
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
+ 17 7470
= 24099 2008
imp 24100 89
all 24101
imp 24102 89
spec 24096 0 4077
+ 5 7469
= 24105 4317
spec 24101 1 4077
= 24099 1
+ 0 163
= 1 24109
= 24109 1
+ 0 9262
spec 3 9262 4077
= 24109 2
refl 4317
law 24115
subst 24114 70 9262 17468 24116
subst 24111 24112 9262 24113 24117
subst 24110 4317 9262 24118 24116
subst 18396 9262 4317 24119 17468
subst 2304 70 4317 24120 18409
= 24099 25
refl 24105
law 24123
subst 24122 7469 0 7473 24124
subst 24108 9971 5 11164 24125
subst 24108 5 4317 24121 24126
mp 24106 24107 24127
intro 24128
mp 24103 24104 24129
intro 24130
mp 24098 4077 24131
intro 24132
gen 24133
mp 1997 4077 24134
intro 24135
dne 24136
intro 24137
gen 24138
gen 24139
mp 2018 24091 24140
intro 24141
intro 8967
intro 24143
mp 1990 4077 24144
intro 24145
dne 24146
mp 1984 10397 24147
mp 10396 24148 10399
intro 24149
spec 1993 5 4077
mp 20922 24151 20377
mp 1998 24152 4077
mp 3617 24150 24153
intro 24154
intro 24155
mp 2000 4077 24156
mp 2506 4077 4077
intro 24158
intro 24159
mp 2508 4077 24160
intro 24161
dne 24162
spec 2505 1 24163
mp 390 24164 4077
mp 1985 24165 4077
subst 390 1 17 24166 4077
mp 459 4077 24167
intro 24168
dne 24169
intro 24170
intro 24171
gen 24172
intro 24173
mp 2001 24157 24174
intro 24175
intro 24176
gen 24177
gen 24178
mp 2007 24142 24179
intro 24180
imp 13675 1580
imp 24182 89
imp 24183 89
imp 362 24184
imp 24185 89
imp 24186 89
all 24187
imp 24188 89
imp 24189 89
all 24190
imp 24191 89
imp 1319 4191
imp 24192 24193
imp 23047 24194
= 12425 1663
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
all 24200
imp 24201 89
imp 3771 24202
imp 14468 24203
imp 18516 24204
all 24205
imp 1105 5800
imp 6261 24207
imp 23204 24208
all 24209
all 24210
mp 1972 4077 4077
intro 24212
intro 24213
mp 1974 4077 24214
intro 24215
dne 24216
mp 1527 4077 4077
intro 24218
intro 24219
mp 1971 24217 24220
intro 24221
dne 24222
spec 1526 127 24223
spec 24211 17 24224
spec 24206 5 24225
spec 24195 1 24226
intro 24227
gen 24228
gen 24229
gen 24230
gen 24231
mp 1980 24181 24232
intro 24233
imp 2099 1414
all 24235
all 24236
imp 24237 5118
imp 24238 89
imp 24239 89
imp 1043 24240
imp 24241 89
imp 24242 89
all 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 5140 1452
imp 24248 24249
all 24250
all 24251
imp 1456 24252
all 24253
imp 5192 5162
imp 24255 89
imp 24256 89
imp 1043 24257
imp 24258 89
imp 24259 89
all 24260
imp 24261 89
imp 24262 89
all 24263
imp 24264 89
imp 5184 1381
imp 24265 24266
all 24267
all 24268
ind 1456
spec 8160 5 8161
mp 24265 24271 4077
subst 321 5 51 24272 6994
= 12425 1445
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
all 24278
imp 24279 89
spec 1257 142 4077
spec 24280 51 24281
subst 24202 51 5 24273 24282
subst 12321 51 1 5208 24283
intro 24284
intro 24285
gen 24286
gen 24287
mp 24269 24270 24288
imp 1594 1929
imp 24290 89
imp 24291 89
imp 1043 24292
imp 24293 89
imp 24294 89
all 24295
imp 24296 89
imp 24297 89
all 24298
imp 24299 89
imp 24300 5325
imp 24301 89
imp 24302 89
all 24303
imp 2760 1559
all 24305
all 24306
imp 24307 2884
imp 24308 89
imp 24309 89
imp 1043 24310
imp 24311 89
imp 24312 89
all 24313
imp 24314 89
imp 24315 89
all 24316
imp 24317 89
imp 1889 5261
imp 24319 89
imp 24320 89
imp 1043 24321
imp 24322 89
imp 24323 89
all 24324
imp 24325 89
imp 24326 89
all 24327
imp 24328 89
imp 24329 5312
imp 24330 89
imp 24331 89
all 24332
imp 24333 89
imp 24318 24334
spec 5460 17 5461
spec 24335 5 24336
mp 24248 24337 4077
+ 545 1752
= 24339 1755
imp 24340 89
all 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
+ 382 5827
= 24347 5839
imp 24348 89
all 24349
imp 24350 89
imp 24351 89
all 24352
imp 24353 89
subst 296 17 5273 4077 4266
* 127 854
+ 24356 5829
= 5908 24357
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
all 24362
imp 24363 89
subst 3080 127 1202 4077 16763
+ 854 1752
+ 683 1754
= 24366 24367
imp 24368 89
all 24369
imp 24370 89
imp 24371 89
all 24372
imp 24373 89
+ 142 5827
= 24375 5830
imp 24376 89
all 24377
imp 24378 89
imp 24379 89
all 24380
imp 24381 89
+ 887 5827
= 24383 5839
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
* 142 887
+ 24391 5827
= 24392 6618
imp 24393 89
all 24394
imp 24395 89
imp 24396 89
all 24397
imp 24398 89
imp 24390 24399
imp 24382 24400
+ 545 5857
+ 142 5859
= 24402 24403
imp 24404 89
all 24405
imp 24406 89
imp 24407 89
all 24408
imp 24409 89
+ 1382 5857
+ 161 5859
= 24411 24412
imp 24413 89
all 24414
imp 24415 89
imp 24416 89
all 24417
imp 24418 89
imp 5876 24419
imp 24410 24420
all 24421
+ 382 6202
+ 142 6204
= 24423 24424
imp 24425 89
all 24426
imp 24427 89
imp 24428 89
all 24429
imp 24430 89
+ 8477 6202
+ 161 6204
= 24432 24433
imp 24434 89
all 24435
imp 24436 89
imp 24437 89
all 24438
imp 24439 89
imp 6212 24440
imp 24431 24441
all 24442
all 24443
+ 545 6219
+ 142 6221
= 24445 24446
imp 24447 89
all 24448
imp 24449 89
imp 24450 89
all 24451
imp 24452 89
+ 1382 6219
+ 161 6221
= 24454 24455
imp 24456 89
all 24457
imp 24458 89
imp 24459 89
all 24460
imp 24461 89
imp 6229 24462
imp 24453 24463
all 24464
all 24465
all 24466
spec 1397 683 4077
spec 24467 5 24468
spec 24444 1 24469
spec 24422 382 24470
spec 24401 545 24471
imp 5923 1875
imp 24473 89
imp 24474 89
imp 1043 24475
imp 24476 89
imp 24477 89
all 24478
imp 24479 89
imp 24480 89
all 24481
imp 24482 89
= 24375 5839
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 5400 24490
imp 24483 24491
imp 5981 5511
imp 24493 89
imp 24494 89
imp 1043 24495
imp 24496 89
imp 24497 89
all 24498
imp 24499 89
imp 24500 89
all 24501
imp 24502 89
imp 5546 5876
imp 24503 24504
all 24505
spec 24506 5 4077
spec 24492 1 24507
mp 1913 24508 4077
mp 5272 24509 4077
mp 1949 24472 24510
mp 24374 24511 4077
subst 24364 1202 127 24365 24512
subst 24354 5273 17 24355 24513
intro 24514
mp 5324 24515 5473
intro 24516
mp 5272 24517 5567
intro 24518
mp 5327 24519 4077
mp 24346 4077 24520
intro 24521
gen 24522
mp 5329 5464 24523
intro 24524
dne 24525
intro 24526
mp 24301 4077 5470
intro 24528
dne 24529
mp 5324 24527 24530
intro 24531
mp 24300 4077 4077
intro 24533
intro 24534
mp 24301 4077 24535
intro 24536
dne 24537
mp 24300 24532 24538
intro 24539
mp 24302 24540 4077
mp 21209 4077 24541
intro 24542
gen 24543
mp 24304 24338 24544
intro 24545
dne 24546
intro 24547
intro 24548
gen 24549
gen 24550
intro 24551
gen 24552
mp 24254 24289 24553
intro 24554
gen 24555
gen 24556
gen 24557
mp 1461 24234 24558
intro 24559
+ 2288 1362
= 24561 1384
imp 24562 89
all 24563
imp 24564 89
imp 24565 89
all 24566
imp 24567 89
+ 2288 1364
= 1383 24569
imp 24570 89
all 24571
imp 24572 89
imp 24573 89
all 24574
imp 24575 89
+ 3815 1442
+ 4900 1444
= 24577 24578
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
all 24583
imp 24584 89
+ 4900 1442
= 24586 1445
imp 24587 89
all 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
= 24577 1445
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
all 24598
imp 24599 89
imp 24593 24600
imp 24585 24601
+ 2533 1528
= 24603 1644
imp 24604 89
all 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
= 24603 5801
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
all 24615
imp 24616 89
imp 12332 24617
imp 24610 24618
all 24619
spec 12408 163 12409
spec 24620 69 24621
spec 24602 70 24622
+ 6596 1442
+ 9408 1444
= 24624 24625
imp 24626 89
all 24627
imp 24628 89
imp 24629 89
all 24630
imp 24631 89
imp 12445 24632
+ 6616 1528
+ 529 1530
= 24634 24635
imp 24636 89
all 24637
imp 24638 89
imp 24639 89
all 24640
imp 24641 89
imp 12462 24642
all 24643
+ 161 1752
+ 529 1754
= 24645 24646
imp 24647 89
all 24648
imp 24649 89
imp 24650 89
all 24651
imp 24652 89
imp 12397 24653
all 24654
all 24655
spec 1344 142 4077
spec 24656 127 24657
spec 24644 17 24658
spec 24633 5 24659
mp 1372 24660 4077
mp 24576 24623 24661
+ 1346 1442
+ 1348 1444
= 24663 24664
imp 24665 89
all 24666
imp 24667 89
imp 24668 89
all 24669
imp 24670 89
imp 13147 24671
+ 2415 1528
+ 1348 1530
= 24673 24674
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
imp 12379 24681
all 24682
+ 1346 1752
+ 1348 1754
= 24684 24685
imp 24686 89
all 24687
imp 24688 89
imp 24689 89
all 24690
imp 24691 89
imp 12397 24692
all 24693
all 24694
spec 1360 142 4077
spec 24695 5 24696
spec 24683 1 24697
spec 24672 17 24698
mp 1381 24699 4077
mp 24568 24662 24700
intro 24701
intro 24702
gen 24703
gen 24704
gen 24705
gen 24706
gen 24707
mp 1398 24560 24708
intro 24709
+ 1109 1362
+ 3042 1364
= 24711 24712
imp 24713 89
all 24714
imp 24715 89
imp 24716 89
all 24717
imp 24718 89
+ 15283 1442
+ 14305 1444
= 24720 24721
imp 24722 89
all 24723
imp 24724 89
imp 24725 89
all 24726
imp 24727 89
* 382 529
+ 1109 24729
= 24730 24712
imp 24731 89
all 24732
imp 24733 89
spec 24726 69 4077
+ 1346 22920
+ 1348 22930
= 24736 24737
spec 24732 70 4077
= 24730 1
* 17 1146
* 127 13255
= 24742 1
* 17 1148
* 127 5640
= 24745 1
* 1 2415
+ 24747 1348
* 382 163
+ 3042 24749
= 1 24750
= 24750 1
+ 1348 24747
+ 3042 1
+ 1 3042
= 24754 24755
spec 15 1348 4077
spec 24756 24747 24757
= 24750 24754
= 24749 1
* 545 9262
* 382 10126
= 24762 1
* 1 9408
* 5 8477
= 24765 59
spec 13292 17 13293
refl 24764
law 24768
subst 24766 9408 2415 24767 24769
* 5273 17
* 1202 1
* 5 1364
= 24772 24773
spec 85 545 8318
spec 24774 17 24775
* 1147 17
* 1362 127
= 24778 1320
refl 24777
law 24780
subst 24779 1147 5273 13294 24781
= 1 24778
all 22197
spec 86 545 4077
spec 24784 1 24785
spec 22934 17 24786
subst 24783 24777 24761 24787 24781
subst 24763 24777 24771 24782 24788
subst 24763 24771 24764 24776 24789
subst 24763 24764 24747 24770 24790
= 24749 1364
refl 22930
law 24793
subst 24792 70 9262 17468 24794
subst 24760 24761 24747 24791 24795
refl 24737
law 24797
subst 24759 22930 24747 24796 24798
subst 24752 24753 24748 24758 24799
subst 24751 24737 24748 24800 24798
* 17 13268
+ 1202 142
* 127 24803
= 24804 1
* 17 5273
+ 24806 1348
* 127 1202
+ 24808 3042
= 24809 24755
= 24808 1
* 9262 545
spec 20819 545 20820
* 70 545
* 163 382
= 24815 5310
refl 24814
law 24817
subst 24816 70 9262 17468 24818
= 1 24815
spec 20704 545 20830
subst 24820 24814 24806 24821 24818
subst 24811 24814 24812 24819 24822
subst 24811 24812 24747 24813 24823
refl 24807
law 24825
subst 24810 24806 24747 24824 24826
* 127 13270
+ 24808 302
= 24828 24829
= 16407 16412
all 24831
spec 74 17 4077
spec 24832 5273 24833
spec 24830 127 24834
subst 24805 24807 24748 24827 24835
= 24745 302
refl 24744
law 24838
subst 24837 1148 13268 13306 24839
subst 24746 24802 24748 24836 24840
subst 24746 24748 24737 24801 24841
= 24742 302
refl 24741
law 24844
subst 24843 1146 1148 4077 24845
subst 24743 24744 24737 24842 24846
* 5 2415
+ 24848 1346
= 1 24742
* 17 13319
+ 5466 545
* 127 24852
= 24853 1
* 17 1044
+ 24855 1346
* 127 5466
+ 24857 1109
+ 1 1109
= 24858 24859
= 24857 1
* 9260 545
spec 22293 545 22294
* 69 545
* 529 382
= 24865 5310
refl 24864
law 24867
subst 24866 69 9260 20106 24868
= 1 24865
spec 22303 545 22304
subst 24870 24864 24855 24871 24868
subst 24861 24864 24862 24869 24872
subst 24861 24862 24848 24863 24873
refl 24856
law 24875
subst 24860 24855 24848 24874 24876
* 127 13321
+ 24857 302
= 24878 24879
spec 24832 1044 24833
spec 24880 142 24881
subst 24854 24856 24849 24877 24882
subst 24843 1146 13319 13335 24845
subst 24743 24851 24849 24883 24884
subst 24850 24741 24849 24885 24845
+ 1346 24848
= 17801 24859
spec 15 1346 4077
spec 24888 24848 24889
= 24730 17801
= 24729 1
* 545 9260
* 382 1348
= 24894 1
* 5 9408
* 17 8477
= 24897 70
refl 24896
law 24899
subst 24898 9408 2415 24767 24900
* 1044 17
= 22221 22240
spec 20705 545 20706
spec 24903 17 24904
* 1145 17
* 6596 127
= 24907 1320
refl 24906
law 24909
subst 24908 1145 1044 13331 24910
= 1 24907
= 20537 22147
spec 24784 5 24785
spec 24913 17 24914
subst 24912 24906 24893 24915 24910
subst 24895 24906 24902 24911 24916
subst 24895 24902 24896 24905 24917
subst 24895 24896 24848 24901 24918
= 24729 1364
refl 22920
law 24921
subst 24920 69 9260 20106 24922
subst 24892 24893 24848 24919 24923
refl 24736
law 24925
subst 24891 22920 24848 24924 24926
subst 24740 24887 24849 24890 24927
subst 24740 24849 24741 24886 24928
subst 24740 24741 24737 24847 24929
mp 24738 24739 24930
intro 24931
mp 24734 24735 24932
intro 24933
mp 24728 4077 24934
intro 24935
gen 24936
mp 1151 4077 24937
intro 24938
dne 24939
mp 24719 4077 24940
intro 24941
gen 24942
mp 1154 4077 24943
intro 24944
dne 24945
intro 24946
gen 24947
gen 24948
gen 24949
gen 24950
mp 1361 24710 24951
intro 24952
+ 1382 24729
= 24954 24569
imp 24955 89
all 24956
imp 24957 89
spec 24583 69 4077
+ 161 22920
+ 529 22930
= 24960 24961
spec 24956 70 4077
= 24954 1
* 1146 17
* 13255 127
= 24966 1
* 1148 17
* 5640 127
= 24969 1
+ 2288 24749
= 1 24971
= 24971 1
+ 1 24749
= 24971 24974
refl 24961
law 24976
subst 24975 529 1348 20791 24977
subst 24973 24737 24753 24799 24978
subst 24973 24753 24748 24758 24979
subst 24972 24961 24748 24980 24977
* 13268 17
* 24803 127
= 24983 1
+ 24771 529
* 1202 127
+ 24986 2288
= 24987 1
+ 24747 529
* 5 15004
+ 24990 2288
+ 24990 1
= 24991 24992
refl 24989
law 24994
subst 24993 529 1348 20791 24995
+ 1 2288
= 24987 24997
= 24986 1
subst 24999 24764 24747 24770 24776
refl 24985
law 25001
subst 24998 24771 24747 25000 25002
subst 24988 24989 24748 24996 25003
* 24803 1
+ 24772 1180
= 25005 25006
+ 22289 5
* 25008 1
+ 22339 59
= 25009 25010
all 25011
spec 80 5273 4077
spec 25012 127 25013
spec 25007 17 25014
subst 24984 24985 24748 25004 25015
= 24969 1320
refl 24968
law 25018
subst 25017 1148 13268 13306 25019
subst 24970 24982 24748 25016 25020
subst 24970 24748 24961 24981 25021
= 24966 1320
refl 24965
law 25024
subst 25023 1146 1148 4077 25025
subst 24967 24968 24961 25022 25026
= 1 24966
* 13319 17
* 24852 127
= 25030 1
+ 24902 161
* 5466 127
+ 25033 1382
= 25034 1
+ 24848 161
* 17 15004
+ 25037 1382
+ 25037 1
= 25038 25039
refl 25036
law 25041
subst 25040 161 1346 7649 25042
= 25034 7653
= 25033 1
subst 25045 24896 24848 24901 24905
refl 25032
law 25047
subst 25044 24902 24848 25046 25048
subst 25035 25036 24849 25043 25049
* 24852 1
+ 22221 1147
= 25051 25052
+ 15041 5
* 25054 1
+ 22246 59
= 25055 25056
all 25057
spec 80 1044 4077
spec 25058 142 25059
spec 25053 17 25060
subst 25031 25032 24849 25050 25061
subst 25023 1146 13319 13335 25025
subst 24967 25029 24849 25062 25063
subst 25028 24965 24849 25064 25025
+ 1 24729
= 24954 25066
refl 24960
law 25068
subst 25067 161 1346 7649 25069
subst 24964 24736 24887 24927 25070
subst 24964 24887 24849 24890 25071
subst 24964 24849 24965 25065 25072
subst 24964 24965 24961 25027 25073
mp 24962 24963 25074
intro 25075
mp 24958 24959 25076
intro 25077
mp 24585 4077 25078
intro 25079
gen 25080
mp 1151 4077 25081
intro 25082
dne 25083
mp 24576 4077 25084
intro 25085
gen 25086
mp 1154 4077 25087
intro 25088
dne 25089
intro 25090
gen 25091
gen 25092
gen 25093
gen 25094
mp 1345 24953 25095
intro 25096
imp 5234 89
= 127 5273
imp 25099 89
imp 5272 25100
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
= 142 5310
imp 25106 89
imp 5400 25107
imp 25108 89
imp 25109 89
all 25110
imp 25111 89
spec 25110 1 4077
= 142 1036
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
imp 1035 25118
imp 25119 89
= 382 1406
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
imp 1405 25125
imp 25126 89
imp 23466 25127
imp 1468 25128
all 25129
all 25130
imp 25131 23502
imp 25132 89
imp 25133 89
imp 25120 25134
imp 25135 89
imp 25136 89
all 25137
imp 25138 89
spec 5270 17 4077
= 1031 9939
imp 25141 89
all 25142
imp 25143 89
+ 23516 51
= 127 25145
imp 25146 89
all 25147
imp 25148 89
imp 25149 89
imp 25144 25150
imp 25151 89
= 1276 23526
imp 25153 89
all 25154
imp 25155 89
+ 23531 1274
= 545 25157
imp 25158 89
all 25159
imp 25160 89
imp 25161 89
imp 25156 25162
imp 25163 89
imp 911 25164
imp 1273 25165
all 25166
all 25167
imp 25168 23425
imp 25169 89
imp 25170 89
imp 25152 25171
imp 25172 89
spec 25137 5 4077
mp 25152 4077 4077
= 1401 23586
imp 25176 89
all 25177
imp 25178 89
+ 23591 1399
= 382 25180
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 25179 25185
imp 25186 89
imp 23584 25187
imp 23571 25188
= 1546 23620
imp 25190 89
all 25191
imp 25192 89
+ 23625 1544
= 683 25194
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
imp 25193 25199
imp 25200 89
imp 692 25201
imp 5345 25202
all 25203
spec 25204 5 4077
spec 25189 1 25205
mp 2099 25206 23670
mp 911 25207 4077
intro 25208
intro 25209
gen 25210
gen 25211
mp 25168 4077 25212
mp 23424 25213 4077
intro 25214
mp 25170 25175 25215
intro 25216
mp 25173 25174 25217
intro 25218
mp 25139 25140 25219
intro 25220
mp 5272 4077 25221
= 1204 23688
imp 25223 89
all 25224
imp 25225 89
+ 23693 1202
= 127 25227
imp 25228 89
all 25229
imp 25230 89
imp 25231 89
imp 25226 25232
imp 25233 89
spec 23742 5273 23811
mp 23713 25235 4077
= 1078 23715
imp 25237 89
all 25238
imp 25239 89
+ 23720 1076
= 142 25241
imp 25242 89
all 25243
imp 25244 89
imp 25245 89
imp 25240 25246
imp 25247 89
imp 23852 25248
imp 23837 25249
imp 2099 25165
all 25251
spec 25252 142 4077
spec 25250 1 25253
mp 23833 25254 23876
mp 23424 25255 4077
mp 25234 25236 25256
mp 25099 25222 25257
intro 25258
mp 25102 25113 25259
intro 25260
mp 25112 4077 25261
intro 25262
gen 25263
mp 23426 23440 25264
intro 25265
dne 25266
intro 25267
mp 1259 4077 23915
intro 25269
dne 25270
mp 976 25268 25271
intro 25272
mp 1108 4077 4077
intro 25274
intro 25275
mp 1259 4077 25276
intro 25277
dne 25278
mp 1108 25273 25279
intro 25280
mp 1260 4077 4077
intro 25282
intro 25283
mp 1262 4077 25284
intro 25285
dne 25286
mp 1260 25281 25287
intro 25288
mp 1043 4077 4077
intro 25290
intro 25291
mp 1262 4077 25292
intro 25293
dne 25294
mp 1043 25289 25295
intro 25296
mp 1263 25297 4077
mp 25105 4077 25298
intro 25299
gen 25300
mp 1265 4077 25301
intro 25302
dne 25303
mp 25098 4077 25304
intro 25305
gen 25306
mp 1268 4077 25307
intro 25308
dne 25309
intro 25310
gen 25311
gen 25312
gen 25313
mp 1331 25097 25314
intro 25315
= 24105 21285
imp 25317 89
all 25318
imp 25319 89
spec 1254 0 4077
+ 1 12101
= 25322 25322
spec 25318 0 4077
refl 25322
law 25325
mp 25323 25324 25326
intro 25327
mp 25320 25321 25328
intro 25329
gen 25330
gen 25331
mp 1258 25316 25332
intro 25333
spec 23989 51 24040
mp 1232 25335 4077
mp 1043 25336 4077
intro 25337
mp 1234 4077 24047
intro 25339
dne 25340
mp 1232 25338 25341
intro 25342
mp 1220 4077 4077
intro 25344
intro 25345
mp 1234 4077 25346
intro 25347
dne 25348
mp 1220 25343 25349
intro 25350
mp 1235 4077 4077
intro 25352
intro 25353
mp 1237 4077 25354
intro 25355
dne 25356
mp 1235 25351 25357
intro 25358
mp 1237 4077 25292
intro 25360
dne 25361
mp 1043 25359 25362
intro 25363
mp 1238 25364 4077
mp 10388 4077 25365
intro 25366
gen 25367
mp 1240 4077 25368
intro 25369
dne 25370
mp 3617 4077 25371
intro 25372
gen 25373
mp 1243 4077 25374
intro 25375
dne 25376
intro 25377
gen 25378
gen 25379
mp 1247 25334 25380
intro 25381
spec 21180 1 4077
= 1181 1179
spec 21170 5 4077
+ 142 9408
= 1 25386
refl 1179
law 25388
subst 25387 1179 1181 4077 25389
mp 25384 25385 25390
intro 25391
mp 21172 25383 25392
intro 25393
mp 21182 4077 25394
intro 25395
gen 25396
mp 1184 4077 25397
intro 25398
dne 25399
mp 21175 4077 25400
intro 25401
gen 25402
mp 1187 4077 25403
intro 25404
dne 25405
intro 25406
gen 25407
gen 25408
gen 25409
mp 1201 25382 25410
intro 25411
= 12455 22130
imp 25413 89
all 25414
imp 25415 89
imp 25416 89
all 25417
imp 25418 89
+ 382 1754
= 24366 25420
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
all 25425
imp 25426 89
* 854 148
+ 683 25428
= 25429 22130
imp 25430 89
all 25431
imp 25432 89
spec 25425 150 4077
* 683 150
+ 382 25435
* 683 25
+ 142 25437
= 25436 25438
spec 25431 25 4077
= 25429 1
+ 13394 1442
* 854 142
+ 683 25443
+ 25444 22712
= 25445 1
+ 545 6616
+ 25447 1442
+ 382 4976
+ 25449 22712
= 25450 1
+ 5709 6616
+ 382 22712
+ 25453 4976
= 25454 1
+ 11944 6616
+ 6579 4976
= 25457 1
+ 22289 142
+ 5451 25459
* 854 150
+ 545 25461
= 1 25462
= 25462 1
+ 5451 22289
+ 142 25465
+ 1274 24356
+ 545 25467
= 25468 1
+ 142 22289
+ 5451 25470
+ 545 24356
+ 1274 25472
+ 1274 1
= 25473 25474
spec 7636 22289 7637
refl 25471
law 25477
subst 25475 25470 25459 25476 25478
+ 545 25474
+ 1274 7634
= 25480 25481
spec 8397 5451 8398
spec 25482 22289 25483
subst 25469 25471 25460 25479 25484
= 25462 7634
= 25461 1
* 683 42
* 854 3347
= 25489 1
+ 1444 6616
+ 1528 4976
= 25492 1
+ 5451 6616
+ 1274 4976
= 25495 25474
* 1 854
= 1530 25497
spec 66 683 4077
spec 25498 17 25499
refl 25494
law 25501
subst 25496 6616 22289 25500 25502
+ 1 4976
= 25492 25504
spec 25498 1 25499
refl 25491
law 25507
subst 25505 1444 5451 25506 25508
subst 25493 25494 25465 25503 25509
* 854 8
+ 1528 1530
= 25511 25512
* 887 8
+ 1752 1754
= 25514 25515
all 25516
spec 74 683 4077
spec 25517 1 25518
spec 25513 17 25519
subst 25490 25491 25465 25510 25520
= 25461 1530
refl 25437
law 25523
subst 25522 25 42 12777 25524
subst 25487 25488 25465 25521 25525
refl 25438
law 25527
subst 25486 25437 25465 25526 25528
subst 25464 25466 25460 25485 25529
subst 25463 25438 25460 25530 25528
+ 5451 142
+ 25532 22289
+ 1274 545
+ 25534 24356
= 25535 1
+ 25534 1
= 25537 25481
* 17 887
+ 25539 5
+ 25540 1
+ 25539 8
= 25541 25542
all 25543
spec 23 5451 4077
spec 25544 142 25545
spec 25538 22289 25546
subst 25536 25471 25460 25479 25547
+ 25532 6616
+ 25534 4976
= 25550 25537
refl 25549
law 25552
subst 25551 6616 22289 25500 25553
= 25457 25504
= 6579 1
+ 142 5451
spec 7636 5451 7637
= 6579 7634
refl 11944
law 25560
subst 25559 1444 5451 25506 25561
subst 25556 25557 25532 25558 25562
refl 25456
law 25564
subst 25555 11944 25532 25563 25565
subst 25458 25549 25533 25554 25566
subst 25458 25533 25460 25548 25567
subst 25458 25460 25438 25531 25568
= 25454 25504
refl 25452
law 25571
subst 25570 5709 11944 4077 25572
subst 25455 25456 25438 25569 25573
+ 22289 545
+ 1076 25575
= 1 25454
+ 1076 545
+ 25578 22289
* 17 854
+ 25580 382
+ 25581 24356
= 25582 1
+ 545 22289
+ 1076 25584
+ 382 24356
+ 25580 25586
+ 25580 1
= 25587 25588
spec 6930 22289 6931
refl 25585
law 25591
subst 25589 25584 25575 25590 25592
+ 25581 1
+ 25580 6914
= 25594 25595
+ 8553 5
+ 25597 1
+ 8553 8
= 25598 25599
all 25600
spec 23 1076 4077
spec 25601 545 25602
spec 25596 22289 25603
subst 25583 25585 25576 25593 25604
+ 25578 6616
+ 25581 4976
= 25607 25594
refl 25606
law 25609
subst 25608 6616 22289 25500 25610
= 25453 1
+ 545 1076
spec 6930 1076 6931
= 25453 6914
spec 25498 5 25499
refl 5709
law 25617
subst 25615 1442 1076 25616 25618
subst 25612 25613 25578 25614 25619
subst 25570 5709 25578 25620 25572
subst 25455 25606 25579 25611 25621
subst 25455 25579 25576 25605 25622
subst 25577 25452 25576 25623 25572
+ 25575 1076
+ 24356 382
+ 25626 25580
= 25627 1
+ 22289 25578
+ 24356 25588
+ 24356 1
+ 25580 25631
= 25630 25632
+ 24391 8
+ 24391 1
+ 5 25635
= 25634 25636
all 25637
spec 34 22289 4077
spec 25638 1076 25639
spec 25633 545 25640
+ 22289 25613
+ 382 25580
+ 24356 25643
= 25644 25631
refl 25642
law 25646
subst 25645 25613 25578 25614 25647
+ 25626 1
+ 24356 6914
= 25649 25650
+ 24391 5
+ 25652 1
= 25653 25634
all 25654
spec 23 22289 4077
spec 25655 545 25656
spec 25651 1076 25657
subst 25628 25642 25629 25648 25658
subst 25628 25629 25576 25641 25659
+ 25575 1442
+ 25626 22712
= 25662 25649
refl 25661
law 25664
subst 25663 1442 1076 25616 25665
+ 1 22712
= 25450 25667
= 25449 1
= 25449 6914
refl 25447
law 25671
subst 25670 6616 22289 25500 25672
subst 25669 25584 25575 25590 25673
refl 25448
law 25675
subst 25668 25447 25575 25674 25676
subst 25451 25661 25625 25666 25677
subst 25451 25625 25576 25660 25678
subst 25451 25576 25452 25624 25679
subst 25451 25452 25438 25574 25680
= 25445 25667
refl 25442
law 25683
subst 25682 13394 25447 4077 25684
subst 25446 25448 25438 25681 25685
+ 15041 382
+ 1076 25687
= 1 25445
+ 25687 1076
+ 1722 683
+ 25691 25580
= 25692 1
+ 1076 382
+ 15041 25694
+ 1722 25588
+ 1722 1
+ 25580 25697
= 25696 25698
+ 15033 8
+ 15033 1
+ 5 25701
= 25700 25702
all 25703
spec 34 15041 4077
spec 25704 1076 25705
spec 25699 382 25706
+ 382 1076
+ 15041 25708
+ 683 25580
+ 1722 25710
= 25711 25697
+ 1 683
= 6686 25713
spec 15 382 4077
spec 25714 1076 25715
refl 25709
law 25717
subst 25712 25708 25694 25716 25718
+ 25691 1
+ 1722 6686
= 25720 25721
+ 15033 5
+ 25723 1
= 25724 25700
all 25725
spec 23 15041 4077
spec 25726 382 25727
spec 25722 1076 25728
subst 25693 25709 25695 25719 25729
subst 25693 25695 25688 25707 25730
+ 25687 1442
+ 25691 22712
= 25733 25720
refl 25732
law 25735
subst 25734 1442 1076 25616 25736
= 25444 1
+ 382 15041
spec 25714 15041 25715
= 25444 6686
spec 25498 127 25499
refl 13394
law 25743
subst 25741 8620 15041 25742 25744
subst 25738 25739 25687 25740 25745
subst 25682 13394 25687 25746 25684
subst 25446 25732 25690 25737 25747
subst 25446 25690 25688 25731 25748
subst 25689 25442 25688 25749 25684
+ 1076 15041
+ 382 25751
+ 25580 1722
+ 683 25753
= 25754 1
+ 1076 25739
+ 25580 1723
= 25757 25588
refl 25756
law 25759
subst 25758 25739 25687 25740 25760
+ 683 25588
+ 25580 6686
= 25762 25763
+ 854 8
+ 5 6701
= 25765 25766
all 25767
spec 34 382 4077
spec 25768 1076 25769
spec 25764 15041 25770
subst 25755 25756 25688 25761 25771
= 25429 6686
= 25428 1
* 683 3347
* 854 3300
= 25776 1
+ 1442 8620
+ 22712 25443
= 25779 1
+ 1076 8620
+ 25580 25443
= 25782 25588
refl 25781
law 25784
subst 25783 8620 15041 25742 25785
+ 1 25443
= 25779 25787
refl 25778
law 25789
subst 25788 1442 1076 25616 25790
subst 25780 25781 25751 25786 25791
* 854 25
+ 22712 1530
= 25793 25794
spec 25517 5 25518
spec 25795 127 25796
subst 25777 25778 25751 25792 25797
= 25428 1530
spec 10300 5 10301
refl 25435
law 25801
subst 25799 150 3347 25800 25802
subst 25774 25775 25751 25798 25803
refl 25436
law 25805
subst 25773 25435 25751 25804 25806
subst 25441 25752 25688 25772 25807
subst 25441 25688 25442 25750 25808
subst 25441 25442 25438 25686 25809
mp 25439 25440 25810
intro 25811
mp 25433 25434 25812
intro 25813
mp 25427 4077 25814
intro 25815
gen 25816
mp 22125 4077 25817
intro 25818
dne 25819
mp 25419 4077 25820
intro 25821
gen 25822
mp 22128 4077 25823
intro 25824
dne 25825
mp 12653 4077 25826
intro 25827
gen 25828
mp 1151 4077 25829
intro 25830
dne 25831
mp 12646 4077 25832
intro 25833
gen 25834
mp 1154 4077 25835
intro 25836
dne 25837
intro 25838
intro 25839
gen 25840
gen 25841
gen 25842
gen 25843
mp 1177 25412 25844
intro 25845
imp 1269 89
all 25847
imp 25848 89
imp 1142 25849
all 25850
imp 1244 89
all 25852
imp 25853 89
ind 1142
spec 25852 51 4077
mp 1074 25856 7316
intro 25857
mp 25854 25855 25858
imp 5140 89
all 25860
imp 25861 89
spec 25860 9262 4077
+ 15005 1
= 25864 2105
imp 25865 89
all 25866
imp 25867 89
+ 2110 15004
= 17 25869
imp 25870 89
all 25871
imp 25872 89
imp 25873 89
imp 25868 25874
imp 25875 89
imp 25876 89
imp 5105 25877
imp 25878 89
imp 25879 89
imp 1043 25880
imp 25881 89
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
all 25886
imp 25887 89
imp 1319 25888
+ 15042 1
= 25890 963
imp 25891 89
all 25892
imp 25893 89
+ 968 15041
= 17 25895
imp 25896 89
all 25897
imp 25898 89
imp 25899 89
imp 25894 25900
imp 25901 89
imp 25902 89
imp 7493 25903
imp 25904 89
imp 25905 89
imp 1043 25906
imp 25907 89
imp 25908 89
all 25909
imp 25910 89
imp 25911 89
all 25912
imp 25913 89
imp 3771 25914
all 25915
spec 1138 17 4077
spec 25916 5 25917
spec 25889 1 25918
mp 1105 25919 4077
mp 1135 25863 25920
intro 25921
mp 25862 4077 25922
intro 25923
gen 25924
mp 1141 4077 25925
intro 25926
dne 25927
intro 25928
gen 25929
mp 25851 25859 25930
gen 25931
mp 1144 25846 25932
intro 25933
+ 15345 1
= 25935 2105
imp 25936 89
all 25937
imp 25938 89
+ 2110 15283
= 17 25940
imp 25941 89
all 25942
imp 25943 89
imp 25944 89
imp 25939 25945
imp 25946 89
imp 25947 89
imp 5105 25948
imp 25949 89
imp 25950 89
imp 1043 25951
imp 25952 89
imp 25953 89
all 25954
imp 25955 89
imp 25956 89
all 25957
imp 25958 89
s 3034
+ 25960 1
= 25961 2766
imp 25962 89
all 25963
imp 25964 89
+ 2771 3034
= 17 25966
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 25965 25971
imp 25972 89
imp 25973 89
imp 5237 25974
imp 25975 89
imp 25976 89
imp 1043 25977
imp 25978 89
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
all 25983
imp 25984 89
= 7 558
imp 25986 89
all 25987
imp 25988 89
* 1 558
+ 25990 5
= 382 25991
imp 25992 89
all 25993
imp 25994 89
imp 25995 89
imp 25989 25996
imp 25997 89
imp 25998 381
imp 2760 25999
all 26000
all 26001
imp 26002 89
imp 25973 26003
imp 26004 89
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
all 26009
imp 692 381
imp 5345 26011
all 26012
all 26013
imp 26014 89
imp 5364 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 26020 89
all 26021
imp 26022 89
= 887 856
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
imp 853 26028
imp 26029 89
imp 26030 381
imp 847 26031
all 26032
all 26033
imp 26034 89
imp 843 26035
imp 26036 89
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
all 26041
imp 26042 89
all 26043
all 26044
spec 879 5 4077
spec 26045 1 26046
spec 877 258 26047
spec 26023 1346 26048
s 15274
+ 26050 1
= 26051 5351
imp 26052 89
all 26053
imp 26054 89
+ 5356 15274
= 17 26056
imp 26057 89
all 26058
imp 26059 89
imp 26060 89
imp 26055 26061
imp 26062 89
imp 26063 89
imp 5348 26064
imp 26065 89
imp 26066 89
imp 1043 26067
imp 26068 89
imp 26069 89
all 26070
imp 26071 89
imp 26072 89
all 26073
imp 26074 89
imp 18521 1718
all 26076
all 26077
* 683 887
s 26079
+ 26080 1
= 26081 18527
imp 26082 89
all 26083
imp 26084 89
+ 18532 26079
= 17 26086
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
imp 26085 26091
imp 26092 89
imp 26093 89
imp 26078 26094
imp 26095 89
imp 26096 89
imp 1043 26097
imp 26098 89
imp 26099 89
all 26100
imp 26101 89
imp 26102 89
all 26103
imp 26104 89
= 127 1036
imp 26106 89
all 26107
imp 26108 89
imp 26109 89
imp 1035 26110
imp 26111 89
= 545 1551
imp 26113 89
all 26114
imp 26115 89
imp 26116 89
imp 1550 26117
imp 26118 89
imp 23433 26119
imp 5345 26120
all 26121
all 26122
= 127 26056
imp 26124 89
all 26125
imp 26126 89
imp 26127 89
imp 26055 26128
imp 26129 89
imp 26130 89
imp 26123 26131
imp 26132 89
imp 26133 89
imp 26112 26134
imp 26135 89
imp 26136 89
all 26137
imp 26138 89
spec 26103 5 4077
spec 26137 1 4077
= 1031 10003
imp 26142 89
all 26143
imp 26144 89
+ 23994 51
= 142 26146
imp 26147 89
all 26148
imp 26149 89
imp 26150 89
imp 26145 26151
imp 26152 89
= 246 953
imp 26154 89
all 26155
imp 26156 89
= 246 1564
imp 26158 89
all 26159
imp 26160 89
* 51 142
s 26162
= 7 26163
imp 26164 89
all 26165
imp 26166 89
* 1 26163
+ 26168 5
= 545 26169
imp 26170 89
all 26171
imp 26172 89
imp 26173 89
imp 26167 26174
imp 26175 89
imp 26176 23987
imp 26161 26177
spec 26001 0 4077
spec 26178 51 26179
spec 256 545 4077
mp 26157 26180 26181
mp 26153 26182 4077
mp 1043 4077 26183
= 5 683
imp 26185 89
* 397 545
s 26187
= 1401 26188
imp 26189 89
all 26190
imp 26191 89
* 1 26188
+ 26193 1399
= 382 26194
imp 26195 89
all 26196
imp 26197 89
imp 26198 89
imp 26192 26199
imp 26200 89
= 10429 1800
imp 26202 89
all 26203
imp 26204 89
= 995 5341
imp 26206 89
all 26207
imp 26208 89
* 994 382
s 26210
= 7 26211
imp 26212 89
all 26213
imp 26214 89
* 1 26211
+ 26216 5
= 683 26217
imp 26218 89
all 26219
imp 26220 89
imp 26221 89
imp 26215 26222
imp 26223 89
* 994 142
s 26225
= 7 26226
imp 26227 89
all 26228
imp 26229 89
* 1 26226
+ 26231 5
= 545 26232
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
imp 26230 26237
imp 26238 89
imp 26224 26239
imp 26209 26240
imp 863 25998
imp 18521 26242
all 26243
spec 26244 6 4077
spec 26241 25497 26245
= 995 6
imp 26247 89
all 26248
imp 26249 89
imp 8976 26250
spec 190 6 4077
spec 26251 683 26252
mp 1468 26253 4077
mp 26205 26246 26254
* 258 382
s 26256
= 7 26257
imp 26258 89
all 26259
imp 26260 89
* 1 26257
+ 26262 5
= 683 26263
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
imp 26261 26268
imp 26269 89
= 1546 26211
imp 26271 89
all 26272
imp 26273 89
+ 26216 1544
= 683 26275
imp 26276 89
all 26277
imp 26278 89
imp 26279 89
imp 26274 26280
imp 26281 89
imp 26270 26282
imp 4975 26283
* 397 683
s 26285
= 1705 26286
imp 26287 89
all 26288
imp 26289 89
* 1 26286
+ 26291 1703
= 854 26292
imp 26293 89
all 26294
imp 26295 89
imp 26296 89
imp 26290 26297
imp 26298 89
imp 863 26299
imp 1856 26300
all 26301
spec 26302 5 4077
spec 26284 1 26303
mp 1468 26304 4077
all 26244
imp 18662 897
all 26307
all 26308
= 829 5341
imp 26310 89
all 26311
imp 26312 89
imp 788 26270
imp 26313 26314
imp 26309 26315
= 184 6390
imp 26317 89
all 26318
imp 26319 89
* 183 887
s 26321
= 7 26322
imp 26323 89
all 26324
imp 26325 89
* 1 26322
+ 26327 5
= 1543 26328
imp 26329 89
all 26330
imp 26331 89
imp 26332 89
imp 26326 26333
imp 26334 89
imp 26335 863
imp 26320 26336
all 26337
all 26338
imp 25998 863
imp 18521 26340
imp 26339 26341
all 26342
* 183 1543
s 26344
= 7 26345
imp 26346 89
all 26347
imp 26348 89
* 1 26345
+ 26350 5
= 1702 26351
imp 26352 89
all 26353
imp 26354 89
imp 26355 89
imp 26349 26356
imp 26357 89
imp 26358 896
imp 676 26359
all 26360
all 26361
imp 692 896
imp 904 26363
imp 26362 26364
all 26365
all 26366
* 183 1702
s 26368
= 7 26369
imp 26370 89
all 26371
imp 26372 89
* 1 26369
+ 26374 5
= 1778 26375
imp 26376 89
all 26377
imp 26378 89
imp 26379 89
imp 26373 26380
imp 26381 89
= 1543 685
imp 26383 89
all 26384
imp 26385 89
imp 26386 89
imp 682 26387
imp 26388 89
imp 26382 26389
imp 676 26390
all 26391
all 26392
= 854 807
imp 26394 89
all 26395
imp 26396 89
imp 26397 89
imp 805 26398
imp 26399 89
imp 26400 26335
imp 904 26401
imp 26393 26402
all 26403
all 26404
all 26405
* 183 1778
s 26407
= 7 26408
imp 26409 89
all 26410
imp 26411 89
* 1 26408
+ 26413 5
= 1783 26414
imp 26415 89
all 26416
imp 26417 89
imp 26418 89
imp 26412 26419
imp 26420 89
imp 26421 692
imp 676 26422
all 26423
all 26424
imp 911 26358
imp 904 26426
imp 26425 26427
all 26428
all 26429
all 26430
all 26431
= 6039 889
imp 26433 89
all 26434
imp 26435 89
imp 26436 89
imp 886 26437
imp 26438 89
imp 26439 692
imp 676 26440
all 26441
all 26442
= 1778 685
imp 26444 89
all 26445
imp 26446 89
imp 26447 89
imp 682 26448
imp 26449 89
imp 911 26450
imp 904 26451
imp 26443 26452
all 26453
all 26454
all 26455
all 26456
all 26457
spec 920 545 4077
spec 26458 142 26459
spec 26432 127 26460
spec 26406 17 26461
spec 26367 1564 26462
spec 26343 5 26463
spec 26316 1 26464
mp 26306 26465 4077
mp 2760 26466 4077
mp 381 26467 4077
mp 25998 26305 26468
mp 26201 26255 26469
intro 26470
= 25 854
imp 26472 89
all 26473
imp 26474 89
imp 2305 8976
imp 136 26476
spec 225 5 4077
spec 26477 683 26478
imp 9207 136
spec 469 5 4077
spec 26480 683 26481
mp 2760 26482 4077
mp 26475 26479 26483
mp 26186 26484 4077
mp 1468 26471 26485
mp 1413 4077 26486
intro 26487
* 17 1543
s 26489
+ 26490 1
* 395 142
s 26492
= 26491 26493
imp 26494 89
all 26495
imp 26496 89
* 1 26493
+ 26498 26489
= 545 26499
imp 26500 89
all 26501
imp 26502 89
imp 26503 89
imp 26497 26504
imp 26505 89
subst 321 5 683 4077 6994
* 18666 142
s 26508
= 1546 26509
imp 26510 89
all 26511
imp 26512 89
* 1 26509
+ 26514 1544
= 545 26515
imp 26516 89
all 26517
imp 26518 89
imp 26519 89
imp 26513 26520
imp 26521 89
* 1800 127
s 26523
= 7 26524
imp 26525 89
all 26526
imp 26527 89
* 1 26524
+ 26529 5
= 142 26530
imp 26531 89
all 26532
imp 26533 89
imp 26534 89
imp 26528 26535
imp 26536 89
= 5924 26524
imp 26538 89
all 26539
imp 26540 89
+ 26529 683
= 142 26542
imp 26543 89
all 26544
imp 26545 89
imp 26546 89
imp 26541 26547
imp 26548 89
* 5341 142
s 26550
= 1801 26551
imp 26552 89
all 26553
imp 26554 89
* 1 26551
+ 26556 854
= 545 26557
imp 26558 89
all 26559
imp 26560 89
imp 26561 89
imp 26555 26562
imp 26563 89
= 7 26551
imp 26565 89
all 26566
imp 26567 89
+ 26556 5
= 545 26569
imp 26570 89
all 26571
imp 26572 89
imp 26573 89
imp 26568 26574
imp 26575 89
imp 26576 21694
imp 26564 26577
* 1802 545
s 26579
= 184 26580
imp 26581 89
all 26582
imp 26583 89
* 1 26580
+ 26585 17
= 382 26586
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
imp 26584 26591
imp 26592 89
= 7 26580
imp 26594 89
all 26595
imp 26596 89
+ 26585 5
= 382 26598
imp 26599 89
all 26600
imp 26601 89
imp 26602 89
imp 26597 26603
imp 26604 89
imp 26605 119
imp 26593 26606
all 26607
= 184 26257
imp 26609 89
all 26610
imp 26611 89
+ 26262 17
= 683 26613
imp 26614 89
all 26615
imp 26616 89
imp 26617 89
imp 26612 26618
imp 26619 89
imp 26270 119
imp 26620 26621
all 26622
all 26623
= 854 631
imp 26625 89
all 26626
imp 26627 89
imp 26628 89
imp 629 26629
imp 26630 89
= 854 781
imp 26632 89
all 26633
imp 26634 89
imp 26635 89
imp 780 26636
imp 26637 89
imp 26638 119
imp 26631 26639
all 26640
all 26641
all 26642
spec 794 127 4077
spec 26643 17 26644
spec 26624 683 26645
spec 26608 382 26646
spec 26578 1 26647
* 1800 545
s 26649
= 5924 26650
imp 26651 89
all 26652
imp 26653 89
* 1 26650
+ 26655 683
= 382 26656
imp 26657 89
all 26658
imp 26659 89
imp 26660 89
imp 26654 26661
imp 26662 89
= 1801 1800
imp 26664 89
all 26665
imp 26666 89
+ 5341 1
= 26668 5341
imp 26669 89
all 26670
imp 26671 89
* 5341 382
s 26673
= 7 26674
imp 26675 89
all 26676
imp 26677 89
* 1 26674
+ 26679 5
= 683 26680
imp 26681 89
all 26682
imp 26683 89
imp 26684 89
imp 26678 26685
imp 26686 89
imp 26687 26576
imp 26672 26688
spec 26244 683 4077
spec 26689 382 26690
spec 107 1564 4077
mp 26667 26691 26692
mp 26663 26693 4077
mp 26549 26648 26694
= 184 594
imp 26696 89
all 26697
imp 26698 89
* 1 594
+ 26700 17
= 545 26701
imp 26702 89
all 26703
imp 26704 89
imp 26705 89
imp 26699 26706
imp 26707 89
subst 26708 5 683 4077 4077
mp 26537 26695 26709
subst 26522 382 1 26710 4077
subst 26506 683 5 26507 26711
mp 1413 4077 26712
intro 26713
mp 26186 26488 26714
intro 26715
dne 26716
intro 26717
intro 26718
gen 26719
gen 26720
mp 5237 4077 26721
mp 25973 26722 4077
intro 26723
mp 25976 26184 26724
intro 26725
mp 25979 26141 26726
intro 26727
mp 26139 26140 26728
intro 26729
intro 26730
mp 26002 4077 4077
intro 26732
intro 26733
mp 26004 4077 26734
intro 26735
dne 26736
mp 26002 26731 26737
intro 26738
mp 25973 4077 4077
intro 26740
intro 26741
mp 26004 4077 26742
intro 26743
dne 26744
mp 25973 26739 26745
intro 26746
mp 26005 26747 4077
mp 26105 4077 26748
intro 26749
gen 26750
mp 26007 4077 26751
intro 26752
dne 26753
mp 26075 4077 26754
intro 26755
gen 26756
mp 26010 26049 26757
intro 26758
dne 26759
intro 26760
mp 843 4077 4077
intro 26762
intro 26763
mp 1095 4077 26764
intro 26765
dne 26766
mp 843 26761 26767
intro 26768
mp 1094 4077 4077
intro 26770
intro 26771
mp 1095 4077 26772
intro 26773
dne 26774
mp 1094 26769 26775
intro 26776
mp 1096 4077 4077
intro 26778
intro 26779
mp 1098 4077 26780
intro 26781
dne 26782
mp 1096 26777 26783
intro 26784
mp 1098 4077 25292
intro 26786
dne 26787
mp 1043 26785 26788
intro 26789
mp 1099 26790 4077
mp 25985 4077 26791
intro 26792
gen 26793
mp 1101 4077 26794
intro 26795
dne 26796
mp 25959 4077 26797
intro 26798
gen 26799
mp 1104 4077 26800
intro 26801
dne 26802
intro 26803
gen 26804
gen 26805
gen 26806
mp 1139 25934 26807
intro 26808
= 51 1036
imp 26810 89
all 26811
imp 26812 89
imp 26813 89
imp 1035 26814
imp 26815 89
= 51 374
imp 26817 89
all 26818
imp 26819 89
imp 26820 89
imp 372 26821
imp 26822 89
s 8314
+ 26824 1
= 26825 399
imp 26826 89
all 26827
imp 26828 89
+ 404 8314
= 51 26830
imp 26831 89
all 26832
imp 26833 89
imp 26834 89
imp 26829 26835
imp 26836 89
imp 26823 26837
imp 366 26838
all 26839
all 26840
imp 26816 89
imp 26841 26842
imp 26843 89
imp 26844 89
imp 26816 26845
imp 26846 89
imp 26847 89
all 26848
imp 26849 89
spec 1072 51 4077
s 3556
= 1031 26852
imp 26853 89
all 26854
imp 26855 89
* 1 26852
+ 26857 51
= 51 26858
imp 26859 89
all 26860
imp 26861 89
imp 26862 89
imp 26856 26863
imp 26864 89
* 183 51
s 26866
= 7 26867
imp 26868 89
all 26869
imp 26870 89
* 1 26867
+ 26872 5
= 51 26873
imp 26874 89
all 26875
imp 26876 89
imp 26877 89
imp 26871 26878
imp 26879 89
+ 10143 1
* 397 51
s 26882
= 26881 26883
imp 26884 89
all 26885
imp 26886 89
* 1 26883
+ 26888 10126
= 51 26889
imp 26890 89
all 26891
imp 26892 89
imp 26893 89
imp 26887 26894
imp 26895 89
imp 26880 26896
imp 366 26897
all 26898
all 26899
imp 26865 89
imp 26900 26901
imp 26902 89
imp 26903 89
imp 26865 26904
imp 26905 89
spec 26848 51 4077
= 8795 26852
spec 26854 0 4077
= 1 26852
= 26852 1
= 26852 208
refl 26852
law 26913
subst 26912 3556 51 4649 26914
subst 26911 1030 4611 4629 26915
subst 26910 26852 4611 26916 26914
subst 8798 4611 26852 26917 8803
mp 26908 26909 26918
intro 26919
mp 26856 4077 26920
* 0 26852
+ 26922 51
= 51 26923
spec 26860 0 4077
= 1 26923
= 26923 1
+ 0 51
spec 3 51 4077
= 26923 6948
= 26922 1
* 0 4611
spec 49 4611 4077
= 26922 48
refl 26922
law 26935
subst 26934 26852 4611 26916 26936
subst 26931 26932 0 26933 26937
refl 26923
law 26939
subst 26930 26922 0 26938 26940
subst 26927 26928 51 26929 26941
subst 26926 26923 51 26942 26940
mp 26924 26925 26943
intro 26944
mp 26862 26921 26945
intro 26946
mp 26865 4077 26947
= 2 17
imp 26949 89
all 26950
imp 26951 89
= 829 0
imp 26953 89
all 26954
imp 26955 89
imp 112 8976
imp 26956 26957
spec 9200 0 9201
spec 26958 5 26959
mp 366 26960 4077
spec 112 5 4077
mp 26952 26961 26962
mp 9867 9868 26963
intro 26964
dne 26965
intro 26966
intro 26967
gen 26968
gen 26969
mp 26900 4077 26970
mp 26865 26971 26947
intro 26972
mp 26903 26948 26973
intro 26974
mp 26906 26907 26975
intro 26976
mp 26850 26851 26977
intro 26978
gen 26979
mp 1075 26809 26980
intro 26981
imp 988 89
all 26983
imp 26984 89
imp 1027 26985
all 26986
imp 2045 89
all 26988
imp 26989 89
ind 1027
spec 26988 0 4077
spec 446 1 4077
mp 446 26992 26993
intro 26994
mp 26990 26991 26995
imp 2130 89
all 26997
imp 26998 89
spec 26997 1 4077
imp 2064 2130
imp 2062 27001
imp 957 2711
all 27003
all 27004
imp 27005 977
imp 27006 89
imp 27007 89
imp 362 27008
imp 27009 89
imp 27010 89
all 27011
imp 27012 89
imp 27013 89
all 27014
imp 27015 89
imp 414 27016
imp 15411 27017
all 27018
spec 992 17 4077
spec 27019 5 27020
spec 27002 1 27021
mp 949 27022 4077
mp 952 27023 4077
mp 988 27000 27024
intro 27025
mp 26999 4077 27026
intro 27027
spec 26997 208 4077
= 995 2105
imp 27030 89
all 27031
imp 27032 89
+ 2110 258
= 17 27034
imp 27035 89
all 27036
imp 27037 89
imp 27038 89
imp 27033 27039
imp 27040 89
imp 27041 89
imp 2102 27042
imp 27043 89
imp 27044 89
imp 362 27045
imp 27046 89
imp 27047 89
all 27048
imp 27049 89
imp 27050 89
all 27051
imp 27052 89
imp 1464 27053
imp 2062 27054
imp 27005 1008
imp 27056 89
imp 27057 89
imp 362 27058
imp 27059 89
imp 27060 89
all 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
imp 394 27066
imp 15411 27067
all 27068
spec 1023 17 4077
spec 27069 5 27070
spec 27055 1 27071
mp 949 27072 4077
mp 951 27073 4077
mp 1019 27029 27074
intro 27075
mp 26999 4077 27076
intro 27077
mp 952 27028 27078
intro 27079
dne 27080
mp 26999 4077 27081
intro 27082
gen 27083
mp 1026 4077 27084
intro 27085
dne 27086
intro 27087
gen 27088
mp 26987 26996 27089
gen 27090
mp 1029 26982 27091
intro 27092
+ 2103 1
= 27094 2766
imp 27095 89
all 27096
imp 27097 89
+ 2771 727
= 17 27099
imp 27100 89
all 27101
imp 27102 89
imp 27103 89
imp 27098 27104
imp 27105 89
imp 27106 89
imp 2794 27107
imp 27108 89
imp 27109 89
imp 362 27110
imp 27111 89
imp 27112 89
all 27113
imp 27114 89
imp 27115 89
all 27116
imp 27117 89
imp 27106 26003
imp 27119 89
imp 27120 89
all 27121
imp 27122 89
imp 27123 89
all 27124
spec 26023 183 26048
+ 2764 1
= 27127 5351
imp 27128 89
all 27129
imp 27130 89
+ 5356 953
= 17 27132
imp 27133 89
all 27134
imp 27135 89
imp 27136 89
imp 27131 27137
imp 27138 89
imp 27139 89
imp 16731 27140
imp 27141 89
imp 27142 89
imp 362 27143
imp 27144 89
imp 27145 89
all 27146
imp 27147 89
imp 27148 89
all 27149
imp 27150 89
+ 5349 1
= 27152 18527
imp 27153 89
all 27154
imp 27155 89
+ 18532 1564
= 17 27157
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
imp 27156 27162
imp 27163 89
imp 27164 89
imp 18524 27165
imp 27166 89
imp 27167 89
imp 362 27168
imp 27169 89
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
all 27174
imp 27175 89
imp 18831 27106
= 1563 2766
imp 27178 89
all 27179
imp 27180 89
+ 2771 545
= 17 27182
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
imp 27181 27187
imp 27188 89
imp 18832 27189
imp 27190 89
imp 27177 27191
imp 27192 89
= 127 355
imp 27194 89
all 27195
imp 27196 89
imp 27197 89
imp 353 27198
imp 27199 89
= 545 405
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
imp 403 27205
imp 27206 89
imp 5653 27207
= 545 419
imp 27209 89
all 27210
imp 27211 89
imp 27212 89
imp 418 27213
imp 27214 89
imp 5655 27215
imp 27216 89
imp 27208 27217
imp 27218 89
imp 23433 27219
imp 5345 27220
all 27221
all 27222
= 127 27132
imp 27224 89
all 27225
imp 27226 89
imp 27227 89
imp 27131 27228
imp 27229 89
imp 27230 89
imp 27223 27231
imp 27232 89
imp 27233 89
imp 27200 27234
imp 27235 89
imp 27236 89
all 27237
imp 27238 89
spec 27174 5 4077
spec 27237 1 4077
= 246 10003
imp 27242 89
all 27243
imp 27244 89
+ 23994 0
= 142 27246
imp 27247 89
all 27248
imp 27249 89
imp 27250 89
imp 27245 27251
imp 27252 89
spec 26178 0 26179
mp 26157 27254 26181
mp 27253 27255 4077
mp 362 4077 27256
= 396 26188
imp 27258 89
all 27259
imp 27260 89
+ 26193 6
= 382 27262
imp 27263 89
all 27264
imp 27265 89
imp 27266 89
imp 27261 27267
imp 27268 89
spec 26241 208 26245
mp 26205 27270 26254
imp 2704 27269
= 7 26188
imp 27273 89
all 27274
imp 27275 89
+ 26193 5
= 382 27277
imp 27278 89
all 27279
imp 27280 89
imp 27281 89
imp 27276 27282
imp 27283 89
imp 2706 27284
imp 27285 89
imp 27272 27286
= 396 26211
imp 27288 89
all 27289
imp 27290 89
+ 26216 6
= 683 27292
imp 27293 89
all 27294
imp 27295 89
imp 27296 89
imp 27291 27297
imp 27298 89
imp 6369 27299
imp 6369 89
imp 27301 26224
imp 27302 89
imp 27300 27303
imp 27304 89
imp 26270 27305
imp 4975 27306
= 396 26286
imp 27308 89
all 27309
imp 27310 89
+ 26291 6
= 854 27312
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 27311 27317
imp 27318 89
imp 5682 27319
= 7 26286
imp 27321 89
all 27322
imp 27323 89
+ 26291 5
= 854 27325
imp 27326 89
all 27327
imp 27328 89
imp 27329 89
imp 27324 27330
imp 27331 89
imp 5684 27332
imp 27333 89
imp 27320 27334
imp 27335 89
imp 863 27336
imp 1856 27337
all 27338
spec 27339 5 4077
spec 27307 1 27340
mp 1468 27341 4077
mp 25998 27342 26468
mp 27272 4077 4077
intro 27344
intro 27345
mp 27287 27343 27346
intro 27347
dne 27348
mp 2704 27349 4077
mp 27269 27271 27350
intro 27351
mp 2705 4077 27352
spec 26241 1 26245
mp 26205 27354 26254
mp 27285 4077 4077
intro 27356
intro 27357
mp 27287 27343 27358
intro 27359
dne 27360
mp 2706 27361 4077
mp 27284 27355 27362
intro 27363
mp 2707 27353 27364
intro 27365
intro 27366
mp 1468 27367 26485
mp 2710 4077 27368
intro 27369
imp 5651 1992
all 27371
= 10429 26493
imp 27373 89
all 27374
imp 27375 89
+ 26498 183
= 545 27377
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
imp 27376 27382
imp 27383 89
imp 27372 27384
imp 27372 89
= 184 26493
imp 27387 89
all 27388
imp 27389 89
+ 26498 17
= 545 27391
imp 27392 89
all 27393
imp 27394 89
imp 27395 89
imp 27390 27396
imp 27397 89
imp 27386 27398
imp 27399 89
imp 27385 27400
imp 27401 89
imp 2702 391
imp 5651 27403
all 27404
= 396 26509
imp 27406 89
all 27407
imp 27408 89
+ 26514 6
= 545 27410
imp 27411 89
all 27412
imp 27413 89
imp 27414 89
imp 27409 27415
imp 27416 89
imp 27405 27417
imp 27405 89
= 7 26509
imp 27420 89
all 27421
imp 27422 89
+ 26514 5
= 545 27424
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
imp 27423 27429
imp 27430 89
imp 27419 27431
imp 27432 89
imp 27418 27433
imp 27434 89
subst 27435 382 1 26710 4077
subst 27402 683 5 26507 27436
mp 2710 4077 27437
intro 27438
mp 26186 27370 27439
intro 27440
dne 27441
intro 27442
intro 27443
gen 27444
gen 27445
mp 2794 4077 27446
mp 27106 27447 4077
intro 27448
mp 27109 27257 27449
intro 27450
mp 27112 27241 27451
intro 27452
mp 27239 27240 27453
intro 27454
intro 27455
mp 27177 4077 13580
mp 18831 4077 4077
intro 27458
dne 27459
intro 27460
mp 27190 27457 27461
intro 27462
mp 27193 27456 27463
intro 27464
mp 27119 4077 26734
intro 27466
dne 27467
mp 26002 27465 27468
intro 27469
mp 27106 4077 4077
intro 27471
intro 27472
mp 27119 4077 27473
intro 27474
dne 27475
mp 27106 27470 27476
intro 27477
mp 27120 27478 4077
mp 27176 4077 27479
intro 27480
gen 27481
mp 27122 4077 27482
intro 27483
dne 27484
mp 27151 4077 27485
intro 27486
gen 27487
mp 27125 27126 27488
intro 27489
dne 27490
intro 27491
mp 939 4077 26764
intro 27493
dne 27494
mp 843 27492 27495
intro 27496
mp 937 4077 4077
intro 27498
intro 27499
mp 939 4077 27500
intro 27501
dne 27502
mp 937 27497 27503
intro 27504
mp 940 4077 4077
intro 27506
intro 27507
mp 942 4077 27508
intro 27509
dne 27510
mp 940 27505 27511
intro 27512
mp 942 4077 23939
intro 27514
dne 27515
mp 362 27513 27516
intro 27517
mp 943 27518 4077
mp 27118 4077 27519
intro 27520
gen 27521
mp 945 4077 27522
intro 27523
dne 27524
mp 22985 4077 27525
intro 27526
gen 27527
mp 948 4077 27528
intro 27529
dne 27530
intro 27531
intro 27532
gen 27533
gen 27534
gen 27535
mp 1024 27093 27536
intro 27537
imp 27189 89
imp 2794 27539
imp 27540 89
imp 27541 89
imp 362 27542
imp 27543 89
imp 27544 89
all 27545
imp 27546 89
imp 27547 89
all 27548
imp 27549 89
imp 27189 26003
imp 27551 89
imp 27552 89
all 27553
imp 27554 89
imp 27555 89
all 27556
spec 26023 17 26048
= 7709 5351
imp 27559 89
all 27560
imp 27561 89
+ 5356 382
= 17 27563
imp 27564 89
all 27565
imp 27566 89
imp 27567 89
imp 27562 27568
imp 27569 89
imp 27570 89
imp 16731 27571
imp 27572 89
imp 27573 89
imp 362 27574
imp 27575 89
imp 27576 89
all 27577
imp 27578 89
imp 27579 89
all 27580
imp 27581 89
= 5924 18527
imp 27583 89
all 27584
imp 27585 89
+ 18532 683
= 17 27587
imp 27588 89
all 27589
imp 27590 89
imp 27591 89
imp 27586 27592
imp 27593 89
imp 27594 89
imp 18524 27595
imp 27596 89
imp 27597 89
imp 362 27598
imp 27599 89
imp 27600 89
all 27601
imp 27602 89
imp 27603 89
all 27604
imp 27605 89
= 127 27563
imp 27607 89
all 27608
imp 27609 89
imp 27610 89
imp 27562 27611
imp 27612 89
imp 27613 89
imp 27223 27614
imp 27615 89
imp 27616 89
imp 27200 27617
imp 27618 89
imp 27619 89
all 27620
imp 27621 89
spec 27604 5 4077
spec 27620 1 4077
mp 27189 27447 4077
intro 27625
mp 27541 27257 27626
intro 27627
mp 27544 27624 27628
intro 27629
mp 27622 27623 27630
intro 27631
intro 27632
mp 27177 4077 27461
mp 27190 27634 13580
intro 27635
mp 27193 27633 27636
intro 27637
mp 27551 4077 26734
intro 27639
dne 27640
mp 26002 27638 27641
intro 27642
mp 27189 4077 4077
intro 27644
intro 27645
mp 27551 4077 27646
intro 27647
dne 27648
mp 27189 27643 27649
intro 27650
mp 27552 27651 4077
mp 27606 4077 27652
intro 27653
gen 27654
mp 27554 4077 27655
intro 27656
dne 27657
mp 27582 4077 27658
intro 27659
gen 27660
mp 27557 27558 27661
intro 27662
dne 27663
intro 27664
mp 843 27665 27495
intro 27666
mp 937 27667 27503
intro 27668
mp 940 27669 27511
intro 27670
mp 362 27671 27516
intro 27672
mp 943 27673 4077
mp 27550 4077 27674
intro 27675
gen 27676
mp 945 4077 27677
intro 27678
dne 27679
mp 23109 4077 27680
intro 27681
gen 27682
mp 948 4077 27683
intro 27684
dne 27685
intro 27686
intro 27687
gen 27688
gen 27689
gen 27690
mp 993 27538 27691
intro 27692
* 258 683
s 27694
= 7 27695
imp 27696 89
all 27697
imp 27698 89
* 1 27695
+ 27700 5
= 854 27701
imp 27702 89
all 27703
imp 27704 89
imp 27705 89
imp 27699 27706
imp 27707 89
imp 27708 89
all 27709
imp 896 89
all 27711
imp 27712 89
= 1543 374
imp 27714 89
all 27715
imp 27716 89
imp 27717 89
imp 372 27718
imp 27719 89
imp 27720 89
all 27721
imp 27722 89
all 27723
spec 518 382 4077
spec 27724 545 27725
spec 27713 5 27726
= 184 27695
imp 27728 89
all 27729
imp 27730 89
+ 27700 17
= 854 27732
imp 27733 89
all 27734
imp 27735 89
imp 27736 89
imp 27731 27737
imp 27738 89
* 725 854
s 27740
= 7 27741
imp 27742 89
all 27743
imp 27744 89
* 1 27741
+ 27746 5
= 887 27747
imp 27748 89
all 27749
imp 27750 89
imp 27751 89
imp 27745 27752
imp 27753 89
* 725 382
s 27755
= 184 27756
imp 27757 89
all 27758
imp 27759 89
* 1 27756
+ 27761 17
= 683 27762
imp 27763 89
all 27764
imp 27765 89
imp 27766 89
imp 27760 27767
imp 27768 89
= 7 27756
imp 27770 89
all 27771
imp 27772 89
+ 27761 5
= 683 27774
imp 27775 89
all 27776
imp 27777 89
imp 27778 89
imp 27773 27779
imp 27780 89
imp 27781 119
imp 27769 27782
s 15087
= 184 27784
imp 27785 89
all 27786
imp 27787 89
* 1 27784
+ 27789 17
= 854 27790
imp 27791 89
all 27792
imp 27793 89
imp 27794 89
imp 27788 27795
imp 27796 89
= 7 27784
imp 27798 89
all 27799
imp 27800 89
+ 27789 5
= 854 27802
imp 27803 89
all 27804
imp 27805 89
imp 27806 89
imp 27801 27807
imp 27808 89
imp 27809 119
imp 27797 27810
all 27811
* 258 854
s 27813
= 184 27814
imp 27815 89
all 27816
imp 27817 89
* 1 27814
+ 27819 17
= 887 27820
imp 27821 89
all 27822
imp 27823 89
imp 27824 89
imp 27818 27825
imp 27826 89
= 7 27814
imp 27828 89
all 27829
imp 27830 89
+ 27819 5
= 887 27832
imp 27833 89
all 27834
imp 27835 89
imp 27836 89
imp 27831 27837
imp 27838 89
imp 27839 119
imp 27827 27840
all 27841
all 27842
= 1543 631
imp 27844 89
all 27845
imp 27846 89
imp 27847 89
imp 629 27848
imp 27849 89
= 1543 781
imp 27851 89
all 27852
imp 27853 89
imp 27854 89
imp 780 27855
imp 27856 89
imp 27857 119
imp 27850 27858
all 27859
all 27860
all 27861
spec 794 545 4077
spec 27862 142 27863
spec 27843 17 27864
spec 27812 1 27865
spec 27783 5 27866
imp 27754 27781
imp 12143 27868
imp 847 26336
all 27870
spec 27871 17 4077
spec 27869 1 27872
mp 9677 27873 4077
mp 27708 27874 4077
mp 23584 27867 27875
mp 23784 27876 4077
subst 27754 1 5 27877 4077
mp 27739 4077 27878
intro 27879
gen 27880
mp 27710 27727 27881
intro 27882
dne 27883
intro 27884
intro 27885
intro 27886
gen 27887
gen 27888
gen 27889
gen 27890
gen 27891
gen 27892
gen 27893
mp 921 27693 27894
intro 27895
imp 544 485
imp 250 27897
all 27898
= 12966 5
imp 27900 89
all 27901
imp 27902 89
imp 27903 89
imp 27899 27904
imp 27905 89
imp 27906 89
imp 250 27907
imp 27908 89
imp 27909 89
all 27910
+ 15420 1
= 27912 5
imp 27913 89
all 27914
imp 27915 89
imp 27916 89
imp 488 27917
imp 27918 89
imp 27919 89
imp 250 27920
imp 27921 89
imp 27922 89
all 27923
imp 27924 89
spec 498 128 4077
spec 27925 5 27926
imp 896 381
imp 1273 27928
all 27929
all 27930
imp 27931 89
imp 1429 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
imp 27937 89
all 27938
imp 27939 89
imp 863 814
imp 847 27941
all 27942
all 27943
imp 27944 89
all 27945
= 8 545
imp 27947 89
all 27948
imp 27949 89
imp 27950 485
imp 250 27951
all 27952
imp 896 814
imp 1273 27954
all 27955
all 27956
imp 27957 89
all 27958
imp 27959 89
imp 18234 27960
imp 27953 27961
imp 250 27962
= 6686 5
imp 27964 89
all 27965
imp 27966 89
imp 26335 814
imp 676 27968
all 27969
all 27970
imp 27971 89
all 27972
imp 27973 89
imp 27967 27974
imp 488 27975
imp 250 27976
all 27977
= 1702 685
imp 27979 89
all 27980
imp 27981 89
imp 27982 89
imp 682 27983
imp 27984 89
imp 27985 814
imp 676 27986
all 27987
all 27988
imp 27989 89
all 27990
imp 27991 89
imp 23663 27992
imp 488 27993
imp 250 27994
all 27995
all 27996
spec 827 142 4077
spec 27997 127 27998
spec 27978 17 27999
spec 27963 1 28000
mp 250 28001 4077
mp 27899 28002 4077
= 7634 12965
imp 28004 89
all 28005
imp 28006 89
= 6914 15420
imp 28008 89
all 28009
imp 28010 89
imp 27916 18234
imp 28011 28012
= 6686 17
imp 28014 89
all 28015
imp 28016 89
imp 123 27967
imp 28017 28018
all 28019
spec 140 142 4077
spec 28020 8435 28021
spec 28013 1 28022
= 8435 8435
spec 28005 5 4077
refl 8435
law 28026
mp 28024 28025 28027
intro 28028
mp 28007 28023 28029
mp 27903 28030 4077
mp 12958 28003 28031
imp 26335 381
imp 1468 28033
all 28034
all 28035
imp 28036 89
imp 13647 28037
imp 28038 89
imp 28039 89
all 28040
imp 28041 89
imp 28042 89
all 28043
imp 28044 89
s 10065
= 726 28046
imp 28047 89
all 28048
imp 28049 89
* 1 28046
+ 28051 142
= 5 28052
imp 28053 89
all 28054
imp 28055 89
imp 28056 89
imp 28050 28057
imp 28058 89
= 142 25991
imp 28060 89
all 28061
imp 28062 89
imp 28063 89
imp 25989 28064
imp 28065 89
= 127 25991
imp 28067 89
all 28068
imp 28069 89
imp 28070 89
imp 25989 28071
imp 28072 89
imp 28066 28073
imp 1273 28074
all 28075
all 28076
imp 28077 89
imp 28059 28078
imp 28079 89
imp 28080 89
all 28081
imp 27950 390
imp 250 28083
all 28084
imp 21575 662
imp 250 28086
all 28087
* 953 142
s 28089
= 184 28090
imp 28091 89
all 28092
imp 28093 89
* 1 28090
+ 28095 17
= 5 28096
imp 28097 89
all 28098
imp 28099 89
imp 28100 89
imp 28094 28101
imp 28102 89
= 545 685
imp 28104 89
all 28105
imp 28106 89
imp 28107 89
imp 682 28108
imp 28109 89
imp 28110 699
imp 1468 28111
all 28112
all 28113
imp 28114 89
imp 28103 28115
imp 28116 89
imp 28117 89
all 28118
imp 28119 89
imp 481 28120
imp 28088 28121
imp 301 28122
imp 481 549
imp 250 28124
all 28125
= 5 23777
imp 28127 89
all 28128
imp 28129 89
imp 28130 89
imp 23776 28131
imp 28132 89
= 382 856
imp 28134 89
all 28135
imp 28136 89
imp 28137 89
imp 853 28138
imp 28139 89
= 127 856
imp 28141 89
all 28142
imp 28143 89
imp 28144 89
imp 853 28145
imp 28146 89
imp 28140 28147
imp 676 28148
all 28149
all 28150
imp 28151 89
imp 28133 28152
imp 28153 89
imp 28154 89
all 28155
imp 28156 89
imp 544 28157
imp 28126 28158
imp 540 28159
all 28160
spec 715 1 4077
spec 714 5 28162
spec 28161 127 28163
spec 28123 17 28164
mp 326 28165 4077
mp 28085 28166 4077
= 27912 17
imp 28168 89
all 28169
imp 28170 89
= 128 15420
imp 28172 89
all 28173
imp 28174 89
= 143 15423
imp 28176 89
all 28177
imp 28178 89
+ 15423 1
= 28180 5
imp 28181 89
all 28182
imp 28183 89
imp 28184 799
imp 28179 28185
spec 18383 12965 18384
spec 28186 5 28187
= 12865 12965
spec 28173 545 4077
spec 7676 545 7677
mp 28189 28190 28191
intro 28192
mp 28175 28188 28193
mp 28171 28194 4077
mp 132 28167 28195
imp 26358 381
imp 1542 28197
all 28198
all 28199
imp 28200 89
imp 7721 28201
imp 28202 89
imp 28203 89
all 28204
imp 28205 89
imp 28206 89
all 28207
imp 28208 89
spec 28207 1 4077
imp 896 28073
imp 1273 28211
all 28212
all 28213
imp 28214 89
imp 28059 28215
imp 28216 89
spec 28040 17 4077
mp 28059 4077 4077
= 545 26263
imp 28220 89
all 28221
imp 28222 89
imp 28223 89
imp 26261 28224
imp 28225 89
= 142 26263
imp 28227 89
all 28228
imp 28229 89
imp 28230 89
imp 26261 28231
imp 28232 89
imp 28226 28233
imp 4949 28234
= 545 856
imp 28236 89
all 28237
imp 28238 89
imp 28239 89
imp 853 28240
imp 28241 89
imp 28140 28242
imp 1542 28243
all 28244
spec 28245 5 4077
spec 28235 1 28246
mp 1273 28247 4077
* 258 887
s 28249
= 7 28250
imp 28251 89
all 28252
imp 28253 89
* 1 28250
+ 28255 5
= 1543 28256
imp 28257 89
all 28258
imp 28259 89
imp 28260 89
imp 28254 28261
imp 28262 89
imp 28263 28226
imp 4949 28264
imp 26358 28140
imp 1542 28266
all 28267
spec 28268 5 4077
spec 28265 1 28269
mp 1273 28270 4077
mp 896 28271 4077
mp 28066 28248 28272
intro 28273
intro 28274
gen 28275
gen 28276
mp 28214 28219 28277
intro 28278
mp 28217 28218 28279
intro 28280
mp 28042 28210 28281
intro 28282
intro 28283
mp 28077 4077 4077
intro 28285
intro 28286
mp 28079 4077 28287
intro 28288
dne 28289
mp 28077 28284 28290
intro 28291
intro 28219
intro 28293
mp 28079 4077 28294
intro 28295
dne 28296
mp 28059 28292 28297
intro 28298
mp 28080 28299 4077
mp 28209 4077 28300
intro 28301
gen 28302
mp 28082 28196 28303
intro 28304
dne 28305
mp 28045 4077 28306
intro 28307
gen 28308
mp 27946 28032 28309
intro 28310
dne 28311
intro 28312
mp 27903 4077 4077
intro 28314
intro 28315
mp 27905 4077 28316
intro 28317
dne 28318
mp 27903 28313 28319
intro 28320
mp 27899 4077 4077
intro 28322
intro 28323
mp 27905 4077 28324
intro 28325
dne 28326
mp 27899 28321 28327
intro 28328
mp 27906 4077 4077
intro 28330
intro 28331
mp 27908 4077 28332
intro 28333
dne 28334
mp 27906 28329 28335
intro 28336
mp 250 4077 4077
intro 28338
intro 28339
mp 27908 4077 28340
intro 28341
dne 28342
mp 250 28337 28343
intro 28344
mp 27909 28345 4077
mp 27940 4077 28346
intro 28347
gen 28348
mp 27911 27927 28349
intro 28350
dne 28351
gen 28352
gen 28353
gen 28354
gen 28355
mp 880 27896 28356
intro 28357
imp 863 28073
imp 2347 28359
all 28360
all 28361
imp 28362 89
all 28363
imp 28364 89
imp 481 28365
all 28366
spec 28366 5 4077
mp 9382 28368 9429
intro 28369
= 184 725
imp 28371 89
all 28372
imp 28373 89
imp 28374 28359
all 28375
all 28376
imp 28377 89
all 28378
imp 28379 89
imp 280 28380
imp 28366 28381
all 28382
imp 366 815
all 28384
all 28385
imp 28386 89
all 28387
imp 28388 89
imp 26952 28389
ind 28366
= 0 374
imp 28392 89
all 28393
imp 28394 89
imp 28395 89
imp 372 28396
imp 28397 89
imp 25998 28398
imp 366 28399
all 28400
all 28401
spec 28387 0 4077
mp 28402 28403 26970
intro 28404
intro 28405
mp 28390 28391 28406
mp 481 4077 4077
= 184 727
imp 28409 89
all 28410
imp 28411 89
imp 896 699
imp 28412 28413
all 28414
all 28415
imp 28416 89
all 28417
imp 28418 89
imp 26270 89
all 28420
imp 863 89
all 28422
imp 28423 89
= 887 374
imp 28425 89
all 28426
imp 28427 89
imp 28428 89
imp 372 28429
imp 28430 89
imp 28431 89
all 28432
imp 28433 89
all 28434
spec 518 545 4077
spec 28435 142 28436
spec 28424 5 28437
imp 26335 28147
imp 957 28439
all 28440
all 28441
imp 28442 89
all 28443
imp 28444 89
= 184 15219
imp 28446 89
all 28447
imp 28448 89
* 1 15219
+ 28450 17
= 5 28451
imp 28452 89
all 28453
imp 28454 89
imp 28455 89
imp 28449 28456
imp 28457 89
imp 28242 28147
imp 847 28459
all 28460
all 28461
imp 28462 89
imp 28458 28463
imp 28464 89
imp 28465 89
all 28466
imp 27950 386
imp 250 28468
all 28469
* 727 382
s 28471
= 184 28472
imp 28473 89
all 28474
imp 28475 89
* 1 28472
+ 28477 17
= 5 28478
imp 28479 89
all 28480
imp 28481 89
imp 28482 89
imp 28476 28483
imp 28484 89
= 382 889
imp 28486 89
all 28487
imp 28488 89
imp 28489 89
imp 886 28490
imp 28491 89
= 127 889
imp 28493 89
all 28494
imp 28495 89
imp 28496 89
imp 886 28497
imp 28498 89
imp 28492 28499
imp 1273 28500
all 28501
all 28502
imp 28503 89
imp 28485 28504
imp 28505 89
imp 28506 89
all 28507
imp 28508 89
imp 27950 28509
imp 28470 28510
imp 3386 28511
imp 481 2022
imp 250 28513
all 28514
= 5 27732
imp 28516 89
all 28517
imp 28518 89
imp 28519 89
imp 27731 28520
imp 28521 89
= 683 26328
imp 28523 89
all 28524
imp 28525 89
imp 28526 89
imp 26326 28527
imp 28528 89
= 127 26328
imp 28530 89
all 28531
imp 28532 89
imp 28533 89
imp 26326 28534
imp 28535 89
imp 28529 28536
imp 676 28537
all 28538
all 28539
imp 28540 89
imp 28522 28541
imp 28542 89
imp 28543 89
all 28544
imp 28545 89
imp 21575 28546
imp 28515 28547
imp 1836 28548
all 28549
= 854 685
imp 28551 89
all 28552
imp 28553 89
imp 28554 89
imp 682 28555
imp 28556 89
imp 28557 699
imp 676 28558
all 28559
all 28560
imp 28561 89
imp 672 28562
imp 28563 89
imp 28564 89
all 28565
imp 28566 89
imp 481 28567
imp 665 28568
imp 301 28569
all 28570
all 28571
spec 715 5 4077
spec 28572 127 28573
spec 28550 17 28574
spec 28512 1 28575
mp 540 28576 4077
= 8 683
imp 28578 89
all 28579
imp 28580 89
imp 28581 386
imp 250 28582
spec 28583 1 4077
mp 250 28584 4077
= 143 382
imp 28586 89
all 28587
imp 28588 89
imp 12958 123
imp 13509 28590
spec 140 1 4077
spec 139 127 28592
spec 28591 545 28593
mp 544 28594 4077
mp 28589 28595 4077
mp 21575 28585 28596
intro 28597
intro 28598
gen 28599
mp 552 28577 28600
= 6686 142
imp 28602 89
all 28603
imp 28604 89
imp 23663 123
imp 26475 28606
spec 139 382 28592
spec 28607 127 28608
* 725 683
s 28610
= 7 28611
imp 28612 89
all 28613
imp 28614 89
* 1 28611
+ 28616 5
= 854 28617
imp 28618 89
all 28619
imp 28620 89
imp 28621 89
imp 28615 28622
imp 28623 89
imp 6735 89
all 28625
imp 28626 89
imp 28624 28627
= 8 887
imp 28629 89
all 28630
imp 28631 89
imp 896 28632
all 28633
= 8 1543
imp 28635 89
all 28636
imp 28637 89
imp 27720 28638
all 28639
all 28640
spec 720 382 4077
spec 28641 545 28642
spec 28634 17 28643
spec 28628 1 28644
mp 26270 28645 4077
mp 28581 28609 28646
mp 28605 28647 4077
mp 544 28601 28648
imp 26358 28499
imp 2099 28650
all 28651
all 28652
imp 28653 89
all 28654
imp 28655 89
spec 28654 1 4077
imp 11883 89
= 829 683
imp 28659 89
all 28660
imp 28661 89
= 382 27832
imp 28663 89
all 28664
imp 28665 89
imp 28666 89
imp 27831 28667
imp 28668 89
= 142 27832
imp 28670 89
all 28671
imp 28672 89
imp 28673 89
imp 27831 28674
imp 28675 89
imp 28669 28676
imp 28662 28677
= 545 26328
imp 28679 89
all 28680
imp 28681 89
imp 28682 89
imp 26326 28683
imp 28684 89
imp 28529 28685
imp 1468 28686
all 28687
spec 28688 5 4077
spec 28678 1 28689
mp 847 28690 4077
* 258 1543
s 28692
= 7 28693
imp 28694 89
all 28695
imp 28696 89
* 1 28693
+ 28698 5
= 1702 28699
imp 28700 89
all 28701
imp 28702 89
imp 28703 89
imp 28697 28704
imp 28705 89
imp 28706 28669
imp 28662 28707
imp 26382 28529
imp 1468 28709
all 28710
spec 28711 5 4077
spec 28708 1 28712
mp 847 28713 4077
mp 26335 28714 4077
mp 28242 28691 28715
intro 28716
spec 26477 545 26478
spec 26480 545 26481
mp 957 28719 4077
mp 20967 28718 28720
mp 28658 28721 4077
mp 847 28717 28722
mp 28147 4077 28723
intro 28724
* 6 854
s 28726
= 184 28727
imp 28728 89
all 28729
imp 28730 89
* 1 28727
+ 28732 17
= 142 28733
imp 28734 89
all 28735
imp 28736 89
imp 28737 89
imp 28731 28738
imp 28739 89
subst 321 5 545 4077 6994
* 953 887
s 28742
= 7 28743
imp 28744 89
all 28745
imp 28746 89
* 1 28743
+ 28748 5
= 1543 28749
imp 28750 89
all 28751
imp 28752 89
imp 28753 89
imp 28747 28754
imp 28755 89
* 1564 854
s 28757
= 7 28758
imp 28759 89
all 28760
imp 28761 89
* 1 28758
+ 28763 5
= 142 28764
imp 28765 89
all 28766
imp 28767 89
imp 28768 89
imp 28762 28769
imp 28770 89
= 726 28743
imp 28772 89
all 28773
imp 28774 89
+ 28748 142
= 1543 28776
imp 28777 89
all 28778
imp 28779 89
imp 28780 89
imp 28775 28781
imp 28782 89
* 1564 1543
s 28784
= 1563 28785
imp 28786 89
all 28787
imp 28788 89
* 1 28785
+ 28790 545
= 1702 28791
imp 28792 89
all 28793
imp 28794 89
imp 28795 89
imp 28789 28796
imp 28797 89
= 7 28785
imp 28799 89
all 28800
imp 28801 89
+ 28790 5
= 1702 28803
imp 28804 89
all 28805
imp 28806 89
imp 28807 89
imp 28802 28808
imp 28809 89
imp 28810 5465
imp 28798 28811
* 1800 1702
s 28813
= 184 28814
imp 28815 89
all 28816
imp 28817 89
* 1 28814
+ 28819 17
= 1778 28820
imp 28821 89
all 28822
imp 28823 89
imp 28824 89
imp 28818 28825
imp 28826 89
= 7 28814
imp 28828 89
all 28829
imp 28830 89
+ 28819 5
= 1778 28832
imp 28833 89
all 28834
imp 28835 89
imp 28836 89
imp 28831 28837
imp 28838 89
imp 28839 119
imp 28827 28840
all 28841
* 258 1778
s 28843
= 184 28844
imp 28845 89
all 28846
imp 28847 89
* 1 28844
+ 28849 17
= 1783 28850
imp 28851 89
all 28852
imp 28853 89
imp 28854 89
imp 28848 28855
imp 28856 89
= 7 28844
imp 28858 89
all 28859
imp 28860 89
+ 28849 5
= 1783 28862
imp 28863 89
all 28864
imp 28865 89
imp 28866 89
imp 28861 28867
imp 28868 89
imp 28869 119
imp 28857 28870
all 28871
all 28872
= 6039 631
imp 28874 89
all 28875
imp 28876 89
imp 28877 89
imp 629 28878
imp 28879 89
= 6039 781
imp 28881 89
all 28882
imp 28883 89
imp 28884 89
imp 780 28885
imp 28886 89
imp 28887 119
imp 28880 28888
all 28889
all 28890
all 28891
spec 794 887 4077
spec 28892 854 28893
spec 28873 545 28894
spec 28842 127 28895
spec 28812 1 28896
mp 28783 28897 4077
mp 28756 28898 4077
subst 28771 127 1 28899 4077
intro 28900
* 6 1543
s 28902
= 184 28903
imp 28904 89
all 28905
imp 28906 89
* 1 28903
+ 28908 17
= 1702 28909
imp 28910 89
all 28911
imp 28912 89
imp 28913 89
imp 28907 28914
imp 28915 89
refl 545
law 28917
subst 13956 545 5 28741 28918
subst 28916 5 545 28919 4077
mp 28756 28901 28920
subst 28740 545 5 28741 28921
mp 28147 4077 28922
intro 28923
mp 28658 28725 28924
intro 28925
dne 28926
intro 28927
intro 28928
gen 28929
gen 28930
mp 28442 28657 28931
intro 28932
intro 28933
mp 28462 4077 4077
intro 28935
intro 28936
mp 28464 4077 28937
intro 28938
dne 28939
mp 28462 28934 28940
intro 28941
mp 28458 4077 4077
intro 28943
intro 28944
mp 28464 4077 28945
intro 28946
dne 28947
mp 28458 28942 28948
intro 28949
mp 28465 28950 4077
mp 28656 4077 28951
intro 28952
gen 28953
mp 28467 28649 28954
intro 28955
dne 28956
mp 28445 4077 28957
intro 28958
gen 28959
mp 28421 28438 28960
intro 28961
dne 28962
mp 28419 4077 28963
intro 28964
gen 28965
mp 28364 28408 28966
intro 28967
dne 28968
intro 28969
imp 201 123
imp 10552 28971
spec 139 208 28592
spec 28972 17 28973
mp 117 28974 18344
mp 280 28975 4077
mp 481 28970 28976
intro 28977
intro 28978
gen 28979
mp 28383 28407 28980
mp 28367 28370 28981
intro 28982
intro 28983
intro 28984
gen 28985
gen 28986
gen 28987
gen 28988
mp 828 28358 28989
intro 28990
+ 639 5
= 28992 545
imp 28993 89
all 28994
imp 28995 89
imp 28996 89
imp 780 28997
imp 28998 89
+ 639 17
= 29000 545
imp 29001 89
all 29002
imp 29003 89
imp 29004 89
imp 629 29005
imp 29006 89
= 829 15219
imp 29008 89
all 29009
imp 29010 89
* 15219 1
+ 29012 127
= 29013 382
imp 29014 89
all 29015
imp 29016 89
imp 29017 89
imp 29011 29018
imp 29019 89
= 7 15219
imp 29021 89
all 29022
imp 29023 89
+ 29012 5
= 29025 382
imp 29026 89
all 29027
imp 29028 89
imp 29029 89
imp 29024 29030
imp 29031 89
imp 29032 2304
imp 29020 29033
* 28472 1
+ 29035 17
= 29036 683
imp 29037 89
all 29038
imp 29039 89
imp 29040 89
imp 28476 29041
imp 29042 89
= 7 28472
imp 29044 89
all 29045
imp 29046 89
+ 29035 5
= 29048 683
imp 29049 89
all 29050
imp 29051 89
imp 29052 89
imp 29047 29053
imp 29054 89
imp 29055 119
imp 29043 29056
all 29057
= 751 854
imp 29059 89
all 29060
imp 29061 89
imp 29062 89
imp 750 29063
imp 29064 89
= 264 854
imp 29066 89
all 29067
imp 29068 89
imp 29069 89
imp 262 29070
imp 29071 89
imp 29072 119
imp 29065 29073
all 29074
all 29075
spec 770 142 4077
spec 29076 367 29077
spec 29058 5 29078
spec 29034 1 29079
+ 28450 5
= 382 29081
imp 29082 89
all 29083
imp 29084 89
imp 29085 89
imp 29024 29086
imp 29087 89
imp 29088 29032
* 678 1
+ 29090 5
= 29091 683
imp 29092 89
all 29093
imp 29094 89
imp 29095 89
imp 682 29096
imp 29097 89
imp 692 29098
all 29099
= 854 374
imp 29101 89
all 29102
imp 29103 89
imp 29104 89
imp 372 29105
imp 29106 89
= 501 854
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
imp 372 29112
imp 29113 89
imp 29107 29114
all 29115
all 29116
spec 775 142 4077
spec 29117 127 29118
spec 29100 17 29119
spec 29089 5 29120
mp 638 29121 4077
mp 29007 29080 29122
spec 29089 1 29120
mp 788 29124 4077
mp 28999 29123 29125
intro 29126
intro 29127
gen 29128
gen 29129
gen 29130
gen 29131
gen 29132
mp 795 28991 29133
intro 29134
mp 372 4077 4077
intro 29136
intro 29137
mp 380 4077 29138
intro 29139
dne 29140
mp 372 4077 29141
mp 378 4077 4077
intro 29143
intro 29144
mp 380 4077 29145
intro 29146
dne 29147
spec 29002 1 4077
* 597 5
+ 29150 17
= 29151 1
subst 4127 142 374 4077 14384
= 29151 42
= 639 630
spec 66 368 4077
spec 29155 1 29156
refl 501
law 29158
subst 29154 500 373 29157 29159
subst 29152 374 142 29153 29160
mp 502 29149 29161
intro 29162
mp 29004 4077 29163
intro 29164
gen 29165
mp 377 29148 29166
intro 29167
dne 29168
mp 505 29142 29169
intro 29170
intro 29171
gen 29172
gen 29173
gen 29174
gen 29175
mp 776 29135 29176
intro 29177
imp 737 89
all 29179
+ 732 17
= 733 29181
= 10299 7675
imp 29183 4915
spec 21689 17 21690
spec 29184 732 29185
+ 9080 142
= 29187 1
= 382 1
* 727 1
+ 29190 127
+ 9080 127
= 29191 29192
= 829 727
imp 29194 89
all 29195
imp 29196 89
= 726 953
imp 29198 89
all 29199
imp 29200 89
+ 1293 127
= 29202 382
+ 29190 142
= 29204 382
imp 29205 219
imp 29203 29206
imp 29201 29207
= 1563 1564
imp 29209 89
all 29210
imp 29211 89
+ 1485 142
= 29213 683
* 953 1
+ 29215 545
= 29216 683
imp 29217 219
imp 29214 29218
imp 29212 29219
all 29220
= 7709 1800
imp 29222 89
all 29223
imp 29224 89
+ 1565 545
= 29226 854
* 1564 1
+ 29228 17
= 29229 854
imp 29230 219
imp 29227 29231
imp 29225 29232
all 29233
all 29234
= 726 5341
imp 29236 89
all 29237
imp 29238 89
+ 1860 127
= 29240 887
* 1800 1
+ 29242 17
= 29243 887
imp 29244 219
imp 29241 29245
imp 29239 29246
all 29247
all 29248
all 29249
all 21620
spec 745 545 4077
spec 29251 142 29252
spec 29250 17 29253
spec 29235 127 29254
spec 29221 1 29255
spec 29208 5 29256
mp 29197 29257 4077
mp 737 29258 4077
mp 734 29259 4077
mp 123 12747 29260
= 1563 953
imp 29262 89
all 29263
imp 29264 89
= 29187 382
= 29191 382
imp 29267 481
imp 29266 29268
imp 29265 29269
= 7709 1564
imp 29271 89
all 29272
imp 29273 89
+ 1485 545
= 29275 683
+ 29215 142
= 29277 683
imp 29278 219
imp 29276 29279
imp 29274 29280
all 29281
= 5924 1800
imp 29283 89
all 29284
imp 29285 89
+ 1565 382
= 29287 854
imp 29288 29231
imp 29286 29289
all 29290
all 29291
spec 29250 127 29253
spec 29292 17 29293
spec 29282 5 29294
spec 29270 1 29295
mp 731 29296 4077
mp 734 29297 4077
mp 737 29298 4077
mp 219 29261 29299
subst 321 5 1 29300 6994
subst 2133 1 5 29301 4690
refl 29181
law 29303
subst 29193 5 1 29302 29304
= 1 29202
refl 736
law 29307
subst 29306 736 545 4077 29308
subst 29189 736 29181 29305 29309
subst 29188 545 29181 29310 4077
mp 29182 29186 29311
mp 4889 4077 29312
intro 29313
gen 29314
mp 29180 4077 29315
intro 29316
dne 29317
mp 37 4077 29318
intro 29319
gen 29320
mp 754 4077 29321
intro 29322
dne 29323
intro 29324
mp 762 4077 4077
intro 29326
intro 29327
mp 764 4077 29328
intro 29329
dne 29330
mp 762 29325 29331
intro 29332
mp 262 4077 4077
intro 29334
intro 29335
mp 764 4077 29336
intro 29337
dne 29338
mp 262 29333 29339
intro 29340
mp 765 29341 4077
intro 29342
mp 755 4077 4077
intro 29344
intro 29345
mp 757 4077 29346
intro 29347
dne 29348
mp 755 29343 29349
intro 29350
mp 750 4077 4077
intro 29352
intro 29353
mp 757 4077 29354
intro 29355
dne 29356
mp 750 29351 29357
intro 29358
mp 758 29359 4077
intro 29360
intro 29361
gen 29362
gen 29363
gen 29364
gen 29365
mp 771 29178 29366
intro 29367
s 29187
+ 29369 1
= 29370 29187
imp 29371 89
all 29372
imp 29373 89
spec 196 733 4077
+ 29202 1
= 29376 29187
imp 29377 89
all 29378
imp 29379 89
= 29370 29202
imp 29381 89
all 29382
imp 29383 89
+ 23838 545
s 29385
+ 29386 1
+ 9093 142
= 29387 29388
imp 29389 89
all 29390
imp 29391 89
+ 29388 1
= 29393 5
imp 29394 89
all 29395
imp 29396 89
= 29387 5
imp 29398 89
all 29399
imp 29400 89
imp 29397 29401
imp 29392 29402
* 1564 142
+ 29404 382
s 29405
+ 29406 1
= 29407 17
imp 29408 89
all 29409
imp 29410 89
= 29407 5
imp 29412 89
all 29413
imp 29414 89
imp 123 29415
imp 29411 29416
all 29417
s 733
spec 140 29419 4077
spec 29418 736 29420
spec 29403 733 29421
+ 9080 727
+ 29423 1
= 29424 29202
imp 29425 89
all 29426
imp 29427 89
= 29370 29423
imp 29429 89
all 29430
imp 29431 89
+ 23838 953
= 29387 29433
imp 29434 89
all 29435
imp 29436 89
+ 29433 1
= 29438 5
imp 29439 89
all 29440
imp 29441 89
imp 29442 29401
imp 29437 29443
+ 732 725
spec 29418 29445 29420
spec 29444 736 29446
+ 9080 725
+ 29448 1
= 29449 29423
imp 29450 89
all 29451
imp 29452 89
= 29370 29448
imp 29454 89
all 29455
imp 29456 89
+ 23838 727
= 29387 29458
imp 29459 89
all 29460
imp 29461 89
+ 29458 1
= 29463 5
imp 29464 89
all 29465
imp 29466 89
imp 29467 29401
imp 29462 29468
+ 732 258
spec 29418 29470 29420
spec 29469 29445 29471
= 29419 29470
= 29369 1
imp 29474 29401
spec 125 29419 4077
spec 29475 29470 29476
= 1 29448
addS 732 127
law 29479
refl 29470
law 29481
subst 29478 29470 29419 29480 29482
mp 29473 29477 29483
mp 29457 29472 29484
= 9081 9080
imp 29486 89
all 29487
imp 29488 89
+ 23838 1
= 29490 23838
imp 29491 89
all 29492
imp 29493 89
+ 23838 5
= 29463 29495
imp 29496 89
all 29497
imp 29498 89
imp 9012 29499
imp 29494 29500
+ 29404 1
= 29502 29404
imp 29503 89
all 29504
imp 29505 89
+ 29404 17
+ 29507 1
+ 29404 5
= 29508 29509
imp 29510 89
all 29511
imp 29512 89
imp 123 29513
imp 29506 29514
all 29515
+ 26649 1
= 29517 127
imp 29518 89
all 29519
imp 29520 89
+ 26649 17
+ 29522 1
= 29523 150
imp 29524 89
all 29525
imp 29526 89
imp 123 29527
imp 29521 29528
all 29529
all 29530
spec 159 732 4077
spec 29531 732 29532
spec 29516 258 29533
spec 29501 725 29534
spec 107 732 4077
mp 29489 29535 29536
mp 731 29537 4077
mp 29453 29485 29538
mp 29432 29447 29539
+ 1293 1
= 29541 29202
imp 29542 89
all 29543
imp 29544 89
= 29424 1293
imp 29546 89
all 29547
imp 29548 89
= 29438 9093
imp 29550 89
all 29551
imp 29552 89
= 9094 5
imp 29554 89
all 29555
imp 29556 89
imp 29557 29442
imp 29553 29558
+ 29404 1564
+ 29560 1
= 29561 17
imp 29562 89
all 29563
imp 29564 89
= 29561 5
imp 29566 89
all 29567
imp 29568 89
imp 123 29569
imp 29565 29570
all 29571
spec 140 29445 4077
spec 29572 735 29573
spec 29559 736 29574
* 727 183
+ 29576 1
= 29577 1293
imp 29578 89
all 29579
imp 29580 89
= 29424 29576
imp 29582 89
all 29583
imp 29584 89
* 953 258
= 29438 29586
imp 29587 89
all 29588
imp 29589 89
+ 29586 1
= 29591 5
imp 29592 89
all 29593
imp 29594 89
imp 29595 29442
imp 29590 29596
* 725 6
spec 29572 29598 29573
spec 29597 735 29599
= 29445 29598
= 29423 1
imp 29602 29442
spec 125 29445 4077
spec 29603 29598 29604
= 1 29576
mulS 725 5
law 29607
refl 29598
law 29609
subst 29606 29598 29445 29608 29610
mp 29601 29605 29611
mp 29585 29600 29612
= 29591 1485
imp 29614 89
all 29615
imp 29616 89
imp 8976 29617
imp 23837 29618
= 5924 1564
imp 29620 89
all 29621
imp 29622 89
= 10363 1565
imp 29624 89
all 29625
imp 29626 89
imp 123 29627
imp 29623 29628
all 29629
= 1801 127
imp 29631 89
all 29632
imp 29633 89
* 1800 17
+ 29635 1
= 29636 163
imp 29637 89
all 29638
imp 29639 89
imp 123 29640
imp 29634 29641
all 29642
all 29643
spec 172 725 4077
spec 29644 725 29645
spec 29630 6 29646
spec 29619 1 29647
mp 23833 29648 23876
mp 201 29649 4077
mp 29581 29613 29650
mp 29549 29575 29651
= 736 736
spec 29543 17 4077
mp 29653 29654 29308
intro 29655
mp 29545 29652 29656
mp 29428 29540 29657
mp 29384 29422 29658
= 736 733
= 29202 1
imp 29661 29397
spec 125 736 4077
spec 29662 733 29663
= 1 29187
refl 733
law 29666
subst 29665 733 545 4077 29667
subst 29661 545 733 29668 4077
mp 29660 29664 29669
mp 29380 29659 29670
mp 29374 29375 29671
intro 29672
mp 201 29673 10758
intro 29674
dne 29675
intro 29676
intro 29677
intro 29678
gen 29679
gen 29680
gen 29681
gen 29682
gen 29683
gen 29684
mp 746 29368 29685
intro 29686
mp 219 9750 13577
imp 2304 136
spec 125 5 4077
spec 29689 1 29690
subst 2133 1 5 4077 4690
mp 119 29691 29692
mp 123 4077 29693
intro 29694
mp 3660 29688 29695
intro 29696
gen 29697
gen 29698
mp 724 29687 29699
intro 29700
+ 5 373
= 29702 142
spec 13507 373 4077
* 5 597
+ 17 29705
= 29706 1
spec 11157 373 11158
subst 29707 374 142 29153 29708
mp 29703 29704 29709
intro 29710
mp 13509 4077 29711
intro 29712
gen 29713
mp 377 29148 29714
intro 29715
dne 29716
intro 29717
gen 29718
gen 29719
gen 29720
gen 29721
mp 721 29701 29722
intro 29723
s 21644
* 29725 1
* 15219 17
s 29727
= 29726 29728
imp 29729 89
all 29730
imp 29731 89
imp 2256 29732
all 29733
imp 29734 89
all 29735
imp 219 549
imp 250 29737
all 29738
* 6 382
s 29740
* 29741 1
* 26257 17
s 29743
= 29742 29744
imp 29745 89
all 29746
imp 29747 89
imp 280 29748
all 29749
imp 29750 89
all 29751
imp 29752 89
imp 29739 29753
imp 540 29754
spec 611 17 4077
spec 29755 5 29756
mp 301 29757 4077
mp 665 29758 4077
+ 28450 127
= 5 29760
imp 29761 89
all 29762
imp 29763 89
imp 29764 89
imp 29011 29765
imp 29766 89
imp 863 28147
imp 847 29768
all 29769
all 29770
imp 29771 89
imp 29767 29772
imp 29773 89
imp 29774 89
all 29775
imp 29776 89
s 29150
* 596 545
+ 29779 17
* 29778 29780
+ 545 29781
= 29782 631
imp 29783 89
all 29784
imp 29785 89
imp 29786 89
imp 629 29787
imp 29788 89
* 28472 127
s 29790
* 28471 683
+ 29792 142
* 29791 29793
+ 683 29794
= 29795 685
imp 29796 89
all 29797
imp 29798 89
imp 29799 89
imp 682 29800
imp 29801 89
imp 692 29802
imp 676 29803
all 29804
all 29805
imp 29806 89
imp 29789 29807
imp 29808 89
s 500
* 367 142
+ 29811 5
* 29810 29812
+ 142 29813
spec 29775 29814 4077
= 25 596
imp 29816 89
all 29817
imp 29818 89
spec 9208 367 9209
= 143 596
imp 29821 89
all 29822
imp 29823 89
imp 12958 136
imp 21571 29825
spec 12903 127 12904
spec 29826 367 29827
mp 20883 29828 4077
+ 26162 1
= 29830 596
imp 29831 89
all 29832
imp 29833 89
= 143 26162
imp 29835 89
all 29836
imp 29837 89
= 7634 6954
imp 29839 89
all 29840
imp 29841 89
+ 6954 1
= 29843 5
imp 29844 89
all 29845
imp 29846 89
imp 29847 12958
imp 29842 29848
= 6914 17
imp 29850 89
all 29851
imp 29852 89
imp 123 18234
imp 29853 29854
all 29855
spec 140 127 4077
spec 29856 10002 29857
spec 29849 367 29858
= 127 10002
spec 22606 10002 22607
= 1 26162
spec 56 127 4077
refl 10002
law 29864
subst 29862 10002 127 29863 29865
mp 29860 29861 29866
mp 29838 29859 29867
= 29843 732
imp 29869 89
all 29870
imp 29871 89
imp 12958 29872
imp 11720 29873
= 246 727
imp 29875 89
all 29876
imp 29877 89
+ 9938 1
= 29879 1293
imp 29880 89
all 29881
imp 29882 89
imp 123 29883
imp 29878 29884
all 29885
= 29879 163
imp 29887 89
all 29888
imp 29889 89
imp 123 29890
imp 301 29891
all 29892
all 29893
spec 172 51 4077
spec 29894 183 29895
spec 29886 127 29896
spec 29874 127 29897
spec 256 17 4077
mp 11716 29898 29899
spec 107 127 4077
mp 9494 29900 29901
mp 29834 29868 29902
mp 29824 29829 29903
mp 29819 29820 29904
mp 629 4077 29905
* 1 29812
+ 29907 142
* 29908 368
+ 29909 5
= 29814 29910
spec 29784 29908 4077
s 639
* 29913 29780
+ 545 29914
* 1 29780
+ 29916 545
* 29917 597
+ 29918 17
= 29915 29919
s 29012
* 15218 382
+ 29922 5
* 29921 29923
+ 382 29924
* 1 29923
+ 29926 382
* 29927 15219
+ 29928 5
= 29925 29929
all 29930
s 29035
* 28471 17
+ 29933 5
* 29932 29934
+ 17 29935
* 1 29934
+ 29937 17
* 29938 28472
+ 29939 5
= 29936 29940
all 29941
all 29942
spec 624 367 4077
spec 29943 142 29944
spec 29931 5 29945
spec 29920 1 29946
mp 29911 29912 29947
intro 29948
mp 29786 29906 29949
intro 29950
mp 29789 4077 29951
= 29090 29794
imp 29953 89
all 29954
imp 29955 89
* 27695 1
= 29957 5
imp 29958 89
all 29959
imp 29960 89
+ 854 5
= 29962 27732
imp 29963 89
all 29964
imp 29965 89
imp 29966 89
imp 27731 29967
imp 29968 89
imp 29961 29969
imp 27739 29970
+ 29922 127
* 29728 29972
= 184 27741
imp 29974 89
all 29975
imp 29976 89
+ 27746 17
= 887 29978
imp 29979 89
all 29980
imp 29981 89
imp 29982 89
imp 29977 29983
imp 29984 89
* 27741 1
= 29986 5
imp 29987 89
all 29988
imp 29989 89
+ 887 5
= 29991 29978
imp 29992 89
all 29993
imp 29994 89
imp 29995 89
imp 29977 29996
imp 29997 89
imp 29990 29998
imp 29985 29999
all 30000
= 184 28250
imp 30002 89
all 30003
imp 30004 89
+ 28255 17
= 1543 30006
imp 30007 89
all 30008
imp 30009 89
imp 30010 89
imp 30005 30011
imp 30012 89
* 28250 1
= 30014 5
imp 30015 89
all 30016
imp 30017 89
+ 1543 5
= 30019 30006
imp 30020 89
all 30021
imp 30022 89
imp 30023 89
imp 30005 30024
imp 30025 89
imp 30018 30026
imp 30013 30027
all 30028
all 30029
= 1702 631
imp 30031 89
all 30032
imp 30033 89
imp 30034 89
imp 629 30035
imp 30036 89
+ 1702 5
= 30038 631
imp 30039 89
all 30040
imp 30041 89
imp 30042 89
imp 629 30043
imp 30044 89
imp 643 30045
imp 30037 30046
all 30047
all 30048
all 30049
spec 657 382 4077
spec 30050 545 30051
spec 30030 5 30052
spec 30001 1 30053
spec 29971 29973 30054
mp 692 30055 4077
= 29090 29791
imp 30057 89
all 30058
imp 30059 89
* 953 683
s 30061
* 30062 142
s 30063
= 29957 30064
imp 30065 89
all 30066
imp 30067 89
* 30064 5
= 29957 30069
imp 30070 89
all 30071
imp 30072 89
imp 30068 30073
= 29986 17
imp 30075 89
all 30076
imp 30077 89
= 29986 69
imp 30079 89
all 30080
imp 30081 89
imp 30078 30082
all 30083
spec 466 29725 4077
spec 30084 29728 30085
spec 30074 29972 30086
* 6 683
s 30088
* 30089 1
= 30090 30064
imp 30091 89
all 30092
imp 30093 89
imp 4909 30094
spec 30095 5 4077
mp 676 30096 4077
mp 30060 30087 30097
mp 29956 30056 30098
intro 30099
intro 30100
gen 30101
gen 30102
mp 29806 29952 30103
intro 30104
mp 29809 29815 30105
intro 30106
mp 29777 4077 30107
intro 30108
gen 30109
mp 29736 29759 30110
intro 30111
dne 30112
intro 30113
intro 30114
intro 30115
gen 30116
gen 30117
gen 30118
gen 30119
mp 716 29724 30120
intro 30121
mp 629 4077 4077
intro 30123
intro 30124
mp 637 4077 30125
intro 30126
dne 30127
mp 629 4077 30128
mp 635 4077 4077
intro 30130
intro 30131
mp 637 4077 30132
intro 30133
dne 30134
= 12974 29760
imp 30136 89
all 30137
imp 30138 89
= 29012 17
imp 30140 89
all 30141
+ 28477 142
= 15798 30143
imp 30144 89
all 30145
imp 30146 89
* 8 15219
+ 30148 127
= 12974 30149
spec 30145 8 4077
* 18 28472
+ 30152 142
= 7675 30153
* 5 15219
+ 30155 127
subst 6451 382 30156 4077 19570
* 17 28472
+ 30158 142
+ 30159 1
= 30160 30153
* 28472 5
= 1 30162
refl 29012
law 30164
subst 30163 29012 17 4077 30165
subst 296 17 29012 30166 4266
+ 30159 30162
= 30168 1
* 1 14305
* 5 14305
+ 1044 127
+ 30171 30172
+ 5 30173
+ 5273 30174
+ 30170 30175
+ 1 30176
= 1 30153
= 30153 1
+ 30171 1044
+ 5 30180
+ 5273 30181
+ 30170 30182
+ 1 30183
+ 30184 127
* 5 18795
* 17 18795
+ 30187 5466
+ 17 30188
+ 1202 30189
+ 30186 30190
+ 5 30191
+ 30192 142
= 30193 1
+ 30183 127
+ 1 30195
+ 30191 142
+ 5 30197
= 30198 8
= 30197 1
+ 30182 127
+ 30170 30201
+ 30190 142
+ 30186 30203
+ 30186 1
= 30204 30205
= 30203 1
+ 30181 127
+ 5273 30208
+ 30189 142
+ 1202 30210
= 30211 13270
= 30210 1
+ 30180 127
+ 5 30214
+ 30188 142
+ 17 30216
= 30217 25
+ 30188 1
+ 30187 13321
= 30219 30220
* 382 683
* 127 30222
+ 30223 5
+ 30224 1
+ 30223 8
= 30225 30226
all 30227
spec 23 30171 4077
spec 30228 1044 30229
spec 30221 127 30230
refl 30215
law 30232
subst 30218 30214 30173 30231 30233
+ 30189 1
+ 17 30219
= 30235 30236
spec 11207 30180 11208
spec 30237 127 30238
subst 30213 30215 30174 30234 30239
refl 30209
law 30241
subst 30212 30208 30174 30240 30242
+ 30190 1
+ 1202 30235
= 30244 30245
+ 25008 1
+ 22289 8
= 30247 30248
all 30249
spec 23 5273 4077
spec 30250 30181 30251
spec 30246 127 30252
subst 30207 30209 30175 30243 30253
refl 30202
law 30255
subst 30206 30201 30175 30254 30256
+ 30191 1
+ 30186 30244
= 30258 30259
* 17 30222
+ 30261 5
+ 30262 1
+ 30261 8
= 30263 30264
all 30265
spec 23 30170 4077
spec 30266 30182 30267
spec 30260 127 30268
subst 30200 30202 30176 30257 30269
refl 30196
law 30271
subst 30199 30195 30176 30270 30272
+ 30192 1
+ 5 30258
= 30274 30275
spec 22 30183 16205
spec 30276 127 30277
subst 30194 30196 30177 30273 30278
= 30153 10299
= 30152 1
+ 14305 545
+ 51 30282
* 13 30283
+ 18795 382
+ 51 30285
* 12824 30286
= 30287 1
+ 30170 5273
+ 1 30289
+ 30290 30181
+ 30186 1202
+ 5 30292
+ 30293 30189
= 30294 1
+ 30289 30181
+ 1 30296
+ 30292 30189
+ 5 30298
= 30299 8
+ 30292 1
+ 30186 13270
= 30301 30302
spec 30266 5273 30267
spec 30303 30181 30304
refl 30297
law 30306
subst 30300 30296 30183 30305 30307
+ 30293 1
+ 5 30301
= 30309 30310
spec 22 30289 16205
spec 30311 30181 30312
subst 30295 30297 30184 30308 30313
* 1 30283
* 5 30283
+ 30315 30316
* 5 30286
* 17 30286
+ 30318 30319
= 30320 1
+ 30290 30316
+ 30293 30319
= 30323 30309
= 30319 1
* 5 30282
+ 10619 30326
* 17 30285
+ 13749 30328
= 30329 1
+ 5 30326
+ 17 30328
= 30332 25
+ 18795 1
* 17 30334
+ 30187 70
= 30335 30336
* 127 8
+ 163 302
= 30338 30339
all 30340
spec 74 5 4077
spec 30341 14305 30342
spec 30337 545 30343
refl 30331
law 30345
subst 30333 30326 30180 30344 30346
+ 1 30328
= 30329 30348
refl 30327
law 30350
subst 30349 10619 5 8165 30351
subst 30330 30331 30181 30347 30352
* 17 246
+ 13749 70
= 30354 30355
spec 30341 51 30342
spec 30356 30282 30357
subst 30325 30327 30181 30353 30358
refl 30322
law 30360
subst 30324 30316 30181 30359 30361
+ 1 30319
= 30320 30363
= 30318 1
* 1 30282
+ 52 30366
* 5 30285
+ 10619 30368
= 30369 1
+ 1 30366
+ 5 30368
= 30372 8
* 5 30334
+ 30186 59
= 30374 30375
spec 73 14305 10630
spec 30376 545 30377
refl 30371
law 30379
subst 30373 30366 30289 30378 30380
+ 1 30368
= 30369 30382
refl 30367
law 30384
subst 30383 52 1 10623 30385
subst 30370 30371 30290 30381 30386
spec 10629 30282 10631
subst 30365 30367 30290 30387 30388
refl 30317
law 30390
subst 30364 30315 30290 30389 30391
subst 30321 30322 30291 30362 30392
* 12824 1
+ 59 70
= 30394 30395
spec 80 1 4077
spec 79 5 30397
spec 30396 30283 30398
subst 30288 30317 30291 30393 30399
subst 30288 30291 30184 30314 30400
* 13 15219
* 12824 28472
= 30403 30394
= 28472 1
+ 30282 51
+ 30285 51
= 30407 1
+ 14305 6911
+ 18795 246
+ 51 30334
= 30410 30411
+ 30222 8
+ 30222 1
+ 5 30414
= 30413 30415
all 30416
spec 34 14305 4077
spec 30417 51 30418
spec 30412 545 30419
+ 14305 6924
+ 18795 6926
= 30422 30334
refl 30421
law 30424
subst 30423 6924 6911 6932 30425
+ 30285 1
+ 18795 6914
= 30427 30428
+ 30222 5
+ 30430 1
= 30431 30413
all 30432
spec 23 14305 4077
spec 30433 545 30434
spec 30429 51 30435
subst 30408 30421 30409 30426 30436
subst 30408 30409 30283 30420 30437
s 30282
= 1 30407
+ 30282 0
s 30441
+ 30285 0
s 30443
= 30444 208
add0 30282
law 30446
refl 30442
law 30448
subst 30445 30441 30282 30447 30449
addS 30282 0
law 30451
subst 30408 30442 30439 30450 30452
refl 30406
law 30454
subst 30440 30406 30439 30453 30455
= 28472 208
= 28471 1
* 8412 545
* 6911 382
= 30460 1
+ 545 14305
spec 6930 14305 6931
+ 6954 14305
+ 6956 18795
+ 1 18795
= 30465 30466
refl 30464
law 30468
subst 30467 6954 545 6962 30469
* 6911 1
+ 55 1147
= 30471 30472
spec 4666 142 4667
spec 30473 545 30474
subst 30461 30464 30462 30470 30475
subst 30461 30462 30282 30463 30476
= 28471 5310
= 727 1
= 1 6924
= 6924 1
= 8076 208
add0 142
law 30483
refl 10306
law 30485
subst 30482 10305 142 30484 30486
addS 142 0
law 30488
subst 30481 10306 725 30487 30489
refl 8424
law 30491
subst 30480 8424 725 30490 30492
subst 30479 8424 8412 8428 30493
refl 15218
law 30495
subst 30478 725 8412 30494 30496
subst 30458 30459 30282 30477 30497
refl 15219
law 30499
subst 30457 15218 30282 30498 30500
subst 30405 30439 30406 30456 30501
subst 30405 30406 30283 30438 30502
refl 30402
law 30504
subst 30404 15219 30283 30503 30505
= 30152 28477
refl 30148
law 30508
subst 30507 8 13 16883 30509
subst 30281 30402 30284 30506 30510
subst 30281 30284 30184 30401 30511
refl 30149
law 30513
subst 30280 30148 30184 30512 30514
subst 30179 30185 30177 30279 30515
subst 30178 30149 30177 30516 30514
+ 30174 30290
+ 5466 142
+ 30187 30519
+ 17 30520
+ 30521 30293
= 30522 1
+ 5273 30173
+ 30170 30524
+ 1 30525
+ 5 30526
+ 1202 30520
+ 30186 30528
+ 5 30529
+ 17 30530
= 30531 1
+ 5 30525
+ 1 30533
+ 17 30529
+ 5 30535
= 30536 8
= 30535 1
+ 5 30524
+ 30170 30539
+ 17 30528
+ 30186 30541
= 30542 30205
+ 17 13270
+ 1202 25
= 30544 30545
spec 11106 5273 11107
spec 30546 30173 30547
refl 30540
law 30549
subst 30543 30539 30175 30548 30550
+ 17 30205
+ 30186 25
= 30552 30553
spec 11106 30170 11107
spec 30554 30524 30555
subst 30538 30540 30176 30551 30556
refl 30534
law 30558
subst 30537 30533 30176 30557 30559
spec 32 30525 16793
subst 30532 30534 30177 30560 30561
+ 30173 30290
+ 5 30563
+ 30520 30293
+ 17 30565
= 30566 25
= 30565 1
+ 5273 30172
+ 30170 30569
+ 1 30570
+ 30171 30571
+ 1202 30519
+ 30186 30573
+ 5 30574
+ 30187 30575
= 30576 1
+ 30171 30570
+ 1 30578
+ 30187 30574
+ 5 30580
= 30581 8
= 30580 1
+ 30171 30569
+ 30170 30584
+ 30187 30573
+ 30186 30586
= 30587 30205
+ 30187 13270
+ 30187 1
+ 1202 30590
= 30589 30591
+ 30223 1
+ 5 30593
= 30226 30594
all 30595
spec 34 30171 4077
spec 30596 5273 30597
spec 30592 30172 30598
refl 30585
law 30600
subst 30588 30584 30524 30599 30601
+ 30187 30205
+ 30186 30590
= 30603 30604
spec 30596 30170 30597
spec 30605 30569 30606
subst 30583 30585 30525 30602 30607
refl 30579
law 30609
subst 30582 30578 30525 30608 30610
+ 30187 8
+ 5 30590
= 30612 30613
spec 30596 1 30597
spec 30614 30570 30615
subst 30577 30579 30526 30611 30616
+ 30172 30290
+ 30171 30618
+ 30519 30293
+ 30187 30620
= 30621 30590
= 30620 1
+ 30170 13268
+ 1 30624
+ 1044 30625
+ 30186 24803
+ 5 30627
+ 5466 30628
= 30629 1
+ 1044 30624
+ 1 30631
+ 5466 30627
+ 5 30633
= 30634 8
= 30633 1
+ 1044 13268
+ 30170 30637
+ 5466 24803
+ 30186 30639
= 30640 30205
+ 5466 13270
+ 1202 13321
= 30642 30643
+ 15041 8
+ 15041 1
+ 5 30646
= 30645 30647
all 30648
spec 34 1044 4077
spec 30649 5273 30650
spec 30644 127 30651
refl 30638
law 30653
subst 30641 30637 30569 30652 30654
+ 5466 30205
+ 30186 13321
= 30656 30657
spec 30649 30170 30650
spec 30658 13268 30659
subst 30636 30638 30570 30655 30660
refl 30632
law 30662
subst 30635 30631 30570 30661 30663
+ 5466 8
+ 5 13321
= 30665 30666
spec 30649 1 30650
spec 30667 30624 30668
subst 30630 30632 30571 30664 30669
+ 127 30290
+ 1044 30671
+ 142 30293
+ 5466 30673
= 30674 13321
= 30673 1
+ 127 30289
+ 1 30677
+ 142 30292
+ 5 30679
= 30680 8
= 30679 1
+ 30170 13276
+ 30186 13278
= 30684 30205
refl 30683
law 30686
subst 30685 13276 13268 13281 30687
+ 142 30205
+ 30186 143
= 30689 30690
spec 16177 30170 16178
spec 30691 5273 30692
subst 30682 30683 30624 30688 30693
refl 30678
law 30695
subst 30681 30677 30624 30694 30696
spec 16177 1 16178
spec 8419 30289 30698
subst 30676 30678 30625 30697 30699
refl 30672
law 30701
subst 30675 30671 30625 30700 30702
+ 30519 1
+ 5466 143
= 30704 30705
+ 25054 1
= 30707 30645
all 30708
spec 23 1044 4077
spec 30709 127 30710
spec 30706 30290 30711
subst 30623 30672 30626 30703 30712
subst 30623 30626 30571 30670 30713
refl 30619
law 30715
subst 30622 30618 30571 30714 30716
+ 30520 1
+ 30187 30704
= 30718 30719
spec 30228 30172 30229
spec 30720 30290 30721
subst 30568 30619 30572 30717 30722
subst 30568 30572 30526 30617 30723
refl 30564
law 30725
subst 30567 30563 30526 30724 30726
+ 30521 1
+ 17 30718
= 30728 30729
spec 11207 30173 11208
spec 30730 30290 30731
subst 30523 30564 30527 30727 30732
subst 30523 30527 30177 30562 30733
+ 30174 29012
+ 30521 30162
= 30736 30728
= 30162 1
* 30283 1
* 30286 5
= 30740 1
* 30282 1
+ 55 30742
* 30285 5
+ 348 30744
= 30745 1
+ 1 30742
+ 5 30744
= 30748 8
= 30744 1
+ 20729 1147
* 18795 5
+ 30752 1362
= 30753 1
+ 30170 1147
+ 30186 1362
= 30756 30205
refl 30755
law 30758
subst 30757 1147 5273 13294 30759
= 30753 22747
= 30752 1
* 142 5273
* 545 1202
= 30764 1
* 5228 545
* 1044 1
* 5 1147
= 30767 30768
spec 85 142 8318
spec 30769 545 30770
* 1180 545
* 1145 382
= 30773 5310
spec 7647 1 7648
refl 30772
law 30776
subst 30774 1180 5228 30775 30777
= 1 30773
spec 22935 1 22936
spec 8334 545 30780
subst 30779 30772 30763 30781 30777
subst 30765 30772 30766 30778 30782
subst 30765 30766 30170 30771 30783
* 545 1362
= 30785 1147
refl 20730
law 30787
subst 30786 1147 5273 13294 30788
* 18795 1
* 545 1364
= 30790 30791
spec 22935 545 22936
spec 30792 1 30793
subst 30762 20730 30763 30789 30794
subst 30762 30763 30170 30784 30795
refl 30751
law 30797
subst 30761 20729 30170 30796 30798
subst 30754 30755 30289 30760 30799
* 30285 1
+ 30790 1364
= 30801 30802
* 30430 1
* 30222 1
+ 30805 59
= 30804 30806
all 30807
spec 80 14305 4077
spec 30808 545 30809
spec 30803 1 30810
subst 30750 30751 30289 30800 30811
refl 30747
law 30813
subst 30749 30742 30289 30812 30814
+ 1 30744
= 30745 30816
refl 30743
law 30818
subst 30817 55 1 7288 30819
subst 30746 30747 30290 30815 30820
* 30286 1
+ 55 30801
= 30822 30823
spec 4666 30282 4667
spec 30824 1 30825
subst 30741 30743 30290 30821 30826
= 30162 64
subst 30828 15219 30283 30503 30165
subst 30738 30739 30290 30827 30829
refl 30735
law 30831
subst 30737 29012 30290 30830 30832
+ 1 30162
= 30168 30834
= 30159 1
= 30159 10299
= 30158 1
= 30158 70
refl 30155
law 30840
subst 30839 15219 30283 30503 30841
subst 30838 30316 30181 30359 30842
refl 30156
law 30844
subst 30837 30155 30181 30843 30845
subst 30836 30208 30174 30240 30846
+ 30156 29012
refl 30848
law 30849
subst 30835 30156 30174 30847 30850
subst 30169 30735 30518 30833 30851
subst 30169 30518 30177 30734 30852
subst 30169 30177 30149 30517 30853
subst 30161 29012 17 30167 30854
subst 30154 30156 382 30157 30855
mp 30150 30151 30856
intro 30857
mp 30147 4077 30858
intro 30859
gen 30860
mp 30142 4077 30861
intro 30862
dne 30863
mp 30139 4077 30864
intro 30865
gen 30866
mp 634 30135 30867
intro 30868
dne 30869
mp 648 30129 30870
intro 30871
intro 30872
intro 30873
gen 30874
gen 30875
gen 30876
gen 30877
gen 30878
mp 658 30122 30879
intro 30880
* 830 2289
+ 127 30882
= 30883 1
* 1 10126
* 17 3892
* 1 30886
+ 17 1348
+ 5 30888
+ 30887 30889
+ 20782 30890
+ 30885 30891
+ 64 30892
* 5 2289
+ 30894 127
* 30895 725
+ 30896 17
= 1 30897
= 30897 1
+ 30887 30888
+ 20782 30900
+ 30885 30901
+ 64 30902
+ 30903 5
* 5 1346
* 127 9363
* 5 30906
+ 127 3042
+ 30907 30908
+ 20690 30909
+ 30905 30910
+ 9260 30911
+ 30912 17
= 30913 1
+ 30902 5
+ 64 30915
+ 30911 17
+ 9260 30917
= 30918 16857
= 30917 1
+ 30901 5
+ 30885 30921
+ 30910 17
+ 30905 30923
+ 30905 1
= 30924 30925
= 30923 1
+ 30900 5
+ 20782 30928
+ 30909 17
+ 20690 30930
+ 20690 1
= 30931 30932
= 30930 1
+ 30888 5
+ 30887 30935
+ 30908 17
+ 30907 30937
+ 30907 1
= 30938 30939
= 30937 1
+ 5 1348
+ 17 30942
+ 127 25
+ 17 128
= 30944 30945
spec 8420 5 8421
spec 30946 1348 30947
+ 17 16895
+ 3042 17
+ 127 30950
= 30951 128
spec 24756 5 24757
refl 30949
law 30954
subst 30952 16895 30942 30953 30955
+ 30908 1
+ 127 24754
= 30957 30958
spec 8438 1348 8439
spec 30959 5 30960
subst 30941 30949 30943 30956 30961
subst 30941 30943 30889 30948 30962
refl 30936
law 30964
subst 30940 30935 30889 30963 30965
+ 30909 1
+ 30907 30957
= 30967 30968
* 142 6152
* 17 30970
+ 30971 5
+ 30972 1
+ 30971 8
= 30973 30974
all 30975
spec 23 30887 4077
spec 30976 30888 30977
spec 30969 5 30978
subst 30934 30936 30890 30966 30979
refl 30929
law 30981
subst 30933 30928 30890 30980 30982
+ 30910 1
+ 20690 30967
= 30984 30985
* 17 14305
+ 30987 5
+ 30988 1
+ 30987 8
= 30989 30990
all 30991
spec 23 20782 4077
spec 30992 30900 30993
spec 30986 5 30994
subst 30927 30929 30891 30983 30995
refl 30922
law 30997
subst 30926 30921 30891 30996 30998
+ 30911 1
+ 30905 30984
= 31000 31001
* 17 1109
+ 31003 5
+ 31004 1
+ 31003 8
= 31005 31006
all 31007
spec 23 30885 4077
spec 31008 30901 31009
spec 31002 5 31010
subst 30920 30922 30892 30999 31011
refl 30916
law 31013
subst 30919 30915 30892 31012 31014
+ 30912 1
+ 9260 31000
= 31016 31017
spec 16898 30902 16899
spec 31018 5 31019
subst 30914 30916 30893 31015 31020
= 30897 42
= 30896 1
+ 20782 17
+ 64 31024
* 31025 7630
+ 20690 127
+ 9260 31027
* 31028 8412
= 31029 1
+ 64 30885
+ 31031 30901
+ 9260 30905
+ 31033 1
+ 9260 30925
= 31034 31035
spec 16898 30885 16899
spec 31036 30901 31037
* 64 7630
* 31024 7630
+ 31039 31040
* 9260 8412
* 31027 8412
+ 31042 31043
= 31044 1
+ 31031 31040
+ 31033 31043
= 31047 31034
= 31043 1
+ 20782 30887
+ 31050 30888
+ 20690 30907
+ 31052 1
+ 20690 30939
= 31053 31054
spec 30992 30887 30993
spec 31055 30888 31056
* 20782 7630
* 17 7630
+ 31058 31059
* 20690 8412
* 127 8412
+ 31061 31062
= 31063 1
+ 31050 31059
+ 31052 31062
= 31066 31053
= 31062 1
+ 13749 1348
+ 13849 3042
= 31070 24755
refl 31069
law 31072
subst 31071 13749 17 13750 31073
* 127 246
+ 13849 302
= 31075 31076
spec 24832 51 24833
spec 31077 127 31078
subst 31068 31069 30888 31074 31079
refl 31065
law 31081
subst 31067 31059 30888 31080 31082
+ 1 31062
= 31063 31084
= 31061 1
* 20782 51
* 20782 127
+ 31087 31088
* 20690 51
* 20690 142
+ 31090 31091
= 31092 1
+ 20782 31088
+ 20690 31091
= 31095 30932
= 31091 1
* 1348 127
* 1 31098
* 3042 142
* 5 31100
= 31101 59
spec 20842 127 20843
refl 31099
law 31104
subst 31102 31098 30886 31103 31105
* 20690 1
* 5 20840
= 31107 31108
spec 85 1348 8318
spec 31109 127 31110
subst 31097 31099 30887 31106 31111
refl 31094
law 31113
subst 31096 31088 30887 31112 31114
+ 1 31091
= 31092 31116
spec 53 20782 4077
refl 31089
law 31119
subst 31117 31087 20782 31118 31120
subst 31093 31094 31050 31115 31121
* 20690 246
+ 31090 31107
= 31123 31124
* 30987 8
* 30987 5
* 30987 1
+ 31127 31128
= 31126 31129
all 31130
spec 74 20782 4077
spec 31131 51 31132
spec 31125 127 31133
subst 31086 31089 31050 31122 31134
refl 31060
law 31136
subst 31085 31058 31050 31135 31137
subst 31064 31065 31051 31083 31138
* 31027 1
+ 31107 302
= 31140 31141
* 30988 1
+ 31128 59
= 31143 31144
all 31145
spec 80 20782 4077
spec 31146 17 31147
spec 31142 7630 31148
subst 31049 31060 31051 31139 31149
subst 31049 31051 30901 31057 31150
refl 31046
law 31152
subst 31048 31040 30901 31151 31153
+ 1 31043
= 31044 31155
= 31042 1
* 64 51
* 64 127
+ 31158 31159
* 9260 51
* 9260 142
+ 31161 31162
= 31163 1
+ 64 31159
+ 9260 31162
= 31166 16857
* 9260 1
* 5 70
= 31168 31169
spec 85 5 8318
spec 31170 127 31171
refl 31165
law 31173
subst 31167 31159 30885 31172 31174
+ 1 31162
= 31163 31176
spec 53 64 4077
refl 31160
law 31179
subst 31177 31158 64 31178 31180
subst 31164 31165 31031 31175 31181
* 9260 246
+ 31161 31168
= 31183 31184
* 1348 8
* 1348 5
+ 31187 20812
= 31186 31188
all 31189
spec 74 64 4077
spec 31190 51 31191
spec 31185 127 31192
subst 31157 31160 31031 31182 31193
refl 31041
law 31195
subst 31156 31039 31031 31194 31196
subst 31045 31046 31032 31154 31197
* 31028 1
+ 31168 31140
= 31199 31200
* 16895 1
+ 20812 59
= 31202 31203
all 31204
spec 80 64 4077
spec 31205 31024 31206
spec 31201 7630 31207
subst 31030 31041 31032 31198 31208
subst 31030 31032 30903 31038 31209
* 31025 258
* 31028 725
= 31212 31199
refl 31211
law 31214
subst 31213 258 7630 10319 31215
* 1 725
= 30896 31217
= 30895 1
+ 64 20782
+ 31220 17
+ 9260 20690
+ 31222 1
+ 9260 30932
= 31223 31224
spec 16898 20782 16899
spec 31225 17 31226
= 30895 7675
= 30894 1
* 1 30942
* 5 25
+ 9260 59
= 31231 31232
spec 73 5 10630
spec 31233 1348 31234
= 30894 59
= 2289 1
= 2289 42
refl 614
law 31239
subst 31238 529 1348 20791 31240
subst 31237 16895 30942 30953 31241
refl 617
law 31243
subst 31236 614 30942 31242 31244
subst 31229 31230 31220 31235 31245
refl 618
law 31247
subst 31228 617 31220 31246 31248
subst 31219 31221 31025 31227 31249
refl 619
law 31251
subst 31218 618 31025 31250 31252
subst 31023 31211 31026 31216 31253
subst 31023 31026 30903 31210 31254
refl 620
law 31256
subst 31022 619 30903 31255 31257
subst 30899 30904 30893 31021 31258
subst 30898 620 30893 31259 31257
+ 30887 30942
+ 20782 31261
+ 30885 31262
+ 64 31263
+ 17 31264
+ 17 3042
+ 30907 31266
+ 20690 31267
+ 30905 31268
+ 9260 31269
+ 127 31270
= 31271 1
+ 17 31263
+ 64 31273
+ 127 31269
+ 9260 31275
= 31276 16857
= 31275 1
+ 17 31262
+ 30885 31279
+ 127 31268
+ 30905 31281
= 31282 30925
= 31281 1
+ 17 31261
+ 20782 31285
+ 127 31267
+ 20690 31287
= 31288 30932
= 31287 1
+ 30887 30943
+ 127 31266
+ 30907 31292
= 31293 30939
refl 31291
law 31295
subst 31294 30943 30889 30948 31296
+ 127 30939
+ 30907 128
= 31298 31299
spec 8420 30887 8421
spec 31300 30942 31301
subst 31290 31291 30890 31297 31302
refl 31286
law 31304
subst 31289 31285 30890 31303 31305
+ 127 30932
+ 20690 128
= 31307 31308
spec 8420 20782 8421
spec 31309 31261 31310
subst 31284 31286 30891 31306 31311
refl 31280
law 31313
subst 31283 31279 30891 31312 31314
+ 127 30925
+ 30905 128
= 31316 31317
spec 8420 30885 8421
spec 31318 31262 31319
subst 31278 31280 30892 31315 31320
refl 31274
law 31322
subst 31277 31273 30892 31321 31323
+ 127 16857
+ 9260 128
= 31325 31326
spec 8420 64 8421
spec 31327 31263 31328
subst 31272 31274 30893 31324 31329
= 30883 128
= 30882 1
+ 1 1320
+ 51 31333
* 31334 30942
+ 5 8314
+ 51 31336
* 31337 31266
= 31338 1
+ 30885 31050
+ 64 31340
+ 30942 31341
+ 30905 31052
+ 9260 31343
+ 31266 31344
= 31345 1
+ 30887 1348
+ 20782 31347
+ 30885 31348
+ 64 31349
+ 5 31350
+ 30907 3042
+ 20690 31352
+ 30905 31353
+ 9260 31354
+ 17 31355
= 31356 1
+ 5 31349
+ 64 31358
+ 17 31354
+ 9260 31360
= 31361 16857
= 31360 1
+ 5 31348
+ 30885 31364
+ 17 31353
+ 30905 31366
= 31367 30925
= 31366 1
+ 5 31347
+ 20782 31370
+ 17 31352
+ 20690 31372
= 31373 30932
+ 17 30939
+ 30907 25
= 31375 31376
spec 11106 30887 11107
spec 31377 1348 31378
refl 31371
law 31380
subst 31374 31370 31261 31379 31381
+ 17 30932
+ 20690 25
= 31383 31384
spec 11106 20782 11107
spec 31385 31347 31386
subst 31369 31371 31262 31382 31387
refl 31365
law 31389
subst 31368 31364 31262 31388 31390
+ 17 30925
+ 30905 25
= 31392 31393
spec 11106 30885 11107
spec 31394 31348 31395
subst 31363 31365 31263 31391 31396
refl 31359
law 31398
subst 31362 31358 31263 31397 31399
+ 17 16857
= 31401 16893
spec 11106 64 11107
spec 31402 31349 31403
subst 31357 31359 31264 31400 31404
+ 1348 31341
+ 5 31406
+ 3042 31344
+ 17 31408
= 31409 25
= 31408 1
+ 1348 31340
+ 64 31412
+ 3042 31343
+ 9260 31414
= 31415 16857
= 31414 1
+ 1348 31050
+ 30885 31418
+ 3042 31052
+ 30905 31420
= 31421 30925
= 31420 1
+ 1348 30887
+ 20782 31424
+ 3042 30907
+ 20690 31426
= 31427 30932
spec 24756 30887 24757
refl 31425
law 31430
subst 31428 31424 31347 31429 31431
+ 3042 30932
+ 20690 24754
= 31433 31434
+ 14305 8
+ 14305 1
+ 5 31437
= 31436 31438
all 31439
spec 34 1348 4077
spec 31440 20782 31441
spec 31435 30887 31442
subst 31423 31425 31348 31432 31443
refl 31419
law 31445
subst 31422 31418 31348 31444 31446
+ 3042 30925
+ 30905 24754
= 31448 31449
spec 31440 30885 31441
spec 31450 31050 31451
subst 31417 31419 31349 31447 31452
refl 31413
law 31454
subst 31416 31412 31349 31453 31455
+ 3042 16857
+ 9260 24754
= 31457 31458
spec 31440 64 31441
spec 31459 31340 31460
subst 31411 31413 31350 31456 31461
refl 31407
law 31463
subst 31410 31406 31350 31462 31464
+ 31266 1
+ 17 24754
= 31466 31467
spec 11207 1348 11208
spec 31468 31341 31469
subst 31346 31407 31351 31465 31470
subst 31346 31351 31264 31405 31471
* 51 30942
* 31333 30942
+ 31473 31474
* 51 31266
* 31336 31266
+ 31476 31477
= 31478 1
+ 30942 31474
+ 31266 31477
= 31481 31466
= 31477 1
+ 30885 30887
+ 31220 31484
+ 30905 30907
+ 31222 31486
= 31487 1
+ 20782 31484
+ 64 31489
+ 20690 31486
+ 9260 31491
= 31492 16857
+ 20690 30925
+ 30905 30932
= 31494 31495
+ 30987 1
+ 5 31497
= 30990 31498
all 31499
spec 34 20782 4077
spec 31500 30885 31501
spec 31496 30887 31502
refl 31490
law 31504
subst 31493 31489 31340 31503 31505
spec 31225 31484 31226
subst 31488 31490 31341 31506 31507
* 1320 30942
+ 31230 31509
* 5 31266
* 8314 31266
+ 31511 31512
= 31513 1
+ 31220 31509
+ 31222 31512
= 31516 31223
= 31512 1
* 1320 5
* 1320 1348
+ 31519 31520
* 8314 17
* 8314 3042
+ 31522 31523
= 31524 1
+ 30885 31520
+ 30905 31523
= 31527 30925
= 31523 1
* 127 1348
* 1 31530
* 142 3042
* 5 31532
= 31533 59
= 31532 1
* 529 127
* 2288 142
= 31537 5228
refl 31536
law 31539
subst 31538 529 1348 20791 31540
= 1 31537
* 142 302
= 20769 31543
spec 8335 17 8336
spec 31544 127 31545
subst 31542 31536 31530 31546 31540
subst 31535 31536 31098 31541 31547
subst 31535 31098 30886 31103 31548
refl 31531
law 31550
subst 31534 31530 30886 31549 31551
spec 8317 1348 8319
subst 31529 31531 30887 31552 31553
refl 31526
law 31555
subst 31528 31520 30887 31554 31556
+ 1 31523
= 31524 31558
= 31522 1
* 1 163
* 5 161
= 31562 59
refl 31561
law 31564
subst 31563 163 10126 10137 31565
spec 8317 5 8319
subst 31560 31561 30885 31566 31567
refl 31521
law 31569
subst 31559 31519 30885 31568 31570
subst 31525 31526 31484 31557 31571
* 8314 25
+ 31522 8315
= 31573 31574
* 2415 8
* 2415 5
* 2415 1
+ 31577 31578
= 31576 31579
all 31580
spec 74 1320 4077
spec 31581 5 31582
spec 31575 1348 31583
subst 31518 31521 31484 31572 31584
refl 31515
law 31586
subst 31517 31509 31484 31585 31587
+ 1 31512
= 31513 31589
refl 31510
law 31591
subst 31590 31230 31220 31235 31592
subst 31514 31515 31485 31588 31593
* 31336 1
+ 59 8315
= 31595 31596
spec 79 1320 30397
spec 31597 30942 31598
subst 31483 31510 31485 31594 31599
subst 31483 31485 31341 31508 31600
refl 31480
law 31602
subst 31482 31474 31341 31601 31603
+ 1 31477
= 31478 31605
= 31476 1
* 51 1348
+ 348 31608
* 51 3042
+ 9938 31610
= 31611 1
+ 5 31608
+ 17 31610
= 31614 25
spec 56 1348 4077
refl 31613
law 31617
subst 31615 31608 1348 31616 31618
+ 1 31610
= 31611 31620
refl 31609
law 31622
subst 31621 348 5 10286 31623
subst 31612 31613 30942 31619 31624
* 51 25
+ 9938 55
= 31626 31627
spec 8841 5 8842
spec 31628 1348 31629
subst 31607 31609 30942 31625 31630
refl 31475
law 31632
subst 31606 31473 30942 31631 31633
subst 31479 31480 31342 31604 31634
* 31337 1
+ 55 31595
= 31636 31637
spec 4666 31333 4667
spec 31638 30942 31639
subst 31339 31475 31342 31635 31640
subst 31339 31342 31264 31472 31641
* 31334 614
* 31337 2289
= 31644 31636
refl 31643
law 31646
subst 31645 614 30942 31242 31647
* 1 2289
= 30882 31649
= 830 1
+ 31333 51
+ 31336 51
= 31653 1
+ 51 1320
+ 1 31655
spec 16193 1320 16195
+ 1320 51
+ 1 31658
+ 8314 51
+ 5 31660
= 31661 8
+ 8314 1
+ 1 8314
= 31663 31664
spec 15 1320 4077
spec 31665 51 31666
refl 31659
law 31668
subst 31662 31658 31655 31667 31669
+ 31336 1
+ 5 31663
= 31671 31672
spec 22 1320 16205
spec 31673 51 31674
subst 31654 31659 31656 31670 31675
subst 31654 31656 31334 31657 31676
s 31333
= 1 31653
+ 31333 0
s 31680
+ 31336 0
s 31682
= 31683 208
add0 31333
law 31685
refl 31681
law 31687
subst 31684 31680 31333 31686 31688
addS 31333 0
law 31690
subst 31654 31681 31678 31689 31691
refl 31652
law 31693
subst 31679 31652 31678 31692 31694
= 830 208
= 732 1
* 7630 1
* 8412 5
= 31699 1
+ 55 302
+ 348 1178
= 31702 1
+ 1 302
+ 5 1178
= 31705 8
refl 31704
law 31707
subst 31706 302 1320 8324 31708
+ 1 1178
= 31702 31710
refl 31701
law 31712
subst 31711 55 1 7288 31713
subst 31703 31704 31333 31709 31714
spec 10293 1 10294
subst 31700 31701 31333 31715 31716
= 732 64
refl 263
law 31719
subst 31718 258 7630 10319 31720
subst 31697 31698 31333 31717 31721
refl 613
law 31723
subst 31696 263 31333 31722 31724
subst 31651 31678 31652 31695 31725
subst 31651 31652 31334 31677 31726
refl 615
law 31728
subst 31650 613 31334 31727 31729
subst 31332 31643 31335 31648 31730
subst 31332 31335 31264 31642 31731
refl 616
law 31733
subst 31331 615 31264 31732 31734
subst 30884 31265 30893 31330 31735
subst 30884 30893 620 31260 31736
gen 31737
gen 31738
gen 31739
gen 31740
mp 625 30881 31741
intro 31742
imp 280 29732
all 31744
imp 31745 89
all 31746
imp 31747 89
imp 219 31748
all 31749
spec 31749 1 4077
mp 107 31751 10044
intro 31752
imp 262 29732
all 31754
imp 31755 89
all 31756
imp 31757 89
imp 330 31758
imp 31749 31759
all 31760
= 7 0
imp 31762 89
all 31763
imp 31764 89
imp 31765 603
all 31766
imp 31767 89
all 31768
imp 31769 89
imp 112 31770
ind 31749
s 15250
* 31773 1
* 368 0
s 31775
= 31774 31776
imp 31777 89
all 31778
imp 31779 89
imp 31765 31780
all 31781
spec 31768 0 4077
spec 196 1 4077
imp 112 201
imp 366 31785
spec 9953 0 9955
spec 31786 1 31787
mp 31765 31788 4077
mp 112 31789 4752
mp 195 31784 31790
intro 31791
dne 31792
intro 31793
gen 31794
mp 31782 31783 31795
intro 31796
intro 31797
mp 31771 31772 31798
spec 28972 5 28973
mp 117 31800 18344
mp 330 31801 4077
mp 219 4077 31802
* 28472 17
s 31804
= 29742 31805
imp 31806 89
all 31807
imp 31808 89
imp 20975 31809
all 31810
imp 31811 89
all 31812
imp 31813 89
= 15096 29921
imp 31815 89
all 31816
imp 31817 89
imp 31818 89
all 31819
* 678 5
= 31821 29932
imp 31822 89
all 31823
imp 31824 89
imp 31825 89
all 31826
imp 31827 89
imp 2256 31828
imp 9494 31829
imp 28470 31830
imp 3386 31831
imp 21575 2022
imp 250 31833
all 31834
* 849 5
s 29957
= 31836 31837
imp 31838 89
all 31839
imp 31840 89
imp 31841 89
all 31842
imp 31843 89
imp 330 31844
imp 13509 31845
imp 31835 31846
imp 1836 31847
all 31848
imp 544 925
imp 250 31850
all 31851
* 882 5
* 27814 1
s 31854
= 31853 31855
imp 31856 89
all 31857
imp 31858 89
imp 31859 89
all 31860
imp 31861 89
imp 330 31862
imp 556 31863
imp 31852 31864
imp 6682 31865
all 31866
all 31867
spec 577 127 4077
spec 31868 17 31869
spec 31849 17 31870
spec 31832 5 31871
mp 540 31872 4077
mp 552 31873 4077
mp 9490 31874 9529
mp 904 31875 4077
= 7 727
imp 31877 89
all 31878
imp 31879 89
* 30062 17
s 31881
= 30090 31882
imp 31883 89
all 31884
imp 31885 89
imp 31880 31886
all 31887
imp 31888 89
all 31889
imp 31890 89
= 7 953
imp 31892 89
all 31893
imp 31894 89
* 28727 1
* 28758 17
s 31897
= 31896 31898
imp 31899 89
all 31900
imp 31901 89
imp 31895 31902
all 31903
imp 31904 89
all 31905
imp 31906 89
* 142 31882
+ 31908 17
* 30062 31909
s 31910
= 30090 31911
imp 31912 89
all 31913
imp 31914 89
imp 31880 31915
all 31916
* 17 29921
+ 31918 1
spec 31905 31919 4077
* 882 1
= 31921 5
imp 31922 89
all 31923
imp 31924 89
s 30162
* 29791 31926
* 127 31926
+ 31928 5
* 28472 31929
s 31930
= 1 31911
* 30062 1
s 31933
* 142 31934
+ 31935 1
* 30062 31936
s 31937
* 30064 31934
= 31938 31939
* 28758 1
s 31941
* 5 31942
+ 31943 1
* 28758 31944
s 31945
* 28758 5
s 31947
* 31948 31942
= 31946 31949
all 31950
spec 588 28472 4077
spec 31951 127 31952
spec 31940 5 31953
refl 31931
law 31955
subst 31932 31931 31927 31954 31956
imp 3080 89
* 30064 31882
= 30090 31959
imp 31960 89
all 31961
imp 31962 89
* 28758 545
s 31964
= 31921 31965
imp 31966 89
all 31967
imp 31968 89
* 31965 5
= 31921 31970
imp 31971 89
all 31972
imp 31973 89
imp 31969 31974
= 30014 17
imp 31976 89
all 31977
imp 31978 89
= 30014 69
imp 31980 89
all 31981
imp 31982 89
imp 31979 31983
all 31984
* 208 382
s 31986
spec 466 31987 4077
spec 31985 29791 31988
spec 31975 31926 31989
= 31896 31965
imp 31991 89
all 31992
imp 31993 89
imp 4909 31994
spec 31995 1 4077
spec 224 142 9749
spec 468 142 4729
mp 31880 31998 4077
mp 27950 31997 31999
mp 31958 32000 4077
mp 2297 31996 32001
mp 30094 31990 32002
mp 31963 4077 32003
intro 32004
* 28758 127
s 32006
* 31965 32007
= 31896 32008
imp 32009 89
all 32010
imp 32011 89
subst 2133 1 142 4077 4690
* 953 854
s 32014
* 32015 1
= 32016 5
imp 32017 89
all 32018
imp 32019 89
* 31926 29791
= 1 31959
* 30064 1
* 1 30064
= 32023 32024
spec 66 29791 4077
spec 32025 31926 32026
refl 31927
law 32028
subst 32022 31927 32021 32027 32029
* 27784 1
= 32031 31882
imp 32032 89
all 32033
imp 32034 89
= 32016 32007
imp 32036 89
all 32037
imp 32038 89
* 32007 5
= 32016 32040
imp 32041 89
all 32042
imp 32043 89
imp 32039 32044
* 1564 887
s 32046
* 32047 1
= 32048 17
imp 32049 89
all 32050
imp 32051 89
= 32048 69
imp 32053 89
all 32054
imp 32055 89
imp 32052 32056
all 32057
spec 466 27756 4077
spec 32058 31926 32059
spec 32045 29791 32060
* 27756 17
= 32062 31926
spec 32033 17 4077
mp 32063 32064 4077
intro 32065
mp 32035 32061 32066
subst 32020 32021 31927 32030 32067
subst 32012 142 1 32013 32068
mp 31963 4077 32069
intro 32070
mp 31958 32005 32071
intro 32072
dne 32073
subst 31925 31927 31931 31957 32074
intro 32075
gen 32076
mp 31917 31920 32077
intro 32078
mp 31907 4077 32079
intro 32080
gen 32081
mp 31817 4077 32082
intro 32083
dne 32084
mp 31891 4077 32085
intro 32086
gen 32087
mp 31820 31876 32088
intro 32089
dne 32090
mp 31814 4077 32091
intro 32092
gen 32093
mp 31747 31803 32094
intro 32095
dne 32096
intro 32097
intro 32098
gen 32099
mp 31761 31799 32100
mp 31750 31753 32101
intro 32102
intro 32103
gen 32104
gen 32105
mp 612 31743 32106
intro 32107
* 17 10092
+ 32109 5
* 127 32110
s 32111
= 32112 1
* 5 3690
* 1 32114
+ 9262 9260
+ 32115 32116
+ 51 32117
s 529
* 32119 10092
= 1 32120
= 32120 1
+ 51 9260
* 32123 17457
+ 51 1348
* 32125 10127
= 32126 1
+ 32115 9260
+ 17457 32128
* 5 30886
+ 32130 1348
+ 10127 32131
= 32132 1
+ 9262 32128
+ 51 32134
+ 10126 32131
+ 51 32136
= 32137 246
+ 32130 1
+ 10126 32139
+ 32130 17461
= 32140 32141
+ 1346 8
= 32143 17884
all 32144
spec 34 9262 4077
spec 32145 32115 32146
spec 32142 9260 32147
refl 32135
law 32149
subst 32138 32134 32117 32148 32150
+ 10127 1
= 32152 17789
spec 8825 9262 8826
spec 32153 32128 32154
subst 32133 32135 32118 32151 32155
* 51 17457
* 9260 17457
+ 32157 32158
* 51 10127
* 1348 10127
+ 32160 32161
= 32162 1
+ 17457 32158
+ 10127 32161
= 32165 32152
= 32161 1
+ 9260 32115
= 14369 14394
spec 15 9260 4077
spec 32169 32115 32170
* 9260 9262
+ 31161 32172
* 1348 51
* 1348 10126
+ 32174 32175
= 32176 1
+ 9260 32172
+ 1348 32175
= 32179 14369
= 32175 1
* 1 3690
* 5 32182
* 5 3892
* 17 32184
= 32185 1
* 64 3690
spec 31170 3690 31171
* 59 3690
* 69 3892
* 1 3892
= 32190 32191
refl 32189
law 32193
subst 32192 59 64 9265 32194
= 1 32190
spec 20705 1 20706
spec 84 3690 32197
subst 32196 32189 32183 32198 32194
subst 32186 32189 32187 32195 32199
subst 32186 32187 32115 32188 32200
* 17 9262
* 5 32202
* 127 10126
* 17 32204
= 32205 70
= 32204 1
* 9262 17
spec 20819 17 20820
* 70 17
* 163 127
= 32211 1320
refl 32210
law 32213
subst 32212 70 9262 17468 32214
= 1 32211
spec 20704 17 20830
subst 32216 32210 32202 32217 32214
subst 32207 32210 32208 32215 32218
subst 32207 32208 32182 32209 32219
refl 32203
law 32221
subst 32206 32202 32182 32220 32222
spec 22293 9262 22294
subst 32181 32203 32183 32223 32224
subst 32181 32183 32115 32201 32225
refl 32178
law 32227
subst 32180 32172 32115 32226 32228
+ 1 32175
= 32176 32230
spec 53 9260 4077
refl 32173
law 32233
subst 32231 31161 9260 32232 32234
subst 32177 32178 32168 32229 32235
* 1348 246
+ 32174 20812
= 32237 32238
* 3042 8
+ 20692 20840
= 32240 32241
all 32242
spec 74 9260 4077
spec 32243 51 32244
spec 32239 9262 32245
subst 32167 32173 32168 32236 32246
subst 32167 32168 32128 32171 32247
refl 32164
law 32249
subst 32166 32158 32128 32248 32250
+ 1 32161
= 32162 32252
= 32160 1
* 51 9262
+ 3556 32255
* 51 10126
+ 3556 32257
= 32258 1
+ 51 32255
+ 51 32257
= 32261 246
spec 56 9262 4077
refl 32260
law 32264
subst 32262 32255 9262 32263 32265
+ 1 32257
= 32258 32267
refl 32256
law 32269
subst 32268 3556 51 4649 32270
subst 32259 32260 17457 32266 32271
spec 8837 9262 8843
subst 32254 32256 17457 32272 32273
refl 32159
law 32275
subst 32253 32157 17457 32274 32276
subst 32163 32164 32129 32251 32277
* 32125 1
+ 55 20812
= 32279 32280
spec 4666 9260 4667
spec 32281 17457 32282
subst 32127 32159 32129 32278 32283
subst 32127 32129 32118 32156 32284
* 32123 579
* 32125 10092
= 32287 32279
refl 32286
law 32289
subst 32288 579 17457 17496 32290
* 1 10092
= 32120 32292
= 32119 1
+ 9260 51
spec 32169 51 32170
s 9260
+ 1348 51
= 1 32298
= 32298 1
+ 9260 0
s 32301
+ 1348 0
s 32303
= 32304 208
add0 9260
law 32306
refl 32302
law 32308
subst 32305 32301 9260 32307 32309
addS 9260 0
law 32311
subst 32300 32302 32297 32310 32312
refl 32295
law 32314
subst 32299 32295 32297 32313 32315
= 32119 208
refl 584
law 32318
subst 32317 69 9260 20106 32319
subst 32294 32297 32295 32316 32320
subst 32294 32295 32123 32296 32321
refl 585
law 32323
subst 32293 584 32123 32322 32324
subst 32122 32286 32124 32291 32325
subst 32122 32124 32118 32285 32326
subst 32121 585 32118 32327 32324
+ 32117 51
+ 10126 1348
+ 32130 32330
+ 32331 51
= 32332 1
+ 51 32116
+ 32115 32334
+ 32130 246
+ 51 32139
= 32336 32337
* 17 30906
+ 32339 8
+ 32339 1
+ 5 32341
= 32340 32342
all 32343
spec 34 32115 4077
spec 32344 51 32345
spec 32338 32116 32346
+ 32116 51
+ 32115 32348
+ 32330 51
+ 32130 32350
= 32351 32139
= 32350 1
+ 9262 32123
= 17783 17789
spec 32145 51 32146
spec 32355 9260 32356
+ 9262 32295
+ 10126 32298
= 32359 17461
refl 32358
law 32361
subst 32360 32295 32123 32296 32362
+ 32330 1
+ 10126 14369
= 32364 32365
+ 17790 1
= 32367 32143
all 32368
spec 23 9262 4077
spec 32369 9260 32370
spec 32366 51 32371
subst 32353 32358 32354 32363 32372
subst 32353 32354 32334 32357 32373
refl 32349
law 32375
subst 32352 32348 32334 32374 32376
+ 32331 1
+ 32130 32364
= 32378 32379
+ 32339 5
+ 32381 1
= 32382 32340
all 32383
spec 23 32115 4077
spec 32384 32116 32385
spec 32380 51 32386
subst 32333 32349 32335 32377 32387
subst 32333 32335 32118 32347 32388
s 32117
= 1 32332
+ 32117 0
s 32392
+ 32331 0
s 32394
= 32395 208
add0 32117
law 32397
refl 32393
law 32399
subst 32396 32392 32117 32398 32400
addS 32117 0
law 32402
subst 32333 32393 32390 32401 32403
refl 32329
law 32405
subst 32391 32329 32390 32404 32406
= 32112 208
= 32111 1
* 1 9260
+ 32410 5
+ 1 32411
* 17 32412
* 5 1348
+ 32414 17
+ 5 32415
* 127 32416
= 32417 1
* 17 32411
+ 70 32419
* 127 32415
+ 163 32421
= 32422 1
+ 9262 32419
+ 10126 32421
= 32425 17461
= 32421 1
* 17 32410
+ 32428 69
* 127 32414
+ 32430 529
= 32431 1
+ 32115 69
+ 32130 529
= 32434 32139
refl 32433
law 32436
subst 32435 69 9260 20106 32437
+ 1 529
= 32431 32439
= 32430 1
* 17 9260
* 1 32442
* 5 31530
= 32444 59
= 31530 1
* 9260 17
spec 22293 17 22294
* 69 17
= 31536 1320
refl 32449
law 32451
subst 32450 69 9260 20106 32452
= 1 31536
spec 22303 17 22304
subst 32454 32449 32442 32455 32452
subst 32446 32449 32447 32453 32456
subst 32446 32447 32114 32448 32457
refl 32443
law 32459
subst 32445 32442 32114 32458 32460
* 9262 9260
spec 20819 9260 20820
* 70 9260
* 163 1348
= 32465 20782
refl 32464
law 32467
subst 32466 70 9262 17468 32468
= 1 32465
spec 20704 9260 20830
subst 32470 32464 32428 32471 32468
subst 32441 32464 32462 32469 32472
subst 32441 32462 32443 32463 32473
subst 32441 32443 32115 32461 32474
refl 32429
law 32476
subst 32440 32428 32115 32475 32477
subst 32432 32433 32128 32438 32478
+ 32414 1
* 127 32480
+ 32430 302
= 32481 32482
spec 24832 32410 24833
spec 32483 5 32484
subst 32427 32429 32128 32479 32485
refl 32424
law 32487
subst 32426 32419 32128 32486 32488
+ 1 32421
= 32422 32490
refl 32420
law 32492
subst 32491 70 9262 17468 32493
subst 32423 32424 32134 32489 32494
spec 24832 1 24833
spec 30340 32411 32496
subst 32418 32420 32134 32495 32497
subst 32418 32134 32117 32148 32498
= 32111 302
= 32110 1
+ 32411 1
+ 32415 5
= 32503 1
+ 32410 13
+ 32414 8
+ 5 32480
= 32506 32507
* 17 3042
+ 32509 8
+ 32509 1
+ 5 32511
= 32510 32512
all 32513
spec 34 32410 4077
spec 32514 1 32515
spec 32508 5 32516
+ 32410 8
+ 32414 18
= 32519 32480
refl 32518
law 32521
subst 32520 8 13 16883 32522
+ 32415 1
+ 32414 25
= 32524 32525
+ 32509 5
+ 32527 1
= 32528 32510
all 32529
spec 23 32410 4077
spec 32530 5 32531
spec 32526 1 32532
subst 32504 32518 32505 32523 32533
subst 32504 32505 32412 32517 32534
= 32110 13
= 32109 1
* 5 17457
* 17 10127
= 32539 1
+ 5 32410
spec 11157 32410 11158
* 5 9262
+ 10619 32543
* 17 10126
+ 13749 32545
= 32546 1
+ 5 32543
+ 17 32545
= 32549 25
= 32545 1
* 64 17
spec 31170 17 31171
* 59 17
* 69 127
= 32555 1320
refl 32554
law 32557
subst 32556 59 64 9265 32558
= 1 32555
spec 84 17 32197
subst 32560 32554 32543 32561 32558
subst 32551 32554 32552 32559 32562
subst 32551 32552 32410 32553 32563
refl 32548
law 32565
subst 32550 32543 32410 32564 32566
+ 1 32545
= 32546 32568
refl 32544
law 32570
subst 32569 10619 5 8165 32571
subst 32547 32548 32541 32567 32572
spec 30356 9262 30357
subst 32540 32544 32541 32573 32574
subst 32540 32541 32411 32542 32575
= 32109 70
refl 580
law 32578
subst 32577 579 17457 17496 32579
subst 32537 32538 32411 32576 32580
refl 581
law 32582
subst 32536 580 32411 32581 32583
subst 32501 32502 32412 32535 32584
refl 582
law 32586
subst 32500 581 32412 32585 32587
subst 32409 32413 32117 32499 32588
refl 583
law 32590
subst 32408 582 32117 32589 32591
subst 32113 32390 32329 32407 32592
subst 32113 32329 32118 32389 32593
subst 32113 32118 585 32328 32594
gen 32595
gen 32596
gen 32597
mp 589 32108 32598
intro 32599
* 26257 5
* 27756 1
s 32602
= 32601 32603
imp 32604 89
all 32605
imp 32606 89
imp 32607 89
all 32608
imp 32609 89
= 58 545
imp 32611 89
all 32612
spec 28469 208 4077
spec 256 1 4077
mp 256 32614 32615
spec 12823 127 12825
= 18930 17
spec 278 5 4077
+ 183 5
= 1 32620
= 32620 1
+ 7628 5
= 32623 1
spec 11114 1 11115
subst 32624 8823 16846 16886 32625
= 32620 13
refl 7
law 32628
subst 32627 6 4662 11174 32629
subst 32622 8822 16846 32626 32630
subst 32621 7 16846 32631 32629
subst 18933 16846 7 32632 18940
subst 18933 7 17 4077 32633
mp 32618 32619 32634
intro 32635
mp 280 32617 32636
mp 9386 32637 4077
mp 2256 32616 32638
* 28611 5
s 32031
= 32640 32641
imp 32642 89
all 32643
imp 32644 89
imp 32645 89
all 32646
imp 32647 89
* 26257 1
* 26256 26256
* 26256 32650
s 32651
= 32649 32652
imp 32653 89
all 32654
= 246 26256
imp 32656 89
all 32657
imp 32658 89
spec 527 557 4077
= 246 732
imp 32661 89
all 32662
imp 32663 89
imp 250 32664
imp 11720 32665
spec 454 183 4077
spec 32666 545 32667
mp 11716 32668 29899
mp 1836 32669 4077
mp 32659 32660 32670
* 727 854
s 32672
* 32673 5
s 32016
= 32674 32675
imp 32676 89
all 32677
imp 32678 89
imp 32679 89
all 32680
imp 32681 89
* 725 28610
* 9687 32683
+ 32684 5
* 28611 32685
= 32686 32641
imp 32687 89
all 32688
imp 32689 89
* 258 26256
* 4501 32691
+ 32692 1
spec 32680 32693 4077
* 26257 32693
* 27756 32692
s 32696
= 32695 32697
spec 32688 32692 4077
= 32686 1
* 26257 32692
+ 32701 32649
* 28611 32684
+ 32703 32640
= 32704 1
+ 32701 32652
* 28610 28610
* 28610 32707
s 32708
+ 32703 32709
= 32710 1
* 677 32692
s 32712
+ 32701 32713
* 27694 32684
s 32715
+ 32703 32716
= 32717 1
+ 26257 677
* 32719 32692
s 32720
+ 28611 27694
* 32722 32684
s 32723
* 1 32684
s 32725
= 32724 32726
= 1 27784
= 27784 1
+ 258 183
* 32730 382
s 32731
+ 725 258
* 32733 683
s 32734
= 32735 1
+ 26256 677
s 32737
= 1 32722
+ 28611 1
+ 28610 1
s 32741
= 32740 32742
spec 11 26256 4077
spec 32743 677 32744
refl 32719
law 32746
subst 32739 32719 32738 32745 32747
= 32735 208
* 32733 1
+ 735 263
= 32750 32751
+ 727 5
* 32753 1
+ 29190 59
= 32754 32755
all 32756
spec 80 258 4077
spec 32757 183 32758
spec 32752 382 32759
refl 32732
law 32761
subst 32749 32731 32737 32760 32762
subst 32736 32738 32719 32748 32763
s 5451
= 27784 32765
+ 258 17
s 32767
= 1 32733
addS 258 17
law 32770
refl 32730
law 32772
subst 32769 32730 32768 32771 32773
= 727 208
+ 725 127
= 1 32776
refl 32767
law 32778
subst 32777 32767 142 4077 32779
refl 725
law 32781
subst 32775 142 32767 32780 32782
subst 30479 32768 32730 32774 32783
refl 27756
law 32785
subst 32766 725 32730 32784 32786
subst 32729 32732 32719 32764 32787
subst 32728 27756 32719 32788 32786
refl 32721
law 32790
subst 32727 32719 27756 32789 32791
+ 32701 32712
s 32793
+ 32703 32715
s 32795
= 32796 208
= 1 32723
* 32722 1
* 28611 1
* 27694 1
+ 32800 32801
= 32799 32802
+ 32673 5
* 32804 1
* 32673 1
+ 32806 59
= 32805 32807
all 32808
spec 80 26257 4077
spec 32809 677 32810
spec 32803 32692 32811
refl 32720
law 32813
subst 32798 32720 32793 32812 32814
refl 32794
law 32816
subst 32797 32793 32720 32815 32817
addS 32701 32712
law 32819
subst 32718 32794 32721 32818 32820
subst 32718 32721 32697 32792 32821
+ 32703 208
= 32710 32823
= 1 32715
= 32715 1
* 183 4501
* 382 32691
* 32827 32828
* 683 32683
* 1 32830
= 32831 32708
* 258 9687
= 1 32833
= 32833 1
* 258 21591
* 725 9678
= 32837 735
refl 32836
law 32839
subst 32838 21591 382 4077 32840
+ 32414 10126
+ 9260 32842
+ 5 32843
= 1 32837
= 32837 1
* 7630 16778
* 8412 30888
= 32848 1
+ 16778 32842
+ 30888 1
+ 17 14369
= 32851 32852
spec 11207 9260 11208
spec 32853 32842 32854
* 51 16778
* 127 16778
+ 32856 32857
* 51 30888
* 142 30888
+ 32859 32860
= 32861 1
+ 16778 32857
+ 30888 32860
= 32864 32851
= 32860 1
+ 10126 32414
spec 10133 32414 10134
* 127 9260
+ 163 32869
* 142 1348
+ 161 32871
= 32872 1
+ 10126 32869
+ 1346 32871
= 32875 10131
= 32871 1
* 5 529
* 17 2288
= 32879 70
refl 32878
law 32881
subst 32880 529 1348 20791 32882
* 10126 17
spec 20701 17 20707
* 163 17
* 161 127
= 32887 1320
refl 32886
law 32889
subst 32888 163 10126 10137 32890
= 1 32887
spec 20716 17 20717
subst 32892 32886 32869 32893 32890
subst 32877 32886 32884 32891 32894
subst 32877 32884 32878 32885 32895
subst 32877 32878 32414 32883 32896
refl 32874
law 32898
subst 32876 32869 32414 32897 32899
+ 1 32871
= 32872 32901
refl 32870
law 32903
subst 32902 163 10126 10137 32904
subst 32873 32874 32867 32900 32905
* 142 25
+ 161 1180
= 32907 32908
* 545 8
+ 1145 1147
= 32910 32911
all 32912
spec 74 127 4077
spec 32913 5 32914
spec 32909 9260 32915
subst 32866 32870 32867 32906 32916
subst 32866 32867 32842 32868 32917
refl 32863
law 32919
subst 32865 32857 32842 32918 32920
+ 1 32860
= 32861 32922
= 32859 1
* 51 9260
+ 348 32925
+ 9938 31608
= 32927 1
+ 5 32925
+ 17 31608
= 32930 25
spec 56 9260 4077
refl 32929
law 32933
subst 32931 32925 9260 32932 32934
+ 1 31608
= 32927 32936
refl 32926
law 32938
subst 32937 348 5 10286 32939
subst 32928 32929 16778 32935 32940
spec 31628 9260 31629
subst 32924 32926 16778 32941 32942
refl 32858
law 32944
subst 32923 32856 16778 32943 32945
subst 32862 32863 32850 32921 32946
spec 10293 16778 10294
subst 32849 32858 32850 32947 32948
subst 32849 32850 32844 32855 32949
* 7630 21591
* 8412 9678
= 32952 10291
= 9678 1
* 7628 5
* 7630 17
= 32956 1
+ 348 69
+ 9938 529
= 32959 1
+ 5 69
+ 17 529
= 32962 25
refl 32961
law 32964
subst 32963 69 9260 20106 32965
= 32959 32439
refl 32958
law 32968
subst 32967 348 5 10286 32969
subst 32960 32961 16778 32966 32970
= 31698 31701
spec 4666 17 4667
spec 32972 5 32973
subst 32957 32958 16778 32971 32974
= 9678 9262
refl 21591
law 32977
subst 32976 183 7628 7698 32978
subst 32954 32955 16778 32975 32979
refl 32951
law 32981
subst 32953 21591 16778 32980 32982
* 1 9678
= 32837 32984
subst 32985 258 7630 10319 32840
subst 32846 32951 32847 32983 32986
subst 32846 32847 32844 32950 32987
subst 32845 32836 32844 32988 32840
* 7628 10269
+ 17 1346
* 7630 32991
= 32992 1
+ 9260 32414
+ 10269 32994
+ 1348 32509
+ 32991 32996
= 32997 1
+ 10126 32994
+ 5 32999
+ 1346 32996
+ 17 33001
= 33002 25
= 33001 1
+ 9260 32867
+ 1346 32509
+ 1348 33006
= 33007 14369
refl 33005
law 33009
subst 33008 32867 32842 32868 33010
+ 1346 14369
+ 1348 10131
= 33012 33013
spec 17804 9260 17805
spec 33014 32414 33015
subst 33004 33005 32843 33011 33016
refl 33000
law 33018
subst 33003 32999 32843 33017 33019
+ 32991 1
+ 17 10131
= 33021 33022
spec 11207 10126 11208
spec 33023 32994 33024
subst 32998 33000 32844 33020 33025
* 51 10269
* 17 10269
+ 33027 33028
* 51 32991
* 127 32991
+ 33030 33031
= 33032 1
+ 10269 33028
+ 32991 33031
= 33035 33021
= 33031 1
+ 69 32545
* 127 1346
+ 529 33039
= 33040 1
+ 9260 32545
+ 1348 33039
= 33043 14369
= 33039 1
* 9260 127
spec 22293 127 22294
* 529 142
= 33048 5228
refl 32555
law 33050
subst 33049 69 9260 20106 33051
= 1 33048
spec 22303 127 22304
subst 33053 32555 32545 33054 33051
subst 33045 32555 33046 33052 33055
subst 33045 33046 32414 33047 33056
refl 33042
law 33058
subst 33044 32545 32414 33057 33059
+ 1 33039
= 33040 33061
refl 33038
law 33063
subst 33062 69 9260 20106 33064
subst 33041 33042 32994 33060 33065
* 127 25
+ 529 302
= 33067 33068
spec 24832 5 24833
spec 33069 10126 33070
subst 33037 33038 32994 33066 33071
refl 33034
law 33073
subst 33036 33028 32994 33072 33074
+ 1 33031
= 33032 33076
= 33030 1
+ 348 32257
* 51 1346
+ 9938 33080
= 33081 1
+ 5 32257
+ 17 33080
= 33084 25
spec 56 10126 4077
refl 33083
law 33087
subst 33085 32257 10126 33086 33088
+ 1 33080
= 33081 33090
refl 33079
law 33092
subst 33091 348 5 10286 33093
subst 33082 33083 10269 33089 33094
spec 31628 10126 31629
subst 33078 33079 10269 33095 33096
refl 33029
law 33098
subst 33077 33027 10269 33097 33099
subst 33033 33034 32995 33075 33100
spec 32972 10269 32973
subst 32993 33029 32995 33101 33102
subst 32993 32995 32844 33026 33103
* 7628 4501
* 7630 9687
= 33106 31698
refl 33105
law 33108
subst 33107 4501 10269 10323 33109
* 1 9687
= 32833 33111
refl 32827
law 33113
subst 33112 183 7628 7698 33114
subst 32835 33105 32990 33110 33115
subst 32835 32990 32844 33104 33116
subst 32835 32844 32836 32989 33117
subst 32835 32836 26256 32841 33118
subst 32834 32827 26256 33119 33114
* 28610 1
= 33121 32708
= 1 32830
= 32830 1
* 382 258
* 33125 26256
* 683 725
* 33127 28610
* 1 28610
= 33128 33129
spec 18799 258 18800
refl 33126
law 33132
subst 33130 33125 26256 33131 33133
= 1 33128
* 33127 1
* 683 735
= 33136 33137
spec 22201 258 22202
spec 33138 26256 33139
subst 33135 33126 32828 33140 33133
subst 33124 33126 32650 33134 33141
refl 32828
law 33143
subst 33123 32828 32650 33142 33144
refl 32651
law 33146
subst 33122 32650 32828 33145 33147
subst 32832 26256 32827 33120 33148
* 9687 1
* 27694 33150
* 32833 1444
= 33151 33152
* 27740 59
* 732 1530
= 33154 33155
all 33156
* 9080 59
* 1293 70
= 33158 33159
all 33160
all 33161
spec 535 183 4077
spec 33162 382 33163
spec 33157 4501 33164
spec 33153 32691 33165
subst 32826 32829 32651 33149 33166
refl 32712
law 33168
subst 32825 32712 32651 33167 33169
refl 32706
law 33171
subst 32824 32651 32712 33170 33172
subst 32711 32714 32697 32822 33173
+ 32703 1
= 32704 33175
refl 32702
law 33177
subst 33176 32649 32652 4077 33178
subst 32705 32706 32697 33174 33179
+ 32684 1
* 28611 33181
+ 32703 32800
= 33182 33183
* 32673 8
+ 32674 32806
= 33185 33186
all 33187
spec 74 26257 4077
spec 33188 32692 33189
spec 33184 1 33190
subst 32700 32702 32697 33180 33191
mp 32698 32699 33192
intro 33193
mp 32690 32694 33194
intro 33195
mp 32682 4077 33196
intro 33197
gen 33198
mp 32655 32671 33199
intro 33200
dne 33201
mp 32648 4077 33202
intro 33203
gen 33204
mp 32613 32639 33205
intro 33206
dne 33207
mp 32610 4077 33208
intro 33209
gen 33210
mp 329 4077 33211
intro 33212
dne 33213
intro 33214
intro 33215
intro 33216
intro 33217
gen 33218
gen 33219
gen 33220
gen 33221
mp 578 32600 33222
intro 33223
* 2288 69
= 33225 1
* 127 83
* 127 69
* 142 33228
= 33229 1
* 127 31169
* 161 163
= 1 33232
spec 20716 70 20717
refl 531
law 33235
subst 33233 531 33231 33234 33236
= 33229 1180
= 33228 1
* 17 163
= 1 33240
= 33240 1
= 33240 70
refl 31169
law 33244
subst 33243 70 9262 17468 33245
subst 33242 32543 32410 32564 33246
subst 33241 31169 32410 33247 33245
* 17 64
= 32869 1
* 1 69
= 32878 59
refl 33251
law 33253
subst 33252 69 9260 20106 33254
* 9262 5
spec 20819 5 20820
* 70 5
= 32886 9262
refl 33258
law 33260
subst 33259 70 9262 17468 33261
= 1 32886
spec 20704 5 20830
subst 33263 33258 33249 33264 33261
subst 33250 33258 33256 33262 33265
subst 33250 33256 33251 33257 33266
subst 33250 33251 32410 33255 33267
= 33228 302
refl 83
law 33270
subst 33269 59 64 9265 33271
subst 33239 33249 32410 33268 33272
subst 33239 32410 31169 33248 33273
refl 33227
law 33275
subst 33238 83 31169 33274 33276
subst 33230 33231 531 33237 33277
spec 31544 59 31545
subst 33226 33227 531 33278 33279
gen 33280
gen 33281
gen 33282
gen 33283
mp 536 33224 33284
intro 33285
spec 251 1 4077
mp 250 33287 4077
* 17 3690
s 33289
= 21594 33290
imp 33291 89
all 33292
imp 33293 89
s 59
* 6 33295
= 33296 522
spec 33292 33295 4077
s 64
* 208 33299
* 1 9058
s 33301
= 33300 33302
subst 321 5 208 4077 6994
* 6 5
s 33305
* 395 33306
= 33307 1
+ 9058 33301
+ 9058 33309
+ 9058 33310
+ 1 33311
+ 1 33312
+ 1 33313
+ 51 33314
+ 51 33315
* 208 9634
s 33317
* 6 3570
s 33319
= 1 33320
= 33320 1
+ 33315 51
+ 520 521
+ 520 33324
+ 520 33325
+ 5 33326
+ 5 33327
+ 5 33328
+ 51 33329
+ 33330 51
= 33331 1
+ 33314 51
+ 51 33333
+ 33329 51
+ 51 33335
= 33336 246
= 33335 1
+ 51 33313
+ 1 33339
spec 16193 33313 16195
+ 33313 51
+ 1 33342
+ 33328 51
+ 5 33344
= 33345 8
= 33344 1
+ 51 33312
+ 1 33348
spec 16193 33312 16195
+ 33312 51
+ 1 33351
+ 33327 51
+ 5 33353
= 33354 8
= 33353 1
+ 51 33311
+ 1 33357
spec 16193 33311 16195
+ 33311 51
+ 1 33360
+ 33326 51
+ 5 33362
= 33363 8
= 33362 1
+ 51 33310
+ 9058 33366
+ 520 246
= 33368 10715
spec 10706 51 10707
spec 33369 33310 33370
+ 33310 51
+ 9058 33372
+ 33325 51
+ 520 33374
= 33375 3576
= 33374 1
+ 51 33309
+ 9058 33378
spec 33369 33309 33370
+ 33309 51
+ 9058 33381
+ 33324 51
+ 520 33383
= 33384 3576
= 33383 1
+ 51 33301
+ 9058 33387
spec 33369 33301 33370
+ 33301 51
+ 9058 33390
+ 521 51
+ 520 33392
= 33393 3576
+ 521 1
+ 1 521
= 33395 33396
spec 15 33301 4077
spec 33397 51 33398
refl 33391
law 33400
subst 33394 33390 33387 33399 33401
+ 33324 1
+ 520 33395
= 33403 33404
+ 3690 5
+ 33406 1
= 33407 10703
all 33408
spec 23 9058 4077
spec 33409 33301 33410
spec 33405 51 33411
subst 33386 33391 33388 33402 33412
subst 33386 33388 33378 33389 33413
refl 33382
law 33415
subst 33385 33381 33378 33414 33416
+ 33325 1
+ 520 33403
= 33418 33419
spec 33409 33309 33410
spec 33420 51 33421
subst 33377 33382 33379 33417 33422
subst 33377 33379 33366 33380 33423
refl 33373
law 33425
subst 33376 33372 33366 33424 33426
+ 33326 1
+ 520 33418
= 33428 33429
spec 33409 33310 33410
spec 33430 51 33431
subst 33365 33373 33367 33427 33432
subst 33365 33367 33357 33371 33433
refl 33361
law 33435
subst 33364 33360 33357 33434 33436
+ 33327 1
+ 5 33428
= 33438 33439
spec 22 33311 16205
spec 33440 51 33441
subst 33356 33361 33358 33437 33442
subst 33356 33358 33348 33359 33443
refl 33352
law 33445
subst 33355 33351 33348 33444 33446
+ 33328 1
+ 5 33438
= 33448 33449
spec 22 33312 16205
spec 33450 51 33451
subst 33347 33352 33349 33447 33452
subst 33347 33349 33339 33350 33453
refl 33343
law 33455
subst 33346 33342 33339 33454 33456
+ 33329 1
+ 5 33448
= 33458 33459
spec 22 33313 16205
spec 33460 51 33461
subst 33338 33343 33340 33457 33462
subst 33338 33340 33315 33341 33463
refl 33334
law 33465
subst 33337 33333 33315 33464 33466
+ 33330 1
+ 51 33458
= 33468 33469
spec 8825 33314 8826
spec 33470 51 33471
subst 33332 33334 33316 33467 33472
s 33315
= 1 33331
+ 33315 0
s 33476
+ 33330 0
s 33478
= 33479 208
add0 33315
law 33481
refl 33477
law 33483
subst 33480 33476 33315 33482 33484
addS 33315 0
law 33486
subst 33332 33477 33474 33485 33487
refl 33323
law 33489
subst 33475 33323 33474 33488 33490
= 33320 208
= 33319 1
* 246 10600
+ 5 520
+ 5 33495
+ 51 33496
* 4662 33497
= 33498 1
+ 1 33310
+ 10600 33500
+ 5 33325
+ 33497 33502
= 33503 1
+ 10599 33500
+ 51 33505
+ 33496 33502
+ 51 33507
= 33508 246
= 33507 1
+ 10598 33500
+ 1 33511
+ 33495 33502
+ 5 33513
= 33514 8
= 33513 1
+ 9058 33500
+ 1 33517
+ 520 33502
+ 5 33519
= 33520 8
spec 10702 33310 10708
refl 33518
law 33523
subst 33521 33517 33312 33522 33524
+ 33495 1
= 33526 10701
spec 22 9058 16205
spec 33527 33500 33528
subst 33516 33518 33313 33525 33529
refl 33512
law 33531
subst 33515 33511 33313 33530 33532
+ 33496 1
+ 5 33526
= 33534 33535
spec 22 10598 16205
spec 33536 33500 33537
subst 33510 33512 33314 33533 33538
refl 33506
law 33540
subst 33509 33505 33314 33539 33541
+ 33497 1
+ 51 33534
= 33543 33544
spec 8825 10599 8826
spec 33545 33500 33546
subst 33504 33506 33315 33542 33547
* 51 10600
* 1 10600
+ 33549 33550
* 51 33497
* 5 33497
+ 33552 33553
= 33554 1
+ 10600 33550
+ 33497 33553
= 33557 33543
= 33553 1
* 1 10599
+ 52 33560
* 5 33496
+ 10619 33562
= 33563 1
+ 1 33560
+ 5 33562
= 33566 8
= 33562 1
* 1 10598
+ 9058 33569
* 5 33495
+ 520 33571
= 33572 3576
* 5 8
+ 520 59
= 33574 33575
spec 73 1 10630
spec 33576 9058 33577
refl 33570
law 33579
subst 33573 33569 33309 33578 33580
spec 33576 10598 33577
subst 33568 33570 33310 33581 33582
refl 33565
law 33584
subst 33567 33560 33310 33583 33585
+ 1 33562
= 33563 33587
refl 33561
law 33589
subst 33588 52 1 10623 33590
subst 33564 33565 33500 33586 33591
spec 10629 10599 10631
subst 33559 33561 33500 33592 33593
refl 33556
law 33595
subst 33558 33550 33500 33594 33596
+ 1 33553
= 33554 33598
= 33552 1
* 51 10599
+ 3556 33601
* 51 33496
+ 3556 33603
= 33604 1
+ 51 33601
+ 51 33603
= 33607 246
= 33603 1
* 51 10598
+ 55 33610
* 51 33495
+ 348 33612
= 33613 1
+ 1 33610
+ 5 33612
= 33616 8
= 33612 1
* 51 9058
+ 55 33619
* 51 520
+ 348 33621
= 33622 1
+ 1 33619
+ 5 33621
= 33625 8
spec 56 9058 4077
refl 33624
law 33628
subst 33626 33619 9058 33627 33629
+ 1 33621
= 33622 33631
refl 33620
law 33633
subst 33632 55 1 7288 33634
subst 33623 33624 10598 33630 33635
spec 8841 1 8842
spec 8840 9058 33637
subst 33618 33620 10598 33636 33638
refl 33615
law 33640
subst 33617 33610 10598 33639 33641
+ 1 33612
= 33613 33643
refl 33611
law 33645
subst 33644 55 1 7288 33646
subst 33614 33615 10599 33642 33647
spec 8840 10598 33637
subst 33609 33611 10599 33648 33649
refl 33606
law 33651
subst 33608 33601 10599 33650 33652
+ 1 33603
= 33604 33654
refl 33602
law 33656
subst 33655 3556 51 4649 33657
subst 33605 33606 10600 33653 33658
spec 8837 10599 8843
subst 33600 33602 10600 33659 33660
refl 33551
law 33662
subst 33599 33549 10600 33661 33663
subst 33555 33556 33501 33597 33664
spec 4665 10600 10660
subst 33499 33551 33501 33665 33666
subst 33499 33501 33315 33548 33667
* 246 9634
* 4662 3570
= 33670 4663
refl 33669
law 33672
subst 33671 9634 10600 10676 33673
* 1 3570
= 33319 33675
refl 33317
law 33677
subst 33676 208 246 9992 33678
subst 33493 33669 33494 33674 33679
subst 33493 33494 33315 33668 33680
refl 33318
law 33682
subst 33492 33317 33315 33681 33683
subst 33322 33474 33323 33491 33684
subst 33322 33323 33316 33473 33685
subst 33321 33318 33316 33686 33683
+ 51 10598
* 8820 33688
+ 51 33495
* 17780 33690
= 33691 1
+ 1 33500
+ 51 33693
+ 33688 33694
+ 5 33502
+ 51 33696
+ 33690 33697
= 33698 1
+ 10598 33694
+ 51 33700
+ 33495 33697
+ 51 33702
= 33703 246
= 33702 1
+ 9058 33694
+ 1 33706
+ 520 33697
+ 5 33708
= 33709 8
= 33708 1
+ 9058 33693
+ 51 33712
+ 520 33696
+ 51 33714
= 33715 246
= 33714 1
spec 10702 33500 10708
subst 33717 33518 33313 33525 33718
refl 33713
law 33720
subst 33716 33712 33313 33719 33721
spec 33369 33693 33370
subst 33711 33713 33339 33722 33723
refl 33707
law 33725
subst 33710 33706 33339 33724 33726
spec 33527 33694 33528
subst 33705 33707 33340 33727 33728
subst 33705 33340 33315 33341 33729
refl 33701
law 33731
subst 33704 33700 33315 33730 33732
+ 33690 1
+ 51 33526
= 33734 33735
spec 8825 10598 8826
spec 33736 33694 33737
subst 33699 33701 33316 33733 33738
* 51 33688
* 246 33688
+ 33740 33741
* 51 33690
* 4662 33690
+ 33743 33744
= 33745 1
+ 33688 33741
+ 33690 33744
= 33748 33734
= 33744 1
+ 1 33309
+ 33688 33751
+ 5 33324
+ 33690 33753
= 33754 1
+ 10598 33751
+ 51 33756
+ 33495 33753
+ 51 33758
= 33759 246
= 33758 1
+ 9058 33751
+ 1 33762
+ 520 33753
+ 5 33764
= 33765 8
spec 10702 33309 10708
refl 33763
law 33768
subst 33766 33762 33500 33767 33769
spec 33527 33751 33528
subst 33761 33763 33693 33770 33771
refl 33757
law 33773
subst 33760 33756 33693 33772 33774
spec 33736 33751 33737
subst 33755 33757 33694 33775 33776
* 1 33688
+ 33740 33778
* 5 33690
+ 33743 33780
= 33781 1
+ 33688 33778
+ 33690 33780
= 33784 33734
= 33780 1
+ 52 33569
+ 10619 33571
= 33788 1
+ 1 33569
+ 5 33571
= 33791 8
refl 33790
law 33793
subst 33792 33569 33309 33578 33794
+ 1 33571
= 33788 33796
refl 33787
law 33798
subst 33797 52 1 10623 33799
subst 33789 33790 33751 33795 33800
spec 10629 10598 10631
subst 33786 33787 33751 33801 33802
refl 33783
law 33804
subst 33785 33778 33751 33803 33805
+ 1 33780
= 33781 33807
= 33743 1
+ 3556 33610
+ 3556 33612
= 33811 1
+ 51 33610
+ 51 33612
= 33814 246
refl 33813
law 33816
subst 33815 33610 10598 33639 33817
= 33811 33643
refl 33810
law 33820
subst 33819 3556 51 4649 33821
subst 33812 33813 33688 33818 33822
spec 8837 10598 8843
subst 33809 33810 33688 33823 33824
refl 33779
law 33826
subst 33808 33740 33688 33825 33827
subst 33782 33783 33752 33806 33828
spec 4665 33688 10660
subst 33750 33779 33752 33829 33830
subst 33750 33752 33694 33777 33831
refl 33747
law 33833
subst 33749 33741 33694 33832 33834
+ 1 33744
= 33745 33836
refl 33742
law 33838
subst 33837 33740 33688 33825 33839
subst 33746 33747 33695 33835 33840
* 17780 1
+ 55 4663
= 33842 33843
spec 4666 246 4667
spec 33844 33688 33845
subst 33692 33742 33695 33841 33846
subst 33692 33695 33316 33739 33847
* 208 1
s 33849
* 8820 33850
* 17780 33306
= 33852 33842
= 33306 1
+ 10598 51
+ 33495 51
= 33856 1
+ 1 10678
spec 16193 9058 16195
+ 1 10723
+ 5 10725
= 33861 8
refl 33860
law 33863
subst 33862 10723 10678 10724 33864
spec 33527 51 33528
subst 33857 33860 33858 33865 33866
subst 33857 33858 33688 33859 33867
s 10598
= 1 33856
+ 10598 0
s 33871
+ 33495 0
s 33873
= 33874 208
add0 10598
law 33876
refl 33872
law 33878
subst 33875 33871 10598 33877 33879
addS 10598 0
law 33881
subst 33857 33872 33869 33880 33882
refl 33855
law 33884
subst 33870 33855 33869 33883 33885
= 33306 208
= 33305 1
* 246 1
* 4662 5
= 33890 1
+ 55 9058
+ 348 520
= 33893 10621
refl 33892
law 33895
subst 33894 55 1 7288 33896
spec 4665 1 10660
subst 33891 33892 10598 33897 33898
= 33305 64
refl 33849
law 33901
subst 33900 208 246 9992 33902
subst 33888 33889 10598 33899 33903
refl 33850
law 33905
subst 33887 33849 10598 33904 33906
subst 33854 33869 33855 33886 33907
subst 33854 33855 33688 33868 33908
refl 33851
law 33910
subst 33853 33850 33688 33909 33911
* 1 33306
= 33307 33913
* 17769 33850
refl 33915
law 33916
subst 33914 17769 8820 17852 33917
subst 33308 33851 33689 33912 33918
subst 33308 33689 33316 33848 33919
subst 33308 33316 33318 33687 33920
subst 33303 208 5 33304 33921
mp 33297 33298 33922
intro 33923
mp 33294 4077 33924
intro 33925
gen 33926
mp 211 33288 33927
intro 33928
dne 33929
intro 33930
gen 33931
mp 528 33286 33932
intro 33933
imp 508 89
all 33935
= 28992 17
imp 33937 89
all 33938
imp 33939 89
imp 33940 89
imp 780 33941
imp 33942 89
imp 33943 89
all 33944
imp 33945 89
spec 275 15314 4077
spec 33946 17 33947
imp 788 89
all 33949
imp 33950 89
spec 33949 1 4077
imp 28999 788
* 558 1
+ 33954 5
= 33955 382
imp 33956 89
all 33957
imp 33958 89
imp 33959 89
imp 25989 33960
imp 33961 89
imp 33962 25998
all 33963
= 501 683
imp 33965 89
all 33966
imp 33967 89
imp 33968 89
imp 372 33969
imp 33970 89
= 683 374
imp 33972 89
all 33973
imp 33974 89
imp 33975 89
imp 372 33976
imp 33977 89
imp 33971 33978
all 33979
all 33980
spec 512 127 4077
spec 33981 17 33982
spec 33964 5 33983
spec 33953 1 33984
mp 508 33985 4077
mp 381 33952 33986
intro 33987
mp 33951 4077 33988
intro 33989
gen 33990
mp 33936 33948 33991
intro 33992
dne 33993
gen 33994
gen 33995
gen 33996
mp 519 33934 33997
intro 33998
mp 507 4077 29138
intro 34000
dne 34001
mp 372 4077 34002
mp 505 4077 4077
intro 34004
intro 34005
mp 507 4077 34006
intro 34007
dne 34008
spec 633 1 4077
= 1 29151
subst 34011 501 142 4077 29159
subst 12177 501 374 29160 34012
mp 375 34010 34013
intro 34014
mp 635 4077 34015
intro 34016
gen 34017
mp 504 34009 34018
intro 34019
dne 34020
mp 378 34003 34021
intro 34022
intro 34023
gen 34024
gen 34025
gen 34026
gen 34027
mp 513 33999 34028
intro 34029
imp 10529 485
imp 250 34031
all 34032
imp 34033 489
imp 34034 89
imp 34035 89
imp 250 34036
imp 34037 89
imp 34038 89
all 34039
imp 34040 89
imp 497 34041
all 34042
imp 2167 485
imp 250 34044
all 34045
imp 34046 215
imp 34047 89
imp 34048 89
imp 250 34049
imp 34050 89
imp 34051 89
all 34052
imp 34053 89
ind 497
= 59 183
imp 34056 89
all 34057
imp 34058 89
imp 2167 34059
imp 250 34060
all 34061
imp 117 89
imp 34062 34063
imp 34064 89
imp 34065 89
imp 256 34066
imp 34067 89
spec 34052 208 4077
mp 256 4077 32615
= 246 0
imp 34071 89
all 34072
imp 34073 89
spec 196 0 4077
spec 9278 1 9279
spec 9277 0 34076
mp 250 34077 4077
mp 2167 34078 4077
mp 34074 34075 34079
intro 34080
dne 34081
intro 34082
intro 34083
gen 34084
mp 34062 4077 34085
mp 117 34086 18344
intro 34087
mp 34065 34070 34088
intro 34089
mp 34068 34069 34090
intro 34091
mp 34054 34055 34092
= 8 725
imp 34094 89
all 34095
imp 34096 89
imp 34097 485
imp 250 34098
all 34099
imp 34100 9423
imp 34101 89
imp 34102 89
imp 250 34103
imp 34104 89
imp 34105 89
all 34106
imp 34107 89
* 5 183
= 246 34109
imp 34110 89
all 34111
imp 34112 89
* 17 258
= 59 34114
imp 34115 89
all 34116
imp 34117 89
imp 10529 34118
imp 250 34119
all 34120
= 128 34109
imp 34122 89
all 34123
imp 34124 89
imp 34125 89
imp 34121 34126
imp 34127 89
imp 34128 89
imp 34113 34129
imp 34130 89
spec 34106 10670 4077
spec 454 1 4077
spec 453 6 34133
mp 250 34134 4077
spec 256 5 4077
mp 21861 34135 34136
mp 34113 4077 34137
imp 14379 89
spec 20239 183 20241
imp 544 390
imp 250 34141
spec 34142 1 4077
mp 250 34143 4077
spec 468 17 4729
spec 224 183 9749
mp 10529 34146 4077
mp 34139 34147 4077
mp 262 34145 34148
mp 481 34144 34149
mp 485 34140 34150
mp 34118 4077 34151
intro 34152
= 64 34109
spec 34116 5 4077
= 9262 34114
subst 2133 1 183 4077 4690
* 1 258
= 263 34158
spec 66 183 4077
spec 34159 5 34160
subst 34156 183 1 34157 34161
mp 34154 34155 34162
intro 34163
mp 34118 4077 34164
intro 34165
mp 34139 34153 34166
intro 34167
dne 34168
intro 34169
intro 34170
gen 34171
mp 34121 4077 34172
= 8 34109
imp 34174 89
all 34175
imp 34176 89
spec 18383 1 18384
spec 12902 10670 34178
mp 136 34179 4077
spec 476 1 4077
spec 475 6 34181
mp 21861 34182 34136
mp 34177 34180 34183
mp 34125 34173 34184
intro 34185
mp 34128 34138 34186
intro 34187
mp 34131 34132 34188
intro 34189
intro 34190
mp 136 4077 4077
intro 34192
intro 34193
mp 490 4077 34194
intro 34195
dne 34196
mp 136 34191 34197
intro 34198
mp 488 4077 4077
intro 34200
intro 34201
mp 490 4077 34202
intro 34203
dne 34204
mp 488 34199 34205
intro 34206
mp 491 4077 4077
intro 34208
intro 34209
mp 493 4077 34210
intro 34211
dne 34212
mp 491 34207 34213
intro 34214
mp 493 4077 28340
intro 34216
dne 34217
mp 250 34215 34218
intro 34219
mp 494 34220 4077
mp 34108 4077 34221
intro 34222
gen 34223
mp 496 4077 34224
intro 34225
dne 34226
intro 34227
gen 34228
mp 34043 34093 34229
gen 34230
mp 499 34030 34231
intro 34232
+ 13749 1
= 34234 69
imp 34235 89
all 34236
imp 34237 89
= 25 13749
imp 34239 89
all 34240
imp 34241 89
= 128 13849
imp 34243 89
all 34244
imp 34245 89
+ 13849 1
= 34247 5
imp 34248 89
all 34249
imp 34250 89
imp 34251 136
imp 34246 34252
spec 12903 10619 12904
spec 34253 59 34254
= 5 10619
spec 29689 10619 29690
= 1 13749
refl 10619
law 34259
subst 34258 10619 5 8165 34260
mp 34256 34257 34261
mp 34242 34255 34262
= 34247 163
imp 34264 89
all 34265
imp 34266 89
imp 250 34267
imp 9490 34268
= 162 1178
imp 34270 89
all 34271
imp 34272 89
imp 123 34273
imp 9494 34274
all 34275
spec 9417 5 9418
spec 34276 51 34277
spec 34269 1 34278
mp 9382 34279 9429
mp 250 34280 4077
mp 34238 34263 34281
intro 34282
gen 34283
gen 34284
mp 477 34233 34285
intro 34286
+ 7674 1
= 34288 9967
imp 34289 89
all 34290
imp 34291 89
= 8436 18
imp 34293 89
all 34294
imp 34295 89
imp 34296 12900
all 34297
spec 181 5 4077
spec 34298 1 34299
spec 179 51 34300
= 184 9967
imp 34302 89
all 34303
imp 34304 89
= 34288 183
imp 34306 89
all 34307
imp 34308 89
+ 7679 1
= 34310 258
imp 34311 89
all 34312
imp 34313 89
= 34310 5
imp 34315 89
all 34316
imp 34317 89
imp 8976 34318
imp 34314 34319
+ 8424 1
= 34321 17
imp 34322 89
all 34323
imp 34324 89
= 34321 5
imp 34326 89
all 34327
imp 34328 89
imp 123 34329
imp 34325 34330
all 34331
spec 140 9967 4077
spec 34332 6 34333
spec 34320 6948 34334
= 9967 6
imp 11161 34318
spec 125 9967 4077
spec 34337 6 34338
subst 14379 6 4662 11174 14381
subst 11161 4662 6 34340 11159
mp 34336 34339 34341
mp 34309 34335 34342
= 7 9967
imp 34344 89
all 34345
imp 34346 89
spec 9197 6948 9202
mp 188 34348 4077
= 208 6948
spec 9960 6948 9961
subst 9968 6948 246 9966 9983
subst 9959 246 6948 34352 9992
mp 34350 34351 34353
mp 34347 34349 34354
mp 34305 34343 34355
mp 34292 34301 34356
intro 34357
gen 34358
gen 34359
mp 470 34287 34360
intro 34361
= 1180 529
imp 34363 89
all 34364
imp 34365 89
* 127 64
= 34367 69
spec 34364 64 4077
* 142 9260
= 34370 1
* 302 5
* 1178 17
= 34373 9262
refl 34372
law 34375
subst 34374 302 17 4077 34376
= 1 34373
spec 8331 5 8337
subst 34378 34372 34367 34379 34376
subst 34371 34372 69 34377 34380
mp 34368 34369 34381
intro 34382
mp 34366 4077 34383
intro 34384
gen 34385
mp 458 4077 34386
intro 34387
dne 34388
intro 34389
gen 34390
gen 34391
gen 34392
mp 467 34362 34393
intro 34394
+ 3556 1
= 34396 69
imp 34397 89
all 34398
imp 34399 89
= 34396 5
imp 34401 89
all 34402
imp 34403 89
imp 34404 250
imp 3560 34405
spec 9278 3556 9279
spec 34406 59 34407
= 51 3556
imp 8744 250
spec 125 51 4077
spec 34410 3556 34411
mp 34409 34412 10790
mp 3560 34408 34413
= 34396 163
imp 34415 89
all 34416
imp 34417 89
imp 250 34418
imp 301 34419
= 29879 1178
imp 34421 89
all 34422
imp 34423 89
imp 123 34424
imp 540 34425
all 34426
spec 29894 5 29895
spec 34427 51 34428
spec 34420 1 34429
mp 326 34430 4077
mp 250 34431 4077
mp 34400 34414 34432
intro 34433
intro 34434
gen 34435
gen 34436
mp 455 34395 34437
intro 34438
= 0 355
imp 34440 89
all 34441
imp 34442 89
imp 34443 89
imp 353 34444
imp 34445 89
= 0 405
imp 34447 89
all 34448
imp 34449 89
imp 34450 89
imp 403 34451
imp 34452 89
imp 2670 34453
imp 2670 89
= 0 419
imp 34456 89
all 34457
imp 34458 89
imp 34459 89
imp 418 34460
imp 34461 89
imp 34455 34462
imp 34463 89
imp 34454 34464
imp 34465 89
imp 28398 34466
imp 366 34467
all 34468
all 34469
imp 34446 89
imp 34470 34471
imp 34472 89
imp 34473 89
imp 34446 34474
imp 34475 89
imp 34476 89
all 34477
imp 34478 89
spec 444 0 4077
* 51 0
s 34481
= 246 34482
imp 34483 89
all 34484
imp 34485 89
* 1 34482
+ 34487 0
= 0 34488
imp 34489 89
all 34490
imp 34491 89
imp 34492 89
imp 34486 34493
imp 34494 89
* 183 0
s 34496
= 7 34497
imp 34498 89
all 34499
imp 34500 89
* 1 34497
+ 34502 5
= 0 34503
imp 34504 89
all 34505
imp 34506 89
imp 34507 89
imp 34501 34508
imp 34509 89
* 397 0
s 34511
= 396 34512
imp 34513 89
all 34514
imp 34515 89
* 1 34512
+ 34517 6
= 0 34518
imp 34519 89
all 34520
imp 34521 89
imp 34522 89
imp 34516 34523
imp 34524 89
imp 951 34525
= 7 34512
imp 34527 89
all 34528
imp 34529 89
+ 34517 5
= 0 34531
imp 34532 89
all 34533
imp 34534 89
imp 34535 89
imp 34530 34536
imp 34537 89
imp 952 34538
imp 34539 89
imp 34526 34540
imp 34541 89
imp 34510 34542
imp 366 34543
all 34544
all 34545
imp 34495 89
imp 34546 34547
imp 34548 89
imp 34549 89
imp 34495 34550
imp 34551 89
spec 34477 0 4077
= 4616 34482
spec 34484 0 4077
= 1 34482
= 34482 208
mul0 51
law 34558
refl 34482
law 34560
subst 34557 34481 0 34559 34561
subst 34556 34482 51 34562 34561
subst 10786 51 34482 34563 4620
mp 34554 34555 34564
intro 34565
mp 34486 4077 34566
* 0 34482
+ 34568 0
= 0 34569
spec 34490 0 4077
= 1 34569
= 34569 1
= 34569 4640
= 34568 1
* 0 51
spec 49 51 4077
= 34568 48
refl 34568
law 34579
subst 34578 34482 51 34562 34580
subst 34575 34576 0 34577 34581
refl 34569
law 34583
subst 34574 34568 0 34582 34584
subst 34573 10771 0 10773 34585
subst 34572 34569 0 34586 34584
mp 34570 34571 34587
intro 34588
mp 34492 34567 34589
intro 34590
mp 34495 4077 34591
mp 34546 4077 26970
mp 34495 34593 34591
intro 34594
mp 34549 34592 34595
intro 34596
mp 34552 34553 34597
intro 34598
mp 34479 34480 34599
intro 34600
gen 34601
mp 447 34439 34602
intro 34603
imp 314 89
all 34605
imp 34606 89
imp 21313 89
all 34608
imp 34609 89
spec 34608 1 4077
imp 2261 21313
imp 2302 21339
all 34613
imp 21431 21365
all 34615
all 34616
spec 318 127 4077
spec 34617 17 34618
spec 34614 5 34619
spec 34612 1 34620
mp 285 34621 4077
mp 314 34611 34622
intro 34623
mp 34610 4077 34624
intro 34625
gen 34626
mp 287 4077 34627
intro 34628
dne 34629
mp 34607 4077 34630
intro 34631
gen 34632
mp 290 21784 34633
intro 34634
dne 34635
mp 345 4077 34636
intro 34637
= 5 5
imp 206 34639
+ 59 17
= 34641 17
imp 34642 89
all 34643
imp 34644 89
imp 34645 89
imp 201 34646
imp 34647 89
imp 250 34648
imp 34649 89
imp 34640 34650
imp 34651 89
spec 343 5 4077
intro 6994
mp 34640 4077 34654
mp 34649 34655 21844
intro 34656
mp 34652 34653 34657
intro 34658
mp 345 4077 34659
intro 34660
mp 207 34638 34661
intro 34662
dne 34663
gen 34664
gen 34665
mp 347 34604 34666
intro 34667
mp 297 4077 21877
mp 280 4077 21871
spec 305 5 4077
mp 284 4077 21446
intro 34672
dne 34673
mp 282 34671 34674
intro 34675
mp 307 34670 34676
intro 34677
intro 34678
mp 311 34669 34679
intro 34680
intro 34681
gen 34682
gen 34683
gen 34684
gen 34685
mp 319 34668 34686
intro 34687
imp 4020 89
all 34689
imp 34690 89
imp 21267 89
all 34692
imp 34693 89
= 7 183
imp 34695 89
all 34696
imp 34697 89
+ 21594 5
= 34699 142
imp 34700 89
all 34701
imp 34702 89
imp 34703 89
imp 34698 34704
imp 34705 89
imp 34706 89
all 34707
spec 275 1 4077
spec 274 17 34709
+ 4501 1
= 34711 545
imp 34712 89
imp 20975 34713
imp 34714 89
imp 34715 89
all 34716
imp 34717 89
imp 34718 89
all 34719
imp 34720 89
+ 732 1
= 34722 382
imp 34723 89
imp 31880 34724
imp 34725 89
imp 34726 89
all 34727
imp 34728 89
imp 34729 89
all 34730
imp 34731 89
spec 34730 1 4077
imp 750 34701
imp 34734 89
spec 34716 5 4077
mp 34700 29352 4077
intro 34737
mp 34735 34736 34738
intro 34739
mp 34718 34733 34740
intro 34741
mp 34732 4077 34742
intro 34743
gen 34744
mp 34702 4077 34745
intro 34746
dne 34747
intro 34748
mp 34703 4077 4077
intro 34750
intro 34751
mp 34705 4077 34752
intro 34753
dne 34754
mp 34703 34749 34755
intro 34756
mp 34698 4077 4077
intro 34758
intro 34759
mp 34705 4077 34760
intro 34761
dne 34762
mp 34698 34757 34763
intro 34764
mp 34706 34765 4077
mp 34721 4077 34766
intro 34767
gen 34768
mp 34708 34710 34769
intro 34770
dne 34771
subst 34694 208 5 33304 34772
mp 34691 4077 34773
intro 34774
gen 34775
mp 211 33288 34776
intro 34777
dne 34778
intro 34779
gen 34780
gen 34781
mp 294 34688 34782
intro 34783
= 264 183
imp 34785 89
all 34786
imp 34787 89
imp 34788 89
imp 262 34789
imp 34790 89
imp 34791 89
all 34792
imp 34793 89
imp 274 34794
all 34795
= 34699 0
imp 34797 89
all 34798
imp 34799 89
imp 34800 89
imp 34698 34801
imp 34802 89
imp 34803 89
all 34804
imp 34805 89
ind 274
+ 58 0
= 34808 0
imp 34809 89
all 34810
imp 34811 89
imp 34812 89
imp 256 34813
imp 34814 89
spec 34804 0 4077
* 208 0
+ 34817 0
= 34818 0
spec 34810 0 4077
* 6 0
+ 34821 0
= 34822 1
mul0 208
law 34824
add0 34817
law 34826
subst 34823 34817 0 34825 34827
mp 34819 34820 34828
intro 34829
mp 34812 34070 34830
intro 34831
mp 34815 34816 34832
intro 34833
mp 34806 34807 34834
+ 735 5
= 34836 258
imp 34837 89
all 34838
imp 34839 89
imp 34840 89
imp 20975 34841
imp 34842 89
imp 34843 89
all 34844
imp 34845 89
mp 268 4077 4077
intro 34847
intro 34848
mp 270 4077 34849
intro 34850
dne 34851
+ 29190 5
= 34853 725
imp 34854 89
all 34855
imp 34856 89
imp 34857 89
imp 31880 34858
imp 34859 89
imp 34860 89
all 34861
imp 34862 89
= 6 258
imp 34864 89
= 10429 725
imp 34866 89
all 34867
imp 34868 89
+ 735 183
= 34870 258
imp 34871 89
all 34872
imp 34873 89
imp 34874 89
imp 34869 34875
imp 34876 89
spec 34861 6 4077
imp 11156 89
imp 34879 10524
imp 8976 34880
spec 225 6 4077
spec 34881 258 34882
mp 28374 34883 4077
mp 34865 34884 4077
mp 34869 4077 34885
+ 263 6
= 34887 183
spec 34872 1 4077
+ 732 183
= 34890 1
s 264
s 29181
= 34893 208
refl 34892
law 34895
subst 34894 264 17 4077 34896
addS 263 5
law 34898
subst 34891 34892 183 34897 34899
mp 34888 34889 34900
intro 34901
mp 34874 34886 34902
intro 34903
mp 34877 34878 34904
intro 34905
mp 34863 4077 34906
intro 34907
+ 735 0
= 34909 258
imp 34910 89
all 34911
imp 34912 89
imp 34913 89
imp 11720 34914
imp 34915 89
spec 34861 0 4077
spec 256 127 4077
mp 11720 4077 34918
* 258 208
+ 34920 0
= 34921 183
spec 34911 208 4077
+ 29598 0
= 34924 1
+ 263 258
= 29445 1
+ 64 1
+ 64 183
= 34928 34929
= 1 725
subst 14379 6 258 4077 14381
refl 258
law 34933
subst 34931 258 6 34932 34934
+ 58 6
refl 34936
law 34937
subst 34930 6 258 34935 34938
subst 34927 34887 183 34900 34939
mulS 258 1
law 34941
add0 34920
law 34943
subst 34925 34920 34926 34942 34944
subst 34925 34926 183 34940 34945
mp 34922 34923 34946
intro 34947
mp 34913 34919 34948
intro 34949
mp 34916 34917 34950
intro 34951
mp 34863 4077 34952
intro 34953
mp 34865 34908 34954
intro 34955
dne 34956
mp 34863 4077 34957
intro 34958
gen 34959
mp 267 34852 34960
intro 34961
dne 34962
intro 34963
mp 270 4077 29336
intro 34965
dne 34966
mp 262 34964 34967
mp 34846 4077 34968
intro 34969
gen 34970
mp 273 4077 34971
intro 34972
dne 34973
intro 34974
gen 34975
mp 34796 34835 34976
gen 34977
mp 276 34784 34978
intro 34979
gen 21867
mp 257 34980 34981
intro 34982
spec 213 1 4077
mp 207 34984 21842
intro 34985
gen 34986
mp 252 34983 34987
intro 34988
= 236 235
= 235 20670
imp 34991 21011
imp 9386 34992
= 20670 236
imp 34994 2303
imp 12900 34995
all 34996
spec 241 5 4077
spec 34997 17 34998
spec 34993 1 34999
mp 556 35000 9427
= 1 16759
refl 235
law 35003
subst 35002 235 236 4077 35004
mp 34990 35001 35005
subst 321 5 17 35006 6994
mp 37 4077 35007
intro 35008
= 20670 235
imp 35010 4889
imp 147 35011
* 142 208
= 35013 236
imp 35014 12189
imp 13514 35015
all 35016
spec 241 17 4077
spec 35017 5 35018
spec 35012 1 35019
mp 132 35020 4077
mp 237 35021 4077
mp 37 4077 35022
intro 35023
mp 9422 35009 35024
intro 35025
dne 35026
intro 35027
gen 35028
gen 35029
gen 35030
mp 245 34989 35031
intro 35032
= 10670 0
= 142 143
= 1 10305
refl 7684
law 35037
subst 35036 7684 127 10309 35038
subst 35035 0 1 13072 35039
subst 5465 128 17 4077 35040
intro 35041
= 34928 0
= 16857 0
imp 35044 206
spec 233 64 4077
spec 35045 1 35046
+ 9260 5
= 35048 1
= 1 34109
mulS 1 5
law 35051
refl 10670
law 35053
subst 35050 10670 34928 35052 35054
subst 35049 10670 0 4077 35055
mp 35043 35047 35056
mp 206 35042 35057
intro 35058
+ 16759 10670
+ 16759 0
= 35060 35061
+ 1 34109
= 35063 4640
= 34109 0
imp 35064 35065
+ 1 34114
= 35067 13
= 34114 5
imp 35068 35069
all 35070
spec 46 10670 4077
spec 35071 0 35072
spec 35066 16759 35073
+ 7621 34109
= 35075 1
* 128 6
* 8435 183
= 35078 1
* 17 6
* 127 183
= 35081 1
+ 7621 0
= 1 35083
add0 16759
law 35085
refl 35061
law 35087
subst 35084 35061 16759 35086 35088
= 1 7621
refl 16759
law 35091
subst 35090 16759 35080 4077 35092
subst 35082 16759 35061 35089 35093
= 35078 11178
refl 35077
law 35096
subst 35095 128 17 4077 35097
subst 35079 35080 35061 35094 35098
+ 10126 127
+ 64 35100
+ 1 35101
= 1 35078
* 7675 4662
* 12748 7628
= 35105 1
+ 16776 35100
+ 16778 1
= 35108 16858
spec 22 64 16205
spec 35109 35100 35110
* 127 4662
+ 16801 35112
+ 16803 7629
= 35114 1
+ 16776 35112
+ 16778 7629
= 35117 35108
= 7629 1
spec 10300 10126 10301
+ 13849 163
= 7640 1
+ 127 163
= 7644 143
refl 35123
law 35125
subst 35124 163 10126 10137 35126
= 7640 10284
spec 53 127 4077
refl 35121
law 35130
subst 35128 13849 127 35129 35131
subst 35122 35123 15247 35127 35132
* 142 246
+ 7639 1180
= 35134 35135
spec 32913 51 32914
spec 35136 5 35137
subst 35119 35121 15247 35133 35138
subst 35119 15247 35100 35120 35139
refl 35116
law 35141
subst 35118 35112 35100 35140 35142
+ 1 7629
= 35114 35144
refl 35113
law 35146
subst 35145 16801 16776 16817 35147
subst 35115 35116 35107 35143 35148
* 12748 1
+ 59 1180
= 35150 35151
spec 79 127 30397
spec 35152 4662 35153
subst 35106 35113 35107 35149 35154
subst 35106 35107 35102 35111 35155
* 7675 6
* 12748 183
= 35158 35150
refl 35157
law 35160
subst 35159 6 4662 11174 35161
subst 35095 128 7675 16167 35097
subst 35079 35157 35104 35162 35163
subst 35079 35104 35102 35156 35164
subst 35103 35077 35102 35165 35097
+ 35100 16776
+ 7624 16778
= 35168 1
+ 64 127
+ 1 35170
+ 10126 35171
+ 9260 142
+ 5 35173
+ 1346 35174
= 35175 1
+ 10126 35170
+ 1 35177
+ 1346 35173
+ 5 35179
= 35180 8
+ 1346 16857
+ 9260 10131
= 35182 35183
spec 17804 64 17805
spec 35184 127 35185
refl 35178
law 35187
subst 35181 35177 35101 35186 35188
spec 17804 1 17805
spec 32144 35170 35190
subst 35176 35178 35102 35189 35191
+ 127 16776
+ 10126 35193
+ 142 16778
+ 1346 35195
= 35196 10131
= 35195 1
+ 127 64
+ 1 35199
+ 142 9260
+ 5 35201
= 35202 8
spec 10300 64 10301
refl 35200
law 35205
subst 35203 35199 35170 35204 35206
spec 8419 64 30698
subst 35198 35200 35171 35207 35208
refl 35194
law 35210
subst 35197 35193 35171 35209 35211
+ 7624 1
+ 1346 143
= 35213 35214
+ 1109 5
+ 35216 1
= 35217 17800
all 35218
spec 23 10126 4077
spec 35219 127 35220
spec 35215 16776 35221
subst 35169 35194 35172 35212 35222
subst 35169 35172 35102 35192 35223
+ 35100 10670
+ 7624 34109
= 35226 35213
= 34109 1
= 34109 59
subst 35229 6 4662 11174 35054
subst 35228 16801 16776 16817 35230
refl 35225
law 35232
subst 35227 10670 16776 35231 35233
= 35075 35063
= 7621 1
= 7621 1180
subst 35237 6 4662 11174 35092
subst 35236 35112 35100 35140 35238
refl 35060
law 35240
subst 35235 16759 35100 35239 35241
subst 35076 35225 35167 35234 35242
subst 35076 35167 35102 35224 35243
subst 35076 35102 35077 35166 35244
subst 35076 35077 35061 35099 35245
mp 35062 35074 35246
mp 35034 35059 35247
mp 4889 4077 35248
intro 35249
gen 35250
mp 131 4077 35251
intro 35252
dne 35253
intro 35254
intro 35255
gen 35256
gen 35257
gen 35258
mp 242 35033 35259
intro 35260
= 19844 0
= 208 0
imp 35262 35263
imp 232 35264
all 35265
= 4640 0
imp 35267 12050
ind 232
mp 35268 35269 12098
= 9 0
nz 8
law 35272
addS 5 1
law 35274
subst 19846 19844 9 35275 19850
subst 19843 19844 0 4077 35276
mp 35271 35273 35277
intro 35278
dne 35279
intro 35280
intro 35281
gen 35282
mp 35266 35270 35283
gen 35284
mp 234 35261 35285
intro 35286
spec 9200 1 9201
spec 9952 5 35288
spec 26477 1 26478
mp 123 35290 4077
mp 202 35291 4077
mp 201 35289 35292
mp 219 35293 4077
mp 9867 9868 35294
intro 35295
dne 35296
intro 35297
intro 35298
gen 35299
gen 35300
mp 230 35287 35301
intro 35302
mp 207 34984 4077
spec 3631 1 4077
+ 725 5
= 35306 1
= 1 148
refl 150
law 35309
subst 35308 150 17 4077 35310
subst 296 17 150 35311 4266
= 35306 143
+ 7630 1
+ 8412 5
= 35315 1
+ 8412 1
= 35317 16172
spec 8825 127 8826
spec 35318 1 35319
subst 35316 8415 16159 16170 35320
= 35306 13
refl 829
law 35323
subst 35322 258 7630 10319 35324
subst 35307 35314 16159 35321 35325
subst 35307 16159 16156 16187 35326
subst 35313 208 5 33304 35327
subst 35307 150 17 35312 35328
mp 9107 35305 35329
intro 35330
mp 3633 4077 35331
intro 35332
gen 35333
mp 211 35304 35334
intro 35335
dne 35336
mp 9110 4077 35337
intro 35338
= 127 128
subst 35340 0 1 13072 8197
subst 4939 25 5 4077 35341
mp 37 4077 35342
intro 35343
dne 35344
mp 9110 4077 35345
intro 35346
mp 207 35339 35347
intro 35348
dne 35349
mp 9110 4077 35350
intro 35351
gen 35352
mp 122 4077 35353
intro 35354
dne 35355
intro 35356
intro 35357
gen 35358
gen 35359
mp 226 35303 35360
intro 35361
= 8 183
imp 35363 89
all 35364
imp 35365 89
imp 3564 35366
all 35367
imp 221 35368
all 35369
imp 112 89
imp 35371 2167
all 35372
ind 221
mp 112 4077 4752
intro 35375
dne 35376
intro 35377
gen 35378
mp 35373 35374 35379
spec 189 17 18342
spec 9424 1 4077
imp 799 21556
spec 190 17 4077
spec 35383 1 35384
mp 136 35385 4077
subst 9069 208 5 33304 35386
mp 9110 4077 35387
intro 35388
mp 489 35382 35389
mp 481 35381 35390
subst 34097 208 5 33304 35391
mp 20897 4077 35392
intro 35393
gen 35394
mp 211 35304 35395
intro 35396
dne 35397
mp 35366 4077 35398
intro 35399
spec 112 6 4077
subst 10529 0 1 13072 35401
mp 35366 4077 35402
intro 35403
mp 207 35400 35404
intro 35405
dne 35406
intro 35407
gen 35408
intro 35409
gen 35410
mp 35370 35380 35411
mp 222 35362 35412
intro 35413
imp 35263 89
= 6 208
imp 35416 89
all 35417
imp 35418 89
imp 35415 35419
imp 213 35420
all 35421
imp 12050 89
= 0 208
imp 35424 89
all 35425
imp 35426 89
imp 35423 35427
ind 213
mp 12050 4077 4821
intro 35430
dne 35431
intro 35432
mp 35428 35429 35433
= 208 208
spec 35417 1 4077
refl 208
law 35437
mp 35435 35436 35438
intro 35439
intro 35440
intro 35441
gen 35442
mp 35422 35434 35443
mp 214 35414 35444
intro 35445
mp 201 35289 4077
spec 125 1 4077
spec 124 5 35448
mp 2133 35449 12670
mp 219 35447 35450
mp 9867 9868 35451
intro 35452
intro 35453
gen 35454
gen 35455
mp 205 35446 35456
intro 35457
nz 1
law 35459
= 19844 9971
= 16910 4640
imp 35462 18252
+ 1 183
= 35464 13
= 183 5
imp 35465 35466
all 35467
spec 46 208 4077
spec 35468 0 35469
spec 35463 5 35470
subst 32622 5 9971 13166 4077
subst 19847 16846 7 32632 19852
subst 19847 7 9971 35472 35473
mp 35461 35471 35474
mp 35263 35460 35475
mp 89 4077 35476
intro 35477
gen 35478
mp 194 4077 35479
intro 35480
dne 35481
intro 35482
gen 35483
mp 197 35458 35484
intro 35485
spec 9193 1 4077
+ 258 5
= 35488 208
subst 321 5 25 13052 6994
= 35488 1
+ 51 42
s 25
s 150
= 1 35494
= 35494 1
+ 42 51
+ 3347 51
= 35498 1
+ 1 7628
spec 16193 17 16195
+ 1 7674
+ 5 7679
= 35503 8
refl 35502
law 35505
subst 35504 7674 7628 7678 35506
= 12844 11104
spec 22 17 16205
spec 35508 51 35509
subst 35499 35502 35500 35507 35510
subst 35499 35500 35492 35501 35511
s 42
= 1 35498
+ 42 0
s 35515
+ 3347 0
s 35517
= 35518 208
add0 42
law 35520
refl 35516
law 35522
subst 35519 35515 42 35521 35523
addS 42 0
law 35525
subst 35499 35516 35513 35524 35526
refl 35497
law 35528
subst 35514 35497 35513 35527 35529
= 35494 208
refl 35493
law 35532
subst 35531 25 42 12777 35533
subst 35496 35513 35497 35530 35534
subst 35496 35497 35492 35512 35535
subst 35495 35493 35492 35536 35533
+ 7630 5
= 35538 1
+ 51 150
= 35540 246
refl 11101
law 35542
subst 35541 25 42 12777 35543
= 35314 8415
spec 8825 17 8826
spec 35545 1 35546
subst 35539 11101 35492 35544 35547
= 35488 13
refl 184
law 35550
subst 35549 183 7628 7698 35551
subst 35491 11113 35492 35548 35552
subst 35491 35492 35493 35537 35553
subst 35489 25 5 35490 35554
mp 185 35487 35555
intro 35556
mp 9195 4077 35557
intro 35558
gen 35559
mp 122 4077 35560
intro 35561
dne 35562
intro 35563
gen 35564
gen 35565
mp 191 35486 35566
intro 35567
spec 145 1 4077
+ 128 5
= 35570 18
= 8436 128
= 8435 127
imp 35572 35573
= 12966 8
= 12965 5
imp 35575 35576
all 35577
spec 40 128 4077
spec 35578 17 35579
spec 35574 5 35580
+ 8435 17
= 35582 1
+ 1 3347
+ 148 5
= 1 35585
= 35585 1
+ 3300 5
= 35588 1
+ 5 7675
spec 32 127 16793
+ 17 8435
= 35592 25
refl 11104
law 35594
subst 35593 128 7675 16167 35595
+ 17 143
= 12853 35597
spec 11207 127 11208
spec 35598 1 35599
subst 35589 11104 35590 35596 35600
subst 35589 35590 35584 35591 35601
= 35585 13
refl 174
law 35604
subst 35603 150 3347 25800 35605
subst 35587 12844 35584 35602 35606
subst 35586 174 35584 35607 35605
+ 7675 5
+ 12748 17
= 35610 1
+ 1 150
+ 5 148
= 35613 8
refl 35612
law 35615
subst 35614 150 3347 25800 35616
spec 16204 5 16206
subst 35611 35612 35584 35617 35618
= 35582 42
refl 35570
law 35621
subst 35620 128 7675 16167 35622
subst 35583 35609 35584 35619 35623
subst 35583 35584 174 35608 35624
subst 35583 174 18 4077 35625
mp 35571 35581 35626
mp 129 35569 35627
intro 35628
mp 147 4077 35629
intro 35630
gen 35631
mp 177 4077 35632
intro 35633
dne 35634
intro 35635
gen 35636
gen 35637
gen 35638
mp 182 35568 35639
intro 35640
= 4910 161
imp 35642 89
all 35643
imp 35644 89
= 10226 1382
imp 35646 89
all 35647
imp 35648 89
+ 10126 1180
+ 1382 35650
= 35651 161
spec 35647 35650 4077
+ 1346 64
+ 3815 35654
= 35655 1320
= 1 12974
refl 644
law 35658
subst 35657 644 142 4077 35659
subst 4127 142 644 35660 14384
* 12974 5
+ 1346 35662
+ 3815 35663
* 12974 1
= 35664 35665
= 1 8435
subst 35667 128 17 4077 16030
subst 296 17 128 35668 4266
= 35664 1
+ 10126 1109
+ 5273 35671
+ 64 35672
* 644 128
* 12974 8435
= 1 35675
= 35675 1
* 12755 7675
+ 17 382
* 35679 12748
= 35680 1
+ 64 10126
+ 5273 1109
+ 35682 35683
+ 9260 1346
+ 1202 15283
+ 35685 35686
= 35687 1
+ 10126 35683
+ 64 35689
+ 1346 35686
+ 9260 35691
= 35692 16857
+ 1346 13270
+ 1202 10131
= 35694 35695
spec 17804 5273 17805
spec 35696 1109 35697
refl 35690
law 35699
subst 35693 35689 35672 35698 35700
+ 35685 1
= 35702 35183
spec 16898 10126 16899
spec 35703 35683 35704
subst 35688 35690 35673 35701 35705
* 5 7675
* 545 7675
+ 35707 35708
* 17 12748
* 382 12748
+ 35710 35711
= 35712 1
+ 35682 35708
+ 35685 35711
= 35715 35702
= 35711 1
+ 1147 1382
+ 1362 3815
= 35719 1
+ 5273 1382
+ 1202 3815
= 35722 13270
spec 13292 127 13293
refl 35721
law 35725
subst 35723 1382 1109 35724 35726
+ 1 3815
= 35719 35728
refl 35718
law 35730
subst 35729 1147 5273 13294 35731
subst 35720 35721 35683 35727 35732
spec 22776 1 22777
spec 7665 127 35734
subst 35717 35718 35683 35733 35735
refl 35714
law 35737
subst 35716 35708 35683 35736 35738
+ 1 35711
= 35712 35740
= 35710 1
+ 59 10126
+ 69 1346
= 35744 10132
refl 35743
law 35746
subst 35745 59 64 9265 35747
spec 30341 1 30342
spec 72 127 35749
subst 35742 35743 35682 35748 35750
refl 35709
law 35752
subst 35741 35707 35682 35751 35753
subst 35713 35714 35684 35739 35754
* 35679 1
+ 70 1364
= 35756 35757
* 150 1
+ 302 59
= 35759 35760
all 35761
spec 80 5 4077
spec 35762 545 35763
spec 35758 7675 35764
subst 35681 35709 35684 35755 35765
subst 35681 35684 35673 35706 35766
* 12755 128
* 35679 8435
= 35769 35756
refl 35768
law 35771
subst 35770 128 7675 16167 35772
* 1 8435
= 35675 35774
spec 6930 5 6931
refl 35674
law 35777
subst 35775 644 12755 35776 35778
subst 35677 35768 35678 35773 35779
subst 35677 35678 35673 35767 35780
subst 35676 35674 35673 35781 35778
+ 5273 10126
+ 64 35783
+ 1109 35784
+ 1202 1346
+ 9260 35786
+ 15283 35787
= 35788 1
+ 1109 35783
+ 64 35790
+ 15283 35786
+ 9260 35792
= 35793 16857
= 35792 1
+ 1109 10126
+ 5273 35796
+ 15283 1346
+ 1202 35798
= 35799 13270
+ 15283 1
+ 1 15283
= 35801 35802
spec 15 1109 4077
spec 35803 10126 35804
refl 35797
law 35806
subst 35800 35796 35671 35805 35807
+ 15283 13270
+ 1202 35801
= 35809 35810
+ 3034 8
+ 3034 1
+ 5 35813
= 35812 35814
all 35815
spec 34 1109 4077
spec 35816 5273 35817
spec 35811 10126 35818
subst 35795 35797 35672 35808 35819
refl 35791
law 35821
subst 35794 35790 35672 35820 35822
+ 15283 16857
+ 9260 35801
= 35824 35825
spec 35816 64 35817
spec 35826 35783 35827
subst 35789 35791 35673 35823 35828
* 644 1
+ 10126 35830
+ 1109 35831
+ 15283 35663
= 35833 35801
= 35663 1
+ 64 5273
+ 10126 35836
+ 9260 1202
+ 1346 35838
= 35839 1
+ 10126 5273
+ 64 35841
+ 1346 1202
+ 9260 35843
= 35844 16857
spec 10133 5273 10134
refl 35842
law 35847
subst 35845 35841 35783 35846 35848
spec 35184 5273 35185
subst 35840 35842 35784 35849 35850
= 35663 10131
= 35662 1
* 12755 1
* 35679 5
= 35855 1
+ 59 1147
+ 69 1362
= 35858 1
+ 64 1147
+ 9260 1362
= 35861 16857
refl 35860
law 35863
subst 35862 1147 5273 13294 35864
= 35858 22747
refl 35857
law 35867
subst 35866 59 64 9265 35868
subst 35859 35860 35836 35865 35869
spec 35758 1 35764
subst 35856 35857 35836 35870 35871
= 35662 64
refl 35830
law 35874
subst 35873 644 12755 35776 35875
subst 35853 35854 35836 35872 35876
refl 35831
law 35878
subst 35852 35830 35836 35877 35879
subst 35835 35837 35784 35851 35880
refl 35832
law 35882
subst 35834 35831 35784 35881 35883
+ 1 35663
= 35664 35885
+ 1382 35831
refl 35887
law 35888
subst 35886 1382 1109 35724 35889
subst 35670 35832 35785 35884 35890
subst 35670 35785 35673 35829 35891
subst 35670 35673 35674 35782 35892
subst 35666 128 17 35669 35893
subst 35656 644 142 35661 35894
mp 35652 35653 35895
intro 35896
mp 35649 4077 35897
intro 35898
gen 35899
mp 131 4077 35900
intro 35901
dne 35902
mp 35645 4077 35903
intro 35904
gen 35905
mp 146 4077 35906
intro 35907
dne 35908
intro 35909
intro 35910
gen 35911
gen 35912
gen 35913
gen 35914
mp 173 35641 35915
intro 35916
+ 2996 1
= 35918 148
imp 35919 89
all 35920
imp 35921 89
+ 2999 1
= 35923 2996
imp 35924 89
all 35925
imp 35926 89
+ 2996 8
= 35928 148
spec 35925 8 4077
+ 2999 18
= 35931 7675
= 35931 12975
= 35931 1
+ 5 8409
+ 1 35935
+ 644 128
+ 12974 8435
= 1 35938
= 35938 1
+ 12755 7675
+ 35679 12748
= 35942 1
+ 1 8409
+ 5 35944
spec 32 8409 16793
+ 545 7675
+ 5 35947
+ 382 12748
+ 17 35949
= 35950 25
= 35949 1
+ 1 2996
+ 5 2999
= 35954 8
spec 6930 127 6931
refl 35953
law 35957
subst 35955 2996 8409 35956 35958
spec 6920 1 6921
spec 8396 127 35960
subst 35952 35953 35944 35959 35961
refl 35948
law 35963
subst 35951 35947 35944 35962 35964
+ 35679 1
+ 17 6914
= 35966 35967
spec 11207 545 11208
spec 35968 7675 35969
subst 35943 35948 35945 35965 35970
subst 35943 35945 35936 35946 35971
+ 12755 128
+ 35679 8435
= 35974 35966
refl 35973
law 35976
subst 35975 128 7675 16167 35977
+ 1 8435
= 35938 35979
refl 35937
law 35981
subst 35980 644 12755 35776 35982
subst 35940 35973 35941 35978 35983
subst 35940 35941 35936 35972 35984
subst 35939 35937 35936 35985 35982
+ 8409 13
+ 13236 12824
= 35988 1
+ 1 12755
+ 127 35990
+ 5 35679
+ 142 35992
= 35993 1
+ 127 12755
+ 1 35995
+ 142 35679
+ 5 35997
= 35998 8
+ 142 25
= 36000 35597
spec 16177 5 16178
spec 36001 545 36002
refl 35996
law 36004
subst 35999 35995 35935 36003 36005
spec 8419 12755 30698
subst 35994 35996 35936 36006 36007
+ 545 13
+ 127 36009
+ 382 12824
+ 142 36011
= 36012 143
= 36011 1
+ 1 644
+ 5 12974
= 36016 8
refl 36015
law 36018
subst 36017 644 12755 35776 36019
spec 8396 5 35960
subst 36014 36015 35990 36020 36021
refl 36010
law 36023
subst 36013 36009 35990 36022 36024
+ 13236 1
+ 142 6914
= 36026 36027
= 22535 16174
all 36029
spec 23 127 4077
spec 36030 545 36031
spec 36028 13 36032
subst 35989 36010 35991 36025 36033
subst 35989 35991 35936 36008 36034
+ 8409 8
+ 13236 18
= 36037 36026
refl 36036
law 36039
subst 36038 8 13 16883 36040
+ 1 18
= 35931 36042
refl 35928
law 36044
subst 36043 2996 8409 35956 36045
subst 35934 36036 35987 36041 36046
subst 35934 35987 35936 36035 36047
subst 35934 35936 35937 35986 36048
subst 35933 128 17 35669 36049
subst 35932 644 142 35661 36050
mp 35929 35930 36051
intro 36052
mp 35927 4077 36053
intro 36054
gen 36055
mp 131 4077 36056
intro 36057
dne 36058
mp 35922 4077 36059
intro 36060
gen 36061
mp 146 4077 36062
intro 36063
dne 36064
intro 36065
intro 36066
gen 36067
gen 36068
gen 36069
gen 36070
mp 160 35917 36071
intro 36072
= 8417 17
spec 9405 8 4077
+ 545 18
= 36076 1
= 36076 13
= 1 12965
subst 36079 8435 127 4077 28027
subst 3080 127 8435 36080 16763
+ 1 12748
+ 12965 5
= 1 36083
= 36083 1
+ 12865 5
= 36086 1
+ 5 10299
spec 32 142 16793
+ 17 644
= 36090 25
spec 7636 1 7637
refl 8418
law 36093
subst 36091 143 10299 36092 36094
+ 17 7634
= 12866 36096
spec 11207 142 11208
spec 36097 1 36098
subst 36087 8418 36088 36095 36099
subst 36087 36088 36082 36089 36100
= 36083 13
spec 7636 5 7637
refl 8436
law 36104
subst 36102 8435 12748 36103 36105
subst 36085 16203 36082 36101 36106
subst 36084 8436 36082 36107 36105
+ 142 13
+ 545 12824
= 36110 1
+ 5 12965
= 36112 8
refl 35979
law 36114
subst 36113 8435 12748 36103 36115
spec 8397 1 8398
spec 16176 5 36117
subst 36111 35979 36082 36116 36118
= 36076 7634
refl 8417
law 36121
subst 36120 8 13 16883 36122
subst 36077 36109 36082 36119 36123
subst 36077 36082 8436 36108 36124
subst 36078 8435 127 36081 36125
subst 36077 128 17 35669 36126
mp 36074 36075 36127
intro 36128
mp 9407 4077 36129
intro 36130
gen 36131
mp 131 4077 36132
intro 36133
dne 36134
mp 12900 4077 36135
intro 36136
gen 36137
mp 131 4077 36138
intro 36139
dne 36140
intro 36141
intro 36142
gen 36143
gen 36144
gen 36145
mp 141 36073 36146
intro 36147
spec 121 0 4077
= 7682 1
subst 36150 5 1 4077 11164
mp 13605 36149 36151
intro 36152
intro 36153
gen 36154
gen 36155
mp 126 36148 36156
intro 36157
= 6948 208
spec 115 51 4077
subst 2131 208 246 9992 35438
subst 9969 246 208 36161 9966
mp 36159 36160 36162
intro 36163
gen 36164
mp 118 36158 36165
intro 36166
spec 110 1 4077
mp 3 36168 16639
intro 36169
gen 36170
mp 113 36167 36171
intro 36172
= 4640 1
spec 105 0 4077
mp 36174 36175 9975
intro 36176
gen 36177
mp 108 36173 36178
intro 36179
* 1 0
= 36181 0
spec 100 0 4077
mul0 1
law 36184
mp 36182 36183 36185
intro 36186
gen 36187
mp 103 36180 36188
intro 36189
spec 95 1 4077
mp 56 36191 7288
intro 36192
gen 36193
mp 98 36190 36194
intro 36195
spec 90 51 4077
mp 53 36197 10623
intro 36198
gen 36199
mp 93 36196 36200
intro 36201
* 69 208
* 17 236
= 36203 36204
imp 84 36205
all 36206
* 59 0
* 5 36181
= 36208 36209
ind 84
* 69 0
= 36212 1
= 7469 70
= 1 12101
refl 36181
law 36216
subst 36215 36181 0 36185 36217
subst 36214 0 36181 36218 16602
subst 4746 12101 36209 36219 16603
mul0 59
law 36221
subst 36213 0 36209 36220 36222
mp 36210 36211 36223
* 529 6
= 36225 1
+ 82 69
* 529 5
+ 36228 529
= 36229 1
+ 83 69
+ 33228 529
= 36232 1
+ 59 5
* 17 36234
+ 69 17
* 127 36236
= 36237 302
= 1 35080
mulS 5 1
law 36240
refl 236
law 36242
subst 36239 236 36234 36241 36243
refl 36235
law 36245
subst 36238 36234 236 36244 36246
= 1 36237
* 127 281
+ 33228 302
= 36249 36250
spec 24832 59 24833
spec 36251 5 36252
subst 36248 36235 36231 36253 36246
subst 36233 36235 36204 36247 36254
= 36229 32439
refl 36227
law 36257
subst 36256 82 83 4077 36258
subst 36230 36231 36204 36255 36259
mulS 69 1
law 36261
subst 36226 36227 36204 36260 36262
intro 36263
gen 36264
mp 36207 36224 36265
gen 36266
gen 36267
mp 87 36202 36268
intro 36269
* 2945 5
= 36271 1
* 1 18
* 5 2945
= 36274 1
+ 9262 64
+ 10126 9260
= 36277 1
+ 70 64
+ 163 9260
= 36280 4013
spec 66 1 4077
spec 65 5 36282
refl 36279
law 36284
subst 36281 64 59 36283 36285
= 36277 15323
spec 65 17 36282
refl 36276
law 36289
subst 36287 9262 70 36288 36290
subst 36278 36279 77 36286 36291
* 5 128
+ 10126 59
= 36293 36294
spec 73 17 10630
spec 36295 5 36296
subst 36275 36276 77 36292 36297
* 2945 1
* 1 2945
= 36299 36300
spec 66 18 4077
spec 36301 1 36302
subst 36272 36273 77 36298 36303
gen 36304
gen 36305
gen 36306
mp 81 36270 36307
intro 36308
* 17 19844
+ 69 235
= 36310 36311
imp 72 36312
all 36313
* 5 4640
+ 59 12101
= 36315 36316
ind 72
* 17 9971
= 36319 1
= 69 1
+ 59 0
+ 69 0
= 36323 281
refl 36322
law 36325
subst 36324 0 12101 16603 36326
= 1 36323
add0 59
law 36329
subst 36328 36322 59 36330 36326
subst 36321 36322 36316 36327 36331
= 36319 70
refl 36315
law 36334
subst 36333 4640 1 9975 36335
subst 36320 59 36316 36332 36336
mp 36317 36318 36337
* 127 19845
= 36339 1
* 17 9
* 127 19832
= 36342 1
+ 68 17
* 127 18
+ 36345 127
= 36346 1
+ 71 17
+ 529 163
+ 36349 127
= 36350 1
+ 70 17
+ 69 36352
+ 163 127
+ 529 36354
= 36355 2257
mulS 17 1
law 36357
subst 35002 235 36352 36358 35004
refl 36353
law 36360
subst 36356 36352 235 36359 36361
+ 36349 1
+ 529 4013
= 36363 36364
+ 4891 1
+ 2288 8
= 36366 36367
all 36368
spec 23 69 4077
spec 36369 70 36370
spec 36365 17 36371
subst 36351 36353 36311 36362 36372
= 36346 7675
refl 36344
law 36375
subst 36374 68 71 4077 36376
subst 36347 36348 36311 36373 36377
mulS 17 8
law 36379
subst 36343 36344 36311 36378 36380
= 36339 302
refl 36310
law 36383
subst 36382 19844 9 35275 36384
subst 36340 36341 36311 36381 36385
intro 36386
gen 36387
mp 36314 36338 36388
gen 36389
gen 36390
mp 75 36309 36391
intro 36392
= 236 15314
imp 65 36394
all 36395
= 36181 48
ind 65
= 12101 1
subst 36399 0 48 15210 36185
mp 36397 36398 36400
= 35080 1
= 36236 1
spec 62 1 4077
spec 61 5 36404
subst 15317 15314 15316 36405 15333
= 36236 42
refl 36234
law 36408
subst 36407 59 64 4077 36409
subst 36403 15316 15314 36406 36410
subst 36402 36234 15314 36411 36241
intro 36412
gen 36413
mp 36396 36401 36414
gen 36415
mp 67 36393 36416
intro 36417
* 6 208
+ 236 208
= 36419 36420
imp 61 36421
all 36422
+ 36181 0
= 34817 36424
ind 61
= 34821 1
= 1 12102
add0 36181
law 36429
refl 36424
law 36431
subst 36428 36424 36181 36430 36432
subst 4746 36181 36424 36433 36218
subst 36427 0 36424 36434 34825
mp 36425 36426 36435
* 183 6
= 36437 1
+ 21591 183
= 36439 1
+ 60 6
+ 69 5
+ 36442 183
= 36443 1
+ 60 5
s 36445
+ 36442 17
s 36447
= 36448 1
+ 36234 1
s 36450
+ 36236 5
s 36452
= 36453 1
+ 36234 208
+ 36236 6
= 36456 16910
refl 36455
law 36458
subst 36457 36234 236 36244 36459
= 1 36456
addS 36234 1
law 36462
subst 36461 36455 36451 36463 36459
subst 36454 36455 36420 36460 36464
= 36448 208
+ 36442 1
+ 281 5
= 36467 36468
+ 614 1
+ 2257 5
= 36470 36471
all 36472
spec 29 59 4077
spec 36473 1 36474
spec 36469 5 36475
refl 36446
law 36477
subst 36466 36445 36450 36476 36478
subst 36449 36451 36420 36465 36479
addS 60 5
law 36481
subst 36444 36446 36420 36480 36482
= 36439 35464
subst 36484 58 60 4077 34938
subst 36440 36441 36420 36483 36485
mulS 6 1
law 36487
subst 36438 34936 36420 36486 36488
intro 36489
gen 36490
mp 36423 36436 36491
gen 36492
mp 63 36418 36493
intro 36494
* 51 208
= 36496 208
imp 56 36497
all 36498
= 34481 0
ind 56
mp 36500 36501 34559
* 51 6
= 36503 1
+ 55 51
+ 348 51
= 36506 1
+ 55 0
s 36508
+ 348 0
s 36510
= 36511 1
subst 9985 55 1 4077 9987
= 36511 208
add0 55
law 36515
refl 36509
law 36517
subst 36514 36508 55 36516 36518
subst 36512 9954 208 36513 36519
addS 55 0
law 36521
subst 36507 36509 208 36520 36522
mulS 51 1
law 36524
subst 36504 36505 208 36523 36525
intro 36526
gen 36527
mp 36499 36502 36528
mp 57 36495 36529
intro 36530
= 10619 1
+ 36181 1
+ 12101 5
= 36534 1
= 36534 13
refl 36533
law 36537
subst 36536 36181 0 36185 36538
subst 36535 2 1 16639 36539
mulS 1 0
law 36541
subst 36532 36533 1 36540 36542
gen 36543
mp 54 36531 36544
intro 36545
* 0 208
= 36547 0
imp 49 36548
all 36549
= 3550 0
ind 49
mp 36551 36552 10776
* 0 6
= 36554 1
+ 48 0
+ 3363 0
= 36557 1
add0 48
law 36559
subst 36558 48 0 4077 36560
mulS 0 1
law 36562
subst 36555 36556 0 36561 36563
intro 36564
gen 36565
mp 36550 36553 36566
mp 50 36546 36567
intro 36568
= 128 25
imp 36570 4889
= 143 8
imp 36572 12189
all 36573
spec 40 17 4077
spec 36574 5 36575
spec 36571 1 36576
spec 14 5 9965
subst 14376 13 8 36578 4077
subst 13059 42 8 36579 12777
mp 36 36577 36580
intro 36581
gen 36582
gen 36583
gen 36584
mp 47 36569 36585
intro 36586
+ 17 208
= 36588 19844
imp 36589 37
imp 38 36590
all 36591
= 9971 4640
imp 36593 119
ind 38
subst 36150 4640 1 9975 4077
subst 2304 9971 1 36596 13166
intro 36597
mp 36594 36595 36598
= 35493 9
inj 25 8
law 36601
+ 127 6
= 36603 1
subst 36604 19844 9 35275 4077
= 1 36603
addS 17 1
law 36607
refl 36588
law 36609
subst 36606 36588 35493 36608 36610
subst 35496 36588 9 36605 36611
mp 36600 36602 36612
mp 36 4077 36613
intro 36614
intro 36615
gen 36616
mp 36592 36599 36617
gen 36618
gen 36619
mp 41 36587 36620
intro 36621
+ 127 18
= 36623 1
+ 2945 5
= 36625 1
= 3337 30945
spec 11207 17 11208
spec 36627 1 36628
= 36625 13
refl 19
law 36631
subst 36630 18 12824 12830 36632
subst 36626 18953 31 36629 36633
= 1 36625
+ 2945 1
= 36636 30944
spec 8438 5 8439
spec 36637 1 36638
subst 36635 19 20 36639 36632
subst 36624 19 31 36634 36640
gen 36641
gen 36642
gen 36643
mp 35 36622 36644
intro 36645
+ 17 13
+ 150 17
= 1 36648
spec 8438 1 8439
spec 11206 5 36650
refl 26
law 36652
subst 36649 26 36647 36651 36653
= 36623 128
refl 20
law 36656
subst 36655 8 13 16883 36657
subst 36624 36647 26 36654 36658
subst 36626 20 26 36659 36639
gen 36660
gen 36661
gen 36662
mp 30 36646 36663
intro 36664
+ 18 208
+ 17 19844
= 36666 36667
imp 21 36668
all 36669
+ 8 0
+ 5 4640
= 36671 36672
ind 21
+ 18 0
= 36675 1
= 1 9971
refl 4640
law 36678
subst 36677 4640 1 9975 36679
subst 19621 1 4640 36680 13168
add0 8
law 36682
subst 36676 8 36672 36681 36683
mp 36673 36674 36684
+ 2945 6
= 36686 1
s 19
s 36625
= 36689 1
s 20
s 36623
= 36692 1
+ 17 9
+ 127 19832
= 36695 128
refl 36694
law 36697
subst 36696 9 19844 35276 36698
= 1 36695
addS 17 8
law 36701
subst 36700 36694 36691 36702 36698
subst 36693 36694 36667 36699 36703
= 36689 208
refl 36688
law 36706
subst 36705 19 20 4077 36707
subst 36690 36691 36667 36704 36708
addS 18 1
law 36710
subst 36687 36688 36667 36709 36711
intro 36712
gen 36713
mp 36670 36685 36714
gen 36715
gen 36716
mp 24 36665 36717
intro 36718
= 19844 18930
imp 14 36720
all 36721
= 4640 2
ind 14
= 1 22525
refl 2
law 36726
subst 36725 2 1 16639 36727
subst 13605 1 2 36728 9975
mp 36723 36724 36729
spec 11 1 4077
spec 10 5 36731
subst 18932 18930 18874 36732 18938
subst 19854 8 13 4077 19856
subst 19843 18874 18930 36733 36734
subst 19847 9 18930 36735 35275
intro 36736
gen 36737
mp 36722 36730 36738
gen 36739
mp 16 36719 36740
intro 36741
+ 6 208
s 19844
= 36743 36744
imp 10 36745
all 36746
+ 208 0
= 36748 9970
ind 10
+ 6 0
= 36751 1
subst 35416 1 4640 36680 35438
add0 208
law 36754
subst 36752 208 9970 36753 36755
mp 36749 36750 36756
+ 183 6
= 36758 1
s 7
s 32620
= 36761 1
s 9
s 19832
= 36764 208
refl 36763
law 36766
subst 36765 9 19844 35276 36767
= 36761 208
refl 36760
law 36770
subst 36769 7 9 4077 36771
subst 36762 36763 36744 36768 36772
addS 6 1
law 36774
subst 36759 36760 36744 36773 36775
intro 36776
gen 36777
mp 36747 36757 36778
gen 36779
mp 12 36742 36780
intro 36781
+ 0 208
= 36783 208
imp 3 36784
all 36785
= 10771 0
ind 3
mp 36787 36788 10773
+ 0 6
= 36790 1
s 2
s 22525
= 36793 208
refl 36792
law 36795
subst 36794 2 1 4077 36796
addS 0 1
law 36798
subst 36791 36792 208 36797 36799
intro 36800
gen 36801
mp 36786 36789 36802
mp 4 36782 36803"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5))) → False)) → False) → (((∀ n12 : Nat, ((n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n4) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n5) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n4 * n8)) = ((Nat.succ 0) + (n4 * n9))) → False)) → False) → False)) → False)))))))) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((n8 + (n4 * n11)) = ((Nat.succ 0) + (n4 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n6) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n7 + n6)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (n7 + n6)) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n7 + n6)) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((n10 + (n4 * n11)) = (n9 + (n4 * n12))) → False)) → False) → False)) → False)))))))))))) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n8 + (n4 * n10)) = ((Nat.succ 0) + (n4 * n11))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n5)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n7) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n5)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (n7 + (n10 * n6))) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (n7 + (n10 * n6))) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (n7 + (n10 * n6))) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n11 + (n4 * n12)) = (n9 + (n4 * n13))) → False)) → False) → False)) → False))))))))))))) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n5) → False)) → False) → (n12 = (Nat.succ 0))))) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n4) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n4) → False)) → False) → (((∀ n17 : Nat, (((n16 * n17) = n14) → False)) → False) → (n16 = (Nat.succ 0))))) → ((((∀ n16 : Nat, ((((Nat.succ (Nat.succ n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (Nat.succ n15))) → False)) → False) → False)) → False)) → ((((∀ n16 : Nat, (((∀ n17 : Nat, (((n16 * n17) = n4) → False)) → False) → (((∀ n17 : Nat, (((n16 * n17) = n14) → False)) → False) → (n16 = (Nat.succ 0))))) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n15)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n8 = n7)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n6) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n6) → False)) → False) → (((∀ n12 : Nat, ((((n6 * n12) + n8) = n7) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n6) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n6) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n10 + (n4 * n12)) = (n11 + (n4 * n13))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))) ∧ (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n5)))) ∧ (∃ n12 : Nat, (n4 = ((n12 * (Nat.succ ((Nat.succ n10) * n5))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11))))))))))))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n4)) → ((∃ n9 : Nat, ((n8 * n9) = n5)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n4)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n4)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n5)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n5))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n4 * n8)) = ((Nat.succ 0) + (n4 * n9)))))))))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, ((n8 + (n4 * n11)) = ((Nat.succ 0) + (n4 * n12))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n6)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n6) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n6) * n12))) + n8)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n9)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n7 + n6))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (n7 + n6)) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n7 + n6)) * n12))) + n10)))))))) → (∃ n11 : Nat, (∃ n12 : Nat, ((n10 + (n4 * n11)) = (n9 + (n4 * n12)))))))))))))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, ((n8 + (n4 * n10)) = ((Nat.succ 0) + (n4 * n11))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n5)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n5))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n8)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n7)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n5)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n5))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)))))))) → (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (n7 + (n10 * n6)))) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (n7 + (n10 * n6))) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (n7 + (n10 * n6))) * n13))) + n11)))))))) → (∃ n12 : Nat, (∃ n13 : Nat, ((n11 + (n4 * n12)) = (n9 + (n4 * n13))))))))))))))))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n4)) → ((∃ n13 : Nat, ((n12 * n13) = n5)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n4)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → (((∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n4)) → ((∃ n17 : Nat, ((n16 * n17) = n14)) → (n16 = (Nat.succ 0))))) → ((∃ n16 : Nat, (((Nat.succ (Nat.succ n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (Nat.succ n15)))))) ∧ (((∀ n16 : Nat, ((∃ n17 : Nat, ((n16 * n17) = n4)) → ((∃ n17 : Nat, ((n16 * n17) = n14)) → (n16 = (Nat.succ 0))))) → False) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + n15)))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n6) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n6)))))))) → ((((n6 = 0) → (n8 = n7)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n6)) → ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n6)) ∧ (∃ n12 : Nat, (((n6 * n12) + n8) = n7))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n6)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n6) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n6) * n13))) + n9)))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n10)))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n5)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n5))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) → (∃ n12 : Nat, (∃ n13 : Nat, ((n10 + (n4 * n12)) = (n11 + (n4 * n13))))))))))))))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))))))))))))) :=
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
