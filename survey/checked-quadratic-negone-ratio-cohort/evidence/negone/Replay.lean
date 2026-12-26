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
z
s 82
s 83
+ 84 2
= 85 0
imp 86 10
all 87
imp 88 10
* 6 2
= 90 4
imp 91 10
all 92
imp 93 10
= 2 83
imp 95 10
= 2 0
imp 96 97
imp 94 98
all 99
imp 100 10
imp 89 101
imp 102 10
v n5
* 4 6
+ 104 105
* 4 2
+ 82 107
= 106 108
imp 109 10
all 110
imp 111 10
imp 112 10
all 113
imp 114 10
imp 115 10
= 84 82
= 6 82
imp 117 118
+ 83 2
= 120 84
imp 121 10
all 122
imp 123 10
= 32 84
imp 125 10
all 126
imp 127 10
* 84 14
+ 129 2
= 130 0
imp 131 10
imp 128 132
imp 133 10
imp 134 10
all 135
imp 136 10
imp 124 137
imp 138 10
imp 119 139
imp 140 10
* 83 6
s 142
= 85 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 83
= 14 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
* 6 40
s 157
+ 158 2
s 24
* 160 0
s 161
= 159 162
imp 163 10
all 164
imp 165 10
* 2 162
+ 167 157
= 4 168
imp 169 10
all 170
imp 171 10
imp 172 10
imp 166 173
imp 174 10
imp 64 175
imp 30 176
all 177
all 178
imp 23 10
imp 179 180
imp 181 10
imp 182 10
imp 156 183
imp 184 10
imp 185 10
all 186
imp 187 10
imp 188 10
all 189
imp 190 10
* 14 14
* 104 6
+ 192 193
* 104 2
+ 26 195
= 194 196
imp 197 10
all 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 203 10
all 204
imp 205 10
+ 14 105
+ 83 107
= 207 208
imp 209 10
all 210
imp 211 10
imp 212 10
all 213
imp 214 10
imp 206 215
imp 215 206
imp 217 10
imp 216 218
imp 219 10
imp 191 220
imp 141 221
imp 116 222
imp 103 223
all 224
all 225
all 226
all 227
= 85 4
imp 229 10
all 230
imp 231 10
= 90 104
imp 233 10
all 234
imp 235 10
= 2 4
imp 96 237
imp 236 238
all 239
imp 240 10
imp 232 241
imp 242 10
+ 26 193
+ 82 195
= 244 245
imp 246 10
all 247
imp 248 10
imp 249 10
all 250
imp 251 10
imp 252 10
= 120 4
imp 254 10
all 255
imp 256 10
+ 83 14
= 258 0
imp 257 259
+ 4 2
= 261 83
imp 262 10
all 263
imp 264 10
= 14 82
imp 265 266
imp 267 10
imp 260 268
imp 269 10
= 130 4
imp 271 10
imp 128 272
imp 273 10
imp 274 10
all 275
imp 276 10
imp 124 277
imp 278 10
imp 119 279
imp 280 10
v n9
* 6 282
s 283
+ 284 2
= 285 162
imp 286 10
all 287
imp 288 10
+ 167 283
= 4 290
imp 291 10
all 292
imp 293 10
imp 294 10
imp 289 295
imp 296 10
imp 64 297
imp 30 298
all 299
all 300
imp 301 180
imp 302 10
imp 303 10
imp 156 304
imp 305 10
imp 306 10
all 307
imp 308 10
imp 309 10
all 310
imp 311 10
+ 14 193
+ 4 195
= 313 314
imp 315 10
all 316
imp 317 10
imp 318 10
all 319
imp 320 10
imp 321 10
+ 83 195
= 313 323
imp 324 10
all 325
imp 326 10
imp 327 10
all 328
imp 329 10
imp 322 330
imp 312 331
imp 281 332
imp 270 333
imp 253 334
imp 243 335
all 336
all 337
all 338
all 339
all 340
imp 341 10
imp 228 342
imp 343 10
imp 344 10
imp 81 345
imp 346 10
= 24 0
* 6 33
s 349
+ 350 2
= 351 162
imp 352 10
all 353
imp 354 10
+ 167 349
= 4 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 355 361
imp 362 10
imp 64 363
imp 30 364
all 365
all 366
imp 367 180
imp 368 10
imp 369 10
imp 156 370
imp 371 10
imp 372 10
all 373
imp 374 10
imp 375 10
all 376
imp 377 10
* 26 6
+ 192 379
* 26 2
+ 104 381
= 380 382
imp 383 10
all 384
imp 385 10
imp 386 10
all 387
imp 388 10
imp 389 10
all 390
imp 391 10
s 84
s 393
* 394 6
+ 104 395
* 394 2
+ 393 397
= 396 398
imp 399 10
all 400
imp 401 10
imp 402 10
all 403
imp 404 10
imp 405 10
imp 392 406
imp 406 392
imp 408 10
imp 407 409
imp 410 10
imp 378 411
imp 281 412
imp 348 413
imp 243 414
all 415
all 416
all 417
all 418
imp 347 419"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
= 17 0
= 5 0
imp 270 271
= 221 117
imp 273 89
all 274
imp 275 89
= 7 132
imp 277 89
all 278
imp 279 89
* 117 17
+ 281 1
= 282 132
imp 283 89
imp 280 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 276 289
imp 290 89
imp 272 291
imp 292 89
imp 260 293
all 294
all 295
all 296
all 297
imp 271 196
= 221 17
imp 300 89
all 301
imp 302 89
imp 303 263
imp 304 89
imp 299 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
= 1 117
imp 270 313
* 117 1
+ 315 5
= 316 132
imp 317 89
all 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 276 323
imp 324 89
imp 314 325
imp 326 89
imp 260 327
all 328
all 329
all 330
all 331
= 1 17
imp 271 333
= 7 17
imp 335 89
all 336
imp 337 89
+ 70 5
= 339 117
imp 340 89
all 341
imp 342 89
imp 343 89
imp 338 344
imp 345 89
imp 303 346
imp 347 89
imp 334 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
imp 178 113
all 356
all 357
s 51
= 359 0
= 1 5
imp 360 361
= 221 359
imp 363 89
all 364
imp 365 89
= 7 359
imp 367 89
all 368
imp 369 89
* 359 1
+ 371 5
= 372 17
imp 373 89
all 374
imp 375 89
imp 376 89
imp 370 377
imp 378 89
imp 366 379
imp 380 89
imp 362 381
imp 382 89
= 1 51
imp 197 384
imp 383 385
all 386
all 387
+ 1 1
= 5 389
imp 390 89
all 391
imp 392 89
= 371 5
imp 394 89
all 395
imp 396 89
imp 393 397
imp 397 393
imp 399 89
imp 398 400
imp 401 89
all 402
= 8 0
imp 404 89
all 405
imp 406 89
imp 407 196
all 408
= 315 17
imp 410 89
all 411
imp 412 89
= 315 18
imp 414 89
all 415
imp 416 89
= 315 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 153
+ 0 315
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
* 132 5
+ 117 448
* 132 1
+ 17 450
= 449 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
+ 17 448
+ 117 450
= 459 460
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 458 467
all 468
all 469
all 470
imp 205 338
all 472
all 473
s 132
+ 475 1
v n5
s 477
= 476 478
imp 479 89
all 480
imp 481 89
* 475 5
+ 483 117
= 484 477
* 475 1
+ 486 17
= 487 477
imp 488 209
imp 485 489
imp 482 490
all 491
all 492
all 493
all 494
all 495
all 496
+ 233 1
= 498 477
imp 499 89
all 500
imp 501 89
* 132 117
+ 503 17
= 504 477
imp 505 89
imp 502 506
imp 507 89
= 7 477
imp 509 89
all 510
imp 511 89
+ 448 1
= 513 477
imp 514 89
imp 512 515
imp 516 89
= 117 5
= 17 1
imp 519 89
imp 518 520
imp 521 89
imp 517 522
imp 508 523
all 524
all 525
all 526
all 527
all 528
all 529
imp 327 260
imp 293 531
imp 276 532
all 533
all 534
all 535
all 536
imp 327 257
imp 293 538
all 539
all 540
all 541
all 542
+ 132 315
= 432 544
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
imp 350 551
all 552
all 553
all 554
= 25 69
imp 556 89
all 557
imp 558 89
imp 225 559
all 560
all 561
imp 197 113
imp 444 563
all 564
all 565
+ 17 132
* 477 5
+ 567 568
+ 17 117
* 477 1
+ 570 571
= 569 572
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
+ 132 568
+ 117 571
= 580 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
all 590
all 591
all 592
imp 588 579
all 594
all 595
all 596
all 597
imp 444 440
all 599
all 600
+ 117 17
+ 602 450
= 449 603
imp 604 89
all 605
imp 606 89
imp 607 89
all 608
imp 609 89
imp 610 421
imp 421 610
imp 612 89
imp 611 613
imp 614 89
all 615
all 616
all 617
+ 570 1
= 619 5
imp 620 89
all 621
imp 622 89
imp 191 623
imp 458 624
all 625
all 626
all 627
+ 5 117
= 174 629
imp 630 89
all 631
imp 632 89
imp 633 113
imp 458 634
all 635
all 636
all 637
= 174 117
imp 639 89
all 640
imp 641 89
imp 255 109
imp 642 643
imp 458 644
all 645
all 646
all 647
+ 117 568
+ 17 571
= 649 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
= 580 650
imp 658 89
all 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 657 664
imp 588 665
all 666
all 667
all 668
all 669
+ 17 315
= 432 671
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
all 678
all 679
* 0 5
+ 117 681
+ 17 48
= 682 683
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 109
imp 109 690
imp 692 89
imp 691 693
imp 694 89
all 695
all 696
= 132 0
= 5 117
imp 698 699
= 221 477
imp 701 89
all 702
imp 703 89
= 174 477
imp 705 89
all 706
imp 707 89
+ 571 17
= 709 132
imp 710 89
all 711
imp 712 89
imp 713 89
imp 708 714
imp 715 89
imp 704 716
imp 717 89
imp 700 718
imp 719 89
imp 698 333
+ 571 5
= 722 117
imp 723 89
all 724
imp 725 89
imp 726 89
imp 512 727
imp 728 89
imp 704 729
imp 730 89
imp 721 731
imp 732 89
v n6
* 734 5
+ 477 735
* 734 1
+ 132 737
= 736 738
imp 739 89
all 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 109
imp 109 745
imp 747 89
imp 746 748
imp 749 89
imp 733 750
imp 720 751
all 752
all 753
all 754
all 755
all 756
imp 270 699
+ 315 17
= 759 132
imp 760 89
all 761
imp 762 89
imp 763 89
imp 642 764
imp 765 89
imp 276 766
imp 767 89
imp 758 768
imp 769 89
imp 327 109
imp 770 771
all 772
all 773
all 774
all 775
= 339 0
imp 777 89
all 778
imp 779 89
imp 780 89
imp 338 781
imp 782 89
imp 303 783
imp 784 89
imp 299 785
imp 786 89
imp 787 196
all 788
all 789
= 70 117
imp 791 89
all 792
imp 793 89
imp 196 794
imp 794 196
imp 796 89
imp 795 797
imp 798 89
imp 350 799
all 800
all 801
all 802
+ 132 69
+ 117 70
= 804 805
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 271 313
= 339 132
imp 814 89
all 815
imp 816 89
imp 817 89
imp 338 818
imp 819 89
imp 303 820
imp 821 89
imp 813 822
imp 823 89
imp 824 333
all 825
imp 191 826
imp 812 827
all 828
all 829
all 830
imp 383 196
all 832
imp 393 833
imp 833 393
imp 835 89
imp 834 836
imp 837 89
all 838
imp 393 89
imp 383 384
all 841
imp 840 842
imp 842 840
imp 844 89
imp 843 845
imp 846 89
all 847
* 359 5
+ 849 51
= 371 850
imp 851 89
all 852
all 853
imp 853 89
imp 855 89
all 856
= 850 389
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
+ 371 51
= 5 864
imp 865 89
all 866
imp 867 89
imp 840 868
imp 868 840
imp 870 89
imp 869 871
imp 872 89
all 873
+ 359 1
* 51 5
s 876
= 875 877
imp 878 89
all 879
imp 880 89
* 1 877
+ 882 51
= 17 883
imp 884 89
all 885
imp 886 89
imp 887 89
imp 881 888
imp 889 89
= 174 0
imp 891 89
all 892
imp 893 89
* 173 117
s 895
= 7 896
imp 897 89
all 898
imp 899 89
* 1 896
+ 901 5
= 132 902
imp 903 89
all 904
imp 905 89
imp 906 89
imp 900 907
imp 908 89
* 5 477
s 910
+ 911 1
s 173
* 913 117
s 914
= 912 915
imp 916 89
all 917
imp 918 89
* 1 915
+ 920 910
= 132 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 919 926
imp 927 89
imp 909 928
imp 894 929
all 930
all 931
imp 890 89
imp 932 933
imp 934 89
imp 935 89
imp 890 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
all 944
= 221 69
imp 946 89
all 947
imp 948 89
imp 225 949
imp 303 950
all 951
all 952
= 315 69
imp 954 89
all 955
imp 956 89
imp 413 957
all 958
all 959
all 960
= 8 117
imp 962 89
all 963
imp 964 89
= 59 17
imp 966 89
all 967
imp 968 89
imp 965 969
imp 225 970
all 971
imp 126 89
imp 972 973
imp 974 89
imp 975 89
imp 225 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
* 896 1
+ 984 5
= 985 132
imp 986 89
all 987
imp 988 89
imp 989 89
imp 900 990
imp 991 89
imp 992 909
all 993
all 994
all 995
all 996
imp 909 89
all 998
imp 999 89
all 1000
all 1001
all 1002
* 5 5
* 5 1004
s 1005
= 58 1006
imp 1007 89
all 1008
imp 1009 89
imp 225 1010
all 1011
* 281 59
* 153 70
= 1013 1014
all 1015
all 1016
all 1017
all 1018
= 221 132
imp 1020 89
all 1021
imp 1022 89
= 8 132
imp 1024 89
all 1025
imp 1026 89
= 59 477
imp 1028 89
all 1029
imp 1030 89
imp 1027 1031
imp 225 1032
all 1033
= 25 117
imp 1035 89
all 1036
imp 1037 89
* 173 477
s 1039
* 1040 5
* 233 477
s 1042
* 1043 1
s 1044
= 1041 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 338 1052
imp 1038 1053
imp 1034 1054
imp 1023 1055
all 1056
all 1057
all 1058
all 1059
s 70
* 5 1061
+ 1062 1
* 17 1063
s 1064
s 69
* 1066 1061
= 1065 1067
all 1068
all 1069
all 1070
= 59 117
imp 1072 89
all 1073
imp 1074 89
imp 209 1075
imp 225 1076
all 1077
* 6 132
s 1079
* 1080 1
* 233 132
s 1082
* 1083 17
s 1084
= 1081 1085
imp 1086 89
all 1087
imp 1088 89
imp 255 1089
all 1090
imp 1091 89
all 1092
imp 1093 89
imp 1078 1094
imp 303 1095
all 1096
all 1097
s 238
+ 281 5
* 1099 1100
+ 17 1101
* 1 1100
+ 1103 17
* 1104 233
+ 1105 5
= 1102 1106
all 1107
all 1108
all 1109
all 1110
= 174 1083
imp 1112 89
all 1113
imp 1114 89
* 1 1083
+ 1116 17
= 477 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
* 1083 1
= 1125 5
imp 1126 89
all 1127
imp 1128 89
+ 477 5
= 1130 1117
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1115 1135
imp 1136 89
imp 1129 1137
imp 1124 1138
all 1139
all 1140
all 1141
all 1142
all 1143
= 59 132
imp 1145 89
all 1146
imp 1147 89
imp 965 1148
imp 225 1149
all 1150
= 5 1117
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1115 1156
imp 1157 89
* 173 734
s 1159
= 7 1160
imp 1161 89
all 1162
imp 1163 89
v n7
* 1 1160
+ 1166 5
= 1165 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1164 1172
imp 1173 89
= 117 1167
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1164 1179
imp 1180 89
imp 1174 1181
imp 708 1182
all 1183
all 1184
imp 1185 89
imp 1158 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 965 1191
imp 1151 1192
imp 276 1193
all 1194
all 1195
all 1196
all 1197
imp 909 1027
all 1199
all 1200
all 1201
all 1202
= 174 233
imp 1204 89
all 1205
imp 1206 89
+ 238 17
= 1208 132
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1207 1213
imp 1214 89
= 239 132
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 237 1220
imp 1221 89
imp 1222 109
imp 1215 1223
all 1224
all 1225
all 1226
all 1227
imp 909 992
all 1229
all 1230
all 1231
all 1232
= 7 1083
imp 1234 89
all 1235
imp 1236 89
+ 1116 5
= 477 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1237 1243
imp 1244 89
imp 1245 109
imp 1124 1246
all 1247
all 1248
all 1249
all 1250
all 1251
= 133 5
imp 1253 89
all 1254
imp 1255 89
* 173 132
s 1257
= 7 1258
imp 1259 89
all 1260
imp 1261 89
* 1 1258
+ 1263 5
= 117 1264
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
imp 1262 1269
imp 1270 89
imp 1174 1271
imp 708 1272
all 1273
all 1274
imp 1275 89
all 1276
imp 1277 89
imp 1256 1278
imp 972 1279
imp 225 1280
all 1281
all 1282
all 1283
all 1284
s 483
= 498 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 117
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
= 174 734
imp 1300 89
all 1301
imp 1302 89
* 173 1165
s 1304
= 7 1305
imp 1306 89
all 1307
imp 1308 89
v n8
* 1 1305
+ 1311 5
= 1310 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1309 1317
imp 1318 89
imp 1319 909
imp 1303 1320
all 1321
all 1322
imp 1323 89
imp 1299 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
all 1332
all 1333
all 1334
all 1335
* 173 1310
s 1337
= 7 1338
imp 1339 89
all 1340
imp 1341 89
v n9
* 1 1338
+ 1344 5
= 1343 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1342 1350
imp 1351 89
imp 1352 1174
imp 708 1353
all 1354
all 1355
= 477 1264
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1262 1361
imp 1362 89
imp 1363 1174
imp 642 1364
imp 1356 1365
all 1366
all 1367
all 1368
all 1369
all 1370
all 1371
all 1372
* 5 1165
s 1374
+ 1375 1
= 1376 915
imp 1377 89
all 1378
imp 1379 89
+ 920 1374
= 132 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1380 1386
imp 1387 89
imp 909 1388
imp 1303 1389
all 1390
all 1391
imp 1299 89
imp 1392 1393
imp 1394 89
imp 1395 89
imp 890 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
s 734
= 174 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 1389
all 1410
all 1411
* 117 477
s 1413
+ 1414 1
s 475
* 1416 5
s 1417
= 1415 1418
imp 1419 89
all 1420
imp 1421 89
* 1 1418
+ 1423 1413
= 17 1424
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1422 1429
imp 1430 89
imp 1431 89
imp 1412 1432
imp 1433 89
imp 1434 89
imp 890 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 1404 1443
all 1444
all 1445
all 1446
imp 1404 89
all 1448
imp 1449 89
all 1450
all 1451
* 5 734
s 1453
+ 1454 1
= 1455 915
imp 1456 89
all 1457
imp 1458 89
+ 920 1453
= 132 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 909 1467
imp 894 1468
all 1469
all 1470
= 498 877
imp 1472 89
all 1473
imp 1474 89
+ 882 117
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1471 1484
imp 1485 89
imp 1486 89
imp 890 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 384
all 1496
all 1497
= 498 1418
imp 1499 89
all 1500
imp 1501 89
+ 1423 117
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 1412 1511
imp 1512 89
imp 1513 89
imp 890 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 174 1165
imp 1523 89
all 1524
imp 1525 89
* 5 1310
s 1527
+ 1528 1
= 1529 915
imp 1530 89
all 1531
imp 1532 89
+ 920 1527
= 132 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 909 1541
imp 1526 1542
all 1543
all 1544
* 478 5
s 1546
= 498 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 117
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1545 1561
imp 1562 89
imp 1563 89
imp 890 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
* 1 117
= 5 1573
imp 1574 89
imp 1572 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1522 1580
all 1581
all 1582
all 1583
= 476 1547
imp 1585 89
all 1586
imp 1587 89
+ 1552 132
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 1596 89
imp 1545 1597
imp 1598 89
imp 1599 89
imp 890 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1572 109
imp 1608 1609
all 1610
all 1611
all 1612
all 1613
* 5 1343
s 1615
+ 1616 1
= 1617 915
imp 1618 89
all 1619
imp 1620 89
+ 920 1615
= 132 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 909 1629
imp 1303 1630
all 1631
all 1632
imp 1633 1393
imp 1634 89
imp 1635 89
imp 890 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
+ 1310 734
= 174 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 1630
all 1650
all 1651
* 477 117
s 1653
+ 1654 1
+ 734 132
s 1656
* 1657 5
s 1658
= 1655 1659
imp 1660 89
all 1661
imp 1662 89
* 1 1659
+ 1664 1653
= 17 1665
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1663 1670
imp 1671 89
imp 1672 89
imp 1652 1673
imp 1674 89
imp 1675 89
imp 890 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1644 1684
all 1685
all 1686
imp 1404 1687
all 1688
all 1689
all 1690
= 174 51
imp 1692 89
all 1693
imp 1694 89
imp 1695 929
all 1696
all 1697
s 849
= 498 1699
imp 1700 89
all 1701
imp 1702 89
* 1 1699
+ 1704 117
= 17 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
imp 1703 1710
imp 1711 89
imp 1712 89
imp 1698 1713
imp 1714 89
imp 1715 89
imp 890 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
all 1724
+ 151 568
+ 281 571
= 1726 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 588 1734
all 1735
all 1736
all 1737
all 1738
= 174 359
imp 1740 89
all 1741
imp 1742 89
imp 1743 929
all 1744
all 1745
* 117 117
s 1747
+ 1748 1
s 359
* 1750 5
s 1751
= 1749 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 1747
= 17 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 1765 89
imp 1746 1766
imp 1767 89
imp 1768 89
imp 890 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
all 1777
* 17 132
+ 1779 568
* 17 117
+ 1781 571
= 1780 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 588 1789
all 1790
all 1791
all 1792
all 1793
+ 117 735
+ 17 737
= 1795 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
+ 1653 735
+ 151 737
= 1804 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1803 1812
imp 745 1813
all 1814
all 1815
all 1816
all 1817
all 1818
= 198 5
* 17 17
+ 1821 153
+ 51 315
= 1822 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 225 1830
imp 1820 1831
all 1832
all 1833
* 359 734
= 174 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 1389
all 1840
all 1841
* 359 132
s 1843
* 1844 5
s 1845
= 498 1846
imp 1847 89
all 1848
imp 1849 89
* 1 1846
+ 1851 117
= 17 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1850 1857
imp 1858 89
imp 1859 89
imp 1842 1860
imp 1861 89
imp 1862 89
imp 890 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
+ 17 568
+ 51 571
= 1872 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1871 1880
all 1881
all 1882
imp 225 1883
imp 1820 1884
all 1885
all 1886
= 173 117
s 1835
= 174 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 1389
all 1894
all 1895
s 1844
* 1897 5
s 1898
= 498 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 117
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 89
imp 1896 1913
imp 1914 89
imp 1915 89
imp 890 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
+ 132 571
= 1872 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1924 1932
imp 276 1933
imp 1888 1934
all 1935
all 1936
all 1937
all 1938
= 17 864
imp 1940 89
all 1941
imp 1942 89
imp 1943 1932
imp 1404 1944
imp 276 1945
imp 1888 1946
all 1947
all 1948
all 1949
all 1950
imp 360 196
+ 849 1
= 1953 17
imp 1954 89
imp 370 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 366 1960
imp 1961 89
imp 1952 1962
imp 1963 89
= 864 5
imp 1964 1965
all 1966
imp 868 1967
all 1968
* 0 0
+ 1970 1
= 1971 0
imp 1972 89
all 1973
imp 1974 89
* 51 51
= 221 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
imp 191 89
imp 1984 209
all 1985
all 1986
s 1004
+ 1988 1
* 6 6
= 1989 1990
imp 1991 89
all 1992
imp 1993 89
all 1994
+ 1004 1
= 1996 1004
imp 1997 89
all 1998
imp 1999 89
imp 1994 89
imp 2000 2001
imp 2002 89
all 2003
= 1996 17
imp 2005 89
all 2006
imp 2007 89
= 174 1990
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2008 2013
imp 2014 89
= 1996 233
imp 2016 89
all 2017
imp 2018 89
s 233
+ 2020 1
= 2021 1990
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2015 2031
all 2032
all 2033
imp 2015 89
all 2035
imp 2036 89
all 2037
= 5 51
imp 2039 89
= 875 5
imp 2041 89
all 2042
imp 2043 89
imp 384 89
imp 2045 361
imp 969 2046
all 2047
imp 2048 89
imp 2044 2049
imp 2050 89
imp 2051 89
imp 192 2052
imp 2040 2053
imp 444 2054
all 2055
all 2056
= 875 17
imp 2058 89
all 2059
imp 2060 89
imp 191 2052
imp 2061 2062
imp 444 2063
all 2064
all 2065
= 476 117
imp 2067 89
all 2068
imp 2069 89
s 151
+ 2071 1
= 2072 153
imp 2073 89
all 2074
imp 2075 89
imp 113 2076
imp 303 2077
imp 2070 2078
all 2079
all 2080
all 2081
all 2082
= 7 1004
imp 2084 89
all 2085
imp 2086 89
imp 2044 2087
all 2088
imp 2015 338
imp 2061 2090
all 2091
all 2092
all 2090
imp 2044 2094
all 2095
imp 361 89
imp 2097 89
imp 2045 2098
imp 2099 89
imp 2100 89
imp 969 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2052 2106
imp 2044 2107
all 2108
= 48 5
imp 2110 89
all 2111
imp 2112 89
imp 2113 196
all 2114
imp 271 89
imp 197 2116
imp 444 2117
all 2118
all 2119
imp 338 89
imp 2044 2121
imp 2122 89
imp 2123 89
imp 969 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2052 2129
imp 2044 2130
all 2131
+ 1821 1
= 2133 117
imp 2134 89
all 2135
imp 2136 89
= 1996 117
imp 2138 89
all 2139
imp 2140 89
= 498 1990
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2141 2146
imp 2147 89
imp 2148 113
imp 2137 2149
all 2150
all 2151
all 2152
all 2149
imp 969 89
imp 2154 2155
imp 2044 2156
all 2157
imp 2158 89
imp 2044 2159
imp 2160 89
imp 2051 2161
imp 2161 2051
imp 2163 89
imp 2162 2164
imp 2165 89
all 2166
imp 1075 89
imp 209 2168
imp 2044 2169
all 2170
imp 2045 333
imp 1075 2172
all 2173
imp 2174 89
imp 2061 2175
imp 2176 89
imp 2171 2177
imp 2012 2178
imp 2061 2179
all 2180
all 2181
= 875 359
imp 2183 89
all 2184
imp 2185 89
= 59 359
imp 2187 89
all 2188
imp 2189 89
= 1 359
imp 2045 2191
imp 2190 2192
all 2193
imp 2194 89
imp 2186 2195
imp 2196 89
imp 2191 89
imp 2198 868
imp 2051 2199
all 2200
+ 504 448
= 2202 451
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
all 2209
all 2210
all 2211
= 5 359
imp 2213 89
s 1750
* 2215 5
+ 117 2216
* 2215 1
+ 51 2218
= 2217 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 393 2226
imp 1964 2227
imp 2214 2228
imp 2177 2229
all 2230
all 2231
+ 1750 2218
= 2217 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 393 2241
imp 1964 2242
imp 2214 2243
imp 2177 2244
all 2245
all 2246
imp 868 2240
imp 1964 2248
imp 2214 2249
imp 2177 2250
all 2251
all 2252
= 17 389
imp 2254 89
all 2255
imp 2256 89
imp 2257 1880
imp 1404 2258
imp 276 2259
imp 1888 2260
all 2261
all 2262
all 2263
all 2264
= 875 132
imp 2266 89
all 2267
imp 2268 89
= 1 132
imp 2045 2270
imp 1031 2271
all 2272
imp 2273 89
imp 2269 2274
imp 2275 89
imp 360 271
* 359 17
+ 2278 1
= 2279 132
imp 2280 89
imp 370 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 366 2286
imp 2287 89
imp 2277 2288
imp 2289 89
= 117 359
imp 2291 89
+ 477 2216
= 2293 2233
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 1880 2301
imp 2301 1880
imp 2303 89
imp 2302 2304
imp 2305 89
imp 2292 2306
imp 1404 2307
imp 2290 2308
imp 1888 2309
imp 2276 2310
all 2311
all 2312
all 2313
all 2314
* 5 51
s 2316
+ 2317 1
= 2318 915
imp 2319 89
all 2320
imp 2321 89
+ 920 2316
= 132 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2322 2328
imp 2329 89
imp 909 2330
imp 708 2331
all 2332
all 2333
* 233 5
s 2335
= 875 2336
imp 2337 89
all 2338
imp 2339 89
* 1 2336
+ 2341 51
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2340 2347
imp 2348 89
imp 2349 89
imp 2334 2350
imp 2351 89
imp 2352 89
imp 890 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
all 2361
imp 1404 2306
imp 2290 2363
imp 1888 2364
imp 2276 2365
all 2366
all 2367
all 2368
all 2369
+ 1821 735
+ 477 737
= 2371 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2301 2382
imp 2382 2301
hyp
= 875 477
imp 2386 89
all 2387
imp 2388 89
= 59 734
imp 2390 89
all 2391
imp 2392 89
= 1 477
imp 2045 2394
imp 2393 2395
all 2396
imp 2397 89
imp 2389 2398
imp 2399 89
= 233 132
imp 360 270
* 359 117
+ 2403 1
= 2404 477
imp 2405 89
imp 370 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 366 2411
imp 2412 89
imp 2402 2413
imp 2414 89
+ 17 735
+ 51 737
= 2416 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
+ 734 2216
= 2425 2233
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
imp 2424 2433
imp 2433 2424
imp 2435 89
imp 2434 2436
imp 2437 89
imp 1572 2438
imp 2415 2439
imp 2401 2440
imp 2400 2441
= 875 734
imp 2443 89
all 2444
imp 2445 89
= 59 1165
imp 2447 89
all 2448
imp 2449 89
= 1 734
imp 2045 2451
imp 2450 2452
all 2453
imp 2454 89
imp 2446 2455
imp 2456 89
= 475 477
= 2279 734
imp 2459 89
imp 370 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 366 2465
imp 2466 89
imp 2277 2467
imp 2468 89
* 1165 5
+ 17 2470
* 1165 1
+ 51 2472
= 2471 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
+ 1165 2216
= 2481 2233
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2480 2489
imp 2489 2480
imp 2491 89
imp 2490 2492
imp 2493 89
imp 1644 2494
imp 2469 2495
imp 2458 2496
imp 2457 2497
all 2498
= 875 1165
imp 2500 89
all 2501
imp 2502 89
= 59 1310
imp 2504 89
all 2505
imp 2506 89
= 1 1165
imp 2045 2508
imp 2507 2509
all 2510
imp 2511 89
imp 2503 2512
imp 2513 89
= 173 734
= 2279 1165
imp 2516 89
imp 370 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 366 2522
imp 2523 89
imp 2277 2524
imp 2525 89
* 1310 5
+ 17 2527
* 1310 1
+ 51 2529
= 2528 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
+ 1310 2216
= 2538 2233
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
imp 2537 2546
imp 2546 2537
imp 2548 89
imp 2547 2549
imp 2550 89
imp 1404 2551
imp 2526 2552
imp 2515 2553
imp 2514 2554
all 2555
all 2556
spec 2369 117 2385
spec 2557 17 2558
spec 2499 5 2559
spec 2442 1 2560
mp 2276 2561 2385
mp 1888 2562 2385
mp 2290 2563 2385
mp 1404 2564 2385
mp 2302 2385 2385
intro 2566
intro 2567
mp 2305 2565 2568
intro 2569
dne 2570
imp 2382 1880
imp 1880 2382
imp 2573 89
imp 2572 2574
+ 0 571
= 580 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
+ 0 737
= 736 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
+ 1821 2470
+ 734 2472
= 2594 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 2424
imp 2424 2605
imp 2607 89
imp 2606 2608
imp 2609 89
imp 1572 2610
imp 2415 2611
imp 2593 2612
imp 2400 2613
+ 734 2470
+ 0 2472
= 2615 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
+ 1821 2527
+ 1165 2529
= 2625 2626
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 2480
imp 2480 2636
imp 2638 89
imp 2637 2639
imp 2640 89
imp 1644 2641
imp 2469 2642
imp 2624 2643
imp 2457 2644
all 2645
= 875 117
imp 2647 89
all 2648
imp 2649 89
imp 2045 313
imp 1148 2651
all 2652
imp 2653 89
imp 2650 2654
imp 2655 89
+ 1165 448
+ 0 450
= 2657 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
= 2279 117
imp 2667 89
imp 370 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 366 2673
imp 2674 89
imp 2277 2675
imp 2676 89
v n10
* 5 2678
s 2679
+ 2680 1
= 2681 915
imp 2682 89
all 2683
imp 2684 89
+ 920 2679
= 132 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
imp 909 2693
imp 1303 2694
all 2695
all 2696
imp 2697 1393
imp 2698 89
imp 2699 89
imp 890 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
+ 1821 568
+ 1310 571
= 2709 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
+ 51 450
= 459 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2720 2728
imp 2728 2720
imp 2730 89
imp 2729 2731
imp 2732 89
imp 2708 2733
imp 2677 2734
imp 2666 2735
imp 2656 2736
all 2737
all 2738
+ 477 448
= 2740 2658
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 1303 1542
all 2749
all 2750
imp 2751 1393
imp 2752 89
imp 2753 89
imp 890 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
+ 734 571
= 2709 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 2728
imp 2728 2773
imp 2775 89
imp 2774 2776
imp 2777 89
imp 2762 2778
imp 2677 2779
imp 2748 2780
imp 2656 2781
all 2782
all 2783
all 2784
all 2785
+ 734 568
= 2787 2576
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
+ 51 17
= 2796 117
imp 1023 2797
= 133 51
imp 2799 89
all 2800
imp 2801 89
imp 2802 270
imp 2803 89
imp 2798 2804
imp 2805 89
imp 1932 89
imp 2807 1880
imp 1644 2808
imp 2290 2809
imp 2806 2810
imp 2795 2811
imp 2276 2812
all 2813
all 2814
all 2815
all 2816
all 2817
imp 2818 89
imp 2786 2819
imp 2820 89
imp 2821 89
imp 1336 2822
mp 2821 2385 2385
intro 2824
intro 2825
mp 2823 2385 2826
intro 2827
dne 2828
mp 2786 2385 2385
intro 2830
intro 2831
mp 2820 2829 2832
intro 2833
dne 2834
spec 2785 17 2835
spec 2739 117 2836
spec 2646 5 2837
spec 2614 1 2838
mp 2276 2839 2385
= 0 17
= 0 1
imp 2842 89
imp 225 2843
spec 194 0 2385
spec 2844 17 2845
imp 2841 89
= 2 117
imp 2848 89
all 2849
imp 2850 89
imp 2843 225
imp 102 2852
spec 215 0 2385
spec 2853 17 2854
spec 102 17 2385
mp 2851 2855 2856
= 51 117
= 51 1
imp 2859 89
imp 2044 2860
spec 194 51 2385
spec 2861 117 2862
mp 2269 2385 2385
intro 2864
intro 2865
mp 2275 2385 2866
intro 2867
dne 2868
mp 2269 2863 2869
= 51 198
refl 17
law 2872
subst 313 17 0 2385 2873
refl 51
law 2875
subst 2871 0 17 2874 2876
subst 2859 173 117 2385 2877
mp 2858 2870 2878
intro 2879
refl 0
law 2881
subst 196 0 17 2385 2882
mp 270 2880 2883
intro 2884
mp 2847 2857 2885
mp 276 2846 2886
mp 2841 2887 2874
intro 2888
= 498 132
imp 2890 89
all 2891
imp 2892 89
= 736 1796
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
= 476 477
imp 2901 89
all 2902
imp 2903 89
= 117 1
imp 512 2905
imp 2904 2906
imp 2900 2907
+ 117 2470
+ 17 2472
= 2909 2910
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
= 7 734
imp 2918 89
all 2919
imp 2920 89
imp 2921 109
imp 1303 2922
imp 2917 2923
all 2924
spec 647 117 2385
spec 2925 17 2926
spec 2908 0 2927
mp 2583 2928 2385
= 476 5
imp 2930 89
all 2931
imp 2932 89
spec 97 173 2385
subst 2933 173 117 2385 2934
mp 2893 2929 2935
imp 2044 225
imp 366 2937
imp 113 225
imp 303 2939
all 2940
spec 130 51 2385
spec 2941 359 2942
spec 2938 117 2943
= 2 51
imp 2945 89
all 2946
imp 2947 89
imp 102 231
spec 180 0 2385
spec 2949 51 2950
spec 102 51 2385
mp 2948 2951 2952
mp 366 2944 2953
mp 2269 2954 2869
mp 1023 2936 2955
mp 270 2889 2956
intro 2957
mp 2584 2840 2958
mp 2290 2959 2385
mp 1404 2960 2385
mp 2572 2385 2385
intro 2962
intro 2963
mp 2575 2961 2964
intro 2965
dne 2966
mp 2382 2967 2385
mp 1880 2571 2968
intro 2969
mp 2384 2385 2970
mp 2573 2385 2385
intro 2972
intro 2973
mp 2575 2961 2974
intro 2975
dne 2976
mp 2303 2385 2385
intro 2978
intro 2979
mp 2305 2565 2980
intro 2981
dne 2982
mp 2301 2983 2385
mp 1880 2977 2984
intro 2985
mp 2383 2971 2986
intro 2987
intro 2988
intro 2989
intro 2990
intro 2991
gen 2992
gen 2993
gen 2994
gen 2995
intro 2996
intro 2997
= 132 359
imp 2999 89
imp 3000 2438
imp 1572 3001
imp 2415 3002
imp 2401 3003
imp 2400 3004
= 477 359
imp 3006 89
imp 3007 2494
imp 1644 3008
imp 2469 3009
imp 2458 3010
imp 2457 3011
all 3012
= 734 359
imp 3014 89
imp 3015 2551
imp 1404 3016
imp 2526 3017
imp 2515 3018
imp 2514 3019
all 3020
all 3021
spec 2314 117 2385
spec 3022 17 3023
spec 3013 5 3024
spec 3005 1 3025
mp 2276 3026 2385
mp 1888 3027 2385
mp 2290 3028 2385
mp 1404 3029 2385
mp 2292 3030 2385
mp 2306 2385 3031
intro 3032
= 359 1750
+ 1750 1
= 3035 1750
imp 3036 89
all 3037
imp 3038 89
= 3035 5
imp 3040 89
all 3041
imp 3042 89
= 359 1
imp 3044 89
imp 3043 3045
spec 194 359 2385
spec 3046 1750 3047
+ 1750 0
= 3049 1750
spec 3037 0 2385
= 3049 1
+ 51 51
+ 51 3053
= 1 1750
= 1750 1
+ 3053 51
+ 3053 1
+ 51 221
= 3058 3059
+ 51 5
+ 3061 1
+ 51 8
= 3062 3063
all 3064
spec 23 51 2385
spec 3065 51 3066
spec 3060 51 3067
s 3053
= 1 3057
= 3057 1
+ 3053 0
s 3072
= 3073 198
add0 3053
law 3075
refl 3073
law 3077
subst 3074 3072 3053 3076 3078
addS 3053 0
law 3080
subst 3071 3073 3069 3079 3081
refl 3057
law 3083
subst 3070 3057 3069 3082 3084
= 1750 198
= 1 3053
= 3053 1
+ 51 0
s 3089
= 3090 198
add0 51
law 3092
refl 3090
law 3094
subst 3091 3089 51 3093 3095
addS 51 0
law 3097
subst 3088 3090 359 3096 3098
refl 3053
law 3100
subst 3087 3053 359 3099 3101
refl 1750
law 3103
subst 3086 359 3053 3102 3104
subst 3056 3069 3057 3085 3105
subst 3056 3057 3054 3068 3106
subst 3055 1750 3054 3107 3104
+ 3054 0
add0 3054
law 3110
+ 1 0
= 3049 3112
refl 3049
law 3114
subst 3113 1750 3054 3107 3115
subst 3052 3109 3054 3111 3116
subst 3052 3054 1750 3108 3117
mp 3050 3051 3118
intro 3119
mp 3039 3048 3120
+ 2215 1
= 3122 2215
imp 3123 89
all 3124
imp 3125 89
= 3035 2215
imp 3127 89
all 3128
imp 3129 89
+ 359 2216
= 3131 2233
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
+ 17 2218
= 3131 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 7 2215
imp 3147 89
all 3148
imp 3149 89
imp 3150 3044
imp 3130 3151
imp 3146 3152
= 2217 3139
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 174 2215
imp 3161 89
all 3162
imp 3163 89
imp 3150 109
imp 3164 3165
imp 3160 3166
all 3167
spec 647 2215 2385
spec 3168 359 3169
spec 3153 1750 3170
+ 17 2216
= 3172 2233
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
subst 3179 117 359 2385 2385
mp 3138 3171 3180
+ 1750 51
= 3182 2215
spec 3128 51 2385
= 3182 1
+ 51 3054
= 1 2215
= 2215 1
+ 3054 51
= 3189 1
+ 51 3057
= 3191 221
refl 3191
law 3193
subst 3192 3057 3054 3068 3194
+ 3054 1
+ 51 3058
= 3196 3197
spec 3065 3053 3066
spec 3198 51 3199
subst 3190 3191 3186 3195 3200
s 3054
= 1 3189
s 3109
= 3204 198
refl 3204
law 3206
subst 3205 3109 3054 3111 3207
addS 3054 0
law 3209
subst 3190 3204 3202 3208 3210
refl 3189
law 3212
subst 3203 3189 3202 3211 3213
= 2215 198
refl 2215
law 3216
subst 3215 1750 3054 3107 3217
subst 3188 3202 3189 3214 3218
subst 3188 3189 3186 3201 3219
subst 3187 2215 3186 3220 3217
+ 1 51
= 3182 3222
refl 3182
law 3224
subst 3223 1750 3054 3107 3225
subst 3185 3189 3186 3201 3226
subst 3185 3186 2215 3221 3227
mp 3183 3184 3228
intro 3229
mp 3130 3181 3230
+ 2215 0
= 3232 2215
spec 3124 0 2385
= 3232 1
+ 3186 0
add0 3186
law 3237
= 3232 3112
refl 3232
law 3240
subst 3239 2215 3186 3220 3241
subst 3235 3236 3186 3238 3242
subst 3235 3186 2215 3221 3243
mp 3233 3234 3244
intro 3245
mp 3126 3231 3246
mp 3034 3121 3247
intro 3248
intro 3249
mp 2302 2385 3250
= 875 1286
imp 3252 89
all 3253
imp 3254 89
+ 1291 51
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 3263 89
imp 1392 3264
imp 3265 89
imp 3266 89
imp 890 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
= 174 1310
imp 3276 89
all 3277
imp 3278 89
imp 3279 1630
all 3280
all 3281
* 1405 5
s 3283
= 476 3284
imp 3285 89
all 3286
imp 3287 89
* 1 3284
+ 3289 132
= 17 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3288 3295
imp 3296 89
imp 3297 89
imp 3282 3298
imp 3299 89
imp 3300 89
imp 890 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
= 498 3284
imp 3310 89
all 3311
imp 3312 89
+ 3289 117
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 89
imp 3282 3322
imp 3323 89
imp 3324 89
imp 890 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 109
imp 3309 3334
all 3335
imp 1526 2694
all 3337
all 3338
imp 3339 1597
imp 3340 89
imp 3341 89
imp 890 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3339 1561
imp 3351 89
imp 3352 89
imp 890 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 109
imp 3350 3362
all 3363
all 3364
spec 1613 17 2385
spec 3365 5 3366
spec 3336 1 3367
spec 1610 51 3368
mp 1404 3369 2385
imp 1526 929
all 3371
all 3372
= 875 1547
imp 3374 89
all 3375
imp 3376 89
+ 1552 51
= 17 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3385 89
imp 3373 3386
imp 3387 89
imp 3388 89
imp 890 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
= 173 359
inj 17 51
law 3399
= 233 1
subst 3401 117 359 2385 2385
mp 3398 3400 3402
subst 313 17 51 3403 2873
spec 2361 5 2385
subst 3397 51 17 3404 3405
mp 3275 3370 3406
= 2416 1796
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
spec 679 117 2385
spec 3414 1 3415
subst 1803 1 51 3407 3416
intro 3417
mp 2303 3251 3418
intro 3419
mp 2306 2385 3420
intro 3421
mp 2292 3033 3422
intro 3423
dne 3424
intro 3425
intro 3426
intro 3427
intro 3428
gen 3429
gen 3430
gen 3431
gen 3432
mp 2370 2998 3433
intro 3434
= 174 478
imp 3436 89
all 3437
imp 3438 89
imp 3439 2331
all 3440
all 3441
* 2020 5
s 3443
= 875 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 51
= 17 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 89
imp 3442 3458
imp 3459 89
imp 3460 89
imp 890 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 2361 3469
all 3470
imp 894 2331
all 3472
all 3473
imp 3474 933
imp 3475 89
imp 3476 89
imp 890 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
ind 2361
spec 944 51 2385
mp 3485 3486 3487
imp 1409 2331
all 3489
all 3490
imp 3491 1511
imp 3492 89
imp 3493 89
imp 890 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
spec 56 51 2385
imp 1303 2331
all 3504
all 3505
imp 3506 1393
imp 3507 89
imp 3508 89
imp 890 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
* 117 51
s 3518
+ 3519 1
= 3520 1418
imp 3521 89
all 3522
imp 3523 89
+ 1423 3518
= 17 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
imp 3532 89
imp 3491 3533
imp 3534 89
imp 3535 89
imp 890 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3517 3544
all 3545
spec 1446 51 2385
spec 3546 1 3547
spec 3545 51 3548
mp 2361 3549 2385
subst 3502 1976 51 3503 3550
intro 3551
gen 3552
mp 3471 3488 3553
mp 2362 3435 3554
intro 3555
imp 2257 89
= 17 51
= 132 1
= 198 359
subst 313 17 51 2385 2873
refl 359
law 3562
subst 3560 51 17 3561 3563
= 1 233
refl 173
law 3566
subst 3565 173 117 2385 3567
subst 3559 173 359 3564 3568
mp 2291 2385 3569
intro 3570
= 580 1873
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
spec 2908 51 2927
+ 117 737
= 736 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 1803 2900
imp 3587 3588
+ 117 2472
= 2615 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
= 2615 2910
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 2917 3604
imp 3597 3605
all 3606
+ 132 2527
+ 117 2529
= 3608 3609
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
+ 117 2527
+ 17 2529
= 3617 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
= 3608 3618
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3625 3632
imp 3616 3633
all 3634
all 3635
spec 669 117 2385
spec 3636 17 3637
spec 3607 1 3638
spec 3589 51 3639
= 2416 3580
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 1803 3647
= 2471 3590
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 2917 3655
all 3656
spec 470 117 2385
spec 3657 1 3658
spec 3648 17 3659
= 117 864
imp 3661 89
all 3662
imp 3663 89
= 2416 2372
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3664 3671
imp 1572 3672
imp 1023 3673
imp 2401 3674
= 2471 2595
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 1943 3682
imp 1644 3683
imp 704 3684
imp 2458 3685
all 3686
+ 132 2529
= 2528 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 1943 3695
imp 1404 3696
imp 276 3697
imp 2515 3698
all 3699
all 3700
spec 1950 117 2385
spec 3701 17 3702
spec 3687 5 3703
spec 3675 1 3704
mp 1888 3705 2385
mp 276 3706 2886
mp 1404 3707 2385
mp 1943 3708 2385
mp 1932 3660 3709
mp 664 3640 3710
mp 1880 3711 2385
mp 3578 3579 3712
mp 2893 3713 2935
mp 2269 3714 2869
mp 3558 3571 3715
intro 3716
dne 3717
intro 3718
imp 3557 1943
imp 1943 3557
imp 3721 89
imp 3720 3722
spec 873 5 2385
mp 3720 2385 2385
intro 3725
intro 3726
mp 3723 3724 3727
intro 3728
dne 3729
mp 3557 3730 2385
mp 1943 3719 3731
mp 2301 2385 3732
intro 3733
= 1953 477
imp 3735 89
imp 370 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 366 3741
imp 3742 89
imp 1952 3743
imp 3744 89
imp 393 2433
imp 3745 3746
imp 3000 3747
imp 2400 3748
spec 2246 117 2385
spec 3749 5 3750
mp 2276 3751 2385
mp 2292 3752 2385
mp 2290 3753 2385
mp 2257 3754 2385
mp 2301 2385 3755
intro 3756
mp 3557 3734 3757
intro 3758
dne 3759
intro 3760
mp 2302 2385 3761
imp 868 2432
imp 3745 3763
imp 3000 3764
imp 2400 3765
spec 2252 117 2385
spec 3766 5 3767
mp 2276 3768 2385
mp 2292 3769 2385
mp 2290 3770 2385
mp 1943 3771 2385
mp 2300 2385 3772
intro 3773
dne 3774
intro 3775
mp 1943 3776 3731
mp 1880 2385 3777
intro 3778
= 117 389
imp 3780 89
all 3781
imp 3782 89
imp 3783 2424
imp 1572 3784
imp 1023 3785
imp 2401 3786
imp 2257 2480
imp 1644 3788
imp 704 3789
imp 2458 3790
all 3791
imp 2257 2537
imp 1404 3793
imp 276 3794
imp 2515 3795
all 3796
all 3797
spec 2264 117 2385
spec 3798 17 3799
spec 3792 5 3800
spec 3787 1 3801
mp 1888 3802 2385
mp 276 3803 2886
mp 1404 3804 2385
mp 2257 3805 2385
mp 1880 2385 3806
intro 3807
mp 3557 3779 3808
intro 3809
dne 3810
intro 3811
mp 2303 3762 3812
intro 3813
intro 3814
intro 3815
intro 3816
intro 3817
intro 3818
gen 3819
gen 3820
gen 3821
gen 3822
mp 2315 3556 3823
intro 3824
= 1795 2417
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
* 359 477
= 174 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 1542
all 3838
all 3839
s 2403
* 3841 5
s 3842
= 476 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 132
= 17 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
imp 3856 89
imp 3840 3857
imp 3858 89
imp 3859 89
imp 890 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 1839 1630
all 3869
all 3870
imp 3871 1860
imp 3872 89
imp 3873 89
imp 890 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 2480
imp 1839 2694
all 3884
all 3885
imp 3886 1860
imp 3887 89
imp 3888 89
imp 890 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 2537
all 3898
= 198 477
* 1343 5
+ 17 3901
* 1343 1
+ 51 3903
= 3902 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 1871 3911
all 3912
all 3913
imp 225 3914
imp 3900 3915
spec 1886 132 2385
spec 3916 117 3917
mp 2401 3918 2385
mp 1023 3919 2385
spec 3899 1 3920
spec 3883 5 3921
imp 708 1630
all 3923
all 3924
+ 478 1
= 3926 2336
imp 3927 89
all 3928
imp 3929 89
+ 2341 477
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 3938 89
imp 3925 3939
imp 3940 89
imp 3941 89
imp 890 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
= 1 849
= 849 1
* 3053 1
* 3053 5
= 3954 1
+ 55 55
+ 876 876
= 3957 1
+ 1 55
+ 5 876
= 3960 8
spec 56 1 2385
refl 3959
law 3963
subst 3961 55 1 3962 3964
+ 1 876
= 3957 3966
refl 3956
law 3968
subst 3967 55 1 3962 3969
subst 3958 3959 389 3965 3970
= 3953 3956
* 3061 1
+ 55 59
= 3973 3974
all 3975
spec 80 51 2385
spec 3976 51 3977
spec 3972 1 3978
subst 3955 3956 389 3971 3979
= 849 64
refl 371
law 3982
subst 3981 359 3053 3102 3983
subst 3952 3953 389 3980 3984
subst 3951 371 389 3985 3983
subst 2905 389 371 3986 2385
subst 3950 17 371 3987 2385
mp 3868 3922 3988
mp 3832 2385 3989
intro 3990
gen 3991
mp 2256 2385 3992
intro 3993
dne 3994
intro 3995
intro 3996
intro 3997
intro 3998
gen 3999
gen 4000
gen 4001
gen 4002
mp 2265 3825 4003
intro 4004
+ 132 2216
= 4006 2233
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
+ 2218 1750
+ 2216 1750
= 4015 1
= 1953 132
imp 4017 89
imp 370 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 366 4023
imp 4024 89
imp 1952 4025
imp 4026 89
= 864 117
imp 4027 4028
spec 1968 17 2385
= 17 359
imp 4031 89
spec 2200 17 2385
mp 2656 4033 2385
mp 4032 4034 2385
mp 3664 4030 4035
spec 4029 5 4036
mp 2677 4037 2385
= 4015 864
refl 5
law 4040
subst 333 5 864 2385 4041
+ 1 389
+ 1 4043
+ 51 4044
+ 51 4045
+ 51 4046
* 359 864
+ 4048 51
* 359 850
+ 4050 51
= 1 4051
= 4051 1
+ 4046 51
+ 5 5
+ 5 4055
+ 5 4056
+ 51 4057
+ 51 4058
+ 4059 51
= 4060 1
+ 4045 51
+ 51 4062
+ 4058 51
+ 51 4064
= 4065 221
= 4064 1
+ 4044 51
+ 51 4068
+ 4057 51
+ 51 4070
= 4071 221
= 4070 1
+ 51 4043
+ 1 4074
+ 5 221
= 4076 3063
spec 34 1 2385
spec 33 51 4078
spec 4077 4043 4079
+ 4043 51
+ 1 4081
+ 4056 51
+ 5 4083
= 4084 8
= 4083 1
+ 51 389
+ 1 4087
spec 4077 389 4079
+ 389 51
+ 1 4090
+ 4055 51
+ 5 4092
= 4093 8
= 4092 1
+ 1 221
spec 4077 1 4079
+ 1 3222
+ 5 51
+ 5 4099
= 4100 8
spec 15 1 2385
spec 14 51 4102
refl 4098
law 4104
subst 4101 3222 221 4103 4105
+ 4055 1
+ 5 8
= 4107 4108
spec 23 1 2385
spec 22 1 4110
spec 4109 51 4111
subst 4095 4098 4096 4106 4112
subst 4095 4096 4087 4097 4113
refl 4091
law 4115
subst 4094 4090 4087 4114 4116
+ 4056 1
+ 5 4107
= 4118 4119
spec 22 389 4110
spec 4120 51 4121
subst 4086 4091 4088 4117 4122
subst 4086 4088 4074 4089 4123
refl 4082
law 4125
subst 4085 4081 4074 4124 4126
+ 4057 1
+ 5 4118
= 4128 4129
spec 22 4043 4110
spec 4130 51 4131
subst 4073 4082 4075 4127 4132
subst 4073 4075 4045 4080 4133
refl 4069
law 4135
subst 4072 4068 4045 4134 4136
+ 4058 1
+ 51 4128
= 4138 4139
spec 3065 4044 3066
spec 4140 51 4141
subst 4067 4069 4046 4137 4142
refl 4063
law 4144
subst 4066 4062 4046 4143 4145
+ 4059 1
+ 51 4138
= 4147 4148
spec 3065 4045 3066
spec 4149 51 4150
subst 4061 4063 4047 4146 4151
= 4051 3222
= 4050 1
* 3053 4087
+ 51 4055
* 3053 4156
= 4157 1
+ 4087 4087
+ 4156 4156
= 4160 1
+ 389 4087
+ 51 4162
+ 4055 4156
+ 51 4164
= 4165 221
= 4164 1
+ 1 4088
+ 5 4156
+ 5 4169
= 4170 8
refl 4168
law 4172
subst 4171 4088 4074 4089 4173
spec 4109 4087 4111
subst 4167 4168 4075 4174 4175
subst 4167 4075 4045 4080 4176
refl 4163
law 4178
subst 4166 4162 4045 4177 4179
+ 4156 1
+ 51 4107
= 4181 4182
spec 3065 389 3066
spec 4183 4087 4184
subst 4161 4163 4046 4180 4185
* 51 4087
+ 4187 4187
* 51 4156
+ 4189 4189
= 4190 1
+ 4087 4187
+ 4156 4189
= 4193 4181
= 4189 1
* 51 389
+ 1976 4196
* 51 4055
+ 1976 4198
= 4199 1
+ 51 4196
+ 51 4198
= 4202 221
= 4198 1
* 51 8
+ 876 55
= 4205 4206
all 4207
spec 74 51 2385
spec 4208 1 4209
spec 4207 1 4210
subst 4204 3956 389 3971 4211
refl 4201
law 4213
subst 4203 4196 389 4212 4214
+ 1 4198
= 4199 4216
refl 4197
law 4218
subst 4217 1976 51 3503 4219
subst 4200 4201 4087 4215 4220
* 51 221
+ 1976 55
= 4222 4223
spec 4208 51 4209
spec 4224 389 4225
subst 4195 4197 4087 4221 4226
refl 4192
law 4228
subst 4194 4187 4087 4227 4229
+ 1 4189
= 4190 4231
refl 4188
law 4233
subst 4232 4187 4087 4227 4234
subst 4191 4192 4159 4230 4235
spec 3972 4087 3978
subst 4158 4188 4159 4236 4237
subst 4158 4159 4046 4186 4238
* 3053 864
* 3053 850
= 4241 3953
= 850 1
= 850 3222
refl 864
law 4245
subst 4244 371 389 3985 4246
subst 4243 4090 4087 4114 4247
refl 4240
law 4249
subst 4242 864 4087 4248 4250
* 1 850
= 4050 4252
refl 4048
law 4254
subst 4253 359 3053 3102 4255
subst 4154 4240 4155 4251 4256
subst 4154 4155 4046 4239 4257
refl 4049
law 4259
subst 4153 4048 4046 4258 4260
subst 4053 4054 4047 4152 4261
subst 4052 4049 4047 4262 4260
+ 4044 3054
+ 4057 3054
= 4265 1
+ 51 4074
+ 51 4267
+ 1 4268
+ 51 4056
+ 51 4270
+ 51 4271
+ 5 4272
= 4273 1
+ 1 4267
+ 51 4275
+ 5 4271
+ 51 4277
= 4278 221
= 4277 1
+ 51 4075
+ 5 4270
+ 51 4282
= 4283 221
refl 4281
law 4285
subst 4284 4075 4045 4080 4286
spec 4077 4074 4079
subst 4280 4281 4046 4287 4288
refl 4276
law 4290
subst 4279 4275 4046 4289 4291
spec 4077 4267 4079
subst 4274 4276 4047 4292 4293
+ 4043 3054
+ 1 4295
+ 4056 3054
+ 5 4297
= 4298 8
= 4297 1
+ 51 4087
+ 51 4301
+ 1 4302
+ 51 4156
+ 51 4304
+ 5 4305
= 4306 1
+ 1 4301
+ 51 4308
+ 5 4304
+ 51 4310
= 4311 221
= 4310 1
+ 51 4088
+ 51 4169
= 4315 221
refl 4314
law 4317
subst 4316 4088 4074 4089 4318
spec 4077 4087 4079
subst 4313 4314 4267 4319 4320
refl 4309
law 4322
subst 4312 4308 4267 4321 4323
spec 4077 4301 4079
subst 4307 4309 4268 4324 4325
+ 389 3054
+ 1 4327
+ 4055 3054
+ 5 4329
= 4330 8
= 4329 1
+ 51 3059
+ 1 4333
+ 51 3061
+ 51 4335
+ 5 4336
= 4337 1
+ 1 3059
+ 51 4339
+ 5 4335
+ 51 4341
= 4342 221
= 4341 1
+ 51 4096
+ 5 3061
+ 51 4346
= 4347 221
refl 4345
law 4349
subst 4348 4096 4087 4097 4350
spec 4077 221 4079
subst 4344 4345 4301 4351 4352
refl 4340
law 4354
subst 4343 4339 4301 4353 4355
spec 4077 3059 4079
subst 4338 4340 4302 4356 4357
+ 1 3054
+ 1 4359
+ 5 3054
+ 5 4361
= 4362 8
= 4361 1
+ 1 3053
+ 51 4365
+ 5 3053
+ 51 4367
= 4368 221
= 4367 1
+ 51 3222
+ 51 4099
= 4372 221
refl 4371
law 4374
subst 4373 3222 221 4103 4375
spec 4077 51 4079
subst 4370 4371 3059 4376 4377
refl 4366
law 4379
subst 4369 4365 3059 4378 4380
spec 4077 3053 4079
subst 4364 4366 4333 4381 4382
refl 4360
law 4384
subst 4363 4359 4333 4383 4385
spec 4109 3054 4111
subst 4332 4360 4334 4386 4387
subst 4332 4334 4302 4358 4388
refl 4328
law 4390
subst 4331 4327 4302 4389 4391
spec 4120 3054 4121
subst 4300 4328 4303 4392 4393
subst 4300 4303 4268 4326 4394
refl 4296
law 4396
subst 4299 4295 4268 4395 4397
spec 4130 3054 4131
subst 4266 4296 4269 4398 4399
subst 4266 4269 4047 4294 4400
+ 4044 1750
+ 4057 1750
= 4403 4128
refl 4402
law 4405
subst 4404 1750 3054 3107 4406
+ 1 1750
= 4015 4408
= 2216 1
* 3186 1
* 3186 5
= 4412 1
* 3054 1
+ 55 4414
* 3054 5
+ 876 4416
= 4417 1
+ 1 4414
+ 5 4416
= 4420 8
= 4416 1
+ 55 3953
+ 876 3954
= 4424 1
+ 1 3953
+ 5 3954
= 4427 8
refl 4426
law 4429
subst 4428 3953 389 3980 4430
+ 1 3954
= 4424 4432
refl 4423
law 4434
subst 4433 55 1 3962 4435
subst 4425 4426 4043 4431 4436
= 4414 4423
spec 3976 3053 3977
spec 4438 1 4439
subst 4422 4423 4043 4437 4440
refl 4419
law 4442
subst 4421 4414 4043 4441 4443
+ 1 4416
= 4417 4445
refl 4415
law 4447
subst 4446 55 1 3962 4448
subst 4418 4419 4044 4444 4449
= 4411 4415
spec 3976 3054 3977
spec 4451 1 4452
subst 4413 4415 4044 4450 4453
= 2216 64
refl 2218
law 4456
subst 4455 2215 3186 3220 4457
subst 4410 4411 4044 4454 4458
refl 4014
law 4460
subst 4409 2218 4044 4459 4461
subst 4016 4402 4264 4407 4462
subst 4016 4264 4047 4401 4463
subst 4016 4047 4049 4263 4464
subst 4039 864 5 4042 4465
subst 4016 850 17 4038 4466
* 2215 117
+ 4468 17
+ 4469 2216
= 4470 3139
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
all 4477
spec 2211 2215 2385
spec 4478 1 4479
spec 4477 1750 4480
subst 3179 4014 17 4467 4481
mp 4013 2385 4482
intro 4483
gen 4484
mp 867 2385 4485
intro 4486
dne 4487
intro 4488
intro 4489
intro 4490
intro 4491
gen 4492
gen 4493
mp 2253 4005 4494
intro 4495
= 51 1750
= 875 1750
imp 4498 89
all 4499
imp 4500 89
spec 2861 1750 2862
+ 359 51
= 4503 1750
spec 4499 51 2385
= 4503 1
= 4503 3222
refl 4503
law 4508
subst 4507 359 3053 3102 4509
subst 4506 3057 3054 3068 4510
subst 4506 3054 1750 3108 4511
mp 4504 4505 4512
intro 4513
mp 4501 4502 4514
= 875 2215
imp 4516 89
all 4517
imp 4518 89
+ 51 2216
= 4520 2233
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
= 4520 3139
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 3150 2859
imp 4519 4535
imp 4534 4536
spec 3168 51 3169
spec 4537 1750 4538
+ 117 2218
= 4520 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
+ 132 2218
= 4520 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
= 4006 3139
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 4534
imp 4555 4563
imp 3160 4534
imp 4547 4565
all 4566
= 4006 4540
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 3160 4562
imp 4574 4575
all 4576
all 4577
spec 669 2215 2385
spec 4578 51 4579
spec 4567 5 4580
spec 4564 1750 4581
= 3172 4548
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4562 4589
= 3172 4540
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 3160 4597
all 4598
spec 470 2215 2385
spec 4599 5 4600
spec 4590 51 4601
= 1953 117
imp 4603 89
imp 370 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 366 4609
imp 4610 89
imp 1952 4611
imp 4612 89
= 4006 2219
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 393 4620
imp 4613 4621
imp 4032 4622
imp 2656 4623
spec 2231 5 2385
spec 4624 1 4625
mp 2177 4626 2385
mp 2214 4627 2385
mp 1964 4628 2385
mp 393 4629 2385
mp 2226 4602 4630
mp 4547 4582 4631
mp 2240 4632 2385
mp 4527 4539 4633
+ 359 359
= 4635 2215
spec 4517 359 2385
= 4635 1
+ 3053 3053
spec 3060 3053 3067
+ 3053 359
= 4641 3058
refl 4641
law 4643
subst 4642 359 3053 3102 4644
+ 1 359
= 4635 4646
refl 4635
law 4648
subst 4647 359 3053 3102 4649
subst 4638 4641 4639 4645 4650
subst 4638 4639 3186 4640 4651
subst 4638 3186 2215 3221 4652
mp 4636 4637 4653
intro 4654
mp 4519 4634 4655
mp 3126 4656 3246
mp 4497 4515 4657
intro 4658
intro 4659
intro 4660
intro 4661
intro 4662
gen 4663
gen 4664
mp 2247 4496 4665
intro 4666
= 3172 2219
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
+ 2218 51
+ 2216 51
= 4676 1
= 4676 864
subst 333 5 389 2385 4041
* 359 389
+ 4680 51
* 359 4055
+ 4682 51
= 1 4683
= 4683 1
= 4683 3222
= 4682 1
* 3053 389
* 3053 4055
= 4689 1
+ 389 389
spec 4109 389 4111
+ 4196 4196
+ 4198 4198
= 4694 1
+ 389 4196
+ 4055 4198
= 4697 4107
refl 4696
law 4699
subst 4698 4196 389 4212 4700
= 4694 4216
refl 4693
law 4703
subst 4702 4196 389 4212 4704
subst 4695 4696 4691 4701 4705
spec 3972 389 3978
subst 4690 4693 4691 4706 4707
subst 4690 4691 4044 4692 4708
* 1 4055
= 4682 4710
refl 4680
law 4712
subst 4711 359 3053 3102 4713
subst 4687 4688 4044 4709 4714
refl 4681
law 4716
subst 4686 4680 4044 4715 4717
subst 4685 4068 4045 4134 4718
subst 4684 4681 4045 4719 4717
= 4676 3222
refl 4675
law 4722
subst 4721 2218 4044 4459 4723
subst 4677 4068 4045 4134 4724
subst 4677 4045 4681 4720 4725
subst 4678 389 5 4679 4726
subst 4677 850 17 4038 4727
spec 4477 51 4480
subst 4674 4675 17 4728 4729
mp 4620 2385 4730
intro 4731
gen 4732
mp 392 2385 4733
intro 4734
dne 4735
intro 4736
intro 4737
intro 4738
intro 4739
gen 4740
gen 4741
mp 2232 4667 4742
intro 4743
* 117 0
+ 1100 4745
+ 5 315
= 4746 4747
imp 4748 89
all 4749
imp 4750 89
spec 2207 0 2385
* 17 0
+ 256 4753
+ 1 69
= 4754 4755
spec 4749 5 2385
= 4746 1
* 5 17
+ 1 4759
+ 5 281
= 1 4761
= 4761 8
= 315 1573
spec 66 17 2385
spec 4764 5 4765
refl 4755
law 4767
subst 4763 69 4759 4766 4768
subst 4762 4755 4760 4769 4768
+ 4760 0
add0 4760
law 4772
+ 4760 4753
+ 5 1781
+ 4775 4745
+ 4775 1
= 4776 4777
mul0 17
law 4779
refl 4774
law 4781
subst 4778 4753 0 4780 4782
+ 1 4745
= 4746 4784
= 1100 1
+ 4759 1
+ 1781 1
+ 1 1781
= 4788 4789
spec 15 4759 2385
spec 4790 1 4791
= 1100 13
refl 256
law 4794
subst 4793 69 4759 4766 4795
subst 4786 4787 4760 4792 4796
refl 4754
law 4798
subst 4785 256 4760 4797 4799
subst 4758 4774 4771 4783 4800
subst 4758 4771 4760 4773 4801
subst 4758 4760 4755 4770 4802
mp 4756 4757 4803
intro 4804
mp 4751 4752 4805
intro 4806
gen 4807
gen 4808
gen 4809
mp 2212 4744 4810
intro 4811
spec 873 1 2385
mp 869 2385 2385
intro 4814
intro 4815
mp 872 4813 4816
intro 4817
dne 4818
= 359 51
imp 4820 89
mp 2048 2385 2385
intro 4822
intro 4823
mp 2050 2385 4824
intro 4825
dne 4826
spec 2047 359 4827
spec 402 1 2385
mp 398 2385 2385
intro 4830
intro 4831
mp 401 4829 4832
intro 4833
dne 4834
mp 393 4835 2385
mp 397 4828 4836
= 51 359
spec 2861 359 2862
mp 2186 2385 2385
intro 4840
intro 4841
mp 2196 2385 4842
intro 4843
dne 4844
mp 2186 4839 4845
subst 2191 359 51 2385 3563
mp 4838 4846 4847
intro 4848
mp 4821 4837 4849
subst 2191 359 1 4850 3563
mp 2191 2385 4851
intro 4852
mp 840 4819 4853
intro 4854
intro 4855
gen 4856
mp 2201 4812 4857
intro 4858
= 8 51
imp 4860 89
all 4861
imp 4862 89
imp 2190 89
imp 4863 4864
imp 2044 4865
all 4866
* 359 359
= 3035 4868
imp 4869 89
all 4870
imp 4871 89
= 3035 1990
imp 4873 89
all 4874
imp 4875 89
imp 209 4864
imp 2044 4877
all 4878
imp 4879 2197
imp 4876 4880
imp 2186 4881
spec 2181 359 2385
spec 4882 51 4883
+ 359 0
= 4885 359
spec 2184 0 2385
= 4885 1
subst 2191 359 3053 3102 3563
= 4885 3112
refl 4885
law 4891
subst 4890 359 3053 3102 4892
subst 4888 3072 3053 3076 4893
subst 4888 3053 359 4889 4894
mp 4886 4887 4895
intro 4896
mp 2186 4884 4897
= 3182 4868
spec 4870 51 2385
= 1 4868
= 4868 1
* 3053 3053
= 4903 1
* 51 3053
+ 4905 4905
= 4906 1
+ 3053 4905
= 4908 3058
= 4905 1
+ 1976 1976
= 4911 1
+ 51 1976
= 4913 221
refl 4913
law 4915
subst 4914 1976 51 3503 4916
+ 1 1976
= 4911 4918
refl 4911
law 4920
subst 4919 1976 51 3503 4921
subst 4912 4913 3053 4917 4922
spec 4224 51 4225
subst 4910 4911 3053 4923 4924
refl 4908
law 4926
subst 4909 4905 3053 4925 4927
+ 1 4905
= 4906 4929
refl 4906
law 4931
subst 4930 4905 3053 4925 4932
subst 4907 4908 4639 4928 4933
spec 3972 3053 3978
subst 4904 4906 4639 4934 4935
subst 4904 4639 3186 4640 4936
* 3053 359
= 4938 3953
refl 4938
law 4940
subst 4939 359 3053 3102 4941
* 1 359
= 4868 4943
refl 4868
law 4945
subst 4944 359 3053 3102 4946
subst 4902 4938 4903 4942 4947
subst 4902 4903 3186 4937 4948
subst 4901 4868 3186 4949 4946
subst 3185 3186 4868 4950 3227
mp 4899 4900 4951
intro 4952
mp 4872 4898 4953
= 875 51
imp 4955 89
all 4956
imp 4957 89
spec 186 51 2385
imp 113 2044
imp 2061 4960
all 4961
spec 130 359 2385
spec 4962 1 4963
spec 4961 51 4964
mp 2044 4965 2385
mp 4863 4966 2385
mp 4958 4959 4967
intro 4968
intro 4969
intro 4970
gen 4971
mp 4867 4954 4972
mp 2197 4859 4973
intro 4974
= 1996 132
imp 4976 89
all 4977
imp 4978 89
= 476 1990
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4979 4984
imp 4985 89
imp 4986 113
all 4987
imp 4988 2168
imp 2044 4989
all 4990
imp 4991 89
imp 2061 4992
imp 4993 89
imp 2177 4994
imp 4994 2177
imp 4996 89
imp 4995 4997
spec 2166 5 2385
mp 4996 2385 2385
intro 5000
intro 5001
mp 4998 4999 5002
intro 5003
dne 5004
mp 2061 2385 2385
imp 1148 89
imp 965 5007
imp 2044 5008
spec 5009 1 2385
mp 2044 5010 2385
= 498 5
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5016 965
spec 1986 5 2385
spec 5017 1 5018
imp 4986 89
all 5020
spec 2037 17 2385
= 476 132
imp 5023 89
all 5024
imp 5025 89
spec 186 117 2385
* 233 233
+ 5028 1
= 5029 132
imp 5030 89
all 5031
imp 5032 89
= 476 5028
imp 5034 89
all 5035
imp 5036 89
* 475 475
= 3926 5038
imp 5039 89
all 5040
imp 5041 89
+ 5038 1
= 5043 5
imp 5044 89
all 5045
imp 5046 89
= 3926 5
imp 5048 89
all 5049
imp 5050 89
imp 5047 5051
imp 5042 5052
+ 1405 1
= 5054 17
imp 5055 89
all 5056
imp 5057 89
= 5054 5
imp 5059 89
all 5060
imp 5061 89
imp 113 5062
imp 5058 5063
all 5064
* 173 173
spec 130 233 2385
spec 5065 5066 5067
spec 5053 117 5068
mp 5037 5069 2385
= 5029 1004
imp 5071 89
all 5072
imp 5073 89
= 5043 1821
imp 5075 89
all 5076
imp 5077 89
= 2133 5
imp 5079 89
all 5080
imp 5081 89
imp 5082 5047
imp 5078 5083
* 478 478
+ 5085 1
= 5086 17
imp 5087 89
all 5088
imp 5089 89
= 5086 5
imp 5091 89
all 5092
imp 5093 89
imp 113 5094
imp 5090 5095
all 5096
* 1 1
spec 130 5066 2385
spec 5097 5098 5099
spec 5084 117 5100
= 476 17
imp 5102 89
all 5103
imp 5104 89
= 5043 69
imp 5106 89
all 5107
imp 5108 89
imp 2933 5109
imp 5105 5110
= 3926 117
imp 5112 89
all 5113
imp 5114 89
* 478 17
+ 5116 1
= 5117 153
imp 5118 89
all 5119
imp 5120 89
imp 113 5121
imp 5115 5122
all 5123
= 5054 117
imp 5125 89
all 5126
imp 5127 89
* 1405 17
+ 5129 1
= 5130 153
imp 5131 89
all 5132
imp 5133 89
imp 113 5134
imp 5128 5135
all 5136
all 5137
spec 162 173 2385
spec 5138 1 5139
spec 5124 173 5140
spec 5111 1 5141
= 498 17
imp 5143 89
all 5144
imp 5145 89
imp 126 2933
imp 2070 5147
= 3926 17
imp 5149 89
all 5150
imp 5151 89
imp 113 5051
imp 5152 5153
all 5154
spec 130 173 2385
spec 5155 5 5156
spec 5148 1 5157
mp 5146 5158 2385
= 1996 477
imp 5160 89
all 5161
imp 5162 89
= 3926 1990
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5163 5168
imp 5169 89
imp 5170 126
spec 5171 1 2385
mp 4986 5172 2385
mp 113 5159 5173
mp 5015 5142 5174
mp 5015 5175 5174
mp 5074 5101 5176
mp 4979 2385 2385
intro 5178
intro 5179
mp 4985 2385 5180
intro 5181
dne 5182
mp 4979 5177 5183
mp 5033 5070 5184
mp 5026 5027 5185
mp 89 2385 5186
intro 5187
gen 5188
mp 5021 5022 5189
intro 5190
dne 5191
intro 5192
mp 1984 5019 5193
mp 209 5011 5194
mp 1075 5195 2385
intro 5196
intro 5197
intro 5198
gen 5199
mp 4991 5006 5200
intro 5201
mp 4994 5005 5202
intro 5203
intro 5204
intro 5205
gen 5206
gen 5207
mp 2182 4975 5208
intro 5209
mp 2044 2385 2385
intro 5211
intro 5212
mp 2050 2385 5213
intro 5214
dne 5215
mp 2044 2385 5216
imp 2148 89
all 5218
spec 2037 5 2385
imp 5015 2052
imp 2650 5221
imp 421 5222
spec 2065 5 2385
spec 5223 17 5224
mp 794 5225 2385
mp 2061 5226 2385
= 498 173
imp 5228 89
all 5229
imp 5230 89
imp 191 5015
imp 5231 5232
imp 113 2933
imp 5105 5234
all 5235
spec 130 6 2385
spec 5236 198 5237
spec 5233 17 5238
= 498 6
imp 5240 89
all 5241
imp 5242 89
imp 126 5243
spec 180 5 2385
spec 5244 1 5245
imp 4986 126
spec 5247 1 2385
mp 2148 5248 2385
mp 113 5246 5249
mp 178 5239 5250
imp 4986 280
spec 2095 17 2385
mp 2650 2385 2385
intro 5254
intro 5255
mp 2655 2385 5256
intro 5257
dne 5258
mp 2650 5253 5259
spec 5252 1 5260
mp 2148 5261 2385
mp 255 5251 5262
mp 642 5227 5263
mp 2656 5264 2385
mp 89 2385 5265
intro 5266
gen 5267
mp 5219 5220 5268
intro 5269
dne 5270
intro 5271
intro 5272
intro 5273
gen 5274
mp 2158 5217 5275
intro 5276
intro 5277
mp 2162 2385 5278
spec 2131 1 2385
mp 2044 5280 2385
mp 2052 5281 2385
imp 5170 113
all 5283
imp 5284 5007
imp 2044 5285
spec 5286 1 2385
imp 2860 2044
imp 225 5288
spec 215 51 2385
spec 5289 1 5290
spec 2853 1 2854
spec 102 1 2385
mp 102 5292 5293
imp 270 89
spec 2119 1 2385
spec 2118 17 5296
= 64 17
spec 1073 5 2385
= 4759 1
= 1 69
* 1 17
= 70 5302
spec 66 5 2385
spec 5303 1 5304
refl 59
law 5306
subst 5301 59 64 5305 5307
subst 5300 59 17 2385 5308
mp 5298 5299 5309
intro 5310
mp 1075 5297 5311
spec 2938 17 2943
spec 107 51 2385
mp 366 5313 5314
mp 2650 5315 2385
mp 276 2846 5316
mp 2841 5317 2874
intro 5318
mp 5295 5312 5319
subst 196 0 1 2385 2882
mp 196 5320 5321
intro 5322
mp 2843 5294 5323
mp 225 5291 5324
= 5 17
imp 5015 520
spec 194 5 2385
spec 5327 17 5328
mp 642 5329 2385
= 70 17
refl 1
law 5332
subst 361 1 51 2385 5333
spec 53 5 2385
subst 5331 51 1 5334 5335
subst 5301 59 5 5336 5307
subst 519 59 17 2385 5337
mp 5326 5330 5338
intro 5339
subst 384 51 1 2385 2876
mp 384 5340 5341
intro 5342
mp 2860 5325 5343
mp 2044 5287 5344
= 2133 132
imp 5346 89
all 5347
imp 5348 89
+ 1747 1
= 5350 477
imp 5351 89
all 5352
imp 5353 89
imp 5354 5171
= 2133 734
imp 5356 89
all 5357
imp 5358 89
= 1996 734
imp 5360 89
all 5361
imp 5362 89
= 5054 1990
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5363 5368
imp 5369 89
imp 5370 113
imp 5359 5371
all 5372
spec 2152 117 2385
spec 5373 5 5374
spec 5355 1 5375
all 284
imp 5377 89
= 2133 281
imp 5379 89
all 5380
imp 5381 89
= 5350 503
imp 5383 89
all 5384
imp 5385 89
+ 503 1
= 5387 5
imp 5388 89
all 5389
imp 5390 89
= 5350 5
imp 5392 89
all 5393
imp 5394 89
imp 5391 5395
imp 5386 5396
* 132 132
+ 5398 1
= 5399 17
imp 5400 89
all 5401
imp 5402 89
= 5399 5
imp 5404 89
all 5405
imp 5406 89
imp 113 5407
imp 5403 5408
all 5409
spec 130 1004 2385
spec 5410 69 5411
spec 5397 117 5412
= 25 17
imp 5414 89
all 5415
imp 5416 89
= 118 132
imp 5418 89
all 5419
imp 5420 89
= 5350 448
imp 5422 89
all 5423
imp 5424 89
imp 126 5425
imp 5421 5426
= 133 477
imp 5428 89
all 5429
imp 5430 89
= 152 568
imp 5432 89
all 5433
imp 5434 89
imp 113 5435
imp 5431 5436
all 5437
+ 477 1
= 5439 117
imp 5440 89
all 5441
imp 5442 89
* 477 17
+ 5444 1
= 5445 153
imp 5446 89
all 5447
imp 5448 89
imp 113 5449
imp 5443 5450
all 5451
all 5452
spec 162 5 2385
spec 5453 17 5454
spec 5438 5 5455
spec 5427 5 5456
imp 122 89
imp 1256 89
imp 5459 1027
spec 211 17 2385
spec 5460 5 5461
mp 5458 5462 2385
mp 1038 5457 5463
spec 97 5 2385
mp 5417 5464 5465
mp 5382 5413 5466
= 69 117
= 281 1
imp 5469 5391
spec 115 69 2385
spec 5470 117 5471
mp 5468 5472 2385
mp 5378 5467 5473
mp 5349 5376 5474
mp 4986 5475 2385
intro 5476
gen 5477
mp 4988 5345 5478
mp 1075 5479 5311
mp 89 2385 5480
intro 5481
all 5247
spec 5286 5 2385
mp 2061 5484 2385
= 5350 132
imp 5486 89
all 5487
imp 5488 89
= 5399 477
imp 5490 89
all 5491
imp 5492 89
imp 5170 1256
imp 5493 5494
spec 5373 17 5374
spec 5495 1 5496
= 5350 281
imp 5498 89
all 5499
imp 5500 89
= 5399 503
imp 5502 89
all 5503
imp 5504 89
imp 5391 5407
imp 5505 5506
* 477 477
+ 5508 1
= 5509 17
imp 5510 89
all 5511
imp 5512 89
= 5509 5
imp 5514 89
all 5515
imp 5516 89
imp 113 5517
imp 5513 5518
all 5519
spec 130 1821 2385
spec 5520 69 5521
spec 5507 117 5522
= 118 117
imp 5524 89
all 5525
imp 5526 89
= 133 132
imp 5528 89
all 5529
imp 5530 89
= 5399 448
imp 5532 89
all 5533
imp 5534 89
imp 1256 5535
imp 5531 5536
= 5439 477
imp 5538 89
all 5539
imp 5540 89
= 5445 568
imp 5542 89
all 5543
imp 5544 89
imp 113 5545
imp 5541 5546
all 5547
+ 734 1
= 5549 117
imp 5550 89
all 5551
imp 5552 89
* 734 17
+ 5554 1
= 5555 153
imp 5556 89
all 5557
imp 5558 89
imp 113 5559
imp 5553 5560
all 5561
all 5562
spec 162 17 2385
spec 5563 17 5564
spec 5548 17 5565
spec 5537 5 5566
spec 97 17 2385
mp 5527 5567 5568
mp 122 5569 2385
mp 5501 5523 5570
mp 5378 5571 5473
mp 5489 5497 5572
mp 4986 5573 2385
intro 5574
gen 5575
mp 5483 5485 5576
mp 794 5577 2385
mp 89 2385 5578
intro 5579
mp 205 5482 5580
intro 5581
dne 5582
mp 89 2385 5583
intro 5584
gen 5585
mp 968 2385 5586
intro 5587
dne 5588
intro 5589
mp 338 2385 2385
intro 5591
intro 5592
mp 2122 2385 5593
intro 5594
dne 5595
mp 338 5590 5596
intro 5597
mp 2122 2385 5213
intro 5599
dne 5600
mp 2044 5598 5601
intro 5602
mp 2123 2385 2385
intro 5604
intro 5605
mp 2125 2385 5606
intro 5607
dne 5608
mp 2123 5603 5609
intro 5610
mp 969 2385 2385
intro 5612
intro 5613
mp 2125 2385 5614
intro 5615
dne 5616
mp 969 5611 5617
intro 5618
mp 2126 5619 2385
mp 89 2385 5620
intro 5621
gen 5622
mp 2128 5282 5623
intro 5624
dne 5625
intro 5626
dne 5627
intro 5628
mp 2158 2385 2385
intro 5630
intro 5631
mp 2160 2385 5632
intro 5633
dne 5634
mp 2158 5629 5635
intro 5636
mp 2160 2385 5213
intro 5638
dne 5639
mp 2044 5637 5640
intro 5641
mp 2161 5642 2385
intro 5643
mp 2163 5279 5644
intro 5645
gen 5646
mp 2167 5210 5647
intro 5648
spec 1986 1 2385
spec 1985 5 5650
= 498 117
imp 5652 89
all 5653
imp 5654 89
spec 186 17 2385
+ 1990 1
= 5657 117
imp 5658 89
all 5659
imp 5660 89
= 476 5066
imp 5662 89
all 5663
imp 5664 89
+ 5066 1
= 5666 5
imp 5667 89
all 5668
imp 5669 89
imp 5670 2933
imp 5665 5671
* 198 198
spec 5155 5673 5156
spec 5672 17 5674
mp 2145 2385 2385
intro 5676
intro 5677
mp 2147 2385 5678
intro 5679
dne 5680
mp 2145 5675 5681
= 5657 1821
imp 5683 89
all 5684
imp 5685 89
= 5666 1747
imp 5687 89
all 5688
imp 5689 89
imp 5395 5670
imp 5690 5691
= 5029 17
imp 5693 89
all 5694
imp 5695 89
= 5029 5
imp 5697 89
all 5698
imp 5699 89
imp 113 5700
imp 5696 5701
all 5702
spec 130 5673 2385
spec 5703 1004 5704
spec 5692 17 5705
= 5666 153
imp 5707 89
all 5708
imp 5709 89
imp 191 5710
imp 642 5711
* 233 17
+ 5713 1
= 5714 448
imp 5715 89
all 5716
imp 5717 89
imp 113 5718
imp 2893 5719
all 5720
* 475 17
+ 5722 1
= 5723 153
imp 5724 89
all 5725
imp 5726 89
imp 113 5727
imp 2070 5728
all 5729
all 5730
spec 162 198 2385
spec 5731 5 5732
spec 5721 198 5733
spec 5712 5 5734
mp 338 5735 2385
mp 338 5736 2385
mp 5686 5706 5737
mp 2137 5738 2385
mp 5661 5682 5739
mp 5655 5656 5740
intro 5741
mp 2121 5651 5742
intro 5743
intro 5744
gen 5745
gen 5746
gen 5747
mp 2153 5649 5748
intro 5749
spec 2108 1 2385
mp 2044 5751 2385
mp 2052 5752 2385
imp 255 89
imp 2044 5754
imp 5755 89
imp 5756 89
imp 1075 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
spec 5760 1 2385
spec 2118 5 5296
mp 969 5764 2385
= 0 5
spec 2844 5 2845
spec 2938 5 2943
mp 366 5768 5314
mp 2061 5769 2385
mp 303 5767 5770
subst 333 5 0 2385 4041
mp 5766 5771 5772
intro 5773
mp 2116 5765 5774
mp 196 5775 5321
intro 5776
mp 2843 5294 5777
mp 225 5291 5778
mp 384 2385 5341
intro 5780
mp 2860 5779 5781
mp 2044 2385 5782
spec 215 1 2385
spec 214 5 5784
spec 565 1 2385
spec 564 5 5786
mp 969 5787 2385
mp 2116 5788 5774
mp 209 5785 5789
mp 2097 5790 2385
mp 338 5783 5791
intro 5792
mp 2123 5612 5793
intro 5794
mp 2126 5763 5795
intro 5796
intro 5797
mp 2097 2385 2385
intro 5799
intro 5800
mp 2099 2385 5801
intro 5802
dne 5803
mp 2097 5798 5804
intro 5805
mp 2045 2385 2385
intro 5807
intro 5808
mp 2099 2385 5809
intro 5810
dne 5811
mp 2045 5806 5812
intro 5813
mp 2100 2385 2385
intro 5815
intro 5816
mp 2102 2385 5817
intro 5818
dne 5819
mp 2100 5814 5820
intro 5821
mp 2102 2385 5614
intro 5823
dne 5824
mp 969 5822 5825
intro 5826
mp 2103 5827 2385
mp 5762 2385 5828
intro 5829
gen 5830
mp 2105 5753 5831
intro 5832
dne 5833
intro 5834
intro 5835
gen 5836
mp 2132 5750 5837
intro 5838
spec 2114 1 2385
subst 969 5 0 2385 2385
mp 2113 5840 5841
mp 196 2385 5842
intro 5843
intro 5844
intro 5845
gen 5846
gen 5847
mp 2120 5839 5848
intro 5849
spec 49 1 2385
= 1 681
refl 48
law 5853
subst 5852 48 5 2385 5854
subst 519 48 0 5851 5855
mp 271 2385 5856
intro 5857
gen 5858
mp 2112 2385 5859
intro 5860
dne 5861
intro 5862
gen 5863
mp 2115 5850 5864
intro 5865
imp 333 89
imp 5867 89
imp 2045 5868
imp 5869 89
imp 5870 89
imp 1075 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
spec 5874 1 2385
mp 2097 5807 2385
intro 5878
mp 2100 5612 5879
intro 5880
mp 2103 5877 5881
intro 5882
mp 5876 2385 5883
intro 5884
dne 5885
intro 5886
intro 5887
gen 5888
mp 2048 5211 5889
intro 5890
mp 2051 2385 5891
intro 5892
dne 5893
intro 5894
intro 5895
gen 5896
mp 2109 5866 5897
intro 5898
imp 2148 255
imp 2650 5900
spec 2092 5 2385
spec 5901 1 5902
mp 2061 5903 2385
mp 2015 5904 2385
intro 5905
gen 5906
intro 5907
gen 5908
mp 2096 5899 5909
intro 5910
imp 973 255
spec 473 5 2385
spec 5912 1 5913
= 174 17
imp 5915 89
all 5916
imp 5917 89
spec 186 5 2385
= 2133 17
imp 5920 89
all 5921
imp 5922 89
= 174 1821
imp 5924 89
all 5925
imp 5926 89
= 498 1747
imp 5928 89
all 5929
imp 5930 89
imp 5395 5015
imp 5931 5932
spec 5236 1004 5237
spec 5933 5 5934
spec 2088 5 2385
mp 2061 5936 2385
mp 5927 5935 5937
= 2133 1004
imp 5939 89
all 5940
imp 5941 89
= 5350 1821
imp 5943 89
all 5944
imp 5945 89
imp 5082 5395
imp 5946 5947
spec 5410 5098 5411
spec 5948 5 5949
= 5350 69
imp 5951 89
all 5952
imp 5953 89
imp 126 5954
imp 122 5955
spec 5453 1 5454
spec 160 5 5957
spec 5956 1 5958
mp 113 5959 2385
mp 113 5960 2385
mp 5942 5950 5961
mp 2008 2385 2385
intro 5963
intro 5964
mp 2014 2385 5965
intro 5966
dne 5967
mp 2008 5962 5968
mp 5923 5938 5969
mp 5918 5919 5970
intro 5971
mp 205 5914 5972
intro 5973
intro 5974
gen 5975
gen 5976
mp 2093 5911 5977
intro 5978
+ 877 1
= 5980 1004
imp 5981 89
all 5982
imp 5983 89
= 7 877
imp 5985 89
all 5986
imp 5987 89
* 51 17
s 5989
= 174 5990
imp 5991 89
all 5992
imp 5993 89
+ 5990 1
= 5995 5
imp 5996 89
all 5997
imp 5998 89
imp 5999 191
imp 5994 6000
imp 113 5015
imp 5146 6002
all 6003
s 55
spec 130 198 2385
spec 6004 6005 6006
spec 6001 5098 6007
= 198 6005
= 6 1
imp 6010 191
spec 115 198 2385
spec 6011 6005 6012
= 1 877
= 877 1
= 1 4099
= 4099 1
s 3112
+ 5 0
s 6019
= 6020 198
add0 1
law 6022
refl 6018
law 6024
subst 6021 3112 1 6023 6025
addS 1 0
law 6027
subst 6017 6018 198 6026 6028
refl 3222
law 6030
subst 6016 3222 198 6029 6031
= 877 198
refl 6005
law 6034
subst 6033 55 1 3962 6035
subst 6015 198 3222 6032 6036
subst 6015 3222 221 4103 6037
subst 6014 6005 221 6038 6035
subst 6010 3222 221 4103 6032
subst 6010 221 6005 6039 6040
mp 6009 6013 6041
mp 5988 6008 6042
= 5995 1821
imp 6044 89
all 6045
imp 6046 89
imp 5082 5999
imp 6047 6048
* 51 117
s 6050
+ 6051 1
= 6052 17
imp 6053 89
all 6054
imp 6055 89
= 6052 5
imp 6057 89
all 6058
imp 6059 89
imp 113 6060
imp 6056 6061
all 6062
spec 130 6005 2385
spec 6063 5098 6064
spec 6049 5098 6065
= 5995 69
imp 6067 89
all 6068
imp 6069 89
imp 113 6070
imp 303 6071
imp 2061 6072
= 5995 153
imp 6074 89
all 6075
imp 6076 89
imp 113 6077
imp 303 6078
imp 2650 6079
all 6080
all 6081
spec 2082 51 2385
spec 6082 1 6083
spec 6081 1 6084
spec 6073 1 6085
mp 2044 6086 2385
spec 2938 1 2943
mp 366 6088 5314
mp 2044 6089 2385
mp 225 6087 6090
spec 97 1 2385
mp 97 6091 6092
mp 5984 6066 6093
= 5098 5098
= 1004 1
imp 6096 5082
spec 115 5098 2385
spec 6097 5098 6098
refl 5098
law 6100
mp 6095 6099 6101
mp 2000 6094 6102
mp 5984 6043 6103
intro 6104
gen 6105
mp 2089 5979 6106
intro 6107
= 2072 5722
imp 6109 89
all 6110
imp 6111 89
* 478 117
= 1655 6113
imp 6114 89
all 6115
imp 6116 89
+ 6113 1
= 6118 5
imp 6119 89
all 6120
imp 6121 89
= 1655 5
imp 6123 89
all 6124
imp 6125 89
imp 6122 6126
imp 6117 6127
* 734 132
s 6129
+ 6130 1
= 6131 17
imp 6132 89
all 6133
imp 6134 89
= 6131 5
imp 6136 89
all 6137
imp 6138 89
imp 113 6139
imp 6135 6140
all 6141
s 153
spec 130 6143 2385
spec 6142 2335 6144
spec 6128 70 6145
+ 151 51
+ 6147 1
= 6148 5722
imp 6149 89
all 6150
imp 6151 89
= 2072 6147
imp 6153 89
all 6154
imp 6155 89
+ 1653 51
= 1655 6157
imp 6158 89
all 6159
imp 6160 89
+ 6157 1
= 6162 5
imp 6163 89
all 6164
imp 6165 89
imp 6166 6126
imp 6161 6167
+ 153 51
spec 6142 6169 6144
spec 6168 2335 6170
= 6143 6169
= 2071 1
imp 6173 6126
spec 115 6143 2385
spec 6174 6169 6175
* 5 117
+ 51 6177
= 1 6147
= 6147 1
+ 6177 51
+ 1779 1
+ 1 1779
= 6182 6183
spec 15 6177 2385
spec 6184 51 6185
= 6147 3222
* 1 132
= 450 6188
spec 66 117 2385
spec 6189 5 6190
refl 6169
law 6192
subst 6187 153 6177 6191 6193
subst 6180 6181 6178 6186 6194
subst 6179 6169 6178 6195 6193
s 6177
+ 1779 51
= 1 6198
= 6198 1
+ 6177 0
s 6201
+ 1779 0
s 6203
= 6204 198
add0 6177
law 6206
refl 6202
law 6208
subst 6205 6201 6177 6207 6209
addS 6177 0
law 6211
subst 6200 6202 6197 6210 6212
refl 6181
law 6214
subst 6199 6181 6197 6213 6215
= 2071 198
refl 6143
law 6218
subst 6217 153 6177 6191 6219
subst 6173 6197 6181 6216 6220
subst 6173 6181 6178 6186 6221
subst 6173 6178 6169 6196 6222
mp 6172 6176 6223
mp 6156 6171 6224
+ 151 17
+ 6226 1
= 6227 5722
imp 6228 89
all 6229
imp 6230 89
= 6148 6226
imp 6232 89
all 6233
imp 6234 89
+ 1653 117
= 6162 6236
imp 6237 89
all 6238
imp 6239 89
+ 6236 1
= 6241 5
imp 6242 89
all 6243
imp 6244 89
imp 6245 6166
imp 6240 6246
+ 6129 51
+ 6248 1
= 6249 17
imp 6250 89
all 6251
imp 6252 89
= 6249 5
imp 6254 89
all 6255
imp 6256 89
imp 113 6257
imp 6253 6258
all 6259
+ 153 5
spec 130 6169 2385
spec 6260 6261 6262
spec 6247 2335 6263
= 152 151
imp 6265 89
all 6266
imp 6267 89
+ 1653 1
= 6269 1653
imp 6270 89
all 6271
imp 6272 89
+ 1653 5
= 6162 6274
imp 6275 89
all 6276
imp 6277 89
imp 225 6278
imp 6273 6279
+ 6129 1
= 6281 6129
imp 6282 89
all 6283
imp 6284 89
+ 6129 17
+ 6286 1
+ 6129 5
= 6287 6288
imp 6289 89
all 6290
imp 6291 89
imp 113 6292
imp 6285 6293
all 6294
* 1165 477
+ 6296 1
= 6297 117
imp 6298 89
all 6299
imp 6300 89
+ 6296 17
+ 6302 1
= 6303 140
imp 6304 89
all 6305
imp 6306 89
imp 113 6307
imp 6301 6308
all 6309
all 6310
spec 149 153 2385
spec 6311 153 6312
spec 6295 51 6313
spec 6280 5 6314
spec 97 153 2385
mp 6268 6315 6316
mp 303 6317 2385
mp 6235 6264 6318
= 6261 2335
= 6226 1
imp 6321 6245
spec 115 6261 2385
spec 6322 2335 6323
+ 5 6177
= 1 5722
= 5722 1
+ 51 117
* 6328 5
+ 51 132
* 6330 17
= 6331 1
+ 876 153
+ 5989 151
= 6334 1
+ 5 153
+ 17 151
= 6337 25
refl 6336
law 6339
subst 6338 153 6177 6191 6340
+ 1 151
= 6334 6342
spec 56 5 2385
refl 6333
law 6345
subst 6343 876 5 6344 6346
subst 6335 6336 6325 6341 6347
* 6330 1
+ 55 450
= 6349 6350
spec 3976 117 3977
spec 6351 5 6352
subst 6332 6333 6325 6348 6353
= 5722 5302
= 475 1
+ 117 51
+ 1 132
= 133 6358
spec 15 117 2385
spec 6359 51 6360
+ 132 51
= 1 6362
= 6362 1
+ 117 0
s 6365
+ 132 0
s 6367
= 6368 198
add0 117
law 6370
refl 6366
law 6372
subst 6369 6365 117 6371 6373
addS 117 0
law 6375
subst 6364 6366 233 6374 6376
refl 6357
law 6378
subst 6363 6357 233 6377 6379
subst 6356 6357 6328 6361 6380
refl 2335
law 6382
subst 6355 233 6328 6381 6383
subst 6327 6329 6325 6354 6384
subst 6326 2335 6325 6385 6383
+ 6177 5
spec 6184 5 6185
= 6226 42
refl 6261
law 6390
subst 6389 153 6177 6191 6391
subst 6321 6387 6325 6388 6392
subst 6321 6325 2335 6386 6393
mp 6320 6324 6394
mp 6231 6319 6395
mp 6152 6225 6396
mp 6112 6146 6397
= 3926 132
imp 6399 89
all 6400
imp 6401 89
= 6118 448
imp 6403 89
all 6404
imp 6405 89
imp 126 6406
imp 6402 6407
= 5054 477
imp 6409 89
all 6410
imp 6411 89
= 5130 568
imp 6413 89
all 6414
imp 6415 89
imp 113 6416
imp 6412 6417
all 6418
s 1165
+ 6420 1
= 6421 117
imp 6422 89
all 6423
imp 6424 89
* 6420 17
+ 6426 1
= 6427 153
imp 6428 89
all 6429
imp 6430 89
imp 113 6431
imp 6425 6432
all 6433
all 6434
spec 162 233 2385
spec 6435 17 6436
spec 6419 5 6437
spec 6408 1 6438
mp 2070 6439 2385
mp 113 6440 2385
mp 5727 6398 6441
intro 6442
intro 6443
intro 6444
gen 6445
gen 6446
gen 6447
gen 6448
mp 2083 6108 6449
intro 6450
imp 3558 89
imp 520 2052
imp 6452 6453
imp 421 6454
spec 2056 5 2385
spec 6455 1 6456
mp 444 6457 2385
= 51 5
spec 2861 5 2862
mp 2061 6460 2385
subst 333 5 51 2385 4041
mp 6459 6461 6462
intro 6463
mp 2040 6458 6464
spec 5327 1 5328
mp 191 6466 2385
mp 192 6465 6467
intro 6468
intro 6469
intro 6470
gen 6471
gen 6472
mp 2066 6451 6473
intro 6474
spec 2047 5 4827
mp 444 6476 2385
mp 2040 6477 2385
mp 109 2385 6478
intro 6479
intro 6480
intro 6481
intro 6482
gen 6483
gen 6484
mp 2057 6475 6485
intro 6486
= 1996 173
imp 6488 89
all 6489
imp 6490 89
+ 913 1
= 6492 1990
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 2037 6502
all 6503
= 1996 0
imp 6505 89
all 6506
imp 6507 89
= 221 1990
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6508 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
ind 2037
spec 6516 0 2385
mp 1983 6520 2385
intro 6521
mp 6518 6519 6522
= 1996 475
imp 6524 89
all 6525
imp 6526 89
+ 1416 1
= 6528 1990
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 2148 6538
spec 2033 5 2385
spec 6539 1 6540
mp 2015 6541 2385
mp 2031 2385 6542
intro 6543
gen 6544
mp 2036 2385 6545
intro 6546
dne 6547
intro 6548
gen 6549
mp 6504 6523 6550
mp 2038 6487 6551
intro 6552
= 5657 173
imp 6554 89
all 6555
imp 6556 89
s 6
* 6558 6558
= 6492 6559
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 6557 6564
imp 6565 89
spec 2029 198 2385
* 913 913
= 7 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 5670 6573
imp 6574 89
= 8 5066
imp 6576 89
all 6577
imp 6578 89
= 1990 1
imp 6579 6580
imp 5670 6581
spec 219 5673 2385
spec 6582 6 6583
= 2021 5
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
= 8 233
imp 6590 89
all 6591
imp 6592 89
imp 6589 6593
spec 1986 6 2385
spec 6594 5673 6595
mp 6497 6596 2385
mp 6557 6584 6597
mp 2012 2385 2385
intro 6599
intro 6600
mp 2014 2385 6601
intro 6602
dne 6603
mp 2012 6598 6604
spec 2003 198 2385
subst 6575 5673 6 6605 6606
mp 6566 6567 6607
intro 6608
mp 2031 2385 6609
intro 6610
spec 2029 1 2385
= 25 173
imp 6613 89
all 6614
imp 6615 89
imp 126 5082
imp 2137 6617
= 5350 17
imp 6619 89
all 6620
imp 6621 89
imp 113 5395
imp 6622 6623
all 6624
spec 130 5098 2385
spec 6625 5 6626
spec 6618 6 6627
mp 2008 6628 5968
spec 107 5 2385
mp 6616 6629 6630
mp 6491 2385 6631
mp 6496 6632 2385
intro 6633
mp 6499 6612 6634
intro 6635
mp 2031 2385 6636
intro 6637
mp 6497 6611 6638
intro 6639
dne 6640
intro 6641
gen 6642
gen 6643
mp 2034 6553 6644
intro 6645
spec 97 5098 2385
mp 2000 2385 6647
spec 1994 1 2385
mp 1994 6648 6649
intro 6650
gen 6651
mp 2004 6646 6652
intro 6653
s 5098
+ 6655 389
= 6656 5673
spec 1992 389 2385
+ 1988 4055
= 6659 1
+ 1 5098
+ 1 6661
+ 51 6662
= 1 1990
* 221 221
* 3061 3061
= 6666 1
+ 221 6661
spec 3065 1 3066
spec 3064 6661 6669
* 1 221
+ 4222 6671
* 51 3061
* 5 3061
+ 6673 6674
= 6675 1
+ 221 6671
+ 3061 6674
= 6678 3062
= 6674 1
+ 52 5098
+ 2316 1004
+ 1 1004
= 6682 6683
spec 53 1 2385
refl 6681
law 6686
subst 6684 52 1 6685 6687
* 5 221
+ 2316 59
= 6689 6690
spec 74 1 2385
spec 73 51 6692
spec 6691 1 6693
subst 6680 6681 6661 6688 6694
refl 6677
law 6696
subst 6679 6671 6661 6695 6697
+ 1 6674
= 6675 6699
= 6673 1
+ 1976 876
= 6702 1
+ 51 55
+ 51 876
= 6705 221
refl 6704
law 6707
subst 6706 55 1 3962 6708
= 6702 3966
refl 4223
law 6711
subst 6710 1976 51 3503 6712
subst 6703 6704 221 6709 6713
spec 4224 1 4225
subst 6701 4223 221 6714 6715
refl 6672
law 6717
subst 6700 4222 221 6716 6718
subst 6676 6677 6668 6698 6719
spec 3976 1 3977
spec 3975 221 6721
subst 6667 6672 6668 6720 6722
subst 6667 6668 6663 6670 6723
* 221 198
* 3061 6
= 6726 3973
refl 6725
law 6728
subst 6727 198 221 6040 6729
* 1 6
= 1990 6731
refl 5673
law 6733
subst 6732 198 221 6040 6734
subst 6580 6725 6665 6730 6735
subst 6580 6665 6663 6724 6736
subst 6664 5673 6663 6737 6734
+ 51 5098
+ 6739 389
+ 51 1004
+ 6741 4055
= 6742 1
+ 5098 389
+ 51 6744
+ 1004 4055
+ 51 6746
= 6747 221
= 6746 1
+ 5098 1
+ 1 6750
+ 1004 5
+ 5 6752
= 6753 8
= 1996 6683
spec 15 5098 2385
spec 6755 1 6756
refl 6751
law 6758
subst 6754 6750 6661 6757 6759
+ 1004 8
+ 5 1996
= 6761 6762
+ 1821 8
+ 5 2133
= 6764 6765
all 6766
spec 34 5098 2385
spec 6767 1 6768
spec 6763 1 6769
subst 6749 6751 6662 6760 6770
refl 6745
law 6772
subst 6748 6744 6662 6771 6773
+ 6741 1
+ 51 1996
= 6775 6776
spec 3065 5098 3066
spec 6777 389 6778
subst 6743 6745 6663 6774 6779
+ 1 4055
= 6659 6781
= 1988 1
+ 5098 51
spec 6755 51 6756
+ 1004 51
= 1 6786
= 6786 1
+ 5098 0
s 6789
+ 1004 0
s 6791
= 6792 198
add0 5098
law 6794
refl 6790
law 6796
subst 6793 6789 5098 6795 6797
addS 5098 0
law 6799
subst 6788 6790 6655 6798 6800
refl 6784
law 6802
subst 6787 6784 6655 6801 6803
subst 6783 6784 6739 6785 6804
refl 6656
law 6806
subst 6782 6655 6739 6805 6807
subst 6660 6740 6663 6780 6808
subst 6660 6663 5673 6738 6809
mp 6657 6658 6810
intro 6811
gen 6812
mp 1995 6654 6813
intro 6814
imp 209 89
spec 473 1 2385
spec 472 5 6817
mp 6816 6818 2385
mp 191 2385 6819
intro 6820
dne 6821
intro 6822
gen 6823
gen 6824
mp 1987 6815 6825
intro 6826
+ 1970 0
= 6828 0
spec 1973 0 2385
= 6828 1
+ 0 0
add0 0
law 6833
= 6828 3112
mul0 0
law 6836
refl 6828
law 6838
subst 6835 1970 0 6837 6839
subst 6831 6832 0 6834 6840
mp 6829 6830 6841
intro 6842
mp 1975 2385 6843
= 3089 1976
spec 1978 0 2385
= 3089 1
= 1 1976
refl 1976
law 6849
subst 6848 1976 51 3503 6850
subst 6847 51 1976 6851 3093
mp 6845 6846 6852
intro 6853
mp 1980 6844 6854
intro 6855
mp 1983 6827 6856
intro 6857
imp 360 333
= 372 117
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 370 6864
imp 6865 89
imp 366 6866
imp 6867 89
imp 6859 6868
imp 6869 89
imp 6870 89
all 6871
imp 824 89
all 6873
imp 6874 89
spec 354 5 2385
spec 6875 359 6876
= 850 17
+ 2278 51
= 6879 1
= 2404 132
imp 6881 89
imp 370 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 366 6887
imp 6888 89
imp 2402 6889
imp 6890 89
imp 360 313
= 372 132
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 370 6897
imp 6898 89
imp 366 6899
imp 6900 89
imp 6892 6901
imp 6902 89
imp 6903 2667
imp 6891 6904
= 2279 477
imp 6906 89
imp 370 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 366 6912
imp 6913 89
imp 2277 6914
imp 6915 89
imp 360 2270
= 372 477
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 370 6922
imp 6923 89
imp 366 6924
imp 6925 89
imp 6917 6926
imp 6927 89
imp 6928 4017
imp 6916 6929
all 6930
= 282 734
imp 6932 89
imp 280 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 276 6938
imp 6939 89
imp 272 6940
imp 6941 89
imp 270 2394
= 316 734
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 255 6948
imp 6949 89
imp 276 6950
imp 6951 89
imp 6943 6952
imp 6953 89
= 256 477
imp 6954 6955
imp 6942 6956
all 6957
all 6958
spec 542 17 2385
spec 6959 359 6960
spec 6931 5 6961
spec 6905 1 6962
mp 2677 6963 2385
mp 6870 6964 2385
= 6879 2279
imp 6903 384
imp 3783 89
all 6967
imp 6968 6969
imp 6969 6968
imp 6971 89
imp 6970 6972
spec 847 17 2385
mp 6970 2385 2385
intro 6975
intro 6976
mp 6973 6974 6977
intro 6978
dne 6979
imp 6968 3664
imp 3664 6968
imp 6982 89
imp 6981 6983
spec 873 17 2385
mp 6982 2385 2385
intro 6986
intro 6987
mp 6984 6985 6988
intro 6989
dne 6990
mp 3664 6991 2385
mp 6968 6980 6992
spec 6967 1 6993
mp 6870 6994 2385
subst 361 1 51 6995 5333
refl 850
law 6997
subst 6966 51 1 6996 6998
subst 6880 1953 17 6965 6999
mp 6878 2385 7000
intro 7001
gen 7002
mp 6872 6877 7003
intro 7004
dne 7005
subst 4243 864 5 7006 4246
intro 7007
gen 7008
intro 7009
gen 7010
mp 1969 6858 7011
intro 7012
= 1795 2372
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
s 3833
= 174 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 1542
all 7026
all 7027
s 3841
* 7029 5
s 7030
= 476 7031
imp 7032 89
all 7033
imp 7034 89
* 1 7031
+ 7036 132
= 17 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 7035 7042
imp 7043 89
imp 7044 89
imp 7028 7045
imp 7046 89
imp 7047 89
imp 890 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 1893 1630
all 7057
all 7058
imp 7059 1913
imp 7060 89
imp 7061 89
imp 890 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 3682
imp 704 7071
imp 2458 7072
= 478 734
= 221 734
imp 7075 89
all 7076
imp 7077 89
imp 1893 2694
all 7079
all 7080
imp 7081 1913
imp 7082 89
imp 7083 89
imp 890 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
= 2528 2626
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7092 7099
imp 7078 7100
imp 7074 7101
all 7102
= 173 1165
+ 132 3903
= 3902 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 1924 7112
imp 276 7113
imp 7104 7114
all 7115
all 7116
spec 1938 132 2385
spec 7117 117 7118
spec 7103 1 7119
spec 7073 5 7120
mp 2401 7121 2385
mp 1023 7122 2385
s 371
= 1 1699
= 1699 1
s 389
= 1 4092
+ 389 0
s 7129
+ 4055 0
s 7131
= 7132 198
add0 389
law 7134
refl 7130
law 7136
subst 7133 7129 389 7135 7137
addS 389 0
law 7139
subst 4095 7130 7127 7138 7140
refl 4090
law 7142
subst 7128 4090 7127 7141 7143
= 1699 198
refl 7124
law 7146
subst 7145 371 389 3985 7147
subst 7126 7127 4090 7144 7148
subst 7126 4090 4087 4114 7149
subst 7125 7124 4087 7150 7147
subst 4243 4087 7124 7151 4248
subst 2905 864 7124 7152 2385
subst 3950 17 7124 7153 2385
mp 7056 7123 7154
mp 7020 2385 7155
intro 7156
gen 7157
mp 1942 2385 7158
intro 7159
dne 7160
intro 7161
intro 7162
intro 7163
intro 7164
gen 7165
gen 7166
gen 7167
gen 7168
mp 1951 7013 7169
intro 7170
* 359 1165
= 174 7172
imp 7173 89
all 7174
imp 7175 89
imp 7176 1542
all 7177
all 7178
* 7021 5
s 7180
= 498 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 117
= 17 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
imp 7194 89
imp 7179 7195
imp 7196 89
imp 7197 89
imp 890 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 1644 89
all 7209
imp 7210 89
spec 1451 17 2385
spec 7211 849 7212
+ 132 2470
= 7214 2910
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
spec 56 117 2385
* 51 734
+ 7223 2472
= 2471 7224
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
s 7172
= 174 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 1542
all 7237
all 7238
* 117 734
s 7240
+ 7241 1
s 7021
* 7243 5
s 7244
= 7242 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 7240
= 17 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
imp 7258 89
imp 7239 7259
imp 7260 89
imp 7261 89
imp 890 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
= 476 7245
imp 7271 89
all 7272
imp 7273 89
+ 7250 132
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7282 89
imp 7239 7283
imp 7284 89
imp 7285 89
imp 890 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
* 359 1310
s 7295
= 174 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 1630
all 7301
all 7302
s 1889
* 7304 5
s 7305
= 3926 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 477
= 17 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
imp 7319 89
imp 7303 7320
imp 7321 89
imp 7322 89
imp 890 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
= 498 7306
imp 7332 89
all 7333
imp 7334 89
+ 7311 117
= 17 7336
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
imp 7335 7341
imp 7342 89
imp 7343 89
imp 7303 7344
imp 7345 89
imp 7346 89
imp 890 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 519
imp 7331 7356
* 359 1343
s 7358
= 174 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 2694
all 7364
all 7365
s 7232
* 7367 5
s 7368
= 476 7369
imp 7370 89
all 7371
imp 7372 89
* 1 7369
+ 7374 132
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7373 7380
imp 7381 89
imp 7382 89
imp 7366 7383
imp 7384 89
imp 7385 89
imp 890 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
all 7392
imp 7393 89
= 498 7369
imp 7395 89
all 7396
imp 7397 89
+ 7374 117
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7398 7404
imp 7405 89
imp 7406 89
imp 7366 7407
imp 7408 89
imp 7409 89
imp 890 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 109
imp 7394 7419
all 7420
v n11
* 5 7422
s 7423
+ 7424 1
= 7425 915
imp 7426 89
all 7427
imp 7428 89
+ 920 7423
= 132 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7429 7435
imp 7436 89
imp 909 7437
imp 1526 7438
all 7439
all 7440
imp 7441 1597
imp 7442 89
imp 7443 89
imp 890 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7441 1561
imp 7453 89
imp 7454 89
imp 890 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 109
imp 7452 7464
all 7465
all 7466
s 2278
spec 1613 117 2385
spec 7467 7468 7469
spec 7421 5 7470
spec 7357 1573 7471
mp 7294 7472 2385
* 132 1165
s 7474
+ 7475 1
= 7476 2336
imp 7477 89
all 7478
imp 7479 89
+ 2341 7474
= 17 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
imp 7488 89
imp 3925 7489
imp 7490 89
imp 7491 89
imp 890 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
+ 2403 51
= 7501 1
+ 17 17
+ 51 7503
= 1 3841
= 3841 1
+ 7503 51
+ 117 117
+ 7508 51
= 7509 1
+ 17 2796
+ 117 221
+ 51 118
= 7512 7513
+ 132 8
+ 5 133
= 7515 7516
all 7517
spec 34 17 2385
spec 7518 51 7519
spec 7514 17 7520
+ 17 51
+ 17 7522
+ 117 6357
= 7524 118
+ 1 117
= 118 7526
spec 15 17 2385
spec 7527 51 7528
refl 7523
law 7530
subst 7525 7522 2796 7529 7531
+ 7508 1
+ 117 118
= 7533 7534
+ 132 5
+ 7536 1
= 7537 7515
all 7538
spec 23 17 2385
spec 7539 17 7540
spec 7535 51 7541
subst 7510 7523 7511 7532 7542
subst 7510 7511 7504 7521 7543
s 7503
= 1 7509
+ 7503 0
s 7547
+ 7508 0
s 7549
= 7550 198
add0 7503
law 7552
refl 7548
law 7554
subst 7551 7547 7503 7553 7555
addS 7503 0
law 7557
subst 7510 7548 7545 7556 7558
refl 7507
law 7560
subst 7546 7507 7545 7559 7561
= 3841 198
= 2403 1
* 3053 17
* 3053 117
= 7566 1
+ 5989 5989
+ 6050 6050
= 7569 1
+ 17 5989
+ 117 6050
= 7572 118
spec 56 17 2385
refl 7571
law 7575
subst 7573 5989 17 7574 7576
+ 1 6050
= 7569 7578
refl 7568
law 7580
subst 7579 5989 17 7574 7581
subst 7570 7571 7503 7577 7582
spec 3972 17 3978
subst 7567 7568 7503 7583 7584
= 2403 1573
refl 2278
law 7587
subst 7586 359 3053 3102 7588
subst 7564 7565 7503 7585 7589
refl 7468
law 7591
subst 7563 2278 7503 7590 7592
subst 7506 7545 7507 7562 7593
subst 7506 7507 7504 7544 7594
subst 7505 7468 7504 7595 7592
= 7501 3222
refl 6879
law 7598
subst 7597 2278 7503 7590 7599
subst 7502 7507 7504 7544 7600
subst 7502 7504 7468 7596 7601
imp 1695 1542
all 7603
all 7604
= 5054 1699
imp 7606 89
all 7607
imp 7608 89
+ 1704 734
= 17 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7609 7615
imp 7616 89
imp 7617 89
imp 7605 7618
imp 7619 89
imp 7620 89
imp 890 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 1695 1630
all 7630
all 7631
imp 7632 1713
imp 7633 89
imp 7634 89
imp 890 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
all 7641
imp 7642 89
+ 7295 51
= 174 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 1630
all 7649
all 7650
s 503
+ 7652 1
+ 1835 51
s 7654
* 7655 5
s 7656
= 7653 7657
imp 7658 89
all 7659
imp 7660 89
* 1 7657
+ 7662 503
= 17 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7661 7668
imp 7669 89
imp 7670 89
imp 7651 7671
imp 7672 89
imp 7673 89
imp 890 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7643 7682
+ 7358 734
= 174 7684
imp 7685 89
all 7686
imp 7687 89
imp 7688 2694
all 7689
all 7690
+ 7172 132
s 7692
* 7693 5
s 7694
= 1655 7695
imp 7696 89
all 7697
imp 7698 89
* 1 7695
+ 7700 1653
= 17 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7699 7706
imp 7707 89
imp 7708 89
imp 7691 7709
imp 7710 89
imp 7711 89
imp 890 7712
imp 7713 89
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 2708 7720
all 7721
= 174 7295
imp 7723 89
all 7724
imp 7725 89
imp 7726 1630
all 7727
all 7728
* 1889 5
s 7730
= 498 7731
imp 7732 89
all 7733
imp 7734 89
* 1 7731
+ 7736 117
= 17 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7735 7742
imp 7743 89
imp 7744 89
imp 7729 7745
imp 7746 89
imp 7747 89
imp 890 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
all 7754
imp 7755 89
imp 1303 7438
all 7757
all 7758
imp 7759 1393
imp 7760 89
imp 7761 89
imp 890 7762
imp 7763 89
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
* 359 2678
+ 7771 734
= 174 7772
imp 7773 89
all 7774
imp 7775 89
imp 7776 7438
all 7777
all 7778
+ 7295 132
s 7780
* 7781 5
s 7782
= 1655 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 1653
= 17 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
imp 7796 89
imp 7779 7797
imp 7798 89
imp 7799 89
imp 890 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7770 7808
all 7809
all 7810
imp 7756 7811
v n12
* 5 7813
s 7814
+ 7815 1
= 7816 915
imp 7817 89
all 7818
imp 7819 89
+ 920 7814
= 132 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7820 7826
imp 7827 89
imp 909 7828
imp 1303 7829
all 7830
all 7831
imp 7832 1393
imp 7833 89
imp 7834 89
imp 890 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 1649 7829
all 7844
all 7845
imp 7846 1673
imp 7847 89
imp 7848 89
imp 890 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
all 7855
imp 7856 89
imp 7843 7857
all 7858
all 7859
imp 2708 7860
all 7861
spec 1690 117 2385
spec 7862 2278 7863
spec 7812 1 7864
mp 7206 7865 2385
spec 7722 51 7866
spec 7683 117 7867
spec 1724 117 2385
mp 7629 7868 7869
subst 7500 6879 7468 7602 7870
mp 7270 7473 7871
subst 333 5 1573 7872 4041
= 2909 2473
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
+ 281 2470
+ 5989 2472
= 7881 7882
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
imp 7880 7889
+ 151 2527
+ 281 2529
= 7891 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
all 7897
imp 7898 89
imp 3616 7899
all 7900
+ 132 3901
+ 117 3903
= 7902 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
+ 151 3901
+ 281 3903
= 7911 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7910 7919
all 7920
all 7921
spec 1738 132 2385
spec 7922 1 7923
spec 7901 51 7924
spec 7890 117 7925
imp 7756 2480
spec 3899 17 3920
spec 7927 1 7928
mp 7206 7929 2385
mp 2424 7926 7930
subst 7231 1573 5 7873 7931
subst 7221 6050 117 7222 7932
mp 7020 2385 7933
intro 7934
gen 7935
mp 7208 7213 7936
intro 7937
dne 7938
intro 7939
intro 7940
intro 7941
gen 7942
gen 7943
gen 7944
gen 7945
mp 1939 7171 7946
intro 7947
* 359 1405
= 174 7949
imp 7950 89
all 7951
imp 7952 89
imp 7953 1389
all 7954
all 7955
* 359 475
s 7957
* 7958 5
s 7959
= 498 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 117
= 17 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
imp 7973 89
imp 7956 7974
imp 7975 89
imp 7976 89
imp 890 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 1880
all 7986
imp 1882 7987
all 7988
* 359 0
= 174 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 1468
all 7995
all 7996
s 7990
* 7998 5
s 7999
= 498 8000
imp 8001 89
all 8002
imp 8003 89
* 1 8000
+ 8005 117
= 17 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8004 8011
imp 8012 89
imp 8013 89
imp 7997 8014
imp 8015 89
imp 8016 89
imp 890 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 8025 2728
all 8026
ind 1882
imp 894 1389
all 8029
all 8030
imp 8031 1484
imp 8032 89
imp 8033 89
imp 890 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
all 8040
imp 8041 89
imp 8042 384
spec 1497 5 2385
spec 8043 1 8044
imp 708 1389
all 8046
all 8047
= 476 2336
imp 8049 89
all 8050
imp 8051 89
+ 2341 132
= 17 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8052 8058
imp 8059 89
imp 8060 89
imp 8048 8061
imp 8062 89
imp 8063 89
imp 890 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
= 7990 1
* 3053 0
mul0 3053
law 8075
* 1 0
= 7990 8077
refl 7990
law 8079
subst 8078 359 3053 3102 8080
subst 8073 8074 0 8076 8081
subst 8072 7990 0 8082 2385
mp 1495 8045 8083
= 1872 650
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
spec 679 17 2385
spec 8091 1 8092
subst 657 1 51 8084 8093
intro 8094
gen 8095
mp 8027 8028 8096
+ 1976 2472
= 2471 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
* 1 1747
* 359 6420
= 174 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 1542
all 8112
all 8113
* 734 734
* 117 8115
s 8116
+ 8117 1
* 359 478
s 8119
* 8120 5
s 8121
= 8118 8122
imp 8123 89
all 8124
imp 8125 89
* 1 8122
+ 8127 8116
= 17 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8126 8133
imp 8134 89
imp 8135 89
imp 8114 8136
imp 8137 89
imp 8138 89
imp 890 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
= 476 8122
imp 8148 89
all 8149
imp 8150 89
+ 8127 132
= 17 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
imp 8151 8157
imp 8158 89
imp 8159 89
imp 8114 8160
imp 8161 89
imp 8162 89
imp 890 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
s 1310
* 359 8172
= 174 8173
imp 8174 89
all 8175
imp 8176 89
imp 8177 1630
all 8178
all 8179
s 7949
* 8181 5
s 8182
= 3926 8183
imp 8184 89
all 8185
imp 8186 89
* 1 8183
+ 8188 477
= 17 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8187 8194
imp 8195 89
imp 8196 89
imp 8180 8197
imp 8198 89
imp 8199 89
imp 890 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
= 498 8183
imp 8209 89
all 8210
imp 8211 89
+ 8188 117
= 17 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8212 8218
imp 8219 89
imp 8220 89
imp 8180 8221
imp 8222 89
imp 8223 89
imp 890 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 519
imp 8208 8233
s 1343
* 359 8235
= 174 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 2694
all 8241
all 8242
s 8107
* 8244 5
s 8245
= 476 8246
imp 8247 89
all 8248
imp 8249 89
* 1 8246
+ 8251 132
= 17 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8250 8257
imp 8258 89
imp 8259 89
imp 8243 8260
imp 8261 89
imp 8262 89
imp 890 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
= 498 8246
imp 8272 89
all 8273
imp 8274 89
+ 8251 117
= 17 8276
imp 8277 89
all 8278
imp 8279 89
imp 8280 89
imp 8275 8281
imp 8282 89
imp 8283 89
imp 8243 8284
imp 8285 89
imp 8286 89
imp 890 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 109
imp 8271 8296
all 8297
* 359 173
spec 7467 8299 7469
spec 8298 5 8300
spec 8234 8106 8301
mp 8171 8302 2385
* 1165 1165
* 132 8304
s 8305
+ 8306 1
= 8307 2336
imp 8308 89
all 8309
imp 8310 89
+ 2341 8305
= 17 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8311 8317
imp 8318 89
imp 8319 89
imp 3925 8320
imp 8321 89
imp 8322 89
imp 890 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
+ 2278 359
+ 2403 359
= 8333 1
+ 51 7504
* 359 233
= 1 8336
= 8336 1
* 3053 2796
* 3053 6328
= 8340 1
+ 2796 2796
+ 6328 6328
= 8343 1
+ 51 7511
+ 117 6328
+ 51 8346
= 8347 221
refl 8345
law 8349
subst 8348 7511 7504 7521 8350
+ 6328 1
= 8352 7513
spec 3065 17 3066
spec 8353 2796 8354
subst 8344 8345 8335 8351 8355
* 51 2796
+ 8357 8357
* 51 6328
+ 8359 8359
= 8360 1
+ 2796 8357
+ 6328 8359
= 8363 8352
= 8359 1
+ 1976 5989
+ 1976 6050
= 8367 1
+ 51 5989
+ 51 6050
= 8370 221
refl 8369
law 8372
subst 8371 5989 17 7574 8373
= 8367 7578
refl 8366
law 8376
subst 8375 1976 51 3503 8377
subst 8368 8369 2796 8374 8378
spec 4224 17 4225
subst 8365 8366 2796 8379 8380
refl 8362
law 8382
subst 8364 8357 2796 8381 8383
+ 1 8359
= 8360 8385
refl 8358
law 8387
subst 8386 8357 2796 8381 8388
subst 8361 8362 8342 8384 8389
spec 3972 2796 3978
subst 8341 8358 8342 8390 8391
subst 8341 8342 8335 8356 8392
* 3053 173
* 3053 233
= 8395 3953
= 1 6357
= 6357 1
+ 17 0
s 8399
= 6366 198
add0 17
law 8402
refl 8400
law 8404
subst 8401 8399 17 8403 8405
addS 17 0
law 8407
subst 8398 8400 173 8406 8408
refl 7522
law 8410
subst 8397 7522 173 8409 8411
subst 3401 7522 2796 7529 8412
refl 8394
law 8414
subst 8396 173 2796 8413 8415
* 1 233
= 8336 8417
refl 8299
law 8419
subst 8418 359 3053 3102 8420
subst 8338 8394 8339 8416 8421
subst 8338 8339 8335 8393 8422
subst 8337 8299 8335 8423 8420
+ 7503 3053
+ 7508 3053
= 8426 1
+ 51 2796
+ 17 8428
+ 51 6328
+ 117 8430
= 8431 1
spec 7514 2796 7520
subst 8432 8345 8335 8351 8433
+ 17 3053
+ 17 8435
+ 117 3053
+ 117 8437
= 8438 118
= 8437 1
+ 51 7522
+ 51 6357
= 8442 221
refl 8441
law 8444
subst 8443 7522 2796 7529 8445
spec 7514 51 7520
subst 8440 8441 8428 8446 8447
refl 8436
law 8449
subst 8439 8435 8428 8448 8450
spec 7535 3053 7541
subst 8427 8436 8429 8451 8452
subst 8427 8429 8335 8434 8453
+ 7503 359
+ 7508 359
= 8456 7533
refl 8455
law 8458
subst 8457 359 3053 3102 8459
= 8333 4646
refl 8332
law 8462
subst 8461 2278 7503 7590 8463
subst 8334 8455 8425 8460 8464
subst 8334 8425 8335 8454 8465
subst 8334 8335 8299 8424 8466
imp 1743 1542
all 8468
all 8469
s 8115
+ 8471 1
= 8472 1752
imp 8473 89
all 8474
imp 8475 89
+ 1757 8115
= 17 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8484 89
imp 8470 8485
imp 8486 89
imp 8487 89
imp 890 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
all 8494
imp 8495 89
imp 1743 1630
all 8497
all 8498
= 498 1752
imp 8500 89
all 8501
imp 8502 89
+ 1757 117
= 17 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8503 8509
imp 8510 89
imp 8511 89
imp 8499 8512
imp 8513 89
imp 8514 89
imp 890 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
+ 7295 359
= 174 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 1630
all 8529
all 8530
+ 1835 359
s 8532
* 8533 5
s 8534
= 7653 8535
imp 8536 89
all 8537
imp 8538 89
* 1 8535
+ 8540 503
= 17 8541
imp 8542 89
all 8543
imp 8544 89
imp 8545 89
imp 8539 8546
imp 8547 89
imp 8548 89
imp 8531 8549
imp 8550 89
imp 8551 89
imp 890 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8523 8560
spec 7722 359 7866
spec 8561 1747 8562
spec 1777 117 2385
mp 8496 8563 8564
subst 8331 8332 8299 8467 8565
mp 8147 8303 8566
subst 333 5 8106 8567 4041
+ 5508 735
= 8569 2417
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
+ 8115 2470
= 8577 2910
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
+ 8116 2470
= 8585 7882
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
imp 8584 8592
imp 7880 8593
= 3608 2530
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
+ 503 2527
+ 5989 2529
= 8602 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 3625 8610
imp 8601 8611
all 8612
+ 477 3901
= 8614 7105
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
+ 117 3901
+ 17 3903
= 8622 8623
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
+ 1653 3901
+ 151 3903
= 8631 8632
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
imp 8630 8639
imp 8621 8640
all 8641
all 8642
* 2678 5
+ 477 8644
* 2678 1
+ 132 8646
= 8645 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
+ 117 8644
+ 17 8646
= 8655 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
all 8661
imp 8662 89
+ 1653 8644
+ 151 8646
= 8664 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8663 8672
imp 8654 8673
all 8674
all 8675
all 8676
spec 1818 132 2385
spec 8677 1 8678
spec 8643 51 8679
spec 8613 1747 8680
spec 8594 51 8681
spec 7927 1 2385
mp 7206 8683 2385
mp 2424 8682 8684
= 2594 2473
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 225 8692
imp 3900 8693
spec 1833 132 2385
spec 8694 117 8695
mp 2401 8696 2385
mp 1023 8697 2385
mp 8576 8685 8698
subst 8105 8106 5 8568 8699
subst 7221 1976 51 3503 8700
mp 3832 2385 8701
intro 8702
gen 8703
mp 7208 7213 8704
intro 8705
dne 8706
intro 8707
gen 8708
intro 8709
gen 8710
mp 7989 8097 8711
intro 8712
intro 8713
gen 8714
gen 8715
mp 1887 7948 8716
intro 8717
spec 203 1 2385
spec 2844 1 2845
mp 225 8720 2385
subst 361 1 0 2385 5333
mp 2842 8721 8722
intro 8723
mp 197 8719 8724
+ 1747 448
= 8726 2721
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
all 8731
imp 8732 89
+ 1821 4745
= 8734 1823
imp 8735 89
all 8736
imp 8737 89
spec 8731 0 2385
+ 1004 4753
+ 51 70
= 8740 8741
spec 8736 1 2385
+ 1821 8077
+ 51 64
= 8744 8745
= 1 173
refl 6
law 8748
subst 8747 6 17 2385 8749
subst 313 17 6 8750 2873
* 198 0
+ 5098 8752
* 198 5
+ 51 8754
= 8753 8755
subst 333 5 198 2385 4041
* 6558 0
+ 1990 8758
= 8759 1
s 198
* 8761 1
+ 51 8762
* 6558 5
+ 51 8764
= 1 8765
= 8765 221
= 8764 1
* 3059 1
* 4335 5
= 8770 1
* 221 1
+ 55 8772
* 3061 5
+ 876 8774
= 8775 1
+ 1 8772
+ 5 8774
= 8778 8
= 8774 1
+ 55 5098
+ 876 1004
= 8782 6683
refl 8781
law 8784
subst 8783 55 1 3962 8785
spec 3975 1 6721
subst 8780 8781 6661 8786 8787
refl 8777
law 8789
subst 8779 8772 6661 8788 8790
+ 1 8774
= 8775 8792
refl 8773
law 8794
subst 8793 55 1 3962 8795
subst 8776 8777 6662 8791 8796
* 4335 1
+ 55 3973
= 8798 8799
spec 3976 221 3977
spec 8800 1 8801
subst 8771 8773 6662 8797 8802
= 8764 64
= 6558 1
+ 221 51
+ 3061 51
= 8807 1
spec 3064 51 6669
subst 8808 4371 3059 4376 8809
s 221
= 1 8807
+ 221 0
s 8813
+ 3061 0
s 8815
= 8816 198
add0 221
law 8818
refl 8814
law 8820
subst 8817 8813 221 8819 8821
addS 221 0
law 8823
subst 8808 8814 8811 8822 8824
refl 8806
law 8826
subst 8812 8806 8811 8825 8827
= 6558 198
refl 8761
law 8830
subst 8829 198 221 6040 8831
subst 8805 8811 8806 8828 8832
subst 8805 8806 3059 8810 8833
refl 8762
law 8835
subst 8804 8761 3059 8834 8836
subst 8768 8769 6662 8803 8837
refl 8763
law 8839
subst 8767 8762 6662 8838 8840
subst 8766 8763 6663 8841 8840
+ 6663 0
add0 6663
law 8844
* 8761 0
+ 6663 8846
+ 5 1004
+ 5 8848
+ 51 8849
+ 8850 8758
+ 8850 1
= 8851 8852
= 8758 1
* 3059 0
mul0 3059
law 8856
= 8758 8077
refl 8846
law 8859
subst 8858 8761 3059 8834 8860
subst 8854 8855 0 8857 8861
refl 8847
law 8863
subst 8853 8846 0 8862 8864
+ 1 8758
= 8759 8866
+ 5673 8846
refl 8868
law 8869
subst 8867 5673 6663 6737 8870
subst 8760 8847 8843 8865 8871
subst 8760 8843 6663 8845 8872
subst 8760 6663 8763 8842 8873
subst 8756 198 5 8757 8874
subst 8746 6 17 8751 8875
mp 8742 8743 8876
intro 8877
mp 8738 8739 8878
intro 8879
mp 8733 2385 8880
intro 8881
gen 8882
mp 201 8725 8883
intro 8884
dne 8885
intro 8886
intro 8887
gen 8888
gen 8889
mp 1834 8718 8890
intro 8891
+ 503 735
= 8893 1805
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
+ 503 737
= 1804 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
+ 6129 2470
* 477 132
+ 8910 2472
= 8909 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
+ 8910 2470
= 8919 2910
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
all 8924
imp 8925 89
= 8909 2910
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8926 8933
imp 8918 8934
+ 6296 2527
= 8936 3609
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
= 8936 3618
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 3625 8950
imp 8943 8951
all 8952
= 7902 8623
imp 8954 89
all 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8630 8960
imp 7910 8961
all 8962
all 8963
spec 669 132 2385
spec 8964 153 8965
spec 8953 69 8966
spec 8935 70 8967
+ 477 2472
= 2615 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
+ 5554 2470
+ 5444 2472
= 8977 8978
imp 8979 89
all 8980
imp 8981 89
imp 8982 89
all 8983
imp 8984 89
imp 8976 8985
+ 1165 2527
= 8987 3609
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
* 1165 17
+ 8995 2527
= 8996 7892
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 8994 9003
all 9004
spec 7922 117 7923
spec 9005 17 9006
spec 8986 5 9007
mp 745 9008 2385
mp 8908 8968 9009
= 7214 3590
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
+ 1779 2470
+ 1781 2472
= 9018 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
imp 9017 9026
+ 477 2527
= 9028 3609
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
* 17 477
+ 9036 2527
+ 1781 2529
= 9037 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9035 9045
all 9046
+ 1779 3901
+ 1781 3903
= 9048 9049
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 7910 9056
all 9057
all 9058
spec 1793 132 2385
spec 9059 5 9060
spec 9047 1 9061
spec 9027 17 9062
mp 1803 9063 2385
mp 8900 9010 9064
intro 9065
intro 9066
gen 9067
gen 9068
gen 9069
gen 9070
gen 9071
mp 1819 8892 9072
intro 9073
+ 1413 735
* 117 132
+ 9076 737
= 9075 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
* 132 734
+ 9085 2470
* 132 477
+ 9087 2472
= 9086 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
all 9093
imp 9094 89
* 734 281
+ 1413 9096
= 9097 9077
imp 9098 89
all 9099
imp 9100 89
spec 9093 69 2385
* 477 69
+ 1779 9103
* 477 70
+ 1781 9105
= 9104 9106
spec 9099 70 2385
= 9097 1
* 17 580
+ 477 5554
* 117 9111
= 9112 1
* 17 581
+ 132 735
* 117 9115
= 9116 1
* 1 9036
+ 9118 1781
* 734 153
+ 9076 9120
= 1 9121
= 9121 1
+ 1781 9118
+ 9076 1
+ 1 9076
= 9125 9126
spec 15 1781 2385
spec 9127 9118 9128
= 9121 9125
= 9120 1
* 477 5302
* 734 6177
= 9133 1
* 1 5444
* 734 117
* 5 9136
= 9137 59
* 1 734
= 737 9139
spec 66 477 2385
spec 9140 17 9141
refl 9135
law 9143
subst 9138 5444 9036 9142 9144
* 1 477
* 9146 17
* 1453 1
* 5 737
= 9148 9149
spec 86 1 2385
spec 85 477 9151
spec 9150 17 9152
* 571 17
* 735 117
= 9155 1573
spec 9140 1 9141
refl 9154
law 9158
subst 9156 571 9146 9157 9159
= 1 9155
* 735 1
* 734 59
= 9162 9163
* 2470 1
* 1165 59
= 9165 9166
all 9167
spec 86 477 2385
spec 9168 1 9169
spec 9164 17 9170
subst 9161 9154 9132 9171 9159
subst 9134 9154 9147 9160 9172
subst 9134 9147 9135 9153 9173
subst 9134 9135 9118 9145 9174
= 9120 737
spec 4764 1 4765
refl 9105
law 9178
subst 9176 70 5302 9177 9179
subst 9131 9132 9118 9175 9180
refl 9106
law 9182
subst 9130 9105 9118 9181 9183
subst 9123 9124 9119 9129 9184
subst 9122 9106 9119 9185 9183
+ 9146 117
* 17 9187
+ 1453 132
* 117 9189
= 9190 1
* 17 9146
+ 9192 1781
* 117 1453
+ 9194 9076
= 9195 9126
= 9194 1
* 5302 477
* 6177 1
* 5 315
= 9199 9200
spec 85 17 9151
spec 9201 477 9202
* 70 477
* 153 734
= 9205 9139
refl 9204
law 9207
subst 9206 70 5302 9177 9208
= 1 9205
* 153 1
* 117 59
= 9211 9212
* 448 1
* 132 59
= 9214 9215
all 9216
spec 86 17 2385
spec 9217 1 9218
spec 9213 477 9219
subst 9210 9204 9192 9220 9208
subst 9197 9204 9198 9209 9221
subst 9197 9198 9118 9203 9222
refl 9193
law 9224
subst 9196 9192 9118 9223 9225
+ 1453 1
* 117 9227
+ 9194 315
= 9228 9229
* 132 8
+ 448 450
= 9231 9232
all 9233
spec 74 17 2385
spec 9234 9146 9235
spec 9230 117 9236
subst 9191 9193 9119 9226 9237
= 9116 315
= 9115 1
+ 117 9146
spec 6359 9146 6360
= 9115 133
refl 581
law 9244
subst 9243 571 9146 9157 9245
subst 9240 9241 9187 9242 9246
refl 9114
law 9248
subst 9239 581 9187 9247 9249
subst 9117 9188 9119 9238 9250
subst 9117 9119 9106 9186 9251
= 9112 315
refl 9110
law 9254
subst 9253 580 581 2385 9255
subst 9113 9114 9106 9252 9256
* 5 9036
+ 9258 1779
= 1 9112
+ 910 132
* 17 9261
* 17 734
+ 9263 477
* 117 9264
= 9265 1
* 17 910
+ 9267 1779
* 117 9263
+ 9269 1413
+ 1 1413
= 9270 9271
= 9269 1
* 4759 477
* 1781 1
* 17 315
= 9275 9276
all 9213
spec 86 5 2385
spec 9278 17 9279
spec 9277 477 9280
* 69 477
* 281 734
= 9283 9139
refl 9282
law 9285
subst 9284 69 4759 4766 9286
= 1 9283
* 281 1
* 117 70
= 9289 9290
spec 9217 5 9218
spec 9291 477 9292
subst 9288 9282 9267 9293 9286
subst 9273 9282 9274 9287 9294
subst 9273 9274 9258 9281 9295
refl 9268
law 9297
subst 9272 9267 9258 9296 9298
+ 9263 1
* 117 9300
+ 9269 315
= 9301 9302
spec 9234 910 9235
spec 9303 132 9304
subst 9266 9268 9259 9299 9305
= 9111 1
+ 132 910
+ 1 477
= 5439 9309
spec 15 132 2385
spec 9310 910 9311
= 9111 5439
spec 9140 5 9141
refl 580
law 9315
subst 9313 568 910 9314 9316
subst 9307 9308 9261 9312 9317
subst 9253 580 9261 9318 9255
subst 9113 9262 9259 9306 9319
subst 9260 9110 9259 9320 9255
+ 1779 9258
+ 1413 1
= 9323 9271
spec 15 1779 2385
spec 9324 9258 9325
= 9097 9323
= 9096 1
* 477 4759
* 734 1781
= 9330 1
* 5 5444
* 17 9136
= 9333 70
refl 9332
law 9335
subst 9334 5444 9036 9142 9336
* 910 17
* 9263 1
* 17 737
= 9339 9340
spec 9278 477 9279
spec 9341 17 9342
* 568 17
* 5554 117
= 9345 1573
refl 9344
law 9347
subst 9346 568 910 9314 9348
= 1 9345
* 5554 1
* 734 70
= 9351 9352
spec 9168 5 9169
spec 9353 17 9354
subst 9350 9344 9329 9355 9348
subst 9331 9344 9338 9349 9356
subst 9331 9338 9332 9343 9357
subst 9331 9332 9258 9337 9358
= 9096 737
refl 9103
law 9361
subst 9360 69 4759 4766 9362
subst 9328 9329 9258 9359 9363
refl 9104
law 9365
subst 9327 9103 9258 9364 9366
subst 9109 9322 9259 9326 9367
subst 9109 9259 9110 9321 9368
subst 9109 9110 9106 9257 9369
mp 9107 9108 9370
intro 9371
mp 9101 9102 9372
intro 9373
mp 9095 2385 9374
intro 9375
gen 9376
mp 584 2385 9377
intro 9378
dne 9379
mp 9084 2385 9380
intro 9381
gen 9382
mp 587 2385 9383
intro 9384
dne 9385
intro 9386
gen 9387
gen 9388
gen 9389
gen 9390
mp 1794 9074 9391
intro 9392
imp 1695 1468
all 9394
all 9395
imp 9396 1713
imp 9397 89
imp 9398 89
imp 890 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 1743 1468
all 9408
all 9409
s 9076
+ 9411 1
= 9412 1752
imp 9413 89
all 9414
imp 9415 89
+ 1757 9076
= 17 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9416 9422
imp 9423 89
imp 9424 89
imp 9410 9425
imp 9426 89
imp 9427 89
imp 890 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9407 9436
spec 1446 1 2385
spec 1445 51 9438
spec 9437 1 9439
spec 1724 1 2385
mp 1724 9440 9441
gen 9442
mp 1778 9393 9443
intro 9444
+ 1653 9096
= 9446 8901
imp 9447 89
all 9448
imp 9449 89
spec 8916 69 2385
+ 151 9103
+ 281 9105
= 9452 9453
spec 9448 70 2385
= 9446 1
* 580 17
* 9111 117
= 9458 1
* 581 17
* 9115 117
= 9461 1
+ 503 9120
= 1 9463
= 9463 1
+ 1 9120
= 9463 9466
spec 6189 17 6190
refl 9453
law 9469
subst 9467 281 1781 9468 9470
subst 9465 9106 9124 9184 9471
subst 9465 9124 9119 9129 9472
subst 9464 9453 9119 9473 9470
* 9187 17
* 9189 117
= 9476 1
+ 9147 281
* 1453 117
+ 9479 503
= 9480 1
+ 9118 281
* 5 7240
+ 9483 503
+ 9483 1
= 9484 9485
refl 9482
law 9487
subst 9486 281 1781 9468 9488
+ 1 503
= 9480 9490
= 9479 1
subst 9492 9135 9118 9145 9153
refl 9478
law 9494
subst 9491 9147 9118 9493 9495
subst 9481 9482 9119 9489 9496
* 9189 1
+ 9148 450
= 9498 9499
* 17 1165
+ 9501 5
* 9502 1
* 9501 1
+ 9504 59
= 9503 9505
all 9506
spec 80 9146 2385
spec 9507 117 9508
spec 9500 17 9509
subst 9477 9478 9119 9497 9510
= 9461 1573
refl 9460
law 9513
subst 9512 581 9187 9247 9514
subst 9462 9475 9119 9511 9515
subst 9462 9119 9453 9474 9516
= 9458 1573
refl 9457
law 9519
subst 9518 580 581 2385 9520
subst 9459 9460 9453 9517 9521
= 1 9458
* 9261 17
* 9264 117
= 9525 1
+ 9338 151
* 9263 117
+ 9528 1653
= 9529 1
+ 9258 151
* 17 7240
+ 9532 1653
+ 9532 1
= 9533 9534
= 571 9146
spec 66 132 2385
spec 9536 17 9537
refl 9531
law 9539
subst 9535 151 1779 9538 9540
+ 1 1653
= 9529 9542
= 9528 1
subst 9544 9332 9258 9337 9343
refl 9527
law 9546
subst 9543 9338 9258 9545 9547
subst 9530 9531 9259 9541 9548
* 9264 1
+ 9339 571
= 9550 9551
* 117 1165
+ 9553 5
* 9554 1
* 9553 1
+ 9556 59
= 9555 9557
all 9558
spec 80 910 2385
spec 9559 132 9560
spec 9552 17 9561
subst 9526 9527 9259 9549 9562
subst 9518 580 9261 9318 9520
subst 9459 9524 9259 9563 9564
subst 9523 9457 9259 9565 9520
+ 1 9096
= 9446 9567
refl 9452
law 9569
subst 9568 151 1779 9538 9570
subst 9456 9104 9322 9367 9571
subst 9456 9322 9259 9326 9572
subst 9456 9259 9457 9566 9573
subst 9456 9457 9453 9522 9574
mp 9454 9455 9575
intro 9576
mp 9450 9451 9577
intro 9578
mp 8918 2385 9579
intro 9580
gen 9581
mp 584 2385 9582
intro 9583
dne 9584
mp 8908 2385 9585
intro 9586
gen 9587
mp 587 2385 9588
intro 9589
dne 9590
intro 9591
gen 9592
gen 9593
gen 9594
gen 9595
mp 1739 9445 9596
intro 9597
= 9412 1699
imp 9599 89
all 9600
imp 9601 89
+ 1704 9076
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 89
imp 9396 9611
imp 9612 89
imp 9613 89
imp 890 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 1495 9622
spec 1445 0 9438
spec 9623 51 9624
spec 944 1 2385
mp 944 9625 9626
subst 9407 55 1 3962 9627
gen 9628
mp 1725 9598 9629
intro 9630
imp 1409 1630
all 9632
all 9633
imp 9634 1511
imp 9635 89
imp 9636 89
imp 890 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
+ 1310 1405
= 174 9646
imp 9647 89
all 9648
imp 9649 89
imp 9650 1630
all 9651
all 9652
+ 734 475
s 9654
* 9655 5
s 9656
= 1655 9657
imp 9658 89
all 9659
imp 9660 89
* 1 9657
+ 9662 1653
= 17 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9661 9668
imp 9669 89
imp 9670 89
imp 9653 9671
imp 9672 89
imp 9673 89
imp 890 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 9645 9682
all 9683
imp 1686 9684
all 9685
imp 894 1542
all 9687
all 9688
imp 9689 1484
imp 9690 89
imp 9691 89
imp 890 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
+ 1165 0
= 174 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 1542
all 9706
all 9707
+ 477 0
s 9709
* 9710 5
s 9711
= 7653 9712
imp 9713 89
all 9714
imp 9715 89
* 1 9712
+ 9717 503
= 17 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9716 9723
imp 9724 89
imp 9725 89
imp 9708 9726
imp 9727 89
imp 9728 89
imp 890 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9700 9737
all 9738
ind 1686
+ 1310 0
= 174 9741
imp 9742 89
all 9743
imp 9744 89
imp 9745 1630
all 9746
all 9747
+ 734 0
s 9749
* 9750 5
s 9751
= 498 9752
imp 9753 89
all 9754
imp 9755 89
* 1 9752
+ 9757 117
= 17 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9756 9763
imp 9764 89
imp 9765 89
imp 9748 9766
imp 9767 89
imp 9768 89
imp 890 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 894 1630
all 9778
all 9779
imp 9780 1484
imp 9781 89
imp 9782 89
imp 890 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
imp 9791 384
spec 1497 117 2385
spec 9792 1 9793
mp 9700 9794 2385
subst 361 1 51 9795 5333
subst 5331 51 1 9796 5335
subst 5301 59 5 9797 5307
= 1 6365
refl 8399
law 9800
subst 9799 8399 17 8403 9801
subst 3950 17 8399 9802 2385
subst 9777 5 59 9798 9803
intro 9804
gen 9805
mp 9739 9740 9806
= 5 9146
imp 9808 89
imp 3361 9809
imp 9810 89
imp 9811 89
all 9812
= 174 6420
imp 9814 89
all 9815
imp 9816 89
imp 9817 2694
all 9818
all 9819
s 478
* 9821 5
s 9822
= 498 9823
imp 9824 89
all 9825
imp 9826 89
* 1 9823
+ 9828 117
= 17 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9827 9834
imp 9835 89
imp 9836 89
imp 9820 9837
imp 9838 89
imp 9839 89
imp 890 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 3279 7438
all 9849
all 9850
imp 9851 3322
imp 9852 89
imp 9853 89
imp 890 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
= 5 9139
imp 9863 89
imp 9862 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9848 9869
imp 1409 7438
all 9871
all 9872
imp 9873 1511
imp 9874 89
imp 9875 89
imp 890 9876
imp 9877 89
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
all 9882
imp 9883 89
imp 1526 7829
all 9885
all 9886
imp 9887 1561
imp 9888 89
imp 9889 89
imp 890 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 9895 89
all 9896
imp 9897 89
* 1 1165
= 5 9899
imp 9900 89
imp 9898 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9884 9906
all 9907
spec 1583 132 2385
spec 9908 5 9909
spec 9870 1 9910
mp 9645 9911 2385
+ 1343 6420
= 174 9913
imp 9914 89
all 9915
imp 9916 89
imp 9917 2694
all 9918
all 9919
+ 1165 478
s 9921
* 9922 5
s 9923
= 6131 9924
imp 9925 89
all 9926
imp 9927 89
* 1 9924
+ 9929 6129
= 17 9930
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 9928 9935
imp 9936 89
imp 9937 89
imp 9920 9938
imp 9939 89
imp 9940 89
imp 890 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
+ 2678 8172
= 174 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 7438
all 9955
all 9956
s 9646
* 9958 5
s 9959
= 498 9960
imp 9961 89
all 9962
imp 9963 89
* 1 9960
+ 9965 117
= 17 9966
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
imp 9964 9971
imp 9972 89
imp 9973 89
imp 9957 9974
imp 9975 89
imp 9976 89
imp 890 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
* 315 477
* 448 734
= 9987 1
* 117 9146
* 132 1453
= 9990 450
subst 333 5 9146 2385 4041
refl 9989
law 9993
subst 9991 9146 5 9992 9994
* 1 1413
= 1 9990
= 9990 1
* 1573 477
* 5 132
* 10000 1
* 5 450
= 10001 10002
spec 85 117 9151
spec 10003 477 10004
= 9987 9139
spec 6189 1 6190
refl 9986
law 10008
subst 10006 315 1573 10007 10009
= 1 9987
* 568 1
* 477 59
= 10012 10013
all 10014
spec 86 117 2385
spec 10015 1 10016
spec 9216 477 10017
subst 10011 9986 9989 10018 10009
subst 9998 9986 9999 10010 10019
subst 9998 9999 9996 10005 10020
subst 9997 9989 9996 10021 9994
subst 9988 9999 9996 10005 10010
subst 9988 9996 9989 10022 10023
subst 9988 9989 153 9995 10024
imp 708 7438
all 10026
all 10027
* 1165 132
* 10029 1343
s 10030
+ 10031 1
= 10032 2336
imp 10033 89
all 10034
imp 10035 89
+ 2341 10030
= 17 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10036 10042
imp 10043 89
imp 10044 89
imp 10028 10045
imp 10046 89
imp 10047 89
imp 890 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
s 138
+ 132 173
+ 477 117
s 10059
= 10060 1
+ 51 567
+ 477 233
= 1 10063
= 10063 1
+ 132 2796
+ 477 6328
= 10067 1
+ 51 138
+ 51 10059
= 10070 221
spec 9310 17 9311
refl 10069
law 10073
subst 10071 138 567 10072 10074
+ 477 221
+ 51 5439
= 10076 10077
+ 734 8
+ 5 5549
= 10079 10080
all 10081
spec 34 132 2385
spec 10082 51 10083
spec 10078 17 10084
subst 10068 10069 10062 10075 10085
= 10063 5439
refl 10058
law 10088
subst 10087 173 2796 8413 10089
subst 10065 10066 10062 10086 10090
subst 10064 10058 10062 10091 10089
+ 567 51
+ 117 477
+ 10094 51
= 10095 1
+ 17 6330
spec 7514 132 7520
+ 17 6362
+ 477 51
+ 117 10100
= 10101 118
spec 9310 51 9311
refl 10099
law 10104
subst 10102 6362 6330 10103 10105
+ 10094 1
+ 117 5439
= 10107 10108
spec 7539 132 7540
spec 10109 51 10110
subst 10096 10099 10097 10106 10111
subst 10096 10097 10062 10098 10112
s 567
= 1 10095
+ 567 0
s 10116
+ 10094 0
s 10118
= 10119 198
add0 567
law 10121
refl 10117
law 10123
subst 10120 10116 567 10122 10124
addS 567 0
law 10126
subst 10096 10117 10114 10125 10127
refl 10093
law 10129
subst 10115 10093 10114 10128 10130
= 10060 198
refl 10057
law 10133
subst 10132 138 567 10072 10134
subst 10061 10114 10093 10131 10135
subst 10061 10093 10062 10113 10136
subst 10061 10062 10058 10092 10137
+ 1343 1165
= 174 10139
imp 10140 89
all 10141
imp 10142 89
imp 10143 2694
all 10144
all 10145
s 9136
+ 10147 1
+ 1165 477
s 10149
* 10150 5
s 10151
= 10148 10152
imp 10153 89
all 10154
imp 10155 89
* 1 10152
+ 10157 9136
= 17 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10156 10163
imp 10164 89
imp 10165 89
imp 10146 10166
imp 10167 89
imp 10168 89
imp 890 10169
imp 10170 89
imp 10171 89
all 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
+ 2678 1310
= 174 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 7438
all 10183
all 10184
s 1645
* 10186 5
s 10187
= 498 10188
imp 10189 89
all 10190
imp 10191 89
* 1 10188
+ 10193 117
= 17 10194
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
imp 10192 10199
imp 10200 89
imp 10201 89
imp 10185 10202
imp 10203 89
imp 10204 89
imp 890 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
s 10178
= 174 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 7438
all 10219
all 10220
* 117 1343
s 10222
+ 10223 1
s 10186
* 10225 5
s 10226
= 10224 10227
imp 10228 89
all 10229
imp 10230 89
* 1 10227
+ 10232 10222
= 17 10233
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
imp 10231 10238
imp 10239 89
imp 10240 89
imp 10221 10241
imp 10242 89
imp 10243 89
imp 890 10244
imp 10245 89
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 10213 10252
imp 1409 7829
all 10254
all 10255
* 117 2678
s 10257
+ 10258 1
= 10259 1418
imp 10260 89
all 10261
imp 10262 89
+ 1423 10257
= 17 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10263 10269
imp 10270 89
imp 10271 89
imp 10256 10272
imp 10273 89
imp 10274 89
imp 890 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 7843 10283
all 10284
spec 1446 477 2385
spec 10285 138 10286
spec 10253 315 10287
* 1165 117
s 10289
+ 10290 1
= 10291 10188
imp 10292 89
all 10293
imp 10294 89
+ 10193 10289
= 17 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10295 10301
imp 10302 89
imp 10303 89
imp 10185 10304
imp 10305 89
imp 10306 89
imp 890 10307
imp 10308 89
imp 10309 89
all 10310
imp 10311 89
imp 10312 89
all 10313
imp 10314 89
imp 9862 10315
spec 10316 1 2385
mp 3361 10317 2385
mp 10177 10288 10318
subst 10056 10057 10058 10138 10319
subst 9985 9986 153 10025 10320
intro 10321
mp 9808 2385 2385
intro 10323
intro 10324
mp 9810 2385 10325
intro 10326
dne 10327
mp 9808 10322 10328
intro 10329
mp 3361 2385 2385
intro 10331
intro 10332
mp 9810 2385 10333
intro 10334
dne 10335
mp 3361 10330 10336
intro 10337
mp 9811 10338 2385
mp 9949 2385 10339
intro 10340
gen 10341
mp 9813 9912 10342
intro 10343
dne 10344
intro 10345
gen 10346
intro 10347
gen 10348
mp 9686 9807 10349
intro 10350
gen 10351
gen 10352
gen 10353
mp 1691 9631 10354
intro 10355
imp 9817 1542
all 10357
all 10358
= 476 9823
imp 10360 89
all 10361
imp 10362 89
+ 9828 132
= 17 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10363 10369
imp 10370 89
imp 10371 89
imp 10359 10372
imp 10373 89
imp 10374 89
imp 890 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10359 9837
imp 10384 89
imp 10385 89
imp 890 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 109
imp 10383 10395
all 10396
all 10397
imp 1612 10398
all 10399
= 476 877
imp 10401 89
all 10402
imp 10403 89
+ 882 132
= 17 10405
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 10404 10410
imp 10411 89
imp 10412 89
imp 8031 10413
imp 10414 89
imp 10415 89
imp 890 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 8042 109
imp 10424 10425
all 10426
all 10427
ind 1612
imp 9700 384
spec 1497 17 2385
spec 10430 1 10431
mp 8042 10432 2385
subst 361 1 51 10433 5333
spec 10430 5 10431
mp 10424 10435 2385
subst 519 51 1 10434 10436
intro 10437
intro 10438
gen 10439
gen 10440
mp 10428 10429 10441
= 17 6188
imp 10443 89
imp 3333 10444
imp 10445 89
imp 10446 89
all 10447
= 174 8172
imp 10449 89
all 10450
imp 10451 89
imp 10452 1630
all 10453
all 10454
s 1405
* 10456 5
s 10457
= 498 10458
imp 10459 89
all 10460
imp 10461 89
* 1 10458
+ 10463 117
= 17 10464
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 10462 10469
imp 10470 89
imp 10471 89
imp 10455 10472
imp 10473 89
imp 10474 89
imp 890 10475
imp 10476 89
imp 10477 89
all 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
= 174 1343
imp 10484 89
all 10485
imp 10486 89
imp 10487 2694
all 10488
all 10489
* 6420 5
s 10491
= 498 10492
imp 10493 89
all 10494
imp 10495 89
* 1 10492
+ 10497 117
= 17 10498
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 10496 10503
imp 10504 89
imp 10505 89
imp 10490 10506
imp 10507 89
imp 10508 89
imp 890 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 10517 9809
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10483 10522
imp 1409 2694
all 10524
all 10525
imp 10526 1511
imp 10527 89
imp 10528 89
imp 890 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 7463 9864
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 10537 10542
all 10543
spec 1583 117 2385
spec 10544 17 10545
spec 10523 5 10546
mp 10383 10547 2385
= 17 9146
imp 10549 89
imp 10517 10550
imp 10551 89
imp 10552 89
all 10553
= 476 10458
imp 10555 89
all 10556
imp 10557 89
+ 10463 132
= 17 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
imp 10566 89
imp 10455 10567
imp 10568 89
imp 10569 89
imp 890 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
= 174 8235
imp 10579 89
all 10580
imp 10581 89
imp 10582 2694
all 10583
all 10584
s 6420
* 10586 5
s 10587
= 498 10588
imp 10589 89
all 10590
imp 10591 89
* 1 10588
+ 10593 117
= 17 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10592 10599
imp 10600 89
imp 10601 89
imp 10585 10602
imp 10603 89
imp 10604 89
imp 890 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
= 174 2678
imp 10614 89
all 10615
imp 10616 89
imp 10617 7438
all 10618
all 10619
* 8172 5
s 10621
= 498 10622
imp 10623 89
all 10624
imp 10625 89
* 1 10622
+ 10627 117
= 17 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 10626 10633
imp 10634 89
imp 10635 89
imp 10620 10636
imp 10637 89
imp 10638 89
imp 890 10639
imp 10640 89
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 9864
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10613 10652
spec 9908 117 9909
spec 10653 5 10654
mp 10578 10655 2385
= 117 17
= 9263 1
mp 10549 2385 2385
intro 10659
intro 10660
mp 10551 2385 10661
intro 10662
dne 10663
subst 313 17 9146 10664 2873
= 9263 9139
= 476 10492
imp 10667 89
all 10668
imp 10669 89
+ 10497 132
= 17 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10670 10676
imp 10677 89
imp 10678 89
imp 10490 10679
imp 10680 89
imp 10681 89
imp 890 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
= 3926 10622
imp 10691 89
all 10692
imp 10693 89
+ 10627 477
= 17 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10694 10700
imp 10701 89
imp 10702 89
imp 10620 10703
imp 10704 89
imp 10705 89
imp 890 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10647 519
imp 10714 10715
= 174 7422
imp 10717 89
all 10718
imp 10719 89
imp 10720 7829
all 10721
all 10722
* 8235 5
s 10724
= 476 10725
imp 10726 89
all 10727
imp 10728 89
* 1 10725
+ 10730 132
= 17 10731
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
imp 10729 10736
imp 10737 89
imp 10738 89
imp 10723 10739
imp 10740 89
imp 10741 89
imp 890 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
= 498 10725
imp 10751 89
all 10752
imp 10753 89
+ 10730 117
= 17 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10754 10760
imp 10761 89
imp 10762 89
imp 10723 10763
imp 10764 89
imp 10765 89
imp 890 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 109
imp 10750 10775
all 10776
spec 10777 5 2385
spec 10716 1 10778
= 117 910
imp 10780 89
imp 10690 10781
mp 10690 2385 2385
intro 10783
intro 10784
mp 10782 2385 10785
intro 10786
dne 10787
mp 10690 10779 10788
mp 10517 2385 2385
intro 10790
intro 10791
mp 10551 2385 10792
intro 10793
dne 10794
mp 10517 10789 10795
refl 910
law 10797
subst 10666 5 1 10796 10798
subst 10658 9146 17 10665 10799
mp 10780 2385 2385
intro 10801
intro 10802
mp 10782 2385 10803
intro 10804
dne 10805
subst 3559 910 17 10800 10806
mp 10657 2385 10807
intro 10808
gen 10809
mp 10554 10656 10810
intro 10811
dne 10812
mp 37 2385 10813
intro 10814
gen 10815
mp 10448 10548 10816
intro 10817
dne 10818
intro 10819
intro 10820
gen 10821
gen 10822
intro 10823
gen 10824
mp 10400 10442 10825
gen 10826
mp 1614 10356 10827
intro 10828
imp 10448 89
= 117 9146
imp 10831 89
imp 10517 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
s 5116
= 7 10838
imp 10839 89
all 10840
imp 10841 89
* 1 10838
+ 10843 5
= 117 10844
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 10842 10849
imp 10850 89
imp 10851 89
all 10852
= 477 902
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 900 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
all 10863
spec 1002 5 2385
spec 10864 1 10865
spec 1000 117 10866
= 132 9139
imp 10868 89
imp 10647 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
spec 10872 1 2385
= 132 883
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 881 10880
imp 10881 89
= 734 902
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 900 10887
imp 10888 89
= 734 1622
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 1621 10894
imp 10895 89
imp 10889 10896
imp 3279 10897
all 10898
all 10899
= 174 3284
imp 10901 89
all 10902
imp 10903 89
+ 3289 17
= 132 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10904 10910
imp 10911 89
imp 10912 89
imp 10900 10913
imp 10914 89
imp 10915 89
imp 10882 10916
imp 10917 89
imp 10918 89
all 10919
imp 10920 89
spec 10515 17 2385
= 875 5990
imp 10923 89
all 10924
imp 10925 89
* 1 5990
+ 10927 51
= 117 10928
imp 10929 89
all 10930
imp 10931 89
imp 10932 89
imp 10926 10933
imp 10934 89
* 913 132
s 10936
= 1529 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 1527
= 477 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
imp 1363 10950
imp 1526 10951
all 10952
all 10953
imp 10954 10852
imp 10955 89
imp 10956 89
imp 10935 10957
imp 10958 89
spec 10919 5 2385
mp 10935 2385 2385
= 498 8172
imp 10962 89
all 10963
imp 10964 89
= 7 1043
imp 10966 89
all 10967
imp 10968 89
* 1 1043
+ 10970 5
= 734 10971
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 10969 10976
imp 10977 89
* 2020 477
s 10979
= 1617 10980
imp 10981 89
all 10982
imp 10983 89
* 1 10980
+ 10985 1615
= 734 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10984 10991
imp 10992 89
imp 10978 10993
imp 10965 10994
* 913 734
s 10996
= 2681 10997
imp 10998 89
all 10999
imp 11000 89
* 1 10997
+ 11002 2679
= 1165 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11001 11008
imp 11009 89
imp 1174 11010
imp 10582 11011
all 11012
spec 11013 5 2385
spec 10995 1 11014
+ 1165 1
= 11016 6420
imp 11017 89
all 11018
imp 11019 89
= 498 1310
imp 11021 89
all 11022
imp 11023 89
+ 1310 1
= 11025 5
imp 11026 89
all 11027
imp 11028 89
imp 11029 5015
imp 11024 11030
spec 5236 734 5237
spec 11031 1405 11032
mp 1526 11033 2385
spec 107 734 2385
mp 11020 11034 11035
mp 9817 11015 11036
mp 1363 11037 2385
intro 11038
intro 11039
gen 11040
gen 11041
mp 10954 2385 11042
mp 10851 11043 2385
intro 11044
mp 10956 10961 11045
intro 11046
mp 10959 10960 11047
intro 11048
mp 10921 10922 11049
intro 11050
mp 10517 2385 11051
* 9821 17
s 11053
= 1455 11054
imp 11055 89
all 11056
imp 11057 89
* 1 11054
+ 11059 1453
= 117 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
= 476 11054
imp 11068 89
all 11069
imp 11070 89
+ 11059 132
= 117 11072
imp 11073 89
all 11074
imp 11075 89
imp 11076 89
imp 11071 11077
imp 11078 89
* 10456 117
s 11080
= 3926 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 477
= 132 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
= 7 11081
imp 11095 89
all 11096
imp 11097 89
+ 11086 5
= 132 11099
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
imp 11098 11104
imp 11105 89
imp 11106 3559
imp 11094 11107
* 10586 132
s 11109
= 174 11110
imp 11111 89
all 11112
imp 11113 89
* 1 11110
+ 11115 17
= 477 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
= 7 11110
imp 11124 89
all 11125
imp 11126 89
+ 11115 5
= 477 11128
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11127 11133
imp 11134 89
imp 11135 109
imp 11123 11136
all 11137
= 174 1043
imp 11139 89
all 11140
imp 11141 89
+ 10970 17
= 734 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11142 11148
imp 11149 89
imp 10978 109
imp 11150 11151
all 11152
all 11153
= 1165 1117
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 1115 11159
imp 11160 89
= 1165 1238
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
imp 1237 11166
imp 11167 89
imp 11168 109
imp 11161 11169
all 11170
all 11171
all 11172
spec 1251 17 2385
spec 11173 5 11174
spec 11154 475 11175
spec 11138 117 11176
spec 11108 9146 11177
mp 11079 11178 2385
= 3926 478
imp 11180 89
all 11181
imp 11182 89
= 5054 1405
imp 11184 89
all 11185
imp 11186 89
* 1405 117
s 11188
= 7 11189
imp 11190 89
all 11191
imp 11192 89
* 1 11189
+ 11194 5
= 132 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11193 11200
imp 11201 89
= 1376 11081
imp 11203 89
all 11204
imp 11205 89
+ 11086 1374
= 132 11207
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
imp 11206 11212
imp 11213 89
imp 11202 11214
imp 11187 11215
imp 9817 10951
all 11217
spec 11218 132 2385
spec 11216 1 11219
spec 97 475 2385
mp 11183 11220 11221
mp 10851 11222 2385
mp 11067 11179 11223
mp 10831 11052 11224
intro 11225
mp 10834 10875 11226
intro 11227
mp 10874 2385 11228
intro 11229
gen 11230
mp 10853 10867 11231
intro 11232
dne 11233
intro 11234
mp 1510 2385 2385
intro 11236
intro 11237
mp 1512 2385 11238
intro 11239
dne 11240
mp 1510 11235 11241
intro 11242
mp 1412 2385 2385
intro 11244
intro 11245
mp 1512 2385 11246
intro 11247
dne 11248
mp 1412 11243 11249
intro 11250
mp 1513 2385 2385
intro 11252
intro 11253
mp 1515 2385 11254
intro 11255
dne 11256
mp 1513 11251 11257
intro 11258
mp 890 2385 2385
intro 11260
intro 11261
mp 1515 2385 11262
intro 11263
dne 11264
mp 890 11259 11265
intro 11266
mp 1516 11267 2385
mp 10837 2385 11268
intro 11269
gen 11270
mp 1518 2385 11271
intro 11272
dne 11273
mp 10830 2385 11274
intro 11275
gen 11276
mp 1521 2385 11277
intro 11278
dne 11279
intro 11280
gen 11281
gen 11282
gen 11283
mp 1584 10829 11284
intro 11285
= 476 5990
imp 11287 89
all 11288
imp 11289 89
+ 10927 132
= 117 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11290 11296
imp 11297 89
= 7 5990
imp 11299 89
all 11300
imp 11301 89
+ 10927 5
= 117 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11302 11308
imp 11309 89
imp 11310 2905
imp 11298 11311
= 174 6051
imp 11313 89
all 11314
imp 11315 89
* 1 6051
+ 11317 17
= 132 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
= 7 6051
imp 11326 89
all 11327
imp 11328 89
+ 11317 5
= 132 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
imp 11329 11335
imp 11336 89
imp 11337 109
imp 11325 11338
all 11339
= 734 1117
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 1115 11345
imp 11346 89
= 734 1238
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 1237 11352
imp 11353 89
imp 11354 109
imp 11347 11355
all 11356
all 11357
all 11358
spec 1251 5 2385
spec 11359 1 11360
spec 1249 0 11361
spec 11340 17 11362
spec 11312 51 11363
mp 1483 11364 2385
mp 890 11365 2385
intro 11366
mp 1483 2385 2385
intro 11368
intro 11369
mp 1485 2385 11370
intro 11371
dne 11372
mp 1483 11367 11373
intro 11374
mp 1471 2385 2385
intro 11376
intro 11377
mp 1485 2385 11378
intro 11379
dne 11380
mp 1471 11375 11381
intro 11382
mp 1486 2385 2385
intro 11384
intro 11385
mp 1488 2385 11386
intro 11387
dne 11388
mp 1486 11383 11389
intro 11390
mp 1488 2385 11262
intro 11392
dne 11393
mp 890 11391 11394
intro 11395
mp 1489 11396 2385
mp 3558 2385 11397
intro 11398
gen 11399
mp 1491 2385 11400
intro 11401
dne 11402
mp 2039 2385 11403
intro 11404
gen 11405
mp 1494 2385 11406
intro 11407
dne 11408
intro 11409
gen 11410
gen 11411
mp 1498 11286 11412
intro 11413
imp 1522 89
all 11415
imp 11416 89
imp 1450 11417
all 11418
imp 1495 89
all 11420
imp 11421 89
ind 1450
spec 11420 51 2385
mp 944 11424 9626
intro 11425
mp 11422 11423 11426
imp 10394 89
all 11428
imp 11429 89
spec 11428 5302 2385
= 7242 9823
imp 11432 89
all 11433
imp 11434 89
+ 9828 7240
= 17 11436
imp 11437 89
all 11438
imp 11439 89
imp 11440 89
imp 11435 11441
imp 11442 89
imp 11443 89
imp 10359 11444
imp 11445 89
imp 11446 89
imp 890 11447
imp 11448 89
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 1572 11455
s 9553
+ 11457 1
= 11458 1418
imp 11459 89
all 11460
imp 11461 89
+ 1423 9553
= 17 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11462 11468
imp 11469 89
imp 11470 89
imp 9634 11471
imp 11472 89
imp 11473 89
imp 890 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 1644 11482
all 11483
spec 1446 17 2385
spec 11484 5 11485
spec 11456 1 11486
mp 1404 11487 2385
mp 1443 11431 11488
intro 11489
mp 11430 2385 11490
intro 11491
gen 11492
mp 1449 2385 11493
intro 11494
dne 11495
intro 11496
gen 11497
mp 11419 11427 11498
gen 11499
mp 1452 11414 11500
intro 11501
s 9085
+ 11503 1
= 11504 9823
imp 11505 89
all 11506
imp 11507 89
+ 9828 9085
= 17 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11508 11514
imp 11515 89
imp 11516 89
imp 10359 11517
imp 11518 89
imp 11519 89
imp 890 11520
imp 11521 89
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
* 477 1165
s 11529
+ 11530 1
= 11531 10458
imp 11532 89
all 11533
imp 11534 89
+ 10463 11529
= 17 11536
imp 11537 89
all 11538
imp 11539 89
imp 11540 89
imp 11535 11541
imp 11542 89
imp 11543 89
imp 10455 11544
imp 11545 89
imp 11546 89
imp 890 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
= 7 1040
imp 11556 89
all 11557
imp 11558 89
* 1 1040
+ 11560 5
= 734 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11559 11566
imp 11567 89
imp 11568 909
imp 10452 11569
all 11570
all 11571
imp 11572 89
imp 11543 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 1174 909
imp 10582 11581
all 11582
all 11583
imp 11584 89
imp 10601 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
= 1343 1312
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 1309 11598
imp 11599 89
imp 11600 909
imp 1303 11601
all 11602
all 11603
imp 11604 89
imp 1299 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
all 11613
all 11614
spec 1335 5 2385
spec 11615 1 11616
spec 1333 233 11617
spec 11593 1779 11618
* 734 1310
s 11620
+ 11621 1
= 11622 10588
imp 11623 89
all 11624
imp 11625 89
+ 10593 11620
= 17 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11626 11632
imp 11633 89
imp 11634 89
imp 10585 11635
imp 11636 89
imp 11637 89
imp 890 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
s 2678
= 174 11647
imp 11648 89
all 11649
imp 11650 89
imp 11651 7438
all 11652
all 11653
* 1165 1343
s 11655
+ 11656 1
s 8172
* 11658 5
s 11659
= 11657 11660
imp 11661 89
all 11662
imp 11663 89
* 1 11660
+ 11665 11655
= 17 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11664 11671
imp 11672 89
imp 11673 89
imp 11654 11674
imp 11675 89
imp 11676 89
imp 890 11677
imp 11678 89
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
all 11683
imp 11684 89
= 117 883
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 881 11690
imp 11691 89
= 477 2686
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 2685 11697
imp 11698 89
imp 10860 11699
imp 10582 11700
all 11701
all 11702
= 117 11627
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 11626 11708
imp 11709 89
imp 11710 89
imp 11703 11711
imp 11712 89
imp 11713 89
imp 11692 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
spec 11683 5 2385
spec 11717 1 2385
= 875 6051
imp 11722 89
all 11723
imp 11724 89
+ 11317 51
= 132 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11725 11731
imp 11732 89
= 221 1405
imp 11734 89
all 11735
imp 11736 89
= 221 6420
imp 11738 89
all 11739
imp 11740 89
* 51 132
s 11742
= 7 11743
imp 11744 89
all 11745
imp 11746 89
* 1 11743
+ 11748 5
= 477 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11747 11754
imp 11755 89
imp 11756 11310
imp 11741 11757
spec 11571 0 2385
spec 11758 51 11759
spec 231 477 2385
mp 11737 11760 11761
mp 11733 11762 2385
mp 890 2385 11763
= 5 1165
imp 11765 89
* 913 477
s 11767
= 1617 11768
imp 11769 89
all 11770
imp 11771 89
* 1 11768
+ 11773 1615
= 734 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11772 11779
imp 11780 89
= 6492 8172
imp 11782 89
all 11783
imp 11784 89
= 2021 8235
imp 11786 89
all 11787
imp 11788 89
* 2020 734
s 11790
= 7 11791
imp 11792 89
all 11793
imp 11794 89
* 1 11791
+ 11796 5
= 1165 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11795 11802
imp 11803 89
* 2020 132
s 11805
= 7 11806
imp 11807 89
all 11808
imp 11809 89
* 1 11806
+ 11811 5
= 477 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11810 11817
imp 11818 89
imp 11804 11819
imp 11789 11820
* 1 1310
imp 1319 11568
imp 11651 11823
all 11824
spec 11825 6 2385
spec 11821 11822 11826
= 2021 6
imp 11828 89
all 11829
imp 11830 89
imp 5015 11831
spec 180 6 2385
spec 11832 1165 11833
mp 3279 11834 2385
mp 11785 11827 11835
= 498 1343
imp 11837 89
all 11838
imp 11839 89
* 233 734
s 11841
= 7 11842
imp 11843 89
all 11844
imp 11845 89
* 1 11842
+ 11847 5
= 1165 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11846 11853
imp 11854 89
= 2681 11791
imp 11856 89
all 11857
imp 11858 89
+ 11796 2679
= 1165 11860
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 11859 11865
imp 11866 89
imp 11855 11867
imp 11840 11868
* 913 1165
s 11870
= 7425 11871
imp 11872 89
all 11873
imp 11874 89
* 1 11871
+ 11876 7423
= 1310 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11875 11882
imp 11883 89
imp 1319 11884
imp 10617 11885
all 11886
spec 11887 5 2385
spec 11869 1 11888
mp 3279 11889 2385
all 11825
s 7422
= 174 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 1353
all 11897
all 11898
= 498 8235
imp 11900 89
all 11901
imp 11902 89
imp 1245 11855
imp 11903 11904
imp 11899 11905
s 7813
= 174 11907
imp 11908 89
all 11909
imp 11910 89
* 173 1343
s 11912
= 7 11913
imp 11914 89
all 11915
imp 11916 89
* 1 11913
+ 11918 5
= 2678 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11917 11924
imp 11925 89
imp 11926 1319
imp 11911 11927
all 11928
all 11929
imp 11568 1319
imp 11651 11931
imp 11930 11932
all 11933
* 173 2678
s 11935
= 7 11936
imp 11937 89
all 11938
imp 11939 89
* 1 11936
+ 11941 5
= 7422 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11940 11947
imp 11948 89
imp 11949 1352
imp 708 11950
all 11951
all 11952
imp 1174 1352
imp 642 11954
imp 11953 11955
all 11956
all 11957
* 173 7422
s 11959
= 7 11960
imp 11961 89
all 11962
imp 11963 89
* 1 11960
+ 11965 5
= 7813 11966
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
imp 11964 11971
imp 11972 89
= 2678 1167
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 1164 11978
imp 11979 89
imp 11973 11980
imp 708 11981
all 11982
all 11983
= 1310 1264
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 1262 11989
imp 11990 89
imp 11991 11926
imp 642 11992
imp 11984 11993
all 11994
all 11995
all 11996
* 173 7813
s 11998
= 7 11999
imp 12000 89
all 12001
imp 12002 89
v n13
* 1 11999
+ 12005 5
= 12004 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12003 12011
imp 12012 89
imp 12013 1174
imp 708 12014
all 12015
all 12016
imp 1363 11949
imp 642 12018
imp 12017 12019
all 12020
all 12021
all 12022
all 12023
v n14
= 12025 1345
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 1342 12030
imp 12031 89
imp 12032 1174
imp 708 12033
all 12034
all 12035
= 7813 1167
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 1164 12041
imp 12042 89
imp 1363 12043
imp 642 12044
imp 12036 12045
all 12046
all 12047
all 12048
all 12049
all 12050
spec 1372 477 2385
spec 12051 132 12052
spec 12024 117 12053
spec 11997 17 12054
spec 11958 6420 12055
spec 11934 5 12056
spec 11906 1 12057
mp 11891 12058 2385
mp 10452 12059 2385
mp 909 12060 2385
mp 11568 11890 12061
mp 11781 11836 12062
intro 12063
= 25 1310
imp 12065 89
all 12066
imp 12067 89
imp 520 5015
imp 126 12069
spec 215 5 2385
spec 12070 1165 12071
imp 5243 126
spec 357 5 2385
spec 12073 1165 12074
mp 10452 12075 2385
mp 12068 12072 12076
mp 11766 12077 2385
mp 3279 12064 12078
mp 1629 2385 12079
intro 12080
* 17 2678
s 12082
+ 12083 1
* 6558 132
s 12085
= 12084 12086
imp 12087 89
all 12088
imp 12089 89
* 1 12086
+ 12091 12082
= 477 12092
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
imp 12090 12097
imp 12098 89
subst 333 5 1165 2385 4041
s 8235
* 12101 132
s 12102
= 2681 12103
imp 12104 89
all 12105
imp 12106 89
* 1 12103
+ 12108 2679
= 477 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12107 12114
imp 12115 89
* 8172 117
s 12117
= 7 12118
imp 12119 89
all 12120
imp 12121 89
* 1 12118
+ 12123 5
= 132 12124
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 12122 12129
imp 12130 89
= 6421 12118
imp 12132 89
all 12133
imp 12134 89
+ 12123 1165
= 132 12136
imp 12137 89
all 12138
imp 12139 89
imp 12140 89
imp 12135 12141
imp 12142 89
+ 8172 1
* 8235 132
s 12145
= 12144 12146
imp 12147 89
all 12148
imp 12149 89
* 1 12146
+ 12151 1310
= 477 12152
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 12150 12157
imp 12158 89
= 7 12146
imp 12160 89
all 12161
imp 12162 89
+ 12151 5
= 477 12164
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 12163 12169
imp 12170 89
= 1165 1
imp 12171 12172
imp 12159 12173
* 11647 477
s 12175
= 174 12176
imp 12177 89
all 12178
imp 12179 89
* 1 12176
+ 12181 17
= 734 12182
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 12180 12187
imp 12188 89
= 7 12176
imp 12190 89
all 12191
imp 12192 89
+ 12181 5
= 734 12194
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12193 12199
imp 12200 89
imp 12201 109
imp 12189 12202
all 12203
= 174 11842
imp 12205 89
all 12206
imp 12207 89
+ 11847 17
= 1165 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12208 12214
imp 12215 89
imp 11855 109
imp 12216 12217
all 12218
all 12219
= 1310 1117
imp 12221 89
all 12222
imp 12223 89
imp 12224 89
imp 1115 12225
imp 12226 89
= 1310 1238
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 1237 12232
imp 12233 89
imp 12234 109
imp 12227 12235
all 12236
all 12237
all 12238
spec 1251 117 2385
spec 12239 17 12240
spec 12220 1165 12241
spec 12204 734 12242
spec 12174 1 12243
* 8172 477
s 12245
= 6421 12246
imp 12247 89
all 12248
imp 12249 89
* 1 12246
+ 12251 1165
= 734 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12250 12257
imp 12258 89
= 12144 8172
imp 12260 89
all 12261
imp 12262 89
+ 8235 1
= 12264 8235
imp 12265 89
all 12266
imp 12267 89
* 8235 734
s 12269
= 7 12270
imp 12271 89
all 12272
imp 12273 89
* 1 12270
+ 12275 5
= 1165 12276
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 12274 12281
imp 12282 89
imp 12283 12171
imp 12268 12284
spec 11825 1165 2385
spec 12285 734 12286
spec 97 6420 2385
mp 12263 12287 12288
mp 12259 12289 2385
mp 12143 12244 12290
= 174 1080
imp 12292 89
all 12293
imp 12294 89
* 1 1080
+ 12296 17
= 477 12297
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 12295 12302
imp 12303 89
subst 12304 5 1165 2385 2385
mp 12131 12291 12305
subst 12116 734 1 12306 2385
subst 12099 1165 5 12100 12307
mp 1629 2385 12308
intro 12309
mp 11766 12081 12310
intro 12311
dne 12312
intro 12313
intro 12314
gen 12315
gen 12316
mp 10455 2385 12317
mp 11543 12318 2385
intro 12319
mp 11546 11764 12320
intro 12321
mp 11549 11721 12322
intro 12323
mp 11719 11720 12324
intro 12325
intro 12326
mp 11572 2385 2385
intro 12328
intro 12329
mp 11574 2385 12330
intro 12331
dne 12332
mp 11572 12327 12333
intro 12334
mp 11543 2385 2385
intro 12336
intro 12337
mp 11574 2385 12338
intro 12339
dne 12340
mp 11543 12335 12341
intro 12342
mp 11575 12343 2385
mp 11685 2385 12344
intro 12345
gen 12346
mp 11577 2385 12347
intro 12348
dne 12349
mp 11646 2385 12350
intro 12351
gen 12352
mp 11580 11619 12353
intro 12354
dne 12355
intro 12356
mp 1299 2385 2385
intro 12358
intro 12359
mp 1394 2385 12360
intro 12361
dne 12362
mp 1299 12357 12363
intro 12364
mp 1392 2385 2385
intro 12366
intro 12367
mp 1394 2385 12368
intro 12369
dne 12370
mp 1392 12365 12371
intro 12372
mp 1395 2385 2385
intro 12374
intro 12375
mp 1397 2385 12376
intro 12377
dne 12378
mp 1395 12373 12379
intro 12380
mp 1397 2385 11262
intro 12382
dne 12383
mp 890 12381 12384
intro 12385
mp 1398 12386 2385
mp 11555 2385 12387
intro 12388
gen 12389
mp 1400 2385 12390
intro 12391
dne 12392
mp 11528 2385 12393
intro 12394
gen 12395
mp 1403 2385 12396
intro 12397
dne 12398
intro 12399
gen 12400
gen 12401
gen 12402
mp 1447 11502 12403
intro 12404
* 233 1165
s 12406
= 7 12407
imp 12408 89
all 12409
imp 12410 89
* 1 12407
+ 12412 5
= 1310 12413
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 12411 12418
imp 12419 89
imp 12420 89
all 12421
imp 1352 89
all 12423
imp 12424 89
= 2678 902
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 900 12430
imp 12431 89
imp 12432 89
all 12433
imp 12434 89
all 12435
spec 1002 734 2385
spec 12436 477 12437
spec 12425 5 12438
= 174 12407
imp 12440 89
all 12441
imp 12442 89
+ 12412 17
= 1310 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12443 12449
imp 12450 89
* 475 1310
s 12452
= 7 12453
imp 12454 89
all 12455
imp 12456 89
* 1 12453
+ 12458 5
= 1343 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 12457 12464
imp 12465 89
* 475 734
s 12467
= 174 12468
imp 12469 89
all 12470
imp 12471 89
* 1 12468
+ 12473 17
= 1165 12474
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 12472 12479
imp 12480 89
= 7 12468
imp 12482 89
all 12483
imp 12484 89
+ 12473 5
= 1165 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 12485 12491
imp 12492 89
imp 12493 109
imp 12481 12494
* 478 1165
s 12496
= 174 12497
imp 12498 89
all 12499
imp 12500 89
* 1 12497
+ 12502 17
= 1310 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 12501 12508
imp 12509 89
= 7 12497
imp 12511 89
all 12512
imp 12513 89
+ 12502 5
= 1310 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12514 12520
imp 12521 89
imp 12522 109
imp 12510 12523
all 12524
* 233 1310
s 12526
= 174 12527
imp 12528 89
all 12529
imp 12530 89
* 1 12527
+ 12532 17
= 1343 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12531 12538
imp 12539 89
= 7 12527
imp 12541 89
all 12542
imp 12543 89
+ 12532 5
= 1343 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12544 12550
imp 12551 89
imp 12552 109
imp 12540 12553
all 12554
all 12555
= 2678 1117
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 1115 12561
imp 12562 89
= 2678 1238
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 1237 12568
imp 12569 89
imp 12570 109
imp 12563 12571
all 12572
all 12573
all 12574
spec 1251 477 2385
spec 12575 132 12576
spec 12556 17 12577
spec 12525 1 12578
spec 12495 5 12579
imp 12466 12493
imp 2904 12581
imp 1303 11927
all 12583
spec 12584 17 2385
spec 12582 1 12585
mp 2893 12586 2385
mp 12420 12587 2385
mp 10978 12580 12588
mp 11150 12589 2385
subst 12466 1 5 12590 2385
mp 12451 2385 12591
intro 12592
gen 12593
mp 12422 12439 12594
intro 12595
dne 12596
intro 12597
intro 12598
intro 12599
gen 12600
gen 12601
gen 12602
gen 12603
gen 12604
gen 12605
gen 12606
mp 1373 12405 12607
intro 12608
imp 1027 969
imp 225 12610
all 12611
+ 477 17
+ 12613 1
= 12614 5
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
imp 12612 12619
imp 12620 89
imp 12621 89
imp 225 12622
imp 12623 89
imp 12624 89
all 12625
+ 734 117
+ 12627 1
= 12628 5
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
imp 972 12633
imp 12634 89
imp 12635 89
imp 225 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
spec 982 118 2385
spec 12641 5 12642
imp 1352 909
imp 1526 12644
all 12645
all 12646
imp 12647 89
imp 1596 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
imp 1319 1271
imp 1303 12657
all 12658
all 12659
imp 12660 89
all 12661
= 5439 5
imp 12663 89
all 12664
imp 12665 89
= 8 477
imp 12667 89
all 12668
imp 12669 89
imp 12670 969
imp 225 12671
all 12672
= 5549 5
imp 12674 89
all 12675
imp 12676 89
imp 1352 1271
imp 1526 12678
all 12679
all 12680
imp 12681 89
all 12682
imp 12683 89
imp 12677 12684
imp 12673 12685
imp 225 12686
= 11016 5
imp 12688 89
all 12689
imp 12690 89
imp 11926 1271
imp 708 12692
all 12693
all 12694
imp 12695 89
all 12696
imp 12697 89
imp 12691 12698
imp 972 12699
imp 225 12700
all 12701
= 7422 1167
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 1164 12707
imp 12708 89
imp 12709 1271
imp 708 12710
all 12711
all 12712
imp 12713 89
all 12714
imp 12715 89
imp 11029 12716
imp 972 12717
imp 225 12718
all 12719
all 12720
spec 1284 132 2385
spec 12721 117 12722
spec 12702 17 12723
spec 12687 1 12724
mp 225 12725 2385
mp 12612 12726 2385
= 5439 12613
imp 12728 89
all 12729
imp 12730 89
= 5549 12627
imp 12732 89
all 12733
imp 12734 89
imp 12632 12677
imp 12735 12736
= 11016 17
imp 12738 89
all 12739
imp 12740 89
imp 113 12691
imp 12741 12742
all 12743
spec 130 132 2385
spec 12744 7536 12745
spec 12737 1 12746
= 7536 7536
spec 12729 5 2385
refl 7536
law 12750
mp 12748 12749 12751
intro 12752
mp 12731 12747 12753
mp 12618 12754 2385
mp 12666 12727 12755
= 3926 3284
imp 12757 89
all 12758
imp 12759 89
+ 3289 477
= 17 12761
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12760 12766
imp 12767 89
imp 11926 909
imp 3279 12769
all 12770
all 12771
imp 12772 89
imp 12768 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
s 6113
= 476 12782
imp 12783 89
all 12784
imp 12785 89
* 1 12782
+ 12787 132
= 5 12788
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 12786 12793
imp 12794 89
= 132 11561
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 11559 12800
imp 12801 89
= 117 11561
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 11559 12807
imp 12808 89
imp 12802 12809
imp 1526 12810
all 12811
all 12812
imp 12813 89
imp 12795 12814
imp 12815 89
imp 12816 89
all 12817
imp 12670 1075
imp 225 12819
all 12820
= 8 734
imp 12822 89
all 12823
imp 12824 89
imp 12825 1148
imp 225 12826
all 12827
* 1405 132
s 12829
= 174 12830
imp 12831 89
all 12832
imp 12833 89
* 1 12830
+ 12835 17
= 5 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12834 12841
imp 12842 89
= 477 1167
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 1164 12848
imp 12849 89
imp 12850 1181
imp 3279 12851
all 12852
all 12853
imp 12854 89
imp 12843 12855
imp 12856 89
imp 12857 89
all 12858
imp 12859 89
imp 965 12860
imp 12828 12861
imp 276 12862
imp 965 1031
imp 225 12864
all 12865
= 5 11143
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
imp 11142 12871
imp 12872 89
= 734 1312
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 1309 12878
imp 12879 89
= 117 1312
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 1309 12885
imp 12886 89
imp 12880 12887
imp 708 12888
all 12889
all 12890
imp 12891 89
imp 12873 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 1027 12897
imp 12866 12898
imp 1023 12899
all 12900
spec 1197 1 2385
spec 1196 5 12902
spec 12901 117 12903
spec 12863 17 12904
mp 303 12905 2385
mp 12821 12906 2385
= 12628 17
imp 12908 89
all 12909
imp 12910 89
= 118 12627
imp 12912 89
all 12913
imp 12914 89
+ 1165 132
= 133 12916
imp 12917 89
all 12918
imp 12919 89
+ 12916 1
= 12921 5
imp 12922 89
all 12923
imp 12924 89
imp 12925 1256
imp 12920 12926
= 5439 17
imp 12928 89
all 12929
imp 12930 89
imp 113 12666
imp 12931 12932
all 12933
spec 130 17 2385
spec 12934 12613 12935
spec 12927 5 12936
+ 17 477
= 12938 12613
spec 12913 477 2385
spec 7527 477 7528
mp 12939 12940 12941
intro 12942
mp 12915 12937 12943
mp 12911 12944 2385
mp 122 12907 12945
= 5054 10492
imp 12947 89
all 12948
imp 12949 89
+ 10497 734
= 17 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12950 12956
imp 12957 89
imp 11949 909
imp 10487 12959
all 12960
all 12961
imp 12962 89
imp 12958 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
spec 12969 1 2385
imp 1352 12809
imp 1526 12973
all 12974
all 12975
imp 12976 89
imp 12795 12977
imp 12978 89
spec 12776 17 2385
mp 12795 2385 2385
= 477 11848
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 11846 12986
imp 12987 89
= 132 11848
imp 12989 89
all 12990
imp 12991 89
imp 12992 89
imp 11846 12993
imp 12994 89
imp 12988 12995
imp 11024 12996
= 477 1312
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 1309 13002
imp 13003 89
imp 12880 13004
imp 10487 13005
all 13006
spec 13007 5 2385
spec 12997 1 13008
mp 1526 13009 2385
* 233 1343
s 13011
= 7 13012
imp 13013 89
all 13014
imp 13015 89
* 1 13012
+ 13017 5
= 2678 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 13016 13023
imp 13024 89
imp 13025 12988
imp 11024 13026
imp 11949 12880
imp 10487 13028
all 13029
spec 13030 5 2385
spec 13027 1 13031
mp 1526 13032 2385
mp 1352 13033 2385
mp 12802 13010 13034
intro 13035
intro 13036
gen 13037
gen 13038
mp 12976 12981 13039
intro 13040
mp 12979 12980 13041
intro 13042
mp 12778 12972 13043
intro 13044
intro 13045
mp 12813 2385 2385
intro 13047
intro 13048
mp 12815 2385 13049
intro 13050
dne 13051
mp 12813 13046 13052
intro 13053
intro 12981
intro 13055
mp 12815 2385 13056
intro 13057
dne 13058
mp 12795 13054 13059
intro 13060
mp 12816 13061 2385
mp 12971 2385 13062
intro 13063
gen 13064
mp 12818 12946 13065
intro 13066
dne 13067
mp 12781 2385 13068
intro 13069
gen 13070
mp 12662 12756 13071
intro 13072
dne 13073
intro 13074
mp 12618 2385 2385
intro 13076
intro 13077
mp 12620 2385 13078
intro 13079
dne 13080
mp 12618 13075 13081
intro 13082
mp 12612 2385 2385
intro 13084
intro 13085
mp 12620 2385 13086
intro 13087
dne 13088
mp 12612 13083 13089
intro 13090
mp 12621 2385 2385
intro 13092
intro 13093
mp 12623 2385 13094
intro 13095
dne 13096
mp 12621 13091 13097
intro 13098
mp 225 2385 2385
intro 13100
intro 13101
mp 12623 2385 13102
intro 13103
dne 13104
mp 225 13099 13105
intro 13106
mp 12624 13107 2385
mp 12656 2385 13108
intro 13109
gen 13110
mp 12626 12643 13111
intro 13112
dne 13113
gen 13114
gen 13115
gen 13116
gen 13117
mp 1336 12609 13118
intro 13119
= 174 132
imp 13121 89
all 13122
imp 13123 89
imp 1319 12809
imp 13124 13125
all 13126
all 13127
imp 13128 89
all 13129
imp 13130 89
imp 965 13131
all 13132
spec 13132 5 2385
mp 5417 13134 5465
intro 13135
= 174 475
imp 13137 89
all 13138
imp 13139 89
imp 13140 13125
all 13141
all 13142
imp 13143 89
all 13144
imp 13145 89
imp 255 13146
imp 13132 13147
all 13148
= 2 17
imp 13150 89
all 13151
imp 13152 89
imp 894 1272
all 13154
all 13155
imp 13156 89
all 13157
imp 13158 89
imp 13153 13159
ind 13132
= 0 902
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 900 13166
imp 13167 89
imp 11568 13168
imp 894 13169
all 13170
all 13171
spec 13157 0 2385
= 498 0
imp 13174 89
all 13175
imp 13176 89
imp 102 5015
imp 13177 13178
spec 5236 0 5237
spec 13179 5 13180
mp 894 13181 2385
spec 102 5 2385
mp 13153 13182 13183
mp 5918 5919 13184
intro 13185
dne 13186
intro 13187
intro 13188
gen 13189
gen 13190
mp 13172 13173 13191
intro 13192
intro 13193
mp 13160 13161 13194
mp 965 2385 2385
imp 1352 1181
imp 3439 13197
all 13198
all 13199
imp 13200 89
all 13201
imp 13202 89
imp 11855 89
all 13204
imp 1319 89
all 13206
imp 13207 89
= 1343 902
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 900 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
all 13218
spec 1002 477 2385
spec 13219 132 13220
spec 13208 5 13221
imp 11926 12887
imp 1409 13223
all 13224
all 13225
imp 13226 89
all 13227
imp 13228 89
* 475 477
s 13230
= 174 13231
imp 13232 89
all 13233
imp 13234 89
* 1 13231
+ 13236 17
= 5 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13235 13242
imp 13243 89
imp 13004 12887
imp 1303 13245
all 13246
all 13247
imp 13248 89
imp 13244 13249
imp 13250 89
imp 13251 89
all 13252
imp 12670 2393
imp 225 13254
all 13255
* 478 734
s 13257
= 174 13258
imp 13259 89
all 13260
imp 13261 89
* 1 13258
+ 13263 17
= 5 13264
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 13262 13269
imp 13270 89
= 734 1345
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 1342 13276
imp 13277 89
= 117 1345
imp 13279 89
all 13280
imp 13281 89
imp 13282 89
imp 1342 13283
imp 13284 89
imp 13278 13285
imp 1526 13286
all 13287
all 13288
imp 13289 89
imp 13271 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
imp 12670 13295
imp 13256 13296
imp 704 13297
imp 965 2450
imp 225 13299
all 13300
= 5 12444
imp 13302 89
all 13303
imp 13304 89
imp 13305 89
imp 12443 13306
imp 13307 89
= 1165 11919
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
imp 11917 13313
imp 13314 89
= 117 11919
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 11917 13320
imp 13321 89
imp 13315 13322
imp 708 13323
all 13324
all 13325
imp 13326 89
imp 13308 13327
imp 13328 89
imp 13329 89
all 13330
imp 13331 89
imp 12825 13332
imp 13301 13333
imp 7078 13334
all 13335
= 1310 1167
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 1164 13341
imp 13342 89
imp 13343 1181
imp 708 13344
all 13345
all 13346
imp 13347 89
imp 1158 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
imp 965 13353
imp 1151 13354
imp 276 13355
all 13356
all 13357
spec 1197 5 2385
spec 13358 117 13359
spec 13336 17 13360
spec 13298 1 13361
mp 1023 13362 2385
= 8 1165
imp 13364 89
all 13365
imp 13366 89
imp 13367 2393
imp 225 13368
spec 13369 1 2385
mp 225 13370 2385
= 133 734
imp 13372 89
all 13373
imp 13374 89
= 25 477
imp 13376 89
all 13377
imp 13378 89
imp 12666 113
imp 13379 13380
spec 130 1 2385
spec 129 117 13382
spec 13381 477 13383
mp 1027 13384 2385
mp 13375 13385 2385
mp 12825 13371 13386
intro 13387
intro 13388
gen 13389
mp 1034 13363 13390
= 11016 132
imp 13392 89
all 13393
imp 13394 89
imp 11029 113
imp 12068 13396
spec 129 734 13382
spec 13397 117 13398
* 475 1165
s 13400
= 7 13401
imp 13402 89
all 13403
imp 13404 89
* 1 13401
+ 13406 5
= 1310 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 13405 13412
imp 13413 89
= 8 1310
imp 13415 89
all 13416
imp 13417 89
imp 13414 13418
= 8 1343
imp 13420 89
all 13421
imp 13422 89
imp 1352 13423
all 13424
= 8 2678
imp 13426 89
all 13427
imp 13428 89
imp 12432 13429
all 13430
all 13431
spec 1202 734 2385
spec 13432 477 13433
spec 13425 17 13434
spec 13419 1 13435
mp 11855 13436 2385
mp 13367 13399 13437
mp 13395 13438 2385
mp 1027 13391 13439
imp 11949 13285
imp 9817 13441
all 13442
all 13443
imp 13444 89
all 13445
imp 13446 89
spec 13445 1 2385
= 5 477
imp 13449 89
= 498 1165
imp 13451 89
all 13452
imp 13453 89
= 734 12545
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 12544 13459
imp 13460 89
= 132 12545
imp 13462 89
all 13463
imp 13464 89
imp 13465 89
imp 12544 13466
imp 13467 89
imp 13461 13468
imp 13454 13469
= 477 11919
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
imp 11917 13475
imp 13476 89
imp 13315 13477
imp 3279 13478
all 13479
spec 13480 5 2385
spec 13470 1 13481
mp 1303 13482 2385
* 233 2678
s 13484
= 7 13485
imp 13486 89
all 13487
imp 13488 89
* 1 13485
+ 13490 5
= 7422 13491
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
imp 13489 13496
imp 13497 89
imp 13498 13461
imp 13454 13499
imp 11973 13315
imp 3279 13501
all 13502
spec 13503 5 2385
spec 13500 1 13504
mp 1303 13505 2385
mp 11926 13506 2385
mp 13004 13483 13507
intro 13508
= 25 734
imp 13510 89
all 13511
imp 13512 89
spec 12070 477 12071
spec 12073 477 12074
mp 1409 13515 2385
mp 13513 13514 13516
mp 13450 13517 2385
mp 1303 13509 13518
mp 12887 2385 13519
intro 13520
* 6 1310
s 13522
= 174 13523
imp 13524 89
all 13525
imp 13526 89
* 1 13523
+ 13528 17
= 132 13529
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 13527 13534
imp 13535 89
subst 333 5 477 2385 4041
* 1405 1343
s 13538
= 7 13539
imp 13540 89
all 13541
imp 13542 89
* 1 13539
+ 13544 5
= 2678 13545
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
imp 13543 13550
imp 13551 89
* 6420 1310
s 13553
= 7 13554
imp 13555 89
all 13556
imp 13557 89
* 1 13554
+ 13559 5
= 132 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13558 13565
imp 13566 89
= 476 13539
imp 13568 89
all 13569
imp 13570 89
+ 13544 132
= 2678 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13571 13577
imp 13578 89
* 6420 2678
s 13580
= 3926 13581
imp 13582 89
all 13583
imp 13584 89
* 1 13581
+ 13586 477
= 7422 13587
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
imp 13585 13592
imp 13593 89
= 7 13581
imp 13595 89
all 13596
imp 13597 89
+ 13586 5
= 7422 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 3559
imp 13594 13607
* 8172 7422
s 13609
= 174 13610
imp 13611 89
all 13612
imp 13613 89
* 1 13610
+ 13615 17
= 7813 13616
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
imp 13614 13621
imp 13622 89
= 7 13610
imp 13624 89
all 13625
imp 13626 89
+ 13615 5
= 7813 13628
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 13627 13633
imp 13634 89
imp 13635 109
imp 13623 13636
all 13637
* 233 7813
s 13639
= 174 13640
imp 13641 89
all 13642
imp 13643 89
* 1 13640
+ 13645 17
= 12004 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13644 13651
imp 13652 89
= 7 13640
imp 13654 89
all 13655
imp 13656 89
+ 13645 5
= 12004 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
imp 13665 109
imp 13653 13666
all 13667
all 13668
= 12025 1117
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 1115 13674
imp 13675 89
= 12025 1238
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
imp 1237 13681
imp 13682 89
imp 13683 109
imp 13676 13684
all 13685
all 13686
all 13687
spec 1251 1343 2385
spec 13688 1310 13689
spec 13669 477 13690
spec 13638 117 13691
spec 13608 1 13692
mp 13579 13693 2385
mp 13552 13694 2385
subst 13567 117 1 13695 2385
intro 13696
* 6 2678
s 13698
= 174 13699
imp 13700 89
all 13701
imp 13702 89
* 1 13699
+ 13704 17
= 7422 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13703 13710
imp 13711 89
refl 477
law 13713
subst 2451 477 5 13537 13714
subst 13712 5 477 13715 2385
mp 13552 13697 13716
subst 13536 477 5 13537 13717
mp 12887 2385 13718
intro 13719
mp 13450 13521 13720
intro 13721
dne 13722
intro 13723
intro 13724
gen 13725
gen 13726
mp 13226 13448 13727
intro 13728
intro 13729
mp 13248 2385 2385
intro 13731
intro 13732
mp 13250 2385 13733
intro 13734
dne 13735
mp 13248 13730 13736
intro 13737
mp 13244 2385 2385
intro 13739
intro 13740
mp 13250 2385 13741
intro 13742
dne 13743
mp 13244 13738 13744
intro 13745
mp 13251 13746 2385
mp 13447 2385 13747
intro 13748
gen 13749
mp 13253 13440 13750
intro 13751
dne 13752
mp 13229 2385 13753
intro 13754
gen 13755
mp 13205 13222 13756
intro 13757
dne 13758
mp 13203 2385 13759
intro 13760
gen 13761
mp 13130 13196 13762
intro 13763
dne 13764
intro 13765
imp 191 113
imp 6616 13767
spec 129 198 13382
spec 13768 17 13769
spec 107 1 2385
mp 107 13770 13771
mp 255 13772 2385
mp 965 13766 13773
intro 13774
intro 13775
gen 13776
mp 13149 13195 13777
mp 13133 13136 13778
intro 13779
intro 13780
intro 13781
gen 13782
gen 13783
gen 13784
gen 13785
mp 1285 13120 13786
intro 13787
+ 1125 5
= 13789 477
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 1237 13794
imp 13795 89
+ 1125 17
= 13797 477
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 1115 13802
imp 13803 89
= 498 13231
imp 13805 89
all 13806
imp 13807 89
* 13231 1
+ 13809 117
= 13810 734
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 13808 13815
imp 13816 89
= 7 13231
imp 13818 89
all 13819
imp 13820 89
+ 13809 5
= 13822 734
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
imp 13821 13827
imp 13828 89
imp 13829 519
imp 13817 13830
* 13258 1
+ 13832 17
= 13833 1165
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
imp 13262 13838
imp 13839 89
= 7 13258
imp 13841 89
all 13842
imp 13843 89
+ 13832 5
= 13845 1165
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 13844 13850
imp 13851 89
imp 13852 109
imp 13840 13853
all 13854
= 1208 1310
imp 13856 89
all 13857
imp 13858 89
imp 13859 89
imp 1207 13860
imp 13861 89
= 239 1310
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
imp 237 13867
imp 13868 89
imp 13869 109
imp 13862 13870
all 13871
all 13872
spec 1227 132 2385
spec 13873 895 13874
spec 13855 5 13875
spec 13831 1 13876
+ 13236 5
= 734 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13821 13883
imp 13884 89
imp 13885 13829
* 1160 1
+ 13887 5
= 13888 1165
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 1164 13893
imp 13894 89
imp 1174 13895
all 13896
= 1310 902
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 900 13902
imp 13903 89
= 985 1310
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 900 13909
imp 13910 89
imp 13904 13911
all 13912
all 13913
spec 1232 132 2385
spec 13914 117 13915
spec 13897 17 13916
spec 13886 5 13917
mp 1124 13918 2385
mp 13804 13877 13919
spec 13886 1 13917
mp 1245 13921 2385
mp 13796 13920 13922
intro 13923
intro 13924
gen 13925
gen 13926
gen 13927
gen 13928
gen 13929
mp 1252 13788 13930
intro 13931
mp 900 2385 2385
intro 13933
intro 13934
mp 908 2385 13935
intro 13936
dne 13937
mp 900 2385 13938
mp 906 2385 2385
intro 13940
intro 13941
mp 908 2385 13942
intro 13943
dne 13944
spec 13799 1 2385
* 1083 5
+ 13947 17
= 13948 1
refl 132
law 13950
subst 2394 132 902 2385 13951
= 13948 42
= 1125 1116
spec 66 896 2385
spec 13954 1 13955
refl 985
law 13957
subst 13953 984 901 13956 13958
subst 13949 902 132 13952 13959
mp 986 13946 13960
intro 13961
mp 13801 2385 13962
intro 13963
gen 13964
mp 905 13945 13965
intro 13966
dne 13967
mp 989 13939 13968
intro 13969
intro 13970
gen 13971
gen 13972
gen 13973
gen 13974
mp 1233 13932 13975
intro 13976
imp 488 89
all 13978
+ 483 17
= 484 13980
= 6358 7526
= 132 117
imp 13982 13983
= 9309 13
= 477 5
imp 13985 13986
all 13987
spec 46 117 2385
spec 13988 17 13989
spec 13984 483 13990
+ 5116 132
= 13992 1
= 734 1
* 478 1
+ 13995 117
+ 5116 117
= 13996 13997
imp 965 519
imp 126 13999
spec 219 5 2385
spec 14000 1 14001
= 498 478
imp 14003 89
all 14004
imp 14005 89
= 476 1405
imp 14007 89
all 14008
imp 14009 89
+ 1546 117
= 14011 734
+ 13995 132
= 14013 734
imp 14014 209
imp 14012 14015
imp 14010 14016
= 3926 6420
imp 14018 89
all 14019
imp 14020 89
+ 3283 132
= 14022 1165
* 1405 1
+ 14024 477
= 14025 1165
imp 14026 209
imp 14023 14027
imp 14021 14028
all 14029
= 5054 8172
imp 14031 89
all 14032
imp 14033 89
+ 10491 477
= 14035 1310
* 6420 1
+ 14037 17
= 14038 1310
imp 14039 209
imp 14036 14040
imp 14034 14041
all 14042
all 14043
= 476 8235
imp 14045 89
all 14046
imp 14047 89
+ 10621 117
= 14049 1343
* 8172 1
+ 14051 17
= 14052 1343
imp 14053 209
imp 14050 14054
imp 14048 14055
all 14056
all 14057
all 14058
= 484 2678
= 487 2678
imp 14061 209
imp 14060 14062
imp 482 14063
all 14064
all 14065
all 14066
all 14067
spec 496 477 2385
spec 14068 132 14069
spec 14059 17 14070
spec 14044 117 14071
spec 14030 1 14072
spec 14017 5 14073
mp 14006 14074 2385
mp 488 14075 2385
mp 485 14076 2385
mp 113 14002 14077
= 3926 1405
imp 14079 89
all 14080
imp 14081 89
= 13992 734
= 13996 734
imp 14084 965
imp 14083 14085
imp 14082 14086
= 5054 6420
imp 14088 89
all 14089
imp 14090 89
+ 3283 477
= 14092 1165
+ 14024 132
= 14094 1165
imp 14095 209
imp 14093 14096
imp 14091 14097
all 14098
= 6421 8172
imp 14100 89
all 14101
imp 14102 89
+ 10491 734
= 14104 1310
imp 14105 14040
imp 14103 14106
all 14107
all 14108
spec 14059 117 14070
spec 14109 17 14110
spec 14099 5 14111
spec 14087 1 14112
mp 482 14113 2385
mp 485 14114 2385
mp 488 14115 2385
mp 209 14078 14116
subst 333 5 1 14117 4041
subst 361 1 5 14118 5333
refl 13980
law 14120
subst 13998 5 1 14119 14121
= 1 14011
refl 487
law 14124
subst 14123 487 477 2385 14125
subst 13994 487 13980 14122 14126
subst 13993 477 13980 14127 2385
mp 13981 13991 14128
mp 10657 2385 14129
intro 14130
gen 14131
mp 13979 2385 14132
intro 14133
dne 14134
mp 37 2385 14135
intro 14136
gen 14137
mp 1211 2385 14138
intro 14139
dne 14140
intro 14141
mp 1219 2385 2385
intro 14143
intro 14144
mp 1221 2385 14145
intro 14146
dne 14147
mp 1219 14142 14148
intro 14149
mp 237 2385 2385
intro 14151
intro 14152
mp 1221 2385 14153
intro 14154
dne 14155
mp 237 14150 14156
intro 14157
mp 1222 14158 2385
intro 14159
mp 1212 2385 2385
intro 14161
intro 14162
mp 1214 2385 14163
intro 14164
dne 14165
mp 1212 14160 14166
intro 14167
mp 1207 2385 2385
intro 14169
intro 14170
mp 1214 2385 14171
intro 14172
dne 14173
mp 1207 14168 14174
intro 14175
mp 1215 14176 2385
intro 14177
intro 14178
gen 14179
gen 14180
gen 14181
gen 14182
mp 1228 13977 14183
intro 14184
+ 5 901
= 14186 132
spec 13377 901 2385
* 5 1083
+ 17 14189
= 14190 1
= 25 42
spec 15 5 2385
spec 14192 901 14193
subst 14191 902 132 13952 14194
mp 14187 14188 14195
intro 14196
mp 13379 2385 14197
intro 14198
gen 14199
mp 905 13945 14200
intro 14201
dne 14202
intro 14203
gen 14204
gen 14205
gen 14206
gen 14207
mp 1203 14185 14208
intro 14209
* 6 477
s 14211
* 14212 1
* 13231 17
s 14214
= 14213 14215
imp 14216 89
all 14217
imp 14218 89
imp 280 14219
all 14220
imp 14221 89
all 14222
imp 209 1031
imp 225 14224
all 14225
* 6 734
s 14227
* 14228 1
* 11842 17
s 14230
= 14229 14231
imp 14232 89
all 14233
imp 14234 89
imp 255 14235
all 14236
imp 14237 89
all 14238
imp 14239 89
imp 14226 14240
imp 1023 14241
spec 1097 17 2385
spec 14242 5 14243
mp 276 14244 2385
mp 1151 14245 2385
+ 13236 117
= 5 14247
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
imp 13808 14252
imp 14253 89
imp 1319 12887
imp 1303 14255
all 14256
all 14257
imp 14258 89
imp 14254 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
s 13947
* 1082 477
+ 14266 17
* 14265 14267
+ 477 14268
= 14269 1117
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
imp 1115 14274
imp 14275 89
* 13258 117
s 14277
* 13257 1165
+ 14279 132
* 14278 14280
+ 1165 14281
= 14282 1167
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 1164 14287
imp 14288 89
imp 1174 14289
imp 708 14290
all 14291
all 14292
imp 14293 89
imp 14276 14294
imp 14295 89
s 984
* 895 132
+ 14298 5
* 14297 14299
+ 132 14300
spec 14262 14301 2385
= 25 1082
imp 14303 89
all 14304
imp 14305 89
spec 5244 895 5245
= 133 1082
imp 14308 89
all 14309
imp 14310 89
= 25 132
imp 14312 89
all 14313
imp 14314 89
= 118 477
imp 14316 89
all 14317
imp 14318 89
imp 12666 126
imp 14319 14320
= 133 17
imp 14322 89
all 14323
imp 14324 89
imp 113 1256
imp 14325 14326
all 14327
spec 130 5 2385
spec 14328 117 14329
spec 14321 895 14330
mp 14315 14331 2385
+ 11742 1
= 14333 1082
imp 14334 89
all 14335
imp 14336 89
= 133 11742
imp 14338 89
all 14339
imp 14340 89
* 51 477
= 5439 14342
imp 14343 89
all 14344
imp 14345 89
+ 14342 1
= 14347 5
imp 14348 89
all 14349
imp 14350 89
imp 14351 12666
imp 14346 14352
= 5549 17
imp 14354 89
all 14355
imp 14356 89
imp 113 12677
imp 14357 14358
all 14359
spec 130 117 2385
spec 14360 6050 14361
spec 14353 895 14362
= 117 6050
imp 3559 12666
spec 115 117 2385
spec 14365 6050 14366
= 1 11742
refl 6050
law 14369
subst 14368 6050 117 7222 14370
mp 14364 14367 14371
mp 14341 14363 14372
= 221 233
imp 14374 89
all 14375
imp 14376 89
= 221 475
imp 14378 89
all 14379
imp 14380 89
= 14347 483
imp 14382 89
all 14383
imp 14384 89
imp 12666 14385
imp 14381 14386
= 221 478
imp 14388 89
all 14389
imp 14390 89
+ 5989 1
= 14392 1546
imp 14393 89
all 14394
imp 14395 89
imp 113 14396
imp 14391 14397
all 14398
= 14392 153
imp 14400 89
all 14401
imp 14402 89
imp 113 14403
imp 276 14404
all 14405
all 14406
spec 162 51 2385
spec 14407 173 14408
spec 14399 117 14409
spec 14387 117 14410
spec 231 17 2385
mp 14377 14411 14412
spec 97 117 2385
mp 5531 14413 14414
mp 14337 14373 14415
mp 14311 14332 14416
mp 14306 14307 14417
mp 1115 2385 14418
* 1 14299
+ 14420 132
* 14421 896
+ 14422 5
= 14301 14423
spec 14271 14421 2385
s 1125
* 14426 14267
+ 477 14427
* 1 14267
+ 14429 477
* 14430 1083
+ 14431 17
= 14428 14432
s 13809
* 13230 734
+ 14435 5
* 14434 14436
+ 734 14437
* 1 14436
+ 14439 734
* 14440 13231
+ 14441 5
= 14438 14442
all 14443
s 13832
* 13257 17
+ 14446 5
* 14445 14447
+ 17 14448
* 1 14447
+ 14450 17
* 14451 13258
+ 14452 5
= 14449 14453
all 14454
all 14455
spec 1110 895 2385
spec 14456 132 14457
spec 14444 5 14458
spec 14433 1 14459
mp 14424 14425 14460
intro 14461
mp 14273 14419 14462
intro 14463
mp 14276 2385 14464
= 13887 14281
imp 14466 89
all 14467
imp 14468 89
* 12407 1
= 14470 5
imp 14471 89
all 14472
imp 14473 89
+ 1310 5
= 14475 12444
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
imp 12443 14480
imp 14481 89
imp 14474 14482
imp 12451 14483
+ 14435 117
* 14215 14485
= 174 12453
imp 14487 89
all 14488
imp 14489 89
+ 12458 17
= 1343 14491
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14490 14496
imp 14497 89
* 12453 1
= 14499 5
imp 14500 89
all 14501
imp 14502 89
+ 1343 5
= 14504 14491
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 14490 14509
imp 14510 89
imp 14503 14511
imp 14498 14512
all 14513
= 174 13012
imp 14515 89
all 14516
imp 14517 89
+ 13017 17
= 2678 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 14518 14524
imp 14525 89
* 13012 1
= 14527 5
imp 14528 89
all 14529
imp 14530 89
+ 2678 5
= 14532 14519
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14518 14537
imp 14538 89
imp 14531 14539
imp 14526 14540
all 14541
all 14542
= 7422 1117
imp 14544 89
all 14545
imp 14546 89
imp 14547 89
imp 1115 14548
imp 14549 89
+ 7422 5
= 14551 1117
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 1115 14556
imp 14557 89
imp 1129 14558
imp 14550 14559
all 14560
all 14561
all 14562
spec 1143 734 2385
spec 14563 477 14564
spec 14543 5 14565
spec 14514 1 14566
spec 14484 14486 14567
mp 1174 14568 2385
= 13887 14278
imp 14570 89
all 14571
imp 14572 89
* 1405 1165
s 14574
* 14575 132
s 14576
= 14470 14577
imp 14578 89
all 14579
imp 14580 89
* 14577 5
= 14470 14582
imp 14583 89
all 14584
imp 14585 89
imp 14581 14586
= 14499 17
imp 14588 89
all 14589
imp 14590 89
= 14499 69
imp 14592 89
all 14593
imp 14594 89
imp 14591 14595
all 14596
spec 960 14212 2385
spec 14597 14215 14598
spec 14587 14485 14599
* 6 1165
s 14601
* 14602 1
= 14603 14577
imp 14604 89
all 14605
imp 14606 89
imp 2921 14607
spec 14608 5 2385
mp 708 14609 2385
mp 14573 14600 14610
mp 14469 14569 14611
intro 14612
intro 14613
gen 14614
gen 14615
mp 14293 14465 14616
intro 14617
mp 14296 14302 14618
intro 14619
mp 14264 2385 14620
intro 14621
gen 14622
mp 14223 14246 14623
intro 14624
dne 14625
intro 14626
intro 14627
intro 14628
gen 14629
gen 14630
gen 14631
gen 14632
mp 1198 14210 14633
intro 14634
mp 1115 2385 2385
intro 14636
intro 14637
mp 1123 2385 14638
intro 14639
dne 14640
mp 1115 2385 14641
mp 1121 2385 2385
intro 14643
intro 14644
mp 1123 2385 14645
intro 14646
dne 14647
+ 734 17
= 14649 14247
imp 14650 89
all 14651
imp 14652 89
= 13809 17
imp 14654 89
all 14655
+ 1165 117
+ 13263 132
= 14657 14658
imp 14659 89
all 14660
imp 14661 89
* 8 13231
+ 14663 117
= 14649 14664
spec 14660 8 2385
* 18 13258
+ 14667 132
= 7526 14668
* 5 13231
+ 14670 117
refl 734
law 14672
subst 2508 734 14671 2385 14673
* 17 13258
+ 14675 132
+ 14676 1
= 14677 14668
* 13258 5
= 1 14679
refl 13809
law 14681
subst 14680 13809 17 2385 14682
subst 313 17 13809 14683 2873
+ 14676 14679
= 14685 1
* 1 9087
* 5 9087
+ 910 117
+ 14688 14689
+ 5 14690
+ 9146 14691
+ 14687 14692
+ 1 14693
= 1 14668
= 14668 1
+ 14688 910
+ 5 14697
+ 9146 14698
+ 14687 14699
+ 1 14700
+ 14701 117
* 477 734
* 5 14703
* 17 14703
+ 14705 9263
+ 17 14706
+ 1453 14707
+ 14704 14708
+ 5 14709
+ 14710 132
= 14711 1
+ 14700 117
+ 1 14713
+ 14709 132
+ 5 14715
= 14716 8
= 14715 1
+ 14699 117
+ 14687 14719
+ 14708 132
+ 14704 14721
+ 14704 1
= 14722 14723
= 14721 1
+ 14698 117
+ 9146 14726
+ 14707 132
+ 1453 14728
= 14729 9227
= 14728 1
+ 14697 117
+ 5 14732
+ 14706 132
+ 17 14734
= 14735 25
+ 14706 1
+ 14705 9300
= 14737 14738
* 734 1165
* 117 14740
+ 14741 5
+ 14742 1
+ 14741 8
= 14743 14744
all 14745
spec 23 14688 2385
spec 14746 910 14747
spec 14739 117 14748
refl 14733
law 14750
subst 14736 14732 14690 14749 14751
+ 14707 1
+ 17 14737
= 14753 14754
+ 117 8
= 164 14756
all 14757
spec 23 5 2385
spec 14758 14697 14759
spec 14755 117 14760
subst 14731 14733 14691 14752 14761
refl 14727
law 14763
subst 14730 14726 14691 14762 14764
+ 14708 1
+ 1453 14753
= 14766 14767
+ 9502 1
+ 9501 8
= 14769 14770
all 14771
spec 23 9146 2385
spec 14772 14698 14773
spec 14768 117 14774
subst 14725 14727 14692 14765 14775
refl 14720
law 14777
subst 14724 14719 14692 14776 14778
+ 14709 1
+ 14704 14766
= 14780 14781
* 17 14740
+ 14783 5
+ 14784 1
+ 14783 8
= 14785 14786
all 14787
spec 23 14687 2385
spec 14788 14699 14789
spec 14782 117 14790
subst 14718 14720 14693 14779 14791
refl 14714
law 14793
subst 14717 14713 14693 14792 14794
+ 14710 1
+ 5 14780
= 14796 14797
spec 22 14700 4110
spec 14798 117 14799
subst 14712 14714 14694 14795 14800
= 14668 6358
= 14667 1
+ 9087 477
+ 51 14804
* 13 14805
+ 5 17
+ 14703 734
+ 51 14808
* 14807 14809
= 14810 1
+ 14687 9146
+ 1 14812
+ 14813 14698
+ 14704 1453
+ 5 14815
+ 14816 14707
= 14817 1
+ 14812 14698
+ 1 14819
+ 14815 14707
+ 5 14821
= 14822 8
+ 14815 1
+ 14704 9227
= 14824 14825
spec 14788 9146 14789
spec 14826 14698 14827
refl 14820
law 14829
subst 14823 14819 14700 14828 14830
+ 14816 1
+ 5 14824
= 14832 14833
spec 22 14812 4110
spec 14834 14698 14835
subst 14818 14820 14701 14831 14836
* 1 14805
* 5 14805
+ 14838 14839
* 5 14809
* 17 14809
+ 14841 14842
= 14843 1
+ 14813 14839
+ 14816 14842
= 14846 14832
= 14842 1
* 5 14804
+ 2316 14849
* 17 51
* 17 14808
+ 14851 14852
= 14853 1
+ 5 14849
+ 17 14852
= 14856 25
+ 14703 1
* 17 14858
+ 14705 70
= 14859 14860
* 117 8
+ 153 315
= 14862 14863
all 14864
spec 74 5 2385
spec 14865 9087 14866
spec 14861 477 14867
refl 14855
law 14869
subst 14857 14849 14697 14868 14870
+ 1 14852
= 14853 14872
refl 14850
law 14874
subst 14873 2316 5 5335 14875
subst 14854 14855 14698 14871 14876
* 17 221
+ 14851 70
= 14878 14879
spec 14865 51 14866
spec 14880 14804 14881
subst 14848 14850 14698 14877 14882
refl 14845
law 14884
subst 14847 14839 14698 14883 14885
+ 1 14842
= 14843 14887
= 14841 1
* 1 14804
+ 52 14890
* 5 14808
+ 2316 14892
= 14893 1
+ 1 14890
+ 5 14892
= 14896 8
* 5 14858
+ 14704 59
= 14898 14899
spec 73 9087 6692
spec 14900 477 14901
refl 14895
law 14903
subst 14897 14890 14812 14902 14904
+ 1 14892
= 14893 14906
refl 14891
law 14908
subst 14907 52 1 6685 14909
subst 14894 14895 14813 14905 14910
spec 6691 14804 6693
subst 14889 14891 14813 14911 14912
refl 14840
law 14914
subst 14888 14838 14813 14913 14915
subst 14844 14845 14814 14886 14916
* 14807 1
+ 59 70
= 14918 14919
spec 80 1 2385
spec 79 5 14921
spec 14920 14805 14922
subst 14811 14840 14814 14917 14923
subst 14811 14814 14701 14837 14924
* 13 13231
* 14807 13258
= 14927 14918
= 13258 1
+ 14804 51
+ 14808 51
= 14931 1
+ 51 477
+ 9087 14933
+ 14703 221
+ 51 14858
= 14935 14936
+ 14740 8
+ 14740 1
+ 5 14939
= 14938 14940
all 14941
spec 34 9087 2385
spec 14942 51 14943
spec 14937 477 14944
+ 9087 10100
+ 734 51
+ 14703 14947
= 14948 14858
+ 1 734
= 5549 14950
spec 15 477 2385
spec 14951 51 14952
refl 14946
law 14954
subst 14949 10100 14933 14953 14955
+ 14808 1
+ 14703 5549
= 14957 14958
+ 14740 5
+ 14960 1
= 14961 14938
all 14962
spec 23 9087 2385
spec 14963 477 14964
spec 14959 51 14965
subst 14932 14946 14934 14956 14966
subst 14932 14934 14805 14945 14967
s 14804
= 1 14931
+ 14804 0
s 14971
+ 14808 0
s 14973
= 14974 198
add0 14804
law 14976
refl 14972
law 14978
subst 14975 14971 14804 14977 14979
addS 14804 0
law 14981
subst 14932 14972 14969 14980 14982
refl 14930
law 14984
subst 14970 14930 14969 14983 14985
= 13258 198
= 13257 1
* 6330 477
* 14933 734
= 14990 1
+ 477 9087
spec 14951 9087 14952
+ 14342 9087
+ 7223 14703
+ 1 14703
= 14995 14996
spec 56 477 2385
refl 14994
law 14999
subst 14997 14342 477 14998 15000
* 14933 1
+ 55 571
= 15002 15003
spec 3976 132 3977
spec 15004 477 15005
subst 14991 14994 14992 15001 15006
subst 14991 14992 14804 14993 15007
= 13257 9139
= 478 1
= 1 10100
= 10100 1
= 9710 198
add0 132
law 15014
refl 6368
law 15016
subst 15013 6367 132 15015 15017
addS 132 0
law 15019
subst 15012 6368 475 15018 15020
refl 6362
law 15022
subst 15011 6362 475 15021 15023
subst 15010 6362 6330 10103 15024
refl 13230
law 15026
subst 15009 475 6330 15025 15027
subst 14988 14989 14804 15008 15028
refl 13231
law 15030
subst 14987 13230 14804 15029 15031
subst 14929 14969 14930 14986 15032
subst 14929 14930 14805 14968 15033
refl 14926
law 15035
subst 14928 13231 14805 15034 15036
= 14667 13263
spec 14192 1 14193
refl 14663
law 15040
subst 15038 8 13 15039 15041
subst 14803 14926 14806 15037 15042
subst 14803 14806 14701 14925 15043
refl 14664
law 15045
subst 14802 14663 14701 15044 15046
subst 14696 14702 14694 14801 15047
subst 14695 14664 14694 15048 15046
+ 14691 14813
+ 9263 132
+ 14705 15051
+ 17 15052
+ 15053 14816
= 15054 1
+ 9146 14690
+ 14687 15056
+ 1 15057
+ 5 15058
+ 1453 15052
+ 14704 15060
+ 5 15061
+ 17 15062
= 15063 1
+ 5 15057
+ 1 15065
+ 17 15061
+ 5 15067
= 15068 8
= 15067 1
+ 5 15056
+ 14687 15071
+ 17 15060
+ 14704 15073
= 15074 14723
+ 17 9227
+ 1453 25
= 15076 15077
+ 5 118
= 14756 15079
all 15080
spec 34 5 2385
spec 15081 9146 15082
spec 15078 14690 15083
refl 15072
law 15085
subst 15075 15071 14692 15084 15086
+ 17 14723
+ 14704 25
= 15088 15089
spec 15081 14687 15082
spec 15090 15056 15091
subst 15070 15072 14693 15087 15092
refl 15066
law 15094
subst 15069 15065 14693 15093 15095
spec 15081 1 15082
spec 32 15057 15097
subst 15064 15066 14694 15096 15098
+ 14690 14813
+ 5 15100
+ 15052 14816
+ 17 15102
= 15103 25
= 15102 1
+ 9146 14689
+ 14687 15106
+ 1 15107
+ 14688 15108
+ 1453 15051
+ 14704 15110
+ 5 15111
+ 14705 15112
= 15113 1
+ 14688 15107
+ 1 15115
+ 14705 15111
+ 5 15117
= 15118 8
= 15117 1
+ 14688 15106
+ 14687 15121
+ 14705 15110
+ 14704 15123
= 15124 14723
+ 14705 9227
+ 14705 1
+ 1453 15127
= 15126 15128
+ 14741 1
+ 5 15130
= 14744 15131
all 15132
spec 34 14688 2385
spec 15133 9146 15134
spec 15129 14689 15135
refl 15122
law 15137
subst 15125 15121 15056 15136 15138
+ 14705 14723
+ 14704 15127
= 15140 15141
spec 15133 14687 15134
spec 15142 15106 15143
subst 15120 15122 15057 15139 15144
refl 15116
law 15146
subst 15119 15115 15057 15145 15147
+ 14705 8
+ 5 15127
= 15149 15150
spec 15133 1 15134
spec 15151 15107 15152
subst 15114 15116 15058 15148 15153
+ 14689 14813
+ 14688 15155
+ 15051 14816
+ 14705 15157
= 15158 15127
= 15157 1
+ 14687 9187
+ 1 15161
+ 910 15162
+ 14704 9189
+ 5 15164
+ 9263 15165
= 15166 1
+ 910 15161
+ 1 15168
+ 9263 15164
+ 5 15170
= 15171 8
= 15170 1
+ 910 9187
+ 14687 15174
+ 9263 9189
+ 14704 15176
= 15177 14723
+ 9263 9227
+ 1453 9300
= 15179 15180
+ 9553 8
+ 9553 1
+ 5 15183
= 15182 15184
all 15185
spec 34 910 2385
spec 15186 9146 15187
spec 15181 117 15188
refl 15175
law 15190
subst 15178 15174 15106 15189 15191
+ 9263 14723
+ 14704 9300
= 15193 15194
spec 15186 14687 15187
spec 15195 9187 15196
subst 15173 15175 15107 15192 15197
refl 15169
law 15199
subst 15172 15168 15107 15198 15200
+ 9263 8
+ 5 9300
= 15202 15203
spec 15186 1 15187
spec 15204 15161 15205
subst 15167 15169 15108 15201 15206
+ 117 14813
+ 910 15208
+ 132 14816
+ 9263 15210
= 15211 9300
= 15210 1
+ 117 14812
+ 1 15214
+ 132 14815
+ 5 15216
= 15217 8
= 15216 1
+ 14687 9241
+ 132 1453
+ 14704 15221
= 15222 14723
refl 15220
law 15224
subst 15223 9241 9187 9242 15225
+ 132 14723
+ 14704 133
= 15227 15228
+ 477 8
+ 5 5439
= 15230 15231
all 15232
spec 34 117 2385
spec 15233 14687 15234
spec 15229 9146 15235
subst 15219 15220 15161 15226 15236
refl 15215
law 15238
subst 15218 15214 15161 15237 15239
spec 15233 1 15234
spec 7517 14812 15241
subst 15213 15215 15162 15240 15242
refl 15209
law 15244
subst 15212 15208 15162 15243 15245
+ 15051 1
+ 9263 133
= 15247 15248
+ 9554 1
= 15250 15182
all 15251
spec 23 910 2385
spec 15252 117 15253
spec 15249 14813 15254
subst 15160 15209 15163 15246 15255
subst 15160 15163 15108 15207 15256
refl 15156
law 15258
subst 15159 15155 15108 15257 15259
+ 15052 1
+ 14705 15247
= 15261 15262
spec 14746 14689 14747
spec 15263 14813 15264
subst 15105 15156 15109 15260 15265
subst 15105 15109 15058 15154 15266
refl 15101
law 15268
subst 15104 15100 15058 15267 15269
+ 15053 1
+ 17 15261
= 15271 15272
spec 14758 14690 14759
spec 15273 14813 15274
subst 15055 15101 15059 15270 15275
subst 15055 15059 14694 15099 15276
+ 14691 13809
+ 15053 14679
= 15279 15271
= 14679 1
* 14805 1
* 14809 5
= 15283 1
* 14804 1
+ 55 15285
* 14808 5
+ 876 15287
= 15288 1
+ 1 15285
+ 5 15287
= 15291 8
= 15287 1
* 9087 1
+ 15294 571
* 14703 5
+ 15296 735
= 15297 1
+ 14687 571
+ 14704 735
= 15300 14723
refl 15299
law 15302
subst 15301 571 9146 9157 15303
+ 1 735
= 15297 15305
= 15296 1
* 132 9146
* 477 1453
= 15309 1
* 6188 477
* 910 1
* 5 571
= 15312 15313
spec 85 132 9151
spec 15314 477 15315
* 450 477
* 568 734
= 15318 9139
spec 9536 1 9537
refl 15317
law 15321
subst 15319 450 6188 15320 15322
= 1 15318
all 9164
spec 86 132 2385
spec 15325 1 15326
spec 10014 477 15327
subst 15324 15317 15308 15328 15322
subst 15310 15317 15311 15323 15329
subst 15310 15311 14687 15316 15330
* 132 571
* 477 735
= 15333 571
refl 15332
law 15335
subst 15334 571 9146 9157 15336
* 14703 1
* 477 737
= 15338 15339
spec 15325 477 15326
spec 15340 1 15341
subst 15307 15332 15308 15337 15342
subst 15307 15308 14687 15331 15343
refl 15295
law 15345
subst 15306 15294 14687 15344 15346
subst 15298 15299 14812 15304 15347
* 14808 1
+ 15338 737
= 15349 15350
* 14960 1
* 14740 1
+ 15353 59
= 15352 15354
all 15355
spec 80 9087 2385
spec 15356 477 15357
spec 15351 1 15358
subst 15293 15295 14812 15348 15359
refl 15290
law 15361
subst 15292 15285 14812 15360 15362
+ 1 15287
= 15288 15364
refl 15286
law 15366
subst 15365 55 1 3962 15367
subst 15289 15290 14813 15363 15368
* 14809 1
+ 55 15349
= 15370 15371
spec 3976 14804 3977
spec 15372 1 15373
subst 15284 15286 14813 15369 15374
= 14679 64
subst 15376 13231 14805 15034 14682
subst 15281 15282 14813 15375 15377
refl 15278
law 15379
subst 15280 13809 14813 15378 15380
+ 1 14679
= 14685 15382
= 14676 1
= 14676 6358
= 14675 1
= 14675 70
refl 14670
law 15388
subst 15387 13231 14805 15034 15389
subst 15386 14839 14698 14883 15390
refl 14671
law 15392
subst 15385 14670 14698 15391 15393
subst 15384 14726 14691 14762 15394
+ 14671 13809
refl 15396
law 15397
subst 15383 14671 14691 15395 15398
subst 14686 15278 15050 15381 15399
subst 14686 15050 14694 15277 15400
subst 14686 14694 14664 15049 15401
subst 14678 13809 17 14684 15402
subst 14669 14671 734 14674 15403
mp 14665 14666 15404
intro 15405
mp 14662 2385 15406
intro 15407
gen 15408
mp 14656 2385 15409
intro 15410
dne 15411
mp 14653 2385 15412
intro 15413
gen 15414
mp 1120 14648 15415
intro 15416
dne 15417
mp 1134 14642 15418
intro 15419
intro 15420
intro 15421
gen 15422
gen 15423
gen 15424
gen 15425
gen 15426
mp 1144 14635 15427
intro 15428
* 1286 504
+ 117 15430
= 15431 1
* 1 6177
* 1 1781
* 17 1747
* 1 15435
+ 17 1781
+ 5 15437
+ 15436 15438
+ 15434 15439
+ 15433 15440
+ 64 15441
* 5 504
+ 15443 117
* 15444 475
+ 15445 17
= 1 15446
= 15446 1
+ 15436 15437
+ 15434 15449
+ 15433 15450
+ 64 15451
+ 15452 5
* 5 1779
* 5 9076
* 117 5398
* 5 15456
+ 117 9076
+ 15457 15458
+ 15455 15459
+ 15454 15460
+ 4759 15461
+ 15462 17
= 15463 1
+ 15451 5
+ 64 15465
+ 15461 17
+ 4759 15467
= 15468 4787
= 15467 1
+ 15450 5
+ 15433 15471
+ 15460 17
+ 15454 15473
+ 15454 1
= 15474 15475
= 15473 1
+ 15449 5
+ 15434 15478
+ 15459 17
+ 15455 15480
+ 15455 1
= 15481 15482
= 15480 1
+ 15437 5
+ 15436 15485
+ 15458 17
+ 15457 15487
+ 15457 1
= 15488 15489
= 15487 1
+ 17 4775
+ 117 25
+ 17 118
= 15493 15494
spec 7518 5 7519
spec 15495 1781 15496
+ 1781 5
+ 17 15498
+ 9076 17
+ 117 15500
= 15501 118
spec 9127 5 9128
refl 15499
law 15504
subst 15502 15498 4775 15503 15505
+ 15458 1
+ 117 9125
= 15507 15508
spec 7539 1781 7540
spec 15509 5 15510
subst 15491 15499 15492 15506 15511
subst 15491 15492 15438 15497 15512
refl 15486
law 15514
subst 15490 15485 15438 15513 15515
+ 15459 1
+ 15457 15507
= 15517 15518
* 132 5508
* 17 15520
+ 15521 5
+ 15522 1
+ 15521 8
= 15523 15524
all 15525
spec 23 15436 2385
spec 15526 15437 15527
spec 15519 5 15528
subst 15484 15486 15439 15516 15529
refl 15479
law 15531
subst 15483 15478 15439 15530 15532
+ 15460 1
+ 15455 15517
= 15534 15535
* 17 9087
+ 15537 5
+ 15538 1
+ 15537 8
= 15539 15540
all 15541
spec 23 15434 2385
spec 15542 15449 15543
spec 15536 5 15544
subst 15477 15479 15440 15533 15545
refl 15472
law 15547
subst 15476 15471 15440 15546 15548
+ 15461 1
+ 15454 15534
= 15550 15551
* 17 1413
+ 15553 5
+ 15554 1
+ 15553 8
= 15555 15556
all 15557
spec 23 15433 2385
spec 15558 15450 15559
spec 15552 5 15560
subst 15470 15472 15441 15549 15561
refl 15466
law 15563
subst 15469 15465 15441 15562 15564
+ 15462 1
+ 4759 15550
= 15566 15567
+ 15498 1
+ 1781 8
= 15569 15570
all 15571
spec 23 64 2385
spec 15572 15451 15573
spec 15568 5 15574
subst 15464 15466 15442 15565 15575
= 15446 42
= 15445 1
+ 15434 17
+ 64 15579
* 15580 6328
+ 15455 117
+ 4759 15582
* 15583 6330
= 15584 1
+ 64 15433
+ 15586 15450
+ 4759 15454
+ 15588 1
+ 4759 15475
= 15589 15590
spec 15572 15433 15573
spec 15591 15450 15592
* 64 6328
* 15579 6328
+ 15594 15595
* 4759 6330
* 15582 6330
+ 15597 15598
= 15599 1
+ 15586 15595
+ 15588 15598
= 15602 15589
= 15598 1
+ 15434 15436
+ 15605 15437
+ 15455 15457
+ 15607 1
+ 15455 15489
= 15608 15609
spec 15542 15436 15543
spec 15610 15437 15611
* 15434 6328
* 17 6328
+ 15613 15614
* 15455 6330
* 117 6330
+ 15616 15617
= 15618 1
+ 15605 15614
+ 15607 15617
= 15621 15608
= 15617 1
+ 14851 1781
+ 3518 9076
= 15625 9126
spec 53 17 2385
refl 15624
law 15628
subst 15626 14851 17 15627 15629
* 117 221
+ 3518 315
= 15631 15632
spec 9234 51 9235
spec 15633 117 15634
subst 15623 15624 15437 15630 15635
refl 15620
law 15637
subst 15622 15614 15437 15636 15638
+ 1 15617
= 15618 15640
= 15616 1
* 15434 51
* 15434 117
+ 15643 15644
* 15455 51
* 15455 132
+ 15646 15647
= 15648 1
+ 15434 15644
+ 15455 15647
= 15651 15482
= 15647 1
* 1781 117
* 1 15654
* 9076 132
* 5 15656
= 15657 59
* 9076 1
* 117 450
= 15659 15660
spec 9217 117 9218
spec 15661 117 15662
refl 15655
law 15664
subst 15658 15654 15435 15663 15665
* 15455 1
* 5 15659
= 15667 15668
spec 85 1781 9151
spec 15669 117 15670
subst 15653 15655 15436 15666 15671
refl 15650
law 15673
subst 15652 15644 15436 15672 15674
+ 1 15647
= 15648 15676
spec 53 15434 2385
refl 15645
law 15679
subst 15677 15643 15434 15678 15680
subst 15649 15650 15605 15675 15681
* 15455 221
+ 15646 15667
= 15683 15684
* 15537 8
* 15537 5
* 15537 1
+ 15687 15688
= 15686 15689
all 15690
spec 74 15434 2385
spec 15691 51 15692
spec 15685 117 15693
subst 15642 15645 15605 15682 15694
refl 15615
law 15696
subst 15641 15613 15605 15695 15697
subst 15619 15620 15606 15639 15698
* 15582 1
+ 15667 315
= 15700 15701
* 15538 1
+ 15688 59
= 15703 15704
all 15705
spec 80 15434 2385
spec 15706 17 15707
spec 15702 6328 15708
subst 15604 15615 15606 15699 15709
subst 15604 15606 15450 15612 15710
refl 15601
law 15712
subst 15603 15595 15450 15711 15713
+ 1 15598
= 15599 15715
= 15597 1
* 64 51
* 64 117
+ 15718 15719
* 4759 51
* 4759 132
+ 15721 15722
= 15723 1
+ 64 15719
+ 4759 15722
= 15726 4787
* 4759 1
* 5 70
= 15728 15729
spec 85 5 9151
spec 15730 117 15731
refl 15725
law 15733
subst 15727 15719 15433 15732 15734
+ 1 15722
= 15723 15736
spec 53 64 2385
refl 15720
law 15739
subst 15737 15718 64 15738 15740
subst 15724 15725 15586 15735 15741
* 4759 221
+ 15721 15728
= 15743 15744
* 1781 8
* 1781 5
+ 15747 9275
= 15746 15748
all 15749
spec 74 64 2385
spec 15750 51 15751
spec 15745 117 15752
subst 15717 15720 15586 15742 15753
refl 15596
law 15755
subst 15716 15594 15586 15754 15756
subst 15600 15601 15587 15714 15757
* 15583 1
+ 15728 15700
= 15759 15760
* 15498 1
+ 9275 59
= 15762 15763
all 15764
spec 80 64 2385
spec 15765 15579 15766
spec 15761 6328 15767
subst 15585 15596 15587 15758 15768
subst 15585 15587 15452 15593 15769
* 15580 233
* 15583 475
= 15772 15759
refl 15771
law 15774
subst 15773 233 6328 6381 15775
* 1 475
= 15445 15777
= 15444 1
+ 64 15434
+ 15780 17
+ 4759 15455
+ 15782 1
+ 4759 15482
= 15783 15784
spec 15572 15434 15573
spec 15785 17 15786
= 15444 7526
= 15443 1
* 1 4775
* 5 25
+ 4759 59
= 15791 15792
spec 73 5 6692
spec 15793 1781 15794
= 15443 59
= 504 1
= 504 42
refl 1100
law 15799
subst 15798 281 1781 9468 15800
subst 15797 15498 4775 15503 15801
refl 1103
law 15803
subst 15796 1100 4775 15802 15804
subst 15789 15790 15780 15795 15805
refl 1104
law 15807
subst 15788 1103 15780 15806 15808
subst 15779 15781 15580 15787 15809
refl 1105
law 15811
subst 15778 1104 15580 15810 15812
subst 15578 15771 15581 15776 15813
subst 15578 15581 15452 15770 15814
refl 1106
law 15816
subst 15577 1105 15452 15815 15817
subst 15448 15453 15442 15576 15818
subst 15447 1106 15442 15819 15817
+ 15436 4775
+ 15434 15821
+ 15433 15822
+ 64 15823
+ 17 15824
+ 17 9076
+ 15457 15826
+ 15455 15827
+ 15454 15828
+ 4759 15829
+ 117 15830
= 15831 1
+ 17 15823
+ 64 15833
+ 117 15829
+ 4759 15835
= 15836 4787
= 15835 1
+ 17 15822
+ 15433 15839
+ 117 15828
+ 15454 15841
= 15842 15475
= 15841 1
+ 17 15821
+ 15434 15845
+ 117 15827
+ 15455 15847
= 15848 15482
= 15847 1
+ 15436 15492
+ 117 15826
+ 15457 15852
= 15853 15489
refl 15851
law 15855
subst 15854 15492 15438 15497 15856
+ 117 15489
+ 15457 118
= 15858 15859
spec 7518 15436 7519
spec 15860 4775 15861
subst 15850 15851 15439 15857 15862
refl 15846
law 15864
subst 15849 15845 15439 15863 15865
+ 117 15482
+ 15455 118
= 15867 15868
spec 7518 15434 7519
spec 15869 15821 15870
subst 15844 15846 15440 15866 15871
refl 15840
law 15873
subst 15843 15839 15440 15872 15874
+ 117 15475
+ 15454 118
= 15876 15877
spec 7518 15433 7519
spec 15878 15822 15879
subst 15838 15840 15441 15875 15880
refl 15834
law 15882
subst 15837 15833 15441 15881 15883
+ 117 4787
+ 4759 118
= 15885 15886
spec 7518 64 7519
spec 15887 15823 15888
subst 15832 15834 15442 15884 15889
= 15431 118
= 15430 1
+ 1 1573
+ 51 15893
* 15894 4775
+ 5 10000
+ 51 15896
* 15897 15826
= 15898 1
+ 15433 15605
+ 64 15900
+ 4775 15901
+ 15454 15607
+ 4759 15903
+ 15826 15904
= 15905 1
+ 15436 1781
+ 15434 15907
+ 15433 15908
+ 64 15909
+ 5 15910
+ 15457 9076
+ 15455 15912
+ 15454 15913
+ 4759 15914
+ 17 15915
= 15916 1
+ 5 15909
+ 64 15918
+ 17 15914
+ 4759 15920
= 15921 4787
= 15920 1
+ 5 15908
+ 15433 15924
+ 17 15913
+ 15454 15926
= 15927 15475
= 15926 1
+ 5 15907
+ 15434 15930
+ 17 15912
+ 15455 15932
= 15933 15482
+ 17 15489
+ 15457 25
= 15935 15936
spec 15081 15436 15082
spec 15937 1781 15938
refl 15931
law 15940
subst 15934 15930 15821 15939 15941
+ 17 15482
+ 15455 25
= 15943 15944
spec 15081 15434 15082
spec 15945 15907 15946
subst 15929 15931 15822 15942 15947
refl 15925
law 15949
subst 15928 15924 15822 15948 15950
+ 17 15475
+ 15454 25
= 15952 15953
spec 15081 15433 15082
spec 15954 15908 15955
subst 15923 15925 15823 15951 15956
refl 15919
law 15958
subst 15922 15918 15823 15957 15959
+ 17 4787
+ 4759 25
= 15961 15962
spec 15081 64 15082
spec 15963 15909 15964
subst 15917 15919 15824 15960 15965
+ 1781 15901
+ 5 15967
+ 9076 15904
+ 17 15969
= 15970 25
= 15969 1
+ 1781 15900
+ 64 15973
+ 9076 15903
+ 4759 15975
= 15976 4787
= 15975 1
+ 1781 15605
+ 15433 15979
+ 9076 15607
+ 15454 15981
= 15982 15475
= 15981 1
+ 1781 15436
+ 15434 15985
+ 9076 15457
+ 15455 15987
= 15988 15482
spec 9127 15436 9128
refl 15986
law 15991
subst 15989 15985 15907 15990 15992
+ 9076 15482
+ 15455 9125
= 15994 15995
+ 9087 8
+ 9087 1
+ 5 15998
= 15997 15999
all 16000
spec 34 1781 2385
spec 16001 15434 16002
spec 15996 15436 16003
subst 15984 15986 15908 15993 16004
refl 15980
law 16006
subst 15983 15979 15908 16005 16007
+ 9076 15475
+ 15454 9125
= 16009 16010
spec 16001 15433 16002
spec 16011 15605 16012
subst 15978 15980 15909 16008 16013
refl 15974
law 16015
subst 15977 15973 15909 16014 16016
+ 9076 4787
+ 4759 9125
= 16018 16019
spec 16001 64 16002
spec 16020 15900 16021
subst 15972 15974 15910 16017 16022
refl 15968
law 16024
subst 15971 15967 15910 16023 16025
+ 15826 1
+ 17 9125
= 16027 16028
spec 14758 1781 14759
spec 16029 15901 16030
subst 15906 15968 15911 16026 16031
subst 15906 15911 15824 15966 16032
* 51 4775
* 15893 4775
+ 16034 16035
* 51 15826
* 15896 15826
+ 16037 16038
= 16039 1
+ 4775 16035
+ 15826 16038
= 16042 16027
= 16038 1
+ 15433 15436
+ 15780 16045
+ 15454 15457
+ 15782 16047
= 16048 1
+ 15434 16045
+ 64 16050
+ 15455 16047
+ 4759 16052
= 16053 4787
+ 15455 15475
+ 15454 15482
= 16055 16056
+ 15537 1
+ 5 16058
= 15540 16059
all 16060
spec 34 15434 2385
spec 16061 15433 16062
spec 16057 15436 16063
refl 16051
law 16065
subst 16054 16050 15900 16064 16066
spec 15785 16045 15786
subst 16049 16051 15901 16067 16068
* 1573 4775
+ 15790 16070
* 5 15826
* 10000 15826
+ 16072 16073
= 16074 1
+ 15780 16070
+ 15782 16073
= 16077 15783
= 16073 1
* 1573 5
* 1573 1781
+ 16080 16081
* 10000 17
* 10000 9076
+ 16083 16084
= 16085 1
+ 15433 16081
+ 15454 16084
= 16088 15475
= 16084 1
* 117 1781
* 1 16091
* 132 9076
* 5 16093
= 16094 59
= 16093 1
* 281 117
* 503 132
= 16098 6188
refl 16097
law 16100
subst 16099 281 1781 9468 16101
= 1 16098
* 503 1
* 132 315
= 16104 16105
spec 10015 17 10016
spec 16106 117 16107
subst 16103 16097 16091 16108 16101
subst 16096 16097 15654 16102 16109
subst 16096 15654 15435 15663 16110
refl 16092
law 16112
subst 16095 16091 15435 16111 16113
spec 10003 1781 10004
subst 16090 16092 15436 16114 16115
refl 16087
law 16117
subst 16089 16081 15436 16116 16118
+ 1 16084
= 16085 16120
= 16083 1
* 1 153
* 5 151
= 16124 59
refl 16123
law 16126
subst 16125 153 6177 6191 16127
spec 10003 5 10004
subst 16122 16123 15433 16128 16129
refl 16082
law 16131
subst 16121 16080 15433 16130 16132
subst 16086 16087 16045 16119 16133
* 10000 25
+ 16083 10001
= 16135 16136
* 9036 8
* 9036 5
* 9036 1
+ 16139 16140
= 16138 16141
all 16142
spec 74 1573 2385
spec 16143 5 16144
spec 16137 1781 16145
subst 16079 16082 16045 16134 16146
refl 16076
law 16148
subst 16078 16070 16045 16147 16149
+ 1 16073
= 16074 16151
refl 16071
law 16153
subst 16152 15790 15780 15795 16154
subst 16075 16076 16046 16150 16155
* 15896 1
+ 59 10001
= 16157 16158
spec 79 1573 14921
spec 16159 4775 16160
subst 16044 16071 16046 16156 16161
subst 16044 16046 15901 16069 16162
refl 16041
law 16164
subst 16043 16035 15901 16163 16165
+ 1 16038
= 16039 16167
= 16037 1
* 51 1781
+ 876 16170
* 51 9076
+ 5989 16172
= 16173 1
+ 5 16170
+ 17 16172
= 16176 25
spec 56 1781 2385
refl 16175
law 16179
subst 16177 16170 1781 16178 16180
+ 1 16172
= 16173 16182
refl 16171
law 16184
subst 16183 876 5 6344 16185
subst 16174 16175 4775 16181 16186
* 51 25
+ 5989 55
= 16188 16189
spec 4208 5 4209
spec 16190 1781 16191
subst 16169 16171 4775 16187 16192
refl 16036
law 16194
subst 16168 16034 4775 16193 16195
subst 16040 16041 15902 16166 16196
* 15897 1
+ 55 16157
= 16198 16199
spec 3976 15893 3977
spec 16200 4775 16201
subst 15899 16036 15902 16197 16202
subst 15899 15902 15824 16033 16203
* 15894 1100
* 15897 504
= 16206 16198
refl 16205
law 16208
subst 16207 1100 4775 15802 16209
* 1 504
= 15430 16211
= 1286 1
+ 15893 51
+ 15896 51
= 16215 1
+ 51 1573
+ 1 16217
spec 4077 1573 4079
+ 1573 51
+ 1 16220
+ 10000 51
+ 5 16222
= 16223 8
+ 10000 1
+ 1 10000
= 16225 16226
spec 15 1573 2385
spec 16227 51 16228
refl 16221
law 16230
subst 16224 16220 16217 16229 16231
+ 15896 1
+ 5 16225
= 16233 16234
spec 22 1573 4110
spec 16235 51 16236
subst 16216 16221 16218 16232 16237
subst 16216 16218 15894 16219 16238
s 15893
= 1 16215
+ 15893 0
s 16242
+ 15896 0
s 16244
= 16245 198
add0 15893
law 16247
refl 16243
law 16249
subst 16246 16242 15893 16248 16250
addS 15893 0
law 16252
subst 16216 16243 16240 16251 16253
refl 16214
law 16255
subst 16241 16214 16240 16254 16256
= 1286 198
= 483 1
* 6328 1
* 6330 5
= 16261 1
+ 55 315
+ 876 448
= 16264 1
+ 1 315
+ 5 448
= 16267 8
refl 16266
law 16269
subst 16268 315 1573 10007 16270
+ 1 448
= 16264 16272
refl 16263
law 16274
subst 16273 55 1 3962 16275
subst 16265 16266 15893 16271 16276
spec 6351 1 6352
subst 16262 16263 15893 16277 16278
= 483 64
refl 238
law 16281
subst 16280 233 6328 6381 16282
subst 16259 16260 15893 16279 16283
refl 1099
law 16285
subst 16258 238 15893 16284 16286
subst 16213 16240 16214 16257 16287
subst 16213 16214 15894 16239 16288
refl 1101
law 16290
subst 16212 1099 15894 16289 16291
subst 15892 16205 15895 16210 16292
subst 15892 15895 15824 16204 16293
refl 1102
law 16295
subst 15891 1101 15824 16294 16296
subst 15432 15825 15442 15890 16297
subst 15432 15442 1106 15820 16298
gen 16299
gen 16300
gen 16301
gen 16302
mp 1111 15429 16303
intro 16304
imp 255 14219
all 16306
imp 16307 89
all 16308
imp 16309 89
imp 209 16310
all 16311
spec 16311 1 2385
mp 97 16313 6092
intro 16314
imp 237 14219
all 16316
imp 16317 89
all 16318
imp 16319 89
imp 338 16320
imp 16311 16321
all 16322
= 7 0
imp 16324 89
all 16325
imp 16326 89
imp 16327 1089
all 16328
imp 16329 89
all 16330
imp 16331 89
imp 102 16332
ind 16311
* 6 117
s 16335
* 16336 1
* 896 0
s 16338
= 16337 16339
imp 16340 89
all 16341
imp 16342 89
imp 16327 16343
all 16344
spec 16330 0 2385
spec 186 1 2385
imp 102 191
imp 894 16348
spec 6004 0 6006
spec 16349 1 16350
mp 16327 16351 2385
mp 102 16352 5293
mp 185 16347 16353
intro 16354
dne 16355
intro 16356
gen 16357
mp 16345 16346 16358
intro 16359
intro 16360
mp 16333 16334 16361
spec 13768 5 13769
mp 107 16363 13771
mp 338 16364 2385
mp 209 2385 16365
= 7 475
imp 16367 89
all 16368
imp 16369 89
* 13258 17
s 16371
= 14229 16372
imp 16373 89
all 16374
imp 16375 89
imp 16370 16376
all 16377
imp 16378 89
all 16379
imp 16380 89
* 1043 5
= 16382 14434
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
all 16387
* 1160 5
= 16389 14445
imp 16390 89
all 16391
imp 16392 89
imp 16393 89
all 16394
imp 16395 89
imp 280 16396
imp 5531 16397
imp 13256 16398
imp 704 16399
imp 12825 2450
imp 225 16401
all 16402
* 1305 5
s 14470
= 16404 16405
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
imp 338 16412
imp 13379 16413
imp 16403 16414
imp 7078 16415
all 16416
= 221 1165
imp 16418 89
all 16419
imp 16420 89
imp 1027 2507
imp 225 16422
all 16423
* 1338 5
* 12527 1
s 16426
= 16425 16427
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 338 16434
imp 1038 16435
imp 16424 16436
imp 16421 16437
all 16438
all 16439
spec 1059 117 2385
spec 16440 17 16441
spec 16417 17 16442
spec 16400 5 16443
mp 1023 16444 2385
mp 1034 16445 2385
mp 5527 16446 5568
mp 642 16447 2385
= 7 478
imp 16449 89
all 16450
imp 16451 89
* 14575 17
s 16453
= 14603 16454
imp 16455 89
all 16456
imp 16457 89
imp 16452 16458
all 16459
imp 16460 89
all 16461
imp 16462 89
= 7 1405
imp 16464 89
all 16465
imp 16466 89
* 13523 1
* 13554 17
s 16469
= 16468 16470
imp 16471 89
all 16472
imp 16473 89
imp 16467 16474
all 16475
imp 16476 89
all 16477
imp 16478 89
* 132 16454
+ 16480 17
* 14575 16481
s 16482
= 14603 16483
imp 16484 89
all 16485
imp 16486 89
imp 16452 16487
all 16488
* 17 14434
+ 16490 1
spec 16477 16491 2385
* 1338 1
= 16493 5
imp 16494 89
all 16495
imp 16496 89
s 14679
* 14278 16498
* 117 16498
+ 16500 5
* 13258 16501
s 16502
= 1 16483
* 14575 1
s 16505
* 132 16506
+ 16507 1
* 14575 16508
s 16509
* 14577 16506
= 16510 16511
* 13554 1
s 16513
* 5 16514
+ 16515 1
* 13554 16516
s 16517
* 13554 5
s 16519
* 16520 16514
= 16518 16521
all 16522
spec 1070 13258 2385
spec 16523 117 16524
spec 16512 5 16525
refl 16503
law 16527
subst 16504 16503 16499 16526 16528
imp 2270 89
* 14577 16454
= 14603 16531
imp 16532 89
all 16533
imp 16534 89
* 13554 477
s 16536
= 16493 16537
imp 16538 89
all 16539
imp 16540 89
* 16537 5
= 16493 16542
imp 16543 89
all 16544
imp 16545 89
imp 16541 16546
= 14527 17
imp 16548 89
all 16549
imp 16550 89
= 14527 69
imp 16552 89
all 16553
imp 16554 89
imp 16551 16555
all 16556
* 198 734
s 16558
spec 960 16559 2385
spec 16557 14278 16560
spec 16547 16498 16561
= 16468 16537
imp 16563 89
all 16564
imp 16565 89
imp 2921 16566
spec 16567 1 2385
spec 214 132 5784
spec 357 1 2385
spec 356 132 16570
mp 16452 16571 2385
mp 12670 16569 16572
mp 16530 16573 2385
mp 512 16568 16574
mp 14607 16562 16575
mp 16535 2385 16576
intro 16577
* 13554 117
s 16579
* 16537 16580
= 16468 16581
imp 16582 89
all 16583
imp 16584 89
subst 361 1 132 2385 5333
* 1405 1310
s 16587
* 16588 1
= 16589 5
imp 16590 89
all 16591
imp 16592 89
* 16498 14278
= 1 16531
* 14577 1
* 1 14577
= 16596 16597
spec 66 14278 2385
spec 16598 16498 16599
refl 16499
law 16601
subst 16595 16499 16594 16600 16602
* 12497 1
= 16604 16454
imp 16605 89
all 16606
imp 16607 89
= 16589 16580
imp 16609 89
all 16610
imp 16611 89
* 16580 5
= 16589 16613
imp 16614 89
all 16615
imp 16616 89
imp 16612 16617
* 6420 1343
s 16619
* 16620 1
= 16621 17
imp 16622 89
all 16623
imp 16624 89
= 16621 69
imp 16626 89
all 16627
imp 16628 89
imp 16625 16629
all 16630
spec 960 12468 2385
spec 16631 16498 16632
spec 16618 14278 16633
* 12468 17
= 16635 16498
spec 16606 17 2385
mp 16636 16637 2385
intro 16638
mp 16608 16634 16639
subst 16593 16594 16499 16603 16640
subst 16585 132 1 16586 16641
mp 16535 2385 16642
intro 16643
mp 16530 16578 16644
intro 16645
dne 16646
subst 16497 16499 16503 16529 16647
intro 16648
gen 16649
mp 16489 16492 16650
intro 16651
mp 16479 2385 16652
intro 16653
gen 16654
mp 16385 2385 16655
intro 16656
dne 16657
mp 16463 2385 16658
intro 16659
gen 16660
mp 16388 16448 16661
intro 16662
dne 16663
mp 16381 2385 16664
intro 16665
gen 16666
mp 16309 16366 16667
intro 16668
dne 16669
intro 16670
intro 16671
gen 16672
mp 16323 16362 16673
mp 16312 16315 16674
intro 16675
intro 16676
gen 16677
gen 16678
mp 1098 16305 16679
intro 16680
* 17 6143
+ 16682 5
* 117 16683
s 16684
= 16685 1
* 5 1821
* 1 16687
+ 5302 4759
+ 16688 16689
+ 51 16690
s 281
* 16692 6143
= 1 16693
= 16693 1
+ 51 4759
+ 51 5302
* 16696 16697
+ 51 1781
* 16699 6178
= 16700 1
+ 16688 4759
+ 16697 16702
* 5 15435
+ 16704 1781
+ 6178 16705
= 16706 1
+ 5302 16702
+ 51 16708
+ 6177 16705
+ 51 16710
= 16711 221
+ 16704 1
+ 6177 16713
+ 6177 1
+ 16704 16715
= 16714 16716
+ 1779 8
+ 5 6182
= 16718 16719
all 16720
spec 34 5302 2385
spec 16721 16688 16722
spec 16717 4759 16723
refl 16709
law 16725
subst 16712 16708 16690 16724 16726
+ 6178 1
+ 51 16715
= 16728 16729
spec 3065 5302 3066
spec 16730 16702 16731
subst 16707 16709 16691 16727 16732
* 51 16697
* 4759 16697
+ 16734 16735
* 51 6178
* 1781 6178
+ 16737 16738
= 16739 1
+ 16697 16735
+ 6178 16738
= 16742 16728
= 16738 1
+ 4759 16688
spec 4790 16688 4791
* 4759 5302
+ 15721 16747
* 1781 51
* 1781 6177
+ 16749 16750
= 16751 1
+ 4759 16747
+ 1781 16750
= 16754 4788
= 16750 1
* 1 1821
* 5 16757
* 5 1747
* 17 16759
= 16760 1
* 64 1821
spec 15730 1821 15731
* 59 1821
* 69 1747
= 16765 8106
refl 16764
law 16767
subst 16766 59 64 5305 16768
= 1 16765
spec 9278 1 9279
spec 84 1821 16771
subst 16770 16764 16758 16772 16768
subst 16761 16764 16762 16769 16773
subst 16761 16762 16688 16763 16774
* 17 5302
* 5 16776
* 117 6177
* 17 16778
= 16779 70
= 16778 1
* 5302 17
spec 9201 17 9202
* 70 17
* 153 117
= 16785 1573
refl 16784
law 16787
subst 16786 70 5302 9177 16788
= 1 16785
spec 9213 17 9219
subst 16790 16784 16776 16791 16788
subst 16781 16784 16782 16789 16792
subst 16781 16782 16757 16783 16793
refl 16777
law 16795
subst 16780 16776 16757 16794 16796
spec 9277 5302 9280
subst 16756 16777 16758 16797 16798
subst 16756 16758 16688 16775 16799
refl 16753
law 16801
subst 16755 16747 16688 16800 16802
+ 1 16750
= 16751 16804
spec 53 4759 2385
refl 16748
law 16807
subst 16805 15721 4759 16806 16808
subst 16752 16753 16745 16803 16809
* 1781 221
+ 16749 9275
= 16811 16812
* 9076 8
* 9076 5
+ 16815 15659
= 16814 16816
all 16817
spec 74 4759 2385
spec 16818 51 16819
spec 16813 5302 16820
subst 16744 16748 16745 16810 16821
subst 16744 16745 16702 16746 16822
refl 16741
law 16824
subst 16743 16735 16702 16823 16825
+ 1 16738
= 16739 16827
= 16737 1
* 51 5302
+ 1976 16830
* 51 6177
+ 1976 16832
= 16833 1
+ 51 16830
+ 51 16832
= 16836 221
spec 56 5302 2385
refl 16835
law 16839
subst 16837 16830 5302 16838 16840
+ 1 16832
= 16833 16842
refl 16831
law 16844
subst 16843 1976 51 3503 16845
subst 16834 16835 16697 16841 16846
spec 4224 5302 4225
subst 16829 16831 16697 16847 16848
refl 16736
law 16850
subst 16828 16734 16697 16849 16851
subst 16740 16741 16703 16826 16852
* 16699 1
+ 55 9275
= 16854 16855
spec 3976 4759 3977
spec 16856 16697 16857
subst 16701 16736 16703 16853 16858
subst 16701 16703 16691 16733 16859
* 16696 1061
* 16699 6143
= 16862 16854
= 6143 1
+ 5302 51
+ 1 6177
= 16715 16866
spec 15 5302 2385
spec 16867 51 16868
s 5302
= 1 6181
= 6181 1
+ 5302 0
s 16873
= 6202 198
add0 5302
law 16876
refl 16874
law 16878
subst 16875 16873 5302 16877 16879
addS 5302 0
law 16881
subst 16872 16874 16870 16880 16882
refl 16865
law 16884
subst 16871 16865 16870 16883 16885
= 6143 198
refl 1061
law 16888
subst 16887 70 5302 9177 16889
subst 16864 16870 16865 16886 16890
subst 16864 16865 16697 16869 16891
refl 16861
law 16893
subst 16863 1061 16697 16892 16894
* 1 6143
= 16693 16896
= 16692 1
+ 4759 51
spec 4790 51 4791
s 4759
+ 1781 51
= 1 16902
= 16902 1
+ 4759 0
s 16905
+ 1781 0
s 16907
= 16908 198
add0 4759
law 16910
refl 16906
law 16912
subst 16909 16905 4759 16911 16913
addS 4759 0
law 16915
subst 16904 16906 16901 16914 16916
refl 16899
law 16918
subst 16903 16899 16901 16917 16919
= 16692 198
refl 1066
law 16922
subst 16921 69 4759 4766 16923
subst 16898 16901 16899 16920 16924
subst 16898 16899 16696 16900 16925
refl 1067
law 16927
subst 16897 1066 16696 16926 16928
subst 16695 16861 16698 16895 16929
subst 16695 16698 16691 16860 16930
subst 16694 1067 16691 16931 16928
+ 16690 51
+ 6177 1781
+ 16704 16934
+ 16935 51
= 16936 1
+ 51 16689
+ 16688 16938
+ 16704 221
+ 51 16713
= 16940 16941
* 17 15456
+ 16943 8
+ 16943 1
+ 5 16945
= 16944 16946
all 16947
spec 34 16688 2385
spec 16948 51 16949
spec 16942 16689 16950
+ 16689 51
+ 16688 16952
+ 16934 51
+ 16704 16954
= 16955 16713
= 16954 1
+ 5302 16696
+ 6177 221
= 16959 16729
spec 16721 51 16722
spec 16960 4759 16961
+ 5302 16899
+ 6177 16902
= 16964 16715
refl 16963
law 16966
subst 16965 16899 16696 16900 16967
+ 16934 1
+ 6177 4788
= 16969 16970
+ 1779 5
+ 16972 1
= 16973 16718
all 16974
spec 23 5302 2385
spec 16975 4759 16976
spec 16971 51 16977
subst 16957 16963 16958 16968 16978
subst 16957 16958 16938 16962 16979
refl 16953
law 16981
subst 16956 16952 16938 16980 16982
+ 16935 1
+ 16704 16969
= 16984 16985
+ 16943 5
+ 16987 1
= 16988 16944
all 16989
spec 23 16688 2385
spec 16990 16689 16991
spec 16986 51 16992
subst 16937 16953 16939 16983 16993
subst 16937 16939 16691 16951 16994
s 16690
= 1 16936
+ 16690 0
s 16998
+ 16935 0
s 17000
= 17001 198
add0 16690
law 17003
refl 16999
law 17005
subst 17002 16998 16690 17004 17006
addS 16690 0
law 17008
subst 16937 16999 16996 17007 17009
refl 16933
law 17011
subst 16997 16933 16996 17010 17012
= 16685 198
= 16684 1
* 1 4759
+ 17016 5
+ 1 17017
* 17 17018
* 5 1781
+ 17020 17
+ 5 17021
* 117 17022
= 17023 1
* 17 17017
+ 70 17025
* 117 17021
+ 153 17027
= 17028 1
+ 5302 17025
+ 6177 17027
= 17031 16715
= 17027 1
* 17 17016
+ 17034 69
* 117 17020
+ 17036 281
= 17037 1
+ 16688 69
+ 16704 281
= 17040 16713
refl 17039
law 17042
subst 17041 69 4759 4766 17043
+ 1 281
= 17037 17045
= 17036 1
* 17 4759
* 1 17048
* 5 16091
= 17050 59
= 16091 1
* 4759 17
spec 9277 17 9280
* 69 17
= 16097 1573
refl 17055
law 17057
subst 17056 69 4759 4766 17058
= 1 16097
spec 9291 17 9292
subst 17060 17055 17048 17061 17058
subst 17052 17055 17053 17059 17062
subst 17052 17053 16687 17054 17063
refl 17049
law 17065
subst 17051 17048 16687 17064 17066
* 5302 4759
spec 9201 4759 9202
* 70 4759
* 153 1781
= 17071 15434
refl 17070
law 17073
subst 17072 70 5302 9177 17074
= 1 17071
spec 9213 4759 9219
subst 17076 17070 17034 17077 17074
subst 17047 17070 17068 17075 17078
subst 17047 17068 17049 17069 17079
subst 17047 17049 16688 17067 17080
refl 17035
law 17082
subst 17046 17034 16688 17081 17083
subst 17038 17039 16702 17044 17084
+ 17020 1
* 117 17086
+ 17036 315
= 17087 17088
spec 9234 17016 9235
spec 17089 5 17090
subst 17033 17035 16702 17085 17091
refl 17030
law 17093
subst 17032 17025 16702 17092 17094
+ 1 17027
= 17028 17096
refl 17026
law 17098
subst 17097 70 5302 9177 17099
subst 17029 17030 16708 17095 17100
spec 9234 1 9235
spec 14864 17017 17102
subst 17024 17026 16708 17101 17103
subst 17024 16708 16690 16724 17104
= 16684 315
= 16683 1
+ 17017 1
+ 17021 5
= 17109 1
+ 17016 13
+ 17020 8
+ 5 17086
= 17112 17113
* 17 9076
+ 17115 8
+ 17115 1
+ 5 17117
= 17116 17118
all 17119
spec 34 17016 2385
spec 17120 1 17121
spec 17114 5 17122
+ 17016 8
+ 17020 18
= 17125 17086
refl 17124
law 17127
subst 17126 8 13 15039 17128
+ 17021 1
+ 17020 25
= 17130 17131
+ 17115 5
+ 17133 1
= 17134 17116
all 17135
spec 23 17016 2385
spec 17136 5 17137
spec 17132 1 17138
subst 17110 17124 17111 17129 17139
subst 17110 17111 17018 17123 17140
= 16683 13
= 16682 1
* 5 16697
* 17 6178
= 17145 1
+ 5 17016
spec 14192 17016 14193
* 5 5302
+ 2316 17149
* 17 6177
+ 14851 17151
= 17152 1
+ 5 17149
+ 17 17151
= 17155 25
= 17151 1
* 64 17
spec 15730 17 15731
* 59 17
* 69 117
= 17161 1573
refl 17160
law 17163
subst 17162 59 64 5305 17164
= 1 17161
spec 84 17 16771
subst 17166 17160 17149 17167 17164
subst 17157 17160 17158 17165 17168
subst 17157 17158 17016 17159 17169
refl 17154
law 17171
subst 17156 17149 17016 17170 17172
+ 1 17151
= 17152 17174
refl 17150
law 17176
subst 17175 2316 5 5335 17177
subst 17153 17154 17147 17173 17178
spec 14880 5302 14881
subst 17146 17150 17147 17179 17180
subst 17146 17147 17017 17148 17181
= 16682 70
refl 1062
law 17184
subst 17183 1061 16697 16892 17185
subst 17143 17144 17017 17182 17186
refl 1063
law 17188
subst 17142 1062 17017 17187 17189
subst 17107 17108 17018 17141 17190
refl 1064
law 17192
subst 17106 1063 17018 17191 17193
subst 17015 17019 16690 17105 17194
refl 1065
law 17196
subst 17014 1064 16690 17195 17197
subst 16686 16996 16933 17013 17198
subst 16686 16933 16691 16995 17199
subst 16686 16691 1067 16932 17200
gen 17201
gen 17202
gen 17203
mp 1071 16681 17204
intro 17205
* 11842 5
* 12468 1
s 17208
= 17207 17209
imp 17210 89
all 17211
imp 17212 89
imp 17213 89
all 17214
imp 17215 89
= 58 477
imp 17217 89
all 17218
spec 13255 198 2385
spec 231 1 2385
mp 231 17220 17221
imp 1256 191
imp 13124 17223
spec 6004 17 6006
spec 17224 117 17225
+ 198 5
= 17227 17
spec 253 5 2385
+ 6 17
= 17230 1
+ 51 13
+ 173 5
= 1 17233
= 17233 1
+ 2796 5
= 17236 1
+ 51 18
= 17238 221
refl 3063
law 17240
subst 17239 8 13 15039 17241
+ 2796 1
+ 51 25
= 17243 17244
spec 3065 5 3066
spec 17245 1 17246
subst 17237 3063 17232 17242 17247
= 17233 13
= 173 1
spec 14192 51 14193
= 1 7522
= 7522 1
= 8400 198
add0 5
law 17255
refl 6020
law 17257
subst 17254 6019 5 17256 17258
addS 5 0
law 17260
subst 17253 6020 6 17259 17261
refl 4099
law 17263
subst 17252 4099 6 17262 17264
subst 17250 4099 3061 17251 17265
refl 7
law 17267
subst 17249 6 3061 17266 17268
subst 17235 3062 17232 17248 17269
subst 17234 7 17232 17270 17268
+ 221 5
spec 3064 5 6669
= 17230 42
refl 17227
law 17275
subst 17274 198 221 6040 17276
subst 17231 17272 17232 17273 17277
subst 17231 17232 7 17271 17278
subst 17231 7 17 2385 17279
mp 17228 17229 17280
intro 17281
mp 255 17226 17282
mp 5421 17283 2385
mp 280 17222 17284
* 13401 5
s 16604
= 17286 17287
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
* 11842 1
* 11841 11841
* 11841 17296
s 17297
= 17295 17298
imp 17299 89
all 17300
= 221 11841
imp 17302 89
all 17303
imp 17304 89
spec 1011 1039 2385
= 221 483
imp 17307 89
all 17308
imp 17309 89
imp 225 17310
imp 14381 17311
spec 952 173 2385
spec 17312 477 17313
mp 14377 17314 14412
mp 7078 17315 2385
mp 17305 17306 17316
* 478 1310
s 17318
* 17319 5
s 16589
= 17320 17321
imp 17322 89
all 17323
imp 17324 89
imp 17325 89
all 17326
imp 17327 89
* 475 13400
* 5722 17329
+ 17330 5
* 13401 17331
= 17332 17287
imp 17333 89
all 17334
imp 17335 89
* 233 11841
* 2335 17337
+ 17338 1
spec 17326 17339 2385
* 11842 17339
* 12468 17338
s 17342
= 17341 17343
spec 17334 17338 2385
= 17332 1
* 11842 17338
+ 17347 17295
* 13401 17330
+ 17349 17286
= 17350 1
+ 17347 17298
* 13400 13400
* 13400 17353
s 17354
+ 17349 17355
= 17356 1
* 1159 17338
s 17358
+ 17347 17359
* 12406 17330
s 17361
+ 17349 17362
= 17363 1
+ 11842 1159
* 17365 17338
s 17366
+ 13401 12406
* 17368 17330
s 17369
* 1 17330
s 17371
= 17370 17372
= 1 12497
= 12497 1
+ 233 173
* 17376 734
s 17377
+ 475 233
* 17379 1165
s 17380
= 17381 1
+ 11841 1159
s 17383
= 1 17368
+ 13401 1
+ 13400 1
s 17387
= 17386 17388
spec 11 11841 2385
spec 17389 1159 17390
refl 17365
law 17392
subst 17385 17365 17384 17391 17393
= 17381 198
* 17379 1
+ 486 238
= 17396 17397
+ 478 5
* 17399 1
+ 13995 59
= 17400 17401
all 17402
spec 80 233 2385
spec 17403 173 17404
spec 17398 734 17405
refl 17378
law 17407
subst 17395 17377 17383 17406 17408
subst 17382 17384 17365 17394 17409
s 9899
= 12497 17411
+ 233 17
s 17413
= 1 17379
addS 233 17
law 17416
refl 17376
law 17418
subst 17415 17376 17414 17417 17419
= 478 198
+ 475 117
= 1 17422
refl 17413
law 17424
subst 17423 17413 132 2385 17425
refl 475
law 17427
subst 17421 132 17413 17426 17428
subst 15010 17414 17376 17420 17429
refl 12468
law 17431
subst 17412 475 17376 17430 17432
subst 17375 17378 17365 17410 17433
subst 17374 12468 17365 17434 17432
refl 17367
law 17436
subst 17373 17365 12468 17435 17437
+ 17347 17358
s 17439
+ 17349 17361
s 17441
= 17442 198
= 1 17369
* 17368 1
* 13401 1
* 12406 1
+ 17446 17447
= 17445 17448
+ 17319 5
* 17450 1
* 17319 1
+ 17452 59
= 17451 17453
all 17454
spec 80 11842 2385
spec 17455 1159 17456
spec 17449 17338 17457
refl 17366
law 17459
subst 17444 17366 17439 17458 17460
refl 17440
law 17462
subst 17443 17439 17366 17461 17463
addS 17347 17358
law 17465
subst 17364 17440 17367 17464 17466
subst 17364 17367 17343 17438 17467
+ 17349 198
= 17356 17469
= 1 17361
= 17361 1
* 173 2335
* 734 17337
* 17473 17474
* 1165 17329
* 1 17476
= 17477 17354
* 233 5722
= 1 17479
= 17479 1
* 173 5
* 233 17482
* 475 5713
= 17484 486
refl 17483
law 17486
subst 17485 17482 734 2385 17487
+ 17020 6177
+ 4759 17489
+ 5 17490
= 1 17484
= 17484 1
+ 5 4759
* 6328 17494
* 6330 15437
= 17496 1
+ 17494 17489
+ 15437 1
+ 17 4788
= 17499 17500
spec 14758 4759 14759
spec 17501 17489 17502
* 51 17494
* 117 17494
+ 17504 17505
* 51 15437
* 132 15437
+ 17507 17508
= 17509 1
+ 17494 17505
+ 15437 17508
= 17512 17499
= 17508 1
+ 6177 17020
spec 6184 17020 6185
* 117 4759
+ 153 17517
* 132 1781
+ 151 17519
= 17520 1
+ 6177 17517
+ 1779 17519
= 17523 6182
= 17519 1
* 5 281
* 17 503
= 17527 70
refl 17526
law 17529
subst 17528 281 1781 9468 17530
* 6177 17
* 1779 1
* 17 450
= 17533 17534
spec 9278 117 9279
spec 17535 17 17536
* 153 17
* 151 117
= 17539 1573
refl 17538
law 17541
subst 17540 153 6177 6191 17542
= 1 17539
* 151 1
* 132 70
= 17545 17546
spec 10015 5 10016
spec 17547 17 17548
subst 17544 17538 17517 17549 17542
subst 17525 17538 17532 17543 17550
subst 17525 17532 17526 17537 17551
subst 17525 17526 17020 17531 17552
refl 17522
law 17554
subst 17524 17517 17020 17553 17555
+ 1 17519
= 17520 17557
refl 17518
law 17559
subst 17558 153 6177 6191 17560
subst 17521 17522 17515 17556 17561
* 132 25
+ 151 450
= 17563 17564
* 477 8
+ 568 571
= 17566 17567
all 17568
spec 74 117 2385
spec 17569 5 17570
spec 17565 4759 17571
subst 17514 17518 17515 17562 17572
subst 17514 17515 17489 17516 17573
refl 17511
law 17575
subst 17513 17505 17489 17574 17576
+ 1 17508
= 17509 17578
= 17507 1
* 51 4759
+ 876 17581
+ 5989 16170
= 17583 1
+ 5 17581
+ 17 16170
= 17586 25
spec 56 4759 2385
refl 17585
law 17589
subst 17587 17581 4759 17588 17590
+ 1 16170
= 17583 17592
refl 17582
law 17594
subst 17593 876 5 6344 17595
subst 17584 17585 17494 17591 17596
spec 16190 4759 16191
subst 17580 17582 17494 17597 17598
refl 17506
law 17600
subst 17579 17504 17494 17599 17601
subst 17510 17511 17498 17577 17602
spec 6351 17494 6352
subst 17497 17506 17498 17603 17604
subst 17497 17498 17491 17503 17605
* 6328 17482
* 6330 5713
= 17608 6349
= 5713 1
* 2796 5
* 6328 17
= 17612 1
+ 876 69
+ 5989 281
= 17615 1
+ 5 69
+ 17 281
= 17618 25
refl 17617
law 17620
subst 17619 69 4759 4766 17621
= 17615 17045
refl 17614
law 17624
subst 17623 876 5 6344 17625
subst 17616 17617 17494 17622 17626
= 16260 16263
spec 3976 17 3977
spec 17628 5 17629
subst 17613 17614 17494 17627 17630
= 5713 5302
refl 17482
law 17633
subst 17632 173 2796 8413 17634
subst 17610 17611 17494 17631 17635
refl 17607
law 17637
subst 17609 17482 17494 17636 17638
* 1 5713
= 17484 17640
subst 17641 233 6328 6381 17487
subst 17493 17607 17495 17639 17642
subst 17493 17495 17491 17606 17643
subst 17492 17483 17491 17644 17487
* 2796 6325
+ 17 1779
* 6328 17647
= 17648 1
+ 4759 17020
+ 6325 17650
+ 1781 17115
+ 17647 17652
= 17653 1
+ 6177 17650
+ 5 17655
+ 1779 17652
+ 17 17657
= 17658 25
= 17657 1
+ 4759 17515
+ 1779 17115
+ 1781 17662
= 17663 4788
refl 17661
law 17665
subst 17664 17515 17489 17516 17666
+ 1779 4788
+ 1781 6182
= 17668 17669
+ 1413 8
+ 5 9323
= 17671 17672
all 17673
spec 34 6177 2385
spec 17674 4759 17675
spec 17670 17020 17676
subst 17660 17661 17490 17667 17677
refl 17656
law 17679
subst 17659 17655 17490 17678 17680
+ 17647 1
+ 17 6182
= 17682 17683
spec 14758 6177 14759
spec 17684 17650 17685
subst 17654 17656 17491 17681 17686
* 51 6325
* 17 6325
+ 17688 17689
* 51 17647
* 117 17647
+ 17691 17692
= 17693 1
+ 6325 17689
+ 17647 17692
= 17696 17682
= 17692 1
+ 69 17151
* 117 1779
+ 281 17700
= 17701 1
+ 4759 17151
+ 1781 17700
= 17704 4788
= 17700 1
* 4759 117
spec 9277 117 9280
* 281 132
= 17709 6188
refl 17161
law 17711
subst 17710 69 4759 4766 17712
= 1 17709
spec 9291 117 9292
subst 17714 17161 17151 17715 17712
subst 17706 17161 17707 17713 17716
subst 17706 17707 17020 17708 17717
refl 17703
law 17719
subst 17705 17151 17020 17718 17720
+ 1 17700
= 17701 17722
refl 17699
law 17724
subst 17723 69 4759 4766 17725
subst 17702 17703 17650 17721 17726
* 117 25
+ 281 315
= 17728 17729
spec 9234 5 9235
spec 17730 6177 17731
subst 17698 17699 17650 17727 17732
refl 17695
law 17734
subst 17697 17689 17650 17733 17735
+ 1 17692
= 17693 17737
= 17691 1
+ 876 16832
* 51 1779
+ 5989 17741
= 17742 1
+ 5 16832
+ 17 17741
= 17745 25
spec 56 6177 2385
refl 17744
law 17748
subst 17746 16832 6177 17747 17749
+ 1 17741
= 17742 17751
refl 17740
law 17753
subst 17752 876 5 6344 17754
subst 17743 17744 6325 17750 17755
spec 16190 6177 16191
subst 17739 17740 6325 17756 17757
refl 17690
law 17759
subst 17738 17688 6325 17758 17760
subst 17694 17695 17651 17736 17761
spec 17628 6325 17629
subst 17649 17690 17651 17762 17763
subst 17649 17651 17491 17687 17764
* 2796 2335
* 6328 5722
= 17767 16260
refl 17766
law 17769
subst 17768 2335 6325 6385 17770
* 1 5722
= 17479 17772
refl 17473
law 17774
subst 17773 173 2796 8413 17775
subst 17481 17766 17646 17771 17776
subst 17481 17646 17491 17765 17777
subst 17481 17491 17483 17645 17778
subst 17481 17483 11841 17488 17779
subst 17480 17473 11841 17780 17775
* 13400 1
= 17782 17354
= 1 17476
= 17476 1
* 734 233
* 17786 11841
* 1165 475
* 17788 13400
* 1 13400
= 17789 17790
= 2472 9899
spec 66 734 2385
spec 17792 233 17793
refl 17787
law 17795
subst 17791 17786 11841 17794 17796
= 1 17789
* 17788 1
* 1165 486
= 17799 17800
* 2527 1
* 1310 59
= 17802 17803
all 17804
spec 86 734 2385
spec 17805 233 17806
spec 17801 11841 17807
subst 17798 17787 17474 17808 17796
subst 17785 17787 17296 17797 17809
refl 17474
law 17811
subst 17784 17474 17296 17810 17812
refl 17297
law 17814
subst 17783 17296 17474 17813 17815
subst 17478 11841 17473 17781 17816
* 5722 1
* 12406 17818
* 17479 2472
= 17819 17820
* 12452 59
* 483 2529
= 17822 17823
all 17824
* 5116 59
* 1546 70
= 17826 17827
all 17828
all 17829
spec 1018 173 2385
spec 17830 734 17831
spec 17825 2335 17832
spec 17821 17337 17833
subst 17472 17475 17297 17817 17834
refl 17358
law 17836
subst 17471 17358 17297 17835 17837
refl 17352
law 17839
subst 17470 17297 17358 17838 17840
subst 17357 17360 17343 17468 17841
+ 17349 1
= 17350 17843
refl 17348
law 17845
subst 17844 17295 17298 2385 17846
subst 17351 17352 17343 17842 17847
+ 17330 1
* 13401 17849
+ 17349 17446
= 17850 17851
* 17319 8
+ 17320 17452
= 17853 17854
all 17855
spec 74 11842 2385
spec 17856 17338 17857
spec 17852 1 17858
subst 17346 17348 17343 17848 17859
mp 17344 17345 17860
intro 17861
mp 17336 17340 17862
intro 17863
mp 17328 2385 17864
intro 17865
gen 17866
mp 17301 17317 17867
intro 17868
dne 17869
mp 17294 2385 17870
intro 17871
gen 17872
mp 17219 17285 17873
intro 17874
dne 17875
mp 17216 2385 17876
intro 17877
gen 17878
mp 337 2385 17879
intro 17880
dne 17881
intro 17882
intro 17883
intro 17884
intro 17885
gen 17886
gen 17887
gen 17888
gen 17889
mp 1060 17206 17890
intro 17891
* 503 69
= 17893 1
* 117 83
* 117 69
* 132 17896
= 17897 1
* 117 15729
* 151 153
= 1 17900
spec 17547 70 17548
refl 1014
law 17903
subst 17901 1014 17899 17902 17904
= 17897 450
= 17896 1
* 17 153
= 1 17908
= 17908 1
= 17908 70
refl 15729
law 17912
subst 17911 70 5302 9177 17913
subst 17910 17149 17016 17170 17914
subst 17909 15729 17016 17915 17913
* 17 64
= 17517 1
* 1 69
= 17526 59
refl 17919
law 17921
subst 17920 69 4759 4766 17922
* 5302 5
spec 9201 5 9202
* 70 5
= 17538 5302
refl 17926
law 17928
subst 17927 70 5302 9177 17929
= 1 17538
spec 9213 5 9219
subst 17931 17926 17917 17932 17929
subst 17918 17926 17924 17930 17933
subst 17918 17924 17919 17925 17934
subst 17918 17919 17016 17923 17935
= 17896 315
refl 83
law 17938
subst 17937 59 64 5305 17939
subst 17907 17917 17016 17936 17940
subst 17907 17016 15729 17916 17941
refl 17895
law 17943
subst 17906 83 15729 17942 17944
subst 17898 17899 1014 17905 17945
spec 16106 59 16107
subst 17894 17895 1014 17946 17947
gen 17948
gen 17949
gen 17950
gen 17951
mp 1019 17892 17952
intro 17953
spec 226 1 2385
mp 225 17955 2385
* 173 1
* 17 1821
s 17958
= 17957 17959
imp 17960 89
all 17961
imp 17962 89
s 59
* 6 17964
= 17965 1006
spec 17961 17964 2385
s 64
* 198 17968
* 1 5098
s 17970
= 17969 17971
* 6 5
s 17973
* 6558 17974
= 17975 1
+ 5098 17970
+ 5098 17977
+ 5098 17978
+ 1 17979
+ 1 17980
+ 1 17981
+ 51 17982
+ 51 17983
* 198 5673
s 17985
* 6 1990
s 17987
= 1 17988
= 17988 1
+ 17983 51
+ 1004 1005
+ 1004 17992
+ 1004 17993
+ 5 17994
+ 5 17995
+ 5 17996
+ 51 17997
+ 17998 51
= 17999 1
+ 17982 51
+ 51 18001
+ 17997 51
+ 51 18003
= 18004 221
= 18003 1
+ 51 17981
+ 1 18007
spec 4077 17981 4079
+ 17981 51
+ 1 18010
+ 17996 51
+ 5 18012
= 18013 8
= 18012 1
+ 51 17980
+ 1 18016
spec 4077 17980 4079
+ 17980 51
+ 1 18019
+ 17995 51
+ 5 18021
= 18022 8
= 18021 1
+ 51 17979
+ 1 18025
spec 4077 17979 4079
+ 17979 51
+ 1 18028
+ 17994 51
+ 5 18030
= 18031 8
= 18030 1
+ 51 17978
+ 5098 18034
+ 1004 221
= 18036 6776
spec 6767 51 6768
spec 18037 17978 18038
+ 17978 51
+ 5098 18040
+ 17993 51
+ 1004 18042
= 18043 1996
= 18042 1
+ 51 17977
+ 5098 18046
spec 18037 17977 18038
+ 17977 51
+ 5098 18049
+ 17992 51
+ 1004 18051
= 18052 1996
= 18051 1
+ 51 17970
+ 5098 18055
spec 18037 17970 18038
+ 17970 51
+ 5098 18058
+ 1005 51
+ 1004 18060
= 18061 1996
+ 1005 1
+ 1 1005
= 18063 18064
spec 15 17970 2385
spec 18065 51 18066
refl 18059
law 18068
subst 18062 18058 18055 18067 18069
+ 17992 1
+ 1004 18063
= 18071 18072
+ 1821 5
+ 18074 1
= 18075 6764
all 18076
spec 23 5098 2385
spec 18077 17970 18078
spec 18073 51 18079
subst 18054 18059 18056 18070 18080
subst 18054 18056 18046 18057 18081
refl 18050
law 18083
subst 18053 18049 18046 18082 18084
+ 17993 1
+ 1004 18071
= 18086 18087
spec 18077 17977 18078
spec 18088 51 18089
subst 18045 18050 18047 18085 18090
subst 18045 18047 18034 18048 18091
refl 18041
law 18093
subst 18044 18040 18034 18092 18094
+ 17994 1
+ 1004 18086
= 18096 18097
spec 18077 17978 18078
spec 18098 51 18099
subst 18033 18041 18035 18095 18100
subst 18033 18035 18025 18039 18101
refl 18029
law 18103
subst 18032 18028 18025 18102 18104
+ 17995 1
+ 5 18096
= 18106 18107
spec 22 17979 4110
spec 18108 51 18109
subst 18024 18029 18026 18105 18110
subst 18024 18026 18016 18027 18111
refl 18020
law 18113
subst 18023 18019 18016 18112 18114
+ 17996 1
+ 5 18106
= 18116 18117
spec 22 17980 4110
spec 18118 51 18119
subst 18015 18020 18017 18115 18120
subst 18015 18017 18007 18018 18121
refl 18011
law 18123
subst 18014 18010 18007 18122 18124
+ 17997 1
+ 5 18116
= 18126 18127
spec 22 17981 4110
spec 18128 51 18129
subst 18006 18011 18008 18125 18130
subst 18006 18008 17983 18009 18131
refl 18002
law 18133
subst 18005 18001 17983 18132 18134
+ 17998 1
+ 51 18126
= 18136 18137
spec 3065 17982 3066
spec 18138 51 18139
subst 18000 18002 17984 18135 18140
s 17983
= 1 17999
+ 17983 0
s 18144
+ 17998 0
s 18146
= 18147 198
add0 17983
law 18149
refl 18145
law 18151
subst 18148 18144 17983 18150 18152
addS 17983 0
law 18154
subst 18000 18145 18142 18153 18155
refl 17991
law 18157
subst 18143 17991 18142 18156 18158
= 17988 198
= 17987 1
* 221 6663
* 3061 8850
= 18163 1
+ 1 17978
+ 6663 18165
+ 5 17993
+ 8850 18167
= 18168 1
+ 6662 18165
+ 51 18170
+ 8849 18167
+ 51 18172
= 18173 221
= 18172 1
+ 6661 18165
+ 1 18176
+ 8848 18167
+ 5 18178
= 18179 8
= 18178 1
+ 5098 18165
+ 1 18182
+ 1004 18167
+ 5 18184
= 18185 8
spec 6763 17978 6769
refl 18183
law 18188
subst 18186 18182 17980 18187 18189
+ 8848 1
= 18191 6762
spec 22 5098 4110
spec 18192 18165 18193
subst 18181 18183 17981 18190 18194
refl 18177
law 18196
subst 18180 18176 17981 18195 18197
+ 8849 1
+ 5 18191
= 18199 18200
spec 22 6661 4110
spec 18201 18165 18202
subst 18175 18177 17982 18198 18203
refl 18171
law 18205
subst 18174 18170 17982 18204 18206
+ 51 18199
= 8852 18208
spec 3065 6662 3066
spec 18209 18165 18210
subst 18169 18171 17983 18207 18211
* 51 6663
* 1 6663
+ 18213 18214
* 51 8850
* 5 8850
+ 18216 18217
= 18218 1
+ 6663 18214
+ 8850 18217
= 18221 8852
= 18217 1
* 1 6662
+ 52 18224
* 5 8849
+ 2316 18226
= 18227 1
+ 1 18224
+ 5 18226
= 18230 8
= 18226 1
* 1 6661
+ 5098 18233
* 5 8848
+ 1004 18235
= 18236 1996
* 5 8
+ 1004 59
= 18238 18239
spec 73 1 6692
spec 18240 5098 18241
refl 18234
law 18243
subst 18237 18233 17977 18242 18244
spec 18240 6661 18241
subst 18232 18234 17978 18245 18246
refl 18229
law 18248
subst 18231 18224 17978 18247 18249
+ 1 18226
= 18227 18251
refl 18225
law 18253
subst 18252 52 1 6685 18254
subst 18228 18229 18165 18250 18255
spec 6691 6662 6693
subst 18223 18225 18165 18256 18257
refl 18220
law 18259
subst 18222 18214 18165 18258 18260
+ 1 18217
= 18218 18262
= 18216 1
* 51 6662
+ 1976 18265
* 51 8849
+ 1976 18267
= 18268 1
+ 51 18265
+ 51 18267
= 18271 221
= 18267 1
* 51 6661
+ 55 18274
* 51 8848
+ 876 18276
= 18277 1
+ 1 18274
+ 5 18276
= 18280 8
= 18276 1
* 51 5098
+ 55 18283
* 51 1004
+ 876 18285
= 18286 1
+ 1 18283
+ 5 18285
= 18289 8
spec 56 5098 2385
refl 18288
law 18292
subst 18290 18283 5098 18291 18293
+ 1 18285
= 18286 18295
refl 18284
law 18297
subst 18296 55 1 3962 18298
subst 18287 18288 6661 18294 18299
spec 4207 5098 4210
subst 18282 18284 6661 18300 18301
refl 18279
law 18303
subst 18281 18274 6661 18302 18304
+ 1 18276
= 18277 18306
refl 18275
law 18308
subst 18307 55 1 3962 18309
subst 18278 18279 6662 18305 18310
spec 4207 6661 4210
subst 18273 18275 6662 18311 18312
refl 18270
law 18314
subst 18272 18265 6662 18313 18315
+ 1 18267
= 18268 18317
refl 18266
law 18319
subst 18318 1976 51 3503 18320
subst 18269 18270 6663 18316 18321
spec 4224 6662 4225
subst 18264 18266 6663 18322 18323
refl 18215
law 18325
subst 18263 18213 6663 18324 18326
subst 18219 18220 18166 18261 18327
spec 3975 6663 6721
subst 18164 18215 18166 18328 18329
subst 18164 18166 17983 18212 18330
* 221 5673
* 3061 1990
= 18333 3973
refl 18332
law 18335
subst 18334 5673 6663 6737 18336
* 1 1990
= 17987 18338
refl 17985
law 18340
subst 18339 198 221 6040 18341
subst 18161 18332 18162 18337 18342
subst 18161 18162 17983 18331 18343
refl 17986
law 18345
subst 18160 17985 17983 18344 18346
subst 17990 18142 17991 18159 18347
subst 17990 17991 17984 18141 18348
subst 17989 17986 17984 18349 18346
+ 51 6661
* 3059 18351
+ 51 8848
* 4335 18353
= 18354 1
+ 1 18165
+ 51 18356
+ 18351 18357
+ 5 18167
+ 51 18359
+ 18353 18360
= 18361 1
+ 6661 18357
+ 51 18363
+ 8848 18360
+ 51 18365
= 18366 221
= 18365 1
+ 5098 18357
+ 1 18369
+ 1004 18360
+ 5 18371
= 18372 8
= 18371 1
+ 5098 18356
+ 51 18375
+ 1004 18359
+ 51 18377
= 18378 221
= 18377 1
spec 6763 18165 6769
subst 18380 18183 17981 18190 18381
refl 18376
law 18383
subst 18379 18375 17981 18382 18384
spec 18037 18356 18038
subst 18374 18376 18007 18385 18386
refl 18370
law 18388
subst 18373 18369 18007 18387 18389
spec 18192 18357 18193
subst 18368 18370 18008 18390 18391
subst 18368 18008 17983 18009 18392
refl 18364
law 18394
subst 18367 18363 17983 18393 18395
+ 18353 1
+ 51 18191
= 18397 18398
spec 3065 6661 3066
spec 18399 18357 18400
subst 18362 18364 17984 18396 18401
* 51 18351
* 221 18351
+ 18403 18404
* 51 18353
* 3061 18353
+ 18406 18407
= 18408 1
+ 18351 18404
+ 18353 18407
= 18411 18397
= 18407 1
+ 1 17977
+ 18351 18414
+ 5 17992
+ 18353 18416
= 18417 1
+ 6661 18414
+ 51 18419
+ 8848 18416
+ 51 18421
= 18422 221
= 18421 1
+ 5098 18414
+ 1 18425
+ 1004 18416
+ 5 18427
= 18428 8
spec 6763 17977 6769
refl 18426
law 18431
subst 18429 18425 18165 18430 18432
spec 18192 18414 18193
subst 18424 18426 18356 18433 18434
refl 18420
law 18436
subst 18423 18419 18356 18435 18437
spec 18399 18414 18400
subst 18418 18420 18357 18438 18439
* 1 18351
+ 18403 18441
* 5 18353
+ 18406 18443
= 18444 1
+ 18351 18441
+ 18353 18443
= 18447 18397
= 18443 1
+ 52 18233
+ 2316 18235
= 18451 1
+ 1 18233
+ 5 18235
= 18454 8
refl 18453
law 18456
subst 18455 18233 17977 18242 18457
+ 1 18235
= 18451 18459
refl 18450
law 18461
subst 18460 52 1 6685 18462
subst 18452 18453 18414 18458 18463
spec 6691 6661 6693
subst 18449 18450 18414 18464 18465
refl 18446
law 18467
subst 18448 18441 18414 18466 18468
+ 1 18443
= 18444 18470
= 18406 1
+ 1976 18274
+ 1976 18276
= 18474 1
+ 51 18274
+ 51 18276
= 18477 221
refl 18476
law 18479
subst 18478 18274 6661 18302 18480
= 18474 18306
refl 18473
law 18483
subst 18482 1976 51 3503 18484
subst 18475 18476 18351 18481 18485
spec 4224 6661 4225
subst 18472 18473 18351 18486 18487
refl 18442
law 18489
subst 18471 18403 18351 18488 18490
subst 18445 18446 18415 18469 18491
spec 3975 18351 6721
subst 18413 18442 18415 18492 18493
subst 18413 18415 18357 18440 18494
refl 18410
law 18496
subst 18412 18404 18357 18495 18497
+ 1 18407
= 18408 18499
refl 18405
law 18501
subst 18500 18403 18351 18488 18502
subst 18409 18410 18358 18498 18503
spec 8800 18351 8801
subst 18355 18405 18358 18504 18505
subst 18355 18358 17984 18402 18506
* 198 1
s 18508
* 3059 18509
* 4335 17974
= 18511 8798
= 17974 1
+ 6661 51
+ 8848 51
= 18515 1
+ 1 6739
spec 4077 5098 4079
+ 1 6784
+ 5 6786
= 18520 8
refl 18519
law 18522
subst 18521 6784 6739 6785 18523
spec 18192 51 18193
subst 18516 18519 18517 18524 18525
subst 18516 18517 18351 18518 18526
s 6661
= 1 18515
+ 6661 0
s 18530
+ 8848 0
s 18532
= 18533 198
add0 6661
law 18535
refl 18531
law 18537
subst 18534 18530 6661 18536 18538
addS 6661 0
law 18540
subst 18516 18531 18528 18539 18541
refl 18514
law 18543
subst 18529 18514 18528 18542 18544
= 17974 198
= 17973 1
= 17973 64
refl 18508
law 18549
subst 18548 198 221 6040 18550
subst 18547 8772 6661 8788 18551
refl 18509
law 18553
subst 18546 18508 6661 18552 18554
subst 18513 18528 18514 18545 18555
subst 18513 18514 18351 18527 18556
refl 18510
law 18558
subst 18512 18509 18351 18557 18559
* 1 17974
= 17975 18561
* 8761 18509
refl 18563
law 18564
subst 18562 8761 3059 8834 18565
subst 17976 18510 18352 18560 18566
subst 17976 18352 17984 18507 18567
subst 17976 17984 17986 18350 18568
subst 17972 198 5 8757 18569
mp 17966 17967 18570
intro 18571
mp 17963 2385 18572
intro 18573
gen 18574
mp 201 17956 18575
intro 18576
dne 18577
intro 18578
gen 18579
mp 1012 17954 18580
intro 18581
imp 992 89
all 18583
= 13789 17
imp 18585 89
all 18586
imp 18587 89
imp 18588 89
imp 1237 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
spec 250 8754 2385
spec 18594 17 18595
imp 1245 89
all 18597
imp 18598 89
spec 18597 1 2385
imp 13796 1245
* 1040 1
+ 18602 5
= 18603 734
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
imp 11559 18608
imp 18609 89
imp 18610 11568
all 18611
= 985 1165
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
imp 900 18617
imp 18618 89
= 1165 902
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
imp 900 18624
imp 18625 89
imp 18619 18626
all 18627
all 18628
spec 996 117 2385
spec 18629 17 18630
spec 18612 5 18631
spec 18601 1 18632
mp 992 18633 2385
mp 909 18600 18634
intro 18635
mp 18599 2385 18636
intro 18637
gen 18638
mp 18584 18596 18639
intro 18640
dne 18641
gen 18642
gen 18643
gen 18644
mp 1003 18582 18645
intro 18646
mp 991 2385 13935
intro 18648
dne 18649
mp 900 2385 18650
mp 989 2385 2385
intro 18652
intro 18653
mp 991 2385 18654
intro 18655
dne 18656
spec 1119 1 2385
= 477 1
= 1 13948
subst 18660 985 132 2385 13958
subst 18659 985 902 13959 18661
mp 903 18658 18662
intro 18663
mp 1121 2385 18664
intro 18665
gen 18666
mp 988 18657 18667
intro 18668
dne 18669
mp 906 18651 18670
intro 18671
intro 18672
gen 18673
gen 18674
gen 18675
gen 18676
mp 997 18647 18677
intro 18678
imp 6593 969
imp 225 18680
all 18681
imp 18682 973
imp 18683 89
imp 18684 89
imp 225 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
imp 981 18690
all 18691
imp 407 969
imp 225 18693
all 18694
imp 18695 205
imp 18696 89
imp 18697 89
imp 225 18698
imp 18699 89
imp 18700 89
all 18701
imp 18702 89
ind 981
= 59 173
imp 18705 89
all 18706
imp 18707 89
imp 407 18708
imp 225 18709
all 18710
imp 107 89
imp 18711 18712
imp 18713 89
imp 18714 89
imp 231 18715
imp 18716 89
spec 18701 198 2385
mp 231 2385 17221
= 221 0
imp 18720 89
all 18721
imp 18722 89
spec 186 0 2385
spec 2941 1 2942
spec 2940 0 18725
mp 225 18726 2385
mp 407 18727 2385
mp 18723 18724 18728
intro 18729
dne 18730
intro 18731
intro 18732
gen 18733
mp 18711 2385 18734
mp 107 18735 13771
intro 18736
mp 18714 18719 18737
intro 18738
mp 18717 18718 18739
intro 18740
mp 18703 18704 18741
= 8 475
imp 18743 89
all 18744
imp 18745 89
imp 18746 969
imp 225 18747
all 18748
imp 18749 5459
imp 18750 89
imp 18751 89
imp 225 18752
imp 18753 89
imp 18754 89
all 18755
imp 18756 89
* 5 173
= 221 18758
imp 18759 89
all 18760
imp 18761 89
* 17 233
= 59 18763
imp 18764 89
all 18765
imp 18766 89
imp 6593 18767
imp 225 18768
all 18769
= 118 18758
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
imp 18770 18775
imp 18776 89
imp 18777 89
imp 18762 18778
imp 18779 89
spec 18755 6731 2385
= 221 173
imp 18782 89
all 18783
imp 18784 89
spec 952 1 2385
spec 951 6 18786
mp 225 18787 2385
spec 231 5 2385
mp 18785 18788 18789
mp 18762 2385 18790
imp 8747 89
= 70 153
imp 18793 89
all 18794
imp 18795 89
imp 794 18796
spec 960 1 2385
spec 959 5 18798
spec 18797 173 18799
imp 1027 1075
imp 225 18801
spec 18802 1 2385
mp 225 18803 2385
spec 356 17 16570
spec 214 173 5784
mp 6593 18806 2385
mp 18792 18807 2385
mp 237 18805 18808
mp 965 18804 18809
mp 969 18800 18810
mp 18767 2385 18811
intro 18812
= 64 18758
spec 18765 5 2385
= 5302 18763
subst 361 1 173 2385 5333
= 238 8417
spec 66 173 2385
spec 18818 5 18819
subst 18816 173 1 18817 18820
mp 18814 18815 18821
intro 18822
mp 18767 2385 18823
intro 18824
mp 18792 18813 18825
intro 18826
dne 18827
intro 18828
intro 18829
gen 18830
mp 18770 2385 18831
= 8 18758
imp 18833 89
all 18834
imp 18835 89
spec 12934 1 12935
spec 14327 6731 18837
mp 126 18838 2385
spec 561 1 2385
spec 560 6 18840
mp 18785 18841 18789
mp 18836 18839 18842
mp 18774 18832 18843
intro 18844
mp 18777 18791 18845
intro 18846
mp 18780 18781 18847
intro 18848
intro 18849
mp 126 2385 2385
intro 18851
intro 18852
mp 974 2385 18853
intro 18854
dne 18855
mp 126 18850 18856
intro 18857
mp 972 2385 2385
intro 18859
intro 18860
mp 974 2385 18861
intro 18862
dne 18863
mp 972 18858 18864
intro 18865
mp 975 2385 2385
intro 18867
intro 18868
mp 977 2385 18869
intro 18870
dne 18871
mp 975 18866 18872
intro 18873
mp 977 2385 13102
intro 18875
dne 18876
mp 225 18874 18877
intro 18878
mp 978 18879 2385
mp 18757 2385 18880
intro 18881
gen 18882
mp 980 2385 18883
intro 18884
dne 18885
intro 18886
gen 18887
mp 18692 18742 18888
gen 18889
mp 983 18679 18890
intro 18891
= 450 281
imp 18893 89
all 18894
imp 18895 89
* 117 64
= 18897 69
spec 18894 64 2385
* 132 4759
= 18900 1
* 315 5
* 448 17
= 18903 5302
refl 18902
law 18905
subst 18904 315 17 2385 18906
= 1 18903
spec 9216 5 10017
subst 18908 18902 18897 18909 18906
subst 18901 18902 69 18907 18910
mp 18898 18899 18911
intro 18912
mp 18896 2385 18913
intro 18914
gen 18915
mp 412 2385 18916
intro 18917
dne 18918
intro 18919
gen 18920
gen 18921
gen 18922
mp 961 18892 18923
intro 18924
+ 1976 1
= 18926 69
imp 18927 89
all 18928
imp 18929 89
= 18926 5
imp 18931 89
all 18932
imp 18933 89
imp 18934 225
imp 1980 18935
spec 2941 1976 2942
spec 18936 59 18937
= 51 1976
imp 2859 225
spec 115 51 2385
spec 18940 1976 18941
mp 18939 18942 6851
mp 1980 18938 18943
= 18926 153
imp 18945 89
all 18946
imp 18947 89
imp 225 18948
imp 276 18949
= 14392 448
imp 18951 89
all 18952
imp 18953 89
imp 113 18954
imp 1023 18955
all 18956
spec 14407 5 14408
spec 18957 51 18958
spec 18950 1 18959
mp 303 18960 2385
mp 225 18961 2385
mp 18930 18944 18962
intro 18963
intro 18964
gen 18965
gen 18966
mp 953 18925 18967
intro 18968
= 51 883
imp 18970 89
all 18971
imp 18972 89
imp 18973 89
imp 881 18974
imp 18975 89
= 51 902
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 900 18981
imp 18982 89
s 10000
+ 18984 1
= 18985 915
imp 18986 89
all 18987
imp 18988 89
+ 920 10000
= 51 18990
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 18989 18995
imp 18996 89
imp 18983 18997
imp 894 18998
all 18999
all 19000
imp 18976 89
imp 19001 19002
imp 19003 89
imp 19004 89
imp 18976 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
spec 942 51 2385
s 1976
= 875 19012
imp 19013 89
all 19014
imp 19015 89
* 1 19012
+ 19017 51
= 51 19018
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
imp 19016 19023
imp 19024 89
* 173 51
s 19026
= 7 19027
imp 19028 89
all 19029
imp 19030 89
* 1 19027
+ 19032 5
= 51 19033
imp 19034 89
all 19035
imp 19036 89
imp 19037 89
imp 19031 19038
imp 19039 89
+ 6197 1
* 913 51
s 19042
= 19041 19043
imp 19044 89
all 19045
imp 19046 89
* 1 19043
+ 19048 6177
= 51 19049
imp 19050 89
all 19051
imp 19052 89
imp 19053 89
imp 19047 19054
imp 19055 89
imp 19040 19056
imp 894 19057
all 19058
all 19059
imp 19025 89
imp 19060 19061
imp 19062 89
imp 19063 89
imp 19025 19064
imp 19065 89
spec 19008 51 2385
= 4885 19012
spec 19014 0 2385
= 1 19012
= 19012 1
= 19012 198
refl 19012
law 19073
subst 19072 1976 51 3503 19074
subst 19071 359 3053 3102 19075
subst 19070 19012 3053 19076 19074
subst 4888 3053 19012 19077 4894
mp 19068 19069 19078
intro 19079
mp 19016 2385 19080
* 0 19012
+ 19082 51
= 51 19083
spec 19020 0 2385
= 1 19083
= 19083 1
+ 0 51
spec 3 51 2385
= 19083 3222
= 19082 1
* 0 3053
spec 49 3053 2385
= 19082 48
refl 19082
law 19095
subst 19094 19012 3053 19076 19096
subst 19091 19092 0 19093 19097
refl 19083
law 19099
subst 19090 19082 0 19098 19100
subst 19087 19088 51 19089 19101
subst 19086 19083 51 19102 19100
mp 19084 19085 19103
intro 19104
mp 19022 19081 19105
intro 19106
mp 19025 2385 19107
mp 19060 2385 13191
mp 19025 19109 19107
intro 19110
mp 19063 19108 19111
intro 19112
mp 19066 19067 19113
intro 19114
mp 19010 19011 19115
intro 19116
gen 19117
mp 945 18969 19118
intro 19119
imp 1964 89
all 19121
spec 311 1 2385
spec 310 359 19123
= 17 850
spec 3662 5 2385
= 1 6879
mp 6968 6980 2385
spec 6967 1 19128
mp 6870 19129 2385
subst 361 1 51 19130 5333
subst 6966 51 1 19131 6998
subst 6880 1953 17 6965 19132
subst 19127 850 17 19133 6998
mp 19125 19126 19134
intro 19135
mp 3664 2385 19136
intro 19137
gen 19138
mp 6872 6877 19139
intro 19140
dne 19141
mp 1943 2385 19142
intro 19143
gen 19144
mp 19122 19124 19145
intro 19146
dne 19147
intro 19148
mp 869 2385 19149
spec 862 1 2385
subst 840 864 5 4042 19151
mp 3557 2385 19152
intro 19153
gen 19154
mp 867 2385 19155
intro 19156
dne 19157
intro 19158
mp 870 19150 19159
intro 19160
gen 19161
mp 874 19120 19162
intro 19163
spec 856 1 2385
imp 861 855
imp 855 861
imp 19167 89
imp 19166 19168
spec 402 864 2385
mp 19166 2385 2385
intro 19171
intro 19172
mp 19169 19170 19173
intro 19174
dne 19175
mp 861 19176 2385
mp 855 19165 19177
intro 19178
gen 19179
mp 863 19164 19180
intro 19181
= 371 6879
imp 19183 89
spec 853 5 2385
spec 19184 1 19185
mp 851 19186 2385
mp 89 2385 19187
intro 19188
gen 19189
mp 853 2385 19190
intro 19191
dne 19192
intro 19193
gen 19194
mp 857 19182 19195
intro 19196
s 6879
+ 19198 1
= 19199 6879
imp 19200 89
all 19201
imp 19202 89
spec 186 850 2385
+ 6879 1
= 19205 6879
imp 19206 89
all 19207
imp 19208 89
s 7501
+ 19210 1
= 19211 7501
imp 19212 89
all 19213
imp 19214 89
+ 7501 1
= 19216 5
imp 19217 89
all 19218
imp 19219 89
= 19211 5
imp 19221 89
all 19222
imp 19223 89
imp 19220 19224
imp 19215 19225
+ 1843 51
s 19227
+ 19228 1
= 19229 17
imp 19230 89
all 19231
imp 19232 89
= 19229 5
imp 19234 89
all 19235
imp 19236 89
imp 113 19237
imp 19233 19238
all 19239
s 850
spec 130 19241 2385
spec 19240 850 19242
spec 19226 850 19243
+ 8299 1
= 19245 6879
imp 19246 89
all 19247
imp 19248 89
= 19199 8299
imp 19250 89
all 19251
imp 19252 89
= 19211 8336
imp 19254 89
all 19255
imp 19256 89
+ 8336 1
= 19258 5
imp 19259 89
all 19260
imp 19261 89
imp 19262 19224
imp 19257 19263
* 359 6
spec 19240 19265 19242
spec 19264 850 19266
= 19241 19265
= 19198 1
imp 19269 19224
spec 115 19241 2385
spec 19270 19265 19271
= 1 8299
= 8299 1
* 3053 3061
= 8339 1
+ 3061 3061
= 8342 1
= 8345 221
+ 17 221
= 19280 17244
spec 15081 51 15082
spec 19281 5 19282
refl 4347
law 19284
subst 19279 4346 4156 19283 19285
spec 17245 3061 17246
subst 19278 4347 4304 19286 19287
+ 6673 6673
= 8358 1
+ 3061 6673
= 8362 17243
= 8357 1
= 8366 1
= 8369 221
refl 6705
law 19296
subst 19295 876 5 6344 19297
+ 1 5989
= 8366 19299
refl 6702
law 19301
subst 19300 1976 51 3503 19302
subst 19294 6705 3061 19298 19303
spec 4224 5 4225
subst 19293 6702 3061 19304 19305
refl 19291
law 19307
subst 19292 6673 3061 19306 19308
+ 1 8357
= 8358 19310
refl 19289
law 19312
subst 19311 6673 3061 19306 19313
subst 19290 19291 19277 19309 19314
spec 3972 3061 3978
subst 19276 19289 19277 19315 19316
subst 19276 19277 4304 19288 19317
* 3053 6
= 8394 3953
refl 19319
law 19321
subst 19320 6 3061 17266 19322
* 1 173
= 8299 19324
refl 19265
law 19326
subst 19325 359 3053 3102 19327
subst 19274 19319 19275 19323 19328
subst 19274 19275 4304 19318 19329
subst 19273 19265 4304 19330 19327
+ 4156 51
+ 7504 51
= 19333 1
+ 51 4092
+ 51 7507
= 19336 221
= 7507 1
= 7523 25
refl 4100
law 19340
subst 19339 4099 3061 17251 19341
+ 7503 1
+ 17 25
= 19343 19344
spec 14758 5 14759
spec 19345 51 19346
subst 19338 4100 4346 19342 19347
subst 19338 4346 4156 19283 19348
refl 19335
law 19350
subst 19337 4092 4156 19349 19351
+ 7504 1
+ 51 19343
= 19353 19354
spec 3065 4055 3066
spec 19355 51 19356
subst 19334 19335 4304 19352 19357
s 4156
= 1 19333
+ 4156 0
s 19361
+ 7504 0
s 19363
= 19364 198
add0 4156
law 19366
refl 19362
law 19368
subst 19365 19361 4156 19367 19369
addS 4156 0
law 19371
subst 19334 19362 19359 19370 19372
refl 19332
law 19374
subst 19360 19332 19359 19373 19375
= 19198 198
= 6879 3222
= 2278 1
= 7565 1
= 7568 1
= 7571 25
refl 3960
law 19383
subst 19382 876 5 6344 19384
= 7568 19299
refl 3957
law 19387
subst 19386 876 5 6344 19388
subst 19381 3960 4055 19385 19389
spec 3972 5 3978
subst 19380 3957 4055 19390 19391
= 2278 5302
refl 849
law 19394
subst 19393 359 3053 3102 19395
subst 19379 3954 4055 19392 19396
subst 19378 849 4055 19397 6998
subst 6880 4092 4156 19349 19398
refl 19241
law 19400
subst 19377 850 4156 19399 19401
subst 19269 19359 19332 19376 19402
subst 19269 19332 4304 19358 19403
subst 19269 4304 19265 19331 19404
mp 19268 19272 19405
mp 19253 19267 19406
= 1953 6879
imp 19408 89
all 19409
imp 19410 89
= 19245 849
imp 19412 89
all 19413
imp 19414 89
= 19258 2278
imp 19416 89
all 19417
imp 19418 89
= 2279 5
imp 19420 89
all 19421
imp 19422 89
imp 19423 19262
imp 19419 19424
+ 7957 1
= 19426 17
imp 19427 89
all 19428
imp 19429 89
= 19426 5
imp 19431 89
all 19432
imp 19433 89
imp 113 19434
imp 19430 19435
all 19436
spec 130 19265 2385
spec 19437 371 19438
spec 19425 850 19439
= 19258 849
imp 19441 89
all 19442
imp 19443 89
imp 5015 19444
imp 2186 19445
= 2279 849
imp 19447 89
all 19448
imp 19449 89
imp 113 19450
imp 2186 19451
all 19452
= 2279 153
imp 19454 89
all 19455
imp 19456 89
imp 113 19457
imp 2650 19458
all 19459
all 19460
spec 162 359 2385
spec 19461 359 19462
spec 19453 6 19463
spec 19446 1 19464
spec 97 359 2385
mp 2186 19465 19466
mp 191 19467 6819
mp 19415 19440 19468
imp 3952 19423
spec 115 371 2385
spec 19470 850 19471
mp 851 19472 2385
mp 19411 19469 19473
mp 19249 19407 19474
mp 19203 19244 19475
spec 97 850 2385
mp 19209 19476 19477
mp 19203 19204 19478
mp 89 2385 19479
intro 19480
+ 7468 1
= 19482 2278
imp 19483 89
all 19484
imp 19485 89
spec 186 849 2385
= 2279 2278
imp 19488 89
all 19489
imp 19490 89
+ 3841 1
= 19492 2403
imp 19493 89
all 19494
imp 19495 89
= 2404 5
imp 19497 89
all 19498
imp 19499 89
= 19492 5
imp 19501 89
all 19502
imp 19503 89
imp 19500 19504
imp 19496 19505
+ 1844 1
= 19507 17
imp 19508 89
all 19509
imp 19510 89
= 19507 5
imp 19512 89
all 19513
imp 19514 89
imp 113 19515
imp 19511 19516
all 19517
spec 130 1699 2385
spec 19518 849 19519
spec 19506 849 19520
= 1953 2278
imp 19522 89
all 19523
imp 19524 89
= 19482 849
imp 19526 89
all 19527
imp 19528 89
= 19492 2278
imp 19530 89
all 19531
imp 19532 89
imp 19423 19504
imp 19533 19534
spec 19518 371 19519
spec 19535 849 19536
= 1699 371
= 7468 1
imp 19539 19504
spec 115 1699 2385
spec 19540 371 19541
subst 3951 371 850 2385 3983
subst 19127 850 4156 19399 6998
s 4055
= 1 7507
= 7548 198
add0 4055
law 19548
refl 7132
law 19550
subst 19547 7131 4055 19549 19551
addS 4055 0
law 19553
subst 19338 7132 19545 19552 19554
refl 4092
law 19556
subst 19546 4092 19545 19555 19557
= 7468 198
refl 1699
law 19560
subst 19559 849 4055 19397 19561
subst 19539 19545 4092 19558 19562
subst 19539 4092 4156 19349 19563
subst 19539 4156 850 19544 19564
subst 19539 850 371 19543 19565
mp 19538 19542 19566
mp 19529 19537 19567
spec 19453 1 19463
spec 19452 5 19569
mp 2186 19570 19466
mp 209 19571 2385
mp 19525 19568 19572
mp 19486 19521 19573
spec 97 849 2385
mp 19491 19574 19575
mp 19486 19487 19576
mp 89 2385 19577
intro 19578
mp 6816 19481 19579
intro 19580
dne 19581
intro 19582
gen 19583
gen 19584
mp 854 19197 19585
intro 19586
imp 6870 385
spec 387 5 2385
spec 19588 1 19589
mp 383 19590 2385
= 371 17
imp 19592 89
all 19593
imp 19594 89
imp 2257 19595
imp 19595 2257
imp 19597 89
imp 19596 19598
spec 402 5 2385
mp 19597 2385 2385
intro 19601
intro 19602
mp 19599 19600 19603
intro 19604
dne 19605
imp 196 19595
imp 19595 196
imp 19608 89
imp 19607 19609
= 371 117
imp 19611 89
all 19612
imp 19613 89
imp 196 19614
imp 19614 196
imp 19616 89
imp 19615 19617
imp 19618 89
imp 6870 19619
= 70 132
imp 19621 89
all 19622
imp 19623 89
imp 196 19624
imp 19624 196
imp 19626 89
imp 19625 19627
imp 19628 89
imp 824 19629
all 19630
spec 802 5 2385
spec 19631 359 19632
spec 19620 1 19633
mp 383 19634 2385
mp 19607 2385 2385
intro 19636
intro 19637
mp 19610 19635 19638
intro 19639
dne 19640
mp 196 19641 2385
mp 19595 19606 19642
mp 2257 2385 19643
intro 19644
mp 197 19591 19645
intro 19646
gen 19647
intro 19648
mp 843 2385 19649
imp 383 89
all 19651
spec 354 1 2385
spec 353 359 19653
= 0 51
= 221 51
imp 19656 89
all 19657
imp 19658 89
spec 2844 51 2845
spec 231 0 2385
mp 19659 19660 19661
imp 6870 384
spec 19663 1 2385
mp 383 19664 2385
imp 6870 196
all 19666
imp 2257 19667
imp 19667 2257
imp 19669 89
imp 19668 19670
spec 838 5 2385
mp 19668 2385 2385
intro 19673
intro 19674
mp 19671 19672 19675
intro 19676
dne 19677
mp 2257 19678 2385
spec 19666 1 19679
mp 383 19680 2385
subst 361 1 0 19681 5333
subst 2842 1 51 19665 19682
mp 19655 19662 19683
mp 89 2385 19684
intro 19685
gen 19686
mp 19652 19654 19687
intro 19688
dne 19689
intro 19690
intro 19691
mp 844 19650 19692
intro 19693
gen 19694
mp 848 19587 19695
intro 19696
+ 17 849
+ 0 371
= 19698 19699
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
+ 117 69
+ 0 70
= 19707 19708
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
imp 350 196
all 19716
imp 225 19717
imp 19715 19718
spec 830 1 2385
spec 829 0 19720
spec 19719 359 19721
imp 397 19706
spec 600 359 2385
spec 19723 1 19724
mp 397 19725 4836
mp 19706 19722 19726
= 3053 359
spec 364 51 2385
mp 19728 19729 4889
intro 19730
mp 366 19727 19731
intro 19732
mp 834 2385 19733
mp 399 2385 2385
intro 19735
intro 19736
mp 401 4829 19737
intro 19738
dne 19739
imp 19706 397
spec 446 359 2385
spec 19741 1 19742
+ 117 849
= 19744 19699
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
+ 132 849
+ 17 371
= 19752 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
all 19758
imp 19759 89
spec 19666 1 2385
mp 383 19761 2385
+ 117 371
= 19698 19763
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
all 19768
imp 19769 89
= 19744 19753
imp 19771 89
all 19772
imp 19773 89
imp 19774 89
all 19775
imp 19776 89
imp 19777 19770
all 19778
spec 470 359 2385
spec 19779 1 19780
spec 19778 5 19781
+ 132 371
= 19698 19783
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
all 19788
imp 19789 89
imp 6870 19790
+ 477 315
= 432 19792
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
imp 824 19799
all 19800
spec 554 5 2385
spec 19801 359 19802
spec 19791 1 19803
mp 383 19804 2385
mp 19770 19782 19805
subst 19760 1 0 19762 19806
mp 19751 2385 19807
intro 19808
gen 19809
mp 19652 19654 19810
intro 19811
dne 19812
mp 19706 19743 19813
mp 397 19740 19814
intro 19815
mp 835 19734 19816
intro 19817
gen 19818
mp 839 19697 19819
intro 19820
imp 280 109
imp 13124 19822
imp 657 19823
all 19824
spec 647 5 2385
spec 19825 1 19826
spec 645 17 19827
+ 477 153
= 19829 544
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
all 19834
imp 19835 89
+ 734 450
= 449 19837
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
all 19842
imp 19843 89
+ 734 448
= 19845 451
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 19852 458
imp 19844 19853
= 9115 3580
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
= 9115 1796
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
all 19866
imp 19867 89
imp 1803 19868
imp 19861 19869
all 19870
all 19871
spec 669 5 2385
spec 19872 1 19873
spec 667 117 19874
spec 19854 17 19875
imp 270 2270
= 316 477
imp 19878 89
all 19879
imp 19880 89
imp 19881 89
imp 255 19882
imp 19883 89
imp 276 19884
imp 19885 89
imp 19877 19886
imp 19887 89
= 459 19837
imp 19889 89
all 19890
imp 19891 89
imp 19892 89
all 19893
imp 19894 89
imp 19888 19895
imp 271 2394
= 339 734
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 338 19902
imp 19903 89
imp 303 19904
imp 19905 89
imp 19897 19906
imp 19907 89
+ 1165 315
= 432 19909
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 19908 19916
all 19917
spec 554 117 2385
spec 19918 5 19919
spec 19896 1 19920
mp 824 19921 2385
mp 19799 19876 19922
mp 19836 19923 2385
mp 551 19828 19924
mp 821 2385 2385
intro 19926
intro 19927
mp 823 2385 19928
intro 19929
dne 19930
imp 2933 225
imp 14381 19932
spec 2941 173 2942
spec 19933 5 19934
spec 2949 17 2950
mp 2851 19936 2856
mp 14377 19935 19937
mp 5146 19938 2385
mp 303 19931 19939
mp 819 19940 5593
intro 19941
dne 19942
mp 338 19925 19943
mp 5146 19944 2385
intro 19945
gen 19946
intro 19947
intro 19948
gen 19949
gen 19950
gen 19951
mp 831 19821 19952
intro 19953
+ 132 153
= 19955 433
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
all 19960
imp 19961 89
= 459 2658
imp 19963 89
all 19964
imp 19965 89
imp 19966 89
all 19967
imp 19968 89
imp 19969 421
spec 446 5 2385
spec 19970 17 19971
= 2740 451
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
all 19977
imp 19978 89
= 1872 581
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
all 19984
imp 19985 89
imp 657 19986
all 19987
spec 470 5 2385
spec 19988 1 19989
spec 468 17 19990
+ 477 450
= 459 19992
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 327 19999
imp 271 2270
= 339 477
imp 20002 89
all 20003
imp 20004 89
imp 20005 89
imp 338 20006
imp 20007 89
imp 303 20008
imp 20009 89
imp 20001 20010
imp 20011 89
+ 734 315
= 432 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20012 20020
all 20021
spec 554 17 2385
spec 20022 5 20023
spec 20000 1 20024
mp 350 20025 2385
mp 551 19991 20026
subst 19979 1 0 2385 20027
mp 19962 19972 20028
intro 20029
mp 795 2385 20030
imp 270 196
= 316 0
imp 20033 89
all 20034
imp 20035 89
imp 20036 89
imp 255 20037
imp 20038 89
imp 276 20039
imp 20040 89
imp 20032 20041
imp 20042 89
imp 20043 89
all 20044
imp 787 89
all 20046
imp 20047 89
spec 354 0 2385
spec 20048 5 20049
= 117 0
imp 20051 196
+ 450 5
= 20053 0
imp 20054 89
all 20055
imp 20056 89
imp 20057 89
imp 280 20058
imp 20059 89
imp 1023 20060
imp 20061 89
imp 20052 20062
imp 20063 89
imp 20064 196
spec 789 17 2385
spec 20065 1 20066
mp 20043 20067 2385
imp 2747 109
imp 109 2747
imp 20070 89
imp 20069 20071
= 17 132
imp 20051 20073
+ 450 117
= 20075 477
imp 20076 89
all 20077
imp 20078 89
imp 20079 89
imp 2893 20080
imp 20081 89
imp 1023 20082
imp 20083 89
imp 20074 20084
imp 20085 89
imp 2794 519
imp 519 2794
imp 20088 89
imp 20087 20089
imp 20090 89
imp 20064 20091
imp 20086 20092
imp 698 13449
= 709 734
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 708 20099
imp 20100 89
imp 704 20101
imp 20102 89
imp 20094 20103
imp 20104 89
imp 698 196
= 722 0
imp 20107 89
all 20108
imp 20109 89
imp 20110 89
imp 512 20111
imp 20112 89
imp 704 20113
imp 20114 89
imp 20106 20115
imp 20116 89
+ 1165 735
= 20118 2585
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
all 20123
imp 20124 89
imp 20125 109
imp 109 20125
imp 20127 89
imp 20126 20128
imp 20129 89
imp 20117 20130
imp 20105 20131
all 20132
= 477 0
= 5 734
imp 20134 20135
+ 737 17
= 20137 1165
imp 20138 89
all 20139
imp 20140 89
imp 20141 89
imp 1303 20142
imp 20143 89
imp 7078 20144
imp 20145 89
imp 20136 20146
imp 20147 89
imp 20134 333
+ 737 5
= 20150 117
imp 20151 89
all 20152
imp 20153 89
imp 20154 89
imp 2921 20155
imp 20156 89
imp 7078 20157
imp 20158 89
imp 20149 20159
imp 20160 89
+ 1310 2470
+ 132 2472
= 20162 20163
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20170 109
imp 109 20170
imp 20172 89
imp 20171 20173
imp 20174 89
imp 20161 20175
imp 20148 20176
all 20177
all 20178
= 734 0
imp 20180 699
+ 2472 17
= 20182 132
imp 20183 89
all 20184
imp 20185 89
imp 20186 89
imp 1526 20187
imp 20188 89
imp 16421 20189
imp 20190 89
imp 20181 20191
imp 20192 89
imp 20180 333
= 7 1165
imp 20195 89
all 20196
imp 20197 89
+ 2472 5
= 20199 117
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
imp 20198 20204
imp 20205 89
imp 16421 20206
imp 20207 89
imp 20194 20208
imp 20209 89
= 9028 3688
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 109
imp 109 20217
imp 20219 89
imp 20218 20220
imp 20221 89
imp 20210 20222
imp 20193 20223
all 20224
all 20225
all 20226
spec 756 17 2385
spec 20227 117 20228
spec 20179 0 20229
spec 20133 5 20230
spec 20093 1 20231
mp 770 20232 2385
mp 20043 20233 2385
mp 20069 2385 2385
intro 20235
intro 20236
mp 20072 20234 20237
intro 20238
dne 20239
= 315 132
imp 20241 89
all 20242
imp 20243 89
= 450 5
imp 20245 89
all 20246
imp 20247 89
= 1872 2576
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20248 20255
spec 600 17 2385
spec 20256 117 20257
mp 20244 20258 2385
mp 2747 20240 20259
subst 519 1 0 20068 20260
mp 271 2385 20261
intro 20262
gen 20263
mp 20045 20050 20264
intro 20265
dne 20266
intro 20267
mp 796 20031 20268
intro 20269
intro 20270
gen 20271
gen 20272
gen 20273
mp 803 19954 20274
intro 20275
= 0 0
imp 271 20277
+ 70 0
= 20279 0
imp 20280 89
all 20281
imp 20282 89
imp 20283 89
imp 303 20284
imp 20285 89
imp 303 20286
imp 20287 89
imp 20278 20288
imp 20289 89
= 759 0
imp 20291 89
all 20292
imp 20293 89
imp 20294 89
imp 642 20295
imp 20296 89
imp 276 20297
imp 20298 89
imp 272 20299
imp 20300 89
imp 20043 109
imp 20301 20302
imp 20051 271
+ 450 17
= 20305 0
imp 20306 89
all 20307
imp 20308 89
imp 20309 89
imp 13124 20310
imp 20311 89
imp 1023 20312
imp 20313 89
imp 20304 20314
imp 20315 89
imp 20064 109
imp 20316 20317
all 20318
all 20303
all 20320
spec 775 0 2385
spec 20321 5 20322
spec 20319 1 20323
spec 20303 0 20324
mp 787 20325 2385
intro 2882
mp 20278 2385 20327
mp 303 2385 2385
* 5 0
+ 20330 0
= 20331 0
spec 20281 0 2385
+ 4753 0
= 20334 1
= 20334 3112
mul0 5
law 20337
refl 20331
law 20339
subst 20336 20330 0 20338 20340
subst 20335 6832 0 6834 20341
mp 20332 20333 20342
intro 20343
mp 20283 20329 20344
intro 20345
intro 20346
mp 20287 20328 20347
intro 20348
mp 20290 20326 20349
intro 20350
gen 20351
gen 20352
mp 790 20276 20353
intro 20354
imp 2893 761
imp 20356 89
= 20305 477
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 13124 20362
imp 20363 89
imp 502 20359
imp 20365 89
imp 10657 89
imp 109 20367
+ 448 117
= 20369 477
imp 20370 89
imp 2904 20371
imp 20372 89
= 3926 734
imp 20374 89
all 20375
imp 20376 89
+ 5444 132
= 20378 734
imp 20379 89
imp 20377 20380
imp 20381 89
+ 568 1
= 20383 734
imp 20384 89
imp 2921 20385
imp 20386 89
imp 3559 89
imp 37 20388
imp 20389 89
imp 20387 20390
imp 20382 20391
= 5054 1165
imp 20393 89
all 20394
imp 20395 89
+ 9136 477
= 20397 1165
imp 20398 89
imp 20396 20399
imp 20400 89
+ 735 1
= 20402 1165
imp 20403 89
imp 20198 20404
imp 20405 89
imp 18659 89
imp 518 20407
imp 20408 89
imp 20406 20409
imp 20401 20410
all 20411
+ 10029 17
= 20413 1310
imp 20414 89
imp 11024 20415
imp 20416 89
= 7 1310
imp 20418 89
all 20419
imp 20420 89
+ 2470 1
= 20422 1310
imp 20423 89
imp 20421 20424
imp 20425 89
= 132 5
imp 20427 520
imp 20428 89
imp 20426 20429
imp 20417 20430
all 20431
all 20432
* 1310 117
+ 20434 17
= 20435 1343
imp 20436 89
imp 11840 20437
imp 20438 89
= 7 1343
imp 20440 89
all 20441
imp 20442 89
+ 2527 1
= 20444 1343
imp 20445 89
imp 20443 20446
imp 20447 89
imp 20448 522
imp 20439 20449
all 20450
all 20451
all 20452
= 504 2678
imp 20454 89
imp 502 20455
imp 20456 89
= 513 2678
imp 20458 89
imp 512 20459
imp 20460 89
imp 20461 522
imp 20457 20462
all 20463
all 20464
all 20465
all 20466
spec 529 477 2385
spec 20467 132 20468
spec 20453 5 20469
spec 20433 117 20470
spec 20412 1 20471
spec 20392 17 20472
mp 20373 20473 2385
mp 20366 20474 2385
mp 10657 2385 2385
intro 20476
intro 20477
mp 20368 20475 20478
intro 20479
dne 20480
intro 20481
mp 502 2385 2385
mp 20358 20483 2385
intro 20484
mp 20366 20482 20485
mp 10657 2385 20486
intro 20487
gen 20488
mp 20360 2385 20489
intro 20490
dne 20491
intro 20492
mp 20361 2385 2385
intro 20494
intro 20495
mp 20363 2385 20496
intro 20497
dne 20498
mp 20361 20493 20499
intro 20500
mp 13124 2385 2385
intro 20502
intro 20503
mp 20363 2385 20504
intro 20505
dne 20506
mp 13124 20501 20507
intro 20508
= 5 132
imp 20051 20510
imp 1023 20364
imp 20512 89
imp 20511 20513
mp 20512 2385 2385
intro 20515
intro 20516
mp 20514 2385 20517
intro 20518
dne 20519
= 0 117
imp 20521 89
= 2 132
imp 20523 89
all 20524
imp 20525 89
spec 2853 117 2854
spec 102 117 2385
mp 20526 20527 20528
subst 196 0 117 2385 2882
mp 20051 2385 20530
intro 20531
mp 20522 20529 20532
mp 1023 20520 20533
mp 20364 20509 20534
intro 20535
mp 2893 2385 2385
mp 760 20537 2385
intro 20538
mp 20357 20536 20539
mp 37 2385 20540
intro 20541
gen 20542
mp 762 2385 20543
intro 20544
dne 20545
intro 20546
mp 763 2385 2385
intro 20548
intro 20549
mp 765 2385 20550
intro 20551
dne 20552
mp 763 20547 20553
intro 20554
mp 642 2385 2385
intro 20556
intro 20557
mp 765 2385 20558
intro 20559
dne 20560
mp 642 20555 20561
intro 20562
mp 767 2385 2385
intro 20564
intro 20565
mp 769 2385 20566
intro 20567
dne 20568
mp 270 2385 2883
intro 20570
mp 2847 2857 20571
mp 276 20569 20572
mp 766 20563 20573
mp 109 2385 20574
intro 20575
mp 314 2385 2385
intro 20577
intro 20578
mp 326 2385 20579
intro 20580
dne 20581
mp 270 20582 2385
subst 361 1 117 20583 5333
mp 758 2385 2385
intro 20585
intro 20586
mp 769 2385 20587
intro 20588
dne 20589
mp 270 20590 2385
subst 519 117 1 20584 20591
mp 109 2385 20592
intro 20593
mp 5295 20576 20594
intro 20595
dne 20596
intro 20597
intro 20598
gen 20599
gen 20600
gen 20601
gen 20602
mp 776 20355 20603
intro 20604
imp 698 89
= 498 734
imp 20607 89
all 20608
imp 20609 89
imp 2921 519
imp 20610 20611
imp 7221 20612
imp 20198 109
imp 1526 20614
imp 3625 20615
all 20616
spec 647 132 2385
spec 20617 5 20618
spec 20613 1 20619
= 7214 2595
imp 20621 89
all 20622
imp 20623 89
imp 20624 89
all 20625
imp 20626 89
imp 3604 7221
imp 20627 20628
= 9028 3618
imp 20630 89
all 20631
imp 20632 89
imp 20633 89
all 20634
imp 20635 89
imp 3625 20636
imp 9035 20637
all 20638
spec 8964 5 8965
spec 20639 117 20640
spec 20629 1 20641
imp 20134 2270
= 20150 477
imp 20644 89
all 20645
imp 20646 89
imp 20647 89
imp 2921 20648
imp 20649 89
imp 7078 20650
imp 20651 89
imp 20643 20652
imp 20653 89
imp 20654 3682
spec 19918 132 19919
spec 20655 5 20656
mp 720 20657 2385
mp 7020 20642 20658
+ 477 2470
= 20660 2910
imp 20661 89
all 20662
imp 20663 89
imp 20664 89
all 20665
imp 20666 89
imp 20667 3604
imp 8976 20668
= 8987 3618
imp 20670 89
all 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 3625 20676
imp 8994 20677
all 20678
spec 8964 117 8965
spec 20679 17 20680
spec 20669 1 20681
mp 745 20682 2385
= 2416 738
imp 20684 89
all 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
= 2528 3609
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
all 20695
imp 20696 89
imp 3625 20697
all 20698
spec 470 132 2385
spec 20699 1 20700
spec 3656 17 20701
imp 20134 313
= 20150 132
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 2921 20708
imp 20709 89
imp 7078 20710
imp 20711 89
imp 20703 20712
imp 20713 89
= 2471 8969
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
all 20719
imp 20720 89
imp 20714 20721
spec 20022 132 20023
spec 20722 1 20723
mp 733 20724 2385
mp 20690 20702 20725
mp 19868 20683 20726
mp 2900 20659 20727
mp 1803 20620 20728
mp 717 2385 2385
intro 20730
intro 20731
mp 719 2385 20732
intro 20733
dne 20734
= 0 132
imp 20736 89
= 2 477
imp 20738 89
all 20739
imp 20740 89
spec 2853 132 2854
spec 102 132 2385
mp 20741 20742 20743
subst 196 0 132 2385 2882
mp 698 2385 20745
intro 20746
mp 20737 20744 20747
mp 704 20735 20748
mp 708 2385 2385
intro 20750
intro 20751
mp 715 20749 20752
intro 20753
dne 20754
mp 708 20729 20755
mp 730 2385 2385
intro 20757
intro 20758
mp 732 2385 20759
intro 20760
dne 20761
mp 704 20762 20748
mp 512 2385 2385
intro 20764
intro 20765
mp 728 20763 20766
intro 20767
dne 20768
mp 512 20756 20769
mp 109 2385 20770
intro 20771
mp 721 2385 2385
intro 20773
intro 20774
mp 732 2385 20775
intro 20776
dne 20777
mp 698 20778 2385
subst 361 1 17 20779 5333
+ 477 681
+ 132 48
= 20781 20782
imp 20783 89
all 20784
imp 20785 89
imp 20786 89
all 20787
imp 20788 89
imp 20789 10657
imp 10657 20789
imp 20791 89
imp 20790 20792
+ 734 681
= 20794 683
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 20801 3559
imp 3559 20801
imp 20803 89
imp 20802 20804
imp 20805 89
spec 696 117 2385
spec 20806 17 20807
mp 20790 2385 2385
intro 20809
intro 20810
mp 20793 20808 20811
intro 20812
dne 20813
+ 734 69
+ 477 70
= 20815 20816
imp 20817 89
all 20818
imp 20819 89
imp 20820 89
all 20821
imp 20822 89
subst 20823 132 0 2385 2385
mp 20789 20814 20824
subst 3559 17 1 20780 20825
mp 700 2385 2385
intro 20827
intro 20828
mp 719 2385 20829
intro 20830
dne 20831
mp 698 20832 2385
subst 519 117 1 20826 20833
mp 109 2385 20834
intro 20835
mp 20606 20772 20836
intro 20837
dne 20838
intro 20839
mp 746 2385 20840
= 1795 738
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
= 2615 20163
imp 20849 89
all 20850
imp 20851 89
imp 20852 89
all 20853
imp 20854 89
imp 7221 3604
imp 20855 20856
spec 20679 5 20680
spec 20857 17 20858
= 2471 20163
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
all 20864
imp 20865 89
imp 7221 20866
spec 20699 5 20700
spec 20867 117 20868
mp 7020 20869 20658
mp 3587 20859 20870
subst 333 5 1 2385 4041
subst 20721 1 5 20872 20725
mp 20848 20871 20873
intro 20874
mp 747 20841 20875
intro 20876
intro 20877
intro 20878
gen 20879
gen 20880
gen 20881
gen 20882
gen 20883
mp 757 20605 20884
intro 20885
* 0 17
+ 132 20887
= 20888 1
= 682 1
= 682 118
refl 683
law 20892
subst 20891 48 0 5851 20893
subst 20890 8399 17 8403 20894
subst 20889 683 17 20895 2385
= 1 20888
= 20888 133
spec 49 5 2385
refl 682
law 20900
subst 20898 681 0 20899 20901
subst 20889 6365 117 6371 20902
subst 20897 682 117 20903 20901
subst 3559 682 17 20896 20904
mp 10657 2385 20905
intro 20906
gen 20907
mp 686 2385 20908
intro 20909
dne 20910
mp 37 2385 20911
intro 20912
gen 20913
mp 689 2385 20914
intro 20915
dne 20916
intro 20917
mp 691 2385 20918
+ 132 681
= 20920 683
imp 20921 89
all 20922
imp 20923 89
imp 20924 89
all 20925
imp 20926 89
+ 17 681
= 20928 683
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
all 20933
imp 20934 89
spec 679 0 2385
spec 20935 5 20936
subst 20927 5 1 2385 20937
intro 20938
mp 692 20919 20939
intro 20940
gen 20941
gen 20942
mp 697 20886 20943
intro 20944
+ 5 4753
+ 5 70
= 20946 20947
imp 20948 89
all 20949
imp 20950 89
spec 676 0 2385
+ 1 20330
= 20953 20953
spec 20949 0 2385
refl 20953
law 20956
mp 20954 20955 20957
intro 20958
mp 20951 20952 20959
intro 20960
gen 20961
gen 20962
mp 680 20945 20963
intro 20964
= 20660 20163
imp 20966 89
all 20967
imp 20968 89
imp 20969 89
all 20970
+ 477 2529
= 8987 20972
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
+ 1310 3901
+ 734 3903
= 20980 20981
imp 20982 89
all 20983
imp 20984 89
imp 20985 89
all 20986
imp 20987 89
* 1310 138
+ 1165 20989
= 20990 20972
imp 20991 89
all 20992
imp 20993 89
spec 20986 140 2385
* 1165 140
+ 734 20996
* 1165 25
+ 132 20998
= 20997 20999
spec 20992 25 2385
= 20990 1
+ 734 10289
+ 21003 2470
* 1310 132
+ 1165 21005
* 1310 17
+ 21006 21007
= 21008 1
+ 477 8995
+ 21010 2470
+ 734 20434
+ 21012 21007
= 21013 1
+ 20660 8995
+ 734 21007
+ 21016 20434
= 21017 1
+ 20163 8995
+ 9028 20434
= 21020 1
+ 9501 132
+ 9899 21022
* 1310 140
+ 477 21024
= 1 21025
= 21025 1
+ 9899 9501
+ 132 21028
* 117 1310
+ 1527 21030
+ 477 21031
= 21032 1
+ 132 9501
+ 9899 21034
+ 477 21030
+ 1527 21036
+ 1527 1
= 21037 21038
spec 9310 9501 9311
refl 21035
law 21041
subst 21039 21034 21022 21040 21042
+ 477 21038
+ 1527 5439
= 21044 21045
spec 10082 9899 10083
spec 21046 9501 21047
subst 21033 21035 21023 21043 21048
= 21025 5439
= 21024 1
* 1165 42
* 1310 629
= 21053 1
+ 2472 8995
+ 2527 20434
= 21056 1
+ 9899 8995
+ 1527 20434
= 21059 21038
= 2529 11822
spec 66 1165 2385
spec 21061 17 21062
refl 21058
law 21064
subst 21060 8995 9501 21063 21065
+ 1 20434
= 21056 21067
spec 21061 1 21062
refl 21055
law 21070
subst 21068 2472 9899 21069 21071
subst 21057 21058 21028 21066 21072
* 1310 8
+ 2527 2529
= 21074 21075
* 1343 8
+ 3901 3903
= 21077 21078
all 21079
spec 74 1165 2385
spec 21080 1 21081
spec 21076 17 21082
subst 21054 21055 21028 21073 21083
= 21024 2529
spec 7527 1 7528
refl 20998
law 21087
subst 21085 25 42 21086 21088
subst 21051 21052 21028 21084 21089
refl 20999
law 21091
subst 21050 20998 21028 21090 21092
subst 21027 21029 21023 21049 21093
subst 21026 20999 21023 21094 21092
+ 9899 132
+ 21096 9501
+ 1527 477
+ 21098 21030
= 21099 1
+ 21098 1
= 21101 21045
* 17 1343
+ 21103 5
+ 21104 1
+ 21103 8
= 21105 21106
all 21107
spec 23 9899 2385
spec 21108 132 21109
spec 21102 9501 21110
subst 21100 21035 21023 21043 21111
+ 21096 8995
+ 21098 20434
= 21114 21101
refl 21113
law 21116
subst 21115 8995 9501 21063 21117
= 21020 21067
= 9028 1
+ 132 9899
spec 9310 9899 9311
= 9028 5439
refl 20163
law 21124
subst 21123 2472 9899 21069 21125
subst 21120 21121 21096 21122 21126
refl 21019
law 21128
subst 21119 20163 21096 21127 21129
subst 21021 21113 21097 21118 21130
subst 21021 21097 21023 21112 21131
subst 21021 21023 20999 21095 21132
= 21017 21067
refl 21015
law 21135
subst 21134 20660 20163 2385 21136
subst 21018 21019 20999 21133 21137
+ 9501 477
+ 1374 21139
= 1 21017
+ 1374 477
+ 21142 9501
* 17 1310
+ 21144 734
+ 21145 21030
= 21146 1
+ 477 9501
+ 1374 21148
+ 734 21030
+ 21144 21150
+ 21144 1
= 21151 21152
spec 14951 9501 14952
refl 21149
law 21155
subst 21153 21148 21139 21154 21156
+ 21145 1
+ 21144 5549
= 21158 21159
+ 10222 5
+ 21161 1
+ 10222 8
= 21162 21163
all 21164
spec 23 1374 2385
spec 21165 477 21166
spec 21160 9501 21167
subst 21147 21149 21140 21157 21168
+ 21142 8995
+ 21145 20434
= 21171 21158
refl 21170
law 21173
subst 21172 8995 9501 21063 21174
= 21016 1
+ 477 1374
spec 14951 1374 14952
= 21016 5549
spec 21061 5 21062
refl 20660
law 21181
subst 21179 2470 1374 21180 21182
subst 21176 21177 21142 21178 21183
subst 21134 20660 21142 21184 21136
subst 21018 21170 21143 21175 21185
subst 21018 21143 21140 21169 21186
subst 21141 21015 21140 21187 21136
+ 21139 1374
+ 21030 734
+ 21190 21144
= 21191 1
+ 9501 21142
+ 21030 21152
+ 21030 1
+ 21144 21195
= 21194 21196
* 132 1343
+ 21198 8
+ 21198 1
+ 5 21200
= 21199 21201
all 21202
spec 34 9501 2385
spec 21203 1374 21204
spec 21197 477 21205
+ 9501 21177
+ 734 21144
+ 21030 21208
= 21209 21195
refl 21207
law 21211
subst 21210 21177 21142 21178 21212
+ 21190 1
+ 21030 5549
= 21214 21215
+ 21198 5
+ 21217 1
= 21218 21199
all 21219
spec 23 9501 2385
spec 21220 477 21221
spec 21216 1374 21222
subst 21192 21207 21193 21213 21223
subst 21192 21193 21140 21206 21224
+ 21139 2470
+ 21190 21007
= 21227 21214
refl 21226
law 21229
subst 21228 2470 1374 21180 21230
+ 1 21007
= 21013 21232
= 21012 1
= 21012 5549
refl 21010
law 21236
subst 21235 8995 9501 21063 21237
subst 21234 21148 21139 21154 21238
refl 21011
law 21240
subst 21233 21010 21139 21239 21241
subst 21014 21226 21189 21231 21242
subst 21014 21189 21140 21225 21243
subst 21014 21140 21015 21188 21244
subst 21014 21015 20999 21138 21245
= 21008 21232
refl 21004
law 21248
subst 21247 21003 21010 2385 21249
subst 21009 21011 20999 21246 21250
+ 9553 734
+ 1374 21252
= 1 21008
+ 21252 1374
* 132 1310
+ 21256 1165
+ 21257 21144
= 21258 1
+ 1374 734
+ 9553 21260
+ 21256 21152
+ 21256 1
+ 21144 21263
= 21262 21264
* 477 1343
+ 21266 8
+ 21266 1
+ 5 21268
= 21267 21269
all 21270
spec 34 9553 2385
spec 21271 1374 21272
spec 21265 734 21273
+ 734 1374
+ 9553 21275
+ 1165 21144
+ 21256 21277
= 21278 21263
+ 1 1165
= 11016 21280
spec 15 734 2385
spec 21281 1374 21282
refl 21276
law 21284
subst 21279 21275 21260 21283 21285
+ 21257 1
+ 21256 11016
= 21287 21288
+ 21266 5
+ 21290 1
= 21291 21267
all 21292
spec 23 9553 2385
spec 21293 734 21294
spec 21289 1374 21295
subst 21259 21276 21261 21286 21296
subst 21259 21261 21253 21274 21297
+ 21252 2470
+ 21257 21007
= 21300 21287
refl 21299
law 21302
subst 21301 2470 1374 21180 21303
= 21006 1
+ 734 9553
spec 21281 9553 21282
= 21006 11016
spec 21061 117 21062
refl 21003
law 21310
subst 21308 10289 9553 21309 21311
subst 21305 21306 21252 21307 21312
subst 21247 21003 21252 21313 21249
subst 21009 21299 21255 21304 21314
subst 21009 21255 21253 21298 21315
subst 21254 21004 21253 21316 21249
+ 1374 9553
+ 734 21318
+ 21144 21256
+ 1165 21320
= 21321 1
+ 1374 21306
+ 1165 21256
+ 21144 21324
= 21325 21152
refl 21323
law 21327
subst 21326 21306 21252 21307 21328
+ 1165 21152
+ 21144 11016
= 21330 21331
+ 1310 8
+ 5 11025
= 21333 21334
all 21335
spec 34 734 2385
spec 21336 1374 21337
spec 21332 9553 21338
subst 21322 21323 21253 21329 21339
= 20990 11016
= 20989 1
* 1165 629
* 1310 567
= 21344 1
+ 2470 10289
+ 21007 21005
= 21347 1
+ 1374 10289
+ 21144 21005
= 21350 21152
refl 21349
law 21352
subst 21351 10289 9553 21309 21353
+ 1 21005
= 21347 21355
refl 21346
law 21357
subst 21356 2470 1374 21180 21358
subst 21348 21349 21318 21354 21359
* 1310 25
+ 21007 2529
= 21361 21362
spec 21080 5 21081
spec 21363 117 21364
subst 21345 21346 21318 21360 21365
= 20989 2529
spec 6359 5 6360
refl 20996
law 21369
subst 21367 140 629 21368 21370
subst 21342 21343 21318 21366 21371
refl 20997
law 21373
subst 21341 20996 21318 21372 21374
subst 21002 21319 21253 21340 21375
subst 21002 21253 21004 21317 21376
subst 21002 21004 20999 21251 21377
mp 21000 21001 21378
intro 21379
mp 20994 20995 21380
intro 21381
mp 20988 2385 21382
intro 21383
gen 21384
mp 20968 2385 21385
intro 21386
dne 21387
mp 20979 2385 21388
intro 21389
gen 21390
mp 20971 2385 21391
intro 21392
dne 21393
mp 20855 2385 21394
intro 21395
gen 21396
mp 584 2385 21397
intro 21398
dne 21399
mp 3587 2385 21400
intro 21401
gen 21402
mp 587 2385 21403
intro 21404
dne 21405
intro 21406
intro 21407
gen 21408
gen 21409
gen 21410
gen 21411
mp 670 20965 21412
intro 21413
+ 5 132
= 498 21415
imp 21416 89
all 21417
imp 21418 89
imp 21419 126
imp 664 21420
+ 5 477
= 174 21422
imp 21423 89
all 21424
imp 21425 89
imp 21426 113
imp 1803 21427
all 21428
spec 637 17 2385
spec 21429 5 21430
spec 21421 1 21431
mp 458 21432 2385
= 118 629
imp 21434 89
all 21435
imp 21436 89
imp 1256 5015
imp 2893 21438
spec 5236 17 5237
spec 21439 42 21440
mp 642 21441 2385
spec 21435 1 2385
mp 14192 21443 21086
intro 21444
mp 21437 21442 21445
mp 633 21433 21446
mp 113 14002 21447
= 7 570
imp 21449 89
all 21450
imp 21451 89
= 174 21415
imp 21453 89
all 21454
imp 21455 89
imp 21456 113
imp 657 21457
spec 21429 1 21430
spec 21458 5 21459
imp 664 1932
all 3648
spec 470 17 2385
spec 21462 5 21463
spec 21461 1 21464
mp 458 21465 2385
mp 467 21460 21466
= 118 570
imp 21468 89
all 21469
imp 21470 89
spec 17224 14807 17225
mp 255 21472 2385
= 18 14807
spec 21469 5 2385
spec 7527 5 7528
mp 21474 21475 21476
intro 21477
mp 21471 21473 21478
mp 21452 21467 21479
mp 209 21448 21480
intro 21481
intro 21482
intro 21483
gen 21484
gen 21485
gen 21486
mp 648 21414 21487
intro 21488
+ 629 1
= 21490 17
imp 21491 89
all 21492
imp 21493 89
= 498 567
imp 21495 89
all 21496
imp 21497 89
+ 567 1
= 21499 5
imp 21500 89
all 21501
imp 21502 89
imp 21503 5015
imp 21498 21504
spec 5236 42 5237
spec 21505 5 21506
mp 633 21507 2385
imp 191 21503
imp 657 21509
+ 12938 1
= 21511 5
imp 21512 89
all 21513
imp 21514 89
imp 191 21515
imp 1803 21516
all 21517
spec 627 17 2385
spec 21518 1 21519
spec 21510 5 21520
mp 467 21521 21466
mp 205 5914 2385
mp 338 21522 21523
mp 21494 21508 21524
mp 5918 5919 21525
intro 21526
dne 21527
intro 21528
intro 21529
gen 21530
gen 21531
gen 21532
mp 638 21489 21533
intro 21534
= 118 233
imp 21536 89
all 21537
imp 21538 89
imp 5015 126
imp 21539 21540
spec 14328 6 14329
spec 21541 1 21542
mp 6616 21543 6630
mp 191 21544 2385
+ 117 132
+ 21546 1
= 21547 17
imp 21548 89
all 21549
imp 21550 89
= 164 17
imp 21552 89
all 21553
imp 21554 89
= 21547 140
imp 21556 89
all 21557
imp 21558 89
+ 132 477
+ 21560 1
= 21561 138
imp 21562 89
all 21563
imp 21564 89
= 139 5
imp 21566 89
all 21567
imp 21568 89
= 21561 5
imp 21570 89
all 21571
imp 21572 89
imp 21569 21573
imp 21565 21574
+ 477 734
+ 21576 1
= 21577 17
imp 21578 89
all 21579
imp 21580 89
= 21577 5
imp 21582 89
all 21583
imp 21584 89
imp 113 21585
imp 21581 21586
all 21587
spec 130 570 2385
spec 21588 25 21589
spec 21575 5 21590
= 21561 7536
imp 21592 89
all 21593
imp 21594 89
imp 12666 21595
imp 5531 21596
= 12614 1130
imp 21598 89
all 21599
imp 21600 89
imp 113 21601
imp 5541 21602
all 21603
+ 14649 1
= 21605 140
imp 21606 89
all 21607
imp 21608 89
imp 113 21609
imp 5553 21610
all 21611
all 21612
spec 149 17 2385
spec 21613 17 21614
spec 21604 117 21615
spec 21597 1 21616
mp 5527 21617 5568
= 571 5
imp 21619 89
all 21620
imp 21621 89
imp 197 12666
imp 21622 21623
spec 565 117 2385
spec 21624 1 21625
+ 138 571
= 580 21627
imp 21628 89
all 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
imp 21634 20248
imp 20248 21634
imp 21636 89
imp 21635 21637
+ 12613 737
= 736 21639
imp 21640 89
all 21641
imp 21642 89
imp 21643 89
all 21644
imp 21645 89
imp 21646 21622
imp 21622 21646
imp 21648 89
imp 21647 21649
imp 21650 89
+ 602 2472
= 2909 21652
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
= 737 5
imp 21660 89
all 21661
imp 21662 89
imp 21659 21663
imp 21663 21659
imp 21665 89
imp 21664 21666
imp 21667 89
all 21668
spec 617 117 2385
spec 21669 17 21670
spec 21651 1 21671
mp 21635 2385 2385
intro 21673
intro 21674
mp 21638 21672 21675
intro 21676
dne 21677
= 1 140
refl 25
law 21680
subst 21679 25 5 2385 21681
subst 2900 5 25 21682 2385
mp 21634 21678 21683
mp 20248 21626 21684
mp 197 21685 2385
mp 1256 21618 21686
mp 21559 21591 21687
= 140 1
imp 21689 21569
spec 115 25 2385
spec 21690 5 21691
mp 110 21692 2385
mp 21555 21688 21693
intro 21694
imp 2905 89
imp 2933 21696
spec 194 17 2385
spec 21697 5 21698
mp 5146 21699 2385
= 6365 1
= 6365 118
subst 21702 0 1 8722 9801
subst 21701 25 5 2385 21703
subst 2905 8399 5 21704 9802
mp 37 21700 21705
intro 21706
mp 197 21695 21707
mp 21551 2385 21708
intro 21709
gen 21710
mp 112 21545 21711
intro 21712
dne 21713
intro 21714
intro 21715
gen 21716
gen 21717
gen 21718
mp 628 21535 21719
intro 21720
imp 20255 20248
spec 446 17 2385
spec 21722 1 21723
+ 602 448
+ 6365 450
= 21725 21726
imp 21727 89
all 21728
imp 21729 89
imp 21730 89
all 21731
imp 21732 89
+ 570 568
+ 8399 571
= 21734 21735
imp 21736 89
all 21737
imp 21738 89
imp 21739 89
all 21740
imp 21741 89
= 649 2576
imp 21743 89
all 21744
imp 21745 89
imp 21746 89
all 21747
imp 21748 89
imp 21742 21749
+ 567 735
+ 570 737
= 21751 21752
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
imp 21759 19861
all 21760
+ 567 2470
+ 570 2472
= 21762 21763
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
all 21768
imp 21769 89
imp 21770 9017
all 21771
all 21772
spec 592 17 2385
spec 21773 1 21774
spec 21761 0 21775
spec 21750 5 21776
+ 132 117
+ 21778 568
= 21779 650
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
= 1 8399
refl 6019
law 21788
subst 21787 6019 5 17256 21789
refl 8
law 21791
spec 21461 8 21464
mp 610 21793 2385
subst 1932 8 8 21792 21794
subst 21786 5 6019 21790 21795
mp 21733 21777 21796
mp 19969 21724 21797
intro 21798
mp 611 2385 21799
= 21725 460
imp 21801 89
all 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
+ 21778 571
= 1872 21808
imp 21809 89
all 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
imp 21786 21815
spec 21462 8 21463
spec 21816 5 21817
+ 6367 571
= 1872 21819
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
imp 21749 21742
imp 19861 21759
all 21828
imp 9017 21770
all 21830
all 21831
spec 597 17 2385
spec 21832 1 21833
spec 21829 0 21834
spec 21827 5 21835
spec 20256 1 20257
mp 421 21837 2385
mp 19969 21836 21838
subst 21826 8 8 21792 21839
subst 21786 6019 5 17256 21840
mp 21807 21818 21841
intro 21842
mp 612 21800 21843
intro 21844
gen 21845
gen 21846
gen 21847
mp 618 21721 21848
intro 21849
= 449 2658
imp 21851 89
all 21852
imp 21853 89
imp 21854 89
all 21855
imp 21856 89
+ 17 4745
= 21858 433
imp 21859 89
all 21860
imp 21861 89
spec 21855 0 2385
= 20946 19708
spec 21860 1 2385
= 21858 1
= 153 1
+ 0 153
= 1 21868
= 21868 1
+ 0 5302
spec 3 5302 2385
= 21868 2
refl 19708
law 21874
subst 21873 70 5302 9177 21875
subst 21870 21871 5302 21872 21876
subst 21869 19708 5302 21877 21875
subst 21867 5302 19708 21878 9177
= 1 153
refl 70
law 21881
subst 21880 70 5 2385 21882
subst 519 70 19708 21879 21883
= 21858 25
refl 20946
law 21886
subst 21885 4753 0 4780 21887
subst 21866 6019 5 17256 21888
subst 21866 5 19708 21884 21889
mp 21864 21865 21890
intro 21891
mp 21862 21863 21892
intro 21893
mp 21857 2385 21894
intro 21895
gen 21896
mp 443 2385 21897
intro 21898
dne 21899
intro 21900
gen 21901
gen 21902
mp 601 21850 21903
intro 21904
+ 10094 735
+ 21546 737
= 21906 21907
imp 21908 89
all 21909
imp 21910 89
imp 21911 89
all 21912
imp 21913 89
+ 132 734
+ 21915 2470
+ 21560 2472
= 21916 21917
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
+ 10094 5554
= 21925 21907
imp 21926 89
all 21927
imp 21928 89
spec 21922 5 2385
spec 21927 1 2385
= 21925 1
+ 17 580
+ 117 9111
= 21934 1
+ 17 581
+ 117 9115
= 21937 1
+ 9146 570
+ 21546 735
= 1 21940
= 21940 1
+ 570 9146
+ 21546 1453
= 21944 1
+ 17 9187
+ 117 9227
+ 1453 118
= 21947 21948
spec 7518 9146 7519
spec 21949 117 21950
+ 17 9241
+ 117 15221
= 21953 118
refl 21952
law 21955
subst 21954 9241 9187 9242 21956
+ 117 133
= 21547 21958
spec 7539 117 7540
spec 21959 9146 21960
subst 21945 21952 21946 21957 21961
subst 21945 21946 21939 21951 21962
= 21940 21547
refl 572
law 21965
subst 21964 571 9146 9157 21966
subst 21942 21943 21939 21963 21967
subst 21941 572 21939 21968 21966
= 21937 118
refl 21936
law 21971
subst 21970 581 9187 9247 21972
subst 21938 21946 21939 21951 21973
subst 21938 21939 572 21969 21974
= 21934 118
refl 21933
law 21977
subst 21976 580 581 2385 21978
subst 21935 21936 572 21975 21979
+ 910 567
= 1 21934
+ 17 9261
+ 117 9300
+ 9263 118
= 21984 21985
spec 7518 910 7519
spec 21986 132 21987
subst 21976 580 9261 9318 21978
subst 21935 21983 21981 21988 21989
subst 21982 21933 21981 21990 21978
+ 567 910
+ 10094 9263
= 21993 1
+ 17 9308
+ 477 9263
+ 117 21996
= 21997 118
refl 21995
law 21999
subst 21998 9308 9261 9312 22000
spec 10109 910 10110
subst 21994 21995 21983 22001 22002
subst 21994 21983 21981 21988 22003
= 21925 10107
refl 569
law 22006
subst 22005 568 910 9314 22007
subst 21932 21992 21981 22004 22008
subst 21932 21981 21933 21991 22009
subst 21932 21933 572 21980 22010
mp 573 21931 22011
intro 22012
mp 21929 21930 22013
intro 22014
mp 21924 2385 22015
intro 22016
gen 22017
mp 584 2385 22018
intro 22019
dne 22020
mp 21914 2385 22021
intro 22022
gen 22023
mp 587 2385 22024
intro 22025
dne 22026
intro 22027
gen 22028
gen 22029
gen 22030
gen 22031
mp 598 21905 22032
intro 22033
= 9111 738
imp 22035 89
all 22036
imp 22037 89
spec 8974 5 2385
spec 22036 1 2385
= 21933 21936
+ 1 9111
+ 1 9115
= 22042 22043
= 9111 9115
imp 22044 22045
+ 1 21003
= 22047 13
= 21003 5
imp 22048 22049
all 22050
spec 46 580 2385
spec 22051 581 22052
spec 22046 17 22053
= 1 21937
subst 22055 21936 21939 21974 21972
subst 21942 21939 21936 22056 21968
subst 21932 572 21936 22057 2385
= 1 21925
subst 22059 569 21981 22009 22007
subst 21935 21981 569 22060 21990
subst 21935 569 21936 22058 22061
mp 22041 22054 22062
mp 582 22040 22063
intro 22064
mp 22038 22039 22065
intro 22066
mp 8976 2385 22067
intro 22068
gen 22069
mp 575 2385 22070
intro 22071
dne 22072
mp 745 2385 22073
intro 22074
gen 22075
mp 578 2385 22076
intro 22077
dne 22078
intro 22079
gen 22080
gen 22081
gen 22082
gen 22083
mp 593 22034 22084
intro 22085
+ 153 1
= 22087 17
imp 22088 89
all 22089
imp 22090 89
= 118 153
imp 22092 89
all 22093
imp 22094 89
= 133 151
imp 22096 89
all 22097
imp 22098 89
= 152 5
imp 22100 89
all 22101
imp 22102 89
imp 22103 1256
imp 22099 22104
spec 12934 70 12935
spec 22105 5 22106
= 133 448
imp 22108 89
all 22109
imp 22110 89
imp 225 22111
spec 561 17 2385
spec 22112 1 22113
mp 196 2385 5321
intro 22115
mp 2843 5294 22116
mp 225 22114 22117
mp 22095 22107 22118
imp 21867 22103
spec 115 70 2385
spec 22120 5 22121
mp 441 22122 2385
mp 22091 22119 22123
intro 22124
= 153 315
subst 22126 1 0 2385 21882
subst 21867 4753 0 4780 22127
subst 519 70 0 22128 21883
mp 271 2385 22129
intro 22130
mp 197 22125 22131
mp 122 2385 22132
intro 22133
gen 22134
mp 443 2385 22135
intro 22136
dne 22137
intro 22138
intro 22139
gen 22140
gen 22141
mp 566 22086 22142
intro 22143
+ 14851 1
= 22145 69
imp 22146 89
all 22147
imp 22148 89
= 25 14851
imp 22150 89
all 22151
imp 22152 89
= 118 3518
imp 22154 89
all 22155
imp 22156 89
+ 3518 1
= 22158 5
imp 22159 89
all 22160
imp 22161 89
imp 22162 126
imp 22157 22163
spec 14328 2316 14329
spec 22164 59 22165
= 5 2316
imp 519 126
spec 115 5 2385
spec 22168 2316 22169
= 1 14851
refl 2316
law 22172
subst 22171 2316 5 5335 22173
mp 22167 22170 22174
mp 22153 22166 22175
= 22158 153
imp 22177 89
all 22178
imp 22179 89
imp 225 22180
imp 5527 22181
= 152 448
imp 22183 89
all 22184
imp 22185 89
imp 113 22186
imp 5531 22187
all 22188
spec 5453 5 5454
spec 22189 51 22190
spec 22182 1 22191
mp 5417 22192 5465
mp 225 22193 2385
mp 22149 22176 22194
intro 22195
gen 22196
gen 22197
mp 562 22144 22198
intro 22199
= 22087 132
imp 22201 89
imp 280 22202
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
imp 276 22207
imp 22208 89
imp 20032 22209
imp 22210 89
imp 22211 89
all 22212
imp 6955 89
imp 255 22214
imp 22215 89
imp 22216 89
all 22217
imp 22218 89
imp 303 22219
imp 22220 89
imp 299 22221
imp 22222 89
imp 22223 89
all 22224
imp 22225 89
spec 311 17 2385
spec 22226 5 22227
= 449 19992
imp 22229 89
all 22230
imp 22231 89
imp 22232 89
all 22233
imp 22234 89
spec 22233 1 2385
+ 117 4753
= 20947 22237
spec 546 0 2385
= 432 1
+ 153 17
= 22241 1
+ 132 4745
= 1 22243
= 22243 1
= 22243 133
refl 22237
law 22247
subst 22246 4753 0 4780 22248
subst 22245 6365 117 6371 22249
subst 22244 22237 117 22250 22248
= 152 477
imp 22252 89
imp 512 22253
imp 22254 89
imp 22255 89
all 22256
imp 22257 89
imp 1023 22258
imp 22259 89
imp 20304 22260
imp 22261 89
imp 20051 2270
= 20053 477
imp 22264 89
all 22265
imp 22266 89
imp 22267 89
imp 280 22268
imp 22269 89
imp 1023 22270
imp 22271 89
imp 22263 22272
imp 22273 89
imp 22274 22201
imp 22262 22275
imp 698 271
= 5445 734
imp 22278 89
imp 2921 22279
imp 22280 89
imp 22281 89
all 22282
imp 22283 89
imp 704 22284
imp 22285 89
imp 22277 22286
imp 22287 89
imp 698 2394
= 722 734
imp 22290 89
all 22291
imp 22292 89
imp 22293 89
imp 512 22294
imp 22295 89
imp 704 22296
imp 22297 89
imp 22289 22298
imp 22299 89
imp 22300 514
imp 22288 22301
all 22302
= 282 1165
imp 22304 89
imp 280 22305
imp 22306 89
imp 22307 89
all 22308
imp 22309 89
imp 276 22310
imp 22311 89
imp 272 22312
imp 22313 89
imp 270 2451
= 316 1165
imp 22316 89
all 22317
imp 22318 89
imp 22319 89
imp 255 22320
imp 22321 89
imp 276 22322
imp 22323 89
imp 22315 22324
imp 22325 89
= 256 734
imp 22326 22327
imp 22314 22328
all 22329
all 22330
spec 542 117 2385
spec 22331 17 22332
spec 22303 1 22333
spec 22276 5 22334
mp 22211 22335 2385
mp 770 22336 2385
subst 22242 117 22237 22251 22337
+ 5302 5
= 1 22241
= 22241 42
refl 339
law 22342
subst 22341 70 5302 9177 22343
subst 22340 339 22339 22344 22343
+ 5 5302
spec 14192 5302 14193
= 432 25
refl 20947
law 22349
subst 22348 70 5302 9177 22350
subst 22240 22346 22339 22347 22351
subst 22240 22339 339 22345 22352
subst 22240 339 22237 22338 22353
mp 22238 22239 22354
intro 22355
mp 548 22236 22356
intro 22357
mp 22235 2385 22358
intro 22359
gen 22360
mp 22213 22228 22361
intro 22362
dne 22363
intro 22364
gen 22365
gen 22366
gen 22367
mp 555 22200 22368
intro 22369
imp 20051 270
= 5387 477
imp 22372 89
imp 512 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 1023 22378
imp 22379 89
imp 22371 22380
imp 22381 89
imp 22274 286
imp 22382 22383
imp 1023 22384
imp 22300 517
imp 22288 22386
imp 704 22387
all 22388
imp 22327 89
imp 255 22390
imp 22391 89
imp 22326 22392
imp 22314 22393
imp 276 22394
all 22395
all 22396
spec 536 117 2385
spec 22397 17 22398
spec 22389 5 22399
spec 22385 1 22400
mp 276 22401 20572
mp 293 22402 2385
mp 327 22403 2385
mp 257 2385 2385
intro 22405
intro 22406
mp 259 22404 22407
intro 22408
dne 22409
mp 257 2385 22410
intro 22411
spec 3 1 2385
= 281 5302
refl 69
law 22415
subst 22414 17 0 2385 22416
subst 5469 681 0 20899 22417
subst 4793 69 0 22418 4795
subst 4786 2 1 22413 22419
subst 4786 1 117 20583 22420
mp 257 2385 22421
intro 22422
mp 5295 22412 22423
intro 22424
dne 22425
intro 22426
intro 22427
gen 22428
gen 22429
gen 22430
gen 22431
mp 543 22370 22432
intro 22433
mp 290 2385 2385
intro 22435
intro 22436
mp 292 2385 22437
intro 22438
dne 22439
mp 276 22440 2385
= 1100 132
imp 22442 89
imp 13124 22443
imp 22444 89
+ 8910 1
= 22446 734
imp 22447 89
imp 2921 22448
imp 22449 89
imp 5326 89
imp 2905 22451
+ 503 5
= 22453 477
imp 22454 89
imp 708 22455
imp 22456 89
+ 8910 17
= 22458 734
imp 22459 89
imp 20610 22460
imp 22461 89
imp 20387 20429
imp 22462 22463
= 476 1165
imp 22465 89
all 22466
imp 22467 89
* 734 477
+ 22469 117
= 22470 1165
imp 22471 89
imp 22468 22472
imp 22473 89
imp 13986 21696
imp 22475 89
imp 20406 22476
imp 22474 22477
all 22478
* 1165 734
+ 22480 17
= 22481 1310
imp 22482 89
imp 11024 22483
imp 22484 89
= 734 5
imp 22486 520
imp 22487 89
imp 20426 22488
imp 22485 22489
all 22490
all 22491
spec 20453 117 20469
spec 22492 5 22493
spec 22479 1 22494
spec 22464 17 22495
mp 22457 22496 2385
mp 20366 22497 2385
mp 5326 2385 2385
intro 22499
intro 22500
mp 22452 22498 22501
intro 22502
dne 22503
subst 22450 5 17 22504 2385
intro 22505
mp 20366 22506 20485
mp 508 2385 22507
intro 22508
gen 22509
mp 20360 2385 22510
intro 22511
dne 22512
intro 22513
mp 20361 22514 20499
intro 22515
mp 13124 22516 20507
intro 22517
mp 1023 20520 2385
mp 20364 22518 22519
intro 22520
mp 283 2385 2385
intro 22522
intro 22523
mp 285 2385 22524
intro 22525
dne 22526
mp 283 22521 22527
intro 22528
mp 280 2385 2385
intro 22530
intro 22531
mp 285 2385 22532
intro 22533
dne 22534
mp 280 22529 22535
intro 22536
mp 286 22537 2385
mp 22445 2385 22538
intro 22539
gen 22540
mp 288 22441 22541
intro 22542
dne 22543
intro 22544
intro 22545
intro 22546
gen 22547
gen 22548
gen 22549
gen 22550
mp 537 22434 22551
intro 22552
= 477 198
imp 22554 89
all 22555
spec 226 132 2385
spec 19933 132 19934
mp 14377 22558 19937
intro 20483
intro 22560
mp 507 2385 22561
intro 22562
dne 22563
mp 502 22559 22564
mp 704 22557 22565
= 132 17
imp 518 89
imp 22567 22568
imp 22569 89
= 476 6
imp 22571 89
all 22572
imp 22573 89
* 198 132
+ 22575 117
= 22576 734
imp 22577 89
imp 22574 22578
imp 22579 89
* 198 17
+ 22581 5
= 22582 734
imp 22583 89
imp 178 22584
imp 22585 89
imp 12825 18659
imp 12677 22587
spec 219 132 2385
spec 22588 17 22589
+ 16335 17
= 22591 1165
+ 58 132
= 22593 1165
imp 22594 1027
imp 22592 22595
imp 5231 22596
= 476 233
imp 22598 89
all 22599
imp 22600 89
+ 17482 117
= 22602 1310
+ 17957 477
= 22604 1310
imp 22605 209
imp 22603 22606
imp 22601 22607
all 22608
= 3926 475
imp 22610 89
all 22611
imp 22612 89
+ 2335 132
= 22614 1343
= 1208 1343
imp 22616 209
imp 22615 22617
imp 22613 22618
all 22619
all 22620
= 484 7422
= 487 7422
imp 22623 209
imp 22622 22624
imp 482 22625
all 22626
all 22627
all 22628
all 22629
spec 496 734 2385
spec 22630 1 22631
spec 14067 5 22632
spec 22621 117 22633
spec 22609 17 22634
spec 22597 132 22635
mp 178 22636 2385
mp 22583 22637 2385
mp 22577 22638 2385
mp 5443 22590 22639
= 3926 173
imp 22641 89
all 22642
imp 22643 89
+ 14211 132
= 22645 1165
+ 58 17
= 22647 1165
imp 22648 12825
imp 22646 22649
imp 22644 22650
= 5054 233
imp 22652 89
all 22653
imp 22654 89
+ 17482 477
= 22656 1310
+ 17957 117
= 22658 1310
imp 22659 209
imp 22657 22660
imp 22655 22661
all 22662
= 6421 475
imp 22664 89
all 22665
imp 22666 89
+ 2335 734
= 22668 1343
imp 22669 22617
imp 22667 22670
all 22671
all 22672
spec 14067 117 22632
spec 22673 5 22674
spec 22663 132 22675
spec 22651 17 22676
mp 22574 22677 2385
mp 22577 22678 2385
mp 22583 22679 2385
mp 14319 22640 22680
mp 22567 2385 22681
+ 22575 5
= 22576 22683
= 6358 42
imp 22685 22567
spec 13988 5 13989
spec 22686 22575 22687
= 22645 1
= 22591 22647
subst 2394 132 17 22681 13951
refl 22582
law 22692
subst 22690 17 132 22691 22693
= 1 22591
subst 22695 22582 734 2385 22693
subst 12172 22582 22683 22694 22696
subst 22689 734 22683 22697 2385
mp 22684 22688 22698
mp 518 22682 22699
intro 22700
intro 22701
mp 22583 2385 2385
intro 22703
intro 22704
mp 22585 2385 22705
intro 22706
dne 22707
mp 22583 22702 22708
intro 22709
mp 178 2385 2385
intro 22711
intro 22712
mp 22585 2385 22713
intro 22714
dne 22715
mp 178 22710 22716
intro 22717
+ 1573 17
= 22719 1165
imp 22720 89
imp 5015 22721
imp 22722 89
subst 22723 477 198 2385 2385
mp 22586 22718 22724
intro 22725
mp 22577 2385 2385
intro 22727
intro 22728
mp 22579 2385 22729
intro 22730
dne 22731
mp 22577 22726 22732
intro 22733
mp 22574 2385 2385
intro 22735
intro 22736
mp 22579 2385 22737
intro 22738
dne 22739
mp 22574 22734 22740
intro 22741
+ 9146 132
= 22743 1165
imp 22744 89
imp 5051 22745
imp 22746 89
subst 22747 477 198 2385 2385
mp 22580 22742 22748
mp 22570 2385 22749
intro 22750
gen 22751
mp 22556 22566 22752
intro 22753
dne 22754
intro 22755
intro 22756
gen 22757
gen 22758
gen 22759
gen 22760
gen 22761
gen 22762
mp 530 22553 22763
intro 22764
s 13992
+ 22766 1
= 22767 13992
imp 22768 89
all 22769
imp 22770 89
spec 186 484 2385
+ 14011 1
= 22773 13992
imp 22774 89
all 22775
imp 22776 89
= 22767 14011
imp 22778 89
all 22779
imp 22780 89
+ 11188 477
s 22782
+ 22783 1
+ 5129 132
= 22784 22785
imp 22786 89
all 22787
imp 22788 89
+ 22785 1
= 22790 5
imp 22791 89
all 22792
imp 22793 89
= 22784 5
imp 22795 89
all 22796
imp 22797 89
imp 22794 22798
imp 22789 22799
* 6420 132
+ 22801 734
s 22802
+ 22803 1
= 22804 17
imp 22805 89
all 22806
imp 22807 89
= 22804 5
imp 22809 89
all 22810
imp 22811 89
imp 113 22812
imp 22808 22813
all 22814
s 484
spec 130 22816 2385
spec 22815 487 22817
spec 22800 484 22818
+ 5116 478
+ 22820 1
= 22821 14011
imp 22822 89
all 22823
imp 22824 89
= 22767 22820
imp 22826 89
all 22827
imp 22828 89
+ 11188 1405
= 22784 22830
imp 22831 89
all 22832
imp 22833 89
+ 22830 1
= 22835 5
imp 22836 89
all 22837
imp 22838 89
imp 22839 22798
imp 22834 22840
+ 483 475
spec 22815 22842 22817
spec 22841 487 22843
+ 5116 475
+ 22845 1
= 22846 22820
imp 22847 89
all 22848
imp 22849 89
= 22767 22845
imp 22851 89
all 22852
imp 22853 89
+ 11188 478
= 22784 22855
imp 22856 89
all 22857
imp 22858 89
+ 22855 1
= 22860 5
imp 22861 89
all 22862
imp 22863 89
imp 22864 22798
imp 22859 22865
+ 483 233
spec 22815 22867 22817
spec 22866 22842 22868
= 22816 22867
= 22766 1
imp 22871 22798
spec 115 22816 2385
spec 22872 22867 22873
= 1 22845
addS 483 117
law 22876
refl 22867
law 22878
subst 22875 22867 22816 22877 22879
mp 22870 22874 22880
mp 22854 22869 22881
= 5117 5116
imp 22883 89
all 22884
imp 22885 89
+ 11188 1
= 22887 11188
imp 22888 89
all 22889
imp 22890 89
+ 11188 5
= 22860 22892
imp 22893 89
all 22894
imp 22895 89
imp 5051 22896
imp 22891 22897
+ 22801 1
= 22899 22801
imp 22900 89
all 22901
imp 22902 89
+ 22801 17
+ 22904 1
+ 22801 5
= 22905 22906
imp 22907 89
all 22908
imp 22909 89
imp 113 22910
imp 22903 22911
all 22912
+ 12245 1
= 22914 117
imp 22915 89
all 22916
imp 22917 89
+ 12245 17
+ 22919 1
= 22920 140
imp 22921 89
all 22922
imp 22923 89
imp 113 22924
imp 22918 22925
all 22926
all 22927
spec 149 483 2385
spec 22928 483 22929
spec 22913 233 22930
spec 22898 475 22931
spec 97 483 2385
mp 22886 22932 22933
mp 482 22934 2385
mp 22850 22882 22935
mp 22829 22844 22936
+ 1546 1
= 22938 14011
imp 22939 89
all 22940
imp 22941 89
= 22821 1546
imp 22943 89
all 22944
imp 22945 89
= 22835 5129
imp 22947 89
all 22948
imp 22949 89
= 5130 5
imp 22951 89
all 22952
imp 22953 89
imp 22954 22839
imp 22950 22955
+ 22801 6420
+ 22957 1
= 22958 17
imp 22959 89
all 22960
imp 22961 89
= 22958 5
imp 22963 89
all 22964
imp 22965 89
imp 113 22966
imp 22962 22967
all 22968
spec 130 22842 2385
spec 22969 486 22970
spec 22956 487 22971
* 478 173
+ 22973 1
= 22974 1546
imp 22975 89
all 22976
imp 22977 89
= 22821 22973
imp 22979 89
all 22980
imp 22981 89
* 1405 233
= 22835 22983
imp 22984 89
all 22985
imp 22986 89
+ 22983 1
= 22988 5
imp 22989 89
all 22990
imp 22991 89
imp 22992 22839
imp 22987 22993
* 475 6
spec 22969 22995 22970
spec 22994 486 22996
= 22842 22995
= 22820 1
imp 22999 22839
spec 115 22842 2385
spec 23000 22995 23001
= 1 22973
mulS 475 5
law 23004
refl 22995
law 23006
subst 23003 22995 22842 23005 23007
mp 22998 23002 23008
mp 22982 22997 23009
= 22988 3283
imp 23011 89
all 23012
imp 23013 89
imp 5015 23014
imp 11187 23015
= 6421 6420
imp 23017 89
all 23018
imp 23019 89
= 6427 10491
imp 23021 89
all 23022
imp 23023 89
imp 113 23024
imp 23020 23025
all 23026
= 12144 117
imp 23028 89
all 23029
imp 23030 89
* 8172 17
+ 23032 1
= 23033 153
imp 23034 89
all 23035
imp 23036 89
imp 113 23037
imp 23031 23038
all 23039
all 23040
spec 162 475 2385
spec 23041 475 23042
spec 23027 6 23043
spec 23016 1 23044
mp 11183 23045 11221
mp 191 23046 2385
mp 22978 23010 23047
mp 22946 22972 23048
= 487 487
spec 22940 17 2385
mp 23050 23051 14125
intro 23052
mp 22942 23049 23053
mp 22825 22937 23054
mp 22781 22819 23055
= 487 484
= 14011 1
imp 23058 22794
spec 115 487 2385
spec 23059 484 23060
= 1 13992
refl 484
law 23063
subst 23062 484 477 2385 23064
subst 23058 477 484 23065 2385
mp 23057 23061 23066
mp 22777 23056 23067
mp 22771 22772 23068
intro 23069
mp 191 23070 6819
intro 23071
dne 23072
intro 23073
intro 23074
intro 23075
gen 23076
gen 23077
gen 23078
gen 23079
gen 23080
gen 23081
mp 497 22765 23082
intro 23083
imp 973 965
spec 211 5 2385
spec 23085 1 23086
mp 205 23087 2385
mp 209 5785 23088
spec 22168 1 22169
subst 361 1 5 2385 5333
mp 109 23090 23091
mp 113 2385 23092
intro 23093
mp 2097 23089 23094
intro 23095
gen 23096
gen 23097
mp 474 23084 23098
intro 23099
= 649 1925
imp 23101 89
all 23102
imp 23103 89
imp 23104 89
all 23105
imp 23106 89
= 9115 2372
imp 23108 89
all 23109
imp 23110 89
imp 23111 89
all 23112
imp 23113 89
spec 23112 1 2385
= 451 449
spec 23102 5 2385
+ 132 5444
= 1 23118
refl 449
law 23120
subst 23119 449 451 2385 23121
mp 23116 23117 23122
intro 23123
mp 23104 23115 23124
intro 23125
mp 23114 2385 23126
intro 23127
gen 23128
mp 454 2385 23129
intro 23130
dne 23131
mp 23107 2385 23132
intro 23133
gen 23134
mp 457 2385 23135
intro 23136
dne 23137
intro 23138
gen 23139
gen 23140
gen 23141
mp 471 23100 23142
intro 23143
= 450 117
imp 23145 89
all 23146
imp 23147 89
+ 117 151
= 450 23149
imp 23150 89
all 23151
imp 23152 89
= 450 151
imp 23154 89
all 23155
imp 23156 89
= 571 7536
imp 23158 89
all 23159
imp 23160 89
= 571 132
imp 23162 89
all 23163
imp 23164 89
imp 23161 23165
imp 21622 23166
= 737 18
imp 23168 89
all 23169
imp 23170 89
= 737 17
imp 23172 89
all 23173
imp 23174 89
imp 23171 23175
imp 21663 23176
all 23177
spec 430 117 2385
spec 23178 17 23179
spec 23167 153 23180
= 153 153
spec 23155 5 2385
refl 153
law 23184
mp 23182 23183 23185
intro 23186
mp 23157 23181 23187
= 315 432
spec 23151 1 2385
= 448 1
= 1 23149
refl 432
law 23193
subst 23192 432 433 2385 23194
+ 0 448
= 1 23196
= 23196 1
+ 0 1573
spec 3 1573 2385
= 23196 2
refl 433
law 23202
subst 23201 315 1573 10007 23203
subst 23198 23199 1573 23200 23204
subst 23197 433 1573 23205 23203
subst 23191 1573 433 23206 10007
subst 23191 433 432 23195 23207
mp 23189 23190 23208
intro 23209
mp 23153 23188 23210
mp 23148 2385 23211
intro 23212
gen 23213
mp 436 2385 23214
intro 23215
dne 23216
mp 413 2385 23217
intro 23218
gen 23219
mp 439 2385 23220
intro 23221
dne 23222
intro 23223
gen 23224
gen 23225
mp 447 23144 23226
intro 23227
= 315 14807
imp 23229 89
all 23230
imp 23231 89
= 450 17
imp 23233 89
all 23234
imp 23235 89
= 450 18
imp 23237 89
all 23238
imp 23239 89
imp 23240 20248
imp 23236 23241
= 571 17
imp 23243 89
all 23244
imp 23245 89
= 571 18
imp 23247 89
all 23248
imp 23249 89
imp 23250 21622
imp 23246 23251
all 23252
spec 425 17 2385
spec 23253 1 23254
spec 23242 5 23255
mp 421 23256 2385
subst 20248 8 13 15039 2385
mp 23232 23257 23258
intro 23259
intro 23260
gen 23261
gen 23262
gen 23263
mp 431 23228 23264
intro 23265
= 450 602
imp 23267 89
all 23268
= 571 117
imp 23270 89
all 23271
imp 23272 89
+ 21778 1
= 23274 132
imp 23275 89
all 23276
imp 23277 89
spec 92 132 2385
subst 21663 0 17 2874 23279
intro 23280
= 118 0
imp 23282 89
all 23283
imp 23284 89
spec 408 17 2385
+ 0 132
= 21547 23287
imp 23288 89
all 23289
imp 23290 89
+ 0 5
= 7537 23292
imp 23293 89
all 23294
imp 23295 89
= 133 0
imp 23297 89
all 23298
imp 23299 89
imp 23296 23300
+ 1130 1
= 23302 18
imp 23303 89
all 23304
imp 23305 89
imp 23306 12931
all 23307
spec 171 17 2385
spec 23308 0 23309
spec 23301 117 23310
= 23274 23287
imp 23312 89
all 23313
imp 23314 89
= 21547 21778
imp 23316 89
all 23317
imp 23318 89
+ 477 132
= 21561 23320
imp 23321 89
all 23322
imp 23323 89
+ 23320 1
= 23325 5
imp 23326 89
all 23327
imp 23328 89
imp 23329 21573
imp 23324 23330
+ 0 117
spec 21588 602 21589
spec 23331 23332 23333
= 570 602
= 21546 1
imp 23336 21573
spec 115 570 2385
spec 23337 602 23338
= 1 21778
spec 6359 17 6360
refl 602
law 23342
subst 23340 602 570 23341 23343
mp 23335 23339 23344
mp 23319 23334 23345
= 133 23287
imp 23347 89
all 23348
imp 23349 89
= 23325 477
imp 23351 89
all 23352
imp 23353 89
imp 12666 23329
imp 23354 23355
+ 734 477
+ 23357 1
= 23358 17
imp 23359 89
all 23360
imp 23361 89
= 23358 5
imp 23363 89
all 23364
imp 23365 89
imp 113 23366
imp 23362 23367
all 23368
spec 130 602 2385
spec 23369 117 23370
spec 23356 23332 23371
mp 23278 23372 2385
= 117 23332
spec 14365 23332 14366
= 1 23287
spec 3 117 2385
refl 23332
law 23378
subst 23376 23332 117 23377 23379
mp 23374 23375 23380
mp 23350 23373 23381
mp 23315 23346 23382
mp 23291 23311 23383
mp 23285 23286 23384
mp 270 23281 23385
intro 23386
= 20383 132
imp 23388 89
all 23389
imp 23390 89
= 23274 568
imp 23392 89
all 23393
imp 23394 89
= 23325 5554
imp 23396 89
all 23397
imp 23398 89
= 5555 5
imp 23400 89
all 23401
imp 23402 89
imp 23403 23329
imp 23399 23404
spec 23369 450 23370
spec 23405 117 23406
= 602 450
= 21778 1
imp 23409 23329
spec 115 602 2385
spec 23410 450 23411
= 1 568
refl 450
law 23414
subst 23413 450 602 2385 23415
mp 23408 23412 23416
mp 23395 23407 23417
= 5445 132
imp 23419 89
all 23420
imp 23421 89
= 20383 5444
imp 23423 89
all 23424
imp 23425 89
= 5555 9136
imp 23427 89
all 23428
imp 23429 89
+ 9136 1
= 23431 5
imp 23432 89
all 23433
imp 23434 89
imp 23435 23403
imp 23430 23436
+ 10289 1
= 23438 17
imp 23439 89
all 23440
imp 23441 89
= 23438 5
imp 23443 89
all 23444
imp 23445 89
imp 113 23446
imp 23442 23447
all 23448
spec 130 450 2385
spec 23449 448 23450
spec 23437 117 23451
= 5549 734
imp 23453 89
all 23454
imp 23455 89
= 5555 735
imp 23457 89
all 23458
imp 23459 89
imp 113 23460
imp 23456 23461
= 11016 1165
imp 23463 89
all 23464
imp 23465 89
+ 8995 1
= 23467 2470
imp 23468 89
all 23469
imp 23470 89
imp 113 23471
imp 23466 23472
all 23473
= 11025 117
imp 23475 89
all 23476
imp 23477 89
+ 21007 1
= 23479 153
imp 23480 89
all 23481
imp 23482 89
imp 113 23483
imp 23478 23484
all 23485
all 23486
spec 162 132 2385
spec 23487 132 23488
spec 23474 1 23489
spec 23462 5 23490
spec 97 132 2385
mp 5541 23491 23492
mp 209 23493 23088
mp 23426 23452 23494
= 448 117
= 5444 1
imp 23497 23435
spec 115 448 2385
spec 23498 117 23499
mp 23496 23500 2385
mp 23422 23495 23501
mp 23391 23418 23502
mp 23278 23387 23503
mp 23273 2385 23504
intro 23505
= 737 132
imp 23507 89
all 23508
imp 23509 89
spec 23508 1 2385
= 1925 21778
= 15305 6358
= 735 132
imp 23513 23514
+ 1 8995
= 23516 13
= 8995 5
imp 23517 23518
all 23519
spec 46 571 2385
spec 23520 117 23521
spec 23515 132 23522
= 736 1
+ 5444 571
+ 9136 735
= 23526 1
* 477 25
* 734 140
= 23529 1
= 23529 737
refl 23528
law 23532
subst 23531 25 5 2385 23533
subst 23530 568 21778 2385 23534
= 1 23529
* 734 118
+ 9136 737
= 23537 23538
* 1165 8
+ 2470 2472
= 23540 23541
all 23542
spec 74 477 2385
spec 23543 17 23544
spec 23539 1 23545
subst 23536 23528 23525 23546 23533
subst 23527 23528 21778 23535 23547
= 736 15305
= 1 9136
refl 5444
law 23551
subst 23550 5444 132 2385 23552
refl 1925
law 23554
subst 23549 132 5444 23553 23555
subst 23524 23525 21778 23548 23556
mp 23512 23523 23557
mp 23270 23511 23558
intro 23559
mp 23510 2385 23560
intro 23561
gen 23562
mp 112 2385 23563
intro 23564
dne 23565
mp 23273 2385 23566
intro 23567
mp 205 23506 23568
intro 23569
dne 23570
mp 23273 2385 23571
intro 23572
gen 23573
mp 23269 2385 23574
intro 23575
dne 23576
mp 23236 2385 23577
intro 23578
gen 23579
mp 412 2385 23580
intro 23581
dne 23582
intro 23583
intro 23584
gen 23585
gen 23586
gen 23587
mp 426 23266 23588
intro 23589
spec 219 1 2385
spec 218 0 23591
mp 407 23592 2385
mp 102 23593 5293
intro 23594
gen 23595
mp 409 23590 23596
intro 23597
spec 19593 1 2385
subst 3952 389 5 4679 3985
mp 394 23599 23600
intro 23601
mp 19595 2385 23602
intro 23603
gen 23604
mp 392 2385 23605
intro 23606
dne 23607
intro 23608
mp 398 2385 23609
spec 2255 1 2385
subst 3951 371 5 2385 3983
subst 519 371 389 3985 23612
mp 390 23611 23613
intro 23614
mp 2257 2385 23615
intro 23616
gen 23617
mp 396 2385 23618
intro 23619
dne 23620
intro 23621
mp 399 23610 23622
intro 23623
gen 23624
mp 403 23598 23625
intro 23626
spec 218 51 23591
spec 356 51 16570
mp 380 2385 2385
intro 23630
intro 23631
mp 382 2385 23632
intro 23633
dne 23634
spec 231 51 2385
mp 366 23635 23636
mp 370 2385 2385
intro 23638
intro 23639
mp 378 23637 23640
intro 23641
dne 23642
mp 370 23629 23643
mp 4863 23628 23644
mp 225 23645 22117
intro 23646
intro 23647
gen 23648
gen 23649
mp 388 23627 23650
intro 23651
+ 7522 1
= 23653 4099
imp 23654 89
all 23655
imp 23656 89
= 7537 18
imp 23658 89
all 23659
imp 23660 89
imp 23661 14325
all 23662
spec 171 5 2385
spec 23663 1 23664
spec 169 51 23665
= 174 4099
imp 23667 89
all 23668
imp 23669 89
= 23653 173
imp 23671 89
all 23672
imp 23673 89
+ 6357 1
= 23675 233
imp 23676 89
all 23677
imp 23678 89
= 23675 5
imp 23680 89
all 23681
imp 23682 89
imp 5015 23683
imp 23679 23684
+ 6362 1
= 23686 17
imp 23687 89
all 23688
imp 23689 89
= 23686 5
imp 23691 89
all 23692
imp 23693 89
imp 113 23694
imp 23690 23695
all 23696
spec 130 4099 2385
spec 23697 6 23698
spec 23685 3222 23699
= 4099 6
imp 17253 23683
spec 115 4099 2385
spec 23702 6 23703
subst 8747 6 3061 17266 8749
subst 17253 3061 6 23705 17251
mp 23701 23704 23706
mp 23674 23700 23707
= 7 4099
imp 23709 89
all 23710
imp 23711 89
spec 5233 3222 5238
mp 178 23713 2385
= 198 3222
spec 6011 3222 6012
subst 6016 3222 221 4103 6031
subst 6010 221 3222 23717 6040
mp 23715 23716 23718
mp 23712 23714 23719
mp 23670 23708 23720
mp 23657 23666 23721
intro 23722
gen 23723
gen 23724
mp 358 23652 23725
intro 23726
= 256 132
imp 23728 89
imp 255 23729
imp 23730 89
imp 23731 89
all 23732
imp 23733 89
imp 23734 89
all 23735
imp 23736 89
imp 225 23737
spec 268 5 2385
spec 23738 1 23739
mp 225 23740 22117
imp 327 89
all 23742
imp 23743 89
imp 22274 89
all 23745
imp 23746 89
spec 23745 1 2385
imp 286 22274
imp 517 22300
all 23750
imp 22392 22326
all 23752
all 23753
spec 331 117 2385
spec 23754 17 23755
spec 23751 5 23756
spec 23749 1 23757
mp 260 23758 2385
mp 327 23748 23759
intro 23760
mp 23747 2385 23761
intro 23762
gen 23763
mp 262 2385 23764
intro 23765
dne 23766
mp 23744 2385 23767
intro 23768
gen 23769
mp 265 23741 23770
intro 23771
dne 23772
mp 353 2385 23773
intro 23774
= 5 5
imp 196 23776
+ 59 17
= 23778 17
imp 23779 89
all 23780
imp 23781 89
imp 23782 89
imp 191 23783
imp 23784 89
imp 225 23785
imp 23786 89
imp 23777 23787
imp 23788 89
spec 351 5 2385
intro 4041
mp 23777 2385 23791
dne 8724
intro 23793
mp 23786 23792 23794
intro 23795
mp 23789 23790 23796
intro 23797
mp 353 2385 23798
intro 23799
mp 197 23775 23800
intro 23801
dne 23802
gen 23803
gen 23804
mp 355 23727 23805
intro 23806
imp 191 225
imp 18785 23808
spec 2941 198 2942
spec 23809 17 23810
spec 2949 1 2950
mp 102 23812 5293
mp 231 23811 23813
mp 255 2385 2385
intro 23815
intro 23816
mp 259 2385 23817
intro 23818
dne 23819
mp 255 23814 23820
mp 276 2846 23821
mp 2841 23822 2874
intro 23823
dne 23824
intro 23825
mp 314 2385 23826
mp 255 2385 23820
spec 318 5 2385
mp 259 2385 22407
intro 23830
dne 23831
mp 257 23829 23832
intro 23833
mp 320 23828 23834
intro 23835
intro 23836
mp 324 23827 23837
intro 23838
intro 23839
gen 23840
gen 23841
gen 23842
gen 23843
mp 332 23807 23844
intro 23845
imp 22213 89
imp 517 89
all 23848
imp 23849 89
imp 1023 23850
imp 23851 89
imp 20052 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
spec 23855 5 2385
imp 286 22382
imp 517 22288
all 23860
imp 22392 22314
all 23862
all 23863
spec 297 117 2385
spec 23864 17 23865
spec 23861 5 23866
spec 23859 1 23867
mp 260 23868 2385
mp 293 23858 23869
intro 23870
mp 23857 2385 23871
intro 23872
gen 23873
mp 262 2385 23874
intro 23875
dne 23876
mp 23847 2385 23877
intro 23878
gen 23879
mp 265 23741 23880
intro 23881
dne 23882
mp 310 2385 23883
intro 23884
imp 196 20277
+ 20330 1
= 23887 17
imp 23888 89
imp 338 23889
imp 23890 89
imp 23891 89
all 23892
imp 23893 89
imp 225 23894
imp 23895 89
imp 23886 23896
imp 23897 89
spec 308 0 2385
mp 23886 2385 20327
mp 23895 23900 23794
intro 23901
mp 23898 23899 23902
intro 23903
mp 310 2385 23904
intro 23905
mp 197 23885 23906
intro 23907
dne 23908
gen 23909
gen 23910
mp 312 23846 23911
intro 23912
mp 272 2385 23826
spec 287 1 2385
mp 260 23915 2385
intro 23916
intro 23917
mp 290 23914 23918
intro 23919
intro 23920
gen 23921
gen 23922
gen 23923
gen 23924
mp 298 23913 23925
intro 23926
imp 22207 89
all 23928
imp 23929 89
imp 22219 89
all 23931
imp 23932 89
= 7 173
imp 23934 89
all 23935
imp 23936 89
+ 17957 5
= 23938 132
imp 23939 89
all 23940
imp 23941 89
imp 23942 89
imp 23937 23943
imp 23944 89
imp 23945 89
all 23946
spec 250 1 2385
spec 249 17 23948
+ 2335 1
= 23950 477
imp 23951 89
imp 16370 23952
imp 23953 89
imp 23954 89
all 23955
imp 23956 89
imp 23957 89
all 23958
imp 23959 89
+ 483 1
= 23961 734
imp 23962 89
imp 16452 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
imp 23968 89
all 23969
imp 23970 89
spec 23969 1 2385
imp 1207 23940
imp 23973 89
spec 23955 5 2385
mp 23939 14169 2385
intro 23976
mp 23974 23975 23977
intro 23978
mp 23957 23972 23979
intro 23980
mp 23971 2385 23981
intro 23982
gen 23983
mp 23941 2385 23984
intro 23985
dne 23986
intro 23987
mp 23942 2385 2385
intro 23989
intro 23990
mp 23944 2385 23991
intro 23992
dne 23993
mp 23942 23988 23994
intro 23995
mp 23937 2385 2385
intro 23997
intro 23998
mp 23944 2385 23999
intro 24000
dne 24001
mp 23937 23996 24002
intro 24003
mp 23945 24004 2385
mp 23960 2385 24005
intro 24006
gen 24007
mp 23947 23949 24008
intro 24009
dne 24010
subst 23933 198 5 8757 24011
mp 23930 2385 24012
intro 24013
gen 24014
mp 201 17956 24015
intro 24016
dne 24017
intro 24018
gen 24019
gen 24020
mp 269 23927 24021
intro 24022
= 239 173
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
imp 237 24028
imp 24029 89
imp 24030 89
all 24031
imp 24032 89
imp 249 24033
all 24034
= 23938 0
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
imp 23937 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
ind 249
+ 58 0
= 24047 0
imp 24048 89
all 24049
imp 24050 89
imp 24051 89
imp 231 24052
imp 24053 89
spec 24043 0 2385
+ 8752 0
= 24056 0
spec 24049 0 2385
* 6 0
+ 24059 0
= 24060 1
mul0 198
law 24062
add0 8752
law 24064
subst 24061 8752 0 24063 24065
mp 24057 24058 24066
intro 24067
mp 24051 18719 24068
intro 24069
mp 24054 24055 24070
intro 24071
mp 24045 24046 24072
+ 486 5
= 24074 233
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
imp 16370 24079
imp 24080 89
imp 24081 89
all 24082
imp 24083 89
mp 243 2385 2385
intro 24085
intro 24086
mp 245 2385 24087
intro 24088
dne 24089
+ 13995 5
= 24091 475
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
imp 16452 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
= 6 233
imp 24102 89
= 6492 475
imp 24104 89
all 24105
imp 24106 89
+ 486 173
= 24108 233
imp 24109 89
all 24110
imp 24111 89
imp 24112 89
imp 24107 24113
imp 24114 89
spec 24099 6 2385
imp 17250 89
imp 24117 6588
imp 5015 24118
spec 215 6 2385
spec 24119 233 24120
mp 13140 24121 2385
mp 24103 24122 2385
mp 24107 2385 24123
+ 238 6
= 24125 173
spec 24110 1 2385
+ 483 173
= 24128 1
s 239
s 13980
= 24131 198
refl 24130
law 24133
subst 24132 239 17 2385 24134
addS 238 5
law 24136
subst 24129 24130 173 24135 24137
mp 24126 24127 24138
intro 24139
mp 24112 24124 24140
intro 24141
mp 24115 24116 24142
intro 24143
mp 24101 2385 24144
intro 24145
+ 486 0
= 24147 233
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
imp 14381 24152
imp 24153 89
spec 24099 0 2385
spec 231 117 2385
mp 14381 2385 24156
* 233 198
+ 24158 0
= 24159 173
spec 24149 198 2385
+ 22995 0
= 24162 1
+ 238 233
= 22842 1
+ 64 1
+ 64 173
= 24166 24167
= 1 475
subst 8747 6 233 2385 8749
refl 233
law 24171
subst 24169 233 6 24170 24172
+ 58 6
refl 24174
law 24175
subst 24168 6 233 24173 24176
subst 24165 24125 173 24138 24177
mulS 233 1
law 24179
add0 24158
law 24181
subst 24163 24158 24164 24180 24182
subst 24163 24164 173 24178 24183
mp 24160 24161 24184
intro 24185
mp 24151 24157 24186
intro 24187
mp 24154 24155 24188
intro 24189
mp 24101 2385 24190
intro 24191
mp 24103 24146 24192
intro 24193
dne 24194
mp 24101 2385 24195
intro 24196
gen 24197
mp 242 24090 24198
intro 24199
dne 24200
intro 24201
mp 245 2385 14153
intro 24203
dne 24204
mp 237 24202 24205
mp 24084 2385 24206
intro 24207
gen 24208
mp 248 2385 24209
intro 24210
dne 24211
intro 24212
gen 24213
mp 24035 24073 24214
gen 24215
mp 251 24023 24216
intro 24217
gen 23813
mp 232 24218 24219
intro 24220
intro 8725
gen 24222
mp 227 24221 24223
intro 24224
spec 5236 1 5237
spec 6003 5 24226
spec 12070 1 12071
mp 113 24228 2385
mp 192 24229 2385
mp 191 24227 24230
mp 209 24231 2385
mp 5918 5919 24232
intro 24233
dne 24234
intro 24235
intro 24236
gen 24237
gen 24238
mp 220 24225 24239
intro 24240
mp 197 8719 2385
spec 2068 1 2385
+ 475 5
= 24244 1
= 1 138
refl 140
law 24247
subst 24246 140 17 2385 24248
subst 313 17 140 24249 2873
= 24244 133
+ 51 7526
+ 117 198
+ 132 6
= 1 24254
= 24254 1
+ 132 3061
= 24257 1
+ 51 7536
= 24259 221
spec 6359 1 6360
refl 7513
law 24262
subst 24260 118 7526 24261 24263
+ 132 221
+ 51 133
= 24265 24266
spec 15233 51 15234
spec 24267 1 24268
subst 24258 7513 24252 24264 24269
= 24254 133
refl 24253
law 24272
subst 24271 198 221 6040 24273
subst 24256 7512 24252 24270 24274
subst 24255 24253 24252 24275 24273
+ 6330 5
= 24277 1
+ 6330 1
= 24279 24266
spec 3065 117 3066
spec 24280 1 24281
subst 24278 7513 24252 24264 24282
= 24244 13
refl 498
law 24285
subst 24284 233 6328 6381 24286
subst 24245 8352 24252 24283 24287
subst 24245 24252 24253 24276 24288
subst 24251 198 5 8757 24289
subst 24245 140 17 24250 24290
mp 5143 24243 24291
intro 24292
mp 2070 2385 24293
intro 24294
gen 24295
mp 201 24242 24296
intro 24297
dne 24298
mp 5146 2385 24299
intro 24300
= 117 118
subst 24302 0 1 8722 9802
subst 2905 25 5 2385 24303
mp 37 2385 24304
intro 24305
dne 24306
mp 5146 2385 24307
intro 24308
mp 197 24301 24309
intro 24310
dne 24311
mp 5146 2385 24312
intro 24313
gen 24314
mp 112 2385 24315
intro 24316
dne 24317
intro 24318
intro 24319
gen 24320
gen 24321
mp 216 24241 24322
intro 24323
= 8 173
imp 24325 89
all 24326
imp 24327 89
imp 1984 24328
all 24329
imp 211 24330
all 24331
imp 102 89
imp 24333 407
all 24334
ind 211
mp 102 2385 5293
intro 24337
dne 24338
intro 24339
gen 24340
mp 24335 24336 24341
= 25 233
imp 24343 89
all 24344
imp 24345 89
spec 180 1 2385
spec 179 17 24347
spec 5460 1 2385
imp 1256 22574
spec 180 17 2385
spec 24350 1 24351
mp 126 24352 2385
subst 2933 198 5 8757 24353
mp 5146 2385 24354
intro 24355
mp 973 24349 24356
mp 965 24348 24357
subst 18746 198 5 8757 24358
mp 24346 2385 24359
intro 24360
gen 24361
mp 201 24242 24362
intro 24363
dne 24364
mp 24328 2385 24365
intro 24366
spec 102 6 2385
subst 6593 0 1 8722 24368
mp 24328 2385 24369
intro 24370
mp 197 24367 24371
intro 24372
dne 24373
intro 24374
gen 24375
intro 24376
gen 24377
mp 24332 24342 24378
mp 212 24324 24379
intro 24380
= 198 0
imp 24382 89
= 6 198
imp 24384 89
all 24385
imp 24386 89
imp 24383 24387
imp 203 24388
all 24389
imp 20277 89
= 0 198
imp 24392 89
all 24393
imp 24394 89
imp 24391 24395
ind 203
mp 20277 2385 2882
intro 24398
dne 24399
intro 24400
mp 24396 24397 24401
= 198 198
spec 24385 1 2385
refl 198
law 24405
mp 24403 24404 24406
intro 24407
intro 24408
intro 24409
gen 24410
mp 24390 24402 24411
mp 204 24381 24412
intro 24413
mp 191 24227 2385
spec 115 1 2385
spec 114 5 24416
mp 361 24417 20872
mp 209 24415 24418
mp 5918 5919 24419
intro 24420
intro 24421
gen 24422
gen 24423
mp 195 24414 24424
intro 24425
nz 1
law 24427
+ 5 198
= 24429 6019
+ 1 6
= 24431 3112
= 6 0
imp 24432 24433
+ 1 173
= 24435 13
= 173 5
imp 24436 24437
all 24438
spec 46 198 2385
spec 24439 0 24440
spec 24434 5 24441
+ 17 6
= 24443 1
subst 17235 5 6019 21790 2385
+ 17 3061
= 24446 1
spec 19281 1 19282
subst 24447 3063 17232 17242 24448
= 24443 25
refl 24429
law 24451
subst 24450 198 221 6040 24452
subst 24444 4076 17232 24449 24453
subst 24444 17232 7 17271 24454
subst 24444 7 6019 24445 24455
mp 24430 24442 24456
mp 24382 24428 24457
mp 89 2385 24458
intro 24459
gen 24460
mp 184 2385 24461
intro 24462
dne 24463
intro 24464
gen 24465
mp 187 24426 24466
intro 24467
spec 5229 1 2385
+ 233 5
= 24470 198
subst 333 5 25 21682 4041
= 24470 1
+ 51 42
s 25
s 140
= 1 24476
= 24476 1
+ 42 51
+ 629 51
= 24480 1
+ 1 2796
spec 4077 17 4079
+ 1 7522
+ 5 6357
= 24485 8
refl 24484
law 24487
subst 24486 7522 2796 7529 24488
= 21490 15079
spec 22 17 4110
spec 24490 51 24491
subst 24481 24484 24482 24489 24492
subst 24481 24482 24474 24483 24493
s 42
= 1 24480
+ 42 0
s 24497
+ 629 0
s 24499
= 24500 198
add0 42
law 24502
refl 24498
law 24504
subst 24501 24497 42 24503 24505
addS 42 0
law 24507
subst 24481 24498 24495 24506 24508
refl 24479
law 24510
subst 24496 24479 24495 24509 24511
= 24476 198
refl 24475
law 24514
subst 24513 25 42 21086 24515
subst 24478 24495 24479 24512 24516
subst 24478 24479 24474 24494 24517
subst 24477 24475 24474 24518 24515
+ 6328 5
= 24520 1
+ 51 140
= 24522 221
refl 17244
law 24524
subst 24523 25 42 21086 24525
spec 8353 1 8354
subst 24521 17244 24474 24526 24527
= 24470 13
refl 174
law 24530
subst 24529 173 2796 8413 24531
subst 24473 17243 24474 24528 24532
subst 24473 24474 24475 24519 24533
subst 24471 25 5 24472 24534
mp 175 24469 24535
intro 24536
mp 5231 2385 24537
intro 24538
gen 24539
mp 112 2385 24540
intro 24541
dne 24542
intro 24543
gen 24544
gen 24545
mp 181 24468 24546
intro 24547
spec 135 1 2385
+ 118 5
= 24550 18
= 7537 118
= 7536 117
imp 24552 24553
= 12614 8
= 12613 5
imp 24555 24556
all 24557
spec 40 118 2385
spec 24558 17 24559
spec 24554 5 24560
+ 7536 17
= 24562 1
+ 1 629
+ 138 5
= 1 24565
= 24565 1
+ 567 5
= 24568 1
+ 5 7526
spec 32 117 15097
+ 17 7536
= 24572 25
refl 15079
law 24574
subst 24573 118 7526 24261 24575
+ 17 133
= 21499 24577
spec 14758 117 14759
spec 24578 1 24579
subst 24569 15079 24570 24576 24580
subst 24569 24570 24564 24571 24581
= 24565 13
refl 164
law 24584
subst 24583 140 629 21368 24585
subst 24567 21490 24564 24582 24586
subst 24566 164 24564 24587 24585
+ 7526 5
+ 21415 17
= 24590 1
+ 1 140
+ 5 138
= 24593 8
refl 24592
law 24595
subst 24594 140 629 21368 24596
+ 21415 1
= 24598 7516
spec 22 117 4110
spec 24599 5 24600
subst 24591 24592 24564 24597 24601
= 24562 42
refl 24550
law 24604
subst 24603 118 7526 24261 24605
subst 24563 24589 24564 24602 24606
subst 24563 24564 164 24588 24607
subst 24563 164 18 2385 24608
mp 24551 24561 24609
mp 119 24549 24610
intro 24611
mp 137 2385 24612
intro 24613
gen 24614
mp 167 2385 24615
intro 24616
dne 24617
intro 24618
gen 24619
gen 24620
gen 24621
mp 172 24548 24622
intro 24623
= 6269 151
imp 24625 89
all 24626
imp 24627 89
= 6281 1653
imp 24629 89
all 24630
imp 24631 89
+ 6177 450
+ 1653 24633
= 24634 151
spec 24630 24633 2385
+ 1779 64
+ 6129 24637
= 24638 1573
= 1 14649
refl 1130
law 24641
subst 24640 1130 132 2385 24642
subst 2394 132 1130 24643 13951
* 14649 5
+ 1779 24645
+ 6129 24646
* 14649 1
= 24647 24648
= 1 7536
refl 118
law 24651
subst 24650 118 17 2385 24652
subst 313 17 118 24653 2873
= 24647 1
+ 6177 1413
+ 9146 24656
+ 64 24657
* 1130 118
* 14649 7536
= 1 24660
= 24660 1
* 21422 7526
+ 17 734
* 24664 21415
= 24665 1
+ 64 6177
+ 9146 1413
+ 24667 24668
+ 4759 1779
+ 1453 9085
+ 24670 24671
= 24672 1
+ 6177 24668
+ 64 24674
+ 1779 24671
+ 4759 24676
= 24677 4787
+ 1779 9227
+ 1453 6182
= 24679 24680
spec 17674 9146 17675
spec 24681 1413 24682
refl 24675
law 24684
subst 24678 24674 24657 24683 24685
+ 24670 1
+ 4759 6182
= 24687 24688
spec 15572 6177 15573
spec 24689 24668 24690
subst 24673 24675 24658 24686 24691
* 5 7526
* 477 7526
+ 24693 24694
* 17 21415
* 734 21415
+ 24696 24697
= 24698 1
+ 24667 24694
+ 24670 24697
= 24701 24687
= 24697 1
+ 571 1653
+ 735 6129
= 24705 1
+ 9146 1653
+ 1453 6129
= 24708 9227
spec 9140 117 9141
refl 24707
law 24711
subst 24709 1653 1413 24710 24712
+ 1 6129
= 24705 24714
refl 24704
law 24716
subst 24715 571 9146 9157 24717
subst 24706 24707 24668 24713 24718
* 734 8
+ 735 737
= 24720 24721
spec 23543 1 23544
spec 24722 117 24723
subst 24703 24704 24668 24719 24724
refl 24700
law 24726
subst 24702 24694 24668 24725 24727
+ 1 24697
= 24698 24729
= 24696 1
+ 59 6177
+ 69 1779
= 24733 6183
refl 24732
law 24735
subst 24734 59 64 5305 24736
spec 14865 1 14866
spec 72 117 24738
subst 24731 24732 24667 24737 24739
refl 24695
law 24741
subst 24730 24693 24667 24740 24742
subst 24699 24700 24669 24728 24743
* 24664 1
+ 70 737
= 24745 24746
* 140 1
+ 315 59
= 24748 24749
all 24750
spec 80 5 2385
spec 24751 477 24752
spec 24747 7526 24753
subst 24666 24695 24669 24744 24754
subst 24666 24669 24658 24692 24755
* 21422 118
* 24664 7536
= 24758 24745
refl 24757
law 24760
subst 24759 118 7526 24261 24761
* 1 7536
= 24660 24763
spec 14951 5 14952
refl 24659
law 24766
subst 24764 1130 21422 24765 24767
subst 24662 24757 24663 24762 24768
subst 24662 24663 24658 24756 24769
subst 24661 24659 24658 24770 24767
+ 9146 6177
+ 64 24772
+ 1413 24773
+ 1453 1779
+ 4759 24775
+ 9085 24776
= 24777 1
+ 1413 24772
+ 64 24779
+ 9085 24775
+ 4759 24781
= 24782 4787
= 24781 1
+ 1413 6177
+ 9146 24785
+ 9085 1779
+ 1453 24787
= 24788 9227
+ 9085 1
+ 1 9085
= 24790 24791
spec 15 1413 2385
spec 24792 6177 24793
refl 24786
law 24795
subst 24789 24785 24656 24794 24796
+ 9085 9227
+ 1453 24790
= 24798 24799
+ 11529 8
+ 11529 1
+ 5 24802
= 24801 24803
all 24804
spec 34 1413 2385
spec 24805 9146 24806
spec 24800 6177 24807
subst 24784 24786 24657 24797 24808
refl 24780
law 24810
subst 24783 24779 24657 24809 24811
+ 9085 4787
+ 4759 24790
= 24813 24814
spec 24805 64 24806
spec 24815 24772 24816
subst 24778 24780 24658 24812 24817
* 1130 1
+ 6177 24819
+ 1413 24820
+ 9085 24646
= 24822 24790
= 24646 1
+ 64 9146
+ 6177 24825
+ 4759 1453
+ 1779 24827
= 24828 1
+ 6177 9146
+ 64 24830
+ 1779 1453
+ 4759 24832
= 24833 4787
spec 6184 9146 6185
refl 24831
law 24836
subst 24834 24830 24772 24835 24837
+ 1779 4787
= 24839 24688
spec 17674 64 17675
spec 24840 9146 24841
subst 24829 24831 24773 24838 24842
= 24646 6182
= 24645 1
* 21422 1
* 24664 5
= 24847 1
+ 59 571
+ 69 735
= 24850 1
+ 64 571
+ 4759 735
= 24853 4787
refl 24852
law 24855
subst 24854 571 9146 9157 24856
= 24850 15305
refl 24849
law 24859
subst 24858 59 64 5305 24860
subst 24851 24852 24825 24857 24861
spec 24747 1 24753
subst 24848 24849 24825 24862 24863
= 24645 64
refl 24819
law 24866
subst 24865 1130 21422 24765 24867
subst 24845 24846 24825 24864 24868
refl 24820
law 24870
subst 24844 24819 24825 24869 24871
subst 24824 24826 24773 24843 24872
refl 24821
law 24874
subst 24823 24820 24773 24873 24875
+ 1 24646
= 24647 24877
+ 1653 24820
refl 24879
law 24880
subst 24878 1653 1413 24710 24881
subst 24655 24821 24774 24876 24882
subst 24655 24774 24658 24818 24883
subst 24655 24658 24659 24771 24884
subst 24649 118 17 24654 24885
subst 24639 1130 132 24644 24886
mp 24635 24636 24887
intro 24888
mp 24632 2385 24889
intro 24890
gen 24891
mp 121 2385 24892
intro 24893
dne 24894
mp 24628 2385 24895
intro 24896
gen 24897
mp 136 2385 24898
intro 24899
dne 24900
intro 24901
intro 24902
gen 24903
gen 24904
gen 24905
gen 24906
mp 163 24624 24907
intro 24908
+ 10059 1
= 24910 138
imp 24911 89
all 24912
imp 24913 89
+ 1656 1
= 24915 10059
imp 24916 89
all 24917
imp 24918 89
+ 10059 8
= 24920 138
spec 24917 8 2385
+ 1656 18
= 24923 7526
= 24923 21605
= 24923 1
+ 5 10094
+ 1 24927
+ 1130 118
+ 14649 7536
= 1 24930
= 24930 1
+ 21422 7526
+ 24664 21415
= 24934 1
+ 1 10094
+ 5 24936
spec 32 10094 15097
+ 477 7526
+ 5 24939
+ 734 21415
+ 17 24941
= 24942 25
= 24941 1
+ 1 10059
+ 5 1656
= 24946 8
spec 14951 117 14952
refl 24945
law 24949
subst 24947 10059 10094 24948 24950
+ 1165 8
+ 5 11016
= 24952 24953
all 24954
spec 34 477 2385
spec 24955 1 24956
spec 10081 117 24957
subst 24944 24945 24936 24951 24958
refl 24940
law 24960
subst 24943 24939 24936 24959 24961
+ 24664 1
+ 17 5549
= 24963 24964
spec 14758 477 14759
spec 24965 7526 24966
subst 24935 24940 24937 24962 24967
subst 24935 24937 24928 24938 24968
+ 21422 118
+ 24664 7536
= 24971 24963
refl 24970
law 24973
subst 24972 118 7526 24261 24974
+ 1 7536
= 24930 24976
refl 24929
law 24978
subst 24977 1130 21422 24765 24979
subst 24932 24970 24933 24975 24980
subst 24932 24933 24928 24969 24981
subst 24931 24929 24928 24982 24979
+ 10094 13
+ 21915 14807
= 24985 1
+ 1 21422
+ 117 24987
+ 5 24664
+ 132 24989
= 24990 1
+ 117 21422
+ 1 24992
+ 132 24664
+ 5 24994
= 24995 8
+ 132 25
= 24997 24577
spec 15233 5 15234
spec 24998 477 24999
refl 24993
law 25001
subst 24996 24992 24927 25000 25002
spec 7517 21422 15241
subst 24991 24993 24928 25003 25004
+ 477 13
+ 117 25006
+ 734 14807
+ 132 25008
= 25009 133
= 25008 1
+ 1 1130
+ 5 14649
= 25013 8
refl 25012
law 25015
subst 25014 1130 21422 24765 25016
spec 10081 5 24957
subst 25011 25012 24987 25017 25018
refl 25007
law 25020
subst 25010 25006 24987 25019 25021
+ 21915 1
+ 132 5549
= 25023 25024
= 23302 15230
all 25026
spec 23 117 2385
spec 25027 477 25028
spec 25025 13 25029
subst 24986 25007 24988 25022 25030
subst 24986 24988 24928 25005 25031
+ 10094 8
+ 21915 18
= 25034 25023
refl 25033
law 25036
subst 25035 8 13 15039 25037
+ 1 18
= 24923 25039
refl 24920
law 25041
subst 25040 10059 10094 24948 25042
subst 24926 25033 24984 25038 25043
subst 24926 24984 24928 25032 25044
subst 24926 24928 24929 24983 25045
subst 24925 118 17 24654 25046
subst 24924 1130 132 24644 25047
mp 24921 24922 25048
intro 25049
mp 24919 2385 25050
intro 25051
gen 25052
mp 121 2385 25053
intro 25054
dne 25055
mp 24914 2385 25056
intro 25057
gen 25058
mp 136 2385 25059
intro 25060
dne 25061
intro 25062
intro 25063
gen 25064
gen 25065
gen 25066
gen 25067
mp 150 24909 25068
intro 25069
= 7515 17
spec 5441 8 2385
+ 477 18
= 25073 1
= 25073 13
= 1 12613
subst 25076 7536 117 2385 12751
refl 117
law 25078
subst 2270 117 7536 25077 25079
+ 1 21415
+ 12613 5
= 1 25082
= 25082 1
+ 12938 5
= 25085 1
+ 5 6358
spec 32 132 15097
+ 17 1130
= 25089 25
spec 9310 1 9311
refl 7516
law 25092
subst 25090 133 6358 25091 25093
+ 17 5439
= 21511 25095
spec 14758 132 14759
spec 25096 1 25097
subst 25086 7516 25087 25094 25098
subst 25086 25087 25081 25088 25099
= 25082 13
spec 9310 5 9311
refl 7537
law 25103
subst 25101 7536 21415 25102 25104
subst 25084 24598 25081 25100 25105
subst 25083 7537 25081 25106 25104
+ 132 13
+ 477 14807
= 25109 1
+ 5 12613
= 25111 8
refl 24976
law 25113
subst 25112 7536 21415 25102 25114
spec 10082 1 10083
spec 15232 5 25116
subst 25110 24976 25081 25115 25117
= 25073 5439
refl 7515
law 25120
subst 25119 8 13 15039 25121
subst 25074 25108 25081 25118 25122
subst 25074 25081 7537 25107 25123
subst 25075 7536 117 25080 25124
subst 25074 118 17 24654 25125
mp 25071 25072 25126
intro 25127
mp 5443 2385 25128
intro 25129
gen 25130
mp 121 2385 25131
intro 25132
dne 25133
mp 14325 2385 25134
intro 25135
gen 25136
mp 121 2385 25137
intro 25138
dne 25139
intro 25140
intro 25141
gen 25142
gen 25143
gen 25144
mp 131 25070 25145
intro 25146
= 6019 1
spec 111 0 2385
= 8399 1
subst 25150 5 1 2385 17256
mp 25148 25149 25151
intro 25152
intro 25153
gen 25154
gen 25155
mp 116 25147 25156
intro 25157
= 3222 198
spec 105 51 2385
= 1 6
subst 25161 198 221 6040 24406
subst 6017 221 198 25162 4103
mp 25159 25160 25163
intro 25164
gen 25165
mp 108 25158 25166
intro 25167
spec 100 1 2385
mp 3 25169 22413
intro 25170
gen 25171
mp 103 25168 25172
intro 25173
= 3112 1
spec 95 0 2385
mp 25175 25176 6023
intro 25177
gen 25178
mp 98 25174 25179
intro 25180
= 8077 0
spec 90 0 2385
mul0 1
law 25184
mp 25182 25183 25185
intro 25186
gen 25187
mp 93 25181 25188
intro 25189
* 69 198
* 5 198
* 17 25192
= 25191 25193
imp 84 25194
all 25195
* 59 0
* 5 8077
= 25197 25198
ind 84
* 69 0
= 25201 1
= 4753 70
= 1 20330
refl 8077
law 25205
subst 25204 8077 0 25185 25206
refl 20330
law 25208
subst 25203 0 8077 25207 25209
= 1 4753
subst 25211 20330 0 20338 25209
subst 2842 20330 25198 25210 25212
mul0 59
law 25214
subst 25202 0 25198 25213 25215
mp 25199 25200 25216
* 281 6
= 25218 1
+ 82 69
* 281 5
+ 25221 281
= 25222 1
+ 83 69
+ 17896 281
= 25225 1
+ 59 5
* 17 25227
+ 69 17
* 117 25229
= 25230 315
* 17 6
= 1 25232
mulS 5 1
law 25234
refl 25192
law 25236
subst 25233 25192 25227 25235 25237
refl 25228
law 25239
subst 25231 25227 25192 25238 25240
= 1 25230
* 117 256
+ 17896 315
= 25243 25244
spec 9234 59 9235
spec 25245 5 25246
subst 25242 25228 25224 25247 25240
subst 25226 25228 25193 25241 25248
= 25222 17045
refl 25220
law 25251
subst 25250 82 83 2385 25252
subst 25223 25224 25193 25249 25253
mulS 69 1
law 25255
subst 25219 25220 25193 25254 25256
intro 25257
gen 25258
mp 25196 25217 25259
gen 25260
gen 25261
mp 87 25190 25262
intro 25263
* 602 5
= 25265 1
* 1 18
* 5 602
= 25268 1
+ 5302 64
+ 6177 4759
= 25271 1
+ 70 64
+ 153 4759
= 25274 22087
spec 66 1 2385
spec 65 5 25276
refl 25273
law 25278
subst 25275 64 59 25277 25279
= 25271 4760
spec 65 17 25276
refl 25270
law 25283
subst 25281 5302 70 25282 25284
subst 25272 25273 77 25280 25285
* 5 118
+ 6177 59
= 25287 25288
spec 73 17 6692
spec 25289 5 25290
subst 25269 25270 77 25286 25291
* 602 1
* 1 602
= 25293 25294
spec 66 18 2385
spec 25295 1 25296
subst 25266 25267 77 25292 25297
gen 25298
gen 25299
gen 25300
mp 81 25264 25301
intro 25302
* 17 24429
* 17 198
+ 69 25305
= 25304 25306
imp 72 25307
all 25308
* 5 3112
+ 59 20330
= 25310 25311
ind 72
* 17 6019
= 25314 1
= 69 1
+ 59 0
+ 69 0
= 25318 256
refl 25317
law 25320
subst 25319 0 20330 25212 25321
= 1 25318
add0 59
law 25324
subst 25323 25317 59 25325 25321
subst 25316 25317 25311 25322 25326
= 25314 70
refl 25310
law 25329
subst 25328 3112 1 6023 25330
subst 25315 59 25311 25327 25331
mp 25312 25313 25332
* 117 24443
= 25334 1
* 17 9
s 18
* 117 25337
= 25338 1
+ 68 17
* 117 18
+ 25341 117
= 25342 1
+ 71 17
+ 281 153
+ 25345 117
= 25346 1
+ 70 17
+ 69 25348
+ 153 117
+ 281 25350
= 25351 282
* 117 6
= 1 25353
mulS 17 1
law 25355
refl 25305
law 25357
subst 25354 25305 25348 25356 25358
refl 25349
law 25360
subst 25352 25348 25305 25359 25361
+ 25345 1
+ 281 22087
= 25363 25364
+ 22453 1
+ 503 8
= 25366 25367
all 25368
spec 23 69 2385
spec 25369 70 25370
spec 25365 17 25371
subst 25347 25349 25306 25362 25372
= 25342 7526
refl 25340
law 25375
subst 25374 68 71 2385 25376
subst 25343 25344 25306 25373 25377
mulS 17 8
law 25379
subst 25339 25340 25306 25378 25380
= 25334 315
addS 5 1
law 25383
refl 25304
law 25385
subst 25382 24429 9 25384 25386
subst 25335 25336 25306 25381 25387
intro 25388
gen 25389
mp 25309 25333 25390
gen 25391
gen 25392
mp 75 25303 25393
intro 25394
= 25192 8754
imp 65 25396
all 25397
= 8077 48
ind 65
= 20330 1
subst 5852 48 0 5851 5854
subst 25401 0 48 25402 25185
mp 25399 25400 25403
= 25232 1
= 25229 1
+ 64 5
* 6 17
= 1 25408
spec 62 1 2385
spec 61 5 25410
refl 8754
law 25412
subst 25409 8754 25407 25411 25413
= 25229 42
refl 25227
law 25416
subst 25415 59 64 2385 25417
subst 25406 25407 8754 25414 25418
subst 25405 25227 8754 25419 25235
intro 25420
gen 25421
mp 25398 25404 25422
gen 25423
mp 67 25395 25424
intro 25425
* 6 198
+ 25192 198
= 25427 25428
imp 61 25429
all 25430
+ 8077 0
= 8752 25432
ind 61
= 24059 1
= 1 20331
add0 8077
law 25437
refl 25432
law 25439
subst 25436 25432 8077 25438 25440
subst 2842 8077 25432 25441 25207
subst 25435 0 25432 25442 24063
mp 25433 25434 25443
* 173 6
= 25445 1
+ 17482 173
= 25447 1
+ 60 6
+ 69 5
+ 25450 173
= 25451 1
+ 60 5
s 25453
+ 25450 17
s 25455
= 25456 1
+ 25227 1
s 25458
+ 25229 5
s 25460
= 25461 1
+ 25227 198
+ 25229 6
= 25464 24431
refl 25463
law 25466
subst 25465 25227 25192 25238 25467
= 1 25464
addS 25227 1
law 25470
subst 25469 25463 25459 25471 25467
subst 25462 25463 25428 25468 25472
= 25456 198
+ 25450 1
+ 256 5
= 25475 25476
+ 1100 1
+ 282 5
= 25478 25479
all 25480
spec 29 59 2385
spec 25481 1 25482
spec 25477 5 25483
refl 25454
law 25485
subst 25474 25453 25458 25484 25486
subst 25457 25459 25428 25473 25487
addS 60 5
law 25489
subst 25452 25454 25428 25488 25490
= 25447 24435
subst 25492 58 60 2385 24176
subst 25448 25449 25428 25491 25493
mulS 6 1
law 25495
subst 25446 24174 25428 25494 25496
intro 25497
gen 25498
mp 25431 25444 25499
gen 25500
mp 63 25426 25501
intro 25502
* 51 198
= 25504 198
imp 56 25505
all 25506
* 51 0
= 25508 0
ind 56
mul0 51
law 25511
mp 25509 25510 25512
* 51 6
= 25514 1
+ 55 51
+ 876 51
= 25517 1
+ 55 0
s 25519
+ 876 0
s 25521
= 25522 1
subst 6033 55 1 2385 6035
= 25522 198
add0 55
law 25526
refl 25520
law 25528
subst 25525 25519 55 25527 25529
subst 25523 6005 198 25524 25530
addS 55 0
law 25532
subst 25518 25520 198 25531 25533
mulS 51 1
law 25535
subst 25515 25516 198 25534 25536
intro 25537
gen 25538
mp 25507 25513 25539
mp 57 25503 25540
intro 25541
= 2316 1
+ 8077 1
+ 20330 5
= 25545 1
= 25545 13
refl 25544
law 25548
subst 25547 8077 0 25185 25549
subst 25546 2 1 22413 25550
mulS 1 0
law 25552
subst 25543 25544 1 25551 25553
gen 25554
mp 54 25542 25555
intro 25556
* 0 198
= 25558 0
imp 49 25559
all 25560
= 1970 0
ind 49
mp 25562 25563 6837
* 0 6
= 25565 1
+ 48 0
+ 681 0
= 25568 1
add0 48
law 25570
subst 25569 48 0 2385 25571
mulS 0 1
law 25573
subst 25566 25567 0 25572 25574
intro 25575
gen 25576
mp 25561 25564 25577
mp 50 25557 25578
intro 25579
= 118 25
imp 25581 10657
= 133 8
imp 25583 20427
all 25584
spec 40 17 2385
spec 25585 5 25586
spec 25582 1 25587
= 629 1
spec 14 5 4102
subst 25589 13 8 25590 2385
subst 21689 42 8 25591 21086
mp 36 25588 25592
intro 25593
gen 25594
gen 25595
gen 25596
mp 47 25580 25597
intro 25598
+ 17 198
= 25600 24429
imp 25601 37
imp 38 25602
all 25603
= 6019 3112
imp 25605 109
ind 38
subst 25150 3112 1 6023 2385
subst 519 6019 1 25608 21790
intro 25609
mp 25606 25607 25610
= 24475 9
inj 25 8
law 25613
+ 117 6
= 25615 1
subst 25616 24429 9 25384 2385
= 1 25615
addS 17 1
law 25619
refl 25600
law 25621
subst 25618 25600 24475 25620 25622
subst 24478 25600 9 25617 25623
mp 25612 25614 25624
mp 36 2385 25625
intro 25626
intro 25627
gen 25628
mp 25604 25611 25629
gen 25630
gen 25631
mp 41 25599 25632
intro 25633
+ 117 18
= 25635 1
+ 602 5
= 25637 1
+ 14807 1
= 619 15494
spec 14758 17 14759
spec 25640 1 25641
= 25637 13
refl 19
law 25644
subst 25643 18 14807 21476 25645
subst 25638 25639 31 25642 25646
= 1 25637
+ 602 1
= 25649 15493
spec 7539 5 7540
spec 25650 1 25651
subst 25648 19 20 25652 25645
subst 25636 19 31 25647 25653
gen 25654
gen 25655
gen 25656
mp 35 25634 25657
intro 25658
+ 17 13
+ 140 17
= 1 25661
spec 7539 1 7540
spec 14757 5 25663
refl 26
law 25665
subst 25662 26 25660 25664 25666
= 25635 118
refl 20
law 25669
subst 25668 8 13 15039 25670
subst 25636 25660 26 25667 25671
subst 25638 20 26 25672 25652
gen 25673
gen 25674
gen 25675
mp 30 25659 25676
intro 25677
+ 18 198
+ 17 24429
= 25679 25680
imp 21 25681
all 25682
+ 8 0
+ 5 3112
= 25684 25685
ind 21
+ 18 0
= 25688 1
= 18 25
= 1 6019
refl 3112
law 25692
subst 25691 3112 1 6023 25693
subst 25690 1 3112 25694 21792
add0 8
law 25696
subst 25689 8 25685 25695 25697
mp 25686 25687 25698
+ 602 6
= 25700 1
s 19
s 25637
= 25703 1
s 20
s 25635
= 25706 1
+ 17 9
+ 117 25337
= 25709 118
= 1 24443
subst 25711 24429 9 25384 24452
refl 25708
law 25713
subst 25710 9 24429 25712 25714
= 1 25709
addS 17 8
law 25717
subst 25716 25708 25705 25718 25714
subst 25707 25708 25680 25715 25719
= 25703 198
refl 25702
law 25722
subst 25721 19 20 2385 25723
subst 25704 25705 25680 25720 25724
addS 18 1
law 25726
subst 25701 25702 25680 25725 25727
intro 25728
gen 25729
mp 25683 25699 25730
gen 25731
gen 25732
mp 24 25678 25733
intro 25734
= 24429 17227
imp 14 25736
all 25737
= 3112 2
ind 14
= 1 23292
refl 2
law 25742
subst 25741 2 1 22413 25743
subst 25148 1 2 25744 6023
mp 25739 25740 25745
= 25337 1
s 13
= 1 17230
spec 11 1 2385
spec 10 5 25750
subst 25749 17227 25748 25751 17276
= 25337 198
refl 9
law 25754
subst 25753 8 13 2385 25755
subst 25747 25748 17227 25752 25756
subst 24444 9 17227 25757 25384
intro 25758
gen 25759
mp 25738 25746 25760
gen 25761
mp 16 25735 25762
intro 25763
+ 6 198
s 24429
= 25765 25766
imp 10 25767
all 25768
+ 198 0
= 25770 6018
ind 10
+ 6 0
= 25773 1
subst 24384 1 3112 25694 24406
add0 198
law 25776
subst 25774 198 6018 25775 25777
mp 25771 25772 25778
+ 173 6
= 25780 1
s 7
s 17233
= 25783 1
s 9
s 25337
= 25786 198
refl 25785
law 25788
subst 25787 9 24429 25712 25789
= 25783 198
refl 25782
law 25792
subst 25791 7 9 2385 25793
subst 25784 25785 25766 25790 25794
addS 6 1
law 25796
subst 25781 25782 25766 25795 25797
intro 25798
gen 25799
mp 25769 25779 25800
gen 25801
mp 12 25764 25802
intro 25803
+ 0 198
= 25805 198
imp 3 25806
all 25807
= 6832 0
ind 3
mp 25809 25810 6834
+ 0 6
= 25812 1
s 2
s 23292
= 25815 198
refl 25814
law 25817
subst 25816 2 1 2385 25818
addS 0 1
law 25820
subst 25813 25814 198 25819 25821
intro 25822
gen 25823
mp 25808 25811 25824
mp 4 25804 25825"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + (n1 * n4)) = (0 + (n1 * n5))) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1)))) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n0 + (n1 * n5)) = (0 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((Nat.succ 0) + n2) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = (n2 + (n1 * n6))) → False)) → False) → False)) → False) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6))) → False)) → False) → False)) → False)))))))))))) → False)) → False) → False)) → False) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((Nat.succ n1) = n0) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False)) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + (n1 * n4)) = (0 + (n1 * n5))))) → False) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n1))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n1 * n5)) = (n0 + (n1 * n6)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n1)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n1))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n0 + (n1 * n5)) = (0 + (n1 * n6))))) → False) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((Nat.succ 0) + n2) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n5) = n1))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = (n2 + (n1 * n6))))) → False) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n1 * n5)) = ((Nat.succ 0) + (n1 * n6)))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((Nat.succ n1) = n0) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False)) ∧ (((∃ n4 : Nat, (∃ n5 : Nat, ((n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ (Nat.succ (Nat.succ 0))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))) → False) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n4 * n4) + (n0 * n5)) = (n1 + (n0 * n6))))))))))))))))) :=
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
