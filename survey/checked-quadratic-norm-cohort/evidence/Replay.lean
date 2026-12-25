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
  peanis_table% "v n5
* 0 0
v n4
* 2 2
+ 1 3
v n2
v n1
* 5 6
v n3
v n0
* 8 9
+ 7 10
* 11 6
* 8 6
* 5 9
+ 13 14
* 15 9
+ 12 16
+ 4 17
* 2 0
* 0 2
+ 19 20
* 11 9
* 15 6
+ 22 23
+ 21 24
+ 18 25
+ 23 22
+ 21 27
+ 16 12
+ 4 29
+ 28 30
= 26 31
all 32
all 33
all 34
all 35
all 36
all 37
z
+ 14 13
* 9 8
* 6 5
+ 41 42
+ 40 43
+ 39 44
+ 10 7
* 6 8
* 9 5
+ 47 48
+ 46 49
+ 39 50
= 45 51
all 52
all 53
all 54
all 55
+ 3 1
* 40 9
* 46 6
+ 58 59
+ 57 60
+ 61 28
+ 20 19
* 46 9
* 40 6
+ 64 65
+ 63 66
+ 67 18
= 62 68
all 69
all 70
all 71
all 72
all 73
all 74
+ 4 60
+ 76 28
+ 21 66
+ 78 18
= 77 79
all 80
all 81
all 82
all 83
all 84
all 85
* 39 39
+ 87 87
* 9 39
* 6 39
+ 89 90
* 91 39
+ 90 89
* 93 39
+ 92 94
+ 88 95
+ 96 39
+ 94 92
+ 88 98
+ 99 39
= 97 100
all 101
all 102
s 39
* 104 104
+ 105 87
+ 106 95
+ 107 39
* 39 104
* 104 39
+ 109 110
+ 111 98
+ 112 104
= 108 113
all 114
all 115
* 8 8
* 5 5
+ 117 118
+ 119 95
* 5 8
* 8 5
+ 121 122
+ 120 123
+ 123 98
+ 125 119
= 124 126
all 127
all 128
all 129
all 130
+ 30 28
+ 25 18
= 132 133
all 134
all 135
all 136
all 137
all 138
all 139
+ 50 39
+ 44 39
= 141 142
all 143
all 144
all 145
all 146
bot
imp 147 148
imp 140 149
imp 150 148
imp 151 148
imp 131 152
imp 153 148
imp 154 148
imp 131 155
imp 156 148
imp 157 148
imp 116 158
imp 159 148
imp 160 148
imp 103 161
imp 162 148
imp 163 148
imp 86 164
imp 165 148
imp 166 148
imp 75 167
imp 168 148
imp 169 148
imp 56 170
imp 171 148
imp 172 148
imp 38 173
imp 174 148"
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
* 0 1
= 36 0
all 37
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
v n5
* 73 73
v n4
* 75 75
+ 74 76
v n3
* 78 1
+ 54 79
* 80 5
* 78 5
+ 82 55
* 83 1
+ 81 84
+ 77 85
* 75 73
* 73 75
+ 87 88
* 80 1
* 83 5
+ 90 91
+ 89 92
+ 86 93
+ 91 90
+ 89 95
+ 84 81
+ 77 97
+ 96 98
= 94 99
all 100
all 101
all 102
all 103
all 104
all 105
+ 55 82
* 1 78
* 5 17
+ 108 109
+ 107 110
+ 0 111
+ 79 54
* 5 78
* 1 17
+ 114 115
+ 113 116
+ 0 117
= 112 118
all 119
all 120
all 121
all 122
+ 76 74
* 107 1
* 113 5
+ 125 126
+ 124 127
+ 128 96
+ 88 87
* 113 1
* 107 5
+ 131 132
+ 130 133
+ 134 86
= 129 135
all 136
all 137
all 138
all 139
all 140
all 141
+ 77 127
+ 143 96
+ 89 133
+ 145 86
= 144 146
all 147
all 148
all 149
all 150
all 151
all 152
* 0 0
+ 154 154
* 1 0
* 5 0
+ 156 157
* 158 0
+ 157 156
* 160 0
+ 159 161
+ 155 162
+ 163 0
+ 161 159
+ 155 165
+ 166 0
= 164 167
all 168
all 169
* 39 39
+ 171 154
+ 172 162
+ 173 0
* 0 39
* 39 0
+ 175 176
+ 177 165
+ 178 39
= 174 179
all 180
all 181
* 78 78
* 17 17
+ 183 184
+ 185 162
* 17 78
* 78 17
+ 187 188
+ 186 189
+ 189 165
+ 191 185
= 190 192
all 193
all 194
all 195
all 196
+ 98 96
+ 93 86
= 198 199
all 200
all 201
all 202
all 203
all 204
all 205
+ 117 0
+ 111 0
= 207 208
all 209
all 210
all 211
all 212
bot
imp 213 214
imp 206 215
imp 216 214
imp 217 214
imp 197 218
imp 219 214
imp 220 214
imp 197 221
imp 222 214
imp 223 214
imp 182 224
imp 225 214
imp 226 214
imp 170 227
imp 228 214
imp 229 214
imp 153 230
imp 231 214
imp 232 214
imp 142 233
imp 234 214
imp 235 214
imp 123 236
imp 237 214
hyp
mp 106 239 239
mp 123 239 239
mp 142 239 239
mp 153 239 239
mp 170 239 239
mp 182 239 239
mp 197 239 239
mp 206 239 239
mp 213 247 239
intro 248
mp 217 246 249
intro 250
mp 220 246 251
intro 252
mp 223 245 253
intro 254
mp 226 244 255
intro 256
mp 229 243 257
intro 258
mp 232 242 259
intro 260
mp 235 241 261
intro 262
mp 238 240 263
intro 264
intro 265
* 75 5
+ 267 188
* 17 75
+ 269 114
+ 268 270
+ 271 0
= 272 1
+ 109 114
+ 108 274
+ 115 275
* 75 17
+ 82 277
* 5 75
+ 279 187
+ 278 280
+ 281 0
= 1 282
= 282 1
+ 276 0
add0 276
law 286
+ 1 0
= 282 288
= 281 1
+ 115 114
+ 291 110
+ 114 269
+ 293 280
= 294 1
+ 114 110
+ 115 296
+ 269 280
+ 114 298
+ 114 1
= 299 300
= 298 1
+ 114 109
+ 108 303
+ 269 187
+ 279 305
+ 279 1
= 306 307
+ 269 1
+ 1 269
= 309 310
spec 15 114 239
spec 311 109 312
refl 304
law 314
subst 308 303 274 313 315
+ 269 307
+ 279 309
= 317 318
* 78 73
+ 320 8
+ 320 1
+ 5 322
= 321 323
all 324
spec 34 114 239
spec 325 108 326
spec 319 109 327
subst 302 304 275 316 328
refl 297
law 330
subst 301 296 275 329 331
+ 293 1
+ 114 309
= 333 334
+ 269 5
+ 336 1
+ 269 8
= 337 338
all 339
spec 23 115 239
spec 340 114 341
spec 335 110 342
subst 295 297 276 332 343
+ 1 280
= 281 345
= 278 1
+ 115 82
+ 114 277
= 349 300
* 75 1
* 1 75
= 351 352
spec 51 78 239
spec 353 5 354
refl 348
law 356
subst 350 82 114 355 357
+ 1 277
= 278 359
= 79 108
spec 51 17 239
spec 361 1 362
refl 107
law 364
subst 360 55 115 363 365
subst 347 348 291 358 366
refl 111
law 368
subst 346 107 291 367 369
subst 290 292 276 344 370
refl 208
law 372
subst 289 111 276 371 373
subst 284 285 276 287 374
subst 283 208 276 375 373
= 272 288
= 271 1
+ 110 291
+ 280 293
= 380 1
+ 115 274
+ 108 382
+ 279 300
+ 114 307
= 384 385
* 17 73
+ 387 8
+ 387 1
+ 5 389
= 388 390
all 391
spec 34 108 239
spec 392 115 393
spec 386 274 394
+ 109 291
+ 108 396
+ 187 293
+ 279 398
= 399 307
+ 187 300
+ 187 1
+ 114 402
= 401 403
* 78 75
+ 405 8
+ 405 1
+ 5 407
= 406 408
all 409
spec 34 109 239
spec 410 115 411
spec 404 114 412
refl 397
law 414
subst 400 396 382 413 415
+ 280 1
+ 279 402
= 417 418
+ 387 5
+ 420 1
= 421 388
all 422
spec 23 108 239
spec 423 109 424
spec 419 291 425
subst 381 397 383 416 426
subst 381 383 276 395 427
+ 110 116
+ 280 270
= 430 417
spec 311 115 312
refl 429
law 433
subst 431 116 291 432 434
+ 1 270
= 271 436
= 268 1
+ 108 54
+ 279 188
= 440 307
spec 361 5 362
refl 439
law 443
subst 441 54 109 442 444
+ 1 188
= 268 446
spec 353 1 354
refl 113
law 449
subst 447 79 108 448 450
subst 438 439 110 445 451
refl 117
law 453
subst 437 113 110 452 454
subst 378 429 379 435 455
subst 378 379 276 428 456
refl 207
law 458
subst 377 117 276 457 459
subst 273 285 276 287 460
subst 273 276 208 376 461
gen 462
gen 463
gen 464
gen 465
mp 213 266 466
intro 467
v n6
* 469 469
+ 470 74
+ 277 82
* 472 5
+ 188 267
* 474 17
+ 473 475
+ 471 476
* 73 469
* 469 73
+ 478 479
* 472 17
* 474 5
+ 481 482
+ 480 483
+ 477 484
= 485 1
* 1 115
* 1 108
* 1 109
* 1 114
* 5 109
* 5 114
+ 87 74
+ 87 493
+ 76 494
+ 492 495
+ 491 496
+ 490 497
+ 490 498
+ 489 499
+ 489 500
+ 488 501
+ 487 502
+ 482 481
+ 480 504
+ 475 473
+ 471 506
+ 505 507
= 1 508
= 508 1
+ 87 87
+ 492 511
+ 489 512
+ 489 513
+ 488 514
+ 491 124
+ 490 516
+ 490 517
+ 487 518
+ 515 519
* 5 279
* 5 187
* 17 269
+ 478 478
+ 523 524
+ 522 525
+ 522 526
+ 521 527
* 5 269
* 17 187
+ 74 470
+ 530 531
+ 529 532
+ 529 533
+ 492 534
+ 528 535
= 536 1
+ 487 501
+ 488 538
+ 492 1
+ 521 540
+ 521 1
+ 492 542
= 541 543
* 17 387
+ 545 8
+ 545 1
+ 5 547
= 546 548
all 549
spec 34 488 239
spec 550 487 551
spec 544 501 552
+ 514 519
+ 488 554
+ 527 535
+ 521 556
= 557 542
= 556 1
+ 487 500
+ 489 560
+ 522 540
+ 522 1
+ 492 563
= 562 564
* 17 405
+ 566 8
+ 566 1
+ 5 568
= 567 569
all 570
spec 34 489 239
spec 571 487 572
spec 565 500 573
+ 513 519
+ 489 575
+ 526 535
+ 522 577
= 578 563
= 577 1
+ 487 499
+ 489 581
spec 565 499 573
+ 512 519
+ 489 584
+ 525 535
+ 522 586
= 587 563
= 586 1
+ 491 495
+ 490 590
+ 490 591
+ 487 592
+ 492 593
+ 478 470
+ 478 595
+ 74 596
+ 530 597
+ 529 598
+ 529 599
+ 492 600
+ 523 601
= 602 1
+ 492 592
+ 487 604
+ 523 600
+ 492 606
= 607 540
= 606 1
+ 492 591
+ 490 610
+ 523 599
+ 529 612
+ 529 1
= 613 614
= 612 1
+ 492 590
+ 490 617
+ 523 598
+ 529 619
= 620 614
+ 530 1
+ 523 622
+ 523 1
+ 530 624
= 623 625
* 78 320
+ 627 8
+ 627 1
+ 5 629
= 628 630
all 631
spec 34 492 239
spec 632 491 633
spec 626 495 634
refl 618
law 636
subst 621 617 497 635 637
+ 523 614
+ 529 624
= 639 640
spec 632 490 633
spec 641 590 642
subst 616 618 498 638 643
refl 611
law 645
subst 615 610 498 644 646
spec 641 591 642
subst 609 611 499 647 648
refl 605
law 650
subst 608 604 499 649 651
+ 523 540
+ 492 624
= 653 654
spec 632 487 633
spec 655 592 656
subst 603 605 581 652 657
+ 511 519
+ 492 659
+ 524 535
+ 523 661
= 662 624
= 661 1
+ 76 493
+ 491 665
+ 490 666
+ 490 667
+ 487 668
+ 87 669
+ 74 595
+ 530 671
+ 529 672
+ 529 673
+ 492 674
+ 478 675
= 676 1
+ 87 668
+ 487 678
+ 478 674
+ 492 680
= 681 540
= 680 1
+ 87 667
+ 490 684
+ 478 673
+ 529 686
= 687 614
= 686 1
+ 87 666
+ 490 690
+ 478 672
+ 529 692
= 693 614
= 692 1
+ 87 665
+ 491 696
+ 478 671
+ 530 698
= 699 622
+ 74 1
+ 478 701
+ 478 1
+ 74 703
= 702 704
v n7
* 469 706
+ 707 8
+ 707 1
+ 5 709
= 708 710
all 711
spec 34 87 239
spec 712 76 713
spec 705 493 714
refl 697
law 716
subst 700 696 495 715 717
+ 478 622
+ 530 703
= 719 720
spec 712 491 713
spec 721 665 722
subst 695 697 590 718 723
refl 691
law 725
subst 694 690 590 724 726
+ 478 614
+ 529 703
= 728 729
spec 712 490 713
spec 730 666 731
subst 689 691 591 727 732
refl 685
law 734
subst 688 684 591 733 735
spec 730 667 731
subst 683 685 592 736 737
refl 679
law 739
subst 682 678 592 738 740
+ 478 540
+ 492 703
= 742 743
spec 712 487 713
spec 744 668 745
subst 677 679 593 741 746
+ 87 519
+ 87 748
+ 478 535
+ 478 750
= 751 703
= 750 1
+ 87 518
+ 487 754
+ 478 534
+ 492 756
= 757 540
= 756 1
+ 87 517
+ 490 760
+ 478 533
+ 529 762
= 763 614
= 762 1
+ 87 516
+ 490 766
+ 478 532
+ 529 768
= 769 614
= 768 1
+ 87 124
+ 491 772
+ 478 531
+ 530 774
= 775 622
spec 705 74 714
refl 773
law 778
subst 776 772 665 777 779
spec 721 124 722
subst 771 773 666 780 781
refl 767
law 783
subst 770 766 666 782 784
spec 730 516 731
subst 765 767 667 785 786
refl 761
law 788
subst 764 760 667 787 789
spec 730 517 731
subst 759 761 668 790 791
refl 755
law 793
subst 758 754 668 792 794
spec 744 518 745
subst 753 755 669 795 796
refl 749
law 798
subst 752 748 669 797 799
+ 524 1
+ 478 703
= 801 802
+ 707 5
+ 804 1
= 805 708
all 806
spec 23 87 239
spec 807 87 808
spec 803 519 809
subst 664 749 670 800 810
subst 664 670 593 747 811
refl 660
law 813
subst 663 659 593 812 814
+ 525 1
+ 523 801
= 816 817
+ 627 5
+ 819 1
= 820 628
all 821
spec 23 492 239
spec 822 511 823
spec 818 519 824
subst 589 660 594 815 825
subst 589 594 581 658 826
refl 585
law 828
subst 588 584 581 827 829
+ 526 1
+ 522 816
= 831 832
+ 566 5
+ 834 1
= 835 567
all 836
spec 23 489 239
spec 837 512 838
spec 833 519 839
subst 580 585 582 830 840
subst 580 582 560 583 841
refl 576
law 843
subst 579 575 560 842 844
+ 527 1
+ 522 831
= 846 847
spec 837 513 838
spec 848 519 849
subst 559 576 561 845 850
subst 559 561 538 574 851
refl 555
law 853
subst 558 554 538 852 854
+ 528 1
+ 521 846
= 856 857
+ 545 5
+ 859 1
= 860 546
all 861
spec 23 488 239
spec 862 514 863
spec 858 519 864
subst 537 555 539 855 865
subst 537 539 503 553 866
+ 515 86
+ 528 507
= 869 856
= 507 1
+ 490 491
+ 490 872
+ 487 873
+ 124 874
+ 529 530
+ 529 876
+ 492 877
+ 531 878
= 879 1
+ 491 74
+ 490 881
+ 490 882
+ 487 883
+ 76 884
+ 530 470
+ 529 886
+ 529 887
+ 492 888
+ 74 889
= 890 1
+ 76 883
+ 487 892
+ 74 888
+ 492 894
= 895 540
= 894 1
+ 76 882
+ 490 898
+ 74 887
+ 529 900
= 901 614
= 900 1
+ 76 881
+ 490 904
+ 74 886
+ 529 906
= 907 614
+ 74 622
+ 530 701
= 909 910
+ 470 8
+ 470 1
+ 5 913
= 912 914
all 915
spec 34 76 239
spec 916 491 917
spec 911 74 918
refl 905
law 920
subst 908 904 516 919 921
+ 74 614
+ 529 701
= 923 924
spec 916 490 917
spec 925 881 926
subst 903 905 517 922 927
refl 899
law 929
subst 902 898 517 928 930
spec 925 882 926
subst 897 899 518 931 932
refl 893
law 934
subst 896 892 518 933 935
+ 74 540
+ 492 701
= 937 938
spec 916 487 917
spec 939 883 940
subst 891 893 519 936 941
+ 74 874
+ 76 943
+ 470 878
+ 74 945
= 946 701
= 945 1
+ 74 873
+ 487 949
+ 470 877
+ 492 951
= 952 540
= 951 1
+ 74 872
+ 490 955
+ 470 876
+ 529 957
= 958 614
= 957 1
+ 74 491
+ 490 961
+ 470 530
+ 529 963
= 964 614
+ 1 470
= 913 966
spec 15 74 239
spec 967 491 968
refl 962
law 970
subst 965 961 881 969 971
+ 470 614
+ 529 913
= 973 974
* 706 706
+ 976 8
+ 976 1
+ 5 978
= 977 979
all 980
spec 34 74 239
spec 981 490 982
spec 975 491 983
subst 960 962 882 972 984
refl 956
law 986
subst 959 955 882 985 987
spec 975 872 983
subst 954 956 883 988 989
refl 950
law 991
subst 953 949 883 990 992
+ 470 540
+ 492 913
= 994 995
spec 981 487 982
spec 996 873 997
subst 948 950 884 993 998
refl 944
law 1000
subst 947 943 884 999 1001
+ 531 1
+ 74 913
= 1003 1004
+ 470 5
+ 1006 1
= 1007 912
all 1008
spec 23 76 239
spec 1009 74 1010
spec 1005 874 1011
subst 880 944 885 1002 1012
subst 880 885 519 942 1013
+ 124 85
+ 531 506
= 1016 1003
= 506 1
+ 487 490
+ 872 1019
+ 492 529
+ 876 1021
= 1022 1
+ 487 872
+ 490 1024
+ 529 540
+ 492 614
= 1026 1027
* 17 320
+ 1029 8
+ 1029 1
+ 5 1031
= 1030 1032
all 1033
spec 34 490 239
spec 1034 487 1035
spec 1028 872 1036
+ 491 1019
+ 490 1038
+ 530 1021
+ 529 1040
= 1041 614
= 1040 1
+ 491 490
+ 487 1044
+ 530 529
+ 492 1046
= 1047 540
+ 1 530
= 622 1049
spec 15 491 239
spec 1050 490 1051
refl 1045
law 1053
subst 1048 1044 872 1052 1054
+ 530 540
+ 492 622
= 1056 1057
* 78 405
+ 1059 8
+ 1059 1
+ 5 1061
= 1060 1062
all 1063
spec 34 491 239
spec 1064 487 1065
spec 1058 490 1066
subst 1043 1045 1024 1055 1067
refl 1039
law 1069
subst 1042 1038 1024 1068 1070
+ 876 1
+ 529 622
= 1072 1073
+ 1029 5
+ 1075 1
= 1076 1030
all 1077
spec 23 490 239
spec 1078 491 1079
spec 1074 1019 1080
subst 1023 1039 1025 1071 1081
subst 1023 1025 874 1037 1082
+ 872 84
+ 876 473
= 1085 1072
= 473 1
* 291 1
* 293 5
= 1089 1
* 115 1
* 114 1
+ 1091 1092
* 114 5
* 269 5
+ 1094 1095
= 1096 1
+ 487 1092
+ 492 1095
= 1099 540
= 1095 1
* 5 108
* 17 279
= 1103 1
* 49 78
* 109 1
* 5 55
= 1106 1107
spec 71 1 239
spec 70 5 1109
spec 1108 78 1110
* 44 78
* 54 75
= 1113 352
= 55 115
spec 51 5 239
spec 1115 1 1116
refl 1112
law 1118
subst 1114 44 49 1117 1119
= 1 1113
* 82 1
* 78 44
= 1122 1123
all 1124
spec 71 5 239
spec 1125 1 1126
spec 69 78 1127
subst 1121 1112 1102 1128 1119
subst 1104 1112 1105 1120 1129
subst 1104 1105 490 1111 1130
* 5 79
* 17 267
= 1133 55
refl 1132
law 1135
subst 1134 79 108 448 1136
* 269 1
* 17 351
= 1138 1139
spec 1125 78 1126
spec 1140 1 1141
subst 1101 1132 1102 1137 1142
subst 1101 1102 490 1131 1143
refl 1098
law 1145
subst 1100 1092 490 1144 1146
+ 1 1095
= 1096 1148
= 1094 1
* 1 55
* 5 82
= 1152 44
refl 1151
law 1154
subst 1153 55 115 363 1155
= 1092 1132
spec 70 17 1109
spec 1157 1 1158
subst 1150 1151 487 1156 1159
refl 1093
law 1161
subst 1149 1091 487 1160 1162
subst 1097 1098 1019 1147 1163
* 293 1
+ 1092 1138
= 1165 1166
* 336 1
+ 1138 44
= 1168 1169
all 1170
spec 65 115 239
spec 1171 114 1172
spec 1167 1 1173
subst 1090 1093 1019 1164 1174
= 473 49
= 472 1
+ 114 55
+ 269 82
= 1179 309
refl 1178
law 1181
subst 1180 55 115 363 1182
+ 1 82
= 472 1184
refl 83
law 1186
subst 1185 82 114 355 1187
subst 1177 1178 116 1183 1188
subst 1177 116 291 432 1189
refl 84
law 1191
subst 1176 83 291 1190 1192
subst 1087 1088 1019 1175 1193
refl 1084
law 1195
subst 1086 84 1019 1194 1196
+ 1 473
= 506 1198
= 475 1
* 110 5
* 280 17
= 1202 1
* 108 5
* 109 5
+ 1204 1205
* 279 17
* 187 17
+ 1207 1208
= 1209 1
+ 490 1205
+ 529 1208
= 1212 614
= 1208 1
* 5 54
* 17 188
= 1216 55
refl 1215
law 1218
subst 1217 54 109 442 1219
* 187 1
* 17 79
= 1221 1222
spec 1125 17 1126
spec 1223 5 1224
subst 1214 1215 491 1220 1225
refl 1211
law 1227
subst 1213 1205 491 1226 1228
+ 1 1208
= 1209 1230
= 1207 1
* 1 82
* 5 277
= 1234 44
refl 1233
law 1236
subst 1235 82 114 355 1237
* 279 1
* 5 351
= 1239 1240
spec 70 78 1109
spec 1241 5 1242
subst 1232 1233 490 1238 1243
refl 1206
law 1245
subst 1231 1204 490 1244 1246
subst 1210 1211 872 1229 1247
* 280 1
+ 1239 1221
= 1249 1250
* 420 1
* 387 1
+ 1253 44
= 1252 1254
all 1255
spec 65 108 239
spec 1256 109 1257
spec 1251 5 1258
subst 1203 1206 872 1248 1259
= 475 115
= 474 1
+ 109 108
+ 1 187
= 402 1264
spec 15 109 239
spec 1265 108 1266
+ 109 79
+ 187 267
= 1269 402
refl 1268
law 1271
subst 1270 79 108 448 1272
+ 1 267
= 474 1274
refl 80
law 1276
subst 1275 54 109 442 1277
subst 1262 1268 1263 1273 1278
subst 1262 1263 110 1267 1279
refl 81
law 1281
subst 1261 80 110 1280 1282
subst 1200 1201 872 1260 1283
refl 85
law 1285
subst 1199 81 872 1284 1286
subst 1018 1084 1020 1197 1287
subst 1018 1020 874 1083 1288
refl 1015
law 1290
subst 1017 85 874 1289 1291
+ 1 506
= 507 1293
spec 967 76 968
refl 86
law 1296
subst 1294 77 124 1295 1297
subst 871 1015 875 1292 1298
subst 871 875 519 1014 1299
refl 868
law 1301
subst 870 86 519 1300 1302
+ 1 507
= 508 1304
= 505 1
+ 489 492
+ 489 1307
+ 488 1308
+ 511 1309
+ 522 523
+ 522 1311
+ 521 1312
+ 524 1313
= 1314 1
+ 492 87
+ 489 1316
+ 489 1317
+ 488 1318
+ 87 1319
+ 523 478
+ 522 1321
+ 522 1322
+ 521 1323
+ 478 1324
= 1325 1
+ 87 1318
+ 488 1327
+ 478 1323
+ 521 1329
= 1330 542
= 1329 1
+ 87 1317
+ 489 1333
+ 478 1322
+ 522 1335
= 1336 563
= 1335 1
+ 87 1316
+ 489 1339
+ 478 1321
+ 522 1341
= 1342 563
+ 478 624
+ 523 703
= 1344 1345
spec 712 492 713
spec 1346 87 1347
refl 1340
law 1349
subst 1343 1339 512 1348 1350
+ 478 563
+ 522 703
= 1352 1353
spec 712 489 713
spec 1354 1316 1355
subst 1338 1340 513 1351 1356
refl 1334
law 1358
subst 1337 1333 513 1357 1359
spec 1354 1317 1355
subst 1332 1334 514 1360 1361
refl 1328
law 1363
subst 1331 1327 514 1362 1364
+ 478 542
+ 521 703
= 1366 1367
spec 712 488 713
spec 1368 1318 1369
subst 1326 1328 515 1365 1370
+ 87 1309
+ 87 1372
+ 478 1313
+ 478 1374
= 1375 703
= 1374 1
+ 87 1308
+ 488 1378
+ 478 1312
+ 521 1380
= 1381 542
= 1380 1
+ 87 1307
+ 489 1384
+ 478 1311
+ 522 1386
= 1387 563
= 1386 1
+ 87 492
+ 489 1390
+ 478 523
+ 522 1392
= 1393 563
+ 1 478
= 703 1395
spec 15 87 239
spec 1396 492 1397
refl 1391
law 1399
subst 1394 1390 1316 1398 1400
spec 1354 492 1355
subst 1389 1391 1317 1401 1402
refl 1385
law 1404
subst 1388 1384 1317 1403 1405
spec 1354 1307 1355
subst 1383 1385 1318 1406 1407
refl 1379
law 1409
subst 1382 1378 1318 1408 1410
spec 1368 1308 1369
subst 1377 1379 1319 1411 1412
refl 1373
law 1414
subst 1376 1372 1319 1413 1415
spec 803 1309 809
subst 1315 1373 1320 1416 1417
subst 1315 1320 515 1371 1418
+ 511 92
+ 524 504
= 1421 801
= 504 1
+ 488 489
+ 1424 1307
+ 521 522
+ 1426 1
+ 521 563
= 1427 1428
spec 862 489 863
spec 1429 1307 1430
+ 1424 91
+ 1426 481
= 1433 1427
= 481 1
* 291 5
* 293 17
= 1437 1
* 115 5
+ 1439 1094
* 114 17
* 269 17
+ 1441 1442
= 1443 1
+ 489 1094
+ 522 1442
= 1446 563
= 1442 1
* 17 277
= 1449 55
refl 1152
law 1451
subst 1450 82 114 355 1452
spec 1140 5 1141
subst 1448 1152 492 1453 1454
refl 1445
law 1456
subst 1447 1094 492 1455 1457
+ 1 1442
= 1443 1459
= 1441 1
* 1 54
* 5 188
= 1463 44
refl 1462
law 1465
subst 1464 54 109 442 1466
spec 1157 5 1158
subst 1461 1462 489 1467 1468
refl 1440
law 1470
subst 1460 1439 489 1469 1471
subst 1444 1445 1307 1458 1472
spec 1167 5 1173
subst 1438 1440 1307 1473 1474
= 481 115
refl 91
law 1477
subst 1476 83 291 1190 1478
subst 1435 1436 1307 1475 1479
refl 1432
law 1481
subst 1434 91 1307 1480 1482
+ 1 481
= 504 1484
= 482 1
* 110 1
* 280 5
= 1488 1
* 108 1
+ 1490 1106
* 279 5
* 187 5
+ 1492 1493
= 1494 1
+ 488 1106
+ 521 1493
= 1497 542
= 1493 1
* 5 115
* 17 114
= 1501 1
* 49 17
spec 1108 17 1110
* 44 17
* 54 78
= 1506 108
refl 1505
law 1508
subst 1507 44 49 1117 1509
= 1 1506
spec 69 17 1127
subst 1511 1505 1500 1512 1509
subst 1502 1505 1503 1510 1513
subst 1502 1503 489 1504 1514
* 17 82
= 1516 55
refl 1107
law 1518
subst 1517 55 115 363 1519
spec 1223 1 1224
subst 1499 1107 1500 1520 1521
subst 1499 1500 489 1515 1522
refl 1496
law 1524
subst 1498 1106 489 1523 1525
+ 1 1493
= 1494 1527
= 1492 1
* 1 79
* 5 267
= 1531 44
refl 1530
law 1533
subst 1532 79 108 448 1534
spec 1241 1 1242
subst 1529 1530 488 1535 1536
refl 1491
law 1538
subst 1528 1490 488 1537 1539
subst 1495 1496 1424 1526 1540
spec 1251 1 1258
subst 1489 1491 1424 1541 1542
= 482 49
refl 90
law 1545
subst 1544 80 110 1280 1546
subst 1486 1487 1424 1543 1547
refl 92
law 1549
subst 1485 90 1424 1548 1550
subst 1423 1432 1425 1483 1551
subst 1423 1425 1309 1431 1552
refl 1420
law 1554
subst 1422 92 1309 1553 1555
+ 1 504
= 505 1557
= 480 703
* 469 1
* 1 469
= 1560 1561
spec 51 73 239
spec 1562 75 1563
refl 89
law 1565
subst 1559 88 87 1564 1566
refl 93
law 1568
subst 1558 89 511 1567 1569
subst 1306 1420 1310 1556 1570
subst 1306 1310 515 1419 1571
refl 199
law 1573
subst 1305 93 515 1572 1574
subst 510 868 520 1303 1575
subst 510 520 503 867 1576
subst 509 199 503 1577 1574
+ 519 515
+ 535 528
= 1580 1
+ 518 515
+ 487 1582
+ 534 528
+ 492 1584
= 1585 540
= 1584 1
+ 489 498
+ 489 1588
+ 488 1589
+ 490 1590
+ 523 597
+ 530 1592
+ 529 1593
+ 522 1594
+ 522 1595
+ 521 1596
+ 529 1597
= 1598 1
+ 490 1589
+ 488 1600
+ 529 1596
+ 521 1602
= 1603 542
= 1602 1
+ 490 1588
+ 489 1606
+ 529 1595
+ 522 1608
= 1609 563
+ 529 563
+ 522 614
= 1611 1612
spec 1034 489 1035
spec 1613 498 1614
refl 1607
law 1616
subst 1610 1606 500 1615 1617
spec 1613 1588 1614
subst 1605 1607 501 1618 1619
refl 1601
law 1621
subst 1604 1600 501 1620 1622
+ 529 542
+ 521 614
= 1624 1625
spec 1034 488 1035
spec 1626 1589 1627
subst 1599 1601 502 1623 1628
+ 517 515
+ 490 1630
+ 533 528
+ 529 1632
= 1633 614
= 1632 1
+ 489 497
+ 489 1636
+ 488 1637
+ 490 1638
+ 522 1593
+ 522 1640
+ 521 1641
+ 529 1642
= 1643 1
+ 490 1637
+ 488 1645
+ 529 1641
+ 521 1647
= 1648 542
= 1647 1
+ 490 1636
+ 489 1651
+ 529 1640
+ 522 1653
= 1654 563
spec 1613 497 1614
refl 1652
law 1657
subst 1655 1651 1588 1656 1658
spec 1613 1636 1614
subst 1650 1652 1589 1659 1660
refl 1646
law 1662
subst 1649 1645 1589 1661 1663
spec 1626 1637 1627
subst 1644 1646 1590 1664 1665
+ 516 515
+ 490 1667
+ 532 528
+ 529 1669
= 1670 614
= 1669 1
+ 489 496
+ 489 1673
+ 488 1674
+ 491 1675
+ 522 1592
+ 522 1677
+ 521 1678
+ 530 1679
= 1680 1
+ 491 1674
+ 488 1682
+ 530 1678
+ 521 1684
= 1685 542
= 1684 1
+ 491 1673
+ 489 1688
+ 530 1677
+ 522 1690
= 1691 563
+ 530 563
+ 522 622
= 1693 1694
spec 1064 489 1065
spec 1695 496 1696
refl 1689
law 1698
subst 1692 1688 1636 1697 1699
spec 1695 1673 1696
subst 1687 1689 1637 1700 1701
refl 1683
law 1703
subst 1686 1682 1637 1702 1704
+ 530 542
+ 521 622
= 1706 1707
spec 1064 488 1065
spec 1708 1674 1709
subst 1681 1683 1638 1705 1710
+ 124 515
+ 491 1712
+ 531 528
+ 530 1714
= 1715 622
= 1714 1
+ 492 494
+ 489 1718
+ 489 1719
+ 488 1720
+ 76 1721
+ 523 596
+ 522 1723
+ 522 1724
+ 521 1725
+ 74 1726
= 1727 1
+ 76 1720
+ 488 1729
+ 74 1725
+ 521 1731
= 1732 542
= 1731 1
+ 76 1719
+ 489 1735
+ 74 1724
+ 522 1737
= 1738 563
= 1737 1
+ 76 1718
+ 489 1741
+ 74 1723
+ 522 1743
= 1744 563
+ 74 624
+ 523 701
= 1746 1747
spec 916 492 917
spec 1748 494 1749
refl 1742
law 1751
subst 1745 1741 496 1750 1752
+ 74 563
+ 522 701
= 1754 1755
spec 916 489 917
spec 1756 1718 1757
subst 1740 1742 1673 1753 1758
refl 1736
law 1760
subst 1739 1735 1673 1759 1761
spec 1756 1719 1757
subst 1734 1736 1674 1762 1763
refl 1730
law 1765
subst 1733 1729 1674 1764 1766
+ 74 542
+ 521 701
= 1768 1769
spec 916 488 917
spec 1770 1720 1771
subst 1728 1730 1675 1767 1772
+ 74 515
+ 76 1774
+ 470 528
+ 74 1776
= 1777 701
= 1776 1
+ 74 514
+ 488 1780
+ 470 527
+ 521 1782
= 1783 542
= 1782 1
+ 74 513
+ 489 1786
+ 470 526
+ 522 1788
= 1789 563
= 1788 1
+ 74 512
+ 489 1792
+ 470 525
+ 522 1794
= 1795 563
= 1794 1
+ 74 511
+ 492 1798
+ 470 524
+ 523 1800
= 1801 624
= 1800 1
+ 74 87
+ 87 1804
+ 470 478
+ 478 1806
= 1807 703
spec 967 87 968
refl 1805
law 1810
subst 1808 1804 493 1809 1811
+ 470 703
+ 478 913
= 1813 1814
spec 981 87 982
spec 1815 87 1816
subst 1803 1805 494 1812 1817
refl 1799
law 1819
subst 1802 1798 494 1818 1820
+ 470 624
+ 523 913
= 1822 1823
spec 981 492 982
spec 1824 511 1825
subst 1797 1799 1718 1821 1826
refl 1793
law 1828
subst 1796 1792 1718 1827 1829
+ 470 563
+ 522 913
= 1831 1832
spec 981 489 982
spec 1833 512 1834
subst 1791 1793 1719 1830 1835
refl 1787
law 1837
subst 1790 1786 1719 1836 1838
spec 1833 513 1834
subst 1785 1787 1720 1839 1840
refl 1781
law 1842
subst 1784 1780 1720 1841 1843
+ 470 542
+ 521 913
= 1845 1846
spec 981 488 982
spec 1847 514 1848
subst 1779 1781 1721 1844 1849
refl 1775
law 1851
subst 1778 1774 1721 1850 1852
spec 1005 515 1011
subst 1717 1775 1722 1853 1854
subst 1717 1722 1675 1773 1855
refl 1713
law 1857
subst 1716 1712 1675 1856 1858
+ 532 1
+ 530 1003
= 1860 1861
+ 1059 5
+ 1863 1
= 1864 1060
all 1865
spec 23 491 239
spec 1866 124 1867
spec 1862 515 1868
subst 1672 1713 1676 1859 1869
subst 1672 1676 1638 1711 1870
refl 1668
law 1872
subst 1671 1667 1638 1871 1873
+ 533 1
+ 529 1860
= 1875 1876
spec 1078 516 1079
spec 1877 515 1878
subst 1635 1668 1639 1874 1879
subst 1635 1639 1590 1666 1880
refl 1631
law 1882
subst 1634 1630 1590 1881 1883
+ 534 1
+ 529 1875
= 1885 1886
spec 1078 517 1079
spec 1887 515 1888
subst 1587 1631 1591 1884 1889
subst 1587 1591 502 1629 1890
refl 1583
law 1892
subst 1586 1582 502 1891 1893
+ 535 1
+ 492 1885
= 1895 1896
+ 523 5
+ 1898 1
+ 523 8
= 1899 1900
all 1901
spec 23 487 239
spec 1902 518 1903
spec 1897 515 1904
subst 1581 1583 503 1894 1905
+ 519 96
+ 535 484
= 1908 1895
= 484 1
+ 511 95
+ 524 483
= 1912 801
= 483 1
+ 1307 1424
+ 1311 1426
= 1916 1
+ 488 1307
+ 489 1918
+ 522 542
= 1920 1428
spec 571 488 572
spec 1921 1307 1922
+ 492 1424
+ 489 1924
+ 523 1426
+ 522 1926
= 1927 563
= 1926 1
+ 492 489
+ 488 1930
+ 523 522
+ 521 1932
= 1933 542
+ 1 523
= 624 1935
spec 15 492 239
spec 1936 489 1937
refl 1931
law 1939
subst 1934 1930 1307 1938 1940
+ 523 542
+ 521 624
= 1942 1943
spec 632 488 633
spec 1944 489 1945
subst 1929 1931 1918 1941 1946
refl 1925
law 1948
subst 1928 1924 1918 1947 1949
+ 1311 1
+ 522 624
= 1951 1952
spec 837 492 838
spec 1953 1424 1954
subst 1917 1925 1919 1950 1955
subst 1917 1919 1309 1923 1956
+ 1307 90
+ 1311 482
= 1959 1951
refl 1958
law 1961
subst 1960 90 1424 1548 1962
+ 1 482
= 483 1964
refl 95
law 1966
subst 1965 91 1307 1480 1967
subst 1914 1958 1915 1963 1968
subst 1914 1915 1309 1957 1969
refl 1911
law 1971
subst 1913 95 1309 1970 1972
+ 1 483
= 484 1974
refl 96
law 1976
subst 1975 89 511 1567 1977
subst 1910 1911 1310 1973 1978
subst 1910 1310 515 1419 1979
refl 1907
law 1981
subst 1909 96 515 1980 1982
+ 1 484
= 485 1984
= 477 1
+ 124 97
+ 531 476
= 1988 1003
= 476 1
+ 1019 872
+ 1021 1
= 1992 1027
spec 1902 490 1903
spec 1993 872 1994
+ 1019 81
+ 1021 475
= 1997 1992
refl 1996
law 1999
subst 1998 81 872 1284 2000
+ 1 475
= 476 2002
refl 97
law 2004
subst 2003 84 1019 1194 2005
subst 1990 1996 1991 2001 2006
subst 1990 1991 874 1995 2007
refl 1987
law 2009
subst 1989 97 874 2008 2010
+ 1 476
= 477 2012
refl 98
law 2014
subst 2013 77 124 1295 2015
subst 1986 1987 875 2011 2016
subst 1986 875 519 1014 2017
refl 198
law 2019
subst 1985 98 519 2018 2020
subst 486 1907 1579 1983 2021
subst 486 1579 503 1906 2022
subst 486 503 199 1578 2023
gen 2024
gen 2025
gen 2026
gen 2027
gen 2028
gen 2029
mp 206 468 2030
intro 2031
+ 76 183
* 17 0
+ 157 2034
* 2035 0
+ 2034 157
* 2037 0
+ 2036 2038
+ 2033 2039
* 75 78
+ 405 2041
+ 2040 2042
= 2043 1
+ 187 183
+ 187 2045
+ 184 2046
+ 2038 2036
+ 2042 2048
+ 2049 2033
= 1 2050
= 2050 1
+ 187 187
+ 184 183
+ 2053 2054
+ 405 405
+ 183 76
+ 2056 2057
= 2058 1
+ 184 2045
+ 187 2060
+ 183 1
+ 405 2062
+ 183 407
= 2063 2064
+ 87 8
+ 87 1
+ 5 2067
= 2066 2068
all 2069
spec 34 187 239
spec 2070 184 2071
spec 2065 2045 2072
+ 187 2054
+ 187 2074
+ 405 2057
+ 405 2076
= 2077 407
spec 2065 183 2072
refl 2075
law 2080
subst 2078 2074 2060 2079 2081
+ 2056 1
+ 405 407
= 2083 2084
+ 87 5
+ 2086 1
= 2087 2066
all 2088
spec 23 187 239
spec 2089 187 2090
spec 2085 2054 2091
subst 2059 2075 2061 2082 2092
subst 2059 2061 2047 2073 2093
+ 2053 185
+ 2056 2033
= 2096 2083
+ 76 1
+ 1 76
= 2098 2099
spec 15 183 239
spec 2100 184 2101
refl 2095
law 2103
subst 2097 185 2054 2102 2104
+ 1 2033
= 2050 2106
= 2049 1
+ 2053 0
add0 2053
law 2110
+ 2053 165
+ 2056 2048
= 2113 2083
= 2048 1
+ 0 0
add0 0
law 2117
+ 0 159
+ 0 2036
= 2120 2
= 2036 1
mul0 0
law 2123
= 2036 156
= 2035 1
+ 0 157
+ 0 2034
= 2128 2
mul0 5
law 2130
refl 2127
law 2132
subst 2129 157 0 2131 2133
+ 1 2034
= 2035 2135
mul0 1
law 2137
refl 158
law 2139
subst 2136 156 0 2138 2140
subst 2126 2127 2116 2134 2141
subst 2126 2116 0 2118 2142
refl 159
law 2144
subst 2125 158 0 2143 2145
subst 2122 154 0 2124 2146
refl 2119
law 2148
subst 2121 159 0 2147 2149
+ 1 2036
= 2048 2151
= 2038 1
= 2038 156
= 2037 1
+ 0 156
= 2127 2
refl 2156
law 2158
subst 2157 156 0 2138 2159
+ 1 157
= 2037 2161
refl 160
law 2163
subst 2162 157 0 2131 2164
subst 2155 2156 2116 2160 2165
subst 2155 2116 0 2118 2166
refl 161
law 2168
subst 2154 160 0 2167 2169
subst 2153 154 0 2124 2170
refl 165
law 2172
subst 2152 161 0 2171 2173
subst 2115 2119 2116 2150 2174
subst 2115 2116 0 2118 2175
refl 2112
law 2177
subst 2114 165 0 2176 2178
+ 1 2048
= 2049 2180
= 2042 407
spec 353 17 354
refl 189
law 2184
subst 2182 188 187 2183 2185
refl 191
law 2187
subst 2181 189 2053 2186 2188
subst 2108 2112 2109 2179 2189
subst 2108 2109 2053 2111 2190
refl 192
law 2192
subst 2107 191 2053 2191 2193
subst 2052 2095 2055 2105 2194
subst 2052 2055 2047 2094 2195
subst 2051 192 2047 2196 2193
+ 2054 2053
+ 2057 2056
= 2199 1
+ 183 2053
+ 184 2201
+ 76 2056
+ 183 2203
= 2204 2062
= 2203 1
+ 183 187
+ 187 2207
+ 76 405
+ 405 2209
= 2210 407
spec 2100 187 2101
refl 2208
law 2213
subst 2211 2207 2045 2212 2214
+ 76 407
+ 405 2098
= 2216 2217
+ 74 8
+ 5 701
= 2219 2220
all 2221
spec 34 183 239
spec 2222 187 2223
spec 2218 187 2224
subst 2206 2208 2046 2215 2225
refl 2202
law 2227
subst 2205 2201 2046 2226 2228
+ 2057 1
+ 183 2098
= 2230 2231
+ 76 5
+ 2233 1
+ 76 8
= 2234 2235
all 2236
spec 23 184 239
spec 2237 183 2238
spec 2232 2053 2239
subst 2200 2202 2047 2229 2240
+ 2054 189
+ 2057 2042
= 2243 2230
refl 2242
law 2245
subst 2244 189 2053 2186 2246
+ 1 2042
= 2043 2248
= 2040 1
+ 2054 0
add0 2054
law 2252
+ 2054 162
+ 2057 2039
= 2255 2230
= 2039 1
+ 0 161
+ 0 2038
= 2259 2
refl 2258
law 2261
subst 2260 161 0 2171 2262
+ 1 2038
= 2039 2264
refl 162
law 2266
subst 2265 159 0 2147 2267
subst 2257 2258 2116 2263 2268
subst 2257 2116 0 2118 2269
refl 2254
law 2271
subst 2256 162 0 2270 2272
+ 1 2039
= 2040 2274
refl 186
law 2276
subst 2275 185 2054 2102 2277
subst 2250 2254 2251 2273 2278
subst 2250 2251 2054 2253 2279
refl 190
law 2281
subst 2249 186 2054 2280 2282
subst 2044 2242 2198 2247 2283
subst 2044 2198 2047 2241 2284
subst 2044 2047 192 2197 2285
gen 2286
gen 2287
gen 2288
gen 2289
mp 197 2032 2290
intro 2291
mp 197 2292 2290
intro 2293
+ 172 2039
+ 2295 0
= 2296 1
+ 177 2048
+ 2298 39
= 1 2299
= 2299 1
+ 0 39
spec 3 39 239
+ 1 39
= 2299 2304
= 2298 1
+ 0 165
+ 0 2048
= 2308 2
refl 2307
law 2310
subst 2309 165 0 2176 2311
= 2298 2180
= 177 1
+ 0 176
= 2315 2
mul0 39
law 2317
refl 2315
law 2319
subst 2316 176 0 2318 2320
+ 1 176
= 177 2322
spec 37 39 239
refl 177
law 2325
subst 2323 175 0 2324 2326
subst 2314 2315 2116 2321 2327
subst 2314 2116 0 2118 2328
refl 178
law 2330
subst 2313 177 0 2329 2331
subst 2306 2307 2116 2312 2332
subst 2306 2116 0 2118 2333
refl 179
law 2335
subst 2305 178 0 2334 2336
subst 2301 2302 39 2303 2337
subst 2300 179 39 2338 2336
+ 39 0
add0 39
law 2341
= 2296 288
= 2295 1
+ 39 162
+ 39 2039
+ 39 1
= 2346 2347
refl 2345
law 2349
subst 2348 162 0 2270 2350
= 2295 2274
= 172 1
+ 39 154
= 2354 2347
refl 2354
law 2356
subst 2355 154 0 2124 2357
+ 1 154
= 172 2359
spec 41 39 239
refl 172
law 2362
subst 2360 171 39 2361 2363
subst 2353 2354 2340 2358 2364
subst 2353 2340 39 2342 2365
refl 173
law 2367
subst 2352 172 39 2366 2368
subst 2344 2345 2340 2351 2369
subst 2344 2340 39 2342 2370
refl 174
law 2372
subst 2343 173 39 2371 2373
subst 2297 2340 39 2342 2374
subst 2297 39 179 2339 2375
gen 2376
gen 2377
mp 182 2294 2378
intro 2379
+ 155 2039
+ 2381 0
= 2382 1
+ 155 2048
+ 2384 0
= 1 2385
= 2385 1
= 2385 288
= 2384 1
= 2384 2180
= 155 1
+ 0 154
= 2392 2
refl 2392
law 2394
subst 2393 154 0 2124 2395
= 155 2359
refl 155
law 2398
subst 2397 154 0 2124 2399
subst 2391 2392 2116 2396 2400
subst 2391 2116 0 2118 2401
refl 166
law 2403
subst 2390 155 0 2402 2404
subst 2389 2307 2116 2312 2405
subst 2389 2116 0 2118 2406
refl 167
law 2408
subst 2388 166 0 2407 2409
subst 2387 2116 0 2118 2410
subst 2386 167 0 2411 2409
= 2382 288
= 2381 1
+ 0 162
+ 0 2039
= 2416 2
refl 2415
law 2418
subst 2417 162 0 2270 2419
= 2381 2274
refl 163
law 2422
subst 2421 155 0 2402 2423
subst 2414 2415 2116 2420 2424
subst 2414 2116 0 2118 2425
refl 164
law 2427
subst 2413 163 0 2426 2428
subst 2383 2116 0 2118 2429
subst 2383 0 167 2412 2430
gen 2431
gen 2432
mp 170 2380 2433
intro 2434
* 278 5
* 268 17
+ 2436 2437
+ 471 2438
+ 2439 484
= 2440 1
* 268 5
* 278 17
+ 2442 2443
+ 480 2444
+ 2445 507
= 1 2446
= 2446 1
= 2446 1304
= 2445 1
+ 511 133
+ 524 2444
= 2452 801
= 2444 1
+ 1424 132
+ 1426 2443
= 2456 1427
= 2443 1
= 2443 115
refl 132
law 2460
subst 2459 107 291 367 2461
subst 2458 1436 1307 1475 2462
refl 2455
law 2464
subst 2457 132 1307 2463 2465
+ 1 2443
= 2444 2467
= 2442 1
= 2442 49
refl 131
law 2471
subst 2470 113 110 452 2472
subst 2469 1487 1424 1543 2473
refl 133
law 2475
subst 2468 131 1424 2474 2476
subst 2454 2455 1425 2466 2477
subst 2454 1425 1309 1431 2478
refl 2451
law 2480
subst 2453 133 1309 2479 2481
+ 1 2444
= 2445 2483
refl 145
law 2485
subst 2484 89 511 1567 2486
subst 2450 2451 1310 2482 2487
subst 2450 1310 515 1419 2488
refl 146
law 2490
subst 2449 145 515 2489 2491
subst 2448 868 520 1303 2492
subst 2448 520 503 867 2493
subst 2447 146 503 2494 2491
= 2440 1984
= 2439 1
+ 531 2438
= 2498 1003
= 2438 1
+ 1019 126
+ 1021 2437
= 2502 1992
= 2437 1
= 2437 115
refl 126
law 2506
subst 2505 113 110 452 2507
subst 2504 1201 872 1260 2508
refl 2501
law 2510
subst 2503 126 872 2509 2511
+ 1 2437
= 2438 2513
= 2436 1
= 2436 49
refl 125
law 2517
subst 2516 107 291 367 2518
subst 2515 1088 1019 1175 2519
refl 127
law 2521
subst 2514 125 1019 2520 2522
subst 2500 2501 1991 2512 2523
subst 2500 1991 874 1995 2524
refl 128
law 2526
subst 2499 127 874 2525 2527
+ 1 2438
= 2439 2529
refl 143
law 2531
subst 2530 77 124 1295 2532
subst 2497 128 875 2528 2533
subst 2497 875 519 1014 2534
refl 144
law 2536
subst 2496 143 519 2535 2537
subst 2441 1907 1579 1983 2538
subst 2441 1579 503 1906 2539
subst 2441 503 146 2495 2540
gen 2541
gen 2542
gen 2543
gen 2544
gen 2545
gen 2546
mp 153 2435 2547
intro 2548
+ 2498 484
= 2550 1
+ 479 478
+ 2552 2444
+ 2553 507
= 1 2554
= 2554 1
= 2554 1304
= 2553 1
= 2553 2483
= 2552 1395
refl 130
law 2561
subst 2560 88 87 1564 2562
refl 134
law 2564
subst 2559 130 511 2563 2565
subst 2558 2451 1310 2482 2566
subst 2558 1310 515 1419 2567
refl 135
law 2569
subst 2557 134 515 2568 2570
subst 2556 868 520 1303 2571
subst 2556 520 503 867 2572
subst 2555 135 503 2573 2570
= 2550 1984
= 2498 1
subst 2576 875 519 1014 2528
refl 129
law 2578
subst 2575 128 519 2577 2579
subst 2551 1907 1579 1983 2580
subst 2551 1579 503 1906 2581
subst 2551 503 135 2574 2582
gen 2583
gen 2584
gen 2585
gen 2586
gen 2587
gen 2588
mp 142 2549 2589
intro 2590
+ 0 281
= 2592 1
+ 0 271
= 1 2594
= 2594 1
+ 0 276
spec 3 276 239
= 2594 2
refl 118
law 2600
subst 2599 117 276 457 2601
subst 2596 2597 276 2598 2602
subst 2595 118 276 2603 2601
= 2592 2
refl 112
law 2606
subst 2605 111 276 371 2607
subst 2593 2597 276 2598 2608
subst 2593 276 118 2604 2609
gen 2610
gen 2611
gen 2612
gen 2613
mp 123 2591 2614
intro 2615
+ 507 505
= 2617 1
+ 484 477
= 1 2619
= 2619 1
+ 515 98
+ 528 477
= 2623 856
refl 2622
law 2625
subst 2624 98 519 2018 2626
+ 1 477
= 2619 2628
refl 99
law 2630
subst 2629 96 515 1980 2631
subst 2621 2622 520 2627 2632
subst 2621 520 503 867 2633
subst 2620 99 503 2634 2631
+ 519 93
+ 535 505
= 2637 1895
refl 2636
law 2639
subst 2638 93 515 1572 2640
+ 1 505
= 2617 2642
refl 94
law 2644
subst 2643 86 519 1300 2645
subst 2618 2636 1579 2641 2646
subst 2618 1579 503 1906 2647
subst 2618 503 99 2635 2648
gen 2649
gen 2650
gen 2651
gen 2652
gen 2653
gen 2654
mp 106 2616 2655
intro 2656
s 1
* 54 2658
* 5 2658
* 17 2660
= 2659 2661
imp 69 2662
all 2663
* 44 0
* 5 156
= 2665 2666
ind 69
* 54 0
= 2669 1
= 0 1
= 2034 55
= 1 157
refl 156
law 2674
subst 2673 156 0 2138 2675
refl 157
law 2677
subst 2672 0 156 2676 2678
= 1 2034
subst 2680 157 0 2131 2678
subst 2671 157 2666 2679 2681
mul0 44
law 2683
subst 2670 0 2666 2682 2684
mp 2667 2668 2685
* 188 6
= 2687 1
+ 67 54
* 188 5
+ 2690 188
= 2691 1
+ 68 54
* 78 54
+ 2694 188
= 2695 1
+ 44 5
* 17 2697
+ 54 17
* 78 2699
= 2700 79
* 17 6
= 1 2702
mulS 5 1
law 2704
refl 2660
law 2706
subst 2703 2660 2697 2705 2707
refl 2698
law 2709
subst 2701 2697 2660 2708 2710
= 1 2700
+ 54 1
* 78 2713
+ 2694 79
= 2714 2715
* 75 8
+ 267 351
= 2717 2718
all 2719
spec 59 17 239
spec 2720 44 2721
spec 2716 5 2722
subst 2712 2698 2693 2723 2710
subst 2696 2698 2661 2711 2724
= 2691 446
refl 2689
law 2727
subst 2726 67 68 239 2728
subst 2692 2693 2661 2725 2729
mulS 54 1
law 2731
subst 2688 2689 2661 2730 2732
intro 2733
gen 2734
mp 2664 2686 2735
gen 2736
gen 2737
mp 72 2657 2738
intro 2739
+ 78 17
* 2741 5
= 2742 1
* 1 18
* 5 2741
= 2745 1
+ 115 49
= 303 1
+ 55 49
+ 82 109
+ 82 1
= 2750 2751
spec 51 1 239
spec 50 5 2753
refl 2749
law 2755
subst 2752 49 44 2754 2756
+ 1 109
= 303 2758
spec 50 17 2753
refl 2747
law 2761
subst 2759 115 55 2760 2762
subst 2748 2749 62 2757 2763
+ 78 1
* 5 2765
+ 114 44
= 2766 2767
spec 59 1 239
spec 58 17 2769
spec 2768 5 2770
subst 2746 2747 62 2764 2771
* 2741 1
* 1 2741
= 2773 2774
spec 51 18 239
spec 2775 1 2776
subst 2743 2744 62 2772 2777
gen 2778
gen 2779
gen 2780
mp 66 2740 2781
intro 2782
+ 5 2658
* 17 2784
* 17 2658
+ 54 2786
= 2785 2787
imp 57 2788
all 2789
* 5 288
+ 44 157
= 2791 2792
ind 57
+ 5 0
* 17 2795
= 2796 1
= 54 1
+ 44 0
+ 54 0
= 2800 2713
refl 2799
law 2802
subst 2801 0 157 2681 2803
= 1 2800
add0 44
law 2806
subst 2805 2799 44 2807 2803
subst 2798 2799 2792 2804 2808
= 2796 55
add0 1
law 2811
refl 2791
law 2813
subst 2810 288 1 2812 2814
subst 2797 44 2792 2809 2815
mp 2793 2794 2816
+ 17 6
* 78 2818
= 2819 1
* 17 9
s 18
* 78 2822
= 2823 1
+ 53 17
* 78 18
+ 2826 78
= 2827 1
+ 56 17
+ 188 82
+ 2830 78
= 2831 1
+ 55 17
+ 54 2833
+ 82 78
+ 188 2835
+ 188 1
= 2836 2837
* 78 6
= 1 2839
mulS 17 1
law 2841
refl 2786
law 2843
subst 2840 2786 2833 2842 2844
refl 2834
law 2846
subst 2838 2833 2786 2845 2847
+ 2830 1
+ 188 2751
= 2849 2850
+ 2041 5
+ 2852 1
+ 2041 8
= 2853 2854
all 2855
spec 23 54 239
spec 2856 55 2857
spec 2851 17 2858
subst 2832 2834 2787 2848 2859
+ 1 78
= 2827 2861
refl 2825
law 2863
subst 2862 53 56 239 2864
subst 2828 2829 2787 2860 2865
mulS 17 8
law 2867
subst 2824 2825 2787 2866 2868
= 2819 79
addS 5 1
law 2871
refl 2785
law 2873
subst 2870 2784 9 2872 2874
subst 2820 2821 2787 2869 2875
intro 2876
gen 2877
mp 2790 2817 2878
gen 2879
gen 2880
mp 60 2783 2881
intro 2882
* 2658 5
= 2660 2884
imp 50 2885
all 2886
= 156 36
ind 50
= 157 1
* 0 5
= 1 2891
spec 37 1 239
refl 36
law 2894
subst 2892 36 0 2893 2895
subst 2890 0 36 2896 2138
mp 2888 2889 2897
= 2702 1
= 2699 1
+ 49 5
* 6 17
= 1 2902
spec 47 1 239
spec 46 5 2904
refl 2884
law 2906
subst 2903 2884 2901 2905 2907
+ 1 17
= 2699 2909
refl 2697
law 2911
subst 2910 44 49 239 2912
subst 2900 2901 2884 2908 2913
subst 2899 2697 2884 2914 2705
intro 2915
gen 2916
mp 2887 2898 2917
gen 2918
mp 52 2883 2919
intro 2920
* 6 2658
+ 2660 2658
= 2922 2923
imp 46 2924
all 2925
* 2658 0
+ 156 0
= 2927 2928
ind 46
* 6 0
= 2931 1
+ 157 0
= 1 2933
add0 156
law 2935
refl 2928
law 2937
subst 2934 2928 156 2936 2938
subst 2671 156 2928 2939 2676
mul0 2658
law 2941
subst 2932 0 2928 2940 2942
mp 2929 2930 2943
s 17
* 2945 6
= 2946 1
+ 43 6
* 2945 5
+ 2949 2945
= 2950 1
+ 45 6
+ 54 5
+ 2953 2945
= 2954 1
+ 45 5
s 2956
+ 2953 17
s 2958
= 2959 1
+ 2697 1
s 2961
+ 2699 5
s 2963
= 2964 1
+ 2697 2658
+ 2699 6
+ 1 6
= 2967 2968
refl 2966
law 2970
subst 2969 2697 2660 2708 2971
= 1 2967
addS 2697 1
law 2974
subst 2973 2966 2962 2975 2971
subst 2965 2966 2923 2972 2976
= 2959 2658
+ 2953 1
+ 2713 5
= 2979 2980
+ 188 5
+ 2982 1
+ 2837 5
= 2983 2984
all 2985
spec 29 44 239
spec 2986 1 2987
spec 2981 5 2988
refl 2957
law 2990
subst 2978 2956 2961 2989 2991
subst 2960 2962 2923 2977 2992
addS 45 5
law 2994
subst 2955 2957 2923 2993 2995
+ 1 2945
= 2950 2997
refl 2948
law 2999
subst 2998 43 45 239 3000
subst 2951 2952 2923 2996 3001
mulS 6 1
law 3003
subst 2947 2948 2923 3002 3004
intro 3005
gen 3006
mp 2926 2944 3007
gen 3008
mp 48 2921 3009
intro 3010
* 39 2658
= 3012 2658
imp 41 3013
all 3014
= 176 0
ind 41
mp 3016 3017 2318
* 39 6
= 3019 1
+ 40 39
* 39 5
+ 3022 39
= 3023 1
+ 40 0
s 3025
+ 3022 0
s 3027
= 3028 1
s 40
s 3022
= 3031 2658
refl 3030
law 3033
subst 3032 40 1 239 3034
= 3028 2658
add0 40
law 3037
refl 3026
law 3039
subst 3036 3025 40 3038 3040
subst 3029 3030 2658 3035 3041
addS 40 0
law 3043
subst 3024 3026 2658 3042 3044
mulS 39 1
law 3046
subst 3020 3021 2658 3045 3047
intro 3048
gen 3049
mp 3015 3018 3050
mp 42 3011 3051
intro 3052
* 0 2658
= 3054 0
imp 37 3055
all 3056
= 154 0
ind 37
mp 3058 3059 2124
* 0 6
= 3061 1
+ 36 0
+ 2891 0
= 3064 1
add0 36
law 3066
subst 3065 36 0 239 3067
mulS 0 1
law 3069
subst 3062 3063 0 3068 3070
intro 3071
gen 3072
mp 3057 3060 3073
mp 38 3053 3074
intro 3075
+ 78 18
= 3077 1
+ 2741 5
= 3079 1
+ 5 17
+ 3081 1
+ 17 78
+ 3083 1
+ 17 2765
= 3084 3085
+ 78 5
+ 3087 1
+ 78 8
= 3088 3089
all 3090
spec 23 5 239
spec 3091 17 3092
spec 3086 1 3093
= 3079 13
= 2765 2861
spec 15 17 239
spec 3096 5 3097
refl 19
law 3099
subst 3095 18 3081 3098 3100
subst 3080 3082 31 3094 3101
= 1 3079
+ 2741 1
+ 78 25
= 3104 3105
+ 75 5
+ 3107 1
+ 75 8
= 3108 3109
all 3110
spec 23 17 239
spec 3111 5 3112
spec 3106 1 3113
subst 3103 19 20 3114 3100
subst 3078 19 31 3102 3115
gen 3116
gen 3117
gen 3118
mp 35 3076 3119
intro 3120
+ 17 13
+ 3087 17
= 1 3123
spec 3111 1 3112
spec 3090 5 3125
refl 26
law 3127
subst 3124 26 3122 3126 3128
= 3077 2765
= 25 2909
spec 15 5 239
spec 3131 1 3132
refl 20
law 3134
subst 3130 8 13 3133 3135
subst 3078 3122 26 3129 3136
subst 3080 20 26 3137 3114
gen 3138
gen 3139
gen 3140
mp 30 3121 3141
intro 3142
+ 18 2658
+ 17 2784
= 3144 3145
imp 21 3146
all 3147
+ 8 0
+ 5 288
= 3149 3150
ind 21
+ 18 0
= 3153 1
= 18 25
= 1 2795
refl 288
law 3157
subst 3156 288 1 2812 3158
refl 8
law 3160
subst 3155 1 288 3159 3161
add0 8
law 3163
subst 3154 8 3150 3162 3164
mp 3151 3152 3165
+ 2741 6
= 3167 1
s 19
s 3079
= 3170 1
s 20
s 3077
= 3173 1
+ 17 9
+ 78 2822
= 3176 2765
= 1 2818
refl 2784
law 3179
subst 3178 2784 9 2872 3180
refl 3175
law 3182
subst 3177 9 2784 3181 3183
= 1 3176
addS 17 8
law 3186
subst 3185 3175 3172 3187 3183
subst 3174 3175 3145 3184 3188
= 3170 2658
refl 3169
law 3191
subst 3190 19 20 239 3192
subst 3171 3172 3145 3189 3193
addS 18 1
law 3195
subst 3168 3169 3145 3194 3196
intro 3197
gen 3198
mp 3148 3166 3199
gen 3200
gen 3201
mp 24 3143 3202
intro 3203
+ 2658 5
= 2784 3205
imp 14 3206
all 3207
= 288 2
ind 14
= 2795 1
+ 0 5
= 1 3212
spec 3 1 239
refl 2
law 3215
subst 3213 2 1 3214 3216
subst 3211 1 2 3217 2812
mp 3209 3210 3218
= 2818 1
= 2822 1
s 13
+ 6 17
= 1 3223
spec 11 1 239
spec 10 5 3225
refl 3205
law 3227
subst 3224 3205 3222 3226 3228
= 2822 2658
refl 9
law 3231
subst 3230 8 13 239 3232
subst 3221 3222 3205 3229 3233
subst 3220 9 3205 3234 2872
intro 3235
gen 3236
mp 3208 3219 3237
gen 3238
mp 16 3204 3239
intro 3240
+ 6 2658
s 2784
= 3242 3243
imp 10 3244
all 3245
+ 2658 0
s 288
= 3247 3248
ind 10
+ 6 0
= 3251 1
= 6 2658
refl 2658
law 3254
subst 3253 1 288 3159 3255
add0 2658
law 3257
subst 3252 2658 3248 3256 3258
mp 3249 3250 3259
+ 2945 6
= 3261 1
s 7
+ 2945 5
s 3264
= 3265 1
s 9
s 2822
= 3268 2658
refl 3267
law 3270
subst 3269 9 2784 3181 3271
= 3265 2658
refl 3263
law 3274
subst 3273 7 9 239 3275
subst 3266 3267 3243 3272 3276
addS 6 1
law 3278
subst 3262 3263 3243 3277 3279
intro 3280
gen 3281
mp 3246 3260 3282
gen 3283
mp 12 3241 3284
intro 3285
+ 0 2658
= 3287 2658
imp 3 3288
all 3289
= 2116 0
ind 3
mp 3291 3292 2118
+ 0 6
= 3294 1
s 2
s 3212
= 3297 2658
refl 3296
law 3299
subst 3298 2 1 239 3300
addS 0 1
law 3302
subst 3295 3296 2658 3301 3303
intro 3304
gen 3305
mp 3290 3293 3306
mp 4 3286 3307"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))) + (((n1 * n0) + (n0 * n1)) + ((((n3 * n4) + (n2 * n5)) * n5) + (((n2 * n4) + (n3 * n5)) * n4)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5))) + (((n0 * n0) + (n1 * n1)) + ((((n2 * n4) + (n3 * n5)) * n5) + (((n3 * n4) + (n2 * n5)) * n4))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((0 + (((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1)))) = (0 + (((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 * n1) + (n0 * n0)) + ((((n3 * n5) + (n2 * n4)) * n5) + (((n2 * n5) + (n3 * n4)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n0 * n1) + (n1 * n0)) + ((((n2 * n5) + (n3 * n4)) * n5) + (((n3 * n5) + (n2 * n4)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n5) + (n2 * n4)) * n5) + (((n2 * n5) + (n3 * n4)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n5) + (n3 * n4)) * n5) + (((n3 * n5) + (n2 * n4)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((0 * 0) + (0 * 0)) + ((((n1 * 0) + (n0 * 0)) * 0) + (((n0 * 0) + (n1 * 0)) * 0))) + 0) = ((((0 * 0) + (0 * 0)) + ((((n0 * 0) + (n1 * 0)) * 0) + (((n1 * 0) + (n0 * 0)) * 0))) + 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((((n1 * 0) + (n0 * 0)) * 0) + (((n0 * 0) + (n1 * 0)) * 0))) + 0) = ((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + ((((n0 * 0) + (n1 * 0)) * 0) + (((n1 * 0) + (n0 * 0)) * 0))) + (Nat.succ 0))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * 0) + (n2 * 0)) * 0) + (((n2 * 0) + (n3 * 0)) * 0))) + ((n1 * n0) + (n0 * n1))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * 0) + (n3 * 0)) * 0) + (((n3 * 0) + (n2 * 0)) * 0))) + ((n0 * n0) + (n1 * n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * 0) + (n2 * 0)) * 0) + (((n2 * 0) + (n3 * 0)) * 0))) + ((n1 * n0) + (n0 * n1))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * 0) + (n3 * 0)) * 0) + (((n3 * 0) + (n2 * 0)) * 0))) + ((n0 * n0) + (n1 * n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n2 * n4) + (n3 * n5)) * n5) + (((n3 * n4) + (n2 * n5)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n3 * n4) + (n2 * n5)) * n5) + (((n2 * n4) + (n3 * n5)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))) + 0) = ((((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1))) + 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))) + (((n1 * n0) + (n0 * n1)) + ((((n3 * n4) + (n2 * n5)) * n5) + (((n2 * n4) + (n3 * n5)) * n4)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5))) + (((n0 * n0) + (n1 * n1)) + ((((n2 * n4) + (n3 * n5)) * n5) + (((n3 * n4) + (n2 * n5)) * n4))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((0 + (((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1)))) = (0 + (((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n1 * n1) + (n0 * n0)) + ((((n3 * n5) + (n2 * n4)) * n5) + (((n2 * n5) + (n3 * n4)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n0 * n1) + (n1 * n0)) + ((((n2 * n5) + (n3 * n4)) * n5) + (((n3 * n5) + (n2 * n4)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * n5) + (n2 * n4)) * n5) + (((n2 * n5) + (n3 * n4)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * n5) + (n3 * n4)) * n5) + (((n3 * n5) + (n2 * n4)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((0 * 0) + (0 * 0)) + ((((n1 * 0) + (n0 * 0)) * 0) + (((n0 * 0) + (n1 * 0)) * 0))) + 0) = ((((0 * 0) + (0 * 0)) + ((((n0 * 0) + (n1 * 0)) * 0) + (((n1 * 0) + (n0 * 0)) * 0))) + 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ 0) * (Nat.succ 0)) + (0 * 0)) + ((((n1 * 0) + (n0 * 0)) * 0) + (((n0 * 0) + (n1 * 0)) * 0))) + 0) = ((((0 * (Nat.succ 0)) + ((Nat.succ 0) * 0)) + ((((n0 * 0) + (n1 * 0)) * 0) + (((n1 * 0) + (n0 * 0)) * 0))) + (Nat.succ 0))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * 0) + (n2 * 0)) * 0) + (((n2 * 0) + (n3 * 0)) * 0))) + ((n1 * n0) + (n0 * n1))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * 0) + (n3 * 0)) * 0) + (((n3 * 0) + (n2 * 0)) * 0))) + ((n0 * n0) + (n1 * n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n3 * 0) + (n2 * 0)) * 0) + (((n2 * 0) + (n3 * 0)) * 0))) + ((n1 * n0) + (n0 * n1))) = ((((n1 * n0) + (n0 * n1)) + ((((n2 * 0) + (n3 * 0)) * 0) + (((n3 * 0) + (n2 * 0)) * 0))) + ((n0 * n0) + (n1 * n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 * n0) + (n1 * n1)) + ((((n2 * n4) + (n3 * n5)) * n5) + (((n3 * n4) + (n2 * n5)) * n4))) + (((n1 * n0) + (n0 * n1)) + ((((n2 * n4) + (n3 * n5)) * n4) + (((n3 * n4) + (n2 * n5)) * n5)))) = ((((n1 * n0) + (n0 * n1)) + ((((n3 * n4) + (n2 * n5)) * n5) + (((n2 * n4) + (n3 * n5)) * n4))) + (((n0 * n0) + (n1 * n1)) + ((((n3 * n4) + (n2 * n5)) * n4) + (((n2 * n4) + (n3 * n5)) * n5))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 * n3) + (n1 * n2)) + ((n2 * n0) + (n3 * n1))) + 0) = ((((n1 * n3) + (n0 * n2)) + ((n3 * n0) + (n2 * n1))) + 0))))))))))))))) :=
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
