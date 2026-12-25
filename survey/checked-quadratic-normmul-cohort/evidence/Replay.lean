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
  peanis_table% "v n4
v n3
* 0 1
z
* 3 3
+ 2 4
v n2
v n1
* 6 7
+ 8 4
v n0
* 9 10
* 3 7
* 6 3
+ 12 13
* 14 3
+ 11 15
+ 5 16
* 17 17
* 3 1
* 0 3
+ 19 20
* 14 10
* 9 3
+ 22 23
+ 21 24
* 25 25
+ 18 26
* 0 10
+ 28 4
* 7 1
+ 30 4
+ 29 31
* 3 32
* 3 10
+ 34 20
* 7 3
+ 19 36
+ 35 37
* 6 38
+ 33 39
* 40 32
* 6 32
* 3 38
+ 42 43
* 44 38
+ 41 45
+ 27 46
* 3 0
+ 48 20
* 9 7
+ 50 15
+ 49 51
* 1 1
+ 53 4
+ 34 13
* 55 10
* 6 10
+ 57 4
* 58 3
+ 56 59
+ 54 60
* 52 61
* 0 0
+ 63 4
* 14 7
+ 65 23
+ 64 66
* 1 3
+ 19 68
* 58 10
* 55 3
+ 70 71
+ 69 72
* 67 73
+ 62 74
+ 47 75
* 25 17
* 17 25
+ 77 78
* 44 32
* 40 38
+ 80 81
+ 79 82
* 67 61
* 52 73
+ 84 85
+ 83 86
= 76 87
all 88
all 89
all 90
all 91
all 92
+ 23 22
+ 5 94
* 95 95
+ 15 11
+ 21 97
* 98 98
+ 96 99
+ 20 34
+ 101 31
* 3 102
+ 4 28
+ 104 37
* 6 105
+ 103 106
* 107 102
* 6 102
* 3 105
+ 109 110
* 111 105
+ 108 112
+ 100 113
+ 4 57
* 115 3
+ 13 34
* 117 10
+ 116 118
+ 54 119
* 52 120
* 117 3
* 115 10
+ 122 123
+ 69 124
* 67 125
+ 121 126
+ 114 127
* 98 95
* 95 98
+ 129 130
* 111 102
* 107 105
+ 132 133
+ 131 134
* 67 120
* 52 125
+ 136 137
+ 135 138
= 128 139
all 140
all 141
all 142
all 143
all 144
+ 13 12
* 146 10
+ 4 8
* 148 3
+ 147 149
+ 5 150
* 151 151
* 148 10
* 146 3
+ 153 154
+ 21 155
* 156 156
+ 152 157
+ 29 37
* 3 159
+ 35 31
* 6 161
+ 160 162
* 163 159
* 6 159
* 3 161
+ 165 166
* 167 161
+ 164 168
+ 158 169
* 148 7
+ 154 171
+ 49 172
* 173 61
* 146 7
+ 149 175
+ 64 176
* 177 73
+ 174 178
+ 170 179
* 156 151
* 151 156
+ 181 182
* 167 159
* 163 161
+ 184 185
+ 183 186
* 177 61
* 173 73
+ 188 189
+ 187 190
= 180 191
all 192
all 193
all 194
all 195
all 196
+ 154 153
+ 5 198
* 199 199
+ 149 147
+ 21 201
* 202 202
+ 200 203
+ 101 37
* 3 205
+ 104 31
* 6 207
+ 206 208
* 209 205
* 6 205
* 3 207
+ 211 212
* 213 207
+ 210 214
+ 204 215
* 173 120
* 177 125
+ 217 218
+ 216 219
* 202 199
* 199 202
+ 221 222
* 213 205
* 209 207
+ 224 225
+ 223 226
* 177 120
* 173 125
+ 228 229
+ 227 230
= 220 231
all 232
all 233
all 234
all 235
all 236
+ 5 24
* 238 238
+ 21 16
* 240 240
+ 239 241
+ 242 82
+ 49 66
+ 54 72
* 244 245
+ 64 51
+ 69 60
* 247 248
+ 246 249
+ 243 250
* 240 238
* 238 240
+ 252 253
+ 254 46
* 247 245
* 244 248
+ 256 257
+ 255 258
= 251 259
all 260
all 261
all 262
all 263
all 264
+ 5 97
* 266 266
+ 21 94
* 268 268
+ 267 269
+ 270 134
+ 54 124
* 244 272
+ 69 119
* 247 274
+ 273 275
+ 271 276
* 268 266
* 266 268
+ 278 279
+ 280 113
* 247 272
* 244 274
+ 282 283
+ 281 284
= 277 285
all 286
all 287
all 288
all 289
all 290
+ 5 155
* 292 292
+ 21 150
* 294 294
+ 293 295
+ 296 186
+ 49 176
* 298 245
+ 64 172
* 300 248
+ 299 301
+ 297 302
* 294 292
* 292 294
+ 304 305
+ 306 169
* 300 245
* 298 248
+ 308 309
+ 307 310
= 303 311
all 312
all 313
all 314
all 315
all 316
+ 5 201
* 318 318
+ 21 198
* 320 320
+ 319 321
+ 322 226
* 298 272
* 300 274
+ 324 325
+ 323 326
* 320 318
* 318 320
+ 328 329
+ 330 215
* 300 272
* 298 274
+ 332 333
+ 331 334
= 327 335
all 336
all 337
all 338
all 339
all 340
+ 20 19
+ 342 16
* 343 343
+ 4 2
+ 345 24
* 346 346
+ 344 347
+ 36 19
+ 29 349
* 3 350
+ 4 30
+ 35 352
* 6 353
+ 351 354
* 355 350
* 6 350
* 3 353
+ 357 358
* 359 353
+ 356 360
+ 348 361
+ 4 53
+ 363 60
* 52 364
+ 68 19
+ 366 72
* 67 367
+ 365 368
+ 362 369
* 346 343
* 343 346
+ 371 372
* 359 350
* 355 353
+ 374 375
+ 373 376
* 67 364
* 52 367
+ 378 379
+ 377 380
= 370 381
all 382
all 383
all 384
all 385
all 386
+ 342 94
* 388 388
+ 345 97
* 390 390
+ 389 391
+ 101 349
* 3 393
+ 104 352
* 6 395
+ 394 396
* 397 393
* 6 393
* 3 395
+ 399 400
* 401 395
+ 398 402
+ 392 403
+ 363 119
* 52 405
+ 366 124
* 67 407
+ 406 408
+ 404 409
* 390 388
* 388 390
+ 411 412
* 401 393
* 397 395
+ 414 415
+ 413 416
* 67 405
* 52 407
+ 418 419
+ 417 420
= 410 421
all 422
all 423
all 424
all 425
all 426
+ 342 150
* 428 428
+ 345 155
* 430 430
+ 429 431
+ 29 352
* 3 433
+ 35 349
* 6 435
+ 434 436
* 437 433
* 6 433
* 3 435
+ 439 440
* 441 435
+ 438 442
+ 432 443
* 173 364
* 177 367
+ 445 446
+ 444 447
* 430 428
* 428 430
+ 449 450
* 441 433
* 437 435
+ 452 453
+ 451 454
* 177 364
* 173 367
+ 456 457
+ 455 458
= 448 459
all 460
all 461
all 462
all 463
all 464
+ 342 198
* 466 466
+ 345 201
* 468 468
+ 467 469
+ 101 352
* 3 471
+ 104 349
* 6 473
+ 472 474
* 475 471
* 6 471
* 3 473
+ 477 478
* 479 473
+ 476 480
+ 470 481
* 173 405
* 177 407
+ 483 484
+ 482 485
* 468 466
* 466 468
+ 487 488
* 479 471
* 475 473
+ 490 491
+ 489 492
* 177 405
* 173 407
+ 494 495
+ 493 496
= 486 497
all 498
all 499
all 500
all 501
all 502
+ 342 24
* 504 504
+ 345 16
* 506 506
+ 505 507
+ 508 376
+ 363 72
* 244 510
+ 366 60
* 247 512
+ 511 513
+ 509 514
* 506 504
* 504 506
+ 516 517
+ 518 361
* 247 510
* 244 512
+ 520 521
+ 519 522
= 515 523
all 524
all 525
all 526
all 527
all 528
+ 342 97
* 530 530
+ 345 94
* 532 532
+ 531 533
+ 534 416
+ 363 124
* 244 536
+ 366 119
* 247 538
+ 537 539
+ 535 540
* 532 530
* 530 532
+ 542 543
+ 544 403
* 247 536
* 244 538
+ 546 547
+ 545 548
= 541 549
all 550
all 551
all 552
all 553
all 554
+ 342 155
* 556 556
+ 345 150
* 558 558
+ 557 559
+ 560 454
* 298 510
* 300 512
+ 562 563
+ 561 564
* 558 556
* 556 558
+ 566 567
+ 568 443
* 300 510
* 298 512
+ 570 571
+ 569 572
= 565 573
all 574
all 575
all 576
all 577
all 578
+ 342 201
* 580 580
+ 345 198
* 582 582
+ 581 583
+ 584 492
* 298 536
* 300 538
+ 586 587
+ 585 588
* 582 580
* 580 582
+ 590 591
+ 592 481
* 300 536
* 298 538
+ 594 595
+ 593 596
= 589 597
all 598
all 599
all 600
all 601
all 602
+ 241 239
+ 166 165
* 605 161
+ 162 160
* 607 159
+ 606 608
+ 604 609
+ 20 48
+ 611 51
* 612 61
+ 4 63
+ 614 66
* 615 73
+ 613 616
+ 610 617
+ 253 252
* 607 161
* 605 159
+ 620 621
+ 619 622
* 615 61
* 612 73
+ 624 625
+ 623 626
= 618 627
all 628
all 629
all 630
all 631
all 632
+ 269 267
+ 212 211
* 635 207
+ 208 206
* 637 205
+ 636 638
+ 634 639
* 612 120
* 615 125
+ 641 642
+ 640 643
+ 279 278
* 637 207
* 635 205
+ 646 647
+ 645 648
* 615 120
* 612 125
+ 650 651
+ 649 652
= 644 653
all 654
all 655
all 656
all 657
all 658
+ 295 293
+ 43 42
* 661 38
+ 39 33
* 663 32
+ 662 664
+ 660 665
+ 611 172
* 667 61
+ 614 176
* 669 73
+ 668 670
+ 666 671
+ 305 304
* 663 38
* 661 32
+ 674 675
+ 673 676
* 669 61
* 667 73
+ 678 679
+ 677 680
= 672 681
all 682
all 683
all 684
all 685
all 686
+ 321 319
+ 110 109
* 689 105
+ 106 103
* 691 102
+ 690 692
+ 688 693
* 667 120
* 669 125
+ 695 696
+ 694 697
+ 329 328
* 691 105
* 689 102
+ 700 701
+ 699 702
* 669 120
* 667 125
+ 704 705
+ 703 706
= 698 707
all 708
all 709
all 710
all 711
all 712
+ 26 18
+ 714 622
+ 611 66
* 716 245
+ 614 51
* 718 248
+ 717 719
+ 715 720
+ 78 77
+ 722 609
* 718 245
* 716 248
+ 724 725
+ 723 726
= 721 727
all 728
all 729
all 730
all 731
all 732
+ 99 96
+ 734 648
* 716 272
* 718 274
+ 736 737
+ 735 738
+ 130 129
+ 740 639
* 718 272
* 716 274
+ 742 743
+ 741 744
= 739 745
all 746
all 747
all 748
all 749
all 750
+ 157 152
+ 752 676
+ 611 176
* 754 245
+ 614 172
* 756 248
+ 755 757
+ 753 758
+ 182 181
+ 760 665
* 756 245
* 754 248
+ 762 763
+ 761 764
= 759 765
all 766
all 767
all 768
all 769
all 770
+ 203 200
+ 772 702
* 754 272
* 756 274
+ 774 775
+ 773 776
+ 222 221
+ 778 693
* 756 272
* 754 274
+ 780 781
+ 779 782
= 777 783
all 784
all 785
all 786
all 787
all 788
+ 507 505
+ 440 439
* 791 435
+ 436 434
* 793 433
+ 792 794
+ 790 795
* 612 364
* 615 367
+ 797 798
+ 796 799
+ 517 516
* 793 435
* 791 433
+ 802 803
+ 801 804
* 615 364
* 612 367
+ 806 807
+ 805 808
= 800 809
all 810
all 811
all 812
all 813
all 814
+ 533 531
+ 478 477
* 817 473
+ 474 472
* 819 471
+ 818 820
+ 816 821
* 612 405
* 615 407
+ 823 824
+ 822 825
+ 543 542
* 819 473
* 817 471
+ 828 829
+ 827 830
* 615 405
* 612 407
+ 832 833
+ 831 834
= 826 835
all 836
all 837
all 838
all 839
all 840
+ 559 557
+ 358 357
* 843 353
+ 354 351
* 845 350
+ 844 846
+ 842 847
* 667 364
* 669 367
+ 849 850
+ 848 851
+ 567 566
* 845 353
* 843 350
+ 854 855
+ 853 856
* 669 364
* 667 367
+ 858 859
+ 857 860
= 852 861
all 862
all 863
all 864
all 865
all 866
+ 583 581
+ 400 399
* 869 395
+ 396 394
* 871 393
+ 870 872
+ 868 873
* 667 405
* 669 407
+ 875 876
+ 874 877
+ 591 590
* 871 395
* 869 393
+ 880 881
+ 879 882
* 669 405
* 667 407
+ 884 885
+ 883 886
= 878 887
all 888
all 889
all 890
all 891
all 892
+ 347 344
+ 894 804
* 716 510
* 718 512
+ 896 897
+ 895 898
+ 372 371
+ 900 795
* 718 510
* 716 512
+ 902 903
+ 901 904
= 899 905
all 906
all 907
all 908
all 909
all 910
+ 391 389
+ 912 830
* 716 536
* 718 538
+ 914 915
+ 913 916
+ 412 411
+ 918 821
* 718 536
* 716 538
+ 920 921
+ 919 922
= 917 923
all 924
all 925
all 926
all 927
all 928
+ 431 429
+ 930 856
* 754 510
* 756 512
+ 932 933
+ 931 934
+ 450 449
+ 936 847
* 756 510
* 754 512
+ 938 939
+ 937 940
= 935 941
all 942
all 943
all 944
all 945
all 946
+ 469 467
+ 948 882
* 754 536
* 756 538
+ 950 951
+ 949 952
+ 488 487
+ 954 873
* 756 536
* 754 538
+ 956 957
+ 955 958
= 953 959
all 960
all 961
all 962
all 963
all 964
bot
imp 965 966
imp 947 967
imp 968 966
imp 969 966
imp 929 970
imp 971 966
imp 972 966
imp 911 973
imp 974 966
imp 975 966
imp 893 976
imp 977 966
imp 978 966
imp 867 979
imp 980 966
imp 981 966
imp 841 982
imp 983 966
imp 984 966
imp 815 985
imp 986 966
imp 987 966
imp 789 988
imp 989 966
imp 990 966
imp 771 991
imp 992 966
imp 993 966
imp 751 994
imp 995 966
imp 996 966
imp 733 997
imp 998 966
imp 999 966
imp 713 1000
imp 1001 966
imp 1002 966
imp 687 1003
imp 1004 966
imp 1005 966
imp 659 1006
imp 1007 966
imp 1008 966
imp 633 1009
imp 1010 966
imp 1011 966
imp 603 1012
imp 1013 966
imp 1014 966
imp 579 1015
imp 1016 966
imp 1017 966
imp 555 1018
imp 1019 966
imp 1020 966
imp 529 1021
imp 1022 966
imp 1023 966
imp 503 1024
imp 1025 966
imp 1026 966
imp 465 1027
imp 1028 966
imp 1029 966
imp 427 1030
imp 1031 966
imp 1032 966
imp 387 1033
imp 1034 966
imp 1035 966
imp 341 1036
imp 1037 966
imp 1038 966
imp 317 1039
imp 1040 966
imp 1041 966
imp 291 1042
imp 1043 966
imp 1044 966
imp 265 1045
imp 1046 966
imp 1047 966
imp 237 1048
imp 1049 966
imp 1050 966
imp 197 1051
imp 1052 966
imp 1053 966
imp 145 1054
imp 1055 966
imp 1056 966
imp 93 1057
imp 1058 966"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
v n4
v n3
* 69 70
* 0 0
+ 71 72
+ 50 72
* 74 1
* 0 5
* 17 0
+ 76 77
* 78 0
+ 75 79
+ 73 80
* 81 81
* 0 70
* 69 0
+ 83 84
* 78 1
* 74 0
+ 86 87
+ 85 88
* 89 89
+ 82 90
* 69 1
+ 92 72
* 5 70
+ 94 72
+ 93 95
* 0 96
+ 36 84
* 5 0
+ 83 99
+ 98 100
* 17 101
+ 97 102
* 103 96
* 17 96
* 0 101
+ 105 106
* 107 101
+ 104 108
+ 91 109
* 0 69
+ 111 84
* 74 5
+ 113 79
+ 112 114
* 70 70
+ 116 72
+ 36 77
* 118 1
+ 51 72
* 120 0
+ 119 121
+ 117 122
* 115 123
* 69 69
+ 125 72
* 78 5
+ 127 87
+ 126 128
* 70 0
+ 83 130
* 120 1
* 118 0
+ 132 133
+ 131 134
* 129 135
+ 124 136
+ 110 137
* 89 81
* 81 89
+ 139 140
* 107 96
* 103 101
+ 142 143
+ 141 144
* 129 123
* 115 135
+ 146 147
+ 145 148
= 138 149
all 150
all 151
all 152
all 153
all 154
+ 87 86
+ 73 156
* 157 157
+ 79 75
+ 85 159
* 160 160
+ 158 161
+ 84 36
+ 163 95
* 0 164
+ 72 92
+ 166 100
* 17 167
+ 165 168
* 169 164
* 17 164
* 0 167
+ 171 172
* 173 167
+ 170 174
+ 162 175
+ 72 51
* 177 0
+ 77 36
* 179 1
+ 178 180
+ 117 181
* 115 182
* 179 0
* 177 1
+ 184 185
+ 131 186
* 129 187
+ 183 188
+ 176 189
* 160 157
* 157 160
+ 191 192
* 173 164
* 169 167
+ 194 195
+ 193 196
* 129 182
* 115 187
+ 198 199
+ 197 200
= 190 201
all 202
all 203
all 204
all 205
all 206
+ 77 76
* 208 1
+ 72 50
* 210 0
+ 209 211
+ 73 212
* 213 213
* 210 1
* 208 0
+ 215 216
+ 85 217
* 218 218
+ 214 219
+ 93 100
* 0 221
+ 98 95
* 17 223
+ 222 224
* 225 221
* 17 221
* 0 223
+ 227 228
* 229 223
+ 226 230
+ 220 231
* 210 5
+ 216 233
+ 112 234
* 235 123
* 208 5
+ 211 237
+ 126 238
* 239 135
+ 236 240
+ 232 241
* 218 213
* 213 218
+ 243 244
* 229 221
* 225 223
+ 246 247
+ 245 248
* 239 123
* 235 135
+ 250 251
+ 249 252
= 242 253
all 254
all 255
all 256
all 257
all 258
+ 216 215
+ 73 260
* 261 261
+ 211 209
+ 85 263
* 264 264
+ 262 265
+ 163 100
* 0 267
+ 166 95
* 17 269
+ 268 270
* 271 267
* 17 267
* 0 269
+ 273 274
* 275 269
+ 272 276
+ 266 277
* 235 182
* 239 187
+ 279 280
+ 278 281
* 264 261
* 261 264
+ 283 284
* 275 267
* 271 269
+ 286 287
+ 285 288
* 239 182
* 235 187
+ 290 291
+ 289 292
= 282 293
all 294
all 295
all 296
all 297
all 298
+ 73 88
* 300 300
+ 85 80
* 302 302
+ 301 303
+ 304 144
+ 112 128
+ 117 134
* 306 307
+ 126 114
+ 131 122
* 309 310
+ 308 311
+ 305 312
* 302 300
* 300 302
+ 314 315
+ 316 109
* 309 307
* 306 310
+ 318 319
+ 317 320
= 313 321
all 322
all 323
all 324
all 325
all 326
+ 73 159
* 328 328
+ 85 156
* 330 330
+ 329 331
+ 332 196
+ 117 186
* 306 334
+ 131 181
* 309 336
+ 335 337
+ 333 338
* 330 328
* 328 330
+ 340 341
+ 342 175
* 309 334
* 306 336
+ 344 345
+ 343 346
= 339 347
all 348
all 349
all 350
all 351
all 352
+ 73 217
* 354 354
+ 85 212
* 356 356
+ 355 357
+ 358 248
+ 112 238
* 360 307
+ 126 234
* 362 310
+ 361 363
+ 359 364
* 356 354
* 354 356
+ 366 367
+ 368 231
* 362 307
* 360 310
+ 370 371
+ 369 372
= 365 373
all 374
all 375
all 376
all 377
all 378
+ 73 263
* 380 380
+ 85 260
* 382 382
+ 381 383
+ 384 288
* 360 334
* 362 336
+ 386 387
+ 385 388
* 382 380
* 380 382
+ 390 391
+ 392 277
* 362 334
* 360 336
+ 394 395
+ 393 396
= 389 397
all 398
all 399
all 400
all 401
all 402
+ 84 83
+ 404 80
* 405 405
+ 72 71
+ 407 88
* 408 408
+ 406 409
+ 99 83
+ 93 411
* 0 412
+ 72 94
+ 98 414
* 17 415
+ 413 416
* 417 412
* 17 412
* 0 415
+ 419 420
* 421 415
+ 418 422
+ 410 423
+ 72 116
+ 425 122
* 115 426
+ 130 83
+ 428 134
* 129 429
+ 427 430
+ 424 431
* 408 405
* 405 408
+ 433 434
* 421 412
* 417 415
+ 436 437
+ 435 438
* 129 426
* 115 429
+ 440 441
+ 439 442
= 432 443
all 444
all 445
all 446
all 447
all 448
+ 404 156
* 450 450
+ 407 159
* 452 452
+ 451 453
+ 163 411
* 0 455
+ 166 414
* 17 457
+ 456 458
* 459 455
* 17 455
* 0 457
+ 461 462
* 463 457
+ 460 464
+ 454 465
+ 425 181
* 115 467
+ 428 186
* 129 469
+ 468 470
+ 466 471
* 452 450
* 450 452
+ 473 474
* 463 455
* 459 457
+ 476 477
+ 475 478
* 129 467
* 115 469
+ 480 481
+ 479 482
= 472 483
all 484
all 485
all 486
all 487
all 488
+ 404 212
* 490 490
+ 407 217
* 492 492
+ 491 493
+ 93 414
* 0 495
+ 98 411
* 17 497
+ 496 498
* 499 495
* 17 495
* 0 497
+ 501 502
* 503 497
+ 500 504
+ 494 505
* 235 426
* 239 429
+ 507 508
+ 506 509
* 492 490
* 490 492
+ 511 512
* 503 495
* 499 497
+ 514 515
+ 513 516
* 239 426
* 235 429
+ 518 519
+ 517 520
= 510 521
all 522
all 523
all 524
all 525
all 526
+ 404 260
* 528 528
+ 407 263
* 530 530
+ 529 531
+ 163 414
* 0 533
+ 166 411
* 17 535
+ 534 536
* 537 533
* 17 533
* 0 535
+ 539 540
* 541 535
+ 538 542
+ 532 543
* 235 467
* 239 469
+ 545 546
+ 544 547
* 530 528
* 528 530
+ 549 550
* 541 533
* 537 535
+ 552 553
+ 551 554
* 239 467
* 235 469
+ 556 557
+ 555 558
= 548 559
all 560
all 561
all 562
all 563
all 564
+ 404 88
* 566 566
+ 407 80
* 568 568
+ 567 569
+ 570 438
+ 425 134
* 306 572
+ 428 122
* 309 574
+ 573 575
+ 571 576
* 568 566
* 566 568
+ 578 579
+ 580 423
* 309 572
* 306 574
+ 582 583
+ 581 584
= 577 585
all 586
all 587
all 588
all 589
all 590
+ 404 159
* 592 592
+ 407 156
* 594 594
+ 593 595
+ 596 478
+ 425 186
* 306 598
+ 428 181
* 309 600
+ 599 601
+ 597 602
* 594 592
* 592 594
+ 604 605
+ 606 465
* 309 598
* 306 600
+ 608 609
+ 607 610
= 603 611
all 612
all 613
all 614
all 615
all 616
+ 404 217
* 618 618
+ 407 212
* 620 620
+ 619 621
+ 622 516
* 360 572
* 362 574
+ 624 625
+ 623 626
* 620 618
* 618 620
+ 628 629
+ 630 505
* 362 572
* 360 574
+ 632 633
+ 631 634
= 627 635
all 636
all 637
all 638
all 639
all 640
+ 404 263
* 642 642
+ 407 260
* 644 644
+ 643 645
+ 646 554
* 360 598
* 362 600
+ 648 649
+ 647 650
* 644 642
* 642 644
+ 652 653
+ 654 543
* 362 598
* 360 600
+ 656 657
+ 655 658
= 651 659
all 660
all 661
all 662
all 663
all 664
+ 303 301
+ 228 227
* 667 223
+ 224 222
* 669 221
+ 668 670
+ 666 671
+ 84 111
+ 673 114
* 674 123
+ 72 125
+ 676 128
* 677 135
+ 675 678
+ 672 679
+ 315 314
* 669 223
* 667 221
+ 682 683
+ 681 684
* 677 123
* 674 135
+ 686 687
+ 685 688
= 680 689
all 690
all 691
all 692
all 693
all 694
+ 331 329
+ 274 273
* 697 269
+ 270 268
* 699 267
+ 698 700
+ 696 701
* 674 182
* 677 187
+ 703 704
+ 702 705
+ 341 340
* 699 269
* 697 267
+ 708 709
+ 707 710
* 677 182
* 674 187
+ 712 713
+ 711 714
= 706 715
all 716
all 717
all 718
all 719
all 720
+ 357 355
+ 106 105
* 723 101
+ 102 97
* 725 96
+ 724 726
+ 722 727
+ 673 234
* 729 123
+ 676 238
* 731 135
+ 730 732
+ 728 733
+ 367 366
* 725 101
* 723 96
+ 736 737
+ 735 738
* 731 123
* 729 135
+ 740 741
+ 739 742
= 734 743
all 744
all 745
all 746
all 747
all 748
+ 383 381
+ 172 171
* 751 167
+ 168 165
* 753 164
+ 752 754
+ 750 755
* 729 182
* 731 187
+ 757 758
+ 756 759
+ 391 390
* 753 167
* 751 164
+ 762 763
+ 761 764
* 731 182
* 729 187
+ 766 767
+ 765 768
= 760 769
all 770
all 771
all 772
all 773
all 774
+ 90 82
+ 776 684
+ 673 128
* 778 307
+ 676 114
* 780 310
+ 779 781
+ 777 782
+ 140 139
+ 784 671
* 780 307
* 778 310
+ 786 787
+ 785 788
= 783 789
all 790
all 791
all 792
all 793
all 794
+ 161 158
+ 796 710
* 778 334
* 780 336
+ 798 799
+ 797 800
+ 192 191
+ 802 701
* 780 334
* 778 336
+ 804 805
+ 803 806
= 801 807
all 808
all 809
all 810
all 811
all 812
+ 219 214
+ 814 738
+ 673 238
* 816 307
+ 676 234
* 818 310
+ 817 819
+ 815 820
+ 244 243
+ 822 727
* 818 307
* 816 310
+ 824 825
+ 823 826
= 821 827
all 828
all 829
all 830
all 831
all 832
+ 265 262
+ 834 764
* 816 334
* 818 336
+ 836 837
+ 835 838
+ 284 283
+ 840 755
* 818 334
* 816 336
+ 842 843
+ 841 844
= 839 845
all 846
all 847
all 848
all 849
all 850
+ 569 567
+ 502 501
* 853 497
+ 498 496
* 855 495
+ 854 856
+ 852 857
* 674 426
* 677 429
+ 859 860
+ 858 861
+ 579 578
* 855 497
* 853 495
+ 864 865
+ 863 866
* 677 426
* 674 429
+ 868 869
+ 867 870
= 862 871
all 872
all 873
all 874
all 875
all 876
+ 595 593
+ 540 539
* 879 535
+ 536 534
* 881 533
+ 880 882
+ 878 883
* 674 467
* 677 469
+ 885 886
+ 884 887
+ 605 604
* 881 535
* 879 533
+ 890 891
+ 889 892
* 677 467
* 674 469
+ 894 895
+ 893 896
= 888 897
all 898
all 899
all 900
all 901
all 902
+ 621 619
+ 420 419
* 905 415
+ 416 413
* 907 412
+ 906 908
+ 904 909
* 729 426
* 731 429
+ 911 912
+ 910 913
+ 629 628
* 907 415
* 905 412
+ 916 917
+ 915 918
* 731 426
* 729 429
+ 920 921
+ 919 922
= 914 923
all 924
all 925
all 926
all 927
all 928
+ 645 643
+ 462 461
* 931 457
+ 458 456
* 933 455
+ 932 934
+ 930 935
* 729 467
* 731 469
+ 937 938
+ 936 939
+ 653 652
* 933 457
* 931 455
+ 942 943
+ 941 944
* 731 467
* 729 469
+ 946 947
+ 945 948
= 940 949
all 950
all 951
all 952
all 953
all 954
+ 409 406
+ 956 866
* 778 572
* 780 574
+ 958 959
+ 957 960
+ 434 433
+ 962 857
* 780 572
* 778 574
+ 964 965
+ 963 966
= 961 967
all 968
all 969
all 970
all 971
all 972
+ 453 451
+ 974 892
* 778 598
* 780 600
+ 976 977
+ 975 978
+ 474 473
+ 980 883
* 780 598
* 778 600
+ 982 983
+ 981 984
= 979 985
all 986
all 987
all 988
all 989
all 990
+ 493 491
+ 992 918
* 816 572
* 818 574
+ 994 995
+ 993 996
+ 512 511
+ 998 909
* 818 572
* 816 574
+ 1000 1001
+ 999 1002
= 997 1003
all 1004
all 1005
all 1006
all 1007
all 1008
+ 531 529
+ 1010 944
* 816 598
* 818 600
+ 1012 1013
+ 1011 1014
+ 550 549
+ 1016 935
* 818 598
* 816 600
+ 1018 1019
+ 1017 1020
= 1015 1021
all 1022
all 1023
all 1024
all 1025
all 1026
bot
imp 1027 1028
imp 1009 1029
imp 1030 1028
imp 1031 1028
imp 991 1032
imp 1033 1028
imp 1034 1028
imp 973 1035
imp 1036 1028
imp 1037 1028
imp 955 1038
imp 1039 1028
imp 1040 1028
imp 929 1041
imp 1042 1028
imp 1043 1028
imp 903 1044
imp 1045 1028
imp 1046 1028
imp 877 1047
imp 1048 1028
imp 1049 1028
imp 851 1050
imp 1051 1028
imp 1052 1028
imp 833 1053
imp 1054 1028
imp 1055 1028
imp 813 1056
imp 1057 1028
imp 1058 1028
imp 795 1059
imp 1060 1028
imp 1061 1028
imp 775 1062
imp 1063 1028
imp 1064 1028
imp 749 1065
imp 1066 1028
imp 1067 1028
imp 721 1068
imp 1069 1028
imp 1070 1028
imp 695 1071
imp 1072 1028
imp 1073 1028
imp 665 1074
imp 1075 1028
imp 1076 1028
imp 641 1077
imp 1078 1028
imp 1079 1028
imp 617 1080
imp 1081 1028
imp 1082 1028
imp 591 1083
imp 1084 1028
imp 1085 1028
imp 565 1086
imp 1087 1028
imp 1088 1028
imp 527 1089
imp 1090 1028
imp 1091 1028
imp 489 1092
imp 1093 1028
imp 1094 1028
imp 449 1095
imp 1096 1028
imp 1097 1028
imp 403 1098
imp 1099 1028
imp 1100 1028
imp 379 1101
imp 1102 1028
imp 1103 1028
imp 353 1104
imp 1105 1028
imp 1106 1028
imp 327 1107
imp 1108 1028
imp 1109 1028
imp 299 1110
imp 1111 1028
imp 1112 1028
imp 259 1113
imp 1114 1028
imp 1115 1028
imp 207 1116
imp 1117 1028
hyp
mp 155 1119 1119
mp 207 1119 1119
mp 259 1119 1119
mp 299 1119 1119
mp 327 1119 1119
mp 353 1119 1119
mp 379 1119 1119
mp 403 1119 1119
mp 449 1119 1119
mp 489 1119 1119
mp 527 1119 1119
mp 565 1119 1119
mp 591 1119 1119
mp 617 1119 1119
mp 641 1119 1119
mp 665 1119 1119
mp 695 1119 1119
mp 721 1119 1119
mp 749 1119 1119
mp 775 1119 1119
mp 795 1119 1119
mp 813 1119 1119
mp 833 1119 1119
mp 851 1119 1119
mp 877 1119 1119
mp 903 1119 1119
mp 929 1119 1119
mp 955 1119 1119
mp 973 1119 1119
mp 991 1119 1119
mp 1009 1119 1119
mp 1027 1150 1119
intro 1151
mp 1031 1149 1152
intro 1153
mp 1034 1148 1154
intro 1155
mp 1037 1147 1156
intro 1157
mp 1040 1146 1158
intro 1159
mp 1043 1145 1160
intro 1161
mp 1046 1144 1162
intro 1163
mp 1049 1143 1164
intro 1165
mp 1052 1142 1166
intro 1167
mp 1055 1141 1168
intro 1169
mp 1058 1140 1170
intro 1171
mp 1061 1139 1172
intro 1173
mp 1064 1138 1174
intro 1175
mp 1067 1137 1176
intro 1177
mp 1070 1136 1178
intro 1179
mp 1073 1135 1180
intro 1181
mp 1076 1134 1182
intro 1183
mp 1079 1133 1184
intro 1185
mp 1082 1132 1186
intro 1187
mp 1085 1131 1188
intro 1189
mp 1088 1130 1190
intro 1191
mp 1091 1129 1192
intro 1193
mp 1094 1128 1194
intro 1195
mp 1097 1127 1196
intro 1197
mp 1100 1126 1198
intro 1199
mp 1103 1125 1200
intro 1201
mp 1106 1124 1202
intro 1203
mp 1109 1123 1204
intro 1205
mp 1112 1122 1206
intro 1207
mp 1115 1121 1208
intro 1209
mp 1118 1120 1210
intro 1211
intro 1212
v n5
* 1214 69
+ 72 1215
* 70 17
+ 72 1217
* 1218 0
* 0 17
+ 130 1220
* 1221 5
+ 1219 1222
+ 1216 1223
* 1224 1224
* 1214 0
+ 1226 111
* 1221 0
* 1218 5
+ 1228 1229
+ 1227 1230
* 1231 1231
+ 1225 1232
* 1214 5
+ 72 1234
* 17 69
+ 72 1236
+ 1235 1237
* 70 1238
+ 1226 76
+ 77 111
+ 1240 1241
* 0 1242
+ 1239 1243
* 1244 1238
* 0 1238
* 70 1242
+ 1246 1247
* 1248 1242
+ 1245 1249
+ 1233 1250
* 0 1214
+ 1226 1252
* 1221 17
+ 1219 1254
+ 1253 1255
+ 130 76
* 1257 0
* 70 5
+ 72 1259
* 1260 5
+ 1258 1261
+ 676 1262
* 1256 1263
* 1214 1214
+ 72 1265
* 1218 17
+ 1228 1267
+ 1266 1268
* 1260 0
* 1257 5
+ 1270 1271
+ 673 1272
* 1269 1273
+ 1264 1274
+ 1251 1275
= 1276 1
* 17 17
* 5 1278
* 5 1279
* 1 1280
* 1 1281
* 17 125
* 1 1283
* 1 1284
* 70 69
* 17 1286
* 5 1287
* 1 1288
* 17 116
* 5 1290
* 5 1291
* 70 125
* 70 1293
+ 1292 1294
+ 1289 1295
+ 1289 1296
+ 1285 1297
+ 1282 1298
* 1231 1224
* 1224 1231
+ 1300 1301
* 1248 1238
* 1244 1242
+ 1303 1304
+ 1302 1305
* 1269 1263
* 1256 1273
+ 1307 1308
+ 1306 1309
= 1 1310
= 1310 1
+ 1289 1289
+ 1285 1295
+ 1282 1314
+ 1313 1315
* 69 1214
* 70 1317
* 17 1318
* 5 1319
+ 1320 1320
* 17 1290
* 5 1322
* 5 1323
* 70 1265
* 5 1325
* 5 1326
* 17 1293
* 17 1328
* 69 1265
* 69 1330
+ 1329 1331
+ 1327 1332
+ 1324 1333
+ 1321 1334
= 1335 1
+ 1285 1296
+ 1282 1337
+ 1289 1338
+ 1320 1332
+ 1327 1340
+ 1324 1341
+ 1320 1342
= 1343 1
+ 1289 1337
+ 1282 1345
+ 1320 1341
+ 1324 1347
+ 1324 1
= 1348 1349
+ 1327 1
+ 1320 1351
+ 1320 1
+ 1327 1353
= 1352 1354
v n6
* 1214 1356
* 69 1357
* 70 1358
* 17 1359
+ 1360 8
+ 1360 1
+ 5 1362
= 1361 1363
all 1364
spec 34 1289 1119
spec 1365 1285 1366
spec 1355 1296 1367
refl 1346
law 1369
subst 1350 1345 1298 1368 1370
+ 1320 1349
+ 1324 1353
= 1372 1373
spec 1365 1282 1366
spec 1374 1337 1375
subst 1344 1346 1299 1371 1376
+ 1289 1315
+ 1289 1378
+ 1320 1334
+ 1320 1380
= 1381 1353
= 1380 1
+ 1289 1314
+ 1282 1384
+ 1320 1333
+ 1324 1386
= 1387 1349
spec 1355 1295 1367
refl 1385
law 1390
subst 1388 1384 1337 1389 1391
spec 1374 1314 1375
subst 1383 1385 1338 1392 1393
refl 1379
law 1395
subst 1382 1378 1338 1394 1396
+ 1321 1
+ 1320 1353
= 1398 1399
+ 1360 5
+ 1401 1
= 1402 1361
all 1403
spec 23 1289 1119
spec 1404 1289 1405
spec 1400 1315 1406
subst 1336 1379 1339 1397 1407
subst 1336 1339 1299 1377 1408
+ 1313 1020
+ 1321 1309
= 1411 1398
= 1309 1
+ 1315 0
add0 1315
law 1415
+ 1315 1019
+ 1334 1308
+ 1334 1
= 1418 1419
= 1308 1
mul0 0
law 1422
* 0 600
* 0 1273
= 1425 36
= 1273 1
+ 0 0
add0 0
law 1429
+ 0 181
+ 0 1272
= 1432 2
= 1272 1
+ 0 180
+ 0 1271
= 1436 2
= 1271 1
spec 37 1 1119
= 1271 45
= 1257 1
+ 0 36
+ 0 76
= 1443 2
refl 1442
law 1445
subst 1444 36 0 1439 1446
+ 1 76
= 1257 1448
mul0 17
law 1450
refl 179
law 1452
subst 1449 77 0 1451 1453
subst 1441 1442 1428 1447 1454
subst 1441 1428 0 1430 1455
refl 180
law 1457
subst 1440 179 0 1456 1458
subst 1438 36 0 1439 1459
refl 1435
law 1461
subst 1437 180 0 1460 1462
+ 1 1271
= 1272 1464
= 1270 1
* 1 17
* 1467 0
mul0 1467
law 1469
* 1 0
= 1270 1471
= 1260 1
+ 0 1467
spec 3 1467 1119
+ 0 51
+ 0 1259
= 1477 2
* 70 1
* 1 70
= 1479 1480
spec 47 17 1119
spec 1481 1 1482
refl 1476
law 1484
subst 1478 51 1467 1483 1485
+ 1 1259
= 1260 1487
refl 177
law 1489
subst 1488 72 0 1423 1490
subst 1473 1476 1474 1486 1491
subst 1473 1474 1467 1475 1492
refl 178
law 1494
subst 1472 177 1467 1493 1495
subst 1466 1468 0 1470 1496
refl 181
law 1498
subst 1465 178 0 1497 1499
subst 1434 1435 1428 1463 1500
subst 1434 1428 0 1430 1501
refl 1431
law 1503
subst 1433 181 0 1502 1504
+ 1 1272
= 1273 1506
= 673 1
+ 0 83
+ 0 111
= 1510 2
spec 37 70 1119
refl 1509
law 1513
subst 1511 83 0 1512 1514
+ 1 111
= 673 1516
mul0 70
law 1518
refl 428
law 1520
subst 1517 130 0 1519 1521
subst 1508 1509 1428 1515 1522
subst 1508 1428 0 1430 1523
refl 600
law 1525
subst 1507 428 0 1524 1526
subst 1427 1431 1428 1505 1527
subst 1427 1428 0 1430 1528
refl 1424
law 1530
subst 1426 600 0 1529 1531
* 1 1273
= 1308 1533
= 1256 1
+ 0 238
+ 0 1255
= 1537 2
= 1255 1
+ 0 237
+ 0 1254
= 1541 2
= 1254 1
spec 37 5 1119
= 1254 1467
= 1221 1
+ 0 1220
= 1547 2
refl 1443
law 1549
subst 1548 76 0 1544 1550
+ 1 1220
= 1221 1552
refl 208
law 1554
subst 1553 77 0 1451 1555
subst 1546 1443 1428 1551 1556
subst 1546 1428 0 1430 1557
refl 237
law 1559
subst 1545 208 0 1558 1560
subst 1543 76 0 1544 1561
refl 1540
law 1563
subst 1542 237 0 1562 1564
+ 1 1254
= 1255 1566
= 1219 1
* 5 17
* 1569 0
mul0 1569
law 1571
= 1219 1471
= 1218 1
+ 0 1569
spec 3 1569 1119
+ 0 50
+ 0 1217
= 1578 2
spec 1481 5 1482
refl 1577
law 1581
subst 1579 50 1569 1580 1582
+ 1 1217
= 1218 1584
refl 210
law 1586
subst 1585 72 0 1423 1587
subst 1574 1577 1575 1583 1588
subst 1574 1575 1569 1576 1589
refl 211
law 1591
subst 1573 210 1569 1590 1592
subst 1568 1570 0 1572 1593
refl 238
law 1595
subst 1567 211 0 1594 1596
subst 1539 1540 1428 1565 1597
subst 1539 1428 0 1430 1598
refl 1536
law 1600
subst 1538 238 0 1599 1601
+ 1 1255
= 1256 1603
= 1253 1
+ 0 1252
= 1606 2
spec 37 69 1119
refl 1510
law 1609
subst 1607 111 0 1608 1610
+ 1 1252
= 1253 1612
mul0 69
law 1614
refl 673
law 1616
subst 1613 84 0 1615 1617
subst 1605 1510 1428 1611 1618
subst 1605 1428 0 1430 1619
refl 816
law 1621
subst 1604 673 0 1620 1622
subst 1535 1536 1428 1602 1623
subst 1535 1428 0 1430 1624
refl 1019
law 1626
subst 1534 816 0 1625 1627
subst 1421 1424 72 1532 1628
subst 1421 72 0 1423 1629
refl 1417
law 1631
subst 1420 1019 0 1630 1632
+ 1 1308
= 1309 1634
= 1307 1
* 5 1569
+ 1637 125
* 1 1467
+ 1639 116
* 1638 1640
* 17 70
* 17 1642
+ 1643 1265
* 5 94
+ 1645 125
* 1644 1646
= 1647 1
+ 1282 1292
+ 1285 1294
+ 1649 1650
+ 1324 1329
+ 1327 1331
+ 1652 1653
= 1654 1
+ 1292 1650
+ 1282 1656
+ 1329 1653
+ 1324 1658
= 1659 1349
+ 1329 1351
+ 1329 1
+ 1327 1662
= 1661 1663
* 70 1330
* 70 1665
+ 1666 8
+ 1666 1
+ 5 1668
= 1667 1669
all 1670
spec 34 1292 1119
spec 1671 1285 1672
spec 1664 1294 1673
refl 1657
law 1675
subst 1660 1656 1314 1674 1676
+ 1652 1
+ 1324 1662
= 1678 1679
* 17 1294
* 17 1681
+ 1682 5
+ 1683 1
+ 1682 8
= 1684 1685
all 1686
spec 23 1282 1119
spec 1687 1292 1688
spec 1680 1650 1689
subst 1655 1657 1315 1677 1690
* 1637 1640
* 125 1640
+ 1692 1693
* 1643 1646
* 1265 1646
+ 1695 1696
= 1697 1
+ 1649 1693
+ 1652 1696
= 1700 1678
= 1696 1
* 125 1639
* 125 116
+ 1703 1704
* 1265 1645
* 1265 125
+ 1706 1707
= 1708 1
+ 1285 1704
+ 1327 1707
= 1711 1351
= 1707 1
* 70 1286
* 69 1714
* 69 1317
* 1214 1716
= 1717 1
* 69 1286
* 70 1719
* 1214 1317
* 69 1721
= 1722 92
= 1721 1
* 1286 69
* 1317 1
* 1214 1
* 69 1727
= 1726 1728
* 1234 1
* 1214 40
= 1730 1731
all 1732
spec 67 70 1119
spec 1733 69 1734
spec 1729 69 1735
* 71 69
* 1215 1214
* 1 1214
= 1738 1739
= 1727 1739
spec 47 69 1119
spec 1741 70 1742
refl 1737
law 1744
subst 1740 71 1286 1743 1745
= 1 1738
* 1215 1
* 1214 92
= 1748 1749
* 1356 5
* 1751 1
* 1356 40
= 1752 1753
all 1754
spec 67 69 1119
spec 1755 70 1756
spec 1750 69 1757
subst 1747 1737 1719 1758 1745
subst 1724 1737 1725 1746 1759
subst 1724 1725 1293 1736 1760
refl 1720
law 1762
subst 1723 1719 1293 1761 1763
* 1286 1286
spec 1729 1286 1735
* 71 1286
* 1215 1317
* 1 1317
= 1768 1769
refl 1767
law 1771
subst 1770 71 1286 1743 1772
= 1 1768
spec 1750 1286 1757
subst 1774 1767 1715 1775 1772
subst 1718 1767 1765 1773 1776
subst 1718 1765 1720 1766 1777
subst 1718 1720 1294 1764 1778
* 69 116
* 69 1780
* 1214 125
* 1214 1782
= 1783 1727
= 1782 1
* 70 71
* 69 1215
= 1787 92
refl 1786
law 1789
subst 1788 71 1286 1743 1790
* 1286 70
spec 1729 70 1735
* 71 70
* 1215 69
* 1 69
= 1795 1796
refl 1794
law 1798
subst 1797 71 1286 1743 1799
= 1 1795
spec 1750 70 1757
subst 1801 1794 1780 1802 1799
subst 1785 1794 1792 1800 1803
subst 1785 1792 1786 1793 1804
subst 1785 1786 1714 1791 1805
refl 1781
law 1807
subst 1784 1780 1714 1806 1808
* 1265 1
* 1214 1727
= 1810 1811
spec 1755 69 1756
spec 1812 116 1813
subst 1713 1781 1715 1809 1814
subst 1713 1715 1294 1779 1815
refl 1710
law 1817
subst 1712 1704 1294 1816 1818
+ 1 1707
= 1708 1820
= 1706 1
* 1 1236
* 1 1823
* 69 1824
* 70 1214
* 5 1826
* 5 1827
* 1214 1828
= 1829 1
* 69 1823
* 1 1831
* 1214 1827
* 5 1833
= 1834 40
= 1833 1
* 69 1236
* 1 1837
* 1214 1826
* 5 1839
= 1840 40
= 1839 1
* 1236 69
* 1826 1
* 70 1727
= 1844 1845
* 69 5
* 1847 1
* 69 40
= 1848 1849
all 1850
spec 67 17 1119
spec 1851 69 1852
spec 1846 69 1853
* 69 17
* 1855 69
* 1214 70
* 1857 1214
= 1858 1739
spec 1741 17 1742
refl 1856
law 1861
subst 1859 1855 1236 1860 1862
= 1 1858
* 1857 1
* 1214 1479
= 1865 1866
spec 1755 17 1756
spec 1867 69 1868
subst 1864 1856 1837 1869 1862
subst 1842 1856 1843 1863 1870
subst 1842 1843 1283 1854 1871
refl 1838
law 1873
subst 1841 1837 1283 1872 1874
* 1796 1236
* 5 1214
* 1877 1
* 5 1727
= 1878 1879
spec 67 1 1119
spec 66 69 1881
spec 1880 1236 1882
* 92 1236
* 1234 1826
* 1 1826
= 1885 1886
spec 1741 1 1742
refl 1884
law 1889
subst 1887 92 1796 1888 1890
= 1 1885
spec 1755 1 1756
spec 1732 1236 1893
subst 1892 1884 1831 1894 1890
subst 1836 1884 1876 1891 1895
subst 1836 1876 1838 1883 1896
subst 1836 1838 1284 1875 1897
refl 1832
law 1899
subst 1835 1831 1284 1898 1900
* 1796 1823
spec 1880 1823 1882
* 92 1823
* 1234 1827
* 1 1827
= 1905 1906
refl 1904
law 1908
subst 1907 92 1796 1888 1909
= 1 1905
spec 1732 1823 1893
subst 1911 1904 1825 1912 1909
subst 1830 1904 1902 1910 1913
subst 1830 1902 1832 1903 1914
subst 1830 1832 1285 1901 1915
* 69 1639
* 69 1917
* 1214 1645
* 1214 1919
= 1920 1727
= 1919 1
* 69 1467
* 1 1923
* 1214 94
* 5 1925
= 1926 40
= 1925 1
* 1 1855
* 5 1857
= 1930 40
refl 1929
law 1932
subst 1931 1855 1236 1860 1933
* 1796 17
spec 1880 17 1882
* 92 17
* 1234 70
= 1938 1480
refl 1937
law 1940
subst 1939 92 1796 1888 1941
= 1 1938
spec 1732 17 1893
subst 1943 1937 1923 1944 1941
subst 1928 1937 1935 1942 1945
subst 1928 1935 1929 1936 1946
subst 1928 1929 1823 1934 1947
refl 1924
law 1949
subst 1927 1923 1823 1948 1950
* 1796 1467
spec 1880 1467 1882
* 92 1467
* 1234 94
* 1 94
= 1955 1956
refl 1954
law 1958
subst 1957 92 1796 1888 1959
= 1 1955
spec 1732 1467 1893
subst 1961 1954 1917 1962 1959
subst 1922 1954 1952 1960 1963
subst 1922 1952 1924 1953 1964
subst 1922 1924 1824 1951 1965
refl 1918
law 1967
subst 1921 1917 1824 1966 1968
spec 1812 1639 1813
subst 1822 1918 1825 1969 1970
subst 1822 1825 1285 1916 1971
refl 1705
law 1973
subst 1821 1703 1285 1972 1974
subst 1709 1710 1650 1819 1975
+ 1645 1
* 1265 1977
+ 1706 1810
= 1978 1979
* 1356 1356
* 1981 8
* 1981 5
* 1981 1
+ 1983 1984
= 1982 1985
all 1986
spec 55 125 1119
spec 1987 1639 1988
spec 1980 116 1989
subst 1702 1705 1650 1976 1990
refl 1699
law 1992
subst 1701 1693 1650 1991 1993
+ 1 1696
= 1697 1995
= 1695 1
* 1637 1639
* 1637 116
+ 1998 1999
* 1643 1645
* 1643 125
+ 2001 2002
= 2003 1
+ 1282 1999
+ 1324 2002
= 2006 1349
= 2002 1
* 1569 116
* 5 2009
* 1642 125
* 17 2011
= 2012 51
* 1642 1
* 17 1479
= 2014 2015
* 1259 1
* 70 40
= 2017 2018
all 2019
spec 67 5 1119
spec 2020 17 2021
spec 2016 116 2022
refl 2010
law 2024
subst 2013 2009 1291 2023 2025
* 1643 1
* 17 2014
= 2027 2028
spec 2020 1569 2021
spec 2029 116 2030
subst 2008 2010 1292 2026 2031
refl 2005
law 2033
subst 2007 1999 1292 2032 2034
+ 1 2002
= 2003 2036
= 2001 1
* 1 1279
* 1 2039
* 5 2040
* 17 1292
= 2042 1
* 5 2039
* 1 2044
* 17 1291
* 5 2046
= 2047 40
= 2046 1
* 45 1279
* 1569 1
* 5 51
= 2051 2052
spec 66 5 1881
spec 2053 1279 2054
* 40 1279
* 50 1290
* 1 1290
= 2057 2058
= 51 1467
spec 47 5 1119
spec 2060 1 2061
refl 2056
law 2063
subst 2059 40 45 2062 2064
= 1 2057
spec 2020 1 2021
spec 65 1279 2067
subst 2066 2056 2044 2068 2064
subst 2049 2056 2050 2065 2069
subst 2049 2050 1281 2055 2070
refl 2045
law 2072
subst 2048 2044 1281 2071 2073
* 45 2039
spec 2053 2039 2054
* 40 2039
* 50 1291
* 1 1291
= 2078 2079
refl 2077
law 2081
subst 2080 40 45 2062 2082
= 1 2078
spec 65 2039 2067
subst 2084 2077 2041 2085 2082
subst 2043 2077 2075 2083 2086
subst 2043 2075 2045 2076 2087
subst 2043 2045 1282 2074 2088
* 1569 1639
* 5 2090
* 1642 1645
* 17 2092
= 2093 51
= 2092 1
* 1 1278
* 1 2096
* 5 2097
* 5 116
* 5 2099
* 17 2100
= 2101 1
* 5 2096
* 1 2103
* 17 2099
* 5 2105
= 2106 40
= 2105 1
* 45 1278
spec 2053 1278 2054
* 40 1278
* 50 116
* 1 116
= 2112 2113
refl 2111
law 2115
subst 2114 40 45 2062 2116
= 1 2112
spec 65 1278 2067
subst 2118 2111 2103 2119 2116
subst 2108 2111 2109 2117 2120
subst 2108 2109 2039 2110 2121
refl 2104
law 2123
subst 2107 2103 2039 2122 2124
* 45 2096
spec 2053 2096 2054
* 40 2096
* 50 2099
* 1 2099
= 2129 2130
refl 2128
law 2132
subst 2131 40 45 2062 2133
= 1 2129
spec 65 2096 2067
subst 2135 2128 2098 2136 2133
subst 2102 2128 2126 2134 2137
subst 2102 2126 2104 2127 2138
subst 2102 2104 2040 2125 2139
* 17 1639
* 5 2141
* 70 1645
* 17 2143
= 2144 51
= 2143 1
* 17 1467
* 1 2147
* 70 94
* 5 2149
= 2150 40
= 2149 1
* 1467 17
* 94 1
* 5 1479
= 2154 2155
spec 66 17 1881
spec 2156 17 2157
* 51 17
* 1259 70
= 2160 1480
refl 2159
law 2162
subst 2161 51 1467 1483 2163
= 1 2160
spec 1851 1 1852
spec 2019 17 2166
subst 2165 2159 2147 2167 2163
subst 2152 2159 2153 2164 2168
subst 2152 2153 2096 2158 2169
refl 2148
law 2171
subst 2151 2147 2096 2170 2172
* 1467 1467
spec 2156 1467 2157
* 51 1467
* 1259 94
= 2177 1956
refl 2176
law 2179
subst 2178 51 1467 1483 2180
= 1 2177
spec 2019 1467 2166
subst 2182 2176 2141 2183 2180
subst 2146 2176 2174 2181 2184
subst 2146 2174 2148 2175 2185
subst 2146 2148 2097 2173 2186
refl 2142
law 2188
subst 2145 2141 2097 2187 2189
spec 2016 1639 2022
subst 2095 2142 2098 2190 2191
subst 2095 2098 2040 2140 2192
refl 2091
law 2194
subst 2094 2090 2040 2193 2195
spec 2029 1639 2030
subst 2038 2091 2041 2196 2197
subst 2038 2041 1282 2089 2198
refl 2000
law 2200
subst 2037 1998 1282 2199 2201
subst 2004 2005 1649 2035 2202
* 1643 1977
+ 2001 2027
= 2204 2205
* 1714 8
* 1714 5
* 1714 1
+ 2208 2209
= 2207 2210
all 2211
spec 55 1637 1119
spec 2212 1639 2213
spec 2206 116 2214
subst 1997 2000 1649 2203 2215
refl 1694
law 2217
subst 1996 1692 1649 2216 2218
subst 1698 1699 1651 1994 2219
* 1644 1
+ 2027 1810
= 2221 2222
+ 1714 5
* 2224 1
+ 2209 40
= 2225 2226
all 2227
spec 61 1637 1119
spec 2228 125 2229
spec 2223 1640 2230
subst 1648 1694 1651 2220 2231
subst 1648 1651 1315 1691 2232
* 1638 598
* 1644 1263
= 2235 2221
= 1263 1
+ 116 1639
+ 125 1
+ 1 125
= 2239 2240
spec 15 116 1119
spec 2241 1639 2242
+ 116 186
+ 125 1262
= 2245 2239
= 1262 1
+ 0 1639
spec 3 1639 1119
+ 0 185
+ 0 1261
= 2251 2
= 1261 1
* 1467 1
* 94 5
= 2255 1
* 1 51
* 5 1259
= 2258 40
refl 2257
law 2260
subst 2259 51 1467 1483 2261
spec 2156 1 2157
subst 2256 2257 1639 2262 2263
= 1261 45
refl 185
law 2266
subst 2265 177 1467 1493 2267
subst 2253 2254 1639 2264 2268
refl 2250
law 2270
subst 2252 185 1639 2269 2271
+ 1 1261
= 1262 2273
= 1258 1
= 1258 1471
refl 184
law 2277
subst 2276 179 0 1456 2278
subst 2275 72 0 1423 2279
refl 186
law 2281
subst 2274 184 0 2280 2282
subst 2247 2250 2248 2272 2283
subst 2247 2248 1639 2249 2284
refl 2244
law 2286
subst 2246 186 1639 2285 2287
+ 1 1262
= 1263 2289
= 676 1
+ 0 116
spec 3 116 1119
= 676 2240
refl 425
law 2295
subst 2294 72 0 1423 2296
subst 2291 2292 116 2293 2297
refl 598
law 2299
subst 2290 425 116 2298 2300
subst 2237 2244 2238 2288 2301
subst 2237 2238 1640 2243 2302
refl 2234
law 2304
subst 2236 598 1640 2303 2305
* 1 1263
= 1307 2307
= 1269 1
+ 125 1637
+ 1265 1
+ 1 1265
= 2311 2312
spec 15 125 1119
spec 2313 1637 2314
+ 125 234
+ 1265 1268
= 2317 2311
= 1268 1
+ 0 1637
spec 3 1637 1119
+ 0 233
+ 0 1267
= 2323 2
= 1267 1
* 1569 5
* 1642 17
= 2327 1
* 5 50
* 17 1217
= 2330 51
refl 2329
law 2332
subst 2331 50 1569 1580 2333
spec 2016 5 2022
subst 2328 2329 1637 2334 2335
= 1267 1467
refl 233
law 2338
subst 2337 210 1569 1590 2339
subst 2325 2326 1637 2336 2340
refl 2322
law 2342
subst 2324 233 1637 2341 2343
+ 1 1267
= 1268 2345
= 1228 1
= 1228 1471
refl 216
law 2349
subst 2348 208 0 1558 2350
subst 2347 72 0 1423 2351
refl 234
law 2353
subst 2346 216 0 2352 2354
subst 2319 2322 2320 2344 2355
subst 2319 2320 1637 2321 2356
refl 2316
law 2358
subst 2318 234 1637 2357 2359
+ 1 1268
= 1269 2361
= 1266 1
+ 0 125
spec 3 125 1119
= 1266 2312
refl 676
law 2367
subst 2366 72 0 1423 2368
subst 2363 2364 125 2365 2369
refl 818
law 2371
subst 2362 676 125 2370 2372
subst 2309 2316 2310 2360 2373
subst 2309 2310 1638 2315 2374
refl 1018
law 2376
subst 2308 818 1638 2375 2377
subst 1636 2234 1641 2306 2378
subst 1636 1641 1315 2233 2379
refl 1020
law 2381
subst 1635 1018 1315 2380 2382
subst 1413 1417 1414 1633 2383
subst 1413 1414 1315 1416 2384
refl 1410
law 2386
subst 1412 1020 1315 2385 2387
+ 1 1309
= 1310 2389
= 1306 1
+ 1313 0
add0 1313
law 2393
+ 1313 935
+ 1321 1305
= 2396 1398
= 1305 1
+ 0 934
+ 0 1304
= 2400 2
= 1304 1
* 5 1642
+ 1823 2403
* 2404 0
mul0 2404
law 2406
* 2404 455
+ 1827 1287
* 2409 1242
* 2409 1
= 2410 2411
= 1242 1
+ 0 411
+ 0 1241
= 2415 2
= 1241 1
= 1241 1516
mul0 5
law 2419
refl 411
law 2421
subst 2418 99 0 2420 2422
subst 2417 1509 1428 1515 2423
subst 2417 1428 0 1430 2424
refl 2414
law 2426
subst 2416 411 0 2425 2427
+ 1 1241
= 1242 2429
= 1240 1
= 1240 1448
refl 163
law 2433
subst 2432 84 0 1615 2434
subst 2431 1442 1428 1447 2435
subst 2431 1428 0 1430 2436
refl 455
law 2438
subst 2430 163 0 2437 2439
subst 2413 2414 1428 2428 2440
subst 2413 1428 0 1430 2441
refl 2408
law 2443
subst 2412 455 0 2442 2444
* 1 1242
= 1304 2446
= 1244 1
+ 2404 0
add0 2404
law 2450
+ 2404 456
+ 2409 1243
+ 2409 1
= 2453 2454
= 1243 1
= 1243 36
refl 456
law 2458
subst 2457 455 0 2442 2459
subst 2456 72 0 1423 2460
refl 2452
law 2462
subst 2455 456 0 2461 2463
+ 1 1243
= 1244 2465
= 1239 1
+ 1796 94
* 17 2468
+ 1877 1236
* 70 2470
= 2471 1
* 17 1796
* 17 94
+ 2473 2474
* 70 1877
* 70 1236
+ 2476 2477
= 2478 1
+ 1823 2474
+ 1827 2477
+ 1827 1
= 2481 2482
= 2477 1
* 1569 70
spec 2016 70 2022
* 50 70
* 1217 69
= 2488 1796
refl 2487
law 2490
subst 2489 50 1569 1580 2491
= 1 2488
* 1217 1
* 70 51
= 2494 2495
spec 1851 5 1852
spec 2496 70 2497
subst 2493 2487 2474 2498 2491
subst 2484 2487 2485 2492 2499
subst 2484 2485 2403 2486 2500
refl 2480
law 2502
subst 2483 2474 2403 2501 2503
+ 1 2477
= 2478 2505
= 2476 1
* 1467 69
spec 2156 69 2157
* 51 69
* 1259 1214
= 2511 1739
refl 2510
law 2513
subst 2512 51 1467 1483 2514
= 1 2511
spec 2019 69 2166
subst 2516 2510 2473 2517 2514
subst 2507 2510 2508 2515 2518
subst 2507 2508 1823 2509 2519
refl 2475
law 2521
subst 2506 2473 1823 2520 2522
subst 2479 2480 2404 2504 2523
+ 1877 1
* 70 2525
+ 2476 1479
= 2526 2527
* 69 8
+ 1847 92
= 2529 2530
all 2531
spec 55 17 1119
spec 2532 1796 2533
spec 2528 94 2534
subst 2472 2475 2404 2524 2535
= 1239 1479
= 1238 1
+ 1796 414
+ 1877 1237
= 2540 2525
= 1237 1
+ 0 94
spec 3 94 1119
+ 1 1236
= 1237 2545
refl 414
law 2547
subst 2546 72 0 1423 2548
subst 2542 2543 94 2544 2549
refl 2539
law 2551
subst 2541 414 94 2550 2552
+ 1 1237
= 1238 2554
= 1235 1
+ 0 1796
spec 3 1796 1119
+ 0 92
+ 0 1234
= 2560 2
refl 2559
law 2562
subst 2561 92 1796 1888 2563
+ 1 1234
= 1235 2565
refl 166
law 2567
subst 2566 72 0 1423 2568
subst 2556 2559 2557 2564 2569
subst 2556 2557 1796 2558 2570
refl 457
law 2572
subst 2555 166 1796 2571 2573
subst 2538 2539 2468 2553 2574
refl 458
law 2576
subst 2537 457 2468 2575 2577
subst 2467 2469 2404 2536 2578
refl 933
law 2580
subst 2466 458 2404 2579 2581
subst 2448 2452 2449 2464 2582
subst 2448 2449 2404 2451 2583
refl 934
law 2585
subst 2447 933 2404 2584 2586
subst 2402 2408 2405 2445 2587
subst 2402 2405 0 2407 2588
refl 2399
law 2590
subst 2401 934 0 2589 2591
+ 1 1304
= 1305 2593
= 1303 1
* 0 2468
spec 37 2468 1119
= 1246 36
refl 462
law 2599
subst 2598 457 2468 2575 2600
* 1 1238
= 1303 2602
= 1248 1
+ 0 461
+ 0 1247
= 2606 2
= 1247 1
= 1247 1479
refl 461
law 2610
subst 2609 455 0 2442 2611
subst 2608 77 0 1451 2612
refl 2605
law 2614
subst 2607 461 0 2613 2615
+ 1 1247
= 1248 2617
= 1246 1
subst 2619 2596 0 2597 2601
refl 931
law 2621
subst 2618 462 0 2620 2622
subst 2604 2605 1428 2616 2623
subst 2604 1428 0 1430 2624
refl 932
law 2626
subst 2603 931 0 2625 2627
subst 2595 462 2596 2601 2628
subst 2595 2596 0 2597 2629
refl 935
law 2631
subst 2594 932 0 2630 2632
subst 2398 2399 1428 2592 2633
subst 2398 1428 0 1430 2634
refl 2395
law 2636
subst 2397 935 0 2635 2637
+ 1 1305
= 1306 2639
= 1302 1
+ 1289 549
+ 1320 1301
= 2643 1353
= 1301 1
* 1 1569
* 1286 2646
* 1317 2403
= 2648 1
* 5 1236
* 1 2650
* 70 2651
* 17 1826
* 5 2653
* 69 2654
= 2655 1
* 70 2650
* 1 2657
* 69 2653
* 5 2659
= 2660 40
= 2659 1
* 5 2477
* 69 1826
* 17 2664
= 2665 51
= 2664 1
* 1642 69
* 1286 1
* 70 92
= 2669 2670
spec 1851 70 1852
spec 2671 69 2672
* 71 1214
= 2674 1739
= 92 1796
spec 47 70 1119
spec 2676 17 2677
refl 2488
law 2679
subst 2675 1217 1642 2678 2680
= 1 2674
* 71 1
* 69 1479
= 2683 2684
spec 1733 17 1734
spec 2685 69 2686
subst 2682 2488 2477 2687 2680
subst 2667 2488 2668 2681 2688
subst 2667 2668 1287 2673 2689
refl 2663
law 2691
subst 2666 2477 1287 2690 2692
* 94 1236
* 1236 1
* 17 92
= 2695 2696
spec 2020 70 2021
spec 2697 1236 2698
* 1259 1236
* 1855 1826
= 2701 1886
spec 2676 5 2677
refl 2700
law 2704
subst 2702 1259 94 2703 2705
= 1 2701
* 1855 1
* 69 51
= 2708 2709
spec 1733 5 1734
spec 2710 1236 2711
subst 2707 2700 2657 2712 2705
subst 2662 2700 2694 2706 2713
subst 2662 2694 2663 2699 2714
subst 2662 2663 1288 2693 2715
refl 2658
law 2717
subst 2661 2657 1288 2716 2718
* 1480 2650
* 5 69
* 2721 1
* 5 92
= 2722 2723
spec 66 70 1881
spec 2724 2650 2725
* 1479 2650
* 1847 2653
* 1 2653
= 2728 2729
spec 2676 1 2677
refl 2727
law 2732
subst 2730 1479 1480 2731 2733
= 1 2728
spec 1733 1 1734
spec 1850 2650 2736
subst 2735 2727 2652 2737 2733
subst 2656 2727 2720 2734 2738
subst 2656 2720 2658 2726 2739
subst 2656 2658 1289 2719 2740
* 69 2646
* 70 2742
* 1214 2403
* 69 2744
= 2745 92
= 2744 1
* 69 1569
* 1 2748
* 1214 1642
* 5 2750
= 2751 40
= 2750 1
* 5 1855
* 17 1857
= 2755 51
refl 2754
law 2757
subst 2756 1855 1236 1860 2758
* 2721 17
* 17 1214
* 2761 1
* 17 1727
= 2762 2763
spec 2020 69 2021
spec 2764 17 2765
* 1847 17
* 1214 17
* 2768 70
= 2769 1480
spec 1741 5 1742
refl 2767
law 2772
subst 2770 1847 2721 2771 2773
= 1 2769
* 2768 1
* 1214 51
= 2776 2777
spec 1755 5 1756
spec 2778 17 2779
subst 2775 2767 2748 2780 2773
subst 2753 2767 2760 2774 2781
subst 2753 2760 2754 2766 2782
subst 2753 2754 2650 2759 2783
refl 2749
law 2785
subst 2752 2748 2650 2784 2786
* 1796 1569
spec 1880 1569 1882
* 92 1569
* 1234 1642
* 1 1642
= 2791 2792
refl 2790
law 2794
subst 2793 92 1796 1888 2795
= 1 2791
spec 1732 1569 1893
subst 2797 2790 2742 2798 2795
subst 2747 2790 2788 2796 2799
subst 2747 2788 2749 2789 2800
subst 2747 2749 2651 2787 2801
refl 2743
law 2803
subst 2746 2742 2651 2802 2804
spec 1729 2646 1735
subst 2649 2743 2652 2805 2806
subst 2649 2652 1289 2741 2807
* 1286 528
* 1317 1231
= 2810 1726
= 1231 1
+ 0 2646
spec 3 2646 1119
+ 0 260
+ 0 1230
= 2816 2
= 1230 1
+ 0 215
+ 0 1229
= 2820 2
= 1229 1
* 1642 5
= 2823 1
* 5 1467
= 2474 1
* 45 17
spec 2053 17 2054
* 40 17
= 2487 1480
refl 2829
law 2831
subst 2830 40 45 2062 2832
= 1 2487
spec 65 17 2067
subst 2834 2829 2825 2835 2832
subst 2826 2829 2827 2833 2836
subst 2826 2827 2646 2828 2837
* 17 1259
= 2839 51
refl 2052
law 2841
subst 2840 51 1467 1483 2842
spec 2016 1 2022
subst 2824 2052 2825 2843 2844
subst 2824 2825 2646 2838 2845
= 1229 45
refl 215
law 2848
subst 2847 210 1569 1590 2849
subst 2822 2051 2646 2846 2850
refl 2819
law 2852
subst 2821 215 2646 2851 2853
+ 1 1229
= 1230 2855
refl 260
law 2857
subst 2856 216 0 2352 2858
subst 2818 2819 2813 2854 2859
subst 2818 2813 2646 2814 2860
refl 2815
law 2862
subst 2817 260 2646 2861 2863
+ 1 1230
= 1231 2865
= 1227 1
= 1227 1516
refl 404
law 2869
subst 2868 84 0 1615 2870
subst 2867 1509 1428 1515 2871
subst 2867 1428 0 1430 2872
refl 528
law 2874
subst 2866 404 0 2873 2875
subst 2812 2815 2813 2864 2876
subst 2812 2813 2646 2814 2877
refl 2809
law 2879
subst 2811 528 2646 2878 2880
* 1 1231
= 1301 2882
= 1224 1
+ 1286 0
add0 1286
law 2886
+ 1286 263
+ 1317 1223
+ 1317 1
= 2889 2890
= 1223 1
+ 0 209
+ 0 1222
= 2894 2
= 1222 1
= 1222 45
refl 209
law 2898
subst 2897 208 0 1558 2899
subst 2896 36 0 1439 2900
refl 2893
law 2902
subst 2895 209 0 2901 2903
+ 1 1222
= 1223 2905
refl 263
law 2907
subst 2906 211 0 1594 2908
subst 2892 2893 1428 2904 2909
subst 2892 1428 0 1430 2910
refl 2888
law 2912
subst 2891 263 0 2911 2913
+ 1 1223
= 1224 2915
= 1216 1
+ 0 1286
spec 3 1286 1119
+ 0 71
+ 0 1215
= 2921 2
refl 2920
law 2923
subst 2922 71 1286 1743 2924
+ 1 1215
= 1216 2926
refl 407
law 2928
subst 2927 72 0 1423 2929
subst 2917 2920 2918 2925 2930
subst 2917 2918 1286 2919 2931
refl 530
law 2933
subst 2916 407 1286 2932 2934
subst 2884 2888 2885 2914 2935
subst 2884 2885 1286 2887 2936
refl 549
law 2938
subst 2883 530 1286 2937 2939
subst 2645 2809 2647 2881 2940
subst 2645 2647 1289 2808 2941
refl 2642
law 2943
subst 2644 549 1289 2942 2944
+ 1 1301
= 1302 2946
= 1300 1
* 2646 1286
* 2403 1317
= 2950 1
* 1569 1286
* 1 2952
* 1642 1317
* 5 2954
= 2955 40
spec 2016 1286 2022
refl 2953
law 2958
subst 2956 2952 1288 2957 2959
* 2403 1
* 5 2014
= 2961 2962
spec 66 1569 1881
spec 2963 1286 2964
subst 2951 2953 1289 2960 2965
* 2646 530
* 2403 1224
= 2968 2961
refl 2967
law 2970
subst 2969 530 1286 2937 2971
* 1 1224
= 1300 2973
refl 550
law 2975
subst 2974 528 2646 2878 2976
subst 2948 2967 2949 2972 2977
subst 2948 2949 1289 2966 2978
refl 1016
law 2980
subst 2947 550 1289 2979 2981
subst 2641 2642 1313 2945 2982
refl 1017
law 2984
subst 2640 1016 1313 2983 2985
subst 2391 2395 2392 2638 2986
subst 2391 2392 1313 2394 2987
refl 1021
law 2989
subst 2390 1017 1313 2988 2990
subst 1312 1410 1316 2388 2991
subst 1312 1316 1299 1409 2992
subst 1311 1021 1299 2993 2990
+ 1299 0
add0 1299
law 2996
+ 1299 1014
+ 1320 1340
+ 1327 2999
+ 1324 3000
+ 3001 1275
+ 3001 1
= 3002 3003
= 1275 1
+ 0 1013
+ 0 1274
= 3007 2
= 1274 1
* 1638 0
mul0 1638
law 3011
* 1638 600
* 1644 1273
= 3014 2221
refl 3013
law 3016
subst 3015 600 0 1529 3017
= 1274 1533
refl 1013
law 3020
subst 3019 818 1638 2375 3021
subst 3009 3013 3010 3018 3022
subst 3009 3010 0 3012 3023
refl 3006
law 3025
subst 3008 1013 0 3024 3026
+ 1 1274
= 1275 3028
= 1264 1
* 0 1640
spec 37 1640 1119
* 0 598
* 0 1263
= 3034 36
refl 3033
law 3036
subst 3035 598 1640 2303 3037
= 1264 2307
refl 1012
law 3040
subst 3039 816 0 1625 3041
subst 3030 3033 3031 3038 3042
subst 3030 3031 0 3032 3043
refl 1014
law 3045
subst 3029 1012 0 3044 3046
subst 3005 3006 1428 3027 3047
subst 3005 1428 0 1430 3048
refl 2998
law 3050
subst 3004 1014 0 3049 3051
+ 1 1275
= 1276 3053
= 1251 1
+ 1282 1294
+ 1289 1292
+ 1289 3057
+ 1285 3058
+ 3056 3059
+ 1324 1331
+ 1320 1329
+ 1320 3062
+ 1327 3063
+ 3061 3064
= 3065 1
+ 1294 3059
+ 1282 3067
+ 1331 3064
+ 1324 3069
= 3070 1349
= 3069 1
+ 1294 3058
+ 1285 3073
+ 1331 3063
+ 1327 3075
= 3076 1351
= 3075 1
+ 1294 3057
+ 1289 3079
+ 1331 3062
+ 1320 3081
= 3082 1353
= 3081 1
+ 1294 1292
+ 1289 3085
+ 1331 1329
+ 1320 3087
= 3088 1353
+ 1331 1
+ 1 1331
= 3090 3091
spec 15 1294 1119
spec 3092 1292 3093
refl 3086
law 3095
subst 3089 3085 1295 3094 3096
+ 1331 1353
+ 1320 3090
= 3098 3099
* 1214 1981
* 1214 3101
+ 3102 8
+ 3102 1
+ 5 3104
= 3103 3105
all 3106
spec 34 1294 1119
spec 3107 1289 3108
spec 3100 1292 3109
subst 3084 3086 1296 3097 3110
refl 3080
law 3112
subst 3083 3079 1296 3111 3113
spec 3100 3057 3109
subst 3078 3080 1297 3114 3115
refl 3074
law 3117
subst 3077 3073 1297 3116 3118
+ 1331 1351
+ 1327 3090
= 3120 3121
spec 3107 1285 3108
spec 3122 3058 3123
subst 3072 3074 1298 3119 3124
refl 3068
law 3126
subst 3071 3067 1298 3125 3127
+ 3061 1
+ 1324 3090
= 3129 3130
spec 1687 1294 1688
spec 3131 3059 3132
subst 3066 3068 1299 3128 3133
+ 3056 944
+ 3061 1250
= 3136 3129
= 1250 1
+ 3059 0
add0 3059
law 3140
+ 3059 943
+ 3064 1249
+ 3064 1
= 3143 3144
= 1249 1
= 1249 2446
refl 943
law 3148
subst 3147 931 0 2625 3149
subst 3146 456 72 2460 3150
subst 3146 72 0 1423 3151
refl 3142
law 3153
subst 3145 943 0 3152 3154
+ 1 1249
= 1250 3156
= 1245 1
* 2404 2468
* 2409 2470
= 3160 1
+ 1285 1289
+ 3162 3057
+ 1327 1320
+ 3164 1
= 3165 1354
* 69 1981
* 17 3167
* 17 3168
+ 3169 5
+ 3170 1
+ 3169 8
= 3171 3172
all 3173
spec 23 1285 1119
spec 3174 1289 3175
spec 3166 3057 3176
* 1823 2468
* 2403 2468
+ 3178 3179
* 1827 2470
* 1287 2470
+ 3181 3182
= 3183 1
+ 3162 3179
+ 3164 3182
= 3186 3165
= 3182 1
* 2403 1796
* 2403 94
+ 3189 3190
* 1287 1877
* 1287 1236
+ 3192 3193
= 3194 1
+ 1289 3190
+ 1320 3193
= 3197 1353
= 3193 1
* 1642 94
* 5 3200
* 1286 1236
* 17 3202
= 3203 51
= 3202 1
* 70 1283
= 3206 1
* 1217 125
* 1 125
= 3208 3209
refl 2112
law 3211
subst 3210 50 1569 1580 3212
= 1 3208
spec 2496 116 2497
subst 3214 2112 2105 3215 3212
subst 3207 2112 2009 3213 3216
subst 3207 2009 1291 2023 3217
* 17 2149
* 70 1837
= 3220 1479
= 1837 1
* 94 70
spec 2697 70 2698
= 1856 1796
refl 2160
law 3226
subst 3225 1259 94 2703 3227
= 1 1856
spec 2710 70 2711
subst 3229 2160 2149 3230 3227
subst 3222 2160 3223 3228 3231
subst 3222 3223 2099 3224 3232
refl 3219
law 3234
subst 3221 2149 2099 3233 3235
spec 2671 94 2672
subst 3205 3219 2105 3236 3237
subst 3205 2105 1291 3218 3238
refl 3201
law 3240
subst 3204 3200 1291 3239 3241
* 1287 1
* 17 2669
= 3243 3244
spec 2020 1642 2021
spec 3245 94 3246
subst 3199 3201 1292 3242 3247
refl 3196
law 3249
subst 3198 3190 1292 3248 3250
+ 1 3193
= 3194 3252
= 3192 1
* 1 1287
* 5 3255
* 5 1318
* 17 3257
= 3258 1
* 45 1287
spec 2053 1287 2054
* 40 1287
* 50 1318
* 1 1318
= 3263 3264
refl 3262
law 3266
subst 3265 40 45 2062 3267
= 1 3263
spec 65 1287 2067
subst 3269 3262 3256 3270 3267
subst 3259 3262 3260 3268 3271
subst 3259 3260 1289 3261 3272
* 1642 1796
* 5 3274
* 1286 1877
* 17 3276
= 3277 51
= 3276 1
* 1 1286
* 17 3280
* 5 1317
* 70 3282
= 3283 1
* 1467 1286
spec 2156 1286 2157
* 51 1286
* 1259 1317
= 3288 1769
refl 3287
law 3290
subst 3289 51 1467 1483 3291
= 1 3288
spec 2019 1286 2166
subst 3293 3287 3281 3294 3291
subst 3284 3287 3285 3292 3295
subst 3284 3285 3255 3286 3296
* 70 1796
* 17 3298
* 69 1877
* 70 3300
= 3301 1479
= 3300 1
* 1480 69
spec 2724 69 2725
* 1479 69
* 1847 1214
= 3307 1739
refl 3306
law 3309
subst 3308 1479 1480 2731 3310
= 1 3307
spec 1850 69 2736
subst 3312 3306 3298 3313 3310
subst 3303 3306 3304 3311 3314
subst 3303 3304 3280 3305 3315
refl 3299
law 3317
subst 3302 3298 3280 3316 3318
spec 2671 1796 2672
subst 3279 3299 3281 3319 3320
subst 3279 3281 3255 3297 3321
refl 3275
law 3323
subst 3278 3274 3255 3322 3324
spec 3245 1796 3246
subst 3254 3275 3256 3325 3326
subst 3254 3256 1289 3273 3327
refl 3191
law 3329
subst 3253 3189 1289 3328 3330
subst 3195 3196 3057 3251 3331
* 1287 2525
+ 3192 3243
= 3333 3334
* 1318 8
* 1318 5
* 1318 1
+ 3337 3338
= 3336 3339
all 3340
spec 55 2403 1119
spec 3341 1796 3342
spec 3335 94 3343
subst 3188 3191 3057 3332 3344
refl 3185
law 3346
subst 3187 3179 3057 3345 3347
+ 1 3182
= 3183 3349
= 3181 1
* 1823 1796
* 1823 94
+ 3352 3353
* 1827 1877
* 1827 1236
+ 3355 3356
= 3357 1
+ 1285 3353
+ 1327 3356
= 3360 1351
= 3356 1
* 1236 94
* 1 3363
* 1826 1236
* 5 3365
= 3366 40
= 3365 1
* 5 1286
* 17 3369
* 17 1317
* 70 3371
= 3372 1
* 50 1286
* 1217 1317
= 3375 1769
refl 3374
law 3377
subst 3376 50 1569 1580 3378
= 1 3375
spec 2496 1286 2497
subst 3380 3374 3370 3381 3378
subst 3373 3374 2952 3379 3382
subst 3373 2952 1288 2957 3383
* 69 94
* 17 3385
* 1214 1236
* 70 3387
= 3388 1479
= 3387 1
* 5 71
* 17 1215
= 3392 51
refl 3391
law 3394
subst 3393 71 1286 1743 3395
* 2721 70
spec 2764 70 2765
* 1847 70
* 2768 69
= 3400 1796
refl 3399
law 3402
subst 3401 1847 2721 2771 3403
= 1 3400
spec 2778 70 2779
subst 3405 3399 3385 3406 3403
subst 3390 3399 3397 3404 3407
subst 3390 3397 3391 3398 3408
subst 3390 3391 3369 3396 3409
refl 3386
law 3411
subst 3389 3385 3369 3410 3412
spec 1846 94 1853
subst 3368 3386 3370 3413 3414
subst 3368 3370 1288 3384 3415
refl 3364
law 3417
subst 3367 3363 1288 3416 3418
* 1827 1
* 5 1844
= 3420 3421
spec 66 1236 1881
spec 3422 94 3423
subst 3362 3364 1289 3419 3424
refl 3359
law 3426
subst 3361 3353 1289 3425 3427
+ 1 3356
= 3357 3429
= 3355 1
* 1236 1796
* 1 3432
* 1826 1877
* 5 3434
= 3435 40
= 3434 1
* 17 3209
* 5 1265
* 70 3439
= 3440 1
* 1467 125
spec 2156 125 2157
* 51 125
* 1259 1265
* 1 1265
= 3445 3446
refl 3444
law 3448
subst 3447 51 1467 1483 3449
= 1 3445
spec 2019 125 2166
subst 3451 3444 3438 3452 3449
subst 3441 3444 3442 3450 3453
subst 3441 3442 1284 3443 3454
* 69 1796
* 17 3456
* 1214 1877
* 70 3458
= 3459 1479
= 3458 1
* 1796 69
spec 1880 69 1882
* 92 69
* 1234 1214
= 3465 1739
refl 3464
law 3467
subst 3466 92 1796 1888 3468
= 1 3465
spec 1732 69 1893
subst 3470 3464 3456 3471 3468
subst 3461 3464 3462 3469 3472
subst 3461 3462 3209 3463 3473
refl 3457
law 3475
subst 3460 3456 3209 3474 3476
spec 1846 1796 1853
subst 3437 3457 3438 3477 3478
subst 3437 3438 1284 3455 3479
refl 3433
law 3481
subst 3436 3432 1284 3480 3482
spec 3422 1796 3423
subst 3431 3433 1285 3483 3484
refl 3354
law 3486
subst 3430 3352 1285 3485 3487
subst 3358 3359 3162 3428 3488
* 1827 2525
+ 3355 3420
= 3490 3491
* 69 1356
* 17 3493
* 3494 8
* 3494 5
* 3494 1
+ 3496 3497
= 3495 3498
all 3499
spec 55 1823 1119
spec 3500 1796 3501
spec 3492 94 3502
subst 3351 3354 3162 3489 3503
refl 3180
law 3505
subst 3350 3178 3162 3504 3506
subst 3184 3185 3163 3348 3507
+ 3420 3243
= 2411 3509
+ 3494 5
* 3511 1
+ 3497 40
= 3512 3513
all 3514
spec 61 1823 1119
spec 3515 2403 3516
spec 3510 2468 3517
subst 3161 3180 3163 3508 3518
subst 3161 3163 3059 3177 3519
* 2404 457
* 2409 1238
= 3522 2411
refl 3521
law 3524
subst 3523 457 2468 2575 3525
= 1245 2602
refl 942
law 3528
subst 3527 933 2404 2584 3529
subst 3158 3521 3159 3526 3530
subst 3158 3159 3059 3520 3531
refl 944
law 3533
subst 3157 942 3059 3532 3534
subst 3138 3142 3139 3155 3535
subst 3138 3139 3059 3141 3536
refl 3135
law 3538
subst 3137 944 3059 3537 3539
+ 1 1250
= 1251 3541
= 1233 1
+ 1294 1282
spec 3092 1282 3093
+ 1294 529
+ 1331 1232
= 3547 3090
= 1232 1
* 2646 2646
* 2403 2403
= 3551 1
* 1569 2646
* 1 3553
* 1642 2403
* 5 3555
= 3556 40
= 3555 1
* 17 2646
* 5 3559
* 70 2403
* 17 3561
= 3562 51
= 3561 1
* 17 1569
* 1 3565
* 70 1642
* 5 3567
= 3568 40
= 3567 1
* 1569 17
spec 2016 17 2022
* 50 17
* 1217 70
= 3574 1480
refl 3573
law 3576
subst 3575 50 1569 1580 3577
= 1 3574
spec 2496 17 2497
subst 3579 3573 3565 3580 3577
subst 3570 3573 3571 3578 3581
subst 3570 3571 1279 3572 3582
refl 3566
law 3584
subst 3569 3565 1279 3583 3585
* 1467 1569
spec 2156 1569 2157
* 51 1569
* 1259 1642
= 3590 2792
refl 3589
law 3592
subst 3591 51 1467 1483 3593
= 1 3590
spec 2019 1569 2166
subst 3595 3589 3559 3596 3593
subst 3564 3589 3587 3594 3597
subst 3564 3587 3566 3588 3598
subst 3564 3566 2039 3586 3599
refl 3560
law 3601
subst 3563 3559 2039 3600 3602
spec 2016 2646 2022
subst 3558 3560 2044 3603 3604
subst 3558 2044 1281 2071 3605
refl 3554
law 3607
subst 3557 3553 1281 3606 3608
spec 2963 2646 2964
subst 3552 3554 1282 3609 3610
* 2646 528
* 2403 1231
= 3613 2961
refl 3612
law 3615
subst 3614 528 2646 2878 3616
= 1232 2882
refl 529
law 3619
subst 3618 528 2646 2878 3620
subst 3549 3612 3550 3617 3621
subst 3549 3550 1282 3611 3622
refl 3546
law 3624
subst 3548 529 1282 3623 3625
+ 1 1232
= 1233 3627
= 1225 1
* 1317 1317
= 3630 1
subst 3631 1720 1294 1764 1766
* 1286 530
* 1317 1224
= 3634 1726
refl 3633
law 3636
subst 3635 530 1286 2937 3637
= 1225 2973
refl 531
law 3640
subst 3639 530 1286 2937 3641
subst 3629 3633 1765 3638 3642
subst 3629 1765 1294 3632 3643
refl 1010
law 3645
subst 3628 531 1294 3644 3646
subst 3543 3546 3544 3626 3647
subst 3543 3544 3056 3545 3648
refl 1011
law 3650
subst 3542 1010 3056 3649 3651
subst 3055 3135 3060 3540 3652
subst 3055 3060 1299 3134 3653
refl 1015
law 3655
subst 3054 1011 1299 3654 3656
subst 1277 2998 2995 3052 3657
subst 1277 2995 1299 2997 3658
subst 1277 1299 1021 2994 3659
gen 3660
gen 3661
gen 3662
gen 3663
gen 3664
mp 1027 1213 3665
intro 3666
+ 1229 1228
+ 1216 3668
* 3669 3669
+ 1222 1219
+ 1227 3671
* 3672 3672
+ 3670 3673
+ 76 1226
+ 3675 1237
* 70 3676
+ 1234 72
+ 3678 1241
* 0 3679
+ 3677 3680
* 3681 3676
* 0 3676
* 70 3679
+ 3683 3684
* 3685 3679
+ 3682 3686
+ 3674 3687
+ 1259 72
* 3689 5
+ 76 130
* 3691 0
+ 3690 3692
+ 676 3693
* 1256 3694
* 3691 5
* 3689 0
+ 3696 3697
+ 673 3698
* 1269 3699
+ 3695 3700
+ 3688 3701
= 3702 1
* 3672 3669
* 3669 3672
+ 3704 3705
* 3685 3676
* 3681 3679
+ 3707 3708
+ 3706 3709
* 1269 3694
* 1256 3699
+ 3711 3712
+ 3710 3713
= 1 3714
= 3714 1
+ 1313 1002
+ 1321 3713
= 3718 1398
= 3713 1
+ 1315 1001
+ 1334 3712
= 3722 1419
= 3712 1
* 0 574
* 0 3699
= 3726 36
= 3699 1
+ 0 122
+ 0 3698
= 3730 2
= 3698 1
+ 0 121
+ 0 3697
= 3734 2
= 3697 1
= 3697 1471
= 3689 1
+ 1467 0
add0 1467
law 3740
+ 1467 72
+ 94 1
= 95 3743
refl 3742
law 3745
subst 3744 72 0 1423 3746
+ 1 72
= 3689 3748
refl 120
law 3750
subst 3749 51 1467 1483 3751
subst 3738 3742 3739 3747 3752
subst 3738 3739 1467 3741 3753
refl 121
law 3755
subst 3737 120 1467 3754 3756
subst 3736 1468 0 1470 3757
refl 3733
law 3759
subst 3735 121 0 3758 3760
+ 1 3697
= 3698 3762
= 3696 1
= 3696 45
= 3691 1
+ 0 77
+ 0 130
= 3768 2
refl 3767
law 3770
subst 3769 77 0 1451 3771
+ 1 130
= 3691 3773
refl 118
law 3775
subst 3774 36 0 1439 3776
subst 3766 3767 1428 3772 3777
subst 3766 1428 0 1430 3778
refl 119
law 3780
subst 3765 118 0 3779 3781
subst 3764 36 0 1439 3782
refl 122
law 3784
subst 3763 119 0 3783 3785
subst 3732 3733 1428 3761 3786
subst 3732 1428 0 1430 3787
refl 3729
law 3789
subst 3731 122 0 3788 3790
+ 1 3698
= 3699 3792
refl 574
law 3794
subst 3793 428 0 1524 3795
subst 3728 3729 1428 3791 3796
subst 3728 1428 0 1430 3797
refl 3725
law 3799
subst 3727 574 0 3798 3800
* 1 3699
= 3712 3802
refl 1001
law 3804
subst 3803 816 0 1625 3805
subst 3724 3725 72 3801 3806
subst 3724 72 0 1423 3807
refl 3721
law 3809
subst 3723 1001 0 3808 3810
+ 1 3712
= 3713 3812
= 3711 1
* 1638 572
* 1644 3694
= 3816 2221
= 3694 1
+ 116 134
+ 125 3693
= 3820 2239
= 3693 1
+ 1639 0
add0 1639
law 3824
+ 1639 133
+ 1645 3692
= 3827 1977
= 3692 1
= 3692 1471
refl 133
law 3831
subst 3830 118 0 3779 3832
subst 3829 72 0 1423 3833
refl 3826
law 3835
subst 3828 133 0 3834 3836
+ 1 3692
= 3693 3838
= 3690 1
= 3690 45
refl 132
law 3842
subst 3841 120 1467 3754 3843
subst 3840 2254 1639 2264 3844
refl 134
law 3846
subst 3839 132 1639 3845 3847
subst 3822 3826 3823 3837 3848
subst 3822 3823 1639 3825 3849
refl 3819
law 3851
subst 3821 134 1639 3850 3852
+ 1 3693
= 3694 3854
refl 572
law 3856
subst 3855 425 116 2298 3857
subst 3818 3819 2238 3853 3858
subst 3818 2238 1640 2243 3859
refl 3815
law 3861
subst 3817 572 1640 3860 3862
* 1 3694
= 3711 3864
refl 1000
law 3866
subst 3865 818 1638 2375 3867
subst 3814 3815 1641 3863 3868
subst 3814 1641 1315 2233 3869
refl 1002
law 3871
subst 3813 1000 1315 3870 3872
subst 3720 3721 1414 3811 3873
subst 3720 1414 1315 1416 3874
refl 3717
law 3876
subst 3719 1002 1315 3875 3877
+ 1 3713
= 3714 3879
= 3710 1
+ 0 1313
spec 3 1313 1119
+ 0 909
+ 0 3709
= 3885 2
= 3709 1
+ 1289 908
+ 1320 3708
= 3889 1353
= 3708 1
* 2403 412
* 1287 3679
= 3893 3243
= 3679 1
+ 1796 0
add0 1796
law 3897
+ 1796 411
+ 1877 1241
= 3900 2525
refl 3899
law 3902
subst 3901 411 0 2425 3903
= 3679 2429
= 3678 1
+ 1796 72
+ 1877 72
= 3908 2525
refl 3907
law 3910
subst 3909 72 0 1423 3911
= 3678 3748
refl 93
law 3914
subst 3913 92 1796 1888 3915
subst 3906 3907 3896 3912 3916
subst 3906 3896 1796 3898 3917
refl 412
law 3919
subst 3905 93 1796 3918 3920
subst 3895 3899 3896 3904 3921
subst 3895 3896 1796 3898 3922
refl 3892
law 3924
subst 3894 412 1796 3923 3925
* 1 3679
= 3708 3927
= 3681 1
+ 2403 0
add0 2403
law 3931
+ 2403 413
+ 1287 3680
+ 1287 1
= 3934 3935
= 3680 1
* 0 1796
spec 37 1796 1119
= 3680 36
refl 413
law 3941
subst 3940 412 1796 3923 3942
subst 3937 3938 0 3939 3943
refl 3933
law 3945
subst 3936 413 0 3944 3946
+ 1 3680
= 3681 3948
= 3677 1
= 3677 1479
= 3676 1
+ 0 414
+ 0 1237
= 3954 2
refl 3953
law 3956
subst 3955 414 94 2550 3957
= 3676 2554
= 3675 1
+ 0 84
+ 0 1226
= 3962 2
refl 3961
law 3964
subst 3963 84 0 1615 3965
+ 1 1226
= 3675 3967
refl 98
law 3969
subst 3968 36 0 1439 3970
subst 3960 3961 1428 3966 3971
subst 3960 1428 0 1430 3972
refl 415
law 3974
subst 3959 98 0 3973 3975
subst 3952 3953 2543 3958 3976
subst 3952 2543 94 2544 3977
refl 416
law 3979
subst 3951 415 94 3978 3980
subst 3950 2474 2403 2501 3981
refl 907
law 3983
subst 3949 416 2403 3982 3984
subst 3929 3933 3930 3947 3985
subst 3929 3930 2403 3932 3986
refl 908
law 3988
subst 3928 907 2403 3987 3989
subst 3891 3892 3189 3926 3990
subst 3891 3189 1289 3328 3991
refl 3888
law 3993
subst 3890 908 1289 3992 3994
+ 1 3708
= 3709 3996
= 3707 1
* 1823 415
* 1827 3676
= 4000 3420
refl 3999
law 4002
subst 4001 415 94 3978 4003
* 1 3676
= 3707 4005
= 3685 1
+ 0 1823
spec 3 1823 1119
+ 0 419
+ 0 3684
= 4011 2
= 3684 1
= 3684 1479
refl 419
law 4015
subst 4014 412 1796 3923 4016
subst 4013 2473 1823 2520 4017
refl 4010
law 4019
subst 4012 419 1823 4018 4020
+ 1 3684
= 3685 4022
= 3683 1
* 0 94
spec 37 94 1119
= 3683 36
refl 420
law 4028
subst 4027 415 94 3978 4029
subst 4024 4025 0 4026 4030
refl 905
law 4032
subst 4023 420 0 4031 4033
subst 4007 4010 4008 4021 4034
subst 4007 4008 1823 4009 4035
refl 906
law 4037
subst 4006 905 1823 4036 4038
subst 3998 3999 3353 4004 4039
subst 3998 3353 1289 3425 4040
refl 909
law 4042
subst 3997 906 1289 4041 4043
subst 3887 3888 1313 3995 4044
refl 3884
law 4046
subst 3886 909 1313 4045 4047
+ 1 3709
= 3710 4049
= 3706 1
+ 0 511
+ 0 3705
= 4053 2
= 3705 1
+ 2646 1286
* 4056 0
mul0 4056
law 4058
* 4056 490
+ 2403 1317
* 4061 3672
* 4061 1
= 4062 4063
= 3672 1
+ 0 212
+ 0 3671
= 4067 2
= 3671 1
+ 0 211
+ 0 1219
= 4071 2
refl 4070
law 4073
subst 4072 211 0 1594 4074
+ 1 1219
= 3671 4076
refl 212
law 4078
subst 4077 209 0 2901 4079
subst 4069 4070 1428 4075 4080
subst 4069 1428 0 1430 4081
refl 4066
law 4083
subst 4068 212 0 4082 4084
+ 1 3671
= 3672 4086
refl 490
law 4088
subst 4087 404 0 2873 4089
subst 4065 4066 1428 4085 4090
subst 4065 1428 0 1430 4091
refl 4060
law 4093
subst 4064 490 0 4092 4094
* 1 3672
= 3705 4096
= 3669 1
+ 1286 2646
+ 1 1317
= 2890 4100
spec 15 1286 1119
spec 4101 2646 4102
+ 1286 217
+ 1317 3668
= 4105 2890
= 3668 1
+ 2646 0
add0 2646
law 4109
+ 2646 216
+ 2403 1228
+ 2403 1
= 4112 4113
refl 4111
law 4115
subst 4114 216 0 2352 4116
+ 1 1228
= 3668 4118
refl 217
law 4120
subst 4119 215 2646 2851 4121
subst 4107 4111 4108 4117 4122
subst 4107 4108 2646 4110 4123
refl 4104
law 4125
subst 4106 217 2646 4124 4126
+ 1 3668
= 3669 4128
refl 492
law 4130
subst 4129 407 1286 2932 4131
subst 4098 4104 4099 4127 4132
subst 4098 4099 4056 4103 4133
refl 511
law 4135
subst 4097 492 4056 4134 4136
subst 4055 4060 4057 4095 4137
subst 4055 4057 0 4059 4138
refl 4052
law 4140
subst 4054 511 0 4139 4141
+ 1 3705
= 3706 4143
= 3704 1
* 0 4056
spec 37 4056 1119
* 0 492
* 0 3669
= 4149 36
refl 4148
law 4151
subst 4150 492 4056 4134 4152
* 1 3669
= 3704 4154
refl 512
law 4156
subst 4155 490 0 4092 4157
subst 4145 4148 4146 4153 4158
subst 4145 4146 0 4147 4159
refl 998
law 4161
subst 4144 512 0 4160 4162
subst 4051 4052 1428 4142 4163
subst 4051 1428 0 1430 4164
refl 999
law 4166
subst 4050 998 0 4165 4167
subst 3881 3884 3882 4048 4168
subst 3881 3882 1313 3883 4169
refl 1003
law 4171
subst 3880 999 1313 4170 4172
subst 3716 3717 1316 3878 4173
subst 3716 1316 1299 1409 4174
subst 3715 1003 1299 4175 4172
+ 1299 996
+ 3001 3701
= 4178 3003
= 3701 1
+ 0 995
+ 0 3700
= 4182 2
= 3700 1
* 1638 574
* 1644 3699
= 4186 2221
refl 4185
law 4188
subst 4187 574 0 3798 4189
= 3700 3802
refl 995
law 4192
subst 4191 818 1638 2375 4193
subst 4184 4185 3010 4190 4194
subst 4184 3010 0 3012 4195
refl 4181
law 4197
subst 4183 995 0 4196 4198
+ 1 3700
= 3701 4200
= 3695 1
* 0 572
* 0 3694
= 4204 36
refl 4203
law 4206
subst 4205 572 1640 3860 4207
= 3695 3864
refl 994
law 4210
subst 4209 816 0 1625 4211
subst 4202 4203 3031 4208 4212
subst 4202 3031 0 3032 4213
refl 996
law 4215
subst 4201 994 0 4214 4216
subst 4180 4181 1428 4199 4217
subst 4180 1428 0 1430 4218
refl 4177
law 4220
subst 4179 996 0 4219 4221
+ 1 3701
= 3702 4223
= 3688 1
+ 1289 1294
+ 1289 4226
+ 1282 4227
+ 1285 1292
+ 4228 4229
+ 1320 1331
+ 1320 4231
+ 1324 4232
+ 1327 1329
+ 4233 4234
= 4235 1
+ 4227 4229
+ 1282 4237
+ 4232 4234
+ 1324 4239
= 4240 1349
= 4239 1
+ 4226 4229
+ 1289 4243
+ 4231 4234
+ 1320 4245
= 4246 1353
= 4245 1
+ 1294 4229
+ 1289 4249
+ 1331 4234
+ 1320 4251
= 4252 1353
= 4251 1
+ 1285 3085
+ 1327 3087
= 4256 1351
refl 4255
law 4258
subst 4257 3085 1295 3094 4259
spec 3122 1292 3123
subst 4254 4255 1314 4260 4261
refl 4250
law 4263
subst 4253 4249 1314 4262 4264
+ 4231 1
= 4266 3099
spec 1404 1294 1405
spec 4267 4229 4268
subst 4248 4250 1384 4265 4269
subst 4248 1384 1337 1389 4270
refl 4244
law 4272
subst 4247 4243 1337 4271 4273
+ 4232 1
+ 1320 4266
= 4275 4276
spec 1404 4226 1405
spec 4277 4229 4278
subst 4242 4244 1345 4274 4279
subst 4242 1345 1298 1368 4280
refl 4238
law 4282
subst 4241 4237 1298 4281 4283
+ 4233 1
+ 1324 4275
= 4285 4286
spec 1687 4227 1688
spec 4287 4229 4288
subst 4236 4238 1299 4284 4289
+ 4228 918
+ 4233 3687
= 4292 4285
= 3687 1
+ 1292 1285
+ 1 1329
= 1662 4296
spec 15 1292 1119
spec 4297 1285 4298
+ 1292 917
+ 1329 3686
= 4301 1662
= 3686 1
* 1823 412
* 1827 3679
= 4305 3420
refl 4304
law 4307
subst 4306 412 1796 3923 4308
= 3686 3927
refl 917
law 4311
subst 4310 905 1823 4036 4312
subst 4303 4304 3352 4309 4313
subst 4303 3352 1285 3485 4314
refl 4300
law 4316
subst 4302 917 1285 4315 4317
+ 1 3686
= 3687 4319
= 3682 1
* 2403 415
* 1287 3676
= 4323 3243
refl 4322
law 4325
subst 4324 415 94 3978 4326
= 3682 4005
refl 916
law 4329
subst 4328 907 2403 3987 4330
subst 4321 4322 3190 4327 4331
subst 4321 3190 1292 3248 4332
refl 918
law 4334
subst 4320 916 1292 4333 4335
subst 4294 4300 4295 4318 4336
subst 4294 4295 4229 4299 4337
refl 4291
law 4339
subst 4293 918 4229 4338 4340
+ 1 3687
= 3688 4342
= 3674 1
+ 4228 0
add0 4228
law 4346
+ 4228 491
+ 4233 3673
= 4349 4285
= 3673 1
* 0 490
* 0 3672
= 4353 36
refl 4352
law 4355
subst 4354 490 0 4092 4356
= 3673 4096
refl 491
law 4359
subst 4358 490 0 4092 4360
subst 4351 4352 72 4357 4361
subst 4351 72 0 1423 4362
refl 4348
law 4364
subst 4350 491 0 4363 4365
+ 1 3673
= 3674 4367
= 3670 1
* 4056 4056
* 4061 4061
= 4371 1
+ 1282 1289
+ 4373 4226
+ 1324 1320
+ 4375 1
= 4376 1373
spec 1687 1289 1688
spec 4377 4226 4378
* 2646 4056
* 1286 4056
+ 4380 4381
* 2403 4061
* 1317 4061
+ 4383 4384
= 4385 1
+ 4373 4381
+ 4375 4384
= 4388 4376
= 4384 1
+ 2647 1765
+ 2648 3630
= 4392 1
+ 1289 1765
+ 1320 3630
= 4395 1353
refl 4394
law 4397
subst 4396 1765 1294 3632 4398
+ 1 3630
= 4392 4400
refl 4391
law 4402
subst 4401 2647 1289 2808 4403
subst 4393 4394 4226 4399 4404
* 1317 4113
+ 2648 1726
= 4406 4407
* 1357 8
* 1357 5
* 1357 1
+ 4410 4411
= 4409 4412
all 4413
spec 55 1286 1119
spec 4414 2646 4415
spec 4408 1286 4416
subst 4390 4391 4226 4405 4417
refl 4387
law 4419
subst 4389 4381 4226 4418 4420
+ 1 4384
= 4385 4422
= 4383 1
+ 3550 2949
+ 3551 2950
= 4426 1
+ 1282 2949
+ 1324 2950
= 4429 1349
refl 4428
law 4431
subst 4430 2949 1289 2966 4432
+ 1 2950
= 4426 4434
refl 4425
law 4436
subst 4435 3550 1282 3611 4437
subst 4427 4428 4373 4433 4438
* 2403 4113
+ 3551 2961
= 4440 4441
* 1287 8
* 1287 5
+ 4444 3243
= 4443 4445
all 4446
spec 55 2646 1119
spec 4447 2646 4448
spec 4442 1286 4449
subst 4424 4425 4373 4439 4450
refl 4382
law 4452
subst 4423 4380 4373 4451 4453
subst 4386 4387 4374 4421 4454
+ 2961 1726
= 4063 4456
+ 1287 5
* 4458 1
+ 3243 40
= 4459 4460
all 4461
spec 61 2646 1119
spec 4462 1286 4463
spec 4457 4056 4464
subst 4372 4382 4374 4455 4465
subst 4372 4374 4228 4379 4466
* 4056 492
* 4061 3669
= 4469 4063
refl 4468
law 4471
subst 4470 492 4056 4134 4472
= 3670 4154
refl 493
law 4475
subst 4474 492 4056 4134 4476
subst 4369 4468 4370 4473 4477
subst 4369 4370 4228 4467 4478
refl 992
law 4480
subst 4368 493 4228 4479 4481
subst 4344 4348 4345 4366 4482
subst 4344 4345 4228 4347 4483
refl 993
law 4485
subst 4343 992 4228 4484 4486
subst 4225 4291 4230 4341 4487
subst 4225 4230 1299 4290 4488
refl 997
law 4490
subst 4224 993 1299 4489 4491
subst 3703 4177 2995 4222 4492
subst 3703 2995 1299 2997 4493
subst 3703 1299 1003 4176 4494
gen 4495
gen 4496
gen 4497
gen 4498
gen 4499
mp 1009 3667 4500
intro 4501
+ 1220 130
* 4503 0
+ 1217 72
* 4505 5
+ 4504 4506
+ 1216 4507
* 4508 4508
* 4505 0
* 4503 5
+ 4510 4511
+ 1227 4512
* 4513 4513
+ 4509 4514
+ 1235 1241
* 70 4516
+ 1240 1237
* 0 4518
+ 4517 4519
* 4520 4516
* 0 4516
* 70 4518
+ 4522 4523
* 4524 4518
+ 4521 4525
+ 4515 4526
* 4503 17
+ 4528 4510
+ 1253 4529
* 4530 1263
* 4505 17
+ 4532 4504
+ 1266 4533
* 4534 1273
+ 4531 4535
+ 4527 4536
= 4537 1
* 4513 4508
* 4508 4513
+ 4539 4540
* 4524 4516
* 4520 4518
+ 4542 4543
+ 4541 4544
* 4534 1263
* 4530 1273
+ 4546 4547
+ 4545 4548
= 1 4549
= 4549 1
+ 1313 984
+ 1321 4548
= 4553 1398
= 4548 1
+ 1315 983
+ 1334 4547
= 4557 1419
= 4547 1
= 4547 1533
= 4530 1
+ 0 128
+ 0 4529
= 4563 2
= 4529 1
+ 0 87
+ 0 4510
= 4567 2
= 4510 1
= 4510 1471
= 4505 1
+ 1569 0
add0 1569
law 4573
+ 1569 72
+ 1642 72
+ 1642 1
= 4576 4577
refl 4575
law 4579
subst 4578 72 0 1423 4580
= 4505 3748
refl 74
law 4583
subst 4582 50 1569 1580 4584
subst 4571 4575 4572 4581 4585
subst 4571 4572 1569 4574 4586
refl 87
law 4588
subst 4570 74 1569 4587 4589
subst 4569 1570 0 1572 4590
refl 4566
law 4592
subst 4568 87 0 4591 4593
+ 1 4510
= 4529 4595
= 4528 1
= 4528 1467
= 4503 1
= 4503 3773
refl 78
law 4601
subst 4600 76 0 1544 4602
subst 4599 3767 1428 3772 4603
subst 4599 1428 0 1430 4604
refl 127
law 4606
subst 4598 78 0 4605 4607
subst 4597 76 0 1544 4608
refl 128
law 4610
subst 4596 127 0 4609 4611
subst 4565 4566 1428 4594 4612
subst 4565 1428 0 1430 4613
refl 4562
law 4615
subst 4564 128 0 4614 4616
+ 1 4529
= 4530 4618
refl 778
law 4620
subst 4619 673 0 1620 4621
subst 4561 4562 1428 4617 4622
subst 4561 1428 0 1430 4623
refl 983
law 4625
subst 4560 778 0 4624 4626
subst 4559 1424 72 1532 4627
subst 4559 72 0 1423 4628
refl 4556
law 4630
subst 4558 983 0 4629 4631
+ 1 4547
= 4548 4633
= 4546 1
= 4546 2307
= 4534 1
+ 125 114
+ 1265 4533
= 4639 2311
= 4533 1
+ 1637 0
add0 1637
law 4643
+ 1637 79
+ 1643 4504
+ 1643 1
= 4646 4647
= 4504 1
= 4504 1471
refl 79
law 4651
subst 4650 78 0 4605 4652
subst 4649 72 0 1423 4653
refl 4645
law 4655
subst 4648 79 0 4654 4656
+ 1 4504
= 4533 4658
= 4532 1
= 4532 1467
refl 113
law 4662
subst 4661 74 1569 4587 4663
subst 4660 2326 1637 2336 4664
refl 114
law 4666
subst 4659 113 1637 4665 4667
subst 4641 4645 4642 4657 4668
subst 4641 4642 1637 4644 4669
refl 4638
law 4671
subst 4640 114 1637 4670 4672
+ 1 4533
= 4534 4674
refl 780
law 4676
subst 4675 676 125 2370 4677
subst 4637 4638 2310 4673 4678
subst 4637 2310 1638 2315 4679
refl 982
law 4681
subst 4636 780 1638 4680 4682
subst 4635 2234 1641 2306 4683
subst 4635 1641 1315 2233 4684
refl 984
law 4686
subst 4634 982 1315 4685 4687
subst 4555 4556 1414 4632 4688
subst 4555 1414 1315 1416 4689
refl 4552
law 4691
subst 4554 984 1315 4690 4692
+ 1 4548
= 4549 4694
= 4545 1
+ 0 883
+ 0 4544
= 4698 2
= 4544 1
+ 1289 882
+ 1320 4543
= 4702 1353
= 4543 1
* 1823 533
* 1827 4518
= 4706 3420
= 4518 1
= 4518 2554
refl 533
law 4710
subst 4709 163 0 2437 4711
subst 4708 3953 2543 3958 4712
subst 4708 2543 94 2544 4713
refl 4705
law 4715
subst 4707 533 94 4714 4716
* 1 4518
= 4543 4718
= 4520 1
+ 1823 0
add0 1823
law 4722
+ 1823 534
+ 1827 4519
= 4725 2482
= 4519 1
= 4519 36
refl 534
law 4729
subst 4728 533 94 4714 4730
subst 4727 4025 0 4026 4731
refl 4724
law 4733
subst 4726 534 0 4732 4734
+ 1 4519
= 4520 4736
= 4517 1
= 4517 1479
= 4516 1
= 4516 2429
refl 535
law 4742
subst 4741 166 1796 2571 4743
subst 4740 3899 3896 3904 4744
subst 4740 3896 1796 3898 4745
refl 536
law 4747
subst 4739 535 1796 4746 4748
subst 4738 2473 1823 2520 4749
refl 881
law 4751
subst 4737 536 1823 4750 4752
subst 4720 4724 4721 4735 4753
subst 4720 4721 1823 4723 4754
refl 882
law 4756
subst 4719 881 1823 4755 4757
subst 4704 4705 3353 4717 4758
subst 4704 3353 1289 3425 4759
refl 4701
law 4761
subst 4703 882 1289 4760 4762
+ 1 4543
= 4544 4764
= 4542 1
* 2403 535
* 1287 4516
= 4768 3243
refl 4767
law 4770
subst 4769 535 1796 4746 4771
* 1 4516
= 4542 4773
= 4524 1
+ 0 2403
spec 3 2403 1119
+ 0 539
+ 0 4523
= 4779 2
= 4523 1
= 4523 1479
refl 539
law 4783
subst 4782 533 94 4714 4784
subst 4781 2474 2403 2501 4785
refl 4778
law 4787
subst 4780 539 2403 4786 4788
+ 1 4523
= 4524 4790
= 4522 1
= 4522 36
refl 540
law 4794
subst 4793 535 1796 4746 4795
subst 4792 3938 0 3939 4796
refl 879
law 4798
subst 4791 540 0 4797 4799
subst 4775 4778 4776 4789 4800
subst 4775 4776 2403 4777 4801
refl 880
law 4803
subst 4774 879 2403 4802 4804
subst 4766 4767 3189 4772 4805
subst 4766 3189 1289 3328 4806
refl 883
law 4808
subst 4765 880 1289 4807 4809
subst 4700 4701 1313 4763 4810
refl 4697
law 4812
subst 4699 883 1313 4811 4813
+ 1 4544
= 4545 4815
= 4541 1
+ 0 473
+ 0 4540
= 4819 2
= 4540 1
* 4056 450
* 4061 4513
= 4823 4063
= 4513 1
+ 0 156
+ 0 4512
= 4827 2
= 4512 1
+ 0 86
+ 0 4511
= 4831 2
= 4511 1
= 4511 45
refl 86
law 4835
subst 4834 78 0 4605 4836
subst 4833 36 0 1439 4837
refl 4830
law 4839
subst 4832 86 0 4838 4840
+ 1 4511
= 4512 4842
refl 156
law 4844
subst 4843 87 0 4591 4845
subst 4829 4830 1428 4841 4846
subst 4829 1428 0 1430 4847
refl 4826
law 4849
subst 4828 156 0 4848 4850
+ 1 4512
= 4513 4852
refl 450
law 4854
subst 4853 404 0 2873 4855
subst 4825 4826 1428 4851 4856
subst 4825 1428 0 1430 4857
refl 4822
law 4859
subst 4824 450 0 4858 4860
* 1 4513
= 4540 4862
= 4508 1
+ 1286 159
+ 1317 4507
= 4866 2890
= 4507 1
+ 0 75
+ 0 4506
= 4870 2
= 4506 1
= 4506 45
refl 75
law 4874
subst 4873 74 1569 4587 4875
subst 4872 2051 2646 2846 4876
refl 4869
law 4878
subst 4871 75 2646 4877 4879
+ 1 4506
= 4507 4881
refl 159
law 4883
subst 4882 79 0 4654 4884
subst 4868 4869 2813 4880 4885
subst 4868 2813 2646 2814 4886
refl 4865
law 4888
subst 4867 159 2646 4887 4889
+ 1 4507
= 4508 4891
refl 452
law 4893
subst 4892 407 1286 2932 4894
subst 4864 4865 4099 4890 4895
subst 4864 4099 4056 4103 4896
refl 473
law 4898
subst 4863 452 4056 4897 4899
subst 4821 4822 4057 4861 4900
subst 4821 4057 0 4059 4901
refl 4818
law 4903
subst 4820 473 0 4902 4904
+ 1 4540
= 4541 4906
= 4539 1
* 0 452
* 0 4508
= 4910 36
refl 4909
law 4912
subst 4911 452 4056 4897 4913
* 1 4508
= 4539 4915
refl 474
law 4917
subst 4916 450 0 4858 4918
subst 4908 4909 4146 4914 4919
subst 4908 4146 0 4147 4920
refl 980
law 4922
subst 4907 474 0 4921 4923
subst 4817 4818 1428 4905 4924
subst 4817 1428 0 1430 4925
refl 981
law 4927
subst 4816 980 0 4926 4928
subst 4696 4697 3882 4814 4929
subst 4696 3882 1313 3883 4930
refl 985
law 4932
subst 4695 981 1313 4931 4933
subst 4551 4552 1316 4693 4934
subst 4551 1316 1299 1409 4935
subst 4550 985 1299 4936 4933
+ 1299 978
+ 3001 4536
= 4939 3003
= 4536 1
+ 0 977
+ 0 4535
= 4943 2
= 4535 1
= 4535 1533
refl 977
law 4947
subst 4946 780 1638 4680 4948
subst 4945 3013 3010 3018 4949
subst 4945 3010 0 3012 4950
refl 4942
law 4952
subst 4944 977 0 4951 4953
+ 1 4535
= 4536 4955
= 4531 1
= 4531 2307
refl 976
law 4959
subst 4958 778 0 4624 4960
subst 4957 3033 3031 3038 4961
subst 4957 3031 0 3032 4962
refl 978
law 4964
subst 4956 976 0 4963 4965
subst 4941 4942 1428 4954 4966
subst 4941 1428 0 1430 4967
refl 4938
law 4969
subst 4940 978 0 4968 4970
+ 1 4536
= 4537 4972
= 4527 1
+ 4228 892
+ 4233 4526
= 4976 4285
= 4526 1
+ 1285 891
+ 1327 4525
= 4980 1351
= 4525 1
* 2403 533
* 1287 4518
= 4984 3243
refl 4983
law 4986
subst 4985 533 94 4714 4987
= 4525 4718
refl 891
law 4990
subst 4989 879 2403 4802 4991
subst 4982 4983 3190 4988 4992
subst 4982 3190 1292 3248 4993
refl 4979
law 4995
subst 4981 891 1292 4994 4996
+ 1 4525
= 4526 4998
= 4521 1
* 1823 535
* 1827 4516
= 5002 3420
refl 5001
law 5004
subst 5003 535 1796 4746 5005
= 4521 4773
refl 890
law 5008
subst 5007 881 1823 4755 5009
subst 5000 5001 3352 5006 5010
subst 5000 3352 1285 3485 5011
refl 892
law 5013
subst 4999 890 1285 5012 5014
subst 4978 4979 4229 4997 5015
refl 4975
law 5017
subst 4977 892 4229 5016 5018
+ 1 4526
= 4527 5020
= 4515 1
+ 4228 451
+ 4233 4514
= 5024 4285
= 4514 1
* 0 450
* 0 4513
= 5028 36
refl 5027
law 5030
subst 5029 450 0 4858 5031
= 4514 4862
refl 451
law 5034
subst 5033 450 0 4858 5035
subst 5026 5027 72 5032 5036
subst 5026 72 0 1423 5037
refl 5023
law 5039
subst 5025 451 0 5038 5040
+ 1 4514
= 4515 5042
= 4509 1
* 4056 452
* 4061 4508
= 5046 4063
refl 5045
law 5048
subst 5047 452 4056 4897 5049
= 4509 4915
refl 453
law 5052
subst 5051 452 4056 4897 5053
subst 5044 5045 4370 5050 5054
subst 5044 4370 4228 4467 5055
refl 974
law 5057
subst 5043 453 4228 5056 5058
subst 5022 5023 4345 5041 5059
subst 5022 4345 4228 4347 5060
refl 975
law 5062
subst 5021 974 4228 5061 5063
subst 4974 4975 4230 5019 5064
subst 4974 4230 1299 4290 5065
refl 979
law 5067
subst 4973 975 1299 5066 5068
subst 4538 4938 2995 4971 5069
subst 4538 2995 1299 2997 5070
subst 4538 1299 985 4937 5071
gen 5072
gen 5073
gen 5074
gen 5075
gen 5076
mp 991 4502 5077
intro 5078
+ 4511 4510
+ 1216 5080
* 5081 5081
+ 4506 4504
+ 1227 5083
* 5084 5084
+ 5082 5085
+ 3675 1241
* 70 5087
+ 3678 1237
* 0 5089
+ 5088 5090
* 5091 5087
* 0 5087
* 70 5089
+ 5093 5094
* 5095 5089
+ 5092 5096
+ 5086 5097
* 4530 3694
* 4534 3699
+ 5099 5100
+ 5098 5101
= 5102 1
* 5084 5081
* 5081 5084
+ 5104 5105
* 5095 5087
* 5091 5089
+ 5107 5108
+ 5106 5109
* 4534 3694
* 4530 3699
+ 5111 5112
+ 5110 5113
= 1 5114
= 5114 1
+ 1313 966
+ 1321 5113
= 5118 1398
= 5113 1
+ 1315 965
+ 1334 5112
= 5122 1419
= 5112 1
= 5112 3802
refl 965
law 5126
subst 5125 778 0 4624 5127
subst 5124 3725 72 3801 5128
subst 5124 72 0 1423 5129
refl 5121
law 5131
subst 5123 965 0 5130 5132
+ 1 5112
= 5113 5134
= 5111 1
= 5111 3864
refl 964
law 5138
subst 5137 780 1638 4680 5139
subst 5136 3815 1641 3863 5140
subst 5136 1641 1315 2233 5141
refl 966
law 5143
subst 5135 964 1315 5142 5144
subst 5120 5121 1414 5133 5145
subst 5120 1414 1315 1416 5146
refl 5117
law 5148
subst 5119 966 1315 5147 5149
+ 1 5113
= 5114 5151
= 5110 1
+ 1313 857
+ 1321 5109
= 5155 1398
= 5109 1
+ 0 856
+ 0 5108
= 5159 2
= 5108 1
= 5090 36
= 5089 1
= 5089 2554
refl 495
law 5165
subst 5164 93 1796 3918 5166
subst 5163 2539 2468 2553 5167
refl 496
law 5169
subst 5162 495 2468 5168 5170
* 1 5089
= 5108 5172
= 5091 1
+ 0 496
+ 0 5090
= 5176 2
= 5090 1
subst 5178 2596 0 2597 5171
refl 5175
law 5180
subst 5177 496 0 5179 5181
+ 1 5090
= 5091 5183
= 5088 1
= 5088 1479
= 5087 1
= 5087 2429
refl 497
law 5189
subst 5188 98 0 3973 5190
subst 5187 2414 1428 2428 5191
subst 5187 1428 0 1430 5192
refl 498
law 5194
subst 5186 497 0 5193 5195
subst 5185 77 0 1451 5196
refl 855
law 5198
subst 5184 498 0 5197 5199
subst 5174 5175 1428 5182 5200
subst 5174 1428 0 1430 5201
refl 856
law 5203
subst 5173 855 0 5202 5204
subst 5161 496 2596 5171 5205
subst 5161 2596 0 2597 5206
refl 5158
law 5208
subst 5160 856 0 5207 5209
+ 1 5108
= 5109 5211
= 5107 1
* 2404 497
* 2409 5087
= 5215 2411
refl 5214
law 5217
subst 5216 497 0 5193 5218
* 1 5087
= 5107 5220
= 5095 1
+ 0 2404
spec 3 2404 1119
+ 0 501
+ 0 5094
= 5226 2
= 5094 1
= 5094 1479
refl 501
law 5230
subst 5229 495 2468 5168 5231
subst 5228 2469 2404 2536 5232
refl 5225
law 5234
subst 5227 501 2404 5233 5235
+ 1 5094
= 5095 5237
= 5093 1
= 5093 36
refl 502
law 5241
subst 5240 497 0 5193 5242
subst 5239 72 0 1423 5243
refl 853
law 5245
subst 5238 502 0 5244 5246
subst 5222 5225 5223 5236 5247
subst 5222 5223 2404 5224 5248
refl 854
law 5250
subst 5221 853 2404 5249 5251
subst 5213 5214 2405 5219 5252
subst 5213 2405 0 2407 5253
refl 857
law 5255
subst 5212 854 0 5254 5256
subst 5157 5158 1428 5210 5257
subst 5157 1428 0 1430 5258
refl 5154
law 5260
subst 5156 857 0 5259 5261
+ 1 5109
= 5110 5263
= 5106 1
+ 1289 433
+ 1320 5105
= 5267 1353
= 5105 1
* 1286 405
* 1317 5084
= 5271 1726
= 5084 1
+ 0 80
+ 0 5083
= 5275 2
= 5083 1
+ 2646 79
+ 2403 4504
= 5279 4113
refl 5278
law 5281
subst 5280 79 0 4654 5282
= 5083 4658
refl 80
law 5285
subst 5284 75 2646 4877 5286
subst 5277 5278 4108 5283 5287
subst 5277 4108 2646 4110 5288
refl 5274
law 5290
subst 5276 80 2646 5289 5291
+ 1 5083
= 5084 5293
refl 405
law 5295
subst 5294 404 0 2873 5296
subst 5273 5274 2813 5292 5297
subst 5273 2813 2646 2814 5298
refl 5270
law 5300
subst 5272 405 2646 5299 5301
* 1 5084
= 5105 5303
= 5081 1
+ 1286 88
+ 1317 5080
= 5307 2890
= 5080 1
= 5080 4595
refl 88
law 5311
subst 5310 86 0 4838 5312
subst 5309 4566 1428 4594 5313
subst 5309 1428 0 1430 5314
refl 5306
law 5316
subst 5308 88 0 5315 5317
+ 1 5080
= 5081 5319
refl 408
law 5321
subst 5320 407 1286 2932 5322
subst 5305 5306 2885 5318 5323
subst 5305 2885 1286 2887 5324
refl 433
law 5326
subst 5304 408 1286 5325 5327
subst 5269 5270 2647 5302 5328
subst 5269 2647 1289 2808 5329
refl 5266
law 5331
subst 5268 433 1289 5330 5332
+ 1 5105
= 5106 5334
= 5104 1
* 2646 408
* 2403 5081
= 5338 2961
refl 5337
law 5340
subst 5339 408 1286 5325 5341
* 1 5081
= 5104 5343
refl 434
law 5345
subst 5344 405 2646 5299 5346
subst 5336 5337 2949 5342 5347
subst 5336 2949 1289 2966 5348
refl 962
law 5350
subst 5335 434 1289 5349 5351
subst 5265 5266 1313 5333 5352
refl 963
law 5354
subst 5264 962 1313 5353 5355
subst 5153 5154 2392 5262 5356
subst 5153 2392 1313 2394 5357
refl 967
law 5359
subst 5152 963 1313 5358 5360
subst 5116 5117 1316 5150 5361
subst 5116 1316 1299 1409 5362
subst 5115 967 1299 5363 5360
+ 1299 960
+ 3001 5101
= 5366 3003
= 5101 1
+ 0 959
+ 0 5100
= 5370 2
= 5100 1
= 5100 3802
refl 959
law 5374
subst 5373 780 1638 4680 5375
subst 5372 4185 3010 4190 5376
subst 5372 3010 0 3012 5377
refl 5369
law 5379
subst 5371 959 0 5378 5380
+ 1 5100
= 5101 5382
= 5099 1
= 5099 3864
refl 958
law 5386
subst 5385 778 0 4624 5387
subst 5384 4203 3031 4208 5388
subst 5384 3031 0 3032 5389
refl 960
law 5391
subst 5383 958 0 5390 5392
subst 5368 5369 1428 5381 5393
subst 5368 1428 0 1430 5394
refl 5365
law 5396
subst 5367 960 0 5395 5397
+ 1 5101
= 5102 5399
= 5098 1
+ 3056 866
+ 3061 5097
= 5403 3129
= 5097 1
+ 0 3059
spec 3 3059 1119
+ 0 865
+ 0 5096
= 5409 2
= 5096 1
* 2404 495
* 2409 5089
= 5413 2411
refl 5412
law 5415
subst 5414 495 2468 5168 5416
= 5096 5172
refl 865
law 5419
subst 5418 853 2404 5249 5420
subst 5411 5412 3159 5417 5421
subst 5411 3159 3059 3520 5422
refl 5408
law 5424
subst 5410 865 3059 5423 5425
+ 1 5096
= 5097 5427
= 5092 1
= 5092 5220
refl 864
law 5431
subst 5430 855 0 5202 5432
subst 5429 502 72 5243 5433
subst 5429 72 0 1423 5434
refl 866
law 5436
subst 5428 864 0 5435 5437
subst 5405 5408 5406 5426 5438
subst 5405 5406 3059 5407 5439
refl 5402
law 5441
subst 5404 866 3059 5440 5442
+ 1 5097
= 5098 5444
= 5086 1
+ 1294 406
+ 1331 5085
= 5448 3090
= 5085 1
* 2646 405
* 2403 5084
= 5452 2961
refl 5451
law 5454
subst 5453 405 2646 5299 5455
= 5085 5303
refl 406
law 5458
subst 5457 405 2646 5299 5459
subst 5450 5451 3550 5456 5460
subst 5450 3550 1282 3611 5461
refl 5447
law 5463
subst 5449 406 1282 5462 5464
+ 1 5085
= 5086 5466
= 5082 1
* 1286 408
* 1317 5081
= 5470 1726
refl 5469
law 5472
subst 5471 408 1286 5325 5473
= 5082 5343
refl 409
law 5476
subst 5475 408 1286 5325 5477
subst 5468 5469 1765 5474 5478
subst 5468 1765 1294 3632 5479
refl 956
law 5481
subst 5467 409 1294 5480 5482
subst 5446 5447 3544 5465 5483
subst 5446 3544 3056 3545 5484
refl 957
law 5486
subst 5445 956 3056 5485 5487
subst 5401 5402 3060 5443 5488
subst 5401 3060 1299 3134 5489
refl 961
law 5491
subst 5400 957 1299 5490 5492
subst 5103 5365 2995 5398 5493
subst 5103 2995 1299 2997 5494
subst 5103 1299 967 5364 5495
gen 5496
gen 5497
gen 5498
gen 5499
gen 5500
mp 973 5079 5501
intro 5502
+ 1216 1230
* 5504 5504
+ 1227 1223
* 5506 5506
+ 5505 5507
+ 5508 1305
+ 1253 1268
+ 676 1272
* 5510 5511
+ 1266 1255
+ 673 1262
* 5513 5514
+ 5512 5515
+ 5509 5516
= 5517 1
* 5506 5504
* 5504 5506
+ 5519 5520
+ 5521 1250
* 5513 5511
* 5510 5514
+ 5523 5524
+ 5522 5525
= 1 5526
= 5526 1
+ 3059 3056
+ 3064 3061
= 5530 1
+ 1282 1297
+ 1285 5532
+ 1327 1349
+ 1324 1351
= 5534 5535
+ 3169 1
+ 5 5537
= 3172 5538
all 5539
spec 34 1285 1119
spec 5540 1282 5541
spec 5536 1297 5542
+ 3058 3056
+ 1285 5544
+ 3063 3061
+ 1327 5546
= 5547 1351
= 5546 1
+ 1282 1296
+ 1289 5550
spec 1374 1296 1375
+ 3057 3056
+ 1289 5553
+ 3062 3061
+ 1320 5555
= 5556 1353
= 5555 1
+ 1282 1295
+ 1289 5559
spec 1374 1295 1375
+ 1292 3056
+ 1289 5562
+ 1329 3061
+ 1320 5564
= 5565 1353
+ 1329 1349
= 5567 1679
spec 1671 1282 1672
spec 5568 1294 5569
refl 5563
law 5571
subst 5566 5562 5559 5570 5572
+ 3062 1
+ 1320 1662
= 5574 5575
spec 1404 1292 1405
spec 5576 3056 5577
subst 5558 5563 5560 5573 5578
subst 5558 5560 5550 5561 5579
refl 5554
law 5581
subst 5557 5553 5550 5580 5582
+ 3063 1
+ 1320 5574
= 5584 5585
spec 1404 3057 1405
spec 5586 3056 5587
subst 5549 5554 5551 5583 5588
subst 5549 5551 5532 5552 5589
refl 5545
law 5591
subst 5548 5544 5532 5590 5592
+ 1327 5584
= 3144 5594
spec 3174 3058 3175
spec 5595 3056 5596
subst 5531 5545 5533 5593 5597
subst 5531 5533 1299 5543 5598
+ 3059 948
+ 3064 5525
= 5601 3144
= 5525 1
+ 1294 947
+ 1331 5524
= 5605 3090
= 5524 1
* 1637 469
* 1643 5514
= 5609 2027
= 5514 1
+ 0 186
+ 0 1262
= 5613 2
refl 5612
law 5615
subst 5614 186 1639 2285 5616
= 5514 2289
refl 469
law 5619
subst 5618 428 0 1524 5620
subst 5611 5612 2248 5617 5621
subst 5611 2248 1639 2249 5622
refl 5608
law 5624
subst 5610 469 1639 5623 5625
* 1 5514
= 5524 5627
= 5510 1
+ 0 234
+ 0 1268
= 5631 2
refl 5630
law 5633
subst 5632 234 1637 2357 5634
= 5510 2361
refl 729
law 5637
subst 5636 673 0 1620 5638
subst 5629 5630 2320 5635 5639
subst 5629 2320 1637 2321 5640
refl 947
law 5642
subst 5628 729 1637 5641 5643
subst 5607 5608 1998 5626 5644
subst 5607 1998 1282 2199 5645
refl 5604
law 5647
subst 5606 947 1282 5646 5648
+ 1 5524
= 5525 5650
= 5523 1
* 125 467
* 1265 5511
= 5654 1810
= 5511 1
+ 116 0
add0 116
law 5658
+ 116 181
+ 125 1272
= 5661 2239
refl 5660
law 5663
subst 5662 181 0 1502 5664
= 5511 1506
refl 467
law 5667
subst 5666 425 116 2298 5668
subst 5656 5660 5657 5665 5669
subst 5656 5657 116 5659 5670
refl 5653
law 5672
subst 5655 467 116 5671 5673
* 1 5511
= 5523 5675
= 5513 1
+ 125 0
add0 125
law 5679
+ 125 238
+ 1265 1255
= 5682 2311
refl 5681
law 5684
subst 5683 238 0 1599 5685
= 5513 1603
refl 731
law 5688
subst 5687 676 125 2370 5689
subst 5677 5681 5678 5686 5690
subst 5677 5678 125 5680 5691
refl 946
law 5693
subst 5676 731 125 5692 5694
subst 5652 5653 1704 5674 5695
subst 5652 1704 1294 1816 5696
refl 948
law 5698
subst 5651 946 1294 5697 5699
subst 5603 5604 3544 5649 5700
subst 5603 3544 3056 3545 5701
refl 5600
law 5703
subst 5602 948 3056 5702 5704
+ 1 5525
= 5526 5706
= 5522 1
+ 0 944
+ 0 1250
= 5710 2
refl 5709
law 5712
subst 5711 944 3059 3537 5713
= 5522 3541
= 5521 1
+ 0 652
+ 0 5520
= 5718 2
= 5520 1
* 4056 642
* 4061 5506
= 5722 4063
= 5506 1
+ 0 263
+ 0 1223
= 5726 2
refl 5725
law 5728
subst 5727 263 0 2911 5729
= 5506 2915
refl 642
law 5732
subst 5731 404 0 2873 5733
subst 5724 5725 1428 5730 5734
subst 5724 1428 0 1430 5735
refl 5721
law 5737
subst 5723 642 0 5736 5738
* 1 5506
= 5520 5740
= 5504 1
+ 1286 260
+ 1317 1230
= 5744 2890
refl 5743
law 5746
subst 5745 260 2646 2861 5747
= 5504 2865
refl 644
law 5750
subst 5749 407 1286 2932 5751
subst 5742 5743 4099 5748 5752
subst 5742 4099 4056 4103 5753
refl 652
law 5755
subst 5741 644 4056 5754 5756
subst 5720 5721 4057 5739 5757
subst 5720 4057 0 4059 5758
refl 5717
law 5760
subst 5719 652 0 5759 5761
+ 1 5520
= 5521 5763
= 5519 1
* 0 644
* 0 5504
= 5767 36
refl 5766
law 5769
subst 5768 644 4056 5754 5770
* 1 5504
= 5519 5772
refl 653
law 5774
subst 5773 642 0 5736 5775
subst 5765 5766 4146 5771 5776
subst 5765 4146 0 4147 5777
refl 941
law 5779
subst 5764 653 0 5778 5780
subst 5716 5717 1428 5762 5781
subst 5716 1428 0 1430 5782
refl 945
law 5784
subst 5715 941 0 5783 5785
subst 5708 5709 5406 5714 5786
subst 5708 5406 3059 5407 5787
refl 949
law 5789
subst 5707 945 3059 5788 5790
subst 5528 5600 5529 5705 5791
subst 5528 5529 1299 5599 5792
subst 5527 949 1299 5793 5790
+ 4228 939
+ 4233 5516
= 5796 4285
= 5516 1
+ 1292 938
+ 1329 5515
= 5800 1662
= 5515 1
* 125 469
* 1265 5514
= 5804 1810
refl 5803
law 5806
subst 5805 469 1639 5623 5807
= 5515 5627
refl 938
law 5810
subst 5809 731 125 5692 5811
subst 5802 5803 1703 5808 5812
subst 5802 1703 1285 1972 5813
refl 5799
law 5815
subst 5801 938 1285 5814 5816
+ 1 5515
= 5516 5818
= 5512 1
* 1637 467
* 1643 5511
= 5822 2027
refl 5821
law 5824
subst 5823 467 116 5671 5825
= 5512 5675
refl 937
law 5828
subst 5827 729 1637 5641 5829
subst 5820 5821 1999 5826 5830
subst 5820 1999 1292 2032 5831
refl 939
law 5833
subst 5819 937 1292 5832 5834
subst 5798 5799 4295 5817 5835
subst 5798 4295 4229 4299 5836
refl 5795
law 5838
subst 5797 939 4229 5837 5839
+ 1 5516
= 5517 5841
= 5509 1
+ 4228 935
+ 4233 1305
= 5845 4285
refl 5844
law 5847
subst 5846 935 0 2635 5848
= 5509 2639
= 5508 1
+ 4228 643
+ 4233 5507
= 5853 4285
= 5507 1
* 0 642
* 0 5506
= 5857 36
refl 5856
law 5859
subst 5858 642 0 5736 5860
= 5507 5740
refl 643
law 5863
subst 5862 642 0 5736 5864
subst 5855 5856 72 5861 5865
subst 5855 72 0 1423 5866
refl 5852
law 5868
subst 5854 643 0 5867 5869
+ 1 5507
= 5508 5871
= 5505 1
* 4056 644
* 4061 5504
= 5875 4063
refl 5874
law 5877
subst 5876 644 4056 5754 5878
= 5505 5772
refl 645
law 5881
subst 5880 644 4056 5754 5882
subst 5873 5874 4370 5879 5883
subst 5873 4370 4228 4467 5884
refl 930
law 5886
subst 5872 645 4228 5885 5887
subst 5851 5852 4345 5870 5888
subst 5851 4345 4228 4347 5889
refl 936
law 5891
subst 5850 930 4228 5890 5892
subst 5843 5844 4345 5849 5893
subst 5843 4345 4228 4347 5894
refl 940
law 5896
subst 5842 936 4228 5895 5897
subst 5518 5795 4230 5840 5898
subst 5518 4230 1299 4290 5899
subst 5518 1299 949 5794 5900
gen 5901
gen 5902
gen 5903
gen 5904
gen 5905
mp 955 5503 5906
intro 5907
+ 1216 3671
* 5909 5909
+ 1227 3668
* 5911 5911
+ 5910 5912
+ 5913 3709
+ 676 3698
* 5510 5915
+ 673 3693
* 5513 5917
+ 5916 5918
+ 5914 5919
= 5920 1
* 5911 5909
* 5909 5911
+ 5922 5923
+ 5924 3687
* 5513 5915
* 5510 5917
+ 5926 5927
+ 5925 5928
= 1 5929
= 5929 1
+ 3059 922
+ 3064 5928
= 5933 3144
= 5928 1
+ 1294 921
+ 1331 5927
= 5937 3090
= 5927 1
* 1637 429
* 1643 5917
= 5941 2027
= 5917 1
+ 0 134
+ 0 3693
= 5945 2
refl 5944
law 5947
subst 5946 134 1639 3850 5948
= 5917 3854
refl 429
law 5951
subst 5950 428 0 1524 5952
subst 5943 5944 2248 5949 5953
subst 5943 2248 1639 2249 5954
refl 5940
law 5956
subst 5942 429 1639 5955 5957
* 1 5917
= 5927 5959
refl 921
law 5961
subst 5960 729 1637 5641 5962
subst 5939 5940 1998 5958 5963
subst 5939 1998 1282 2199 5964
refl 5936
law 5966
subst 5938 921 1282 5965 5967
+ 1 5927
= 5928 5969
= 5926 1
* 125 426
* 1265 5915
= 5973 1810
= 5915 1
+ 116 122
+ 125 3698
= 5977 2239
refl 5976
law 5979
subst 5978 122 0 3788 5980
= 5915 3792
refl 426
law 5983
subst 5982 425 116 2298 5984
subst 5975 5976 5657 5981 5985
subst 5975 5657 116 5659 5986
refl 5972
law 5988
subst 5974 426 116 5987 5989
* 1 5915
= 5926 5991
refl 920
law 5993
subst 5992 731 125 5692 5994
subst 5971 5972 1704 5990 5995
subst 5971 1704 1294 1816 5996
refl 922
law 5998
subst 5970 920 1294 5997 5999
subst 5935 5936 3544 5968 6000
subst 5935 3544 3056 3545 6001
refl 5932
law 6003
subst 5934 922 3056 6002 6004
+ 1 5928
= 5929 6006
= 5925 1
+ 1313 4229
+ 1321 4234
= 6010 1
+ 1285 3057
+ 1289 6012
spec 1355 3057 1367
+ 1289 4229
+ 1289 6015
+ 1320 4234
+ 1320 6017
= 6018 1353
spec 1355 1292 1367
refl 6016
law 6021
subst 6019 6015 6012 6020 6022
spec 1400 4229 1406
subst 6011 6016 6013 6023 6024
subst 6011 6013 3059 6014 6025
+ 1313 918
+ 1321 3687
= 6028 1398
refl 6027
law 6030
subst 6029 918 4229 4338 6031
= 5925 4342
= 5924 1
+ 1289 628
+ 1320 5923
= 6036 1353
= 5923 1
* 1286 618
* 1317 5911
= 6040 1726
= 5911 1
+ 0 217
+ 0 3668
= 6044 2
refl 6043
law 6046
subst 6045 217 2646 4124 6047
= 5911 4128
refl 618
law 6050
subst 6049 404 0 2873 6051
subst 6042 6043 2813 6048 6052
subst 6042 2813 2646 2814 6053
refl 6039
law 6055
subst 6041 618 2646 6054 6056
* 1 5911
= 5923 6058
= 5909 1
+ 1286 212
+ 1317 3671
= 6062 2890
refl 6061
law 6064
subst 6063 212 0 4082 6065
= 5909 4086
refl 620
law 6068
subst 6067 407 1286 2932 6069
subst 6060 6061 2885 6066 6070
subst 6060 2885 1286 2887 6071
refl 628
law 6073
subst 6059 620 1286 6072 6074
subst 6038 6039 2647 6057 6075
subst 6038 2647 1289 2808 6076
refl 6035
law 6078
subst 6037 628 1289 6077 6079
+ 1 5923
= 5924 6081
= 5922 1
* 2646 620
* 2403 5909
= 6085 2961
refl 6084
law 6087
subst 6086 620 1286 6072 6088
* 1 5909
= 5922 6090
refl 629
law 6092
subst 6091 618 2646 6054 6093
subst 6083 6084 2949 6089 6094
subst 6083 2949 1289 2966 6095
refl 915
law 6097
subst 6082 629 1289 6096 6098
subst 6034 6035 1313 6080 6099
refl 919
law 6101
subst 6033 915 1313 6100 6102
subst 6008 6027 6009 6032 6103
subst 6008 6009 3059 6026 6104
refl 923
law 6106
subst 6007 919 3059 6105 6107
subst 5931 5932 5529 6005 6108
subst 5931 5529 1299 5599 6109
subst 5930 923 1299 6110 6107
+ 4228 913
+ 4233 5919
= 6113 4285
= 5919 1
+ 1292 912
+ 1329 5918
= 6117 1662
= 5918 1
* 125 429
* 1265 5917
= 6121 1810
refl 6120
law 6123
subst 6122 429 1639 5955 6124
= 5918 5959
refl 912
law 6127
subst 6126 731 125 5692 6128
subst 6119 6120 1703 6125 6129
subst 6119 1703 1285 1972 6130
refl 6116
law 6132
subst 6118 912 1285 6131 6133
+ 1 5918
= 5919 6135
= 5916 1
* 1637 426
* 1643 5915
= 6139 2027
refl 6138
law 6141
subst 6140 426 116 5987 6142
= 5916 5991
refl 911
law 6145
subst 6144 729 1637 5641 6146
subst 6137 6138 1999 6143 6147
subst 6137 1999 1292 2032 6148
refl 913
law 6150
subst 6136 911 1292 6149 6151
subst 6115 6116 4295 6134 6152
subst 6115 4295 4229 4299 6153
refl 6112
law 6155
subst 6114 913 4229 6154 6156
+ 1 5919
= 5920 6158
= 5914 1
+ 3056 1313
+ 3061 1321
= 6162 1
+ 1294 1313
+ 1282 6164
+ 1331 1321
+ 1324 6166
= 6167 1349
= 6166 1
+ 1294 1289
+ 1289 6170
+ 1331 1320
+ 1320 6172
= 6173 1353
spec 3092 1289 3093
refl 6171
law 6176
subst 6174 6170 4226 6175 6177
spec 3100 1289 3109
subst 6169 6171 4227 6178 6179
refl 6165
law 6181
subst 6168 6164 4227 6180 6182
spec 3131 1313 3132
subst 6163 6165 4228 6183 6184
+ 3056 909
+ 3061 3709
= 6187 3129
refl 6186
law 6189
subst 6188 909 1313 4045 6190
= 5914 4049
= 5913 1
+ 1294 619
+ 1331 5912
= 6195 3090
= 5912 1
* 2646 618
* 2403 5911
= 6199 2961
refl 6198
law 6201
subst 6200 618 2646 6054 6202
= 5912 6058
refl 619
law 6205
subst 6204 618 2646 6054 6206
subst 6197 6198 3550 6203 6207
subst 6197 3550 1282 3611 6208
refl 6194
law 6210
subst 6196 619 1282 6209 6211
+ 1 5912
= 5913 6213
= 5910 1
* 1286 620
* 1317 5909
= 6217 1726
refl 6216
law 6219
subst 6218 620 1286 6072 6220
= 5910 6090
refl 621
law 6223
subst 6222 620 1286 6072 6224
subst 6215 6216 1765 6221 6225
subst 6215 1765 1294 3632 6226
refl 904
law 6228
subst 6214 621 1294 6227 6229
subst 6193 6194 3544 6212 6230
subst 6193 3544 3056 3545 6231
refl 910
law 6233
subst 6192 904 3056 6232 6234
subst 6160 6186 6161 6191 6235
subst 6160 6161 4228 6185 6236
refl 914
law 6238
subst 6159 910 4228 6237 6239
subst 5921 6112 4230 6157 6240
subst 5921 4230 1299 4290 6241
subst 5921 1299 923 6111 6242
gen 6243
gen 6244
gen 6245
gen 6246
gen 6247
mp 929 5908 6248
intro 6249
+ 1216 4512
* 6251 6251
+ 1227 4507
* 6253 6253
+ 6252 6254
+ 6255 4544
+ 1253 4533
* 6257 5511
+ 1266 4529
* 6259 5514
+ 6258 6260
+ 6256 6261
= 6262 1
* 6253 6251
* 6251 6253
+ 6264 6265
+ 6266 4526
* 6259 5511
* 6257 5514
+ 6268 6269
+ 6267 6270
= 1 6271
= 6271 1
+ 3059 896
+ 3064 6270
= 6275 3144
= 6270 1
+ 1294 895
+ 1331 6269
= 6279 3090
= 6269 1
= 6269 5627
= 6257 1
+ 0 114
+ 0 4533
= 6285 2
refl 6284
law 6287
subst 6286 114 1637 4670 6288
= 6257 4674
refl 674
law 6291
subst 6290 673 0 1620 6292
subst 6283 6284 2320 6289 6293
subst 6283 2320 1637 2321 6294
refl 895
law 6296
subst 6282 674 1637 6295 6297
subst 6281 5608 1998 5626 6298
subst 6281 1998 1282 2199 6299
refl 6278
law 6301
subst 6280 895 1282 6300 6302
+ 1 6269
= 6270 6304
= 6268 1
= 6268 5675
= 6259 1
+ 125 128
+ 1265 4529
= 6310 2311
refl 6309
law 6312
subst 6311 128 0 4614 6313
= 6259 4618
refl 677
law 6316
subst 6315 676 125 2370 6317
subst 6308 6309 5678 6314 6318
subst 6308 5678 125 5680 6319
refl 894
law 6321
subst 6307 677 125 6320 6322
subst 6306 5653 1704 5674 6323
subst 6306 1704 1294 1816 6324
refl 896
law 6326
subst 6305 894 1294 6325 6327
subst 6277 6278 3544 6303 6328
subst 6277 3544 3056 3545 6329
refl 6274
law 6331
subst 6276 896 3056 6330 6332
+ 1 6270
= 6271 6334
= 6267 1
+ 1313 892
+ 1321 4526
= 6338 1398
refl 6337
law 6340
subst 6339 892 4229 5016 6341
= 6267 5020
= 6266 1
+ 1289 604
+ 1320 6265
= 6346 1353
= 6265 1
* 1286 592
* 1317 6253
= 6350 1726
= 6253 1
+ 0 159
+ 0 4507
= 6354 2
refl 6353
law 6356
subst 6355 159 2646 4887 6357
= 6253 4891
refl 592
law 6360
subst 6359 404 0 2873 6361
subst 6352 6353 2813 6358 6362
subst 6352 2813 2646 2814 6363
refl 6349
law 6365
subst 6351 592 2646 6364 6366
* 1 6253
= 6265 6368
= 6251 1
+ 1286 156
+ 1317 4512
= 6372 2890
refl 6371
law 6374
subst 6373 156 0 4848 6375
= 6251 4852
refl 594
law 6378
subst 6377 407 1286 2932 6379
subst 6370 6371 2885 6376 6380
subst 6370 2885 1286 2887 6381
refl 604
law 6383
subst 6369 594 1286 6382 6384
subst 6348 6349 2647 6367 6385
subst 6348 2647 1289 2808 6386
refl 6345
law 6388
subst 6347 604 1289 6387 6389
+ 1 6265
= 6266 6391
= 6264 1
* 2646 594
* 2403 6251
= 6395 2961
refl 6394
law 6397
subst 6396 594 1286 6382 6398
* 1 6251
= 6264 6400
refl 605
law 6402
subst 6401 592 2646 6364 6403
subst 6393 6394 2949 6399 6404
subst 6393 2949 1289 2966 6405
refl 889
law 6407
subst 6392 605 1289 6406 6408
subst 6344 6345 1313 6390 6409
refl 893
law 6411
subst 6343 889 1313 6410 6412
subst 6336 6337 6009 6342 6413
subst 6336 6009 3059 6026 6414
refl 897
law 6416
subst 6335 893 3059 6415 6417
subst 6273 6274 5529 6333 6418
subst 6273 5529 1299 5599 6419
subst 6272 897 1299 6420 6417
+ 4228 887
+ 4233 6261
= 6423 4285
= 6261 1
+ 1292 886
+ 1329 6260
= 6427 1662
= 6260 1
= 6260 5627
refl 886
law 6431
subst 6430 677 125 6320 6432
subst 6429 5803 1703 5808 6433
subst 6429 1703 1285 1972 6434
refl 6426
law 6436
subst 6428 886 1285 6435 6437
+ 1 6260
= 6261 6439
= 6258 1
= 6258 5675
refl 885
law 6443
subst 6442 674 1637 6295 6444
subst 6441 5821 1999 5826 6445
subst 6441 1999 1292 2032 6446
refl 887
law 6448
subst 6440 885 1292 6447 6449
subst 6425 6426 4295 6438 6450
subst 6425 4295 4229 4299 6451
refl 6422
law 6453
subst 6424 887 4229 6452 6454
+ 1 6261
= 6262 6456
= 6256 1
+ 3056 883
+ 3061 4544
= 6460 3129
refl 6459
law 6462
subst 6461 883 1313 4811 6463
= 6256 4815
= 6255 1
+ 1294 593
+ 1331 6254
= 6468 3090
= 6254 1
* 2646 592
* 2403 6253
= 6472 2961
refl 6471
law 6474
subst 6473 592 2646 6364 6475
= 6254 6368
refl 593
law 6478
subst 6477 592 2646 6364 6479
subst 6470 6471 3550 6476 6480
subst 6470 3550 1282 3611 6481
refl 6467
law 6483
subst 6469 593 1282 6482 6484
+ 1 6254
= 6255 6486
= 6252 1
* 1286 594
* 1317 6251
= 6490 1726
refl 6489
law 6492
subst 6491 594 1286 6382 6493
= 6252 6400
refl 595
law 6496
subst 6495 594 1286 6382 6497
subst 6488 6489 1765 6494 6498
subst 6488 1765 1294 3632 6499
refl 878
law 6501
subst 6487 595 1294 6500 6502
subst 6466 6467 3544 6485 6503
subst 6466 3544 3056 3545 6504
refl 884
law 6506
subst 6465 878 3056 6505 6507
subst 6458 6459 6161 6464 6508
subst 6458 6161 4228 6185 6509
refl 888
law 6511
subst 6457 884 4228 6510 6512
subst 6263 6422 4230 6455 6513
subst 6263 4230 1299 4290 6514
subst 6263 1299 897 6421 6515
gen 6516
gen 6517
gen 6518
gen 6519
gen 6520
mp 903 6250 6521
intro 6522
+ 1216 5083
* 6524 6524
+ 1227 5080
* 6526 6526
+ 6525 6527
+ 6528 5109
* 6257 5915
* 6259 5917
+ 6530 6531
+ 6529 6532
= 6533 1
* 6526 6524
* 6524 6526
+ 6535 6536
+ 6537 5097
* 6259 5915
* 6257 5917
+ 6539 6540
+ 6538 6541
= 1 6542
= 6542 1
+ 3059 870
+ 3064 6541
= 6546 3144
= 6541 1
+ 1294 869
+ 1331 6540
= 6550 3090
= 6540 1
= 6540 5959
refl 869
law 6554
subst 6553 674 1637 6295 6555
subst 6552 5940 1998 5958 6556
subst 6552 1998 1282 2199 6557
refl 6549
law 6559
subst 6551 869 1282 6558 6560
+ 1 6540
= 6541 6562
= 6539 1
= 6539 5991
refl 868
law 6566
subst 6565 677 125 6320 6567
subst 6564 5972 1704 5990 6568
subst 6564 1704 1294 1816 6569
refl 870
law 6571
subst 6563 868 1294 6570 6572
subst 6548 6549 3544 6561 6573
subst 6548 3544 3056 3545 6574
refl 6545
law 6576
subst 6547 870 3056 6575 6577
+ 1 6541
= 6542 6579
= 6538 1
+ 0 866
+ 0 5097
= 6583 2
refl 6582
law 6585
subst 6584 866 3059 5440 6586
= 6538 5444
= 6537 1
+ 0 578
+ 0 6536
= 6591 2
= 6536 1
* 4056 566
* 4061 6526
= 6595 4063
= 6526 1
+ 0 88
+ 0 5080
= 6599 2
refl 6598
law 6601
subst 6600 88 0 5315 6602
= 6526 5319
refl 566
law 6605
subst 6604 404 0 2873 6606
subst 6597 6598 1428 6603 6607
subst 6597 1428 0 1430 6608
refl 6594
law 6610
subst 6596 566 0 6609 6611
* 1 6526
= 6536 6613
= 6524 1
+ 1286 80
+ 1317 5083
= 6617 2890
refl 6616
law 6619
subst 6618 80 2646 5289 6620
= 6524 5293
refl 568
law 6623
subst 6622 407 1286 2932 6624
subst 6615 6616 4099 6621 6625
subst 6615 4099 4056 4103 6626
refl 578
law 6628
subst 6614 568 4056 6627 6629
subst 6593 6594 4057 6612 6630
subst 6593 4057 0 4059 6631
refl 6590
law 6633
subst 6592 578 0 6632 6634
+ 1 6536
= 6537 6636
= 6535 1
* 0 568
* 0 6524
= 6640 36
refl 6639
law 6642
subst 6641 568 4056 6627 6643
* 1 6524
= 6535 6645
refl 579
law 6647
subst 6646 566 0 6609 6648
subst 6638 6639 4146 6644 6649
subst 6638 4146 0 4147 6650
refl 863
law 6652
subst 6637 579 0 6651 6653
subst 6589 6590 1428 6635 6654
subst 6589 1428 0 1430 6655
refl 867
law 6657
subst 6588 863 0 6656 6658
subst 6581 6582 5406 6587 6659
subst 6581 5406 3059 5407 6660
refl 871
law 6662
subst 6580 867 3059 6661 6663
subst 6544 6545 5529 6578 6664
subst 6544 5529 1299 5599 6665
subst 6543 871 1299 6666 6663
+ 4228 861
+ 4233 6532
= 6669 4285
= 6532 1
+ 1292 860
+ 1329 6531
= 6673 1662
= 6531 1
= 6531 5959
refl 860
law 6677
subst 6676 677 125 6320 6678
subst 6675 6120 1703 6125 6679
subst 6675 1703 1285 1972 6680
refl 6672
law 6682
subst 6674 860 1285 6681 6683
+ 1 6531
= 6532 6685
= 6530 1
= 6530 5991
refl 859
law 6689
subst 6688 674 1637 6295 6690
subst 6687 6138 1999 6143 6691
subst 6687 1999 1292 2032 6692
refl 861
law 6694
subst 6686 859 1292 6693 6695
subst 6671 6672 4295 6684 6696
subst 6671 4295 4229 4299 6697
refl 6668
law 6699
subst 6670 861 4229 6698 6700
+ 1 6532
= 6533 6702
= 6529 1
+ 4228 857
+ 4233 5109
= 6706 4285
refl 6705
law 6708
subst 6707 857 0 5259 6709
= 6529 5263
= 6528 1
+ 4228 567
+ 4233 6527
= 6714 4285
= 6527 1
* 0 566
* 0 6526
= 6718 36
refl 6717
law 6720
subst 6719 566 0 6609 6721
= 6527 6613
refl 567
law 6724
subst 6723 566 0 6609 6725
subst 6716 6717 72 6722 6726
subst 6716 72 0 1423 6727
refl 6713
law 6729
subst 6715 567 0 6728 6730
+ 1 6527
= 6528 6732
= 6525 1
* 4056 568
* 4061 6524
= 6736 4063
refl 6735
law 6738
subst 6737 568 4056 6627 6739
= 6525 6645
refl 569
law 6742
subst 6741 568 4056 6627 6743
subst 6734 6735 4370 6740 6744
subst 6734 4370 4228 4467 6745
refl 852
law 6747
subst 6733 569 4228 6746 6748
subst 6712 6713 4345 6731 6749
subst 6712 4345 4228 4347 6750
refl 858
law 6752
subst 6711 852 4228 6751 6753
subst 6704 6705 4345 6710 6754
subst 6704 4345 4228 4347 6755
refl 862
law 6757
subst 6703 858 4228 6756 6758
subst 6534 6668 4230 6701 6759
subst 6534 4230 1299 4290 6760
subst 6534 1299 871 6667 6761
gen 6762
gen 6763
gen 6764
gen 6765
gen 6766
mp 877 6523 6767
intro 6768
+ 111 1226
+ 6770 1223
* 6771 6771
+ 1215 72
+ 6773 1230
* 6774 6774
+ 6772 6775
+ 111 77
+ 1235 6777
* 70 6778
+ 1236 72
+ 1240 6780
* 0 6781
+ 6779 6782
* 6783 6778
* 0 6778
* 70 6781
+ 6785 6786
* 6787 6781
+ 6784 6788
+ 6776 6789
+ 126 1262
* 1256 6791
+ 112 1272
* 1269 6793
+ 6792 6794
+ 6790 6795
= 6796 1
* 6774 6771
* 6771 6774
+ 6798 6799
* 6787 6778
* 6783 6781
+ 6801 6802
+ 6800 6803
* 1269 6791
* 1256 6793
+ 6805 6806
+ 6804 6807
= 1 6808
= 6808 1
+ 1313 844
+ 1321 6807
= 6812 1398
= 6807 1
+ 1315 843
+ 1334 6806
= 6816 1419
= 6806 1
* 0 336
* 0 6793
= 6820 36
= 6793 1
= 6793 1506
= 112 1
= 3961 2
refl 3768
law 6826
subst 6825 130 0 1519 6827
+ 1 84
= 112 6829
refl 131
law 6831
subst 6830 83 0 1512 6832
subst 6824 3768 1428 6828 6833
subst 6824 1428 0 1430 6834
refl 336
law 6836
subst 6823 131 0 6835 6837
subst 6822 1431 1428 1505 6838
subst 6822 1428 0 1430 6839
refl 6819
law 6841
subst 6821 336 0 6840 6842
* 1 6793
= 6806 6844
refl 843
law 6846
subst 6845 816 0 1625 6847
subst 6818 6819 72 6843 6848
subst 6818 72 0 1423 6849
refl 6815
law 6851
subst 6817 843 0 6850 6852
+ 1 6806
= 6807 6854
= 6805 1
* 1638 334
* 1644 6791
= 6858 2221
= 6791 1
= 6791 2289
= 126 1
= 126 2239
refl 117
law 6864
subst 6863 72 0 1423 6865
subst 6862 5657 116 5659 6866
refl 334
law 6868
subst 6861 117 116 6867 6869
subst 6860 2244 2238 2288 6870
subst 6860 2238 1640 2243 6871
refl 6857
law 6873
subst 6859 334 1640 6872 6874
* 1 6791
= 6805 6876
refl 842
law 6878
subst 6877 818 1638 2375 6879
subst 6856 6857 1641 6875 6880
subst 6856 1641 1315 2233 6881
refl 844
law 6883
subst 6855 842 1315 6882 6884
subst 6814 6815 1414 6853 6885
subst 6814 1414 1315 1416 6886
refl 6811
law 6888
subst 6813 844 1315 6887 6889
+ 1 6807
= 6808 6891
= 6804 1
+ 0 755
+ 0 6803
= 6895 2
= 6803 1
+ 1289 754
+ 1320 6802
= 6899 1353
= 6802 1
* 1823 164
* 1827 6781
= 6903 3420
= 6781 1
+ 0 95
+ 0 6780
= 6907 2
= 6780 1
+ 94 0
add0 94
law 6911
+ 1236 1
= 6780 6913
refl 95
law 6915
subst 6914 72 0 1423 6916
subst 6909 6910 94 6912 6917
refl 6906
law 6919
subst 6908 95 94 6918 6920
+ 1 6780
= 6781 6922
refl 164
law 6924
subst 6923 163 0 2437 6925
subst 6905 6906 2543 6921 6926
subst 6905 2543 94 2544 6927
refl 6902
law 6929
subst 6904 164 94 6928 6930
* 1 6781
= 6802 6932
= 6783 1
+ 1823 165
+ 1827 6782
= 6936 2482
= 6782 1
= 6782 36
refl 165
law 6940
subst 6939 164 94 6928 6941
subst 6938 4025 0 4026 6942
refl 6935
law 6944
subst 6937 165 0 6943 6945
+ 1 6782
= 6783 6947
= 6779 1
= 6779 1479
= 6778 1
+ 1796 100
+ 1877 6777
= 6953 2525
= 6777 1
+ 0 99
= 3767 2
refl 6956
law 6958
subst 6957 99 0 2420 6959
+ 1 77
= 6777 6961
refl 100
law 6963
subst 6962 83 0 1512 6964
subst 6955 6956 1428 6960 6965
subst 6955 1428 0 1430 6966
refl 6952
law 6968
subst 6954 100 0 6967 6969
+ 1 6777
= 6778 6971
refl 167
law 6973
subst 6972 166 1796 2571 6974
subst 6951 6952 3896 6970 6975
subst 6951 3896 1796 3898 6976
refl 168
law 6978
subst 6950 167 1796 6977 6979
subst 6949 2473 1823 2520 6980
refl 753
law 6982
subst 6948 168 1823 6981 6983
subst 6934 6935 4721 6946 6984
subst 6934 4721 1823 4723 6985
refl 754
law 6987
subst 6933 753 1823 6986 6988
subst 6901 6902 3353 6931 6989
subst 6901 3353 1289 3425 6990
refl 6898
law 6992
subst 6900 754 1289 6991 6993
+ 1 6802
= 6803 6995
= 6801 1
* 2403 167
* 1287 6778
= 6999 3243
refl 6998
law 7001
subst 7000 167 1796 6977 7002
* 1 6778
= 6801 7004
= 6787 1
+ 0 171
+ 0 6786
= 7008 2
= 6786 1
= 6786 1479
refl 171
law 7012
subst 7011 164 94 6928 7013
subst 7010 2474 2403 2501 7014
refl 7007
law 7016
subst 7009 171 2403 7015 7017
+ 1 6786
= 6787 7019
= 6785 1
= 6785 36
refl 172
law 7023
subst 7022 167 1796 6977 7024
subst 7021 3938 0 3939 7025
refl 751
law 7027
subst 7020 172 0 7026 7028
subst 7006 7007 4776 7018 7029
subst 7006 4776 2403 4777 7030
refl 752
law 7032
subst 7005 751 2403 7031 7033
subst 6997 6998 3189 7003 7034
subst 6997 3189 1289 3328 7035
refl 755
law 7037
subst 6996 752 1289 7036 7038
subst 6897 6898 1313 6994 7039
refl 6894
law 7041
subst 6896 755 1313 7040 7042
+ 1 6803
= 6804 7044
= 6800 1
+ 0 283
+ 0 6799
= 7048 2
= 6799 1
* 0 261
* 0 6774
= 7052 36
= 6774 1
= 6774 2865
= 6773 1
+ 1286 72
+ 1317 72
= 7058 2890
refl 7057
law 7060
subst 7059 72 0 1423 7061
= 6773 3748
refl 73
law 7064
subst 7063 71 1286 1743 7065
subst 7056 7057 2885 7062 7066
subst 7056 2885 1286 2887 7067
refl 261
law 7069
subst 7055 73 1286 7068 7070
subst 7054 5743 4099 5748 7071
subst 7054 4099 4056 4103 7072
refl 7051
law 7074
subst 7053 261 4056 7073 7075
* 1 6774
= 6799 7077
= 6771 1
= 6771 2915
= 6770 1
= 6770 3967
refl 85
law 7083
subst 7082 83 0 1512 7084
subst 7081 3961 1428 3966 7085
subst 7081 1428 0 1430 7086
refl 264
law 7088
subst 7080 85 0 7087 7089
subst 7079 5725 1428 5730 7090
subst 7079 1428 0 1430 7091
refl 283
law 7093
subst 7078 264 0 7092 7094
subst 7050 7051 4146 7076 7095
subst 7050 4146 0 4147 7096
refl 7047
law 7098
subst 7049 283 0 7097 7099
+ 1 6799
= 6800 7101
= 6798 1
* 4056 264
* 4061 6771
= 7105 4063
refl 7104
law 7107
subst 7106 264 0 7092 7108
* 1 6771
= 6798 7110
refl 284
law 7112
subst 7111 261 4056 7073 7113
subst 7103 7104 4057 7109 7114
subst 7103 4057 0 4059 7115
refl 840
law 7117
subst 7102 284 0 7116 7118
subst 7046 7047 1428 7100 7119
subst 7046 1428 0 1430 7120
refl 841
law 7122
subst 7045 840 0 7121 7123
subst 6893 6894 3882 7043 7124
subst 6893 3882 1313 3883 7125
refl 845
law 7127
subst 6892 841 1313 7126 7128
subst 6810 6811 1316 6890 7129
subst 6810 1316 1299 1409 7130
subst 6809 845 1299 7131 7128
+ 1299 838
+ 3001 6795
= 7134 3003
= 6795 1
+ 0 837
+ 0 6794
= 7138 2
= 6794 1
* 1638 336
* 1644 6793
= 7142 2221
refl 7141
law 7144
subst 7143 336 0 6840 7145
= 6794 6844
refl 837
law 7148
subst 7147 818 1638 2375 7149
subst 7140 7141 3010 7146 7150
subst 7140 3010 0 3012 7151
refl 7137
law 7153
subst 7139 837 0 7152 7154
+ 1 6794
= 6795 7156
= 6792 1
* 0 334
* 0 6791
= 7160 36
refl 7159
law 7162
subst 7161 334 1640 6872 7163
= 6792 6876
refl 836
law 7166
subst 7165 816 0 1625 7167
subst 7158 7159 3031 7164 7168
subst 7158 3031 0 3032 7169
refl 838
law 7171
subst 7157 836 0 7170 7172
subst 7136 7137 1428 7155 7173
subst 7136 1428 0 1430 7174
refl 7133
law 7176
subst 7135 838 0 7175 7177
+ 1 6795
= 6796 7179
= 6790 1
+ 4228 764
+ 4233 6789
= 7183 4285
= 6789 1
+ 1285 763
+ 1327 6788
= 7187 1351
= 6788 1
* 2403 164
* 1287 6781
= 7191 3243
refl 7190
law 7193
subst 7192 164 94 6928 7194
= 6788 6932
refl 763
law 7197
subst 7196 751 2403 7031 7198
subst 7189 7190 3190 7195 7199
subst 7189 3190 1292 3248 7200
refl 7186
law 7202
subst 7188 763 1292 7201 7203
+ 1 6788
= 6789 7205
= 6784 1
* 1823 167
* 1827 6778
= 7209 3420
refl 7208
law 7211
subst 7210 167 1796 6977 7212
= 6784 7004
refl 762
law 7215
subst 7214 753 1823 6986 7216
subst 7207 7208 3352 7213 7217
subst 7207 3352 1285 3485 7218
refl 764
law 7220
subst 7206 762 1285 7219 7221
subst 7185 7186 4229 7204 7222
refl 7182
law 7224
subst 7184 764 4229 7223 7225
+ 1 6789
= 6790 7227
= 6776 1
+ 0 4228
spec 3 4228 1119
+ 0 262
+ 0 6775
= 7233 2
= 6775 1
* 4056 261
* 4061 6774
= 7237 4063
refl 7236
law 7239
subst 7238 261 4056 7073 7240
= 6775 7077
refl 262
law 7243
subst 7242 261 4056 7073 7244
subst 7235 7236 4370 7241 7245
subst 7235 4370 4228 4467 7246
refl 7232
law 7248
subst 7234 262 4228 7247 7249
+ 1 6775
= 6776 7251
= 6772 1
* 0 264
* 0 6771
= 7255 36
refl 7254
law 7257
subst 7256 264 0 7092 7258
= 6772 7110
refl 265
law 7261
subst 7260 264 0 7092 7262
subst 7253 7254 72 7259 7263
subst 7253 72 0 1423 7264
refl 834
law 7266
subst 7252 265 0 7265 7267
subst 7229 7232 7230 7250 7268
subst 7229 7230 4228 7231 7269
refl 835
law 7271
subst 7228 834 4228 7270 7272
subst 7181 7182 4230 7226 7273
subst 7181 4230 1299 4290 7274
refl 839
law 7276
subst 7180 835 1299 7275 7277
subst 6797 7133 2995 7178 7278
subst 6797 2995 1299 2997 7279
subst 6797 1299 845 7132 7280
gen 7281
gen 7282
gen 7283
gen 7284
gen 7285
mp 851 6769 7286
intro 7287
+ 6770 3668
* 7289 7289
+ 6773 3671
* 7291 7291
+ 7290 7292
+ 3675 6777
* 70 7294
+ 3678 6780
* 0 7296
+ 7295 7297
* 7298 7294
* 0 7294
* 70 7296
+ 7300 7301
* 7302 7296
+ 7299 7303
+ 7293 7304
+ 126 3693
* 1256 7306
+ 112 3698
* 1269 7308
+ 7307 7309
+ 7305 7310
= 7311 1
* 7291 7289
* 7289 7291
+ 7313 7314
* 7302 7294
* 7298 7296
+ 7316 7317
+ 7315 7318
* 1269 7306
* 1256 7308
+ 7320 7321
+ 7319 7322
= 1 7323
= 7323 1
+ 1313 826
+ 1321 7322
= 7327 1398
= 7322 1
+ 1315 825
+ 1334 7321
= 7331 1419
= 7321 1
* 0 310
* 0 7308
= 7335 36
= 7308 1
= 7308 3792
refl 310
law 7339
subst 7338 131 0 6835 7340
subst 7337 3729 1428 3791 7341
subst 7337 1428 0 1430 7342
refl 7334
law 7344
subst 7336 310 0 7343 7345
* 1 7308
= 7321 7347
refl 825
law 7349
subst 7348 816 0 1625 7350
subst 7333 7334 72 7346 7351
subst 7333 72 0 1423 7352
refl 7330
law 7354
subst 7332 825 0 7353 7355
+ 1 7321
= 7322 7357
= 7320 1
* 1638 307
* 1644 7306
= 7361 2221
= 7306 1
= 7306 3854
refl 307
law 7365
subst 7364 117 116 6867 7366
subst 7363 3819 2238 3853 7367
subst 7363 2238 1640 2243 7368
refl 7360
law 7370
subst 7362 307 1640 7369 7371
* 1 7306
= 7320 7373
refl 824
law 7375
subst 7374 818 1638 2375 7376
subst 7359 7360 1641 7372 7377
subst 7359 1641 1315 2233 7378
refl 826
law 7380
subst 7358 824 1315 7379 7381
subst 7329 7330 1414 7356 7382
subst 7329 1414 1315 1416 7383
refl 7326
law 7385
subst 7328 826 1315 7384 7386
+ 1 7322
= 7323 7388
= 7319 1
+ 1313 727
+ 1321 7318
= 7392 1398
= 7318 1
+ 0 726
+ 0 7317
= 7396 2
= 7317 1
= 7297 36
= 7296 1
+ 1796 95
+ 1877 6780
= 7402 2525
refl 7401
law 7404
subst 7403 95 94 6918 7405
= 7296 6922
refl 96
law 7408
subst 7407 93 1796 3918 7409
subst 7400 7401 2468 7406 7410
refl 97
law 7412
subst 7399 96 2468 7411 7413
* 1 7296
= 7317 7415
= 7298 1
+ 0 97
+ 0 7297
= 7419 2
= 7297 1
subst 7421 2596 0 2597 7414
refl 7418
law 7423
subst 7420 97 0 7422 7424
+ 1 7297
= 7298 7426
= 7295 1
= 7295 1479
= 7294 1
+ 0 100
+ 0 6777
= 7432 2
refl 7431
law 7434
subst 7433 100 0 6967 7435
= 7294 6971
refl 101
law 7438
subst 7437 98 0 3973 7439
subst 7430 7431 1428 7436 7440
subst 7430 1428 0 1430 7441
refl 102
law 7443
subst 7429 101 0 7442 7444
subst 7428 77 0 1451 7445
refl 725
law 7447
subst 7427 102 0 7446 7448
subst 7417 7418 1428 7425 7449
subst 7417 1428 0 1430 7450
refl 726
law 7452
subst 7416 725 0 7451 7453
subst 7398 97 2596 7414 7454
subst 7398 2596 0 2597 7455
refl 7395
law 7457
subst 7397 726 0 7456 7458
+ 1 7317
= 7318 7460
= 7316 1
* 2404 101
* 2409 7294
= 7464 2411
refl 7463
law 7466
subst 7465 101 0 7442 7467
* 1 7294
= 7316 7469
= 7302 1
+ 0 105
+ 0 7301
= 7473 2
= 7301 1
= 7301 1479
refl 105
law 7477
subst 7476 96 2468 7411 7478
subst 7475 2469 2404 2536 7479
refl 7472
law 7481
subst 7474 105 2404 7480 7482
+ 1 7301
= 7302 7484
= 7300 1
= 7300 36
refl 106
law 7488
subst 7487 101 0 7442 7489
subst 7486 72 0 1423 7490
refl 723
law 7492
subst 7485 106 0 7491 7493
subst 7471 7472 5223 7483 7494
subst 7471 5223 2404 5224 7495
refl 724
law 7497
subst 7470 723 2404 7496 7498
subst 7462 7463 2405 7468 7499
subst 7462 2405 0 2407 7500
refl 727
law 7502
subst 7461 724 0 7501 7503
subst 7394 7395 1428 7459 7504
subst 7394 1428 0 1430 7505
refl 7391
law 7507
subst 7393 727 0 7506 7508
+ 1 7318
= 7319 7510
= 7315 1
+ 1289 243
+ 1320 7314
= 7514 1353
= 7314 1
* 2646 213
* 2403 7291
= 7518 2961
= 7291 1
= 7291 4086
refl 213
law 7522
subst 7521 73 1286 7068 7523
subst 7520 6061 2885 6066 7524
subst 7520 2885 1286 2887 7525
refl 7517
law 7527
subst 7519 213 1286 7526 7528
* 1 7291
= 7314 7530
= 7289 1
= 7289 4128
refl 218
law 7534
subst 7533 85 0 7087 7535
subst 7532 6043 2813 6048 7536
subst 7532 2813 2646 2814 7537
refl 243
law 7539
subst 7531 218 2646 7538 7540
subst 7516 7517 2949 7529 7541
subst 7516 2949 1289 2966 7542
refl 7513
law 7544
subst 7515 243 1289 7543 7545
+ 1 7314
= 7315 7547
= 7313 1
* 1286 218
* 1317 7289
= 7551 1726
refl 7550
law 7553
subst 7552 218 2646 7538 7554
* 1 7289
= 7313 7556
refl 244
law 7558
subst 7557 213 1286 7526 7559
subst 7549 7550 2647 7555 7560
subst 7549 2647 1289 2808 7561
refl 822
law 7563
subst 7548 244 1289 7562 7564
subst 7512 7513 1313 7546 7565
refl 823
law 7567
subst 7511 822 1313 7566 7568
subst 7390 7391 2392 7509 7569
subst 7390 2392 1313 2394 7570
refl 827
law 7572
subst 7389 823 1313 7571 7573
subst 7325 7326 1316 7387 7574
subst 7325 1316 1299 1409 7575
subst 7324 827 1299 7576 7573
+ 1299 820
+ 3001 7310
= 7579 3003
= 7310 1
+ 0 819
+ 0 7309
= 7583 2
= 7309 1
* 1638 310
* 1644 7308
= 7587 2221
refl 7586
law 7589
subst 7588 310 0 7343 7590
= 7309 7347
refl 819
law 7593
subst 7592 818 1638 2375 7594
subst 7585 7586 3010 7591 7595
subst 7585 3010 0 3012 7596
refl 7582
law 7598
subst 7584 819 0 7597 7599
+ 1 7309
= 7310 7601
= 7307 1
* 0 307
* 0 7306
= 7605 36
refl 7604
law 7607
subst 7606 307 1640 7369 7608
= 7307 7373
refl 817
law 7611
subst 7610 816 0 1625 7612
subst 7603 7604 3031 7609 7613
subst 7603 3031 0 3032 7614
refl 820
law 7616
subst 7602 817 0 7615 7617
subst 7581 7582 1428 7600 7618
subst 7581 1428 0 1430 7619
refl 7578
law 7621
subst 7580 820 0 7620 7622
+ 1 7310
= 7311 7624
= 7305 1
+ 3056 738
+ 3061 7304
= 7628 3129
= 7304 1
+ 0 737
+ 0 7303
= 7632 2
= 7303 1
* 2404 96
* 2409 7296
= 7636 2411
refl 7635
law 7638
subst 7637 96 2468 7411 7639
= 7303 7415
refl 737
law 7642
subst 7641 723 2404 7496 7643
subst 7634 7635 3159 7640 7644
subst 7634 3159 3059 3520 7645
refl 7631
law 7647
subst 7633 737 3059 7646 7648
+ 1 7303
= 7304 7650
= 7299 1
= 7299 7469
refl 736
law 7654
subst 7653 725 0 7451 7655
subst 7652 106 72 7490 7656
subst 7652 72 0 1423 7657
refl 738
law 7659
subst 7651 736 0 7658 7660
subst 7630 7631 5406 7649 7661
subst 7630 5406 3059 5407 7662
refl 7627
law 7664
subst 7629 738 3059 7663 7665
+ 1 7304
= 7305 7667
= 7293 1
+ 1282 214
+ 1324 7292
= 7671 1349
= 7292 1
* 1286 213
* 1317 7291
= 7675 1726
refl 7674
law 7677
subst 7676 213 1286 7526 7678
= 7292 7530
refl 214
law 7681
subst 7680 213 1286 7526 7682
subst 7673 7674 1765 7679 7683
subst 7673 1765 1294 3632 7684
refl 7670
law 7686
subst 7672 214 1294 7685 7687
+ 1 7292
= 7293 7689
= 7290 1
* 2646 218
* 2403 7289
= 7693 2961
refl 7692
law 7695
subst 7694 218 2646 7538 7696
= 7290 7556
refl 219
law 7699
subst 7698 218 2646 7538 7700
subst 7691 7692 3550 7697 7701
subst 7691 3550 1282 3611 7702
refl 814
law 7704
subst 7690 219 1282 7703 7705
subst 7669 7670 3056 7688 7706
refl 815
law 7708
subst 7668 814 3056 7707 7709
subst 7626 7627 3060 7666 7710
subst 7626 3060 1299 3134 7711
refl 821
law 7713
subst 7625 815 1299 7712 7714
subst 7312 7578 2995 7623 7715
subst 7312 2995 1299 2997 7716
subst 7312 1299 827 7577 7717
gen 7718
gen 7719
gen 7720
gen 7721
gen 7722
mp 833 7288 7723
intro 7724
+ 6770 4507
* 7726 7726
+ 6773 4512
* 7728 7728
+ 7727 7729
+ 1235 6780
* 70 7731
+ 1240 6777
* 0 7733
+ 7732 7734
* 7735 7731
* 0 7731
* 70 7733
+ 7737 7738
* 7739 7733
+ 7736 7740
+ 7730 7741
* 4530 6791
* 4534 6793
+ 7743 7744
+ 7742 7745
= 7746 1
* 7728 7726
* 7726 7728
+ 7748 7749
* 7739 7731
* 7735 7733
+ 7751 7752
+ 7750 7753
* 4534 6791
* 4530 6793
+ 7755 7756
+ 7754 7757
= 1 7758
= 7758 1
+ 1313 806
+ 1321 7757
= 7762 1398
= 7757 1
+ 1315 805
+ 1334 7756
= 7766 1419
= 7756 1
= 7756 6844
refl 805
law 7770
subst 7769 778 0 4624 7771
subst 7768 6819 72 6843 7772
subst 7768 72 0 1423 7773
refl 7765
law 7775
subst 7767 805 0 7774 7776
+ 1 7756
= 7757 7778
= 7755 1
= 7755 6876
refl 804
law 7782
subst 7781 780 1638 4680 7783
subst 7780 6857 1641 6875 7784
subst 7780 1641 1315 2233 7785
refl 806
law 7787
subst 7779 804 1315 7786 7788
subst 7764 7765 1414 7777 7789
subst 7764 1414 1315 1416 7790
refl 7761
law 7792
subst 7763 806 1315 7791 7793
+ 1 7757
= 7758 7795
= 7754 1
+ 1313 701
+ 1321 7753
= 7799 1398
= 7753 1
+ 0 700
+ 0 7752
= 7803 2
= 7752 1
* 2404 267
* 2409 7733
= 7807 2411
= 7733 1
= 7733 6971
refl 267
law 7811
subst 7810 163 0 2437 7812
subst 7809 7431 1428 7436 7813
subst 7809 1428 0 1430 7814
refl 7806
law 7816
subst 7808 267 0 7815 7817
* 1 7733
= 7752 7819
= 7735 1
+ 2404 268
+ 2409 7734
= 7823 2454
= 7734 1
= 7734 36
refl 268
law 7827
subst 7826 267 0 7815 7828
subst 7825 72 0 1423 7829
refl 7822
law 7831
subst 7824 268 0 7830 7832
+ 1 7734
= 7735 7834
= 7732 1
= 7732 1479
= 7731 1
= 7731 6922
refl 269
law 7840
subst 7839 166 1796 2571 7841
subst 7838 7401 2468 7406 7842
refl 270
law 7844
subst 7837 269 2468 7843 7845
subst 7836 2469 2404 2536 7846
refl 699
law 7848
subst 7835 270 2404 7847 7849
subst 7821 7822 2449 7833 7850
subst 7821 2449 2404 2451 7851
refl 700
law 7853
subst 7820 699 2404 7852 7854
subst 7805 7806 2405 7818 7855
subst 7805 2405 0 2407 7856
refl 7802
law 7858
subst 7804 700 0 7857 7859
+ 1 7752
= 7753 7861
= 7751 1
= 7737 36
refl 274
law 7865
subst 7864 269 2468 7843 7866
* 1 7731
= 7751 7868
= 7739 1
+ 0 273
+ 0 7738
= 7872 2
= 7738 1
= 7738 1479
refl 273
law 7876
subst 7875 267 0 7815 7877
subst 7874 77 0 1451 7878
refl 7871
law 7880
subst 7873 273 0 7879 7881
+ 1 7738
= 7739 7883
= 7737 1
subst 7885 2596 0 2597 7867
refl 697
law 7887
subst 7884 274 0 7886 7888
subst 7870 7871 1428 7882 7889
subst 7870 1428 0 1430 7890
refl 698
law 7892
subst 7869 697 0 7891 7893
subst 7863 274 2596 7867 7894
subst 7863 2596 0 2597 7895
refl 701
law 7897
subst 7862 698 0 7896 7898
subst 7801 7802 1428 7860 7899
subst 7801 1428 0 1430 7900
refl 7798
law 7902
subst 7800 701 0 7901 7903
+ 1 7753
= 7754 7905
= 7750 1
+ 1289 191
+ 1320 7749
= 7909 1353
= 7749 1
* 2646 157
* 2403 7728
= 7913 2961
= 7728 1
= 7728 4852
refl 157
law 7917
subst 7916 73 1286 7068 7918
subst 7915 6371 2885 6376 7919
subst 7915 2885 1286 2887 7920
refl 7912
law 7922
subst 7914 157 1286 7921 7923
* 1 7728
= 7749 7925
= 7726 1
= 7726 4891
refl 160
law 7929
subst 7928 85 0 7087 7930
subst 7927 6353 2813 6358 7931
subst 7927 2813 2646 2814 7932
refl 191
law 7934
subst 7926 160 2646 7933 7935
subst 7911 7912 2949 7924 7936
subst 7911 2949 1289 2966 7937
refl 7908
law 7939
subst 7910 191 1289 7938 7940
+ 1 7749
= 7750 7942
= 7748 1
* 1286 160
* 1317 7726
= 7946 1726
refl 7945
law 7948
subst 7947 160 2646 7933 7949
* 1 7726
= 7748 7951
refl 192
law 7953
subst 7952 157 1286 7921 7954
subst 7944 7945 2647 7950 7955
subst 7944 2647 1289 2808 7956
refl 802
law 7958
subst 7943 192 1289 7957 7959
subst 7907 7908 1313 7941 7960
refl 803
law 7962
subst 7906 802 1313 7961 7963
subst 7797 7798 2392 7904 7964
subst 7797 2392 1313 2394 7965
refl 807
law 7967
subst 7796 803 1313 7966 7968
subst 7760 7761 1316 7794 7969
subst 7760 1316 1299 1409 7970
subst 7759 807 1299 7971 7968
+ 1299 800
+ 3001 7745
= 7974 3003
= 7745 1
+ 0 799
+ 0 7744
= 7978 2
= 7744 1
= 7744 6844
refl 799
law 7982
subst 7981 780 1638 4680 7983
subst 7980 7141 3010 7146 7984
subst 7980 3010 0 3012 7985
refl 7977
law 7987
subst 7979 799 0 7986 7988
+ 1 7744
= 7745 7990
= 7743 1
= 7743 6876
refl 798
law 7994
subst 7993 778 0 4624 7995
subst 7992 7159 3031 7164 7996
subst 7992 3031 0 3032 7997
refl 800
law 7999
subst 7991 798 0 7998 8000
subst 7976 7977 1428 7989 8001
subst 7976 1428 0 1430 8002
refl 7973
law 8004
subst 7975 800 0 8003 8005
+ 1 7745
= 7746 8007
= 7742 1
+ 3056 710
+ 3061 7741
= 8011 3129
= 7741 1
+ 3059 709
+ 3064 7740
= 8015 3144
= 7740 1
= 7740 7819
refl 709
law 8019
subst 8018 697 0 7891 8020
subst 8017 268 72 7829 8021
subst 8017 72 0 1423 8022
refl 8014
law 8024
subst 8016 709 0 8023 8025
+ 1 7740
= 7741 8027
= 7736 1
* 2404 269
* 2409 7731
= 8031 2411
refl 8030
law 8033
subst 8032 269 2468 7843 8034
= 7736 7868
refl 708
law 8037
subst 8036 699 2404 7852 8038
subst 8029 8030 3159 8035 8039
subst 8029 3159 3059 3520 8040
refl 710
law 8042
subst 8028 708 3059 8041 8043
subst 8013 8014 3139 8026 8044
subst 8013 3139 3059 3141 8045
refl 8010
law 8047
subst 8012 710 3059 8046 8048
+ 1 7741
= 7742 8050
= 7730 1
+ 1282 158
+ 1324 7729
= 8054 1349
= 7729 1
* 1286 157
* 1317 7728
= 8058 1726
refl 8057
law 8060
subst 8059 157 1286 7921 8061
= 7729 7925
refl 158
law 8064
subst 8063 157 1286 7921 8065
subst 8056 8057 1765 8062 8066
subst 8056 1765 1294 3632 8067
refl 8053
law 8069
subst 8055 158 1294 8068 8070
+ 1 7729
= 7730 8072
= 7727 1
* 2646 160
* 2403 7726
= 8076 2961
refl 8075
law 8078
subst 8077 160 2646 7933 8079
= 7727 7951
refl 161
law 8082
subst 8081 160 2646 7933 8083
subst 8074 8075 3550 8080 8084
subst 8074 3550 1282 3611 8085
refl 796
law 8087
subst 8073 161 1282 8086 8088
subst 8052 8053 3056 8071 8089
refl 797
law 8091
subst 8051 796 3056 8090 8092
subst 8009 8010 3060 8049 8093
subst 8009 3060 1299 3134 8094
refl 801
law 8096
subst 8008 797 1299 8095 8097
subst 7747 7973 2995 8006 8098
subst 7747 2995 1299 2997 8099
subst 7747 1299 807 7972 8100
gen 8101
gen 8102
gen 8103
gen 8104
gen 8105
mp 813 7725 8106
intro 8107
+ 6770 5080
* 8109 8109
+ 6773 5083
* 8111 8111
+ 8110 8112
+ 3675 6780
* 70 8114
+ 3678 6777
* 0 8116
+ 8115 8117
* 8118 8114
* 0 8114
* 70 8116
+ 8120 8121
* 8122 8116
+ 8119 8123
+ 8113 8124
* 4530 7306
* 4534 7308
+ 8126 8127
+ 8125 8128
= 8129 1
* 8111 8109
* 8109 8111
+ 8131 8132
* 8122 8114
* 8118 8116
+ 8134 8135
+ 8133 8136
* 4534 7306
* 4530 7308
+ 8138 8139
+ 8137 8140
= 1 8141
= 8141 1
+ 1313 788
+ 1321 8140
= 8145 1398
= 8140 1
+ 1315 787
+ 1334 8139
= 8149 1419
= 8139 1
= 8139 7347
refl 787
law 8153
subst 8152 778 0 4624 8154
subst 8151 7334 72 7346 8155
subst 8151 72 0 1423 8156
refl 8148
law 8158
subst 8150 787 0 8157 8159
+ 1 8139
= 8140 8161
= 8138 1
= 8138 7373
refl 786
law 8165
subst 8164 780 1638 4680 8166
subst 8163 7360 1641 7372 8167
subst 8163 1641 1315 2233 8168
refl 788
law 8170
subst 8162 786 1315 8169 8171
subst 8147 8148 1414 8160 8172
subst 8147 1414 1315 1416 8173
refl 8144
law 8175
subst 8146 788 1315 8174 8176
+ 1 8140
= 8141 8178
= 8137 1
+ 0 671
+ 0 8136
= 8182 2
= 8136 1
+ 1289 670
+ 1320 8135
= 8186 1353
= 8135 1
* 2403 221
* 1287 8116
= 8190 3243
= 8116 1
= 8116 6971
refl 221
law 8194
subst 8193 93 1796 3918 8195
subst 8192 6952 3896 6970 8196
subst 8192 3896 1796 3898 8197
refl 8189
law 8199
subst 8191 221 1796 8198 8200
* 1 8116
= 8135 8202
= 8118 1
+ 2403 222
+ 1287 8117
= 8206 3935
= 8117 1
= 8117 36
refl 222
law 8210
subst 8209 221 1796 8198 8211
subst 8208 3938 0 3939 8212
refl 8205
law 8214
subst 8207 222 0 8213 8215
+ 1 8117
= 8118 8217
= 8115 1
= 8115 1479
= 8114 1
= 8114 6922
refl 223
law 8223
subst 8222 98 0 3973 8224
subst 8221 6906 2543 6921 8225
subst 8221 2543 94 2544 8226
refl 224
law 8228
subst 8220 223 94 8227 8229
subst 8219 2474 2403 2501 8230
refl 669
law 8232
subst 8218 224 2403 8231 8233
subst 8204 8205 3930 8216 8234
subst 8204 3930 2403 3932 8235
refl 670
law 8237
subst 8203 669 2403 8236 8238
subst 8188 8189 3189 8201 8239
subst 8188 3189 1289 3328 8240
refl 8185
law 8242
subst 8187 670 1289 8241 8243
+ 1 8135
= 8136 8245
= 8134 1
* 1823 223
* 1827 8114
= 8249 3420
refl 8248
law 8251
subst 8250 223 94 8227 8252
* 1 8114
= 8134 8254
= 8122 1
+ 0 227
+ 0 8121
= 8258 2
= 8121 1
= 8121 1479
refl 227
law 8262
subst 8261 221 1796 8198 8263
subst 8260 2473 1823 2520 8264
refl 8257
law 8266
subst 8259 227 1823 8265 8267
+ 1 8121
= 8122 8269
= 8120 1
= 8120 36
refl 228
law 8273
subst 8272 223 94 8227 8274
subst 8271 4025 0 4026 8275
refl 667
law 8277
subst 8270 228 0 8276 8278
subst 8256 8257 4008 8268 8279
subst 8256 4008 1823 4009 8280
refl 668
law 8282
subst 8255 667 1823 8281 8283
subst 8247 8248 3353 8253 8284
subst 8247 3353 1289 3425 8285
refl 671
law 8287
subst 8246 668 1289 8286 8288
subst 8184 8185 1313 8244 8289
refl 8181
law 8291
subst 8183 671 1313 8290 8292
+ 1 8136
= 8137 8294
= 8133 1
+ 0 139
+ 0 8132
= 8298 2
= 8132 1
* 0 81
* 0 8111
= 8302 36
= 8111 1
= 8111 5293
refl 81
law 8306
subst 8305 73 1286 7068 8307
subst 8304 6616 4099 6621 8308
subst 8304 4099 4056 4103 8309
refl 8301
law 8311
subst 8303 81 4056 8310 8312
* 1 8111
= 8132 8314
= 8109 1
= 8109 5319
refl 89
law 8318
subst 8317 85 0 7087 8319
subst 8316 6598 1428 6603 8320
subst 8316 1428 0 1430 8321
refl 139
law 8323
subst 8315 89 0 8322 8324
subst 8300 8301 4146 8313 8325
subst 8300 4146 0 4147 8326
refl 8297
law 8328
subst 8299 139 0 8327 8329
+ 1 8132
= 8133 8331
= 8131 1
* 4056 89
* 4061 8109
= 8335 4063
refl 8334
law 8337
subst 8336 89 0 8322 8338
* 1 8109
= 8131 8340
refl 140
law 8342
subst 8341 81 4056 8310 8343
subst 8333 8334 4057 8339 8344
subst 8333 4057 0 4059 8345
refl 784
law 8347
subst 8332 140 0 8346 8348
subst 8296 8297 1428 8330 8349
subst 8296 1428 0 1430 8350
refl 785
law 8352
subst 8295 784 0 8351 8353
subst 8180 8181 3882 8293 8354
subst 8180 3882 1313 3883 8355
refl 789
law 8357
subst 8179 785 1313 8356 8358
subst 8143 8144 1316 8177 8359
subst 8143 1316 1299 1409 8360
subst 8142 789 1299 8361 8358
+ 1299 782
+ 3001 8128
= 8364 3003
= 8128 1
+ 0 781
+ 0 8127
= 8368 2
= 8127 1
= 8127 7347
refl 781
law 8372
subst 8371 780 1638 4680 8373
subst 8370 7586 3010 7591 8374
subst 8370 3010 0 3012 8375
refl 8367
law 8377
subst 8369 781 0 8376 8378
+ 1 8127
= 8128 8380
= 8126 1
= 8126 7373
refl 779
law 8384
subst 8383 778 0 4624 8385
subst 8382 7604 3031 7609 8386
subst 8382 3031 0 3032 8387
refl 782
law 8389
subst 8381 779 0 8388 8390
subst 8366 8367 1428 8379 8391
subst 8366 1428 0 1430 8392
refl 8363
law 8394
subst 8365 782 0 8393 8395
+ 1 8128
= 8129 8397
= 8125 1
+ 4228 684
+ 4233 8124
= 8401 4285
= 8124 1
+ 1292 683
+ 1329 8123
= 8405 1662
= 8123 1
* 1823 221
* 1827 8116
= 8409 3420
refl 8408
law 8411
subst 8410 221 1796 8198 8412
= 8123 8202
refl 683
law 8415
subst 8414 667 1823 8281 8416
subst 8407 8408 3352 8413 8417
subst 8407 3352 1285 3485 8418
refl 8404
law 8420
subst 8406 683 1285 8419 8421
+ 1 8123
= 8124 8423
= 8119 1
* 2403 223
* 1287 8114
= 8427 3243
refl 8426
law 8429
subst 8428 223 94 8227 8430
= 8119 8254
refl 682
law 8433
subst 8432 669 2403 8236 8434
subst 8425 8426 3190 8431 8435
subst 8425 3190 1292 3248 8436
refl 684
law 8438
subst 8424 682 1292 8437 8439
subst 8403 8404 4295 8422 8440
subst 8403 4295 4229 4299 8441
refl 8400
law 8443
subst 8402 684 4229 8442 8444
+ 1 8124
= 8125 8446
= 8113 1
+ 0 82
+ 0 8112
= 8450 2
= 8112 1
* 4056 81
* 4061 8111
= 8454 4063
refl 8453
law 8456
subst 8455 81 4056 8310 8457
= 8112 8314
refl 82
law 8460
subst 8459 81 4056 8310 8461
subst 8452 8453 4370 8458 8462
subst 8452 4370 4228 4467 8463
refl 8449
law 8465
subst 8451 82 4228 8464 8466
+ 1 8112
= 8113 8468
= 8110 1
* 0 89
* 0 8109
= 8472 36
refl 8471
law 8474
subst 8473 89 0 8322 8475
= 8110 8340
refl 90
law 8478
subst 8477 89 0 8322 8479
subst 8470 8471 72 8476 8480
subst 8470 72 0 1423 8481
refl 776
law 8483
subst 8469 90 0 8482 8484
subst 8448 8449 7230 8467 8485
subst 8448 7230 4228 7231 8486
refl 777
law 8488
subst 8447 776 4228 8487 8489
subst 8399 8400 4230 8445 8490
subst 8399 4230 1299 4290 8491
refl 783
law 8493
subst 8398 777 1299 8492 8494
subst 8130 8363 2995 8396 8495
subst 8130 2995 1299 2997 8496
subst 8130 1299 789 8362 8497
gen 8498
gen 8499
gen 8500
gen 8501
gen 8502
mp 795 8108 8503
intro 8504
+ 6770 1230
* 8506 8506
+ 6773 1223
* 8508 8508
+ 8507 8509
+ 8510 6803
+ 126 1272
* 5510 8512
+ 112 1262
* 5513 8514
+ 8513 8515
+ 8511 8516
= 8517 1
* 8508 8506
* 8506 8508
+ 8519 8520
+ 8521 6789
* 5513 8512
* 5510 8514
+ 8523 8524
+ 8522 8525
= 1 8526
= 8526 1
+ 3059 768
+ 3064 8525
= 8530 3144
= 8525 1
+ 1294 767
+ 1331 8524
= 8534 3090
= 8524 1
* 1637 187
* 1643 8514
= 8538 2027
= 8514 1
= 8514 2289
refl 187
law 8542
subst 8541 131 0 6835 8543
subst 8540 5612 2248 5617 8544
subst 8540 2248 1639 2249 8545
refl 8537
law 8547
subst 8539 187 1639 8546 8548
* 1 8514
= 8524 8550
refl 767
law 8552
subst 8551 729 1637 5641 8553
subst 8536 8537 1998 8549 8554
subst 8536 1998 1282 2199 8555
refl 8533
law 8557
subst 8535 767 1282 8556 8558
+ 1 8524
= 8525 8560
= 8523 1
* 125 182
* 1265 8512
= 8564 1810
= 8512 1
= 8512 1506
refl 182
law 8568
subst 8567 117 116 6867 8569
subst 8566 5660 5657 5665 8570
subst 8566 5657 116 5659 8571
refl 8563
law 8573
subst 8565 182 116 8572 8574
* 1 8512
= 8523 8576
refl 766
law 8578
subst 8577 731 125 5692 8579
subst 8562 8563 1704 8575 8580
subst 8562 1704 1294 1816 8581
refl 768
law 8583
subst 8561 766 1294 8582 8584
subst 8532 8533 3544 8559 8585
subst 8532 3544 3056 3545 8586
refl 8529
law 8588
subst 8531 768 3056 8587 8589
+ 1 8525
= 8526 8591
= 8522 1
+ 1313 764
+ 1321 6789
= 8595 1398
refl 8594
law 8597
subst 8596 764 4229 7223 8598
= 8522 7227
= 8521 1
+ 1289 390
+ 1320 8520
= 8603 1353
= 8520 1
* 2646 380
* 2403 8508
= 8607 2961
= 8508 1
= 8508 2915
refl 380
law 8611
subst 8610 73 1286 7068 8612
subst 8609 2888 2885 2914 8613
subst 8609 2885 1286 2887 8614
refl 8606
law 8616
subst 8608 380 1286 8615 8617
* 1 8508
= 8520 8619
= 8506 1
= 8506 2865
refl 382
law 8623
subst 8622 85 0 7087 8624
subst 8621 2815 2813 2864 8625
subst 8621 2813 2646 2814 8626
refl 390
law 8628
subst 8620 382 2646 8627 8629
subst 8605 8606 2949 8618 8630
subst 8605 2949 1289 2966 8631
refl 8602
law 8633
subst 8604 390 1289 8632 8634
+ 1 8520
= 8521 8636
= 8519 1
* 1286 382
* 1317 8506
= 8640 1726
refl 8639
law 8642
subst 8641 382 2646 8627 8643
* 1 8506
= 8519 8645
refl 391
law 8647
subst 8646 380 1286 8615 8648
subst 8638 8639 2647 8644 8649
subst 8638 2647 1289 2808 8650
refl 761
law 8652
subst 8637 391 1289 8651 8653
subst 8601 8602 1313 8635 8654
refl 765
law 8656
subst 8600 761 1313 8655 8657
subst 8593 8594 6009 8599 8658
subst 8593 6009 3059 6026 8659
refl 769
law 8661
subst 8592 765 3059 8660 8662
subst 8528 8529 5529 8590 8663
subst 8528 5529 1299 5599 8664
subst 8527 769 1299 8665 8662
+ 4228 759
+ 4233 8516
= 8668 4285
= 8516 1
+ 1292 758
+ 1329 8515
= 8672 1662
= 8515 1
* 125 187
* 1265 8514
= 8676 1810
refl 8675
law 8678
subst 8677 187 1639 8546 8679
= 8515 8550
refl 758
law 8682
subst 8681 731 125 5692 8683
subst 8674 8675 1703 8680 8684
subst 8674 1703 1285 1972 8685
refl 8671
law 8687
subst 8673 758 1285 8686 8688
+ 1 8515
= 8516 8690
= 8513 1
* 1637 182
* 1643 8512
= 8694 2027
refl 8693
law 8696
subst 8695 182 116 8572 8697
= 8513 8576
refl 757
law 8700
subst 8699 729 1637 5641 8701
subst 8692 8693 1999 8698 8702
subst 8692 1999 1292 2032 8703
refl 759
law 8705
subst 8691 757 1292 8704 8706
subst 8670 8671 4295 8689 8707
subst 8670 4295 4229 4299 8708
refl 8667
law 8710
subst 8669 759 4229 8709 8711
+ 1 8516
= 8517 8713
= 8511 1
+ 3056 755
+ 3061 6803
= 8717 3129
refl 8716
law 8719
subst 8718 755 1313 7040 8720
= 8511 7044
= 8510 1
+ 1282 381
+ 1324 8509
= 8725 1349
= 8509 1
* 1286 380
* 1317 8508
= 8729 1726
refl 8728
law 8731
subst 8730 380 1286 8615 8732
= 8509 8619
refl 381
law 8735
subst 8734 380 1286 8615 8736
subst 8727 8728 1765 8733 8737
subst 8727 1765 1294 3632 8738
refl 8724
law 8740
subst 8726 381 1294 8739 8741
+ 1 8509
= 8510 8743
= 8507 1
* 2646 382
* 2403 8506
= 8747 2961
refl 8746
law 8749
subst 8748 382 2646 8627 8750
= 8507 8645
refl 383
law 8753
subst 8752 382 2646 8627 8754
subst 8745 8746 3550 8751 8755
subst 8745 3550 1282 3611 8756
refl 750
law 8758
subst 8744 383 1282 8757 8759
subst 8723 8724 3056 8742 8760
refl 756
law 8762
subst 8722 750 3056 8761 8763
subst 8715 8716 6161 8721 8764
subst 8715 6161 4228 6185 8765
refl 760
law 8767
subst 8714 756 4228 8766 8768
subst 8518 8667 4230 8712 8769
subst 8518 4230 1299 4290 8770
subst 8518 1299 769 8666 8771
gen 8772
gen 8773
gen 8774
gen 8775
gen 8776
mp 775 8505 8777
intro 8778
+ 6770 3671
* 8780 8780
+ 6773 3668
* 8782 8782
+ 8781 8783
+ 8784 7318
+ 126 3698
* 5510 8786
+ 112 3693
* 5513 8788
+ 8787 8789
+ 8785 8790
= 8791 1
* 8782 8780
* 8780 8782
+ 8793 8794
+ 8795 7304
* 5513 8786
* 5510 8788
+ 8797 8798
+ 8796 8799
= 1 8800
= 8800 1
+ 3059 742
+ 3064 8799
= 8804 3144
= 8799 1
+ 1294 741
+ 1331 8798
= 8808 3090
= 8798 1
* 1637 135
* 1643 8788
= 8812 2027
= 8788 1
= 8788 3854
refl 135
law 8816
subst 8815 131 0 6835 8817
subst 8814 5944 2248 5949 8818
subst 8814 2248 1639 2249 8819
refl 8811
law 8821
subst 8813 135 1639 8820 8822
* 1 8788
= 8798 8824
refl 741
law 8826
subst 8825 729 1637 5641 8827
subst 8810 8811 1998 8823 8828
subst 8810 1998 1282 2199 8829
refl 8807
law 8831
subst 8809 741 1282 8830 8832
+ 1 8798
= 8799 8834
= 8797 1
* 125 123
* 1265 8786
= 8838 1810
= 8786 1
= 8786 3792
refl 123
law 8842
subst 8841 117 116 6867 8843
subst 8840 5976 5657 5981 8844
subst 8840 5657 116 5659 8845
refl 8837
law 8847
subst 8839 123 116 8846 8848
* 1 8786
= 8797 8850
refl 740
law 8852
subst 8851 731 125 5692 8853
subst 8836 8837 1704 8849 8854
subst 8836 1704 1294 1816 8855
refl 742
law 8857
subst 8835 740 1294 8856 8858
subst 8806 8807 3544 8833 8859
subst 8806 3544 3056 3545 8860
refl 8803
law 8862
subst 8805 742 3056 8861 8863
+ 1 8799
= 8800 8865
= 8796 1
+ 0 738
+ 0 7304
= 8869 2
refl 8868
law 8871
subst 8870 738 3059 7663 8872
= 8796 7667
= 8795 1
+ 0 366
+ 0 8794
= 8877 2
= 8794 1
* 0 354
* 0 8782
= 8881 36
= 8782 1
= 8782 4128
refl 354
law 8885
subst 8884 73 1286 7068 8886
subst 8883 4104 4099 4127 8887
subst 8883 4099 4056 4103 8888
refl 8880
law 8890
subst 8882 354 4056 8889 8891
* 1 8782
= 8794 8893
= 8780 1
= 8780 4086
refl 356
law 8897
subst 8896 85 0 7087 8898
subst 8895 4066 1428 4085 8899
subst 8895 1428 0 1430 8900
refl 366
law 8902
subst 8894 356 0 8901 8903
subst 8879 8880 4146 8892 8904
subst 8879 4146 0 4147 8905
refl 8876
law 8907
subst 8878 366 0 8906 8908
+ 1 8794
= 8795 8910
= 8793 1
* 4056 356
* 4061 8780
= 8914 4063
refl 8913
law 8916
subst 8915 356 0 8901 8917
* 1 8780
= 8793 8919
refl 367
law 8921
subst 8920 354 4056 8889 8922
subst 8912 8913 4057 8918 8923
subst 8912 4057 0 4059 8924
refl 735
law 8926
subst 8911 367 0 8925 8927
subst 8875 8876 1428 8909 8928
subst 8875 1428 0 1430 8929
refl 739
law 8931
subst 8874 735 0 8930 8932
subst 8867 8868 5406 8873 8933
subst 8867 5406 3059 5407 8934
refl 743
law 8936
subst 8866 739 3059 8935 8937
subst 8802 8803 5529 8864 8938
subst 8802 5529 1299 5599 8939
subst 8801 743 1299 8940 8937
+ 4228 733
+ 4233 8790
= 8943 4285
= 8790 1
+ 1292 732
+ 1329 8789
= 8947 1662
= 8789 1
* 125 135
* 1265 8788
= 8951 1810
refl 8950
law 8953
subst 8952 135 1639 8820 8954
= 8789 8824
refl 732
law 8957
subst 8956 731 125 5692 8958
subst 8949 8950 1703 8955 8959
subst 8949 1703 1285 1972 8960
refl 8946
law 8962
subst 8948 732 1285 8961 8963
+ 1 8789
= 8790 8965
= 8787 1
* 1637 123
* 1643 8786
= 8969 2027
refl 8968
law 8971
subst 8970 123 116 8846 8972
= 8787 8850
refl 730
law 8975
subst 8974 729 1637 5641 8976
subst 8967 8968 1999 8973 8977
subst 8967 1999 1292 2032 8978
refl 733
law 8980
subst 8966 730 1292 8979 8981
subst 8945 8946 4295 8964 8982
subst 8945 4295 4229 4299 8983
refl 8942
law 8985
subst 8944 733 4229 8984 8986
+ 1 8790
= 8791 8988
= 8785 1
+ 4228 727
+ 4233 7318
= 8992 4285
refl 8991
law 8994
subst 8993 727 0 7506 8995
= 8785 7510
= 8784 1
+ 0 355
+ 0 8783
= 9000 2
= 8783 1
* 4056 354
* 4061 8782
= 9004 4063
refl 9003
law 9006
subst 9005 354 4056 8889 9007
= 8783 8893
refl 355
law 9010
subst 9009 354 4056 8889 9011
subst 9002 9003 4370 9008 9012
subst 9002 4370 4228 4467 9013
refl 8999
law 9015
subst 9001 355 4228 9014 9016
+ 1 8783
= 8784 9018
= 8781 1
* 0 356
* 0 8780
= 9022 36
refl 9021
law 9024
subst 9023 356 0 8901 9025
= 8781 8919
refl 357
law 9028
subst 9027 356 0 8901 9029
subst 9020 9021 72 9026 9030
subst 9020 72 0 1423 9031
refl 722
law 9033
subst 9019 357 0 9032 9034
subst 8998 8999 7230 9017 9035
subst 8998 7230 4228 7231 9036
refl 728
law 9038
subst 8997 722 4228 9037 9039
subst 8990 8991 4345 8996 9040
subst 8990 4345 4228 4347 9041
refl 734
law 9043
subst 8989 728 4228 9042 9044
subst 8792 8942 4230 8987 9045
subst 8792 4230 1299 4290 9046
subst 8792 1299 743 8941 9047
gen 9048
gen 9049
gen 9050
gen 9051
gen 9052
mp 749 8779 9053
intro 9054
+ 6770 4512
* 9056 9056
+ 6773 4507
* 9058 9058
+ 9057 9059
+ 9060 7753
* 6257 8512
* 6259 8514
+ 9062 9063
+ 9061 9064
= 9065 1
* 9058 9056
* 9056 9058
+ 9067 9068
+ 9069 7741
* 6259 8512
* 6257 8514
+ 9071 9072
+ 9070 9073
= 1 9074
= 9074 1
+ 3059 714
+ 3064 9073
= 9078 3144
= 9073 1
+ 1294 713
+ 1331 9072
= 9082 3090
= 9072 1
= 9072 8550
refl 713
law 9086
subst 9085 674 1637 6295 9087
subst 9084 8537 1998 8549 9088
subst 9084 1998 1282 2199 9089
refl 9081
law 9091
subst 9083 713 1282 9090 9092
+ 1 9072
= 9073 9094
= 9071 1
= 9071 8576
refl 712
law 9098
subst 9097 677 125 6320 9099
subst 9096 8563 1704 8575 9100
subst 9096 1704 1294 1816 9101
refl 714
law 9103
subst 9095 712 1294 9102 9104
subst 9080 9081 3544 9093 9105
subst 9080 3544 3056 3545 9106
refl 9077
law 9108
subst 9079 714 3056 9107 9109
+ 1 9073
= 9074 9111
= 9070 1
+ 0 710
+ 0 7741
= 9115 2
refl 9114
law 9117
subst 9116 710 3059 8046 9118
= 9070 8050
= 9069 1
+ 0 340
+ 0 9068
= 9123 2
= 9068 1
* 0 328
* 0 9058
= 9127 36
= 9058 1
= 9058 4891
refl 328
law 9131
subst 9130 73 1286 7068 9132
subst 9129 4865 4099 4890 9133
subst 9129 4099 4056 4103 9134
refl 9126
law 9136
subst 9128 328 4056 9135 9137
* 1 9058
= 9068 9139
= 9056 1
= 9056 4852
refl 330
law 9143
subst 9142 85 0 7087 9144
subst 9141 4826 1428 4851 9145
subst 9141 1428 0 1430 9146
refl 340
law 9148
subst 9140 330 0 9147 9149
subst 9125 9126 4146 9138 9150
subst 9125 4146 0 4147 9151
refl 9122
law 9153
subst 9124 340 0 9152 9154
+ 1 9068
= 9069 9156
= 9067 1
* 4056 330
* 4061 9056
= 9160 4063
refl 9159
law 9162
subst 9161 330 0 9147 9163
* 1 9056
= 9067 9165
refl 341
law 9167
subst 9166 328 4056 9135 9168
subst 9158 9159 4057 9164 9169
subst 9158 4057 0 4059 9170
refl 707
law 9172
subst 9157 341 0 9171 9173
subst 9121 9122 1428 9155 9174
subst 9121 1428 0 1430 9175
refl 711
law 9177
subst 9120 707 0 9176 9178
subst 9113 9114 5406 9119 9179
subst 9113 5406 3059 5407 9180
refl 715
law 9182
subst 9112 711 3059 9181 9183
subst 9076 9077 5529 9110 9184
subst 9076 5529 1299 5599 9185
subst 9075 715 1299 9186 9183
+ 4228 705
+ 4233 9064
= 9189 4285
= 9064 1
+ 1292 704
+ 1329 9063
= 9193 1662
= 9063 1
= 9063 8550
refl 704
law 9197
subst 9196 677 125 6320 9198
subst 9195 8675 1703 8680 9199
subst 9195 1703 1285 1972 9200
refl 9192
law 9202
subst 9194 704 1285 9201 9203
+ 1 9063
= 9064 9205
= 9062 1
= 9062 8576
refl 703
law 9209
subst 9208 674 1637 6295 9210
subst 9207 8693 1999 8698 9211
subst 9207 1999 1292 2032 9212
refl 705
law 9214
subst 9206 703 1292 9213 9215
subst 9191 9192 4295 9204 9216
subst 9191 4295 4229 4299 9217
refl 9188
law 9219
subst 9190 705 4229 9218 9220
+ 1 9064
= 9065 9222
= 9061 1
+ 4228 701
+ 4233 7753
= 9226 4285
refl 9225
law 9228
subst 9227 701 0 7901 9229
= 9061 7905
= 9060 1
+ 0 329
+ 0 9059
= 9234 2
= 9059 1
* 4056 328
* 4061 9058
= 9238 4063
refl 9237
law 9240
subst 9239 328 4056 9135 9241
= 9059 9139
refl 329
law 9244
subst 9243 328 4056 9135 9245
subst 9236 9237 4370 9242 9246
subst 9236 4370 4228 4467 9247
refl 9233
law 9249
subst 9235 329 4228 9248 9250
+ 1 9059
= 9060 9252
= 9057 1
* 0 330
* 0 9056
= 9256 36
refl 9255
law 9258
subst 9257 330 0 9147 9259
= 9057 9165
refl 331
law 9262
subst 9261 330 0 9147 9263
subst 9254 9255 72 9260 9264
subst 9254 72 0 1423 9265
refl 696
law 9267
subst 9253 331 0 9266 9268
subst 9232 9233 7230 9251 9269
subst 9232 7230 4228 7231 9270
refl 702
law 9272
subst 9231 696 4228 9271 9273
subst 9224 9225 4345 9230 9274
subst 9224 4345 4228 4347 9275
refl 706
law 9277
subst 9223 702 4228 9276 9278
subst 9066 9188 4230 9221 9279
subst 9066 4230 1299 4290 9280
subst 9066 1299 715 9187 9281
gen 9282
gen 9283
gen 9284
gen 9285
gen 9286
mp 721 9055 9287
intro 9288
+ 6770 5083
* 9290 9290
+ 6773 5080
* 9292 9292
+ 9291 9293
+ 9294 8136
* 6257 8786
* 6259 8788
+ 9296 9297
+ 9295 9298
= 9299 1
* 9292 9290
* 9290 9292
+ 9301 9302
+ 9303 8124
* 6259 8786
* 6257 8788
+ 9305 9306
+ 9304 9307
= 1 9308
= 9308 1
+ 3059 688
+ 3064 9307
= 9312 3144
= 9307 1
+ 1294 687
+ 1331 9306
= 9316 3090
= 9306 1
= 9306 8824
refl 687
law 9320
subst 9319 674 1637 6295 9321
subst 9318 8811 1998 8823 9322
subst 9318 1998 1282 2199 9323
refl 9315
law 9325
subst 9317 687 1282 9324 9326
+ 1 9306
= 9307 9328
= 9305 1
= 9305 8850
refl 686
law 9332
subst 9331 677 125 6320 9333
subst 9330 8837 1704 8849 9334
subst 9330 1704 1294 1816 9335
refl 688
law 9337
subst 9329 686 1294 9336 9338
subst 9314 9315 3544 9327 9339
subst 9314 3544 3056 3545 9340
refl 9311
law 9342
subst 9313 688 3056 9341 9343
+ 1 9307
= 9308 9345
= 9304 1
+ 1313 684
+ 1321 8124
= 9349 1398
refl 9348
law 9351
subst 9350 684 4229 8442 9352
= 9304 8446
= 9303 1
+ 1289 314
+ 1320 9302
= 9357 1353
= 9302 1
* 2646 300
* 2403 9292
= 9361 2961
= 9292 1
= 9292 5319
refl 300
law 9365
subst 9364 73 1286 7068 9366
subst 9363 5306 2885 5318 9367
subst 9363 2885 1286 2887 9368
refl 9360
law 9370
subst 9362 300 1286 9369 9371
* 1 9292
= 9302 9373
= 9290 1
= 9290 5293
refl 302
law 9377
subst 9376 85 0 7087 9378
subst 9375 5274 2813 5292 9379
subst 9375 2813 2646 2814 9380
refl 314
law 9382
subst 9374 302 2646 9381 9383
subst 9359 9360 2949 9372 9384
subst 9359 2949 1289 2966 9385
refl 9356
law 9387
subst 9358 314 1289 9386 9388
+ 1 9302
= 9303 9390
= 9301 1
* 1286 302
* 1317 9290
= 9394 1726
refl 9393
law 9396
subst 9395 302 2646 9381 9397
* 1 9290
= 9301 9399
refl 315
law 9401
subst 9400 300 1286 9369 9402
subst 9392 9393 2647 9398 9403
subst 9392 2647 1289 2808 9404
refl 681
law 9406
subst 9391 315 1289 9405 9407
subst 9355 9356 1313 9389 9408
refl 685
law 9410
subst 9354 681 1313 9409 9411
subst 9347 9348 6009 9353 9412
subst 9347 6009 3059 6026 9413
refl 689
law 9415
subst 9346 685 3059 9414 9416
subst 9310 9311 5529 9344 9417
subst 9310 5529 1299 5599 9418
subst 9309 689 1299 9419 9416
+ 4228 679
+ 4233 9298
= 9422 4285
= 9298 1
+ 1292 678
+ 1329 9297
= 9426 1662
= 9297 1
= 9297 8824
refl 678
law 9430
subst 9429 677 125 6320 9431
subst 9428 8950 1703 8955 9432
subst 9428 1703 1285 1972 9433
refl 9425
law 9435
subst 9427 678 1285 9434 9436
+ 1 9297
= 9298 9438
= 9296 1
= 9296 8850
refl 675
law 9442
subst 9441 674 1637 6295 9443
subst 9440 8968 1999 8973 9444
subst 9440 1999 1292 2032 9445
refl 679
law 9447
subst 9439 675 1292 9446 9448
subst 9424 9425 4295 9437 9449
subst 9424 4295 4229 4299 9450
refl 9421
law 9452
subst 9423 679 4229 9451 9453
+ 1 9298
= 9299 9455
= 9295 1
+ 3056 671
+ 3061 8136
= 9459 3129
refl 9458
law 9461
subst 9460 671 1313 8290 9462
= 9295 8294
= 9294 1
+ 1282 301
+ 1324 9293
= 9467 1349
= 9293 1
* 1286 300
* 1317 9292
= 9471 1726
refl 9470
law 9473
subst 9472 300 1286 9369 9474
= 9293 9373
refl 301
law 9477
subst 9476 300 1286 9369 9478
subst 9469 9470 1765 9475 9479
subst 9469 1765 1294 3632 9480
refl 9466
law 9482
subst 9468 301 1294 9481 9483
+ 1 9293
= 9294 9485
= 9291 1
* 2646 302
* 2403 9290
= 9489 2961
refl 9488
law 9491
subst 9490 302 2646 9381 9492
= 9291 9399
refl 303
law 9495
subst 9494 302 2646 9381 9496
subst 9487 9488 3550 9493 9497
subst 9487 3550 1282 3611 9498
refl 666
law 9500
subst 9486 303 1282 9499 9501
subst 9465 9466 3056 9484 9502
refl 672
law 9504
subst 9464 666 3056 9503 9505
subst 9457 9458 6161 9463 9506
subst 9457 6161 4228 6185 9507
refl 680
law 9509
subst 9456 672 4228 9508 9510
subst 9300 9421 4230 9454 9511
subst 9300 4230 1299 4290 9512
subst 9300 1299 689 9420 9513
gen 9514
gen 9515
gen 9516
gen 9517
gen 9518
mp 695 9289 9519
intro 9520
+ 5507 5505
+ 4523 4522
* 9523 4518
+ 4519 4517
* 9525 4516
+ 9524 9526
+ 9522 9527
+ 1252 1226
+ 9529 1255
* 9530 1263
+ 1265 72
+ 9532 1268
* 9533 1273
+ 9531 9534
+ 9528 9535
= 9536 1
+ 5520 5519
* 9525 4518
* 9523 4516
+ 9539 9540
+ 9538 9541
* 9533 1263
* 9530 1273
+ 9543 9544
+ 9542 9545
= 1 9546
= 9546 1
+ 1313 658
+ 1321 9545
= 9550 1398
= 9545 1
+ 1315 657
+ 1334 9544
= 9554 1419
= 9544 1
= 9544 1533
= 9530 1
= 9530 1603
= 9529 1
= 9529 3967
refl 112
law 9562
subst 9561 111 0 1608 9563
subst 9560 3961 1428 3966 9564
subst 9560 1428 0 1430 9565
refl 360
law 9567
subst 9559 112 0 9566 9568
subst 9558 1536 1428 1602 9569
subst 9558 1428 0 1430 9570
refl 657
law 9572
subst 9557 360 0 9571 9573
subst 9556 1424 72 1532 9574
subst 9556 72 0 1423 9575
refl 9553
law 9577
subst 9555 657 0 9576 9578
+ 1 9544
= 9545 9580
= 9543 1
= 9543 2307
= 9533 1
= 9533 2361
= 9532 1
= 9532 2311
refl 126
law 9588
subst 9587 72 0 1423 9589
subst 9586 5678 125 5680 9590
refl 362
law 9592
subst 9585 126 125 9591 9593
subst 9584 2316 2310 2360 9594
subst 9584 2310 1638 2315 9595
refl 656
law 9597
subst 9583 362 1638 9596 9598
subst 9582 2234 1641 2306 9599
subst 9582 1641 1315 2233 9600
refl 658
law 9602
subst 9581 656 1315 9601 9603
subst 9552 9553 1414 9579 9604
subst 9552 1414 1315 1416 9605
refl 9549
law 9607
subst 9551 658 1315 9606 9608
+ 1 9545
= 9546 9610
= 9542 1
+ 0 543
+ 0 9541
= 9614 2
= 9541 1
+ 1289 542
+ 1320 9540
= 9618 1353
= 9540 1
= 9540 4773
= 9523 1
+ 2403 540
+ 1287 4522
= 9624 3935
refl 9623
law 9626
subst 9625 540 0 4797 9627
+ 1 4522
= 9523 9629
refl 541
law 9631
subst 9630 539 2403 4786 9632
subst 9622 9623 3930 9628 9633
subst 9622 3930 2403 3932 9634
refl 542
law 9636
subst 9621 541 2403 9635 9637
subst 9620 4767 3189 4772 9638
subst 9620 3189 1289 3328 9639
refl 9617
law 9641
subst 9619 542 1289 9640 9642
+ 1 9540
= 9541 9644
= 9539 1
= 9539 4718
= 9525 1
+ 0 536
+ 0 4517
= 9650 2
refl 9649
law 9652
subst 9651 536 1823 4750 9653
+ 1 4517
= 9525 9655
refl 537
law 9657
subst 9656 534 0 4732 9658
subst 9648 9649 4008 9654 9659
subst 9648 4008 1823 4009 9660
refl 538
law 9662
subst 9647 537 1823 9661 9663
subst 9646 4705 3353 4717 9664
subst 9646 3353 1289 3425 9665
refl 543
law 9667
subst 9645 538 1289 9666 9668
subst 9616 9617 1313 9643 9669
refl 9613
law 9671
subst 9615 543 1313 9670 9672
+ 1 9541
= 9542 9674
= 9538 1
+ 0 653
+ 0 5519
= 9678 2
refl 9677
law 9680
subst 9679 653 0 5778 9681
+ 1 5519
= 9538 9683
refl 654
law 9685
subst 9684 652 0 5759 9686
subst 9676 9677 1428 9682 9687
subst 9676 1428 0 1430 9688
refl 655
law 9690
subst 9675 654 0 9689 9691
subst 9612 9613 3882 9673 9692
subst 9612 3882 1313 3883 9693
refl 659
law 9695
subst 9611 655 1313 9694 9696
subst 9548 9549 1316 9609 9697
subst 9548 1316 1299 1409 9698
subst 9547 659 1299 9699 9696
+ 1299 650
+ 3001 9535
= 9702 3003
= 9535 1
+ 0 649
+ 0 9534
= 9706 2
= 9534 1
= 9534 1533
refl 649
law 9710
subst 9709 362 1638 9596 9711
subst 9708 3013 3010 3018 9712
subst 9708 3010 0 3012 9713
refl 9705
law 9715
subst 9707 649 0 9714 9716
+ 1 9534
= 9535 9718
= 9531 1
= 9531 2307
refl 648
law 9722
subst 9721 360 0 9571 9723
subst 9720 3033 3031 3038 9724
subst 9720 3031 0 3032 9725
refl 650
law 9727
subst 9719 648 0 9726 9728
subst 9704 9705 1428 9717 9729
subst 9704 1428 0 1430 9730
refl 9701
law 9732
subst 9703 650 0 9731 9733
+ 1 9535
= 9536 9735
= 9528 1
+ 4228 554
+ 4233 9527
= 9739 4285
= 9527 1
+ 1292 553
+ 1329 9526
= 9743 1662
= 9526 1
= 9526 4773
refl 553
law 9747
subst 9746 537 1823 9661 9748
subst 9745 5001 3352 5006 9749
subst 9745 3352 1285 3485 9750
refl 9742
law 9752
subst 9744 553 1285 9751 9753
+ 1 9526
= 9527 9755
= 9524 1
= 9524 4718
refl 552
law 9759
subst 9758 541 2403 9635 9760
subst 9757 4983 3190 4988 9761
subst 9757 3190 1292 3248 9762
refl 554
law 9764
subst 9756 552 1292 9763 9765
subst 9741 9742 4295 9754 9766
subst 9741 4295 4229 4299 9767
refl 9738
law 9769
subst 9740 554 4229 9768 9770
+ 1 9527
= 9528 9772
= 9522 1
+ 0 645
+ 0 5505
= 9776 2
refl 9775
law 9778
subst 9777 645 4228 5885 9779
+ 1 5505
= 9522 9781
refl 646
law 9783
subst 9782 643 0 5867 9784
subst 9774 9775 7230 9780 9785
subst 9774 7230 4228 7231 9786
refl 647
law 9788
subst 9773 646 4228 9787 9789
subst 9737 9738 4230 9771 9790
subst 9737 4230 1299 4290 9791
refl 651
law 9793
subst 9736 647 1299 9792 9794
subst 9537 9701 2995 9734 9795
subst 9537 2995 1299 2997 9796
subst 9537 1299 659 9700 9797
gen 9798
gen 9799
gen 9800
gen 9801
gen 9802
mp 665 9521 9803
intro 9804
+ 5912 5910
+ 5094 5093
* 9807 5089
+ 5090 5088
* 9809 5087
+ 9808 9810
+ 9806 9811
* 9530 3694
* 9533 3699
+ 9813 9814
+ 9812 9815
= 9816 1
+ 5923 5922
* 9809 5089
* 9807 5087
+ 9819 9820
+ 9818 9821
* 9533 3694
* 9530 3699
+ 9823 9824
+ 9822 9825
= 1 9826
= 9826 1
+ 1313 634
+ 1321 9825
= 9830 1398
= 9825 1
+ 1315 633
+ 1334 9824
= 9834 1419
= 9824 1
= 9824 3802
refl 633
law 9838
subst 9837 360 0 9571 9839
subst 9836 3725 72 3801 9840
subst 9836 72 0 1423 9841
refl 9833
law 9843
subst 9835 633 0 9842 9844
+ 1 9824
= 9825 9846
= 9823 1
= 9823 3864
refl 632
law 9850
subst 9849 362 1638 9596 9851
subst 9848 3815 1641 3863 9852
subst 9848 1641 1315 2233 9853
refl 634
law 9855
subst 9847 632 1315 9854 9856
subst 9832 9833 1414 9845 9857
subst 9832 1414 1315 1416 9858
refl 9829
law 9860
subst 9831 634 1315 9859 9861
+ 1 9825
= 9826 9863
= 9822 1
+ 1313 505
+ 1321 9821
= 9867 1398
= 9821 1
+ 0 504
+ 0 9820
= 9871 2
= 9820 1
= 9820 5220
= 9807 1
+ 2404 502
+ 2409 5093
= 9877 2454
refl 9876
law 9879
subst 9878 502 0 5244 9880
+ 1 5093
= 9807 9882
refl 503
law 9884
subst 9883 501 2404 5233 9885
subst 9875 9876 2449 9881 9886
subst 9875 2449 2404 2451 9887
refl 504
law 9889
subst 9874 503 2404 9888 9890
subst 9873 5214 2405 5219 9891
subst 9873 2405 0 2407 9892
refl 9870
law 9894
subst 9872 504 0 9893 9895
+ 1 9820
= 9821 9897
= 9819 1
= 9819 5172
= 9809 1
+ 0 498
+ 0 5088
= 9903 2
refl 9902
law 9905
subst 9904 498 0 5197 9906
+ 1 5088
= 9809 9908
refl 499
law 9910
subst 9909 496 0 5179 9911
subst 9901 9902 1428 9907 9912
subst 9901 1428 0 1430 9913
refl 500
law 9915
subst 9900 499 0 9914 9916
subst 9899 496 2596 5171 9917
subst 9899 2596 0 2597 9918
refl 505
law 9920
subst 9898 500 0 9919 9921
subst 9869 9870 1428 9896 9922
subst 9869 1428 0 1430 9923
refl 9866
law 9925
subst 9868 505 0 9924 9926
+ 1 9821
= 9822 9928
= 9818 1
+ 1289 629
+ 1320 5922
= 9932 1353
refl 9931
law 9934
subst 9933 629 1289 6096 9935
+ 1 5922
= 9818 9937
refl 630
law 9939
subst 9938 628 1289 6077 9940
subst 9930 9931 1313 9936 9941
refl 631
law 9943
subst 9929 630 1313 9942 9944
subst 9865 9866 2392 9927 9945
subst 9865 2392 1313 2394 9946
refl 635
law 9948
subst 9864 631 1313 9947 9949
subst 9828 9829 1316 9862 9950
subst 9828 1316 1299 1409 9951
subst 9827 635 1299 9952 9949
+ 1299 626
+ 3001 9815
= 9955 3003
= 9815 1
+ 0 625
+ 0 9814
= 9959 2
= 9814 1
= 9814 3802
refl 625
law 9963
subst 9962 362 1638 9596 9964
subst 9961 4185 3010 4190 9965
subst 9961 3010 0 3012 9966
refl 9958
law 9968
subst 9960 625 0 9967 9969
+ 1 9814
= 9815 9971
= 9813 1
= 9813 3864
refl 624
law 9975
subst 9974 360 0 9571 9976
subst 9973 4203 3031 4208 9977
subst 9973 3031 0 3032 9978
refl 626
law 9980
subst 9972 624 0 9979 9981
subst 9957 9958 1428 9970 9982
subst 9957 1428 0 1430 9983
refl 9954
law 9985
subst 9956 626 0 9984 9986
+ 1 9815
= 9816 9988
= 9812 1
+ 3056 516
+ 3061 9811
= 9992 3129
= 9811 1
+ 3059 515
+ 3064 9810
= 9996 3144
= 9810 1
= 9810 5220
refl 515
law 10000
subst 9999 499 0 9914 10001
subst 9998 502 72 5243 10002
subst 9998 72 0 1423 10003
refl 9995
law 10005
subst 9997 515 0 10004 10006
+ 1 9810
= 9811 10008
= 9808 1
= 9808 5172
refl 514
law 10012
subst 10011 503 2404 9888 10013
subst 10010 5412 3159 5417 10014
subst 10010 3159 3059 3520 10015
refl 516
law 10017
subst 10009 514 3059 10016 10018
subst 9994 9995 3139 10007 10019
subst 9994 3139 3059 3141 10020
refl 9991
law 10022
subst 9993 516 3059 10021 10023
+ 1 9811
= 9812 10025
= 9806 1
+ 1282 621
+ 1324 5910
= 10029 1349
refl 10028
law 10031
subst 10030 621 1294 6227 10032
+ 1 5910
= 9806 10034
refl 622
law 10036
subst 10035 619 1282 6209 10037
subst 10027 10028 3056 10033 10038
refl 623
law 10040
subst 10026 622 3056 10039 10041
subst 9990 9991 3060 10024 10042
subst 9990 3060 1299 3134 10043
refl 627
law 10045
subst 9989 623 1299 10044 10046
subst 9817 9954 2995 9987 10047
subst 9817 2995 1299 2997 10048
subst 9817 1299 635 9953 10049
gen 10050
gen 10051
gen 10052
gen 10053
gen 10054
mp 641 9805 10055
intro 10056
+ 6254 6252
+ 1247 1246
* 10059 1242
+ 1243 1239
* 10061 1238
+ 10060 10062
+ 10058 10063
+ 9529 4529
* 10065 1263
+ 9532 4533
* 10067 1273
+ 10066 10068
+ 10064 10069
= 10070 1
+ 6265 6264
* 10061 1242
* 10059 1238
+ 10073 10074
+ 10072 10075
* 10067 1263
* 10065 1273
+ 10077 10078
+ 10076 10079
= 1 10080
= 10080 1
+ 1313 610
+ 1321 10079
= 10084 1398
= 10079 1
+ 1315 609
+ 1334 10078
= 10088 1419
= 10078 1
= 10078 1533
= 10065 1
= 10065 4618
refl 306
law 10094
subst 10093 112 0 9566 10095
subst 10092 4562 1428 4617 10096
subst 10092 1428 0 1430 10097
refl 609
law 10099
subst 10091 306 0 10098 10100
subst 10090 1424 72 1532 10101
subst 10090 72 0 1423 10102
refl 10087
law 10104
subst 10089 609 0 10103 10105
+ 1 10078
= 10079 10107
= 10077 1
= 10077 2307
= 10067 1
= 10067 4674
refl 309
law 10113
subst 10112 126 125 9591 10114
subst 10111 4638 2310 4673 10115
subst 10111 2310 1638 2315 10116
refl 608
law 10118
subst 10110 309 1638 10117 10119
subst 10109 2234 1641 2306 10120
subst 10109 1641 1315 2233 10121
refl 610
law 10123
subst 10108 608 1315 10122 10124
subst 10086 10087 1414 10106 10125
subst 10086 1414 1315 1416 10126
refl 10083
law 10128
subst 10085 610 1315 10127 10129
+ 1 10079
= 10080 10131
= 10076 1
+ 1313 465
+ 1321 10075
= 10135 1398
= 10075 1
+ 0 464
+ 0 10074
= 10139 2
= 10074 1
= 10074 2602
= 10059 1
+ 0 462
+ 0 1246
= 10145 2
refl 10144
law 10147
subst 10146 462 0 2620 10148
+ 1 1246
= 10059 10150
refl 463
law 10152
subst 10151 461 0 2613 10153
subst 10143 10144 1428 10149 10154
subst 10143 1428 0 1430 10155
refl 464
law 10157
subst 10142 463 0 10156 10158
subst 10141 462 2596 2601 10159
subst 10141 2596 0 2597 10160
refl 10138
law 10162
subst 10140 464 0 10161 10163
+ 1 10074
= 10075 10165
= 10073 1
= 10073 2446
= 10061 1
+ 0 458
+ 0 1239
= 10171 2
refl 10170
law 10173
subst 10172 458 2404 2579 10174
+ 1 1239
= 10061 10176
refl 459
law 10178
subst 10177 456 0 2461 10179
subst 10169 10170 5223 10175 10180
subst 10169 5223 2404 5224 10181
refl 460
law 10183
subst 10168 459 2404 10182 10184
subst 10167 2408 2405 2445 10185
subst 10167 2405 0 2407 10186
refl 465
law 10188
subst 10166 460 0 10187 10189
subst 10137 10138 1428 10164 10190
subst 10137 1428 0 1430 10191
refl 10134
law 10193
subst 10136 465 0 10192 10194
+ 1 10075
= 10076 10196
= 10072 1
+ 1289 605
+ 1320 6264
= 10200 1353
refl 10199
law 10202
subst 10201 605 1289 6406 10203
+ 1 6264
= 10072 10205
refl 606
law 10207
subst 10206 604 1289 6387 10208
subst 10198 10199 1313 10204 10209
refl 607
law 10211
subst 10197 606 1313 10210 10212
subst 10133 10134 2392 10195 10213
subst 10133 2392 1313 2394 10214
refl 611
law 10216
subst 10132 607 1313 10215 10217
subst 10082 10083 1316 10130 10218
subst 10082 1316 1299 1409 10219
subst 10081 611 1299 10220 10217
+ 1299 602
+ 3001 10069
= 10223 3003
= 10069 1
+ 0 601
+ 0 10068
= 10227 2
= 10068 1
= 10068 1533
refl 601
law 10231
subst 10230 309 1638 10117 10232
subst 10229 3013 3010 3018 10233
subst 10229 3010 0 3012 10234
refl 10226
law 10236
subst 10228 601 0 10235 10237
+ 1 10068
= 10069 10239
= 10066 1
= 10066 2307
refl 599
law 10243
subst 10242 306 0 10098 10244
subst 10241 3033 3031 3038 10245
subst 10241 3031 0 3032 10246
refl 602
law 10248
subst 10240 599 0 10247 10249
subst 10225 10226 1428 10238 10250
subst 10225 1428 0 1430 10251
refl 10222
law 10253
subst 10224 602 0 10252 10254
+ 1 10069
= 10070 10256
= 10064 1
+ 3056 478
+ 3061 10063
= 10260 3129
= 10063 1
+ 0 477
+ 0 10062
= 10264 2
= 10062 1
= 10062 2602
refl 477
law 10268
subst 10267 459 2404 10182 10269
subst 10266 3521 3159 3526 10270
subst 10266 3159 3059 3520 10271
refl 10263
law 10273
subst 10265 477 3059 10272 10274
+ 1 10062
= 10063 10276
= 10060 1
= 10060 2446
refl 476
law 10280
subst 10279 463 0 10156 10281
subst 10278 456 72 2460 10282
subst 10278 72 0 1423 10283
refl 478
law 10285
subst 10277 476 0 10284 10286
subst 10262 10263 5406 10275 10287
subst 10262 5406 3059 5407 10288
refl 10259
law 10290
subst 10261 478 3059 10289 10291
+ 1 10063
= 10064 10293
= 10058 1
+ 1282 595
+ 1324 6252
= 10297 1349
refl 10296
law 10299
subst 10298 595 1294 6500 10300
+ 1 6252
= 10058 10302
refl 596
law 10304
subst 10303 593 1282 6482 10305
subst 10295 10296 3056 10301 10306
refl 597
law 10308
subst 10294 596 3056 10307 10309
subst 10258 10259 3060 10292 10310
subst 10258 3060 1299 3134 10311
refl 603
law 10313
subst 10257 597 1299 10312 10314
subst 10071 10222 2995 10255 10315
subst 10071 2995 1299 2997 10316
subst 10071 1299 611 10221 10317
gen 10318
gen 10319
gen 10320
gen 10321
gen 10322
mp 617 10057 10323
intro 10324
+ 6527 6525
+ 3684 3683
* 10327 3679
+ 3680 3677
* 10329 3676
+ 10328 10330
+ 10326 10331
* 10065 3694
* 10067 3699
+ 10333 10334
+ 10332 10335
= 10336 1
+ 6536 6535
* 10329 3679
* 10327 3676
+ 10339 10340
+ 10338 10341
* 10067 3694
* 10065 3699
+ 10343 10344
+ 10342 10345
= 1 10346
= 10346 1
+ 1313 584
+ 1321 10345
= 10350 1398
= 10345 1
+ 1315 583
+ 1334 10344
= 10354 1419
= 10344 1
= 10344 3802
refl 583
law 10358
subst 10357 306 0 10098 10359
subst 10356 3725 72 3801 10360
subst 10356 72 0 1423 10361
refl 10353
law 10363
subst 10355 583 0 10362 10364
+ 1 10344
= 10345 10366
= 10343 1
= 10343 3864
refl 582
law 10370
subst 10369 309 1638 10117 10371
subst 10368 3815 1641 3863 10372
subst 10368 1641 1315 2233 10373
refl 584
law 10375
subst 10367 582 1315 10374 10376
subst 10352 10353 1414 10365 10377
subst 10352 1414 1315 1416 10378
refl 10349
law 10380
subst 10351 584 1315 10379 10381
+ 1 10345
= 10346 10383
= 10342 1
+ 0 423
+ 0 10341
= 10387 2
= 10341 1
+ 1289 422
+ 1320 10340
= 10391 1353
= 10340 1
= 10340 4005
= 10327 1
+ 1823 420
+ 1827 3683
= 10397 2482
refl 10396
law 10399
subst 10398 420 0 4031 10400
+ 1 3683
= 10327 10402
refl 421
law 10404
subst 10403 419 1823 4018 10405
subst 10395 10396 4721 10401 10406
subst 10395 4721 1823 4723 10407
refl 422
law 10409
subst 10394 421 1823 10408 10410
subst 10393 3999 3353 4004 10411
subst 10393 3353 1289 3425 10412
refl 10390
law 10414
subst 10392 422 1289 10413 10415
+ 1 10340
= 10341 10417
= 10339 1
= 10339 3927
= 10329 1
+ 0 416
+ 0 3677
= 10423 2
refl 10422
law 10425
subst 10424 416 2403 3982 10426
+ 1 3677
= 10329 10428
refl 417
law 10430
subst 10429 413 0 3944 10431
subst 10421 10422 4776 10427 10432
subst 10421 4776 2403 4777 10433
refl 418
law 10435
subst 10420 417 2403 10434 10436
subst 10419 3892 3189 3926 10437
subst 10419 3189 1289 3328 10438
refl 423
law 10440
subst 10418 418 1289 10439 10441
subst 10389 10390 1313 10416 10442
refl 10386
law 10444
subst 10388 423 1313 10443 10445
+ 1 10341
= 10342 10447
= 10338 1
+ 0 579
+ 0 6535
= 10451 2
refl 10450
law 10453
subst 10452 579 0 6651 10454
+ 1 6535
= 10338 10456
refl 580
law 10458
subst 10457 578 0 6632 10459
subst 10449 10450 1428 10455 10460
subst 10449 1428 0 1430 10461
refl 581
law 10463
subst 10448 580 0 10462 10464
subst 10385 10386 3882 10446 10465
subst 10385 3882 1313 3883 10466
refl 585
law 10468
subst 10384 581 1313 10467 10469
subst 10348 10349 1316 10382 10470
subst 10348 1316 1299 1409 10471
subst 10347 585 1299 10472 10469
+ 1299 576
+ 3001 10335
= 10475 3003
= 10335 1
+ 0 575
+ 0 10334
= 10479 2
= 10334 1
= 10334 3802
refl 575
law 10483
subst 10482 309 1638 10117 10484
subst 10481 4185 3010 4190 10485
subst 10481 3010 0 3012 10486
refl 10478
law 10488
subst 10480 575 0 10487 10489
+ 1 10334
= 10335 10491
= 10333 1
= 10333 3864
refl 573
law 10495
subst 10494 306 0 10098 10496
subst 10493 4203 3031 4208 10497
subst 10493 3031 0 3032 10498
refl 576
law 10500
subst 10492 573 0 10499 10501
subst 10477 10478 1428 10490 10502
subst 10477 1428 0 1430 10503
refl 10474
law 10505
subst 10476 576 0 10504 10506
+ 1 10335
= 10336 10508
= 10332 1
+ 4228 438
+ 4233 10331
= 10512 4285
= 10331 1
+ 1285 437
+ 1327 10330
= 10516 1351
= 10330 1
= 10330 4005
refl 437
law 10520
subst 10519 417 2403 10434 10521
subst 10518 4322 3190 4327 10522
subst 10518 3190 1292 3248 10523
refl 10515
law 10525
subst 10517 437 1292 10524 10526
+ 1 10330
= 10331 10528
= 10328 1
= 10328 3927
refl 436
law 10532
subst 10531 421 1823 10408 10533
subst 10530 4304 3352 4309 10534
subst 10530 3352 1285 3485 10535
refl 438
law 10537
subst 10529 436 1285 10536 10538
subst 10514 10515 4229 10527 10539
refl 10511
law 10541
subst 10513 438 4229 10540 10542
+ 1 10331
= 10332 10544
= 10326 1
+ 0 569
+ 0 6525
= 10548 2
refl 10547
law 10550
subst 10549 569 4228 6746 10551
+ 1 6525
= 10326 10553
refl 570
law 10555
subst 10554 567 0 6728 10556
subst 10546 10547 7230 10552 10557
subst 10546 7230 4228 7231 10558
refl 571
law 10560
subst 10545 570 4228 10559 10561
subst 10510 10511 4230 10543 10562
subst 10510 4230 1299 4290 10563
refl 577
law 10565
subst 10509 571 1299 10564 10566
subst 10337 10474 2995 10507 10567
subst 10337 2995 1299 2997 10568
subst 10337 1299 585 10473 10569
gen 10570
gen 10571
gen 10572
gen 10573
gen 10574
mp 591 10325 10575
intro 10576
+ 1232 1225
+ 10578 9541
+ 9529 1268
* 10580 5511
+ 9532 1255
* 10582 5514
+ 10581 10583
+ 10579 10584
= 10585 1
+ 1301 1300
+ 10587 9527
* 10582 5511
* 10580 5514
+ 10589 10590
+ 10588 10591
= 1 10592
= 10592 1
+ 3059 558
+ 3064 10591
= 10596 3144
= 10591 1
+ 1294 557
+ 1331 10590
= 10600 3090
= 10590 1
= 10590 5627
= 10580 1
= 10580 2361
refl 235
law 10606
subst 10605 112 0 9566 10607
subst 10604 5630 2320 5635 10608
subst 10604 2320 1637 2321 10609
refl 557
law 10611
subst 10603 235 1637 10610 10612
subst 10602 5608 1998 5626 10613
subst 10602 1998 1282 2199 10614
refl 10599
law 10616
subst 10601 557 1282 10615 10617
+ 1 10590
= 10591 10619
= 10589 1
= 10589 5675
= 10582 1
= 10582 1603
refl 239
law 10625
subst 10624 126 125 9591 10626
subst 10623 5681 5678 5686 10627
subst 10623 5678 125 5680 10628
refl 556
law 10630
subst 10622 239 125 10629 10631
subst 10621 5653 1704 5674 10632
subst 10621 1704 1294 1816 10633
refl 558
law 10635
subst 10620 556 1294 10634 10636
subst 10598 10599 3544 10618 10637
subst 10598 3544 3056 3545 10638
refl 10595
law 10640
subst 10597 558 3056 10639 10641
+ 1 10591
= 10592 10643
= 10588 1
+ 1313 554
+ 1321 9527
= 10647 1398
refl 10646
law 10649
subst 10648 554 4229 9768 10650
= 10588 9772
= 10587 1
+ 1289 550
+ 1320 1300
= 10655 1353
refl 10654
law 10657
subst 10656 550 1289 2979 10658
+ 1 1300
= 10587 10660
refl 551
law 10662
subst 10661 549 1289 2942 10663
subst 10653 10654 1313 10659 10664
refl 555
law 10666
subst 10652 551 1313 10665 10667
subst 10645 10646 6009 10651 10668
subst 10645 6009 3059 6026 10669
refl 559
law 10671
subst 10644 555 3059 10670 10672
subst 10594 10595 5529 10642 10673
subst 10594 5529 1299 5599 10674
subst 10593 559 1299 10675 10672
+ 4228 547
+ 4233 10584
= 10678 4285
= 10584 1
+ 1292 546
+ 1329 10583
= 10682 1662
= 10583 1
= 10583 5627
refl 546
law 10686
subst 10685 239 125 10629 10687
subst 10684 5803 1703 5808 10688
subst 10684 1703 1285 1972 10689
refl 10681
law 10691
subst 10683 546 1285 10690 10692
+ 1 10583
= 10584 10694
= 10581 1
= 10581 5675
refl 545
law 10698
subst 10697 235 1637 10610 10699
subst 10696 5821 1999 5826 10700
subst 10696 1999 1292 2032 10701
refl 547
law 10703
subst 10695 545 1292 10702 10704
subst 10680 10681 4295 10693 10705
subst 10680 4295 4229 4299 10706
refl 10677
law 10708
subst 10679 547 4229 10707 10709
+ 1 10584
= 10585 10711
= 10579 1
+ 3056 543
+ 3061 9541
= 10715 3129
refl 10714
law 10717
subst 10716 543 1313 9670 10718
= 10579 9674
= 10578 1
+ 1282 531
+ 1324 1225
= 10723 1349
refl 10722
law 10725
subst 10724 531 1294 3644 10726
+ 1 1225
= 10578 10728
refl 532
law 10730
subst 10729 529 1282 3623 10731
subst 10721 10722 3056 10727 10732
refl 544
law 10734
subst 10720 532 3056 10733 10735
subst 10713 10714 6161 10719 10736
subst 10713 6161 4228 6185 10737
refl 548
law 10739
subst 10712 544 4228 10738 10740
subst 10586 10677 4230 10710 10741
subst 10586 4230 1299 4290 10742
subst 10586 1299 559 10676 10743
gen 10744
gen 10745
gen 10746
gen 10747
gen 10748
mp 565 10577 10749
intro 10750
+ 3673 3670
+ 10752 9821
* 10580 5915
* 10582 5917
+ 10754 10755
+ 10753 10756
= 10757 1
+ 3705 3704
+ 10759 9811
* 10582 5915
* 10580 5917
+ 10761 10762
+ 10760 10763
= 1 10764
= 10764 1
+ 3059 520
+ 3064 10763
= 10768 3144
= 10763 1
+ 1294 519
+ 1331 10762
= 10772 3090
= 10762 1
= 10762 5959
refl 519
law 10776
subst 10775 235 1637 10610 10777
subst 10774 5940 1998 5958 10778
subst 10774 1998 1282 2199 10779
refl 10771
law 10781
subst 10773 519 1282 10780 10782
+ 1 10762
= 10763 10784
= 10761 1
= 10761 5991
refl 518
law 10788
subst 10787 239 125 10629 10789
subst 10786 5972 1704 5990 10790
subst 10786 1704 1294 1816 10791
refl 520
law 10793
subst 10785 518 1294 10792 10794
subst 10770 10771 3544 10783 10795
subst 10770 3544 3056 3545 10796
refl 10767
law 10798
subst 10769 520 3056 10797 10799
+ 1 10763
= 10764 10801
= 10760 1
+ 0 516
+ 0 9811
= 10805 2
refl 10804
law 10807
subst 10806 516 3059 10021 10808
= 10760 10025
= 10759 1
+ 0 512
+ 0 3704
= 10813 2
refl 10812
law 10815
subst 10814 512 0 4160 10816
+ 1 3704
= 10759 10818
refl 513
law 10820
subst 10819 511 0 4139 10821
subst 10811 10812 1428 10817 10822
subst 10811 1428 0 1430 10823
refl 517
law 10825
subst 10810 513 0 10824 10826
subst 10803 10804 5406 10809 10827
subst 10803 5406 3059 5407 10828
refl 521
law 10830
subst 10802 517 3059 10829 10831
subst 10766 10767 5529 10800 10832
subst 10766 5529 1299 5599 10833
subst 10765 521 1299 10834 10831
+ 4228 509
+ 4233 10756
= 10837 4285
= 10756 1
+ 1292 508
+ 1329 10755
= 10841 1662
= 10755 1
= 10755 5959
refl 508
law 10845
subst 10844 239 125 10629 10846
subst 10843 6120 1703 6125 10847
subst 10843 1703 1285 1972 10848
refl 10840
law 10850
subst 10842 508 1285 10849 10851
+ 1 10755
= 10756 10853
= 10754 1
= 10754 5991
refl 507
law 10857
subst 10856 235 1637 10610 10858
subst 10855 6138 1999 6143 10859
subst 10855 1999 1292 2032 10860
refl 509
law 10862
subst 10854 507 1292 10861 10863
subst 10839 10840 4295 10852 10864
subst 10839 4295 4229 4299 10865
refl 10836
law 10867
subst 10838 509 4229 10866 10868
+ 1 10756
= 10757 10870
= 10753 1
+ 4228 505
+ 4233 9821
= 10874 4285
refl 10873
law 10876
subst 10875 505 0 9924 10877
= 10753 9928
= 10752 1
+ 0 493
+ 0 3670
= 10882 2
refl 10881
law 10884
subst 10883 493 4228 4479 10885
+ 1 3670
= 10752 10887
refl 494
law 10889
subst 10888 491 0 4363 10890
subst 10880 10881 7230 10886 10891
subst 10880 7230 4228 7231 10892
refl 506
law 10894
subst 10879 494 4228 10893 10895
subst 10872 10873 4345 10878 10896
subst 10872 4345 4228 4347 10897
refl 510
law 10899
subst 10871 506 4228 10898 10900
subst 10758 10836 4230 10869 10901
subst 10758 4230 1299 4290 10902
subst 10758 1299 521 10835 10903
gen 10904
gen 10905
gen 10906
gen 10907
gen 10908
mp 527 10751 10909
intro 10910
+ 4514 4509
+ 10912 10075
+ 9529 4533
* 10914 5511
+ 9532 4529
* 10916 5514
+ 10915 10917
+ 10913 10918
= 10919 1
+ 4540 4539
+ 10921 10063
* 10916 5511
* 10914 5514
+ 10923 10924
+ 10922 10925
= 1 10926
= 10926 1
+ 3059 482
+ 3064 10925
= 10930 3144
= 10925 1
+ 1294 481
+ 1331 10924
= 10934 3090
= 10924 1
= 10924 5627
= 10914 1
= 10914 4674
refl 115
law 10940
subst 10939 112 0 9566 10941
subst 10938 6284 2320 6289 10942
subst 10938 2320 1637 2321 10943
refl 481
law 10945
subst 10937 115 1637 10944 10946
subst 10936 5608 1998 5626 10947
subst 10936 1998 1282 2199 10948
refl 10933
law 10950
subst 10935 481 1282 10949 10951
+ 1 10924
= 10925 10953
= 10923 1
= 10923 5675
= 10916 1
= 10916 4618
refl 129
law 10959
subst 10958 126 125 9591 10960
subst 10957 6309 5678 6314 10961
subst 10957 5678 125 5680 10962
refl 480
law 10964
subst 10956 129 125 10963 10965
subst 10955 5653 1704 5674 10966
subst 10955 1704 1294 1816 10967
refl 482
law 10969
subst 10954 480 1294 10968 10970
subst 10932 10933 3544 10952 10971
subst 10932 3544 3056 3545 10972
refl 10929
law 10974
subst 10931 482 3056 10973 10975
+ 1 10925
= 10926 10977
= 10922 1
+ 0 478
+ 0 10063
= 10981 2
refl 10980
law 10983
subst 10982 478 3059 10289 10984
= 10922 10293
= 10921 1
+ 0 474
+ 0 4539
= 10989 2
refl 10988
law 10991
subst 10990 474 0 4921 10992
+ 1 4539
= 10921 10994
refl 475
law 10996
subst 10995 473 0 4902 10997
subst 10987 10988 1428 10993 10998
subst 10987 1428 0 1430 10999
refl 479
law 11001
subst 10986 475 0 11000 11002
subst 10979 10980 5406 10985 11003
subst 10979 5406 3059 5407 11004
refl 483
law 11006
subst 10978 479 3059 11005 11007
subst 10928 10929 5529 10976 11008
subst 10928 5529 1299 5599 11009
subst 10927 483 1299 11010 11007
+ 4228 471
+ 4233 10918
= 11013 4285
= 10918 1
+ 1292 470
+ 1329 10917
= 11017 1662
= 10917 1
= 10917 5627
refl 470
law 11021
subst 11020 129 125 10963 11022
subst 11019 5803 1703 5808 11023
subst 11019 1703 1285 1972 11024
refl 11016
law 11026
subst 11018 470 1285 11025 11027
+ 1 10917
= 10918 11029
= 10915 1
= 10915 5675
refl 468
law 11033
subst 11032 115 1637 10944 11034
subst 11031 5821 1999 5826 11035
subst 11031 1999 1292 2032 11036
refl 471
law 11038
subst 11030 468 1292 11037 11039
subst 11015 11016 4295 11028 11040
subst 11015 4295 4229 4299 11041
refl 11012
law 11043
subst 11014 471 4229 11042 11044
+ 1 10918
= 10919 11046
= 10913 1
+ 4228 465
+ 4233 10075
= 11050 4285
refl 11049
law 11052
subst 11051 465 0 10192 11053
= 10913 10196
= 10912 1
+ 0 453
+ 0 4509
= 11058 2
refl 11057
law 11060
subst 11059 453 4228 5056 11061
+ 1 4509
= 10912 11063
refl 454
law 11065
subst 11064 451 0 5038 11066
subst 11056 11057 7230 11062 11067
subst 11056 7230 4228 7231 11068
refl 466
law 11070
subst 11055 454 4228 11069 11071
subst 11048 11049 4345 11054 11072
subst 11048 4345 4228 4347 11073
refl 472
law 11075
subst 11047 466 4228 11074 11076
subst 10920 11012 4230 11045 11077
subst 10920 4230 1299 4290 11078
subst 10920 1299 483 11011 11079
gen 11080
gen 11081
gen 11082
gen 11083
gen 11084
mp 489 10911 11085
intro 11086
+ 5085 5082
+ 11088 10341
* 10914 5915
* 10916 5917
+ 11090 11091
+ 11089 11092
= 11093 1
+ 5105 5104
+ 11095 10331
* 10916 5915
* 10914 5917
+ 11097 11098
+ 11096 11099
= 1 11100
= 11100 1
+ 3059 442
+ 3064 11099
= 11104 3144
= 11099 1
+ 1294 441
+ 1331 11098
= 11108 3090
= 11098 1
= 11098 5959
refl 441
law 11112
subst 11111 115 1637 10944 11113
subst 11110 5940 1998 5958 11114
subst 11110 1998 1282 2199 11115
refl 11107
law 11117
subst 11109 441 1282 11116 11118
+ 1 11098
= 11099 11120
= 11097 1
= 11097 5991
refl 440
law 11124
subst 11123 129 125 10963 11125
subst 11122 5972 1704 5990 11126
subst 11122 1704 1294 1816 11127
refl 442
law 11129
subst 11121 440 1294 11128 11130
subst 11106 11107 3544 11119 11131
subst 11106 3544 3056 3545 11132
refl 11103
law 11134
subst 11105 442 3056 11133 11135
+ 1 11099
= 11100 11137
= 11096 1
+ 1313 438
+ 1321 10331
= 11141 1398
refl 11140
law 11143
subst 11142 438 4229 10540 11144
= 11096 10544
= 11095 1
+ 1289 434
+ 1320 5104
= 11149 1353
refl 11148
law 11151
subst 11150 434 1289 5349 11152
+ 1 5104
= 11095 11154
refl 435
law 11156
subst 11155 433 1289 5330 11157
subst 11147 11148 1313 11153 11158
refl 439
law 11160
subst 11146 435 1313 11159 11161
subst 11139 11140 6009 11145 11162
subst 11139 6009 3059 6026 11163
refl 443
law 11165
subst 11138 439 3059 11164 11166
subst 11102 11103 5529 11136 11167
subst 11102 5529 1299 5599 11168
subst 11101 443 1299 11169 11166
+ 4228 431
+ 4233 11092
= 11172 4285
= 11092 1
+ 1292 430
+ 1329 11091
= 11176 1662
= 11091 1
= 11091 5959
refl 430
law 11180
subst 11179 129 125 10963 11181
subst 11178 6120 1703 6125 11182
subst 11178 1703 1285 1972 11183
refl 11175
law 11185
subst 11177 430 1285 11184 11186
+ 1 11091
= 11092 11188
= 11090 1
= 11090 5991
refl 427
law 11192
subst 11191 115 1637 10944 11193
subst 11190 6138 1999 6143 11194
subst 11190 1999 1292 2032 11195
refl 431
law 11197
subst 11189 427 1292 11196 11198
subst 11174 11175 4295 11187 11199
subst 11174 4295 4229 4299 11200
refl 11171
law 11202
subst 11173 431 4229 11201 11203
+ 1 11092
= 11093 11205
= 11089 1
+ 3056 423
+ 3061 10341
= 11209 3129
refl 11208
law 11211
subst 11210 423 1313 10443 11212
= 11089 10447
= 11088 1
+ 1282 409
+ 1324 5082
= 11217 1349
refl 11216
law 11219
subst 11218 409 1294 5480 11220
+ 1 5082
= 11088 11222
refl 410
law 11224
subst 11223 406 1282 5462 11225
subst 11215 11216 3056 11221 11226
refl 424
law 11228
subst 11214 410 3056 11227 11229
subst 11207 11208 6161 11213 11230
subst 11207 6161 4228 6185 11231
refl 432
law 11233
subst 11206 424 4228 11232 11234
subst 11094 11171 4230 11204 11235
subst 11094 4230 1299 4290 11236
subst 11094 1299 443 11170 11237
gen 11238
gen 11239
gen 11240
gen 11241
gen 11242
mp 449 11087 11243
intro 11244
+ 8509 8507
+ 7738 7737
* 11247 7733
+ 7734 7732
* 11249 7731
+ 11248 11250
+ 11246 11251
* 9530 6791
* 9533 6793
+ 11253 11254
+ 11252 11255
= 11256 1
+ 8520 8519
* 11249 7733
* 11247 7731
+ 11259 11260
+ 11258 11261
* 9533 6791
* 9530 6793
+ 11263 11264
+ 11262 11265
= 1 11266
= 11266 1
+ 1313 396
+ 1321 11265
= 11270 1398
= 11265 1
+ 1315 395
+ 1334 11264
= 11274 1419
= 11264 1
= 11264 6844
refl 395
law 11278
subst 11277 360 0 9571 11279
subst 11276 6819 72 6843 11280
subst 11276 72 0 1423 11281
refl 11273
law 11283
subst 11275 395 0 11282 11284
+ 1 11264
= 11265 11286
= 11263 1
= 11263 6876
refl 394
law 11290
subst 11289 362 1638 9596 11291
subst 11288 6857 1641 6875 11292
subst 11288 1641 1315 2233 11293
refl 396
law 11295
subst 11287 394 1315 11294 11296
subst 11272 11273 1414 11285 11297
subst 11272 1414 1315 1416 11298
refl 11269
law 11300
subst 11271 396 1315 11299 11301
+ 1 11265
= 11266 11303
= 11262 1
+ 1313 277
+ 1321 11261
= 11307 1398
= 11261 1
+ 0 276
+ 0 11260
= 11311 2
= 11260 1
= 11260 7868
= 11247 1
+ 0 274
+ 0 7737
= 11317 2
refl 11316
law 11319
subst 11318 274 0 7886 11320
+ 1 7737
= 11247 11322
refl 275
law 11324
subst 11323 273 0 7879 11325
subst 11315 11316 1428 11321 11326
subst 11315 1428 0 1430 11327
refl 276
law 11329
subst 11314 275 0 11328 11330
subst 11313 274 2596 7867 11331
subst 11313 2596 0 2597 11332
refl 11310
law 11334
subst 11312 276 0 11333 11335
+ 1 11260
= 11261 11337
= 11259 1
= 11259 7819
= 11249 1
+ 0 270
+ 0 7732
= 11343 2
refl 11342
law 11345
subst 11344 270 2404 7847 11346
+ 1 7732
= 11249 11348
refl 271
law 11350
subst 11349 268 0 7830 11351
subst 11341 11342 5223 11347 11352
subst 11341 5223 2404 5224 11353
refl 272
law 11355
subst 11340 271 2404 11354 11356
subst 11339 7806 2405 7818 11357
subst 11339 2405 0 2407 11358
refl 277
law 11360
subst 11338 272 0 11359 11361
subst 11309 11310 1428 11336 11362
subst 11309 1428 0 1430 11363
refl 11306
law 11365
subst 11308 277 0 11364 11366
+ 1 11261
= 11262 11368
= 11258 1
+ 1289 391
+ 1320 8519
= 11372 1353
refl 11371
law 11374
subst 11373 391 1289 8651 11375
+ 1 8519
= 11258 11377
refl 392
law 11379
subst 11378 390 1289 8632 11380
subst 11370 11371 1313 11376 11381
refl 393
law 11383
subst 11369 392 1313 11382 11384
subst 11305 11306 2392 11367 11385
subst 11305 2392 1313 2394 11386
refl 397
law 11388
subst 11304 393 1313 11387 11389
subst 11268 11269 1316 11302 11390
subst 11268 1316 1299 1409 11391
subst 11267 397 1299 11392 11389
+ 1299 388
+ 3001 11255
= 11395 3003
= 11255 1
+ 0 387
+ 0 11254
= 11399 2
= 11254 1
= 11254 6844
refl 387
law 11403
subst 11402 362 1638 9596 11404
subst 11401 7141 3010 7146 11405
subst 11401 3010 0 3012 11406
refl 11398
law 11408
subst 11400 387 0 11407 11409
+ 1 11254
= 11255 11411
= 11253 1
= 11253 6876
refl 386
law 11415
subst 11414 360 0 9571 11416
subst 11413 7159 3031 7164 11417
subst 11413 3031 0 3032 11418
refl 388
law 11420
subst 11412 386 0 11419 11421
subst 11397 11398 1428 11410 11422
subst 11397 1428 0 1430 11423
refl 11394
law 11425
subst 11396 388 0 11424 11426
+ 1 11255
= 11256 11428
= 11252 1
+ 3056 288
+ 3061 11251
= 11432 3129
= 11251 1
+ 0 287
+ 0 11250
= 11436 2
= 11250 1
= 11250 7868
refl 287
law 11440
subst 11439 271 2404 11354 11441
subst 11438 8030 3159 8035 11442
subst 11438 3159 3059 3520 11443
refl 11435
law 11445
subst 11437 287 3059 11444 11446
+ 1 11250
= 11251 11448
= 11248 1
= 11248 7819
refl 286
law 11452
subst 11451 275 0 11328 11453
subst 11450 268 72 7829 11454
subst 11450 72 0 1423 11455
refl 288
law 11457
subst 11449 286 0 11456 11458
subst 11434 11435 5406 11447 11459
subst 11434 5406 3059 5407 11460
refl 11431
law 11462
subst 11433 288 3059 11461 11463
+ 1 11251
= 11252 11465
= 11246 1
+ 1294 383
+ 1331 8507
= 11469 3090
refl 11468
law 11471
subst 11470 383 1282 8757 11472
+ 1 8507
= 11246 11474
refl 384
law 11476
subst 11475 381 1294 8739 11477
subst 11467 11468 3544 11473 11478
subst 11467 3544 3056 3545 11479
refl 385
law 11481
subst 11466 384 3056 11480 11482
subst 11430 11431 3060 11464 11483
subst 11430 3060 1299 3134 11484
refl 389
law 11486
subst 11429 385 1299 11485 11487
subst 11257 11394 2995 11427 11488
subst 11257 2995 1299 2997 11489
subst 11257 1299 397 11393 11490
gen 11491
gen 11492
gen 11493
gen 11494
gen 11495
mp 403 11245 11496
intro 11497
+ 8783 8781
+ 8121 8120
* 11500 8116
+ 8117 8115
* 11502 8114
+ 11501 11503
+ 11499 11504
* 9530 7306
* 9533 7308
+ 11506 11507
+ 11505 11508
= 11509 1
+ 8794 8793
* 11502 8116
* 11500 8114
+ 11512 11513
+ 11511 11514
* 9533 7306
* 9530 7308
+ 11516 11517
+ 11515 11518
= 1 11519
= 11519 1
+ 1313 372
+ 1321 11518
= 11523 1398
= 11518 1
+ 1315 371
+ 1334 11517
= 11527 1419
= 11517 1
= 11517 7347
refl 371
law 11531
subst 11530 360 0 9571 11532
subst 11529 7334 72 7346 11533
subst 11529 72 0 1423 11534
refl 11526
law 11536
subst 11528 371 0 11535 11537
+ 1 11517
= 11518 11539
= 11516 1
= 11516 7373
refl 370
law 11543
subst 11542 362 1638 9596 11544
subst 11541 7360 1641 7372 11545
subst 11541 1641 1315 2233 11546
refl 372
law 11548
subst 11540 370 1315 11547 11549
subst 11525 11526 1414 11538 11550
subst 11525 1414 1315 1416 11551
refl 11522
law 11553
subst 11524 372 1315 11552 11554
+ 1 11518
= 11519 11556
= 11515 1
+ 0 231
+ 0 11514
= 11560 2
= 11514 1
+ 1289 230
+ 1320 11513
= 11564 1353
= 11513 1
= 11513 8254
= 11500 1
+ 1823 228
+ 1827 8120
= 11570 2482
refl 11569
law 11572
subst 11571 228 0 8276 11573
+ 1 8120
= 11500 11575
refl 229
law 11577
subst 11576 227 1823 8265 11578
subst 11568 11569 4721 11574 11579
subst 11568 4721 1823 4723 11580
refl 230
law 11582
subst 11567 229 1823 11581 11583
subst 11566 8248 3353 8253 11584
subst 11566 3353 1289 3425 11585
refl 11563
law 11587
subst 11565 230 1289 11586 11588
+ 1 11513
= 11514 11590
= 11512 1
= 11512 8202
= 11502 1
+ 0 224
+ 0 8115
= 11596 2
refl 11595
law 11598
subst 11597 224 2403 8231 11599
+ 1 8115
= 11502 11601
refl 225
law 11603
subst 11602 222 0 8213 11604
subst 11594 11595 4776 11600 11605
subst 11594 4776 2403 4777 11606
refl 226
law 11608
subst 11593 225 2403 11607 11609
subst 11592 8189 3189 8201 11610
subst 11592 3189 1289 3328 11611
refl 231
law 11613
subst 11591 226 1289 11612 11614
subst 11562 11563 1313 11589 11615
refl 11559
law 11617
subst 11561 231 1313 11616 11618
+ 1 11514
= 11515 11620
= 11511 1
+ 0 367
+ 0 8793
= 11624 2
refl 11623
law 11626
subst 11625 367 0 8925 11627
+ 1 8793
= 11511 11629
refl 368
law 11631
subst 11630 366 0 8906 11632
subst 11622 11623 1428 11628 11633
subst 11622 1428 0 1430 11634
refl 369
law 11636
subst 11621 368 0 11635 11637
subst 11558 11559 3882 11619 11638
subst 11558 3882 1313 3883 11639
refl 373
law 11641
subst 11557 369 1313 11640 11642
subst 11521 11522 1316 11555 11643
subst 11521 1316 1299 1409 11644
subst 11520 373 1299 11645 11642
+ 1299 364
+ 3001 11508
= 11648 3003
= 11508 1
+ 0 363
+ 0 11507
= 11652 2
= 11507 1
= 11507 7347
refl 363
law 11656
subst 11655 362 1638 9596 11657
subst 11654 7586 3010 7591 11658
subst 11654 3010 0 3012 11659
refl 11651
law 11661
subst 11653 363 0 11660 11662
+ 1 11507
= 11508 11664
= 11506 1
= 11506 7373
refl 361
law 11668
subst 11667 360 0 9571 11669
subst 11666 7604 3031 7609 11670
subst 11666 3031 0 3032 11671
refl 364
law 11673
subst 11665 361 0 11672 11674
subst 11650 11651 1428 11663 11675
subst 11650 1428 0 1430 11676
refl 11647
law 11678
subst 11649 364 0 11677 11679
+ 1 11508
= 11509 11681
= 11505 1
+ 4228 248
+ 4233 11504
= 11685 4285
= 11504 1
+ 1285 247
+ 1327 11503
= 11689 1351
= 11503 1
= 11503 8254
refl 247
law 11693
subst 11692 225 2403 11607 11694
subst 11691 8426 3190 8431 11695
subst 11691 3190 1292 3248 11696
refl 11688
law 11698
subst 11690 247 1292 11697 11699
+ 1 11503
= 11504 11701
= 11501 1
= 11501 8202
refl 246
law 11705
subst 11704 229 1823 11581 11706
subst 11703 8408 3352 8413 11707
subst 11703 3352 1285 3485 11708
refl 248
law 11710
subst 11702 246 1285 11709 11711
subst 11687 11688 4229 11700 11712
refl 11684
law 11714
subst 11686 248 4229 11713 11715
+ 1 11504
= 11505 11717
= 11499 1
+ 4228 357
+ 4233 8781
= 11721 4285
refl 11720
law 11723
subst 11722 357 0 9032 11724
+ 1 8781
= 11499 11726
refl 358
law 11728
subst 11727 355 4228 9014 11729
subst 11719 11720 4345 11725 11730
subst 11719 4345 4228 4347 11731
refl 359
law 11733
subst 11718 358 4228 11732 11734
subst 11683 11684 4230 11716 11735
subst 11683 4230 1299 4290 11736
refl 365
law 11738
subst 11682 359 1299 11737 11739
subst 11510 11647 2995 11680 11740
subst 11510 2995 1299 2997 11741
subst 11510 1299 373 11646 11742
gen 11743
gen 11744
gen 11745
gen 11746
gen 11747
mp 379 11498 11748
intro 11749
+ 9059 9057
+ 6786 6785
* 11752 6781
+ 6782 6779
* 11754 6778
+ 11753 11755
+ 11751 11756
* 10065 6791
* 10067 6793
+ 11758 11759
+ 11757 11760
= 11761 1
+ 9068 9067
* 11754 6781
* 11752 6778
+ 11764 11765
+ 11763 11766
* 10067 6791
* 10065 6793
+ 11768 11769
+ 11767 11770
= 1 11771
= 11771 1
+ 1313 346
+ 1321 11770
= 11775 1398
= 11770 1
+ 1315 345
+ 1334 11769
= 11779 1419
= 11769 1
= 11769 6844
refl 345
law 11783
subst 11782 306 0 10098 11784
subst 11781 6819 72 6843 11785
subst 11781 72 0 1423 11786
refl 11778
law 11788
subst 11780 345 0 11787 11789
+ 1 11769
= 11770 11791
= 11768 1
= 11768 6876
refl 344
law 11795
subst 11794 309 1638 10117 11796
subst 11793 6857 1641 6875 11797
subst 11793 1641 1315 2233 11798
refl 346
law 11800
subst 11792 344 1315 11799 11801
subst 11777 11778 1414 11790 11802
subst 11777 1414 1315 1416 11803
refl 11774
law 11805
subst 11776 346 1315 11804 11806
+ 1 11770
= 11771 11808
= 11767 1
+ 0 175
+ 0 11766
= 11812 2
= 11766 1
+ 1289 174
+ 1320 11765
= 11816 1353
= 11765 1
= 11765 7004
= 11752 1
+ 2403 172
+ 1287 6785
= 11822 3935
refl 11821
law 11824
subst 11823 172 0 7026 11825
+ 1 6785
= 11752 11827
refl 173
law 11829
subst 11828 171 2403 7015 11830
subst 11820 11821 3930 11826 11831
subst 11820 3930 2403 3932 11832
refl 174
law 11834
subst 11819 173 2403 11833 11835
subst 11818 6998 3189 7003 11836
subst 11818 3189 1289 3328 11837
refl 11815
law 11839
subst 11817 174 1289 11838 11840
+ 1 11765
= 11766 11842
= 11764 1
= 11764 6932
= 11754 1
+ 0 168
+ 0 6779
= 11848 2
refl 11847
law 11850
subst 11849 168 1823 6981 11851
+ 1 6779
= 11754 11853
refl 169
law 11855
subst 11854 165 0 6943 11856
subst 11846 11847 4008 11852 11857
subst 11846 4008 1823 4009 11858
refl 170
law 11860
subst 11845 169 1823 11859 11861
subst 11844 6902 3353 6931 11862
subst 11844 3353 1289 3425 11863
refl 175
law 11865
subst 11843 170 1289 11864 11866
subst 11814 11815 1313 11841 11867
refl 11811
law 11869
subst 11813 175 1313 11868 11870
+ 1 11766
= 11767 11872
= 11763 1
+ 0 341
+ 0 9067
= 11876 2
refl 11875
law 11878
subst 11877 341 0 9171 11879
+ 1 9067
= 11763 11881
refl 342
law 11883
subst 11882 340 0 9152 11884
subst 11874 11875 1428 11880 11885
subst 11874 1428 0 1430 11886
refl 343
law 11888
subst 11873 342 0 11887 11889
subst 11810 11811 3882 11871 11890
subst 11810 3882 1313 3883 11891
refl 347
law 11893
subst 11809 343 1313 11892 11894
subst 11773 11774 1316 11807 11895
subst 11773 1316 1299 1409 11896
subst 11772 347 1299 11897 11894
+ 1299 338
+ 3001 11760
= 11900 3003
= 11760 1
+ 0 337
+ 0 11759
= 11904 2
= 11759 1
= 11759 6844
refl 337
law 11908
subst 11907 309 1638 10117 11909
subst 11906 7141 3010 7146 11910
subst 11906 3010 0 3012 11911
refl 11903
law 11913
subst 11905 337 0 11912 11914
+ 1 11759
= 11760 11916
= 11758 1
= 11758 6876
refl 335
law 11920
subst 11919 306 0 10098 11921
subst 11918 7159 3031 7164 11922
subst 11918 3031 0 3032 11923
refl 338
law 11925
subst 11917 335 0 11924 11926
subst 11902 11903 1428 11915 11927
subst 11902 1428 0 1430 11928
refl 11899
law 11930
subst 11901 338 0 11929 11931
+ 1 11760
= 11761 11933
= 11757 1
+ 4228 196
+ 4233 11756
= 11937 4285
= 11756 1
+ 1292 195
+ 1329 11755
= 11941 1662
= 11755 1
= 11755 7004
refl 195
law 11945
subst 11944 169 1823 11859 11946
subst 11943 7208 3352 7213 11947
subst 11943 3352 1285 3485 11948
refl 11940
law 11950
subst 11942 195 1285 11949 11951
+ 1 11755
= 11756 11953
= 11753 1
= 11753 6932
refl 194
law 11957
subst 11956 173 2403 11833 11958
subst 11955 7190 3190 7195 11959
subst 11955 3190 1292 3248 11960
refl 196
law 11962
subst 11954 194 1292 11961 11963
subst 11939 11940 4295 11952 11964
subst 11939 4295 4229 4299 11965
refl 11936
law 11967
subst 11938 196 4229 11966 11968
+ 1 11756
= 11757 11970
= 11751 1
+ 4228 331
+ 4233 9057
= 11974 4285
refl 11973
law 11976
subst 11975 331 0 9266 11977
+ 1 9057
= 11751 11979
refl 332
law 11981
subst 11980 329 4228 9248 11982
subst 11972 11973 4345 11978 11983
subst 11972 4345 4228 4347 11984
refl 333
law 11986
subst 11971 332 4228 11985 11987
subst 11935 11936 4230 11969 11988
subst 11935 4230 1299 4290 11989
refl 339
law 11991
subst 11934 333 1299 11990 11992
subst 11762 11899 2995 11932 11993
subst 11762 2995 1299 2997 11994
subst 11762 1299 347 11898 11995
gen 11996
gen 11997
gen 11998
gen 11999
gen 12000
mp 353 11750 12001
intro 12002
+ 9293 9291
+ 7301 7300
* 12005 7296
+ 7297 7295
* 12007 7294
+ 12006 12008
+ 12004 12009
* 10065 7306
* 10067 7308
+ 12011 12012
+ 12010 12013
= 12014 1
+ 9302 9301
* 12007 7296
* 12005 7294
+ 12017 12018
+ 12016 12019
* 10067 7306
* 10065 7308
+ 12021 12022
+ 12020 12023
= 1 12024
= 12024 1
+ 1313 320
+ 1321 12023
= 12028 1398
= 12023 1
+ 1315 319
+ 1334 12022
= 12032 1419
= 12022 1
= 12022 7347
refl 319
law 12036
subst 12035 306 0 10098 12037
subst 12034 7334 72 7346 12038
subst 12034 72 0 1423 12039
refl 12031
law 12041
subst 12033 319 0 12040 12042
+ 1 12022
= 12023 12044
= 12021 1
= 12021 7373
refl 318
law 12048
subst 12047 309 1638 10117 12049
subst 12046 7360 1641 7372 12050
subst 12046 1641 1315 2233 12051
refl 320
law 12053
subst 12045 318 1315 12052 12054
subst 12030 12031 1414 12043 12055
subst 12030 1414 1315 1416 12056
refl 12027
law 12058
subst 12029 320 1315 12057 12059
+ 1 12023
= 12024 12061
= 12020 1
+ 1313 109
+ 1321 12019
= 12065 1398
= 12019 1
+ 0 108
+ 0 12018
= 12069 2
= 12018 1
= 12018 7469
= 12005 1
+ 2404 106
+ 2409 7300
= 12075 2454
refl 12074
law 12077
subst 12076 106 0 7491 12078
+ 1 7300
= 12005 12080
refl 107
law 12082
subst 12081 105 2404 7480 12083
subst 12073 12074 2449 12079 12084
subst 12073 2449 2404 2451 12085
refl 108
law 12087
subst 12072 107 2404 12086 12088
subst 12071 7463 2405 7468 12089
subst 12071 2405 0 2407 12090
refl 12068
law 12092
subst 12070 108 0 12091 12093
+ 1 12018
= 12019 12095
= 12017 1
= 12017 7415
= 12007 1
+ 0 102
+ 0 7295
= 12101 2
refl 12100
law 12103
subst 12102 102 0 7446 12104
+ 1 7295
= 12007 12106
refl 103
law 12108
subst 12107 97 0 7422 12109
subst 12099 12100 1428 12105 12110
subst 12099 1428 0 1430 12111
refl 104
law 12113
subst 12098 103 0 12112 12114
subst 12097 97 2596 7414 12115
subst 12097 2596 0 2597 12116
refl 109
law 12118
subst 12096 104 0 12117 12119
subst 12067 12068 1428 12094 12120
subst 12067 1428 0 1430 12121
refl 12064
law 12123
subst 12066 109 0 12122 12124
+ 1 12019
= 12020 12126
= 12016 1
+ 1289 315
+ 1320 9301
= 12130 1353
refl 12129
law 12132
subst 12131 315 1289 9405 12133
+ 1 9301
= 12016 12135
refl 316
law 12137
subst 12136 314 1289 9386 12138
subst 12128 12129 1313 12134 12139
refl 317
law 12141
subst 12127 316 1313 12140 12142
subst 12063 12064 2392 12125 12143
subst 12063 2392 1313 2394 12144
refl 321
law 12146
subst 12062 317 1313 12145 12147
subst 12026 12027 1316 12060 12148
subst 12026 1316 1299 1409 12149
subst 12025 321 1299 12150 12147
+ 1299 312
+ 3001 12013
= 12153 3003
= 12013 1
+ 0 311
+ 0 12012
= 12157 2
= 12012 1
= 12012 7347
refl 311
law 12161
subst 12160 309 1638 10117 12162
subst 12159 7586 3010 7591 12163
subst 12159 3010 0 3012 12164
refl 12156
law 12166
subst 12158 311 0 12165 12167
+ 1 12012
= 12013 12169
= 12011 1
= 12011 7373
refl 308
law 12173
subst 12172 306 0 10098 12174
subst 12171 7604 3031 7609 12175
subst 12171 3031 0 3032 12176
refl 312
law 12178
subst 12170 308 0 12177 12179
subst 12155 12156 1428 12168 12180
subst 12155 1428 0 1430 12181
refl 12152
law 12183
subst 12154 312 0 12182 12184
+ 1 12013
= 12014 12186
= 12010 1
+ 3056 144
+ 3061 12009
= 12190 3129
= 12009 1
+ 3059 143
+ 3064 12008
= 12194 3144
= 12008 1
= 12008 7469
refl 143
law 12198
subst 12197 103 0 12112 12199
subst 12196 106 72 7490 12200
subst 12196 72 0 1423 12201
refl 12193
law 12203
subst 12195 143 0 12202 12204
+ 1 12008
= 12009 12206
= 12006 1
= 12006 7415
refl 142
law 12210
subst 12209 107 2404 12086 12211
subst 12208 7635 3159 7640 12212
subst 12208 3159 3059 3520 12213
refl 144
law 12215
subst 12207 142 3059 12214 12216
subst 12192 12193 3139 12205 12217
subst 12192 3139 3059 3141 12218
refl 12189
law 12220
subst 12191 144 3059 12219 12221
+ 1 12009
= 12010 12223
= 12004 1
+ 1294 303
+ 1331 9291
= 12227 3090
refl 12226
law 12229
subst 12228 303 1282 9499 12230
+ 1 9291
= 12004 12232
refl 304
law 12234
subst 12233 301 1294 9481 12235
subst 12225 12226 3544 12231 12236
subst 12225 3544 3056 3545 12237
refl 305
law 12239
subst 12224 304 3056 12238 12240
subst 12188 12189 3060 12222 12241
subst 12188 3060 1299 3134 12242
refl 313
law 12244
subst 12187 305 1299 12243 12245
subst 12015 12152 2995 12185 12246
subst 12015 2995 1299 2997 12247
subst 12015 1299 321 12151 12248
gen 12249
gen 12250
gen 12251
gen 12252
gen 12253
mp 327 12003 12254
intro 12255
+ 6775 6772
+ 12257 11261
* 10580 8512
* 10582 8514
+ 12259 12260
+ 12258 12261
= 12262 1
+ 6799 6798
+ 12264 11251
* 10582 8512
* 10580 8514
+ 12266 12267
+ 12265 12268
= 1 12269
= 12269 1
+ 3059 292
+ 3064 12268
= 12273 3144
= 12268 1
+ 1294 291
+ 1331 12267
= 12277 3090
= 12267 1
= 12267 8550
refl 291
law 12281
subst 12280 235 1637 10610 12282
subst 12279 8537 1998 8549 12283
subst 12279 1998 1282 2199 12284
refl 12276
law 12286
subst 12278 291 1282 12285 12287
+ 1 12267
= 12268 12289
= 12266 1
= 12266 8576
refl 290
law 12293
subst 12292 239 125 10629 12294
subst 12291 8563 1704 8575 12295
subst 12291 1704 1294 1816 12296
refl 292
law 12298
subst 12290 290 1294 12297 12299
subst 12275 12276 3544 12288 12300
subst 12275 3544 3056 3545 12301
refl 12272
law 12303
subst 12274 292 3056 12302 12304
+ 1 12268
= 12269 12306
= 12265 1
+ 0 288
+ 0 11251
= 12310 2
refl 12309
law 12312
subst 12311 288 3059 11461 12313
= 12265 11465
= 12264 1
+ 0 284
+ 0 6798
= 12318 2
refl 12317
law 12320
subst 12319 284 0 7116 12321
+ 1 6798
= 12264 12323
refl 285
law 12325
subst 12324 283 0 7097 12326
subst 12316 12317 1428 12322 12327
subst 12316 1428 0 1430 12328
refl 289
law 12330
subst 12315 285 0 12329 12331
subst 12308 12309 5406 12314 12332
subst 12308 5406 3059 5407 12333
refl 293
law 12335
subst 12307 289 3059 12334 12336
subst 12271 12272 5529 12305 12337
subst 12271 5529 1299 5599 12338
subst 12270 293 1299 12339 12336
+ 4228 281
+ 4233 12261
= 12342 4285
= 12261 1
+ 1292 280
+ 1329 12260
= 12346 1662
= 12260 1
= 12260 8550
refl 280
law 12350
subst 12349 239 125 10629 12351
subst 12348 8675 1703 8680 12352
subst 12348 1703 1285 1972 12353
refl 12345
law 12355
subst 12347 280 1285 12354 12356
+ 1 12260
= 12261 12358
= 12259 1
= 12259 8576
refl 279
law 12362
subst 12361 235 1637 10610 12363
subst 12360 8693 1999 8698 12364
subst 12360 1999 1292 2032 12365
refl 281
law 12367
subst 12359 279 1292 12366 12368
subst 12344 12345 4295 12357 12369
subst 12344 4295 4229 4299 12370
refl 12341
law 12372
subst 12343 281 4229 12371 12373
+ 1 12261
= 12262 12375
= 12258 1
+ 4228 277
+ 4233 11261
= 12379 4285
refl 12378
law 12381
subst 12380 277 0 11364 12382
= 12258 11368
= 12257 1
+ 4228 265
+ 4233 6772
= 12387 4285
refl 12386
law 12389
subst 12388 265 0 7265 12390
+ 1 6772
= 12257 12392
refl 266
law 12394
subst 12393 262 4228 7247 12395
subst 12385 12386 4345 12391 12396
subst 12385 4345 4228 4347 12397
refl 278
law 12399
subst 12384 266 4228 12398 12400
subst 12377 12378 4345 12383 12401
subst 12377 4345 4228 4347 12402
refl 282
law 12404
subst 12376 278 4228 12403 12405
subst 12263 12341 4230 12374 12406
subst 12263 4230 1299 4290 12407
subst 12263 1299 293 12340 12408
gen 12409
gen 12410
gen 12411
gen 12412
gen 12413
mp 299 12256 12414
intro 12415
+ 7292 7290
+ 12417 11514
* 10580 8786
* 10582 8788
+ 12419 12420
+ 12418 12421
= 12422 1
+ 7314 7313
+ 12424 11504
* 10582 8786
* 10580 8788
+ 12426 12427
+ 12425 12428
= 1 12429
= 12429 1
+ 3059 252
+ 3064 12428
= 12433 3144
= 12428 1
+ 1294 251
+ 1331 12427
= 12437 3090
= 12427 1
= 12427 8824
refl 251
law 12441
subst 12440 235 1637 10610 12442
subst 12439 8811 1998 8823 12443
subst 12439 1998 1282 2199 12444
refl 12436
law 12446
subst 12438 251 1282 12445 12447
+ 1 12427
= 12428 12449
= 12426 1
= 12426 8850
refl 250
law 12453
subst 12452 239 125 10629 12454
subst 12451 8837 1704 8849 12455
subst 12451 1704 1294 1816 12456
refl 252
law 12458
subst 12450 250 1294 12457 12459
subst 12435 12436 3544 12448 12460
subst 12435 3544 3056 3545 12461
refl 12432
law 12463
subst 12434 252 3056 12462 12464
+ 1 12428
= 12429 12466
= 12425 1
+ 1313 248
+ 1321 11504
= 12470 1398
refl 12469
law 12472
subst 12471 248 4229 11713 12473
= 12425 11717
= 12424 1
+ 1289 244
+ 1320 7313
= 12478 1353
refl 12477
law 12480
subst 12479 244 1289 7562 12481
+ 1 7313
= 12424 12483
refl 245
law 12485
subst 12484 243 1289 7543 12486
subst 12476 12477 1313 12482 12487
refl 249
law 12489
subst 12475 245 1313 12488 12490
subst 12468 12469 6009 12474 12491
subst 12468 6009 3059 6026 12492
refl 253
law 12494
subst 12467 249 3059 12493 12495
subst 12431 12432 5529 12465 12496
subst 12431 5529 1299 5599 12497
subst 12430 253 1299 12498 12495
+ 4228 241
+ 4233 12421
= 12501 4285
= 12421 1
+ 1292 240
+ 1329 12420
= 12505 1662
= 12420 1
= 12420 8824
refl 240
law 12509
subst 12508 239 125 10629 12510
subst 12507 8950 1703 8955 12511
subst 12507 1703 1285 1972 12512
refl 12504
law 12514
subst 12506 240 1285 12513 12515
+ 1 12420
= 12421 12517
= 12419 1
= 12419 8850
refl 236
law 12521
subst 12520 235 1637 10610 12522
subst 12519 8968 1999 8973 12523
subst 12519 1999 1292 2032 12524
refl 241
law 12526
subst 12518 236 1292 12525 12527
subst 12503 12504 4295 12516 12528
subst 12503 4295 4229 4299 12529
refl 12500
law 12531
subst 12502 241 4229 12530 12532
+ 1 12421
= 12422 12534
= 12418 1
+ 3056 231
+ 3061 11514
= 12538 3129
refl 12537
law 12540
subst 12539 231 1313 11616 12541
= 12418 11620
= 12417 1
+ 1294 219
+ 1331 7290
= 12546 3090
refl 12545
law 12548
subst 12547 219 1282 7703 12549
+ 1 7290
= 12417 12551
refl 220
law 12553
subst 12552 214 1294 7685 12554
subst 12544 12545 3544 12550 12555
subst 12544 3544 3056 3545 12556
refl 232
law 12558
subst 12543 220 3056 12557 12559
subst 12536 12537 6161 12542 12560
subst 12536 6161 4228 6185 12561
refl 242
law 12563
subst 12535 232 4228 12562 12564
subst 12423 12500 4230 12533 12565
subst 12423 4230 1299 4290 12566
subst 12423 1299 253 12499 12567
gen 12568
gen 12569
gen 12570
gen 12571
gen 12572
mp 259 12416 12573
intro 12574
+ 7729 7727
+ 12576 11766
* 10914 8512
* 10916 8514
+ 12578 12579
+ 12577 12580
= 12581 1
+ 7749 7748
+ 12583 11756
* 10916 8512
* 10914 8514
+ 12585 12586
+ 12584 12587
= 1 12588
= 12588 1
+ 3059 200
+ 3064 12587
= 12592 3144
= 12587 1
+ 1294 199
+ 1331 12586
= 12596 3090
= 12586 1
= 12586 8550
refl 199
law 12600
subst 12599 115 1637 10944 12601
subst 12598 8537 1998 8549 12602
subst 12598 1998 1282 2199 12603
refl 12595
law 12605
subst 12597 199 1282 12604 12606
+ 1 12586
= 12587 12608
= 12585 1
= 12585 8576
refl 198
law 12612
subst 12611 129 125 10963 12613
subst 12610 8563 1704 8575 12614
subst 12610 1704 1294 1816 12615
refl 200
law 12617
subst 12609 198 1294 12616 12618
subst 12594 12595 3544 12607 12619
subst 12594 3544 3056 3545 12620
refl 12591
law 12622
subst 12593 200 3056 12621 12623
+ 1 12587
= 12588 12625
= 12584 1
+ 1313 196
+ 1321 11756
= 12629 1398
refl 12628
law 12631
subst 12630 196 4229 11966 12632
= 12584 11970
= 12583 1
+ 1289 192
+ 1320 7748
= 12637 1353
refl 12636
law 12639
subst 12638 192 1289 7957 12640
+ 1 7748
= 12583 12642
refl 193
law 12644
subst 12643 191 1289 7938 12645
subst 12635 12636 1313 12641 12646
refl 197
law 12648
subst 12634 193 1313 12647 12649
subst 12627 12628 6009 12633 12650
subst 12627 6009 3059 6026 12651
refl 201
law 12653
subst 12626 197 3059 12652 12654
subst 12590 12591 5529 12624 12655
subst 12590 5529 1299 5599 12656
subst 12589 201 1299 12657 12654
+ 4228 189
+ 4233 12580
= 12660 4285
= 12580 1
+ 1292 188
+ 1329 12579
= 12664 1662
= 12579 1
= 12579 8550
refl 188
law 12668
subst 12667 129 125 10963 12669
subst 12666 8675 1703 8680 12670
subst 12666 1703 1285 1972 12671
refl 12663
law 12673
subst 12665 188 1285 12672 12674
+ 1 12579
= 12580 12676
= 12578 1
= 12578 8576
refl 183
law 12680
subst 12679 115 1637 10944 12681
subst 12678 8693 1999 8698 12682
subst 12678 1999 1292 2032 12683
refl 189
law 12685
subst 12677 183 1292 12684 12686
subst 12662 12663 4295 12675 12687
subst 12662 4295 4229 4299 12688
refl 12659
law 12690
subst 12661 189 4229 12689 12691
+ 1 12580
= 12581 12693
= 12577 1
+ 3056 175
+ 3061 11766
= 12697 3129
refl 12696
law 12699
subst 12698 175 1313 11868 12700
= 12577 11872
= 12576 1
+ 1294 161
+ 1331 7727
= 12705 3090
refl 12704
law 12707
subst 12706 161 1282 8086 12708
+ 1 7727
= 12576 12710
refl 162
law 12712
subst 12711 158 1294 8068 12713
subst 12703 12704 3544 12709 12714
subst 12703 3544 3056 3545 12715
refl 176
law 12717
subst 12702 162 3056 12716 12718
subst 12695 12696 6161 12701 12719
subst 12695 6161 4228 6185 12720
refl 190
law 12722
subst 12694 176 4228 12721 12723
subst 12582 12659 4230 12692 12724
subst 12582 4230 1299 4290 12725
subst 12582 1299 201 12658 12726
gen 12727
gen 12728
gen 12729
gen 12730
gen 12731
mp 207 12575 12732
intro 12733
+ 8112 8110
+ 12735 12019
* 10914 8786
* 10916 8788
+ 12737 12738
+ 12736 12739
= 12740 1
+ 8132 8131
+ 12742 12009
* 10916 8786
* 10914 8788
+ 12744 12745
+ 12743 12746
= 1 12747
= 12747 1
+ 3059 148
+ 3064 12746
= 12751 3144
= 12746 1
+ 1294 147
+ 1331 12745
= 12755 3090
= 12745 1
= 12745 8824
refl 147
law 12759
subst 12758 115 1637 10944 12760
subst 12757 8811 1998 8823 12761
subst 12757 1998 1282 2199 12762
refl 12754
law 12764
subst 12756 147 1282 12763 12765
+ 1 12745
= 12746 12767
= 12744 1
= 12744 8850
refl 146
law 12771
subst 12770 129 125 10963 12772
subst 12769 8837 1704 8849 12773
subst 12769 1704 1294 1816 12774
refl 148
law 12776
subst 12768 146 1294 12775 12777
subst 12753 12754 3544 12766 12778
subst 12753 3544 3056 3545 12779
refl 12750
law 12781
subst 12752 148 3056 12780 12782
+ 1 12746
= 12747 12784
= 12743 1
+ 0 144
+ 0 12009
= 12788 2
refl 12787
law 12790
subst 12789 144 3059 12219 12791
= 12743 12223
= 12742 1
+ 0 140
+ 0 8131
= 12796 2
refl 12795
law 12798
subst 12797 140 0 8346 12799
+ 1 8131
= 12742 12801
refl 141
law 12803
subst 12802 139 0 8327 12804
subst 12794 12795 1428 12800 12805
subst 12794 1428 0 1430 12806
refl 145
law 12808
subst 12793 141 0 12807 12809
subst 12786 12787 5406 12792 12810
subst 12786 5406 3059 5407 12811
refl 149
law 12813
subst 12785 145 3059 12812 12814
subst 12749 12750 5529 12783 12815
subst 12749 5529 1299 5599 12816
subst 12748 149 1299 12817 12814
+ 4228 137
+ 4233 12739
= 12820 4285
= 12739 1
+ 1292 136
+ 1329 12738
= 12824 1662
= 12738 1
= 12738 8824
refl 136
law 12828
subst 12827 129 125 10963 12829
subst 12826 8950 1703 8955 12830
subst 12826 1703 1285 1972 12831
refl 12823
law 12833
subst 12825 136 1285 12832 12834
+ 1 12738
= 12739 12836
= 12737 1
= 12737 8850
refl 124
law 12840
subst 12839 115 1637 10944 12841
subst 12838 8968 1999 8973 12842
subst 12838 1999 1292 2032 12843
refl 137
law 12845
subst 12837 124 1292 12844 12846
subst 12822 12823 4295 12835 12847
subst 12822 4295 4229 4299 12848
refl 12819
law 12850
subst 12821 137 4229 12849 12851
+ 1 12739
= 12740 12853
= 12736 1
+ 4228 109
+ 4233 12019
= 12857 4285
refl 12856
law 12859
subst 12858 109 0 12122 12860
= 12736 12126
= 12735 1
+ 4228 90
+ 4233 8110
= 12865 4285
refl 12864
law 12867
subst 12866 90 0 8482 12868
+ 1 8110
= 12735 12870
refl 91
law 12872
subst 12871 82 4228 8464 12873
subst 12863 12864 4345 12869 12874
subst 12863 4345 4228 4347 12875
refl 110
law 12877
subst 12862 91 4228 12876 12878
subst 12855 12856 4345 12861 12879
subst 12855 4345 4228 4347 12880
refl 138
law 12882
subst 12854 110 4228 12881 12883
subst 12741 12819 4230 12852 12884
subst 12741 4230 1299 4290 12885
subst 12741 1299 149 12818 12886
gen 12887
gen 12888
gen 12889
gen 12890
gen 12891
mp 155 12734 12892
intro 12893
s 1
* 50 12895
* 5 12895
* 17 12897
= 12896 12898
imp 65 12899
all 12900
* 40 0
* 5 1471
= 12902 12903
ind 65
* 50 0
= 12906 1
= 0 1
= 77 51
= 1 99
mul0 1
law 12911
refl 1471
law 12913
subst 12910 1471 0 12912 12914
refl 99
law 12916
subst 12909 0 1471 12915 12917
= 1 77
subst 12919 99 0 2420 12917
subst 12908 99 12903 12918 12920
mul0 40
law 12922
subst 12907 0 12903 12921 12923
mp 12904 12905 12924
* 1217 6
= 12926 1
+ 63 50
* 1217 5
+ 12929 1217
= 12930 1
+ 64 50
* 70 50
+ 12933 1217
= 12934 1
+ 40 5
* 17 12936
+ 50 17
* 70 12938
= 12939 1479
* 17 6
= 1 12941
mulS 5 1
law 12943
refl 12897
law 12945
subst 12942 12897 12936 12944 12946
refl 12937
law 12948
subst 12940 12936 12897 12947 12949
= 1 12939
+ 50 1
* 70 12952
+ 12933 1479
= 12953 12954
spec 2532 40 2533
spec 12955 5 12956
subst 12951 12937 12932 12957 12949
subst 12935 12937 12898 12950 12958
= 12930 1584
refl 12928
law 12961
subst 12960 63 64 1119 12962
subst 12931 12932 12898 12959 12963
mulS 50 1
law 12965
subst 12927 12928 12898 12964 12966
intro 12967
gen 12968
mp 12901 12925 12969
gen 12970
gen 12971
mp 68 12894 12972
intro 12973
+ 70 17
* 12975 5
= 12976 1
* 1 18
* 5 12975
= 12979 1
+ 1467 45
+ 94 1569
= 12982 1
+ 51 45
+ 1259 1569
+ 1259 1
= 12985 12986
spec 47 1 1119
spec 46 5 12988
refl 12984
law 12990
subst 12987 45 40 12989 12991
+ 1 1569
= 12982 12993
spec 46 17 12988
refl 12981
law 12996
subst 12994 1467 51 12995 12997
subst 12983 12984 58 12992 12998
+ 70 1
* 5 13000
+ 94 40
= 13001 13002
spec 55 1 1119
spec 54 17 13004
spec 13003 5 13005
subst 12980 12981 58 12999 13006
* 12975 1
* 1 12975
= 13008 13009
spec 47 18 1119
spec 13010 1 13011
subst 12977 12978 58 13007 13012
gen 13013
gen 13014
gen 13015
mp 62 12974 13016
intro 13017
+ 5 12895
* 17 13019
* 17 12895
+ 50 13021
= 13020 13022
imp 53 13023
all 13024
+ 1 0
* 5 13026
+ 40 99
= 13027 13028
ind 53
+ 5 0
* 17 13031
= 13032 1
= 50 1
+ 40 0
+ 50 0
= 13036 12952
refl 13035
law 13038
subst 13037 0 99 12920 13039
= 1 13036
add0 40
law 13042
subst 13041 13035 40 13043 13039
subst 13034 13035 13028 13040 13044
= 13032 51
add0 1
law 13047
refl 13027
law 13049
subst 13046 13026 1 13048 13050
subst 13033 40 13028 13045 13051
mp 13029 13030 13052
+ 17 6
* 70 13054
= 13055 1
* 17 9
s 18
* 70 13058
= 13059 1
+ 49 17
* 70 18
+ 13062 70
= 13063 1
+ 52 17
+ 1217 1259
+ 13066 70
= 13067 1
+ 51 17
+ 50 13069
+ 1259 70
+ 1217 13071
+ 1217 1
= 13072 13073
* 70 6
= 1 13075
mulS 17 1
law 13077
refl 13021
law 13079
subst 13076 13021 13069 13078 13080
refl 13070
law 13082
subst 13074 13069 13021 13081 13083
+ 13066 1
+ 1217 12986
= 13085 13086
+ 71 5
+ 13088 1
+ 71 8
= 13089 13090
all 13091
spec 23 50 1119
spec 13092 51 13093
spec 13087 17 13094
subst 13068 13070 13022 13084 13095
+ 1 70
= 13063 13097
refl 13061
law 13099
subst 13098 49 52 1119 13100
subst 13064 13065 13022 13096 13101
mulS 17 8
law 13103
subst 13060 13061 13022 13102 13104
= 13055 1479
addS 5 1
law 13107
refl 13020
law 13109
subst 13106 13019 9 13108 13110
subst 13056 13057 13022 13105 13111
intro 13112
gen 13113
mp 13025 13053 13114
gen 13115
gen 13116
mp 56 13018 13117
intro 13118
* 12895 5
= 12897 13120
imp 46 13121
all 13122
= 1471 36
ind 46
= 99 1
= 1 76
refl 36
law 13128
subst 13127 36 0 1439 13129
subst 13126 0 36 13130 12912
mp 13124 13125 13131
= 12941 1
= 12938 1
+ 45 5
* 6 17
= 1 13136
spec 43 1 1119
spec 42 5 13138
refl 13120
law 13140
subst 13137 13120 13135 13139 13141
+ 1 17
= 12938 13143
refl 12936
law 13145
subst 13144 40 45 1119 13146
subst 13134 13135 13120 13142 13147
subst 13133 12936 13120 13148 12944
intro 13149
gen 13150
mp 13123 13132 13151
gen 13152
mp 48 13119 13153
intro 13154
* 6 12895
+ 12897 12895
= 13156 13157
imp 42 13158
all 13159
* 12895 0
+ 1471 0
= 13161 13162
ind 42
* 6 0
= 13165 1
+ 99 0
= 1 13167
add0 1471
law 13169
refl 13162
law 13171
subst 13168 13162 1471 13170 13172
subst 12908 1471 13162 13173 12915
mul0 12895
law 13175
subst 13166 0 13162 13174 13176
mp 13163 13164 13177
s 17
* 13179 6
= 13180 1
+ 39 6
* 13179 5
+ 13183 13179
= 13184 1
+ 41 6
+ 50 5
+ 13187 13179
= 13188 1
+ 41 5
s 13190
+ 13187 17
s 13192
= 13193 1
+ 12936 1
s 13195
+ 12938 5
s 13197
= 13198 1
+ 12936 12895
+ 12938 6
+ 1 6
= 13201 13202
refl 13200
law 13204
subst 13203 12936 12897 12947 13205
= 1 13201
addS 12936 1
law 13208
subst 13207 13200 13196 13209 13205
subst 13199 13200 13157 13206 13210
= 13193 12895
+ 13187 1
+ 12952 5
= 13213 13214
+ 1217 5
+ 13216 1
+ 13073 5
= 13217 13218
all 13219
spec 29 40 1119
spec 13220 1 13221
spec 13215 5 13222
refl 13191
law 13224
subst 13212 13190 13195 13223 13225
subst 13194 13196 13157 13211 13226
addS 41 5
law 13228
subst 13189 13191 13157 13227 13229
+ 1 13179
= 13184 13231
refl 13182
law 13233
subst 13232 39 41 1119 13234
subst 13185 13186 13157 13230 13235
mulS 6 1
law 13237
subst 13181 13182 13157 13236 13238
intro 13239
gen 13240
mp 13160 13178 13241
gen 13242
mp 44 13155 13243
intro 13244
* 0 12895
= 13246 0
imp 37 13247
all 13248
= 72 0
ind 37
mp 13250 13251 1423
* 0 6
= 13253 1
+ 36 0
+ 76 0
= 13256 1
add0 36
law 13258
subst 13257 36 0 1119 13259
mulS 0 1
law 13261
subst 13254 13255 0 13260 13262
intro 13263
gen 13264
mp 13249 13252 13265
mp 38 13245 13266
intro 13267
+ 70 18
= 13269 1
+ 12975 5
= 13271 1
+ 5 17
+ 13273 1
+ 17 70
+ 13275 1
+ 17 13000
= 13276 13277
+ 70 5
+ 13279 1
+ 70 8
= 13280 13281
all 13282
spec 23 5 1119
spec 13283 17 13284
spec 13278 1 13285
= 13271 13
= 13000 13097
spec 15 17 1119
spec 13288 5 13289
refl 19
law 13291
subst 13287 18 13273 13290 13292
subst 13272 13274 31 13286 13293
= 1 13271
+ 12975 1
+ 70 25
= 13296 13297
+ 69 5
+ 13299 1
+ 69 8
= 13300 13301
all 13302
spec 23 17 1119
spec 13303 5 13304
spec 13298 1 13305
subst 13295 19 20 13306 13292
subst 13270 19 31 13294 13307
gen 13308
gen 13309
gen 13310
mp 35 13268 13311
intro 13312
+ 17 13
+ 13279 17
= 1 13315
spec 13303 1 13304
spec 13282 5 13317
refl 26
law 13319
subst 13316 26 13314 13318 13320
= 13269 13000
= 25 13143
spec 15 5 1119
spec 13323 1 13324
refl 20
law 13326
subst 13322 8 13 13325 13327
subst 13270 13314 26 13321 13328
subst 13272 20 26 13329 13306
gen 13330
gen 13331
gen 13332
mp 30 13313 13333
intro 13334
+ 18 12895
+ 17 13019
= 13336 13337
imp 21 13338
all 13339
+ 8 0
+ 5 13026
= 13341 13342
ind 21
+ 18 0
= 13345 1
= 18 25
= 1 13031
refl 13026
law 13349
subst 13348 13026 1 13048 13350
refl 8
law 13352
subst 13347 1 13026 13351 13353
add0 8
law 13355
subst 13346 8 13342 13354 13356
mp 13343 13344 13357
+ 12975 6
= 13359 1
s 19
s 13271
= 13362 1
s 20
s 13269
= 13365 1
+ 17 9
+ 70 13058
= 13368 13000
= 1 13054
refl 13019
law 13371
subst 13370 13019 9 13108 13372
refl 13367
law 13374
subst 13369 9 13019 13373 13375
= 1 13368
addS 17 8
law 13378
subst 13377 13367 13364 13379 13375
subst 13366 13367 13337 13376 13380
= 13362 12895
refl 13361
law 13383
subst 13382 19 20 1119 13384
subst 13363 13364 13337 13381 13385
addS 18 1
law 13387
subst 13360 13361 13337 13386 13388
intro 13389
gen 13390
mp 13340 13358 13391
gen 13392
gen 13393
mp 24 13335 13394
intro 13395
+ 12895 5
= 13019 13397
imp 14 13398
all 13399
= 13026 2
ind 14
= 13031 1
+ 0 5
= 1 13404
spec 3 1 1119
refl 2
law 13407
subst 13405 2 1 13406 13408
subst 13403 1 2 13409 13048
mp 13401 13402 13410
= 13054 1
= 13058 1
s 13
+ 6 17
= 1 13415
spec 11 1 1119
spec 10 5 13417
refl 13397
law 13419
subst 13416 13397 13414 13418 13420
= 13058 12895
refl 9
law 13423
subst 13422 8 13 1119 13424
subst 13413 13414 13397 13421 13425
subst 13412 9 13397 13426 13108
intro 13427
gen 13428
mp 13400 13411 13429
gen 13430
mp 16 13396 13431
intro 13432
+ 6 12895
s 13019
= 13434 13435
imp 10 13436
all 13437
+ 12895 0
s 13026
= 13439 13440
ind 10
+ 6 0
= 13443 1
= 6 12895
refl 12895
law 13446
subst 13445 1 13026 13351 13447
add0 12895
law 13449
subst 13444 12895 13440 13448 13450
mp 13441 13442 13451
+ 13179 6
= 13453 1
s 7
+ 13179 5
s 13456
= 13457 1
s 9
s 13058
= 13460 12895
refl 13459
law 13462
subst 13461 9 13019 13373 13463
= 13457 12895
refl 13455
law 13466
subst 13465 7 9 1119 13467
subst 13458 13459 13435 13464 13468
addS 6 1
law 13470
subst 13454 13455 13435 13469 13471
intro 13472
gen 13473
mp 13438 13452 13474
gen 13475
mp 12 13433 13476
intro 13477
+ 0 12895
= 13479 12895
imp 3 13480
all 13481
= 1428 0
ind 3
mp 13483 13484 1430
+ 0 6
= 13486 1
s 2
s 13404
= 13489 12895
refl 13488
law 13491
subst 13490 2 1 1119 13492
addS 0 1
law 13494
subst 13487 13488 12895 13493 13495
intro 13496
gen 13497
mp 13482 13485 13498
mp 4 13478 13499"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
