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
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
s 5
+ 41 3
v n10
= 42 43
imp 44 9
all 45
imp 46 9
s 31
+ 48 3
v n6
* 41 50
s 51
= 49 52
imp 53 9
all 54
imp 55 9
v n7
* 3 52
+ 58 31
= 57 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 56 64
imp 65 9
s 24
+ 67 3
* 41 13
s 69
= 68 70
imp 71 9
all 72
imp 73 9
v n5
* 3 70
+ 76 24
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n12
* 31 85
v n11
* 87 24
+ 86 88
s 89
+ 90 3
s 41
* 92 50
s 93
= 91 94
imp 95 9
all 96
imp 97 9
* 3 94
+ 99 89
= 57 100
imp 101 9
all 102
imp 103 9
imp 104 9
imp 98 105
imp 106 9
* 24 85
+ 31 108
s 109
+ 110 3
* 92 13
s 112
= 111 113
imp 114 9
all 115
imp 116 9
* 3 113
+ 118 109
= 75 119
imp 120 9
all 121
imp 122 9
imp 123 9
imp 117 124
imp 125 9
imp 126 9
imp 107 127
imp 128 9
imp 84 129
imp 66 130
imp 47 131
all 132
all 133
all 134
s 50
+ 136 3
s 57
* 138 5
s 139
= 137 140
imp 141 9
all 142
imp 143 9
* 3 140
+ 145 50
= 13 146
imp 147 9
all 148
imp 149 9
imp 150 9
imp 144 151
imp 152 9
s 75
+ 154 3
* 138 24
s 156
= 155 157
imp 158 9
all 159
imp 160 9
* 3 157
+ 162 75
= 31 163
imp 164 9
all 165
imp 166 9
imp 167 9
imp 161 168
imp 169 9
imp 170 9
imp 153 171
imp 172 9
imp 173 9
imp 135 174
imp 175 9
imp 176 9
imp 40 177
imp 178 9
imp 179 9
imp 22 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 9
all 186
imp 187 9
imp 188 9
all 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
imp 197 9
all 198
imp 199 9
all 200
all 201
all 202
* 24 24
+ 3 1
= 204 205
* 24 3
= 207 5
imp 208 9
all 209
imp 210 9
= 207 31
imp 212 9
all 213
imp 214 9
= 3 1
imp 215 216
imp 211 217
all 218
imp 194 219
all 220
all 221
all 222
imp 206 223
all 224
all 225
imp 226 9
imp 203 227
imp 228 9"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
s 51
+ 226 1
* 51 122
s 228
= 227 229
imp 230 89
all 231
imp 232 89
* 1 229
+ 234 51
= 137 235
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
+ 51 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 0
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
s 122
+ 259 1
= 260 0
imp 261 89
all 262
imp 263 89
v n6
* 259 265
s 266
= 179 267
imp 268 89
all 269
imp 270 89
v n7
* 1 267
+ 273 17
= 272 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 271 279
imp 280 89
* 259 137
s 282
= 7 283
imp 284 89
all 285
imp 286 89
v n5
* 1 283
+ 289 5
= 288 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 287 295
imp 296 89
v n9
* 17 298
v n8
* 300 5
+ 299 301
s 302
+ 303 1
s 259
* 305 265
s 306
= 304 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 302
= 272 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
* 5 298
+ 17 321
s 322
+ 323 1
* 305 137
s 325
= 324 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 322
= 288 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
imp 339 89
imp 320 340
imp 341 89
imp 297 342
imp 281 343
imp 264 344
all 345
all 346
all 347
imp 258 89
imp 242 349
imp 350 89
imp 351 89
imp 348 352
imp 353 89
imp 354 89
imp 258 355
imp 356 89
imp 357 89
imp 242 358
imp 359 89
imp 360 89
all 361
imp 362 89
imp 363 89
all 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
= 243 6
imp 375 89
all 376
imp 377 89
all 378
= 243 17
imp 380 89
all 381
imp 382 89
= 243 5
imp 384 89
all 385
imp 386 89
= 243 69
imp 388 89
all 389
imp 390 89
imp 387 391
imp 383 392
all 393
all 394
* 122 1
= 396 17
imp 397 89
all 398
imp 399 89
= 396 69
imp 401 89
all 402
imp 403 89
imp 400 404
all 405
all 406
all 407
imp 183 118
all 409
all 410
= 25 69
imp 412 89
all 413
imp 414 89
imp 387 415
all 416
all 417
= 8 122
imp 419 89
all 420
imp 421 89
= 59 17
imp 423 89
all 424
imp 425 89
imp 422 426
imp 387 427
all 428
imp 131 89
imp 429 430
imp 431 89
imp 432 89
imp 387 433
imp 434 89
imp 435 89
all 436
imp 437 89
all 438
all 439
= 7 259
imp 441 89
all 442
imp 443 89
* 259 1
+ 445 5
= 446 17
imp 447 89
all 448
imp 449 89
imp 450 89
imp 444 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
* 178 122
s 459
= 7 460
imp 461 89
all 462
imp 463 89
* 460 1
+ 465 5
= 466 137
imp 467 89
all 468
imp 469 89
imp 470 89
imp 464 471
imp 472 89
* 1 460
+ 474 5
= 137 475
imp 476 89
all 477
imp 478 89
imp 479 89
imp 464 480
imp 481 89
imp 473 482
all 483
all 484
all 485
all 486
imp 482 89
all 488
imp 489 89
all 490
all 491
all 492
imp 387 207
all 494
* 5 5
* 5 496
s 497
= 58 498
imp 499 89
all 500
imp 501 89
imp 387 502
all 503
* 122 17
* 505 59
* 158 70
= 506 507
all 508
all 509
all 510
all 511
= 243 137
imp 513 89
all 514
imp 515 89
= 8 137
imp 517 89
all 518
imp 519 89
= 59 288
imp 521 89
all 522
imp 523 89
imp 520 524
imp 387 525
all 526
= 25 122
imp 528 89
all 529
imp 530 89
= 7 17
imp 532 89
all 533
imp 534 89
* 178 288
s 536
* 537 5
* 259 288
s 539
* 540 1
s 541
= 538 542
imp 543 89
all 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 535 549
imp 531 550
imp 527 551
imp 516 552
all 553
all 554
all 555
all 556
s 70
* 5 558
+ 559 1
* 17 560
s 561
s 69
* 563 558
= 562 564
all 565
all 566
all 567
= 59 122
imp 569 89
all 570
imp 571 89
imp 214 572
imp 387 573
all 574
= 7 122
imp 576 89
all 577
imp 578 89
* 6 137
s 580
* 581 1
* 283 17
s 583
= 582 584
imp 585 89
all 586
imp 587 89
imp 579 588
all 589
imp 590 89
all 591
imp 592 89
imp 575 593
imp 383 594
all 595
all 596
s 445
+ 505 5
* 598 599
+ 17 600
* 1 599
+ 602 17
* 603 259
+ 604 5
= 601 605
all 606
all 607
all 608
all 609
= 179 283
imp 611 89
all 612
imp 613 89
+ 289 17
= 288 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 614 620
imp 621 89
* 283 1
= 623 5
imp 624 89
all 625
imp 626 89
+ 288 5
= 628 615
imp 629 89
all 630
imp 631 89
imp 632 89
imp 614 633
imp 634 89
imp 627 635
imp 622 636
all 637
all 638
all 639
all 640
all 641
= 243 122
imp 643 89
all 644
imp 645 89
= 59 137
imp 647 89
all 648
imp 649 89
imp 422 650
imp 387 651
all 652
= 5 615
imp 654 89
all 655
imp 656 89
imp 657 89
imp 614 658
imp 659 89
= 179 288
imp 661 89
all 662
imp 663 89
* 178 265
s 665
= 7 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 5
= 272 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 122 672
imp 680 89
all 681
imp 682 89
imp 683 89
imp 670 684
imp 685 89
imp 679 686
imp 664 687
all 688
all 689
imp 690 89
imp 660 691
imp 692 89
imp 693 89
all 694
imp 695 89
imp 422 696
imp 653 697
imp 646 698
all 699
all 700
all 701
all 702
imp 482 520
all 704
all 705
all 706
all 707
imp 210 535
all 709
all 710
s 137
+ 712 1
s 288
= 713 714
imp 715 89
all 716
imp 717 89
* 712 5
+ 719 122
= 720 288
* 712 1
+ 722 17
= 723 288
imp 724 214
imp 721 725
imp 718 726
all 727
all 728
all 729
all 730
all 731
all 732
= 179 259
imp 734 89
all 735
imp 736 89
+ 445 17
= 738 137
imp 739 89
all 740
imp 741 89
imp 742 89
imp 737 743
imp 744 89
= 446 137
imp 746 89
all 747
imp 748 89
imp 749 89
imp 444 750
imp 751 89
imp 752 114
imp 745 753
all 754
all 755
all 756
all 757
imp 482 473
all 759
all 760
all 761
all 762
imp 297 114
imp 622 764
all 765
all 766
all 767
all 768
all 769
= 138 5
imp 771 89
all 772
imp 773 89
* 178 137
s 775
= 7 776
imp 777 89
all 778
imp 779 89
* 1 776
+ 781 5
= 122 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 780 787
imp 788 89
imp 679 789
imp 664 790
all 791
all 792
imp 793 89
all 794
imp 795 89
imp 774 796
imp 429 797
imp 387 798
all 799
all 800
all 801
all 802
s 719
= 260 804
imp 805 89
all 806
imp 807 89
* 1 804
+ 809 122
= 17 810
imp 811 89
all 812
imp 813 89
imp 814 89
imp 808 815
imp 816 89
= 179 265
imp 818 89
all 819
imp 820 89
* 178 272
s 822
= 7 823
imp 824 89
all 825
imp 826 89
* 1 823
+ 828 5
= 300 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 827 834
imp 835 89
imp 836 482
imp 821 837
all 838
all 839
imp 840 89
imp 817 841
imp 842 89
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
all 849
all 850
all 851
all 852
* 178 300
s 854
= 7 855
imp 856 89
all 857
imp 858 89
* 1 855
+ 860 5
= 298 861
imp 862 89
all 863
imp 864 89
imp 865 89
imp 859 866
imp 867 89
imp 868 679
imp 664 869
all 870
all 871
= 179 122
imp 873 89
all 874
imp 875 89
= 288 782
imp 877 89
all 878
imp 879 89
imp 880 89
imp 780 881
imp 882 89
imp 883 679
imp 876 884
imp 872 885
all 886
all 887
all 888
all 889
all 890
all 891
all 892
v n10
= 260 894
imp 895 89
all 896
imp 897 89
v n12
* 17 899
v n11
* 901 5
+ 900 902
s 903
+ 904 1
= 905 307
imp 906 89
all 907
imp 908 89
+ 312 903
= 272 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
* 5 899
+ 17 918
s 919
+ 920 1
= 921 326
imp 922 89
all 923
imp 924 89
+ 331 919
= 288 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 925 931
imp 932 89
imp 933 89
imp 917 934
imp 935 89
imp 297 936
imp 281 937
imp 898 938
all 939
all 940
all 941
s 265
+ 943 1
s 272
* 945 122
s 946
= 944 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 265
= 137 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
+ 714 1
* 945 5
s 962
= 961 963
imp 964 89
all 965
imp 966 89
* 1 963
+ 968 288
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
imp 942 980
imp 981 89
imp 982 89
imp 258 983
imp 984 89
imp 985 89
imp 242 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 997 89
all 998
imp 999 89
s 894
= 260 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 938
all 1006
all 1007
all 1008
* 265 298
* 300 288
+ 1010 1011
s 1012
+ 1013 1
s 945
* 1015 122
s 1016
= 1014 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 1012
= 137 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
* 288 298
+ 265 1031
s 1032
+ 1033 1
* 1015 5
s 1035
= 1034 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 1032
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
imp 1049 89
imp 1030 1050
imp 1051 89
imp 1052 89
imp 1009 1053
imp 1054 89
imp 1055 89
imp 258 1056
imp 1057 89
imp 1058 89
imp 242 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1000 1073
all 1074
all 1075
all 1076
all 1077
all 1078
imp 1000 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
all 1086
all 1087
= 70 5
imp 1089 89
all 1090
imp 1091 89
imp 202 118
imp 1092 1093
all 1094
all 1095
= 48 5
imp 1097 89
all 1098
imp 1099 89
imp 1100 201
all 1101
imp 426 114
imp 1092 1103
all 1104
all 1105
= 59 51
imp 1107 89
all 1108
imp 1109 89
= 1 51
imp 1110 1111
all 1112
= 8 0
imp 1114 89
all 1115
imp 1116 89
imp 1117 201
all 1118
= 396 18
imp 1120 89
all 1121
imp 1122 89
= 396 5
imp 1124 89
all 1125
imp 1126 89
imp 1123 1127
imp 400 1128
all 1129
all 1130
all 1131
* 1 1
* 17 1133
+ 1134 51
= 496 1135
imp 426 1111
imp 572 1137
all 1138
imp 1136 1139
all 1140
all 1141
all 1142
* 17 901
* 894 5
+ 1144 1145
s 1146
+ 1147 1
= 1148 307
imp 1149 89
all 1150
imp 1151 89
+ 312 1146
= 272 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1152 1158
imp 1159 89
* 5 901
+ 17 1161
s 1162
+ 1163 1
= 1164 326
imp 1165 89
all 1166
imp 1167 89
+ 331 1162
= 288 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1168 1174
imp 1175 89
imp 1176 89
imp 1160 1177
imp 1178 89
imp 297 1179
imp 281 1180
imp 264 1181
all 1182
all 1183
all 1184
= 944 229
imp 1186 89
all 1187
imp 1188 89
+ 234 265
= 137 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
= 961 245
imp 1198 89
all 1199
imp 1200 89
+ 250 288
= 17 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1201 1207
imp 1208 89
imp 1209 89
imp 1197 1210
imp 1211 89
imp 1212 89
imp 1185 1213
imp 1214 89
imp 1215 89
imp 258 1216
imp 1217 89
imp 1218 89
imp 242 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
= 5 51
imp 1234 202
imp 1235 89
imp 1233 1236
all 1237
all 1238
all 1239
all 1240
= 944 1017
imp 1242 89
all 1243
imp 1244 89
+ 1022 265
= 137 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1245 1251
imp 1252 89
= 961 1036
imp 1254 89
all 1255
imp 1256 89
+ 1041 288
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 1265 89
imp 1253 1266
imp 1267 89
imp 1268 89
imp 1009 1269
imp 1270 89
imp 1271 89
imp 258 1272
imp 1273 89
imp 1274 89
imp 242 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
= 260 899
imp 1290 89
all 1291
imp 1292 89
v n14
* 17 1294
v n13
* 1296 5
+ 1295 1297
s 1298
+ 1299 1
= 1300 307
imp 1301 89
all 1302
imp 1303 89
+ 312 1298
= 272 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1304 1310
imp 1311 89
* 5 1294
+ 17 1313
s 1314
+ 1315 1
= 1316 326
imp 1317 89
all 1318
imp 1319 89
+ 331 1314
= 288 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
imp 1328 89
imp 1312 1329
imp 1330 89
imp 297 1331
imp 281 1332
imp 1293 1333
all 1334
all 1335
all 1336
s 298
* 1338 122
s 1339
= 944 1340
imp 1341 89
all 1342
imp 1343 89
* 1 1340
+ 1345 265
= 137 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1344 1351
imp 1352 89
* 1338 5
s 1354
= 961 1355
imp 1356 89
all 1357
imp 1358 89
* 1 1355
+ 1360 288
= 17 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1359 1366
imp 1367 89
imp 1368 89
imp 1353 1369
imp 1370 89
imp 1371 89
imp 1337 1372
imp 1373 89
imp 1374 89
imp 258 1375
imp 1376 89
imp 1377 89
imp 242 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
* 5 265
* 288 1
+ 1393 1394
= 122 1395
* 1 265
+ 5 1397
= 17 1398
imp 1399 89
imp 1396 1400
imp 1401 89
imp 1402 89
imp 1392 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1289 1411
all 1412
all 1413
all 1414
all 1415
all 1416
* 122 122
+ 17 51
= 1418 1419
* 5 122
+ 1421 70
* 1422 1422
* 1 122
+ 5 1424
* 1425 1425
* 17 1426
+ 1427 51
= 1423 1428
imp 1136 1429
imp 1420 1430
all 1431
all 1432
all 1433
all 1434
+ 1 51
= 496 1436
* 122 1133
+ 1438 51
= 496 1439
imp 1000 1440
all 1441
all 1442
all 1443
imp 1437 1444
all 1445
all 1446
imp 1000 1139
all 1448
all 1449
all 1450
imp 1437 1451
all 1452
all 1453
hyp
mp 1088 1455 1455
mp 1454 1456 1455
intro 1457
intro 1458
* 17 17
* 137 1133
+ 1461 51
= 1460 1462
imp 650 1137
all 1464
imp 1463 1465
* 288 1133
+ 1467 51
= 496 1468
imp 1469 1139
all 1470
spec 1142 122 1455
spec 1471 5 1472
spec 1466 1 1473
= 260 901
imp 1475 89
all 1476
imp 1477 89
* 17 1296
* 899 5
+ 1479 1480
s 1481
+ 1482 1
= 1483 307
imp 1484 89
all 1485
imp 1486 89
+ 312 1481
= 272 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
* 5 1296
+ 17 1496
s 1497
+ 1498 1
= 1499 326
imp 1500 89
all 1501
imp 1502 89
+ 331 1497
= 288 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 1511 89
imp 1495 1512
imp 1513 89
imp 297 1514
imp 281 1515
imp 1478 1516
all 1517
all 1518
all 1519
+ 945 1
s 300
* 1522 122
s 1523
= 1521 1524
imp 1525 89
all 1526
imp 1527 89
* 1 1524
+ 1529 272
= 137 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1528 1535
imp 1536 89
* 1522 5
s 1538
= 961 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 288
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 89
imp 1537 1553
imp 1554 89
imp 1555 89
imp 1520 1556
imp 1557 89
imp 1558 89
imp 258 1559
imp 1560 89
imp 1561 89
imp 242 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 1463
imp 1392 1469
all 1578
v n15
* 17 1580
* 1294 5
+ 1581 1582
s 1583
+ 1584 1
= 1585 307
imp 1586 89
all 1587
imp 1588 89
+ 312 1583
= 272 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
* 5 1580
+ 17 1598
s 1599
+ 1600 1
= 1601 326
imp 1602 89
all 1603
imp 1604 89
+ 331 1599
= 288 1606
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1605 1611
imp 1612 89
imp 1613 89
imp 1597 1614
imp 1615 89
imp 297 1616
imp 281 1617
imp 898 1618
all 1619
all 1620
all 1621
imp 1622 980
imp 1623 89
imp 1624 89
imp 258 1625
imp 1626 89
imp 1627 89
imp 242 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
* 265 1133
+ 1643 51
= 496 1644
imp 1642 1645
all 1646
all 1647
* 137 137
+ 122 51
= 1649 1650
* 288 288
= 1652 1436
v n16
* 17 1654
+ 1655 902
s 1656
+ 1657 1
= 1658 307
imp 1659 89
all 1660
imp 1661 89
+ 312 1656
= 272 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
* 5 1654
+ 17 1671
s 1672
+ 1673 1
= 1674 326
imp 1675 89
all 1676
imp 1677 89
+ 331 1672
= 288 1679
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
imp 1678 1684
imp 1685 89
imp 1686 89
imp 1670 1687
imp 1688 89
imp 297 1689
imp 281 1690
imp 898 1691
all 1692
all 1693
all 1694
imp 1695 980
imp 1696 89
imp 1697 89
imp 258 1698
imp 1699 89
imp 1700 89
imp 242 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 1440
all 1716
all 1717
all 1718
imp 1653 1719
spec 1446 137 1455
spec 1720 122 1721
mp 1651 1722 1455
spec 1648 17 1723
spec 1579 5 1724
spec 1577 1 1725
mp 1000 1726 1455
mp 1440 1474 1727
intro 1728
gen 1729
gen 1730
gen 1731
intro 1732
gen 1733
gen 1734
mp 1454 1459 1735
intro 1736
imp 1289 1440
all 1738
all 1739
imp 1443 1740
all 1741
imp 1233 1136
all 1743
all 1744
ind 1443
* 122 496
+ 1747 51
= 1133 1748
= 1 17
imp 264 938
all 1751
all 1752
all 1753
= 1521 229
imp 1755 89
all 1756
imp 1757 89
+ 234 272
= 137 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1765 89
imp 1766 1210
imp 1767 89
imp 1768 89
imp 1754 1769
imp 1770 89
imp 1771 89
imp 258 1772
imp 1773 89
imp 1774 89
imp 242 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
= 17 51
imp 1790 202
imp 1791 89
imp 1789 1792
imp 264 1516
all 1794
all 1795
all 1796
imp 1797 1213
imp 1798 89
imp 1799 89
imp 258 1800
imp 1801 89
imp 1802 89
imp 242 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 1236
all 1818
+ 1295 1145
s 1820
+ 1821 1
= 1822 307
imp 1823 89
all 1824
imp 1825 89
+ 312 1820
= 272 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1834 1329
imp 1835 89
imp 297 1836
imp 281 1837
imp 264 1838
all 1839
all 1840
all 1841
imp 1842 1213
imp 1843 89
imp 1844 89
imp 258 1845
imp 1846 89
imp 1847 89
imp 242 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 1236
all 1863
all 1864
spec 1240 122 1455
spec 1865 17 1866
spec 1819 5 1867
spec 1793 1 1868
mp 1233 1869 1455
mp 1234 1455 1455
intro 1871
intro 1872
mp 1235 1870 1873
intro 1874
dne 1875
refl 5
law 1877
subst 1750 5 51 1876 1878
* 51 51
= 1880 1439
= 1 5
mp 201 1455 1455
intro 1883
intro 1884
mp 1235 1870 1885
intro 1886
dne 1887
refl 1
law 1889
subst 1882 1 0 1888 1890
= 1880 1
* 0 0
* 17 1893
+ 1894 51
* 122 1893
+ 1896 51
= 1 1897
= 1897 1
+ 0 51
spec 3 51 1455
= 1897 1436
= 1896 1
* 17 0
mul0 17
law 1905
= 1896 396
mul0 0
law 1908
refl 1894
law 1910
subst 1907 1893 0 1909 1911
subst 1903 1904 0 1906 1912
refl 1895
law 1914
subst 1902 1894 0 1913 1915
subst 1899 1900 51 1901 1916
subst 1898 1895 51 1917 1915
spec 56 51 1455
subst 1892 51 1895 1918 1919
subst 1881 0 1 1891 1920
subst 1749 51 5 1879 1921
intro 1922
gen 1923
gen 1924
mp 1745 1746 1925
s 901
= 260 1927
imp 1928 89
all 1929
imp 1930 89
imp 1931 1516
all 1932
all 1933
all 1934
s 1522
* 1936 122
s 1937
= 1521 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 272
= 137 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
* 1936 5
s 1952
= 961 1953
imp 1954 89
all 1955
imp 1956 89
* 1 1953
+ 1958 288
= 17 1959
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
imp 1957 1964
imp 1965 89
imp 1966 89
imp 1951 1967
imp 1968 89
imp 1969 89
imp 1935 1970
imp 1971 89
imp 1972 89
imp 258 1973
imp 1974 89
imp 1975 89
imp 242 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
= 260 1296
imp 1991 89
all 1992
imp 1993 89
imp 1994 1618
all 1995
all 1996
all 1997
* 1001 122
s 1999
= 944 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 265
= 137 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
* 1001 5
s 2014
= 961 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 288
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2013 2029
imp 2030 89
imp 2031 89
imp 1998 2032
imp 2033 89
imp 2034 89
imp 258 2035
imp 2036 89
imp 2037 89
imp 242 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
* 5 272
* 265 1
+ 2053 2054
= 137 2055
* 1 272
+ 5 2057
= 17 2058
imp 2059 89
imp 2056 2060
imp 2061 89
imp 2062 89
imp 2052 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 1990 2071
s 899
= 260 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 1333
all 2078
all 2079
all 2080
s 1338
* 2082 122
s 2083
= 944 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 265
= 137 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
* 2082 5
s 2098
= 961 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 288
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2097 2113
imp 2114 89
imp 2115 89
imp 2081 2116
imp 2117 89
imp 2118 89
imp 258 2119
imp 2120 89
imp 2121 89
imp 242 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 260 1294
imp 2137 89
all 2138
imp 2139 89
* 1580 5
+ 1655 2141
s 2142
+ 2143 1
= 2144 307
imp 2145 89
all 2146
imp 2147 89
+ 312 2142
= 272 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 1687
imp 2157 89
imp 297 2158
imp 281 2159
imp 2140 2160
all 2161
all 2162
all 2163
* 1927 122
s 2165
= 944 2166
imp 2167 89
all 2168
imp 2169 89
* 1 2166
+ 2171 265
= 137 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2170 2177
imp 2178 89
* 1927 5
s 2180
= 961 2181
imp 2182 89
all 2183
imp 2184 89
* 1 2181
+ 2186 288
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2185 2192
imp 2193 89
imp 2194 89
imp 2179 2195
imp 2196 89
imp 2197 89
imp 2164 2198
imp 2199 89
imp 2200 89
imp 258 2201
imp 2202 89
imp 2203 89
imp 242 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
* 5 300
* 272 1
+ 2219 2220
= 122 2221
* 1 300
+ 5 2223
= 17 2224
imp 2225 89
imp 2222 2226
imp 2227 89
imp 2228 89
imp 2218 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2136 2237
all 2238
imp 1005 1618
all 2240
all 2241
all 2242
imp 2243 1269
imp 2244 89
imp 2245 89
imp 258 2246
imp 2247 89
imp 2248 89
imp 242 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
v n17
* 17 2264
* 1654 5
+ 2265 2266
s 2267
+ 2268 1
= 2269 307
imp 2270 89
all 2271
imp 2272 89
+ 312 2267
= 272 2274
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
imp 2273 2279
imp 2280 89
* 5 2264
+ 17 2282
s 2283
+ 2284 1
= 2285 326
imp 2286 89
all 2287
imp 2288 89
+ 331 2283
= 288 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
imp 2297 89
imp 2281 2298
imp 2299 89
imp 297 2300
imp 281 2301
imp 1293 2302
all 2303
all 2304
all 2305
imp 2306 1372
imp 2307 89
imp 2308 89
imp 258 2309
imp 2310 89
imp 2311 89
imp 242 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
* 300 1
+ 321 2327
= 122 2328
* 1 298
+ 5 2330
= 17 2331
imp 2332 89
imp 2329 2333
imp 2334 89
imp 2335 89
imp 2326 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2263 2344
all 2345
all 2346
imp 1005 1691
all 2348
all 2349
all 2350
imp 2351 1269
imp 2352 89
imp 2353 89
imp 258 2354
imp 2355 89
imp 2356 89
imp 242 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
v n18
* 17 2372
+ 2373 1297
s 2374
+ 2375 1
= 2376 307
imp 2377 89
all 2378
imp 2379 89
+ 312 2374
= 272 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
* 5 2372
+ 17 2389
s 2390
+ 2391 1
= 2392 326
imp 2393 89
all 2394
imp 2395 89
+ 331 2390
= 288 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2396 2402
imp 2403 89
imp 2404 89
imp 2388 2405
imp 2406 89
imp 297 2407
imp 281 2408
imp 1293 2409
all 2410
all 2411
all 2412
imp 2413 1372
imp 2414 89
imp 2415 89
imp 258 2416
imp 2417 89
imp 2418 89
imp 242 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
* 5 894
+ 2434 1394
= 122 2435
* 1 894
+ 5 2437
= 17 2438
imp 2439 89
imp 2436 2440
imp 2441 89
imp 2442 89
imp 2433 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2371 2451
all 2452
all 2453
all 2454
spec 1416 137 1455
spec 2455 122 2456
spec 2347 17 2457
spec 2239 5 2458
spec 2072 1 2459
mp 1289 2460 1455
* 137 496
+ 2462 51
= 1460 2463
* 288 1460
+ 2465 51
= 1418 2466
* 265 1418
+ 2468 51
= 1133 2469
= 1 137
refl 122
law 2472
subst 2471 122 1395 1455 2473
* 17 272
* 265 5
+ 2475 2476
* 2477 2477
= 2478 1644
= 1 122
refl 17
law 2481
subst 2480 17 1398 1455 2482
* 265 265
+ 288 51
= 2484 2485
* 272 272
+ 265 51
= 2487 2488
= 1460 1644
+ 2475 2054
* 2491 2491
+ 17 2057
* 2493 2493
* 265 2494
+ 2495 51
= 2492 2496
imp 2490 2497
imp 2489 2498
* 300 300
+ 272 51
= 2500 2501
* 272 1133
+ 2503 51
= 496 2504
* 2221 2221
* 2224 2224
* 272 2507
+ 2508 51
= 2506 2509
imp 2505 2510
imp 2502 2511
all 2512
* 298 298
= 2514 1419
+ 321 70
* 2516 2516
* 2331 2331
* 17 2518
+ 2519 51
= 2517 2520
imp 1136 2521
imp 2515 2522
all 2523
all 2524
spec 1434 265 1455
spec 2525 288 2526
spec 2513 5 2527
spec 2499 1 2528
mp 2486 2529 1455
= 1521 2000
imp 2531 89
all 2532
imp 2533 89
+ 2005 272
= 137 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 2029
imp 2543 89
imp 2544 89
imp 1998 2545
imp 2546 89
imp 2547 89
imp 258 2548
imp 2549 89
imp 2550 89
imp 242 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 2490
imp 2218 2505
all 2567
spec 2568 5 1455
spec 2566 1 2569
mp 1392 2570 1455
mp 1469 2530 2571
subst 2479 1398 17 2483 2572
subst 2470 1395 122 2474 2573
intro 2574
mp 1399 1455 1455
intro 2576
intro 2577
mp 1401 1455 2578
intro 2579
dne 2580
mp 1399 2575 2581
intro 2582
mp 1396 1455 1455
intro 2584
intro 2585
mp 1401 1455 2586
intro 2587
dne 2588
mp 1396 2583 2589
intro 2590
mp 1402 1455 1455
intro 2592
intro 2593
mp 1404 1455 2594
intro 2595
dne 2596
mp 1402 2591 2597
intro 2598
mp 1392 1455 1455
intro 2600
intro 2601
mp 1404 1455 2602
intro 2603
dne 2604
mp 1392 2599 2605
intro 2606
mp 1405 2607 1455
mp 2467 1455 2608
intro 2609
gen 2610
mp 1407 1455 2611
intro 2612
dne 2613
mp 2464 1455 2614
intro 2615
gen 2616
mp 1410 2461 2617
intro 2618
dne 2619
intro 2620
gen 2621
gen 2622
intro 2623
gen 2624
mp 1742 1926 2625
intro 2626
gen 2627
gen 2628
mp 1447 1737 2629
intro 2630
* 17 137
+ 2632 158
* 2633 2633
= 2634 1
* 1418 496
* 505 5
* 2637 1
* 226 2638
+ 2636 2639
* 1460 1133
+ 2640 2641
* 1649 1460
* 137 122
* 2644 17
* 2645 5
* 226 2646
+ 2643 2647
+ 2648 2636
= 2649 1
* 17 496
+ 2651 2639
* 17 1418
* 2653 1133
+ 2652 2654
+ 2655 51
* 122 1460
+ 2657 2647
* 122 1649
* 2659 496
+ 2658 2660
+ 2661 51
= 2662 1
* 1 2653
* 1 2664
* 17 122
* 5 2666
* 1 2667
* 5 17
* 5 2669
+ 2668 2670
+ 2668 2671
+ 2665 2672
+ 51 2673
* 5 137
+ 17 2675
* 2676 2676
* 122 2677
+ 2678 51
= 1 2679
= 2679 1
+ 2673 51
* 5 2659
* 5 2683
* 122 137
* 17 2685
* 5 2686
* 17 2666
+ 2687 2688
+ 2687 2689
+ 2684 2690
+ 2691 51
= 2692 1
+ 51 2672
+ 2665 2694
+ 2684 243
+ 2684 1
+ 51 2697
= 2696 2698
* 137 1652
* 17 2700
* 17 2701
+ 2702 8
+ 2702 1
+ 5 2704
= 2703 2705
all 2706
spec 34 2665 1455
spec 2707 51 2708
spec 2699 2672 2709
+ 2672 51
+ 2665 2711
+ 2690 51
+ 2684 2713
= 2714 2697
= 2713 1
+ 51 2671
+ 2668 2717
+ 2687 243
+ 2687 1
+ 51 2720
= 2719 2721
* 137 288
* 122 2723
* 17 2724
+ 2725 8
+ 2725 1
+ 5 2727
= 2726 2728
all 2729
spec 34 2668 1455
spec 2730 51 2731
spec 2722 2671 2732
+ 2671 51
+ 2668 2734
+ 2689 51
+ 2687 2736
= 2737 2720
= 2736 1
+ 51 2670
+ 2668 2740
spec 2722 2670 2732
+ 2670 51
+ 2668 2743
+ 2688 51
+ 2687 2745
= 2746 2720
+ 2688 1
+ 1 2688
= 2748 2749
spec 15 2670 1455
spec 2750 51 2751
refl 2744
law 2753
subst 2747 2743 2740 2752 2754
+ 2689 1
+ 2687 2748
= 2756 2757
+ 2725 5
+ 2759 1
= 2760 2726
all 2761
spec 23 2668 1455
spec 2762 2670 2763
spec 2758 51 2764
subst 2739 2744 2741 2755 2765
subst 2739 2741 2717 2742 2766
refl 2735
law 2768
subst 2738 2734 2717 2767 2769
+ 2690 1
+ 2687 2756
= 2771 2772
spec 2762 2671 2763
spec 2773 51 2774
subst 2716 2735 2718 2770 2775
subst 2716 2718 2694 2733 2776
refl 2712
law 2778
subst 2715 2711 2694 2777 2779
+ 2691 1
+ 2684 2771
= 2781 2782
+ 2702 5
+ 2784 1
= 2785 2703
all 2786
spec 23 2665 1455
spec 2787 2672 2788
spec 2783 51 2789
subst 2693 2712 2695 2780 2790
subst 2693 2695 2674 2710 2791
= 2679 1436
= 2678 1
* 1 1418
* 1 2795
* 1 1421
+ 2797 496
+ 2797 2798
+ 2796 2799
* 17 2800
* 5 1649
* 5 2802
* 5 2632
+ 2804 1460
+ 2804 2805
+ 2803 2806
* 122 2807
= 2808 1
* 17 2796
* 17 2799
+ 2810 2811
* 122 2803
* 122 2806
+ 2813 2814
= 2815 1
+ 2665 2811
+ 2684 2814
= 2818 2697
= 2814 1
* 17 2797
* 17 2798
+ 2821 2822
* 122 2804
* 122 2805
+ 2824 2825
= 2826 1
+ 2668 2822
+ 2687 2825
= 2829 2720
= 2825 1
+ 2821 2651
+ 2824 2657
= 2833 1
+ 2668 2651
+ 2687 2657
= 2836 2720
= 2657 1
* 5 69
* 17 505
= 2840 70
= 396 1424
spec 66 17 1455
spec 2842 5 2843
refl 2839
law 2845
subst 2841 69 2669 2844 2846
* 2669 5
* 2666 1
* 17 396
= 2849 2850
* 158 1
* 122 59
= 2852 2853
all 2854
spec 86 5 1455
spec 2855 17 2856
spec 2851 5 2857
* 69 5
* 505 17
* 1 17
= 2860 2861
refl 2859
law 2863
subst 2862 69 2669 2844 2864
= 1 2860
* 505 1
* 122 70
= 2867 2868
* 137 5
* 2870 1
* 137 59
= 2871 2872
all 2873
spec 86 17 1455
spec 2874 5 2875
spec 2869 5 2876
subst 2866 2859 2651 2877 2864
subst 2838 2859 2848 2865 2878
subst 2838 2848 2839 2858 2879
subst 2838 2839 2670 2847 2880
refl 2835
law 2882
subst 2837 2651 2670 2881 2883
+ 1 2657
= 2833 2885
= 2824 1
* 17 1421
* 1 2888
* 122 2632
* 5 2890
= 2891 59
= 2890 1
* 2669 122
spec 2851 122 2857
* 69 122
* 505 137
* 1 137
= 2897 2898
refl 2896
law 2900
subst 2899 69 2669 2844 2901
= 1 2897
spec 2869 122 2876
subst 2903 2896 2888 2904 2901
subst 2893 2896 2894 2902 2905
subst 2893 2894 2667 2895 2906
refl 2889
law 2908
subst 2892 2888 2667 2907 2909
* 2861 1421
* 1421 1
* 5 396
= 2912 2913
spec 86 1 1455
spec 85 17 2915
spec 2914 1421 2916
* 70 1421
* 158 2632
* 1 2632
= 2919 2920
spec 2842 1 2843
refl 2918
law 2923
subst 2921 70 2861 2922 2924
= 1 2919
spec 2874 1 2875
spec 2854 1421 2927
subst 2926 2918 2821 2928 2924
subst 2887 2918 2911 2925 2929
subst 2887 2911 2889 2917 2930
subst 2887 2889 2668 2910 2931
refl 2832
law 2933
subst 2886 2821 2668 2932 2934
subst 2834 2835 2671 2884 2935
+ 2804 1
* 122 2937
+ 2824 396
= 2938 2939
* 137 8
* 137 1
+ 2870 2942
= 2941 2943
all 2944
spec 74 17 1455
spec 2945 2797 2946
spec 2940 496 2947
subst 2831 2832 2671 2936 2948
refl 2828
law 2950
subst 2830 2822 2671 2949 2951
+ 1 2825
= 2826 2953
refl 2823
law 2955
subst 2954 2821 2668 2932 2956
subst 2827 2828 2672 2952 2957
spec 2940 2798 2947
subst 2820 2823 2672 2958 2959
refl 2817
law 2961
subst 2819 2811 2672 2960 2962
+ 1 2814
= 2815 2964
= 2813 1
* 17 2795
* 1 2967
* 122 2802
* 5 2969
= 2970 59
= 2969 1
* 2861 1418
spec 2914 1418 2916
* 70 1418
* 158 1649
* 1 1649
= 2976 2977
refl 2975
law 2979
subst 2978 70 2861 2922 2980
= 1 2976
spec 2854 1418 2927
subst 2982 2975 2967 2983 2980
subst 2972 2975 2973 2981 2984
subst 2972 2973 2664 2974 2985
refl 2968
law 2987
subst 2971 2967 2664 2986 2988
* 2861 2795
spec 2914 2795 2916
* 70 2795
* 158 2802
* 1 2802
= 2993 2994
refl 2992
law 2996
subst 2995 70 2861 2922 2997
= 1 2993
spec 2854 2795 2927
subst 2999 2992 2810 3000 2997
subst 2966 2992 2990 2998 3001
subst 2966 2990 2968 2991 3002
subst 2966 2968 2665 2989 3003
refl 2812
law 3005
subst 2965 2810 2665 3004 3006
subst 2816 2817 2673 2963 3007
+ 2803 1
* 122 3009
+ 2813 396
= 3010 3011
spec 2945 2796 2946
spec 3012 2799 3013
subst 2809 2812 2673 3008 3014
= 2678 396
= 2677 1
+ 1424 5
* 3018 3018
+ 2675 17
* 3020 3020
= 3021 1
+ 2796 2797
+ 3023 2798
+ 2803 2804
+ 3025 1
+ 2803 2937
= 3026 3027
* 17 1652
* 17 3029
+ 3030 5
+ 3031 1
+ 3030 8
= 3032 3033
all 3034
spec 23 2796 1455
spec 3035 2797 3036
spec 3028 2798 3037
* 1424 3018
* 5 3018
+ 3039 3040
* 2675 3020
* 17 3020
+ 3042 3043
= 3044 1
+ 3023 3040
+ 3025 3043
= 3047 3026
= 3043 1
* 5 1424
+ 3050 496
* 17 2675
+ 3052 1460
+ 1 1460
= 3053 3054
= 3052 1
* 64 122
* 2669 1
* 5 70
= 3058 3059
spec 85 5 2915
spec 3060 122 3061
* 59 122
* 69 137
= 3064 2898
= 70 2861
spec 66 5 1455
spec 3066 1 3067
refl 3063
law 3069
subst 3065 59 64 3068 3070
= 1 3064
spec 2855 1 2856
spec 84 122 3073
subst 3072 3063 3050 3074 3070
subst 3056 3063 3057 3071 3075
subst 3056 3057 2797 3062 3076
refl 3051
law 3078
subst 3055 3050 2797 3077 3079
+ 2675 1
* 17 3081
+ 3052 70
= 3082 3083
* 122 8
+ 158 396
= 3085 3086
all 3087
spec 74 5 1455
spec 3088 1424 3089
spec 3084 5 3090
subst 3049 3051 2798 3080 3091
refl 3046
law 3093
subst 3048 3040 2798 3092 3094
+ 1 3043
= 3044 3096
= 3042 1
* 1424 1424
* 1424 5
+ 3099 3100
* 2675 2675
* 2675 17
+ 3102 3103
= 3104 1
+ 2796 3100
+ 2803 3103
= 3107 3009
= 3103 1
* 1 158
* 5 156
= 3111 59
= 2942 2898
spec 66 122 1455
spec 3113 5 3114
refl 3110
law 3116
subst 3112 158 1421 3115 3117
* 2675 1
* 5 2942
= 3119 3120
spec 85 122 2915
spec 3121 5 3122
subst 3109 3110 2797 3118 3123
refl 3106
law 3125
subst 3108 3100 2797 3124 3126
+ 1 3103
= 3104 3128
= 3102 1
* 122 1424
* 1 3131
* 137 2675
* 5 3133
= 3134 59
= 3133 1
* 1424 122
spec 3121 122 3122
* 396 122
* 2870 137
= 3140 2898
spec 3113 1 3114
refl 3139
law 3143
subst 3141 396 1424 3142 3144
= 1 3140
* 288 5
* 3147 1
* 288 59
= 3148 3149
all 3150
spec 86 122 1455
spec 3151 1 3152
spec 2873 122 3153
subst 3146 3139 3131 3154 3144
subst 3136 3139 3137 3145 3155
subst 3136 3137 2795 3138 3156
refl 3132
law 3158
subst 3135 3131 2795 3157 3159
spec 3121 1424 3122
subst 3130 3132 2796 3160 3161
refl 3101
law 3163
subst 3129 3099 2796 3162 3164
subst 3105 3106 3023 3127 3165
* 2675 3081
+ 3102 3119
= 3167 3168
* 17 288
* 3170 8
* 3170 5
* 3170 1
+ 3172 3173
= 3171 3174
all 3175
spec 74 1424 1455
spec 3176 1424 3177
spec 3169 5 3178
subst 3098 3101 3023 3166 3179
refl 3041
law 3181
subst 3097 3039 3023 3180 3182
subst 3045 3046 3024 3095 3183
* 3020 1
+ 3119 70
= 3185 3186
+ 3170 5
* 3188 1
+ 3173 59
= 3189 3190
all 3191
spec 80 1424 1455
spec 3192 5 3193
spec 3187 3018 3194
subst 3022 3041 3024 3184 3195
subst 3022 3024 2800 3038 3196
* 3018 1425
* 3020 2676
= 3199 3185
= 25 42
spec 15 5 1455
spec 3201 1424 3202
refl 3198
law 3204
subst 3200 1425 3018 3203 3205
* 1 2676
= 2677 3207
refl 1426
law 3209
subst 3208 1425 3018 3203 3210
subst 3017 3198 3019 3206 3211
subst 3017 3019 2800 3197 3212
refl 1427
law 3214
subst 3016 1426 2800 3213 3215
subst 2794 2801 2673 3015 3216
refl 1428
law 3218
subst 2793 1427 2673 3217 3219
subst 2681 2682 2674 2792 3220
subst 2680 1428 2674 3221 3219
= 2662 1436
= 2661 1
+ 2672 2665
+ 2690 2684
= 3226 1
+ 2665 2671
+ 2668 3228
+ 2687 2697
+ 2684 2720
= 3230 3231
spec 2730 2665 2731
spec 3232 2671 3233
+ 2671 2665
+ 2668 3235
+ 2689 2684
+ 2687 3237
= 3238 2720
= 3237 1
+ 2665 2670
+ 2668 3241
spec 3232 2670 3233
+ 2670 2665
+ 2668 3244
+ 2688 2684
+ 2687 3246
= 3247 2720
spec 2750 2665 2751
refl 3245
law 3250
subst 3248 3244 3241 3249 3251
spec 2758 2665 2764
subst 3240 3245 3242 3252 3253
subst 3240 3242 3228 3243 3254
refl 3236
law 3256
subst 3239 3235 3228 3255 3257
spec 2773 2665 2774
subst 3227 3236 3229 3258 3259
subst 3227 3229 2673 3234 3260
+ 2672 2654
+ 2690 2660
= 3263 2771
= 2660 1
* 1418 1133
* 17 3266
* 1649 496
* 122 3268
= 3269 396
= 3268 1
* 1 1424
* 122 3272
* 5 2675
* 137 3274
= 3275 1
* 396 1424
* 2870 2675
* 1 2675
= 3278 3279
refl 3277
law 3281
subst 3280 396 1424 3142 3282
= 1 3278
spec 2873 1424 3153
subst 3284 3277 3273 3285 3282
subst 3276 3277 3099 3283 3286
subst 3276 3099 3132 3161 3287
subst 3276 3132 2796 3160 3288
* 122 1438
* 137 2462
= 3291 2942
= 2462 1
* 1 396
* 5 2870
= 3295 59
refl 3294
law 3297
subst 3296 396 1424 3142 3298
* 1424 1
spec 3121 1 3122
* 396 1
* 2870 5
= 3303 64
refl 3302
law 3305
subst 3304 396 1424 3142 3306
= 1 3303
spec 2873 1 3153
subst 3308 3302 1438 3309 3306
subst 3293 3302 3300 3307 3310
subst 3293 3300 3294 3301 3311
subst 3293 3294 3272 3299 3312
refl 3290
law 3314
subst 3292 1438 3272 3313 3315
* 1649 1
* 137 2942
= 3317 3318
spec 3151 122 3152
spec 3319 1133 3320
subst 3271 3290 3273 3316 3321
subst 3271 3273 2796 3289 3322
refl 3267
law 3324
subst 3270 3266 2796 3323 3325
* 2659 1
* 122 3317
= 3327 3328
spec 2874 1418 2875
spec 3329 1133 3330
subst 3265 3267 2810 3326 3331
subst 3265 2810 2665 3004 3332
refl 3262
law 3334
subst 3264 2654 2665 3333 3335
+ 1 2660
= 2661 3337
= 2658 1
+ 2668 2668
+ 2670 3340
+ 2687 2687
+ 2688 3342
= 3343 1
+ 2670 2668
+ 2668 3345
+ 2688 2687
+ 2687 3347
= 3348 2720
spec 2750 2668 2751
refl 3346
law 3351
subst 3349 3345 2671 3350 3352
+ 2688 2720
= 3354 2757
* 122 2685
+ 3356 8
+ 3356 1
+ 5 3358
= 3357 3359
all 3360
spec 34 2670 1455
spec 3361 2668 3362
spec 3355 2668 3363
subst 3344 3346 2672 3353 3364
+ 2670 2639
+ 2688 2647
= 3367 2748
= 2647 1
+ 51 51
* 3370 2668
* 3370 2687
= 3372 1
* 51 2668
+ 3374 3374
* 51 2687
+ 3376 3376
= 3377 1
+ 2668 3374
+ 2687 3376
= 3380 2720
spec 56 2668 1455
refl 3379
law 3383
subst 3381 3374 2668 3382 3384
+ 1 3376
= 3377 3386
refl 3375
law 3388
subst 3387 3374 2668 3382 3389
subst 3378 3379 3340 3385 3390
* 3370 1
+ 55 55
= 3392 3393
+ 51 5
* 3395 1
+ 55 59
= 3396 3397
all 3398
spec 80 51 1455
spec 3399 51 3400
spec 3394 2668 3401
subst 3373 3375 3340 3391 3402
* 3370 2638
* 3370 2646
= 3405 3392
= 2646 1
* 2667 1
* 2686 5
= 3409 1
* 1 2666
* 5 3411
* 5 2685
* 17 3413
= 3414 1
* 64 2666
spec 3060 2666 3061
* 59 2666
* 69 2685
* 1 2685
= 3419 3420
refl 3418
law 3422
subst 3421 59 64 3068 3423
= 1 3419
spec 84 2666 3073
subst 3425 3418 3412 3426 3423
subst 3415 3418 3416 3424 3427
subst 3415 3416 2668 3417 3428
* 5 2849
* 2685 5
* 17 3431
= 3432 70
= 3431 1
* 17 1424
* 122 2675
= 3436 1
* 2861 122
spec 2914 122 2916
* 70 122
* 158 137
= 3441 2898
refl 3440
law 3443
subst 3442 70 2861 2922 3444
= 1 3441
spec 2854 122 2927
subst 3446 3440 3435 3447 3444
subst 3437 3440 3438 3445 3448
subst 3437 3438 3411 3439 3449
* 122 2870
= 3451 396
refl 2850
law 3453
subst 3452 396 1424 3142 3454
* 2685 1
* 122 2942
= 3456 3457
spec 2874 122 2875
spec 3458 1 3459
subst 3434 2850 3435 3455 3460
subst 3434 3435 3411 3450 3461
refl 3430
law 3463
subst 3433 2849 3411 3462 3464
* 2686 1
* 17 3456
= 3466 3467
spec 2855 2666 2856
spec 3468 1 3469
subst 3410 3430 3412 3465 3470
subst 3410 3412 2668 3429 3471
= 2646 64
= 2645 1
* 2666 5
* 2685 17
= 3476 1
* 17 158
* 122 156
= 3479 396
refl 3478
law 3481
subst 3480 158 1421 3115 3482
spec 3458 5 3459
subst 3477 3478 2888 3483 3484
subst 3477 2888 2667 2907 3485
= 2645 2861
spec 3113 17 3114
refl 2637
law 3489
subst 3487 505 2666 3488 3490
subst 3474 3475 2667 3486 3491
refl 2638
law 3493
subst 3473 2637 2667 3492 3494
subst 3407 3408 2668 3472 3495
refl 3404
law 3497
subst 3406 2638 2668 3496 3498
* 1 2646
= 2647 3500
= 1 3370
= 3370 1
+ 51 0
s 3504
= 3505 203
add0 51
law 3507
refl 3505
law 3509
subst 3506 3504 51 3508 3510
addS 51 0
law 3512
subst 3503 3505 226 3511 3513
refl 3370
law 3515
subst 3502 3370 226 3514 3516
refl 2639
law 3518
subst 3501 226 3370 3517 3519
subst 3369 3404 3371 3499 3520
subst 3369 3371 3340 3403 3521
refl 3366
law 3523
subst 3368 2639 3340 3522 3524
+ 1 2647
= 2658 3526
refl 2652
law 3528
subst 3527 2651 2670 2881 3529
subst 3339 3366 3341 3525 3530
subst 3339 3341 2672 3365 3531
refl 2655
law 3533
subst 3338 2652 2672 3532 3534
subst 3224 3262 3225 3336 3535
subst 3224 3225 2673 3261 3536
refl 2656
law 3538
subst 3223 2655 2673 3537 3539
subst 2663 2682 2674 2792 3540
subst 2663 2674 1428 3222 3541
* 1 1460
+ 3543 2647
+ 3544 2636
* 396 496
+ 2658 3546
+ 3547 51
= 3545 3548
= 1 1649
refl 1418
law 3551
subst 3550 1418 1419 1455 3552
* 1650 1
+ 3554 2647
+ 3555 2636
+ 396 2647
* 122 1650
* 3558 496
+ 3557 3559
+ 3560 51
= 3556 3561
= 1 1460
refl 496
law 3564
subst 3563 496 1135 1455 3565
* 1650 1748
+ 3567 2647
+ 3568 2636
= 3569 1
* 1 2861
* 1 3543
+ 2668 17
+ 2668 3573
+ 3572 3574
+ 3572 3575
+ 3571 3576
+ 51 3577
* 17 1135
+ 3579 2639
* 17 1419
* 3581 1133
+ 3580 3582
+ 3583 51
* 122 1748
+ 3585 2647
+ 3586 3559
+ 3587 51
= 1 3588
= 3588 1
+ 3577 51
* 5 1421
* 5 1418
* 5 3593
+ 2687 122
+ 2687 3595
+ 3594 3596
+ 3594 3597
+ 3592 3598
+ 3599 51
= 3600 1
+ 51 3576
+ 3571 3602
+ 3592 243
+ 3592 1
+ 51 3605
= 3604 3606
* 17 2632
+ 3608 8
+ 3608 1
+ 5 3610
= 3609 3611
all 3612
spec 34 3571 1455
spec 3613 51 3614
spec 3607 3576 3615
+ 3576 51
+ 3571 3617
+ 3598 51
+ 3592 3619
= 3620 3605
= 3619 1
+ 51 3575
+ 3572 3623
+ 3594 243
+ 3594 1
+ 51 3626
= 3625 3627
* 17 1649
* 17 3629
+ 3630 8
+ 3630 1
+ 5 3632
= 3631 3633
all 3634
spec 34 3572 1455
spec 3635 51 3636
spec 3628 3575 3637
+ 3575 51
+ 3572 3639
+ 3597 51
+ 3594 3641
= 3642 3626
= 3641 1
+ 51 3574
+ 3572 3645
spec 3628 3574 3637
+ 3574 51
+ 3572 3648
+ 3596 51
+ 3594 3650
= 3651 3626
= 3650 1
+ 51 3573
+ 2668 3654
spec 2722 3573 2732
+ 3573 51
+ 2668 3657
+ 3595 51
+ 2687 3659
= 3660 2720
= 3659 1
+ 51 17
+ 2668 3663
spec 2722 17 2732
+ 2668 1419
+ 2687 1650
= 3667 2720
+ 1 122
= 123 3669
spec 15 17 1455
spec 3670 51 3671
refl 3666
law 3673
subst 3668 1419 3663 3672 3674
+ 3595 1
+ 2687 123
= 3676 3677
spec 2762 17 2763
spec 3678 51 3679
subst 3662 3666 3664 3675 3680
subst 3662 3664 3654 3665 3681
refl 3658
law 3683
subst 3661 3657 3654 3682 3684
+ 3596 1
+ 2687 3676
= 3686 3687
spec 2762 3573 2763
spec 3688 51 3689
subst 3653 3658 3655 3685 3690
subst 3653 3655 3645 3656 3691
refl 3649
law 3693
subst 3652 3648 3645 3692 3694
+ 3597 1
+ 3594 3686
= 3696 3697
+ 3630 5
+ 3699 1
= 3700 3631
all 3701
spec 23 3572 1455
spec 3702 3574 3703
spec 3698 51 3704
subst 3644 3649 3646 3695 3705
subst 3644 3646 3623 3647 3706
refl 3640
law 3708
subst 3643 3639 3623 3707 3709
+ 3598 1
+ 3594 3696
= 3711 3712
spec 3702 3575 3703
spec 3713 51 3714
subst 3622 3640 3624 3710 3715
subst 3622 3624 3602 3638 3716
refl 3618
law 3718
subst 3621 3617 3602 3717 3719
+ 3599 1
+ 3592 3711
= 3721 3722
+ 3608 5
+ 3724 1
= 3725 3609
all 3726
spec 23 3571 1455
spec 3727 3576 3728
spec 3723 51 3729
subst 3601 3618 3603 3720 3730
subst 3601 3603 3578 3616 3731
= 3588 1436
= 3587 1
+ 3571 3572
+ 3575 3735
+ 3592 3594
+ 3597 3737
= 3738 1
+ 3571 3575
+ 3572 3740
+ 3594 3605
+ 3592 3626
= 3742 3743
spec 3635 3571 3636
spec 3744 3575 3745
+ 3574 3735
+ 3572 3747
+ 3596 3737
+ 3594 3749
= 3750 3626
= 3749 1
+ 3572 3573
+ 3571 3753
+ 2668 3754
+ 3594 3595
+ 3592 3756
+ 2687 3757
= 3758 1
+ 2668 3753
+ 3571 3760
+ 2687 3756
+ 3592 3762
= 3763 3605
+ 2687 3626
+ 3594 2720
= 3765 3766
spec 2730 3572 2731
spec 3767 3573 3768
refl 3761
law 3770
subst 3764 3760 3575 3769 3771
+ 2687 3605
+ 3592 2720
= 3773 3774
spec 2730 3571 2731
spec 3775 3753 3776
subst 3759 3761 3740 3772 3777
+ 3573 3735
+ 2668 3779
+ 3595 3737
+ 2687 3781
= 3782 2720
= 3781 1
+ 3572 17
+ 3571 3785
+ 2668 3786
+ 3594 122
+ 3592 3788
+ 2687 3789
= 3790 1
+ 2668 3785
+ 3571 3792
+ 2687 3788
+ 3592 3794
= 3795 3605
spec 3767 17 3768
refl 3793
law 3798
subst 3796 3792 3753 3797 3799
spec 3775 3785 3776
subst 3791 3793 3754 3800 3801
+ 17 3735
+ 2668 3803
+ 122 3737
+ 2687 3805
= 3806 2720
= 3805 1
+ 17 3572
+ 3571 3809
+ 122 3594
+ 3592 3811
= 3812 3605
spec 3670 3572 3671
refl 3810
law 3815
subst 3813 3809 3785 3814 3816
+ 122 3605
+ 3592 123
= 3818 3819
+ 137 8
+ 5 138
= 3821 3822
all 3823
spec 34 17 1455
spec 3824 3571 3825
spec 3820 3572 3826
subst 3808 3810 3786 3817 3827
refl 3804
law 3829
subst 3807 3803 3786 3828 3830
spec 3678 3735 3679
subst 3784 3804 3787 3831 3832
subst 3784 3787 3754 3802 3833
refl 3780
law 3835
subst 3783 3779 3754 3834 3836
spec 3688 3735 3689
subst 3752 3780 3755 3837 3838
subst 3752 3755 3740 3778 3839
refl 3748
law 3841
subst 3751 3747 3740 3840 3842
spec 3698 3735 3704
subst 3739 3748 3741 3843 3844
subst 3739 3741 3577 3746 3845
+ 3575 3582
+ 3597 3559
= 3848 3696
= 3559 1
+ 17 1460
* 3851 1133
+ 122 1418
* 3853 496
= 3854 1
+ 1134 2641
+ 1747 2636
= 3857 1
+ 3571 2641
+ 3592 2636
= 3860 3605
= 2636 1
* 17 3571
* 122 3592
= 3864 1
* 17 2861
* 1 3866
* 122 1421
* 5 3868
= 3869 59
= 3868 1
* 2861 17
spec 2914 17 2916
* 70 17
* 158 122
= 3875 1424
refl 3874
law 3877
subst 3876 70 2861 2922 3878
= 1 3875
spec 2854 17 2927
subst 3880 3874 3866 3881 3878
subst 3871 3874 3872 3879 3882
subst 3871 3872 3543 3873 3883
refl 3867
law 3885
subst 3870 3866 3543 3884 3886
* 2861 2861
spec 2914 2861 2916
* 70 2861
* 158 1421
= 3891 2797
refl 3890
law 3893
subst 3892 70 2861 2922 3894
= 1 3891
spec 2854 2861 2927
subst 3896 3890 3863 3897 3894
subst 3865 3890 3888 3895 3898
subst 3865 3888 3867 3889 3899
subst 3865 3867 3572 3887 3900
* 17 1134
* 122 1747
= 3903 396
= 1747 1
* 1 70
* 5 158
= 3907 59
refl 3906
law 3909
subst 3908 70 2861 2922 3910
* 2861 1
spec 2914 1 2916
* 70 1
* 158 5
= 3915 64
refl 3914
law 3917
subst 3916 70 2861 2922 3918
= 1 3915
spec 2854 1 2927
subst 3920 3914 1134 3921 3918
subst 3905 3914 3912 3919 3922
subst 3905 3912 3906 3913 3923
subst 3905 3906 3571 3911 3924
refl 3902
law 3926
subst 3904 1134 3571 3925 3927
* 1418 1
* 122 396
= 3929 3930
spec 2874 17 2875
spec 3931 1133 3932
subst 3862 3902 3863 3928 3933
subst 3862 3863 3572 3901 3934
refl 3859
law 3936
subst 3861 2641 3572 3935 3937
+ 1 2636
= 3857 3939
refl 3856
law 3941
subst 3940 1134 3571 3925 3942
subst 3858 3859 3735 3938 3943
* 3853 1
+ 396 3929
= 3945 3946
+ 137 5
* 3948 1
+ 2942 59
= 3949 3950
all 3951
spec 80 17 1455
spec 3952 1460 3953
spec 3947 1133 3954
subst 3855 3856 3735 3944 3955
* 1 496
= 3559 3957
= 3558 1
* 17 3663
+ 51 122
* 122 3961
= 3962 1
* 17 51
+ 3964 1460
* 122 51
+ 3966 1418
+ 1 1418
= 3967 3968
spec 53 17 1455
refl 3965
law 3971
subst 3969 3964 17 3970 3972
* 122 243
+ 3966 396
= 3974 3975
spec 2945 51 2946
spec 3976 17 3977
subst 3963 3965 3851 3973 3978
= 3558 396
refl 3581
law 3981
subst 3980 1419 3663 3672 3982
subst 3959 3960 3851 3979 3983
refl 3582
law 3985
subst 3958 3581 3851 3984 3986
subst 3850 3852 3735 3956 3987
refl 3847
law 3989
subst 3849 3582 3735 3988 3990
+ 1 3559
= 3587 3992
= 3586 1
+ 3785 3340
+ 3788 3342
= 3996 1
+ 17 3340
+ 3572 3998
+ 122 3342
+ 3594 4000
= 4001 3626
= 4000 1
+ 17 2668
+ 2668 4004
+ 122 2687
+ 2687 4006
= 4007 2720
spec 3670 2668 3671
refl 4005
law 4010
subst 4008 4004 3573 4009 4011
+ 122 2720
= 4013 3677
spec 3824 2668 3825
spec 4014 2668 4015
subst 4003 4005 3574 4012 4016
refl 3999
law 4018
subst 4002 3998 3574 4017 4019
+ 3788 1
+ 3594 123
= 4021 4022
spec 3702 17 3703
spec 4023 3340 4024
subst 3997 3999 3575 4020 4025
+ 3785 2639
+ 3788 2647
= 4028 4021
refl 4027
law 4030
subst 4029 2639 3340 3522 4031
= 3586 3526
= 3585 1
+ 51 3571
* 17 4035
+ 51 3592
* 122 4037
= 4038 1
+ 3964 3863
+ 3966 3864
= 4041 1
+ 17 3863
+ 122 3864
= 4044 123
refl 4043
law 4046
subst 4045 3863 3572 3901 4047
+ 1 3864
= 4041 4049
refl 4040
law 4051
subst 4050 3964 17 3970 4052
subst 4042 4043 3809 4048 4053
spec 3976 3571 3977
subst 4039 4040 3809 4054 4055
subst 4039 3809 3785 3814 4056
= 3585 396
= 1748 1
+ 3571 51
+ 1 3592
= 3605 4061
spec 15 3571 1455
spec 4062 51 4063
= 1748 1436
refl 1135
law 4066
subst 4065 1134 3571 3925 4067
subst 4059 4060 4035 4064 4068
refl 3579
law 4070
subst 4058 1135 4035 4069 4071
subst 4034 4036 3785 4057 4072
refl 3580
law 4074
subst 4033 3579 3785 4073 4075
subst 3994 4027 3995 4032 4076
subst 3994 3995 3575 4026 4077
refl 3583
law 4079
subst 3993 3580 3575 4078 4080
subst 3734 3847 3736 3991 4081
subst 3734 3736 3577 3846 4082
refl 3584
law 4084
subst 3733 3583 3577 4083 4085
subst 3590 3591 3578 3732 4086
subst 3589 3584 3578 4087 4085
+ 51 3740
+ 4089 3572
+ 3592 3597
+ 51 4091
+ 4092 3594
= 4093 1
+ 3740 3572
+ 51 4095
+ 4091 3594
+ 51 4097
= 4098 243
= 4097 1
+ 3575 3572
+ 3571 4101
+ 3597 3594
+ 3592 4103
= 4104 3605
= 4103 1
+ 3574 3572
+ 3572 4107
+ 3596 3594
+ 3594 4109
= 4110 3626
= 4109 1
+ 3573 3572
+ 2668 4113
+ 3595 3594
+ 2687 4115
= 4116 2720
= 4115 1
+ 2668 3809
+ 2687 3811
= 4120 2720
refl 4119
law 4122
subst 4121 3809 3785 3814 4123
spec 3678 3572 3679
subst 4118 4119 3792 4124 4125
subst 4118 3792 3753 3797 4126
refl 4114
law 4128
subst 4117 4113 3753 4127 4129
spec 3688 3572 3689
subst 4112 4114 3760 4130 4131
subst 4112 3760 3575 3769 4132
refl 4108
law 4134
subst 4111 4107 3575 4133 4135
spec 3698 3572 3704
subst 4106 4108 3576 4136 4137
refl 4102
law 4139
subst 4105 4101 3576 4138 4140
+ 4091 1
+ 3592 3696
= 4142 4143
spec 3727 3575 3728
spec 4144 3572 4145
subst 4100 4102 3577 4141 4146
refl 4096
law 4148
subst 4099 4095 3577 4147 4149
+ 4092 1
+ 51 4142
= 4151 4152
+ 3395 1
+ 51 8
= 4154 4155
all 4156
spec 23 51 1455
spec 4157 3740 4158
spec 4153 3572 4159
subst 4094 4096 3578 4150 4160
+ 4089 2641
+ 4092 2636
= 4163 4151
refl 4162
law 4165
subst 4164 2641 3572 3935 4166
= 3569 3939
* 1419 1135
+ 4169 2639
= 3568 1
+ 51 3786
+ 4172 3340
+ 51 3789
+ 4174 3342
= 4175 1
+ 3786 3340
+ 51 4177
+ 3789 3342
+ 51 4179
= 4180 243
= 4179 1
+ 3571 3995
+ 3592 3996
= 4184 3605
refl 4183
law 4186
subst 4185 3995 3575 4026 4187
+ 3789 1
+ 3592 4021
= 4189 4190
spec 3727 3785 3728
spec 4191 3340 4192
subst 4182 4183 3740 4188 4193
refl 4178
law 4195
subst 4181 4177 3740 4194 4196
+ 4174 1
+ 51 4189
= 4198 4199
spec 4157 3786 4158
spec 4200 3340 4201
subst 4176 4178 4089 4197 4202
+ 4172 2639
+ 4174 2647
= 4205 4198
refl 4204
law 4207
subst 4206 2639 3340 3522 4208
= 3568 3526
= 3567 1
* 3663 4035
* 3961 4037
= 4213 1
+ 4035 3785
+ 4037 1
= 4216 3606
spec 4157 3571 4158
spec 4217 3785 4218
* 51 4035
+ 4220 4036
* 51 4037
+ 4222 4038
= 4223 1
+ 4035 4036
+ 4037 4038
= 4226 4216
refl 4225
law 4228
subst 4227 4036 3785 4057 4229
+ 1 4038
= 4223 4231
= 4222 1
* 51 3571
+ 1880 4234
* 51 3592
+ 1880 4236
= 4237 1
+ 51 4234
+ 51 4236
= 4240 243
spec 56 3571 1455
refl 4239
law 4243
subst 4241 4234 3571 4242 4244
+ 1 4236
= 4237 4246
refl 4235
law 4248
subst 4247 1880 51 1919 4249
subst 4238 4239 4035 4245 4250
* 51 243
+ 1880 55
= 4252 4253
* 51 8
+ 244 55
= 4255 4256
all 4257
spec 74 51 1455
spec 4258 51 4259
spec 4254 3571 4260
subst 4233 4235 4035 4251 4261
refl 4221
law 4263
subst 4232 4220 4035 4262 4264
subst 4224 4225 4215 4230 4265
* 3961 1
+ 55 396
= 4267 4268
spec 3399 17 3400
spec 4269 4035 4270
subst 4214 4221 4215 4266 4271
subst 4214 4215 4172 4219 4272
* 3663 1135
* 3961 1748
= 4275 4267
refl 4274
law 4277
subst 4276 1135 4035 4069 4278
* 1 1748
= 3567 4280
refl 4169
law 4282
subst 4281 1419 3663 3672 4283
subst 4211 4274 4212 4279 4284
subst 4211 4212 4172 4273 4285
refl 4170
law 4287
subst 4210 4169 4172 4286 4288
subst 4171 4204 4173 4209 4289
subst 4171 4173 4089 4203 4290
+ 4170 2641
refl 4292
law 4293
subst 4168 4170 4089 4291 4294
subst 3570 4162 4090 4167 4295
subst 3570 4090 3578 4161 4296
subst 3570 3578 3584 4088 4297
subst 3562 1135 496 3566 4298
subst 3549 1419 1418 3553 4299
subst 2650 2656 1428 3542 4300
+ 2668 3594
+ 2668 4302
+ 3572 4303
= 1 2649
+ 4303 3572
+ 2687 3630
+ 2687 4307
+ 4308 3594
= 4309 1
+ 3572 4302
+ 2668 4311
spec 3767 4302 3768
+ 4302 3572
+ 2668 4314
+ 4307 3594
+ 2687 4316
= 4317 2720
= 4316 1
+ 3572 3594
+ 2668 4320
spec 3767 3594 3768
+ 3594 3572
+ 2668 4323
+ 3630 3594
+ 2687 4325
= 4326 2720
+ 1 3630
= 3632 4328
spec 15 3594 1455
spec 4329 3572 4330
refl 4324
law 4332
subst 4327 4323 4320 4331 4333
+ 4307 1
+ 2687 3632
= 4335 4336
spec 2762 3594 2763
spec 4337 3572 4338
subst 4319 4324 4321 4334 4339
subst 4319 4321 4311 4322 4340
refl 4315
law 4342
subst 4318 4314 4311 4341 4343
+ 4308 1
+ 2687 4335
= 4345 4346
spec 2762 4302 2763
spec 4347 3572 4348
subst 4310 4315 4312 4344 4349
subst 4310 4312 4304 4313 4350
+ 4303 2641
+ 4308 2636
= 4353 4345
refl 4352
law 4355
subst 4354 2641 3572 3935 4356
= 2649 3939
= 2648 1
+ 3594 3340
+ 3630 3342
= 4361 1
+ 3594 2668
+ 2668 4363
+ 3630 2687
+ 2687 4365
= 4366 2720
spec 4329 2668 4330
refl 4364
law 4369
subst 4367 4363 4302 4368 4370
+ 3630 2720
= 4372 4336
* 122 1652
* 122 4374
+ 4375 8
+ 4375 1
+ 5 4377
= 4376 4378
all 4379
spec 34 3594 1455
spec 4380 2668 4381
spec 4373 2668 4382
subst 4362 4364 4303 4371 4383
+ 3594 2639
+ 3630 2647
= 4386 3632
refl 4385
law 4388
subst 4387 2639 3340 3522 4389
= 2648 3526
= 2643 1
* 137 3608
= 4393 1
* 137 2632
* 17 4395
= 4396 70
= 4395 1
* 1421 122
* 2632 1
* 17 2942
= 4400 4401
spec 2855 122 2856
spec 4402 122 4403
* 156 137
= 4405 2898
refl 3875
law 4407
subst 4406 158 1421 3115 4408
= 1 4405
* 156 1
* 137 70
= 4411 4412
spec 3151 5 3152
spec 4413 122 4414
subst 4410 3875 3868 4415 4408
subst 4398 3875 4399 4409 4416
subst 4398 4399 3593 4404 4417
refl 3869
law 4419
subst 4397 3868 3593 4418 4420
* 1421 1421
spec 4402 1421 4403
* 156 2632
= 4424 2920
refl 3891
law 4426
subst 4425 158 1421 3115 4427
= 1 4424
spec 4413 1421 4414
subst 4429 3891 3864 4430 4427
subst 4394 3891 4422 4428 4431
subst 4394 4422 3869 4423 4432
subst 4394 3869 3594 4421 4433
* 137 1460
* 137 4435
= 4436 2942
= 4435 1
* 17 156
= 4439 70
refl 3907
law 4441
subst 4440 158 1421 3115 4442
* 1421 5
spec 4402 5 4403
* 156 17
= 4446 2861
refl 3915
law 4448
subst 4447 158 1421 3115 4449
= 1 4446
spec 4413 5 4414
subst 4451 3915 1747 4452 4449
subst 4438 3915 4444 4450 4453
subst 4438 4444 3907 4445 4454
subst 4438 3907 3592 4443 4455
refl 3903
law 4457
subst 4437 1747 3592 4456 4458
spec 3319 496 3320
subst 4392 3903 3864 4459 4460
subst 4392 3864 3594 4434 4461
refl 2640
law 4463
subst 4391 2636 3594 4462 4464
subst 4359 4385 4360 4390 4465
subst 4359 4360 4303 4384 4466
refl 2642
law 4468
subst 4358 2640 4303 4467 4469
subst 2650 4352 4306 4357 4470
subst 2650 4306 4304 4351 4471
subst 4305 2642 4304 4472 4469
+ 2861 1421
* 4474 4474
+ 1421 2632
* 4476 4476
= 4477 1
+ 3572 2668
+ 4479 4302
+ 3594 2687
+ 4481 1
= 4482 3766
spec 3702 2668 3703
spec 4483 4302 4484
* 2861 4474
* 1421 4474
+ 4486 4487
* 1421 4476
* 2632 4476
+ 4489 4490
= 4491 1
+ 4479 4487
+ 4481 4490
= 4494 4482
= 4490 1
* 1421 2861
+ 4497 4422
* 2632 1421
* 2632 2632
+ 4499 4500
= 4501 1
+ 2668 4422
+ 2687 4500
= 4504 2720
= 4500 1
subst 4506 3869 3594 4421 4423
refl 4503
law 4508
subst 4505 4422 3594 4507 4509
+ 1 4500
= 4501 4511
= 4499 1
* 122 2861
* 5 4514
* 137 1421
* 17 4516
= 4517 70
= 4516 1
* 1 505
* 5 2644
= 4521 59
refl 4520
law 4523
subst 4522 505 2666 3488 4524
* 1424 17
spec 3121 17 3122
* 396 17
* 2870 122
= 4529 1424
refl 4528
law 4531
subst 4530 396 1424 3142 4532
= 1 4529
spec 2873 17 3153
subst 4534 4528 4514 4535 4532
subst 4519 4528 4526 4533 4536
subst 4519 4526 4520 4527 4537
subst 4519 4520 3411 4525 4538
refl 4515
law 4540
subst 4518 4514 3411 4539 4541
spec 4402 2861 4403
subst 4513 4515 3412 4542 4543
subst 4513 3412 2668 3429 4544
refl 4498
law 4546
subst 4512 4497 2668 4545 4547
subst 4502 4503 4302 4510 4548
+ 1421 1
* 2632 4550
+ 4499 4400
= 4551 4552
* 122 288
* 4554 8
* 4554 5
* 4554 1
+ 4556 4557
= 4555 4558
all 4559
spec 74 1421 1455
spec 4560 2861 4561
spec 4553 1421 4562
subst 4496 4498 4302 4549 4563
refl 4493
law 4565
subst 4495 4487 4302 4564 4566
+ 1 4490
= 4491 4568
= 4489 1
+ 3888 2911
* 1421 2632
+ 4422 4572
= 4573 1
+ 3572 2911
+ 3594 4572
= 4576 3626
= 4572 1
subst 4578 2889 2668 2910 2917
refl 4575
law 4580
subst 4577 2911 2668 4579 4581
+ 1 4572
= 4573 4583
= 4422 1
subst 4585 3867 3572 3887 3889
refl 4571
law 4587
subst 4584 3888 3572 4586 4588
subst 4574 4575 4479 4582 4589
* 1421 4550
+ 4422 2912
= 4591 4592
* 2632 8
* 2632 5
+ 4595 4400
= 4594 4596
all 4597
spec 74 2861 1455
spec 4598 2861 4599
spec 4593 1421 4600
subst 4570 4571 4479 4590 4601
refl 4488
law 4603
subst 4569 4486 4479 4602 4604
subst 4492 4493 4480 4567 4605
* 4476 1
+ 2912 4400
= 4607 4608
+ 2632 5
* 4610 1
+ 4400 59
= 4611 4612
all 4613
spec 80 2861 1455
spec 4614 1421 4615
spec 4609 4474 4616
subst 4478 4488 4480 4606 4617
subst 4478 4480 4304 4485 4618
* 4474 1422
* 4476 2633
= 4621 4607
= 2633 1
+ 1421 2861
+ 2632 1
+ 1 2632
= 4625 4626
spec 15 1421 1455
spec 4627 2861 4628
= 2633 4625
refl 1422
law 4631
subst 4630 70 2861 2922 4632
subst 4623 4624 4474 4629 4633
refl 4620
law 4635
subst 4622 1422 4474 4634 4636
* 1 2633
= 2634 4638
refl 1423
law 4640
subst 4639 1422 4474 4634 4641
subst 2635 4620 4475 4637 4642
subst 2635 4475 4304 4619 4643
subst 2635 4304 2642 4473 4644
subst 2635 2642 1428 4301 4645
intro 4646
intro 4647
gen 4648
gen 4649
gen 4650
gen 4651
mp 1435 2631 4652
intro 4653
= 122 2058
imp 4655 89
imp 2056 4656
imp 4657 89
imp 4658 89
imp 2052 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
= 288 2221
= 137 2224
imp 4669 89
imp 4668 4670
imp 4671 89
imp 4672 89
imp 2218 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
= 260 1580
imp 4682 89
all 4683
imp 4684 89
imp 4685 2302
all 4686
all 4687
all 4688
* 2073 122
s 4690
= 944 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 265
= 137 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
* 2073 5
s 4705
= 961 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 288
= 17 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
imp 4719 89
imp 4704 4720
imp 4721 89
imp 4722 89
imp 4689 4723
imp 4724 89
imp 4725 89
imp 258 4726
imp 4727 89
imp 4728 89
imp 242 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
= 265 2328
= 288 2331
imp 4745 89
imp 4744 4746
imp 4747 89
imp 4748 89
imp 4743 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
= 260 1654
imp 4758 89
all 4759
imp 4760 89
* 2264 5
+ 2373 4762
s 4763
+ 4764 1
= 4765 307
imp 4766 89
all 4767
imp 4768 89
+ 312 4763
= 272 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
imp 4777 2405
imp 4778 89
imp 297 4779
imp 281 4780
imp 4761 4781
all 4782
all 4783
all 4784
s 1296
* 4786 122
s 4787
= 944 4788
imp 4789 89
all 4790
imp 4791 89
* 1 4788
+ 4793 265
= 137 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 4792 4799
imp 4800 89
* 4786 5
s 4802
= 961 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 288
= 17 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
imp 4816 89
imp 4801 4817
imp 4818 89
imp 4819 89
imp 4785 4820
imp 4821 89
imp 4822 89
imp 258 4823
imp 4824 89
imp 4825 89
imp 242 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
* 298 1
+ 2434 4841
= 272 4842
= 265 2438
imp 4844 89
imp 4843 4845
imp 4846 89
imp 4847 89
imp 4840 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
* 1522 137
s 4857
= 7 4858
imp 4859 89
all 4860
imp 4861 89
* 1 4858
+ 4863 5
= 288 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4862 4869
imp 4870 89
imp 4871 89
all 4872
= 7 537
imp 4874 89
all 4875
imp 4876 89
* 1 537
+ 4878 5
= 265 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
= 272 475
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 464 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
all 4899
spec 492 122 1455
spec 4900 17 4901
spec 4889 265 4902
= 260 2264
imp 4904 89
all 4905
imp 4906 89
v n19
* 17 4908
* 2372 5
+ 4909 4910
s 4911
+ 4912 1
= 4913 307
imp 4914 89
all 4915
imp 4916 89
+ 312 4911
= 272 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4917 4923
imp 4924 89
* 5 4908
+ 17 4926
s 4927
+ 4928 1
= 4929 326
imp 4930 89
all 4931
imp 4932 89
+ 331 4927
= 288 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 4933 4939
imp 4940 89
imp 4941 89
imp 4925 4942
imp 4943 89
imp 297 4944
imp 281 4945
imp 4907 4946
all 4947
all 4948
all 4949
s 1294
* 4951 122
s 4952
= 944 4953
imp 4954 89
all 4955
imp 4956 89
* 1 4953
+ 4958 265
= 137 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4957 4964
imp 4965 89
* 4951 5
s 4967
= 961 4968
imp 4969 89
all 4970
imp 4971 89
* 1 4968
+ 4973 288
= 17 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4972 4979
imp 4980 89
imp 4981 89
imp 4966 4982
imp 4983 89
imp 4984 89
imp 4950 4985
imp 4986 89
imp 4987 89
imp 258 4988
imp 4989 89
imp 4990 89
imp 242 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
* 894 1
+ 1161 5006
= 300 5007
* 1 901
+ 5 5009
= 272 5010
imp 5011 89
imp 5008 5012
imp 5013 89
imp 5014 89
imp 5005 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
= 7 1340
imp 5024 89
all 5025
imp 5026 89
+ 1345 5
= 137 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
imp 5027 5033
imp 5034 89
imp 5035 89
all 5036
imp 883 89
all 5038
imp 5039 89
= 265 475
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
imp 464 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
all 5050
spec 492 17 1455
spec 5051 5 5052
spec 5040 272 5053
= 260 2372
imp 5055 89
all 5056
imp 5057 89
v n20
* 17 5059
* 4908 5
+ 5060 5061
s 5062
+ 5063 1
= 5064 307
imp 5065 89
all 5066
imp 5067 89
+ 312 5062
= 272 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
* 5 5059
+ 17 5077
s 5078
+ 5079 1
= 5080 326
imp 5081 89
all 5082
imp 5083 89
+ 331 5078
= 288 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 5076 5093
imp 5094 89
imp 297 5095
imp 281 5096
imp 5058 5097
all 5098
all 5099
all 5100
s 1580
* 5102 122
s 5103
= 944 5104
imp 5105 89
all 5106
imp 5107 89
* 1 5104
+ 5109 265
= 137 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5108 5115
imp 5116 89
* 5102 5
s 5118
= 961 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 288
= 17 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
imp 5132 89
imp 5117 5133
imp 5134 89
imp 5135 89
imp 5101 5136
imp 5137 89
imp 5138 89
imp 258 5139
imp 5140 89
imp 5141 89
imp 242 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
* 901 1
+ 918 5157
= 298 5158
* 1 899
+ 5 5160
= 300 5161
imp 5162 89
imp 5159 5163
imp 5164 89
imp 5165 89
imp 5156 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
= 1521 4953
imp 5175 89
all 5176
imp 5177 89
+ 4958 272
= 137 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 5186 4982
imp 5187 89
imp 5188 89
imp 4950 5189
imp 5190 89
imp 5191 89
imp 258 5192
imp 5193 89
imp 5194 89
imp 242 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
+ 1144 5006
= 300 5210
+ 17 5009
= 272 5212
imp 5213 89
imp 5211 5214
imp 5215 89
imp 5216 89
imp 5209 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
spec 5172 5 1455
spec 5220 1 1455
= 298 235
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 233 5229
imp 5230 89
= 899 274
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 271 5236
imp 5237 89
= 899 2274
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 2273 5243
imp 5244 89
imp 5245 2298
imp 5246 89
imp 297 5247
imp 5238 5248
imp 4685 5249
all 5250
all 5251
all 5252
= 961 4691
imp 5254 89
all 5255
imp 5256 89
+ 4696 288
= 298 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5257 5263
imp 5264 89
= 713 4706
imp 5266 89
all 5267
imp 5268 89
+ 4711 137
= 17 5270
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
imp 5269 5275
imp 5276 89
imp 5277 89
imp 5265 5278
imp 5279 89
imp 5280 89
imp 5253 5281
imp 5282 89
imp 5283 89
imp 258 5284
imp 5285 89
imp 5286 89
imp 5231 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
spec 4838 288 1455
* 51 272
s 5300
= 227 5301
imp 5302 89
all 5303
imp 5304 89
* 1 5301
+ 5306 51
= 300 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5305 5312
imp 5313 89
* 259 894
s 5315
= 179 5316
imp 5317 89
all 5318
imp 5319 89
* 1 5316
+ 5321 17
= 901 5322
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
imp 5320 5327
imp 5328 89
* 305 894
s 5330
= 2144 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 2142
= 901 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
imp 5344 1687
imp 5345 89
imp 297 5346
imp 5329 5347
imp 2140 5348
all 5349
all 5350
all 5351
* 1927 272
s 5353
= 713 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 137
= 300 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
= 260 2181
imp 5368 89
all 5369
imp 5370 89
+ 2186 122
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5379 89
imp 5367 5380
imp 5381 89
imp 5382 89
imp 5352 5383
imp 5384 89
imp 5385 89
imp 258 5386
imp 5387 89
imp 5388 89
imp 5314 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
spec 5296 137 1455
* 51 265
s 5399
= 227 5400
imp 5401 89
all 5402
imp 5403 89
* 1 5400
+ 5405 51
= 272 5406
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 5404 5411
imp 5412 89
= 288 251
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 249 5418
imp 5419 89
* 259 298
s 5421
= 179 5422
imp 5423 89
all 5424
imp 5425 89
* 1 5422
+ 5427 17
= 894 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5426 5433
imp 5434 89
= 300 290
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
imp 287 5440
imp 5441 89
* 305 298
s 5443
= 1585 5444
imp 5445 89
all 5446
imp 5447 89
* 1 5444
+ 5449 1583
= 894 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5448 5455
imp 5456 89
= 300 1606
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 1605 5462
imp 5463 89
imp 5464 89
imp 5457 5465
imp 5466 89
imp 5442 5467
imp 5435 5468
imp 1994 5469
all 5470
all 5471
all 5472
* 1001 265
s 5474
= 260 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 122
= 272 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
= 179 2015
imp 5489 89
all 5490
imp 5491 89
+ 2020 17
= 288 5493
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 5492 5498
imp 5499 89
imp 5500 89
imp 5488 5501
imp 5502 89
imp 5503 89
imp 5473 5504
imp 5505 89
imp 5506 89
imp 5420 5507
imp 5508 89
imp 5509 89
imp 5413 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
spec 5395 122 1455
* 51 288
s 5517
= 227 5518
imp 5519 89
all 5520
imp 5521 89
* 1 5518
+ 5523 51
= 265 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
imp 5522 5529
imp 5530 89
= 243 229
imp 5532 89
all 5533
imp 5534 89
+ 234 0
= 137 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5535 5541
imp 5542 89
* 259 300
s 5544
= 179 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 17
= 298 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
= 7 267
imp 5559 89
all 5560
imp 5561 89
+ 273 5
= 272 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5562 5568
imp 5569 89
* 305 300
s 5571
= 1300 5572
imp 5573 89
all 5574
imp 5575 89
* 1 5572
+ 5577 1298
= 298 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5576 5583
imp 5584 89
= 1316 307
imp 5586 89
all 5587
imp 5588 89
+ 312 1314
= 272 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5589 5595
imp 5596 89
imp 5597 89
imp 5585 5598
imp 5599 89
imp 5570 5600
imp 5558 5601
imp 1293 5602
all 5603
all 5604
all 5605
* 1338 288
s 5607
= 179 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 17
= 265 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5621 5036
imp 5622 89
imp 5623 89
imp 5606 5624
imp 5625 89
imp 5626 89
imp 5543 5627
imp 5628 89
imp 5629 89
imp 5531 5630
imp 5631 89
spec 5513 17 1455
mp 5531 1455 1455
mp 5543 1455 1455
= 713 4786
imp 5636 89
all 5637
imp 5638 89
* 712 298
s 5640
= 260 5641
imp 5642 89
all 5643
imp 5644 89
* 1 5641
+ 5646 122
= 894 5647
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
imp 5645 5652
imp 5653 89
* 712 272
s 5655
= 7 5656
imp 5657 89
all 5658
imp 5659 89
* 1 5656
+ 5661 5
= 300 5662
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
imp 5660 5667
imp 5668 89
* 122 1580
+ 5670 1582
s 5671
+ 5672 1
s 712
* 5674 298
s 5675
= 5673 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 5671
= 894 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
+ 122 1598
s 5690
+ 5691 1
* 5674 272
s 5693
= 5692 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 5690
= 300 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
imp 5707 89
imp 5689 5708
imp 5709 89
imp 5669 5710
imp 5654 5711
imp 5639 5712
= 961 4951
imp 5714 89
all 5715
imp 5716 89
* 714 894
s 5718
= 179 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 17
= 901 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
* 714 300
s 5733
= 7 5734
imp 5735 89
all 5736
imp 5737 89
* 1 5734
+ 5739 5
= 298 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
s 714
* 5748 894
s 5749
= 2144 5750
imp 5751 89
all 5752
imp 5753 89
* 1 5750
+ 5755 2142
= 901 5756
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 5754 5761
imp 5762 89
* 5748 300
s 5764
= 1674 5765
imp 5766 89
all 5767
imp 5768 89
* 1 5765
+ 5770 1672
= 298 5771
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 5769 5776
imp 5777 89
imp 5778 89
imp 5763 5779
imp 5780 89
imp 5747 5781
imp 5732 5782
imp 5717 5783
all 5784
= 260 5102
imp 5786 89
all 5787
imp 5788 89
* 259 901
s 5790
= 179 5791
imp 5792 89
all 5793
imp 5794 89
* 1 5791
+ 5796 17
= 899 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5795 5802
imp 5803 89
= 7 5422
imp 5805 89
all 5806
imp 5807 89
+ 5427 5
= 894 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5808 5814
imp 5815 89
* 305 901
s 5817
= 2269 5818
imp 5819 89
all 5820
imp 5821 89
* 1 5818
+ 5823 2267
= 899 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5822 5829
imp 5830 89
= 2285 5444
imp 5832 89
all 5833
imp 5834 89
+ 5449 2283
= 894 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 89
imp 5831 5844
imp 5845 89
imp 5816 5846
imp 5804 5847
imp 5789 5848
all 5849
all 5850
spec 5851 17 1455
spec 5785 5 5852
spec 5713 1 5853
+ 899 1
= 5855 2073
imp 5856 89
all 5857
imp 5858 89
= 713 1296
imp 5860 89
all 5861
imp 5862 89
+ 1296 1
= 5864 5
imp 5865 89
all 5866
imp 5867 89
= 713 5
imp 5869 89
all 5870
imp 5871 89
imp 5868 5872
imp 5863 5873
= 961 17
imp 5875 89
all 5876
imp 5877 89
= 961 5
imp 5879 89
all 5880
imp 5881 89
imp 118 5882
imp 5878 5883
all 5884
spec 135 178 1455
spec 5885 901 5886
spec 5874 1927 5887
mp 1293 5888 1455
spec 112 901 1455
mp 5859 5889 5890
mp 2077 5854 5891
mp 5558 5892 1455
mp 5570 5893 1455
intro 5894
intro 5895
intro 5896
gen 5897
gen 5898
gen 5899
mp 5606 1455 5900
mp 5621 1455 1455
mp 5035 5902 1455
intro 5903
mp 5623 5901 5904
intro 5905
mp 5626 5635 5906
intro 5907
mp 5629 5634 5908
intro 5909
mp 5632 5633 5910
intro 5911
mp 5515 5516 5912
intro 5913
mp 5397 5398 5914
intro 5915
mp 5298 5299 5916
intro 5917
mp 4840 1455 5918
* 2082 288
s 5920
= 1148 5921
imp 5922 89
all 5923
imp 5924 89
* 1 5921
+ 5926 1146
= 265 5927
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5925 5932
imp 5933 89
+ 1522 1
= 5935 5921
imp 5936 89
all 5937
imp 5938 89
+ 5926 300
= 265 5940
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
imp 5939 5945
imp 5946 89
+ 1338 1
s 1001
* 5949 265
s 5950
= 5948 5951
imp 5952 89
all 5953
imp 5954 89
* 1 5951
+ 5956 298
= 272 5957
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
imp 5955 5962
imp 5963 89
= 7 5951
imp 5965 89
all 5966
imp 5967 89
+ 5956 5
= 272 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
imp 5968 5974
imp 5975 89
= 300 1
imp 5976 5977
imp 5964 5978
s 1927
* 5980 272
s 5981
= 179 5982
imp 5983 89
all 5984
imp 5985 89
* 1 5982
+ 5987 17
= 300 5988
imp 5989 89
all 5990
imp 5991 89
imp 5992 89
imp 5986 5993
imp 5994 89
= 7 5982
imp 5996 89
all 5997
imp 5998 89
+ 5987 5
= 300 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
imp 6007 114
imp 5995 6008
all 6009
= 7 5545
imp 6011 89
all 6012
imp 6013 89
+ 5550 5
= 298 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6014 6020
imp 6021 89
imp 6022 114
imp 5558 6023
all 6024
all 6025
= 894 615
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 614 6031
imp 6032 89
= 894 290
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 287 6038
imp 6039 89
imp 6040 114
imp 6033 6041
all 6042
all 6043
all 6044
spec 769 288 1455
spec 6045 137 6046
spec 6026 1522 6047
spec 6010 272 6048
spec 5979 4842 6049
mp 5947 6050 1455
= 1164 2084
imp 6052 89
all 6053
imp 6054 89
+ 2089 1162
= 137 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
imp 6055 6061
imp 6062 89
imp 6063 89
imp 5934 6064
= 5948 1338
imp 6066 89
all 6067
imp 6068 89
+ 1001 1
= 6070 1001
imp 6071 89
all 6072
imp 6073 89
* 1001 137
s 6075
= 7 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 5
= 288 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
* 122 899
+ 6090 902
s 6091
+ 6092 1
= 6093 5951
imp 6094 89
all 6095
imp 6096 89
+ 5956 6091
= 272 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6097 6103
imp 6104 89
+ 122 918
s 6106
+ 6107 1
* 5949 137
s 6109
= 6108 6110
imp 6111 89
all 6112
imp 6113 89
* 1 6110
+ 6115 6106
= 288 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
imp 6123 89
imp 6105 6124
imp 6125 89
imp 6089 6126
imp 5488 6127
imp 6074 6128
+ 1927 1
= 6130 1927
imp 6131 89
all 6132
imp 6133 89
= 179 5354
imp 6135 89
all 6136
imp 6137 89
+ 5359 17
= 300 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6138 6144
imp 6145 89
* 1927 288
s 6147
= 7 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 5
= 265 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
= 1483 5982
imp 6162 89
all 6163
imp 6164 89
+ 5987 1481
= 300 6166
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
imp 6165 6171
imp 6172 89
* 5980 288
s 6174
= 1499 6175
imp 6176 89
all 6177
imp 6178 89
* 1 6175
+ 6180 1497
= 265 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6179 6186
imp 6187 89
imp 6188 89
imp 6173 6189
imp 6190 89
imp 6161 6191
imp 6146 6192
imp 6134 6193
all 6194
imp 2077 5602
all 6196
all 6197
spec 6198 300 1455
spec 6195 5 6199
spec 6129 1 6200
spec 102 1522 1455
mp 6069 6201 6202
mp 5621 6203 1455
mp 5035 6204 1455
mp 5934 1455 1455
intro 6206
intro 6207
mp 6065 6205 6208
intro 6209
dne 6210
mp 5934 6051 6211
mp 4843 1455 6212
= 1521 2084
imp 6214 89
all 6215
imp 6216 89
+ 2089 272
= 137 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6217 6223
imp 6224 89
= 5935 6110
imp 6226 89
all 6227
imp 6228 89
+ 6115 300
= 288 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6229 6235
imp 6236 89
= 7 6110
imp 6238 89
all 6239
imp 6240 89
+ 6115 5
= 288 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6241 6247
imp 6248 89
= 272 1
imp 6249 6250
imp 6237 6251
= 179 6175
imp 6253 89
all 6254
imp 6255 89
+ 6180 17
= 265 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6256 6262
imp 6263 89
= 7 6175
imp 6265 89
all 6266
imp 6267 89
+ 6180 5
= 265 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6268 6274
imp 6275 89
imp 6276 114
imp 6264 6277
all 6278
imp 5570 114
imp 281 6280
all 6281
all 6282
= 300 615
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 614 6288
imp 6289 89
imp 5442 114
imp 6290 6291
all 6292
all 6293
all 6294
spec 769 122 1455
spec 6295 17 6296
spec 6283 1522 6297
spec 6279 265 6298
spec 6252 2438 6299
mp 6225 6300 1455
mp 6063 1455 1455
intro 6302
intro 6303
mp 6065 6205 6304
intro 6305
dne 6306
mp 6063 6301 6307
mp 4844 6213 6308
intro 6309
mp 4847 5919 6310
intro 6311
mp 4850 5224 6312
intro 6313
mp 5222 5223 6314
intro 6315
mp 5174 1455 6316
intro 6317
gen 6318
mp 5037 5054 6319
intro 6320
dne 6321
mp 5023 1455 6322
intro 6323
gen 6324
mp 4873 4903 6325
intro 6326
dne 6327
intro 6328
mp 1265 1455 1455
intro 6330
intro 6331
mp 1267 1455 6332
intro 6333
dne 6334
mp 1265 6329 6335
intro 6336
mp 1253 1455 1455
intro 6338
intro 6339
mp 1267 1455 6340
intro 6341
dne 6342
mp 1253 6337 6343
intro 6344
mp 1268 1455 1455
intro 6346
intro 6347
mp 1270 1455 6348
intro 6349
dne 6350
mp 1268 6345 6351
intro 6352
mp 1009 1455 1455
intro 6354
intro 6355
mp 1270 1455 6356
intro 6357
dne 6358
mp 1009 6353 6359
intro 6360
mp 1271 1455 1455
intro 6362
intro 6363
mp 1273 1455 6364
intro 6365
dne 6366
mp 1271 6361 6367
intro 6368
mp 258 1455 1455
intro 6370
intro 6371
mp 1273 1455 6372
intro 6373
dne 6374
mp 258 6369 6375
intro 6376
mp 1274 1455 1455
intro 6378
intro 6379
mp 1276 1455 6380
intro 6381
dne 6382
mp 1274 6377 6383
intro 6384
mp 242 1455 1455
intro 6386
intro 6387
mp 1276 1455 6388
intro 6389
dne 6390
mp 242 6385 6391
intro 6392
mp 1277 6393 1455
mp 4856 1455 6394
intro 6395
gen 6396
mp 1279 1455 6397
intro 6398
dne 6399
mp 4757 1455 6400
intro 6401
gen 6402
mp 1282 1455 6403
intro 6404
dne 6405
mp 4681 1455 6406
intro 6407
gen 6408
mp 1285 1455 6409
intro 6410
dne 6411
mp 4667 1455 6412
intro 6413
gen 6414
mp 1288 1455 6415
intro 6416
dne 6417
intro 6418
gen 6419
gen 6420
gen 6421
gen 6422
gen 6423
mp 1417 4654 6424
intro 6425
= 5 0
imp 6427 89
imp 1790 6428
imp 6429 89
= 122 51
= 17 0
imp 6432 89
imp 6431 6433
imp 6434 89
= 137 51
= 122 0
imp 6437 89
imp 6436 6438
imp 6439 89
= 288 51
= 137 0
imp 6442 89
imp 6441 6443
imp 6444 89
* 51 137
s 6446
= 1521 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 272
= 288 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
= 7 6447
imp 6461 89
all 6462
imp 6463 89
+ 6452 5
= 288 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
= 265 1
imp 6472 6473
imp 6460 6474
= 179 5518
imp 6476 89
all 6477
imp 6478 89
+ 5523 17
= 265 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6479 6485
imp 6486 89
= 7 5518
imp 6488 89
all 6489
imp 6490 89
+ 5523 5
= 265 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 114
imp 6487 6500
all 6501
spec 6283 0 6297
spec 6502 288 6503
spec 6475 51 6504
mp 1197 6505 1455
mp 242 6506 1455
mp 6441 1455 6507
* 51 17
s 6509
= 944 6510
imp 6511 89
all 6512
imp 6513 89
* 1 6510
+ 6515 265
= 122 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6514 6521
imp 6522 89
= 7 6510
imp 6524 89
all 6525
imp 6526 89
+ 6515 5
= 122 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
= 288 1
imp 6535 6536
imp 6523 6537
= 179 229
imp 6539 89
all 6540
imp 6541 89
+ 234 17
= 137 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6542 6548
imp 6549 89
= 7 229
imp 6551 89
all 6552
imp 6553 89
+ 234 5
= 137 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 114
imp 6550 6563
all 6564
= 265 615
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 614 6570
imp 6571 89
= 265 290
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 287 6577
imp 6578 89
imp 6579 114
imp 6572 6580
all 6581
all 6582
all 6583
spec 769 5 1455
spec 6584 1 6585
spec 767 0 6586
spec 6565 137 6587
spec 6538 0 6588
mp 1209 6589 1455
mp 258 6590 1455
mp 6442 6508 6591
intro 6592
intro 6593
mp 1209 1455 1455
intro 6595
intro 6596
mp 1211 1455 6597
intro 6598
dne 6599
mp 1209 6594 6600
intro 6601
mp 1197 1455 1455
intro 6603
intro 6604
mp 1211 1455 6605
intro 6606
dne 6607
mp 1197 6602 6608
intro 6609
mp 1212 1455 1455
intro 6611
intro 6612
mp 1214 1455 6613
intro 6614
dne 6615
mp 1212 6610 6616
intro 6617
mp 1185 1455 1455
intro 6619
intro 6620
mp 1214 1455 6621
intro 6622
dne 6623
mp 1185 6618 6624
intro 6625
mp 1215 1455 1455
intro 6627
intro 6628
mp 1217 1455 6629
intro 6630
dne 6631
mp 1215 6626 6632
intro 6633
mp 1217 1455 6372
intro 6635
dne 6636
mp 258 6634 6637
intro 6638
mp 1218 1455 1455
intro 6640
intro 6641
mp 1220 1455 6642
intro 6643
dne 6644
mp 1218 6639 6645
intro 6646
mp 1220 1455 6388
intro 6648
dne 6649
mp 242 6647 6650
intro 6651
mp 1221 6652 1455
mp 6445 1455 6653
intro 6654
gen 6655
mp 1223 1455 6656
intro 6657
dne 6658
mp 6440 1455 6659
intro 6660
gen 6661
mp 1226 1455 6662
intro 6663
dne 6664
mp 6435 1455 6665
intro 6666
gen 6667
mp 1229 1455 6668
intro 6669
dne 6670
mp 6430 1455 6671
intro 6672
gen 6673
mp 1232 1455 6674
intro 6675
dne 6676
intro 6677
gen 6678
gen 6679
gen 6680
gen 6681
mp 1241 6426 6682
intro 6683
spec 1112 1 1455
+ 4435 51
= 59 6686
imp 6687 89
all 6688
imp 6689 89
= 59 4435
imp 6691 89
all 6692
imp 6693 89
* 288 1418
= 70 6695
imp 6696 89
all 6697
imp 6698 89
+ 6695 5
= 70 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 1092
imp 6699 6705
spec 1131 1 1455
spec 1130 1747 6707
spec 6706 51 6708
* 496 122
* 1460 137
= 6711 1
= 1 4435
refl 1747
law 6714
subst 6713 1747 3592 4456 6715
* 1460 1
* 17 70
= 6717 6718
spec 2855 5 2856
spec 6719 122 6720
subst 6712 3592 1747 6716 6721
= 59 1460
imp 6723 89
all 6724
imp 6725 89
= 70 1418
imp 6727 89
all 6728
imp 6729 89
* 1418 5
= 70 6731
imp 6732 89
all 6733
imp 6734 89
imp 6730 6735
spec 407 1 1455
spec 406 496 6737
spec 6736 122 6738
= 70 122
imp 6740 89
all 6741
imp 6742 89
= 70 158
imp 6744 89
all 6745
imp 6746 89
imp 6743 6747
spec 406 5 6737
spec 6748 5 6749
mp 426 6750 1455
mp 6726 6739 6751
subst 1092 6710 1747 6722 6752
mp 6694 6709 6753
= 70 137
imp 6755 89
all 6756
imp 6757 89
= 70 2870
imp 6759 89
all 6760
imp 6761 89
imp 6758 6762
spec 406 17 6737
spec 6763 17 6764
mp 572 6765 1455
subst 1092 1460 1748 1455 6766
mp 6690 6754 6767
mp 1110 6685 6768
intro 6769
intro 6770
gen 6771
intro 6772
gen 6773
gen 6774
gen 6775
mp 1143 6684 6776
intro 6777
= 2942 17
imp 6779 89
all 6780
imp 6781 89
+ 122 17
= 2942 6783
imp 6784 89
all 6785
= 1394 122
imp 6787 89
all 6788
imp 6789 89
+ 137 122
+ 6791 1
= 6792 137
imp 6793 89
all 6794
imp 6795 89
= 2054 5
imp 6797 89
all 6798
imp 6799 89
subst 2480 17 0 1455 2482
spec 97 137 1455
subst 6800 0 17 6801 6802
intro 6803
= 123 0
imp 6805 89
all 6806
imp 6807 89
spec 1118 17 1455
+ 122 137
+ 6810 1
+ 0 137
= 6811 6812
imp 6813 89
all 6814
imp 6815 89
+ 3948 1
+ 0 5
= 6817 6818
imp 6819 89
all 6820
imp 6821 89
= 138 0
imp 6823 89
all 6824
imp 6825 89
imp 6822 6826
+ 628 1
= 6828 18
imp 6829 89
all 6830
imp 6831 89
+ 288 1
= 6833 17
imp 6834 89
all 6835
imp 6836 89
imp 6832 6837
all 6838
spec 176 17 1455
spec 6839 0 6840
spec 6827 122 6841
= 6792 6812
imp 6843 89
all 6844
imp 6845 89
= 6811 6791
imp 6847 89
all 6848
imp 6849 89
+ 137 288
+ 6851 1
+ 288 137
= 6852 6853
imp 6854 89
all 6855
imp 6856 89
+ 6853 1
= 6858 5
imp 6859 89
all 6860
imp 6861 89
= 6852 5
imp 6863 89
all 6864
imp 6865 89
imp 6862 6866
imp 6857 6867
+ 0 122
+ 288 265
+ 6870 1
= 6871 17
imp 6872 89
all 6873
imp 6874 89
= 6871 5
imp 6876 89
all 6877
imp 6878 89
imp 118 6879
imp 6875 6880
all 6881
+ 17 122
spec 135 6883 1455
spec 6882 6783 6884
spec 6868 6869 6885
= 6883 6783
= 6810 1
imp 6888 6866
spec 120 6883 1455
spec 6889 6783 6890
= 1 6791
+ 1 137
= 138 6893
spec 15 122 1455
spec 6894 17 6895
refl 6783
law 6897
subst 6892 6783 6883 6896 6898
mp 6887 6891 6899
mp 6850 6886 6900
= 138 6812
imp 6902 89
all 6903
imp 6904 89
= 6858 288
imp 6906 89
all 6907
imp 6908 89
= 6833 5
imp 6910 89
all 6911
imp 6912 89
imp 6913 6862
imp 6909 6914
+ 265 288
+ 6916 1
= 6917 17
imp 6918 89
all 6919
imp 6920 89
= 6917 5
imp 6922 89
all 6923
imp 6924 89
imp 118 6925
imp 6921 6926
all 6927
spec 135 6783 1455
spec 6928 122 6929
spec 6915 6869 6930
mp 6796 6931 1455
= 122 6869
= 137 1
imp 6934 6913
spec 120 122 1455
spec 6935 6869 6936
= 1 6812
spec 3 122 1455
refl 6869
law 6940
subst 6938 6869 122 6939 6941
mp 6933 6937 6942
mp 6905 6932 6943
mp 6846 6901 6944
mp 6816 6842 6945
mp 6808 6809 6946
mp 6432 6804 6947
intro 6948
+ 3147 1
= 6950 137
imp 6951 89
all 6952
imp 6953 89
= 6792 3147
imp 6955 89
all 6956
imp 6957 89
* 265 17
= 6858 6959
imp 6960 89
all 6961
imp 6962 89
+ 6959 1
= 6964 5
imp 6965 89
all 6966
imp 6967 89
imp 6968 6862
imp 6963 6969
spec 6928 2942 6929
spec 6970 122 6971
= 6783 2942
= 6791 1
imp 6974 6862
spec 120 6783 1455
spec 6975 2942 6976
= 1 3147
refl 2942
law 6979
subst 6978 2942 6783 1455 6980
mp 6973 6977 6981
mp 6958 6972 6982
* 288 17
+ 6984 1
= 6985 137
imp 6986 89
all 6987
imp 6988 89
= 6950 6984
imp 6990 89
all 6991
imp 6992 89
* 265 122
= 6964 6994
imp 6995 89
all 6996
imp 6997 89
+ 6994 1
= 6999 5
imp 7000 89
all 7001
imp 7002 89
imp 7003 6968
imp 6998 7004
* 272 122
+ 7006 1
= 7007 17
imp 7008 89
all 7009
imp 7010 89
= 7007 5
imp 7012 89
all 7013
imp 7014 89
imp 118 7015
imp 7011 7016
all 7017
spec 135 2942 1455
spec 7018 2870 7019
spec 7005 122 7020
= 6833 288
imp 7022 89
all 7023
imp 7024 89
+ 265 1
= 7026 265
imp 7027 89
all 7028
imp 7029 89
= 6964 2476
imp 7031 89
all 7032
imp 7033 89
imp 118 7034
imp 7030 7035
+ 272 1
= 7037 272
imp 7038 89
all 7039
imp 7040 89
* 272 17
+ 7042 1
* 272 5
= 7043 7044
imp 7045 89
all 7046
imp 7047 89
imp 118 7048
imp 7041 7049
all 7050
+ 300 1
= 7052 122
imp 7053 89
all 7054
imp 7055 89
* 300 17
+ 7057 1
= 7058 158
imp 7059 89
all 7060
imp 7061 89
imp 118 7062
imp 7056 7063
all 7064
all 7065
spec 167 137 1455
spec 7066 137 7067
spec 7051 1 7068
spec 7036 5 7069
spec 102 137 1455
mp 7025 7070 7071
imp 430 422
spec 216 5 1455
spec 7073 1 7074
mp 210 7075 1455
mp 214 7072 7076
mp 6993 7021 7077
= 2870 122
= 6984 1
imp 7080 7003
spec 120 2870 1455
spec 7081 122 7082
mp 7079 7083 1455
mp 6989 7078 7084
mp 6954 6983 7085
mp 6796 6949 7086
mp 6790 1455 7087
intro 7088
= 2054 137
imp 7090 89
all 7091
imp 7092 89
spec 7091 1 1455
+ 137 1394
= 7095 6791
+ 1 2476
= 7097 6893
= 2476 137
imp 7098 7099
+ 1 7042
= 7101 13
= 7042 5
imp 7102 7103
all 7104
spec 46 1394 1455
spec 7105 122 7106
spec 7100 137 7107
+ 288 2476
= 7109 1
+ 6984 1394
+ 6994 2476
= 7112 1
* 288 25
* 265 145
= 7115 1
= 7115 2054
refl 7114
law 7118
subst 7117 25 5 1455 7119
subst 7116 3147 6791 1455 7120
= 1 7115
* 265 123
+ 6994 2054
= 7123 7124
* 272 8
+ 7044 2220
= 7126 7127
all 7128
spec 74 288 1455
spec 7129 17 7130
spec 7125 1 7131
subst 7122 7114 7111 7132 7119
subst 7113 7114 6791 7121 7133
= 7109 7097
= 1 6994
refl 6984
law 7137
subst 7136 6984 137 1455 7138
refl 7095
law 7140
subst 7135 137 6984 7139 7141
subst 7110 7111 6791 7134 7142
mp 7096 7108 7143
mp 6787 7094 7144
intro 7145
mp 7093 1455 7146
intro 7147
gen 7148
mp 117 1455 7149
intro 7150
dne 7151
mp 6790 1455 7152
intro 7153
mp 210 7089 7154
intro 7155
dne 7156
mp 6790 1455 7157
intro 7158
gen 7159
mp 6786 1455 7160
intro 7161
dne 7162
mp 6782 1455 7163
intro 7164
gen 7165
mp 399 1455 7166
intro 7167
dne 7168
intro 7169
intro 7170
gen 7171
gen 7172
gen 7173
mp 1132 6778 7174
intro 7175
spec 224 1 1455
spec 223 0 7177
mp 1117 7178 1455
spec 107 1 1455
mp 107 7179 7180
intro 7181
gen 7182
mp 1119 7176 7183
intro 7184
spec 1105 1 1455
spec 1104 51 7186
mp 1110 7187 1455
spec 92 1 1455
mp 92 7188 7189
intro 7190
gen 7191
mp 1113 7185 7192
intro 7193
= 17 1
imp 422 7195
imp 131 7196
spec 224 5 1455
spec 7197 1 7198
imp 202 131
imp 1127 7200
spec 1095 5 1455
spec 7201 1 7202
mp 1092 7203 1455
mp 202 7204 1455
mp 118 7199 7205
spec 1095 1 1455
spec 1094 5 7207
mp 426 7208 1455
mp 6428 7209 1455
mp 214 7206 7210
mp 114 1455 7211
intro 7212
subst 1750 5 0 1455 1878
subst 114 0 5 7214 1455
intro 7215
= 48 17
imp 7217 89
all 7218
imp 7219 89
spec 1101 5 1455
subst 572 1 0 1455 1455
mp 7220 7221 7222
mp 6427 7216 7223
subst 1882 1 5 7224 1890
mp 114 1455 7225
intro 7226
mp 202 7213 7227
intro 7228
dne 7229
mp 114 1455 7230
intro 7231
subst 1882 1 0 1455 1890
subst 7195 0 1 7233 1455
intro 7234
spec 1101 1 1455
subst 426 5 0 1455 1455
mp 1100 7236 7237
mp 201 7235 7238
mp 114 1455 7239
intro 7240
mp 6428 7232 7241
intro 7242
dne 7243
intro 7244
intro 7245
gen 7246
gen 7247
mp 1106 7194 7248
intro 7249
spec 49 1 1455
* 0 5
= 1 7252
refl 48
law 7254
subst 7253 48 5 1455 7255
subst 7195 48 0 7251 7256
mp 6427 1455 7257
intro 7258
gen 7259
mp 1099 1455 7260
intro 7261
dne 7262
intro 7263
gen 7264
mp 1102 7250 7265
intro 7266
+ 158 1
= 7268 17
imp 7269 89
all 7270
imp 7271 89
= 123 158
imp 7273 89
all 7274
imp 7275 89
= 138 156
imp 7277 89
all 7278
imp 7279 89
= 157 5
imp 7281 89
all 7282
imp 7283 89
imp 7284 774
imp 7280 7285
imp 118 6913
imp 6837 7287
all 7288
spec 135 17 1455
spec 7289 70 7290
spec 7286 5 7291
= 138 2870
imp 7293 89
all 7294
imp 7295 89
imp 387 7296
spec 417 17 1455
spec 7297 1 7298
= 0 1
imp 7300 89
imp 7301 387
imp 107 7302
spec 220 0 1455
spec 7303 1 7304
mp 107 7305 7180
refl 0
law 7307
subst 201 0 1 1455 7308
mp 201 1455 7309
intro 7310
mp 7301 7306 7311
mp 387 7299 7312
mp 7276 7292 7313
= 158 1
imp 7315 7284
spec 120 70 1455
spec 7316 5 7317
mp 1089 7318 1455
mp 7272 7314 7319
intro 7320
= 158 396
refl 70
law 7323
subst 7322 1 0 1455 7324
subst 7315 1904 0 1906 7325
= 1 158
subst 7327 70 5 1455 7324
subst 7195 70 0 7326 7328
mp 6427 1455 7329
intro 7330
mp 202 7321 7331
mp 127 1455 7332
intro 7333
gen 7334
mp 1091 1455 7335
intro 7336
dne 7337
intro 7338
intro 7339
gen 7340
gen 7341
mp 1096 7267 7342
intro 7343
imp 1289 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 1085 7350
all 7351
imp 1233 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
ind 1085
* 17 894
* 298 5
+ 7360 7361
s 7362
+ 7363 1
= 7364 307
imp 7365 89
all 7366
imp 7367 89
+ 312 7362
= 272 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7368 7374
imp 7375 89
+ 17 2434
s 7377
+ 7378 1
= 7379 326
imp 7380 89
all 7381
imp 7382 89
+ 331 7377
= 288 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7383 7389
imp 7390 89
imp 7391 89
imp 7376 7392
imp 7393 89
imp 297 7394
imp 281 7395
imp 264 7396
all 7397
all 7398
all 7399
imp 242 1210
imp 7401 89
imp 7402 89
imp 7400 7403
imp 7404 89
imp 7405 89
imp 258 7406
imp 7407 89
imp 7408 89
imp 242 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
spec 7356 51 1455
spec 7424 0 1455
+ 7360 301
s 7429
+ 7430 1
= 7431 307
imp 7432 89
all 7433
imp 7434 89
+ 312 7429
= 272 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
imp 7443 7392
imp 7444 89
imp 297 7445
imp 281 7446
imp 264 7447
all 7448
all 7449
all 7450
imp 7451 352
imp 7452 89
imp 7453 89
imp 258 7454
imp 7455 89
imp 7456 89
imp 242 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
spec 373 5 1455
spec 7471 1 7472
mp 372 7428 7473
intro 7474
mp 7426 7427 7475
intro 7476
mp 7358 7359 7477
= 944 1938
imp 7479 89
all 7480
imp 7481 89
+ 1943 265
= 137 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 1967
imp 7491 89
imp 7492 89
imp 1935 7493
imp 7494 89
imp 7495 89
imp 258 7496
imp 7497 89
imp 7498 89
imp 242 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 2136 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
* 272 894
* 298 265
+ 7526 7527
s 7528
+ 7529 1
= 7530 1938
imp 7531 89
all 7532
imp 7533 89
+ 1943 7528
= 137 7535
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 7534 7540
imp 7541 89
imp 7542 1967
imp 7543 89
imp 7544 89
imp 1935 7545
imp 7546 89
imp 7547 89
imp 258 7548
imp 7549 89
imp 7550 89
imp 242 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
+ 2675 396
spec 7523 7569 1455
+ 5 2898
spec 7566 7571 1455
* 298 288
+ 7526 7573
s 7574
+ 7575 1
= 7576 1938
imp 7577 89
all 7578
imp 7579 89
+ 1943 7574
= 137 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
* 288 894
+ 272 7589
s 7590
+ 7591 1
= 7592 1953
imp 7593 89
all 7594
imp 7595 89
+ 1958 7590
= 17 7597
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 7596 7602
imp 7603 89
imp 7604 89
imp 7588 7605
imp 7606 89
imp 7607 89
imp 1935 7608
imp 7609 89
imp 7610 89
imp 258 7611
imp 7612 89
imp 7613 89
imp 242 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 1576 7628
* 265 901
* 894 288
+ 7630 7631
s 7632
+ 7633 1
= 7634 2084
imp 7635 89
all 7636
imp 7637 89
+ 2089 7632
= 137 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7638 7644
imp 7645 89
* 288 901
+ 265 7647
s 7648
+ 7649 1
= 7650 2099
imp 7651 89
all 7652
imp 7653 89
+ 2104 7648
= 17 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7654 7660
imp 7661 89
imp 7662 89
imp 7646 7663
imp 7664 89
imp 7665 89
imp 2081 7666
imp 7667 89
imp 7668 89
imp 258 7669
imp 7670 89
imp 7671 89
imp 242 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
imp 1392 7686
all 7687
* 265 899
* 901 288
+ 7689 7690
s 7691
+ 7692 1
= 7693 1017
imp 7694 89
all 7695
imp 7696 89
+ 1022 7691
= 137 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7697 7703
imp 7704 89
* 288 899
+ 265 7706
s 7707
+ 7708 1
= 7709 1036
imp 7710 89
all 7711
imp 7712 89
+ 1041 7707
= 17 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7713 7719
imp 7720 89
imp 7721 89
imp 7705 7722
imp 7723 89
imp 7724 89
imp 2243 7725
imp 7726 89
imp 7727 89
imp 258 7728
imp 7729 89
imp 7730 89
imp 242 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 1642 7745
all 7746
all 7747
* 265 1296
+ 7749 1011
s 7750
+ 7751 1
= 7752 1017
imp 7753 89
all 7754
imp 7755 89
+ 1022 7750
= 137 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
* 288 1296
+ 265 7765
s 7766
+ 7767 1
= 7768 1036
imp 7769 89
all 7770
imp 7771 89
+ 1041 7766
= 17 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7772 7778
imp 7779 89
imp 7780 89
imp 7764 7781
imp 7782 89
imp 7783 89
imp 2351 7784
imp 7785 89
imp 7786 89
imp 258 7787
imp 7788 89
imp 7789 89
imp 242 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
all 7802
imp 7803 89
imp 1715 7804
all 7805
all 7806
all 7807
spec 1078 137 1455
spec 7808 122 7809
spec 7748 17 7810
spec 7688 5 7811
spec 7629 1 7812
mp 1000 7813 1455
mp 1073 7572 7814
intro 7815
mp 7568 7570 7816
intro 7817
mp 7525 1455 7818
intro 7819
gen 7820
mp 1081 1455 7821
intro 7822
dne 7823
mp 7519 1455 7824
intro 7825
gen 7826
mp 1084 1455 7827
intro 7828
dne 7829
intro 7830
gen 7831
mp 7352 7478 7832
gen 7833
gen 7834
mp 1088 7344 7835
intro 7836
* 265 894
+ 272 7838
s 7839
+ 7840 1
= 7841 1953
imp 7842 89
all 7843
imp 7844 89
+ 1958 7839
= 17 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7845 7851
imp 7852 89
imp 7853 89
imp 7542 7854
imp 7855 89
imp 7856 89
imp 1935 7857
imp 7858 89
imp 7859 89
imp 258 7860
imp 7861 89
imp 7862 89
imp 242 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
* 300 901
* 894 272
+ 7878 7879
s 7880
+ 7881 1
= 7882 2084
imp 7883 89
all 7884
imp 7885 89
+ 2089 7880
= 137 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
* 272 901
+ 300 7895
s 7896
+ 7897 1
= 7898 2099
imp 7899 89
all 7900
imp 7901 89
+ 2104 7896
= 17 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7902 7908
imp 7909 89
imp 7910 89
imp 7894 7911
imp 7912 89
imp 7913 89
imp 2081 7914
imp 7915 89
imp 7916 89
imp 258 7917
imp 7918 89
imp 7919 89
imp 242 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
= 260 4786
imp 7935 89
all 7936
imp 7937 89
imp 7938 1618
all 7939
all 7940
all 7941
* 298 899
* 901 300
+ 7943 7944
s 7945
+ 7946 1
* 5949 122
s 7948
= 7947 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 7945
= 137 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
* 300 899
+ 298 7963
s 7964
+ 7965 1
* 5949 5
s 7967
= 7966 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 7964
= 17 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
imp 7981 89
imp 7962 7982
imp 7983 89
imp 7984 89
imp 7942 7985
imp 7986 89
imp 7987 89
imp 258 7988
imp 7989 89
imp 7990 89
imp 242 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
= 260 4951
imp 8006 89
all 8007
imp 8008 89
imp 8009 2160
all 8010
all 8011
all 8012
* 894 1296
* 899 298
+ 8014 8015
s 8016
+ 8017 1
* 5980 122
s 8019
= 8018 8020
imp 8021 89
all 8022
imp 8023 89
* 1 8020
+ 8025 8016
= 137 8026
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
imp 8024 8031
imp 8032 89
* 298 1296
+ 894 8034
s 8035
+ 8036 1
* 5980 5
s 8038
= 8037 8039
imp 8040 89
all 8041
imp 8042 89
* 1 8039
+ 8044 8035
= 17 8045
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 8043 8050
imp 8051 89
imp 8052 89
imp 8033 8053
imp 8054 89
imp 8055 89
imp 8013 8056
imp 8057 89
imp 8058 89
imp 258 8059
imp 8060 89
imp 8061 89
imp 242 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
= 7882 2099
imp 8077 89
all 8078
imp 8079 89
+ 2104 7880
= 17 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
= 179 1927
imp 8089 89
all 8090
imp 8091 89
imp 8092 837
all 8093
all 8094
imp 8095 89
imp 8088 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
= 260 7968
imp 8104 89
all 8105
imp 8106 89
+ 7973 122
= 17 8108
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
imp 8107 8113
imp 8114 89
= 179 2073
imp 8116 89
all 8117
imp 8118 89
imp 868 482
imp 8119 8120
all 8121
all 8122
imp 8123 89
imp 8115 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
* 288 300
* 272 137
+ 8133 8134
* 178 298
s 8136
= 7 8137
imp 8138 89
all 8139
imp 8140 89
* 1 8137
+ 8142 5
= 894 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8141 8148
imp 8149 89
imp 8150 482
imp 821 8151
all 8152
all 8153
imp 8154 89
imp 817 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
all 8163
= 901 829
imp 8165 89
all 8166
imp 8167 89
imp 8168 89
imp 827 8169
imp 8170 89
imp 8171 482
imp 821 8172
all 8173
all 8174
imp 8175 89
imp 817 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
all 8184
all 8185
spec 852 122 1455
spec 8186 17 8187
spec 8164 943 8188
spec 8132 8135 8189
imp 5789 2302
all 8191
all 8192
all 8193
* 901 1294
* 1296 894
+ 8195 8196
s 8197
+ 8198 1
s 2073
* 8200 122
s 8201
= 8199 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 8197
= 137 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
* 894 1294
+ 901 8216
s 8217
+ 8218 1
* 8200 5
s 8220
= 8219 8221
imp 8222 89
all 8223
imp 8224 89
* 1 8221
+ 8226 8217
= 17 8227
imp 8228 89
all 8229
imp 8230 89
imp 8231 89
imp 8225 8232
imp 8233 89
imp 8234 89
imp 8215 8235
imp 8236 89
imp 8237 89
imp 8194 8238
imp 8239 89
imp 8240 89
imp 258 8241
imp 8242 89
imp 8243 89
imp 242 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
imp 8255 89
all 8256
imp 8257 89
s 1654
= 260 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 4781
all 8264
all 8265
all 8266
* 899 1580
* 1294 901
+ 8268 8269
s 8270
+ 8271 1
s 4786
* 8273 122
s 8274
= 8272 8275
imp 8276 89
all 8277
imp 8278 89
* 1 8275
+ 8280 8270
= 137 8281
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
imp 8279 8286
imp 8287 89
* 901 1580
+ 899 8289
s 8290
+ 8291 1
* 8273 5
s 8293
= 8292 8294
imp 8295 89
all 8296
imp 8297 89
* 1 8294
+ 8299 8290
= 17 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
imp 8298 8305
imp 8306 89
imp 8307 89
imp 8288 8308
imp 8309 89
imp 8310 89
imp 8267 8311
imp 8312 89
imp 8313 89
imp 258 8314
imp 8315 89
imp 8316 89
imp 242 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
= 179 4786
imp 8332 89
all 8333
imp 8334 89
imp 8335 837
all 8336
all 8337
imp 8338 89
imp 8052 8339
imp 8340 89
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
all 8345
= 260 8221
imp 8347 89
all 8348
imp 8349 89
+ 8226 122
= 17 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8350 8356
imp 8357 89
= 179 4951
imp 8359 89
all 8360
imp 8361 89
imp 8362 8120
all 8363
all 8364
imp 8365 89
imp 8358 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
spec 8164 1522 8188
spec 8374 7839 8375
s 2264
= 260 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 4946
all 8382
all 8383
all 8384
* 1296 1654
* 1580 899
+ 8386 8387
s 8388
+ 8389 1
s 4951
* 8391 122
s 8392
= 8390 8393
imp 8394 89
all 8395
imp 8396 89
* 1 8393
+ 8398 8388
= 137 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8397 8404
imp 8405 89
* 899 1654
+ 1296 8407
s 8408
+ 8409 1
* 8391 5
s 8411
= 8410 8412
imp 8413 89
all 8414
imp 8415 89
* 1 8412
+ 8417 8408
= 17 8418
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 8416 8423
imp 8424 89
imp 8425 89
imp 8406 8426
imp 8427 89
imp 8428 89
imp 8385 8429
imp 8430 89
imp 8431 89
imp 258 8432
imp 8433 89
imp 8434 89
imp 242 8435
imp 8436 89
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
s 2372
= 260 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 5097
all 8455
all 8456
all 8457
* 1294 2264
* 1654 1296
+ 8459 8460
s 8461
+ 8462 1
s 5102
* 8464 122
s 8465
= 8463 8466
imp 8467 89
all 8468
imp 8469 89
* 1 8466
+ 8471 8461
= 137 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8470 8477
imp 8478 89
* 1296 2264
+ 1294 8480
s 8481
+ 8482 1
* 8464 5
s 8484
= 8483 8485
imp 8486 89
all 8487
imp 8488 89
* 1 8485
+ 8490 8481
= 17 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8489 8496
imp 8497 89
imp 8498 89
imp 8479 8499
imp 8500 89
imp 8501 89
imp 8458 8502
imp 8503 89
imp 8504 89
imp 258 8505
imp 8506 89
imp 8507 89
imp 242 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
= 272 235
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
imp 233 8527
imp 8528 89
= 894 274
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 271 8534
imp 8535 89
= 894 4918
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 4917 8541
imp 8542 89
imp 8543 4942
imp 8544 89
imp 297 8545
imp 8536 8546
imp 8381 8547
all 8548
all 8549
all 8550
= 272 8399
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8397 8556
imp 8557 89
imp 8558 8426
imp 8559 89
imp 8560 89
imp 8551 8561
imp 8562 89
imp 8563 89
imp 258 8564
imp 8565 89
imp 8566 89
imp 8529 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
spec 8520 122 1455
= 4765 5572
imp 8580 89
all 8581
imp 8582 89
+ 5577 4763
= 298 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
imp 8591 2405
imp 8592 89
imp 297 8593
imp 5558 8594
imp 8263 8595
all 8596
all 8597
all 8598
* 8273 288
s 8600
= 8272 8601
imp 8602 89
all 8603
imp 8604 89
* 1 8601
+ 8606 8270
= 265 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8605 8612
imp 8613 89
imp 8614 8308
imp 8615 89
imp 8616 89
imp 8599 8617
imp 8618 89
imp 8619 89
imp 258 8620
imp 8621 89
imp 8622 89
imp 5531 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
spec 8576 17 1455
= 227 6447
imp 8633 89
all 8634
imp 8635 89
+ 6452 51
= 288 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8636 8642
imp 8643 89
= 122 251
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
imp 249 8649
imp 8650 89
* 259 272
s 8652
= 179 8653
imp 8654 89
all 8655
imp 8656 89
* 1 8653
+ 8658 17
= 300 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8657 8664
imp 8665 89
* 305 272
s 8667
= 2269 8668
imp 8669 89
all 8670
imp 8671 89
* 1 8668
+ 8673 2267
= 300 8674
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8672 8679
imp 8680 89
= 265 2290
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 2289 8686
imp 8687 89
imp 8688 89
imp 8681 8689
imp 8690 89
imp 6579 8691
imp 8666 8692
imp 5789 8693
all 8694
all 8695
all 8696
* 8200 137
s 8698
= 8199 8699
imp 8700 89
all 8701
imp 8702 89
* 1 8699
+ 8704 8197
= 288 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 8703 8710
imp 8711 89
= 122 8227
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8225 8717
imp 8718 89
imp 8719 89
imp 8712 8720
imp 8721 89
imp 8722 89
imp 8697 8723
imp 8724 89
imp 8725 89
imp 8651 8726
imp 8727 89
imp 8728 89
imp 8644 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
spec 8629 5 1455
spec 8732 1 1455
= 243 1927
imp 8737 89
all 8738
imp 8739 89
= 243 2073
imp 8741 89
all 8742
imp 8743 89
* 51 300
s 8745
= 7 8746
imp 8747 89
all 8748
imp 8749 89
* 1 8746
+ 8751 5
= 298 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
imp 8750 8757
imp 8758 89
imp 8759 6472
imp 8744 8760
imp 8150 4886
imp 8335 8762
all 8763
spec 8764 0 1455
spec 8761 51 8765
spec 378 894 1455
mp 8740 8766 8767
mp 5314 8768 1455
mp 242 1455 8769
= 243 5518
imp 8771 89
all 8772
imp 8773 89
+ 5523 0
= 265 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8774 8780
imp 8781 89
= 7 5400
imp 8783 89
all 8784
imp 8785 89
+ 5405 5
= 272 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8786 8792
imp 8793 89
imp 8794 6535
imp 8744 8795
spec 8337 0 1455
spec 8796 0 8797
mp 8740 8798 8767
mp 8782 8799 1455
mp 258 1455 8800
= 17 1296
imp 8802 89
+ 305 1
= 8804 4951
imp 8805 89
all 8806
imp 8807 89
+ 5674 1
= 8809 5102
imp 8810 89
all 8811
imp 8812 89
* 5674 901
s 8814
= 7 8815
imp 8816 89
all 8817
imp 8818 89
* 1 8815
+ 8820 5
= 899 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8819 8826
imp 8827 89
= 7 5694
imp 8829 89
all 8830
imp 8831 89
+ 5699 5
= 300 8833
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
imp 8832 8838
imp 8839 89
imp 8828 8840
imp 8813 8841
* 1294 1
+ 1598 8843
= 179 8259
imp 8845 89
all 8846
imp 8847 89
* 178 899
s 8849
= 7 8850
imp 8851 89
all 8852
imp 8853 89
* 1 8850
+ 8855 5
= 1296 8856
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8854 8861
imp 8862 89
imp 8863 868
imp 8848 8864
all 8865
spec 8866 178 1455
spec 8842 8844 8867
= 8809 6
imp 8869 89
all 8870
imp 8871 89
imp 5872 8872
spec 185 178 1455
spec 8873 1296 8874
mp 2140 8875 1455
mp 8808 8868 8876
= 1674 5572
imp 8878 89
all 8879
imp 8880 89
+ 5577 1672
= 298 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8881 8887
imp 8888 89
imp 8889 89
imp 5344 8890
= 713 1580
imp 8892 89
all 8893
imp 8894 89
* 712 901
s 8896
= 260 8897
imp 8898 89
all 8899
imp 8900 89
* 1 8897
+ 8902 122
= 899 8903
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8901 8908
imp 8909 89
= 7 5641
imp 8911 89
all 8912
imp 8913 89
+ 5646 5
= 894 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8914 8920
imp 8921 89
* 122 2264
+ 8923 2266
s 8924
+ 8925 1
= 8926 8815
imp 8927 89
all 8928
imp 8929 89
+ 8820 8924
= 899 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8930 8936
imp 8937 89
+ 122 2282
s 8939
+ 8940 1
= 8941 5676
imp 8942 89
all 8943
imp 8944 89
+ 5681 8939
= 894 8946
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 8945 8951
imp 8952 89
imp 8953 89
imp 8938 8954
imp 8955 89
imp 8922 8956
imp 8910 8957
imp 8895 8958
= 961 1654
imp 8960 89
all 8961
imp 8962 89
* 714 899
s 8964
= 179 8965
imp 8966 89
all 8967
imp 8968 89
* 1 8965
+ 8970 17
= 1296 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8969 8976
imp 8977 89
= 7 5719
imp 8979 89
all 8980
imp 8981 89
+ 5724 5
= 901 8983
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 8982 8988
imp 8989 89
* 5748 899
s 8991
= 4765 8992
imp 8993 89
all 8994
imp 8995 89
* 1 8992
+ 8997 4763
= 1296 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8996 9003
imp 9004 89
= 2392 5750
imp 9006 89
all 9007
imp 9008 89
+ 5755 2390
= 901 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
imp 9017 89
imp 9005 9018
imp 9019 89
imp 8990 9020
imp 8978 9021
imp 8963 9022
all 9023
* 259 1296
s 9025
= 179 9026
imp 9027 89
all 9028
imp 9029 89
* 1 9026
+ 9031 17
= 1294 9032
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 9030 9037
imp 9038 89
= 7 5791
imp 9040 89
all 9041
imp 9042 89
+ 5796 5
= 899 9044
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 9043 9049
imp 9050 89
* 305 1296
s 9052
= 4913 9053
imp 9054 89
all 9055
imp 9056 89
* 1 9053
+ 9058 4911
= 1294 9059
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
imp 9057 9064
imp 9065 89
= 4929 5818
imp 9067 89
all 9068
imp 9069 89
+ 5823 4927
= 899 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 9078 89
imp 9066 9079
imp 9080 89
imp 9051 9081
imp 9039 9082
imp 4907 9083
all 9084
all 9085
spec 9086 17 1455
spec 9024 5 9087
spec 8959 1 9088
mp 2140 9089 1455
all 8866
= 179 8377
imp 9092 89
all 9093
imp 9094 89
* 178 1296
s 9096
= 7 9097
imp 9098 89
all 9099
imp 9100 89
* 1 9097
+ 9102 5
= 1294 9103
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 9101 9108
imp 9109 89
imp 9110 8150
imp 9095 9111
all 9112
all 9113
= 713 5102
imp 9115 89
all 9116
imp 9117 89
= 7 8897
imp 9119 89
all 9120
imp 9121 89
+ 8902 5
= 899 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9122 9128
imp 9129 89
imp 5669 9130
imp 9118 9131
imp 9114 9132
= 179 8450
imp 9134 89
all 9135
imp 9136 89
* 178 1294
s 9138
= 7 9139
imp 9140 89
all 9141
imp 9142 89
* 1 9139
+ 9144 5
= 1580 9145
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 9143 9150
imp 9151 89
* 178 894
s 9153
= 7 9154
imp 9155 89
all 9156
imp 9157 89
* 1 9154
+ 9159 5
= 901 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
imp 9152 9167
imp 9137 9168
all 9169
all 9170
imp 868 8863
imp 8848 9172
imp 9171 9173
all 9174
* 178 1580
s 9176
= 7 9177
imp 9178 89
all 9179
imp 9180 89
* 1 9177
+ 9182 5
= 1654 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 9181 9188
imp 9189 89
* 178 901
s 9191
= 7 9192
imp 9193 89
all 9194
imp 9195 89
* 1 9192
+ 9197 5
= 899 9198
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
imp 9196 9203
imp 9204 89
imp 9190 9205
imp 664 9206
all 9207
all 9208
imp 8150 9110
imp 876 9210
imp 9209 9211
all 9212
all 9213
* 178 1654
s 9215
= 7 9216
imp 9217 89
all 9218
imp 9219 89
* 1 9216
+ 9221 5
= 2264 9222
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 9220 9227
imp 9228 89
= 1296 672
imp 9230 89
all 9231
imp 9232 89
imp 9233 89
imp 670 9234
imp 9235 89
imp 9229 9236
imp 664 9237
all 9238
all 9239
= 901 782
imp 9241 89
all 9242
imp 9243 89
imp 9244 89
imp 780 9245
imp 9246 89
imp 9247 9152
imp 876 9248
imp 9240 9249
all 9250
all 9251
all 9252
* 178 2264
s 9254
= 7 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 5
= 2372 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
imp 9268 679
imp 664 9269
all 9270
all 9271
imp 883 9190
imp 876 9273
imp 9272 9274
all 9275
all 9276
all 9277
all 9278
= 4908 861
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 859 9284
imp 9285 89
imp 9286 679
imp 664 9287
all 9288
all 9289
= 2264 672
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 670 9295
imp 9296 89
imp 883 9297
imp 876 9298
imp 9290 9299
all 9300
all 9301
all 9302
all 9303
all 9304
spec 892 894 1455
spec 9305 298 9306
spec 9279 265 9307
spec 9253 288 9308
spec 9214 4786 9309
spec 9175 17 9310
spec 9133 5 9311
mp 9091 9312 1455
mp 8009 9313 1455
mp 281 9314 1455
mp 5329 9090 9315
imp 9167 679
imp 8848 9317
all 9318
all 9319
imp 9205 836
imp 9095 9321
all 9322
all 9323
* 712 288
s 9325
= 7 9326
imp 9327 89
all 9328
imp 9329 89
* 1 9326
+ 9331 5
= 265 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9330 9337
imp 9338 89
imp 9339 8922
imp 9118 9340
imp 9324 9341
imp 9137 8864
all 9343
all 9344
imp 679 9167
imp 8848 9346
imp 9345 9347
all 9348
imp 664 9111
all 9350
all 9351
imp 836 9205
imp 876 9353
imp 9352 9354
all 9355
all 9356
= 901 672
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 670 9362
imp 9363 89
imp 9152 9364
imp 664 9365
all 9366
all 9367
= 298 782
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
imp 780 9373
imp 9374 89
imp 9375 8863
imp 876 9376
imp 9368 9377
all 9378
all 9379
all 9380
imp 9190 679
imp 664 9382
all 9383
all 9384
imp 883 9110
imp 876 9386
imp 9385 9387
all 9388
all 9389
all 9390
all 9391
= 2264 861
imp 9393 89
all 9394
imp 9395 89
imp 9396 89
imp 859 9397
imp 9398 89
imp 9399 679
imp 664 9400
all 9401
all 9402
= 1580 672
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 670 9408
imp 9409 89
imp 883 9410
imp 876 9411
imp 9403 9412
all 9413
all 9414
all 9415
all 9416
all 9417
spec 892 300 1455
spec 9418 272 9419
spec 9392 137 9420
spec 9381 122 9421
spec 9357 4786 9422
spec 9349 17 9423
spec 9342 1 9424
mp 9320 9425 1455
mp 8009 9426 1455
mp 297 9427 1455
mp 6022 9316 9428
mp 5344 1455 1455
intro 9430
intro 9431
mp 8891 9429 9432
intro 9433
dne 9434
mp 5344 8877 9435
mp 2156 1455 9436
= 7 5676
imp 9438 89
all 9439
imp 9440 89
+ 5681 5
= 894 9442
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
imp 9441 9447
imp 9448 89
* 5674 288
s 9450
= 7 9451
imp 9452 89
all 9453
imp 9454 89
* 1 9451
+ 9456 5
= 265 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
imp 9455 9462
imp 9463 89
imp 9449 9464
imp 8813 9465
* 1 1580
+ 5 9467
spec 9319 178 1455
spec 9466 9468 9469
mp 8808 9470 8876
mp 8889 1455 1455
intro 9472
intro 9473
mp 8891 9429 9474
intro 9475
dne 9476
mp 8889 9471 9477
mp 1686 9437 9478
intro 9479
intro 9480
= 123 1294
imp 9482 89
all 9483
imp 9484 89
= 122 1
imp 9486 89
imp 9487 5872
imp 774 9488
spec 220 17 1455
spec 9489 1296 9490
= 713 6
imp 9492 89
all 9493
imp 9494 89
imp 9495 774
spec 410 17 1455
spec 9496 1296 9497
mp 8009 9498 1455
mp 9485 9491 9499
mp 8803 9500 1455
mp 2140 9481 9501
mp 2158 1455 9502
intro 9503
* 1654 17
+ 8923 9505
s 9506
+ 9507 1
s 6
* 9509 272
s 9510
= 9508 9511
imp 9512 89
all 9513
imp 9514 89
* 1 9511
+ 9516 9506
= 300 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9515 9522
imp 9523 89
+ 122 2265
s 9525
+ 9526 1
* 9509 288
s 9528
= 9527 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 9525
= 265 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
imp 9542 89
imp 9524 9543
imp 9544 89
subst 2480 17 1296 1455 2482
+ 2282 9505
s 9547
+ 9548 1
* 8464 272
s 9550
= 9549 9551
imp 9552 89
all 9553
imp 9554 89
* 1 9551
+ 9556 9547
= 300 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 9555 9562
imp 9563 89
+ 5 2265
s 9565
+ 9566 1
* 8464 288
s 9568
= 9567 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 9565
= 265 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
imp 9582 89
imp 9564 9583
imp 9584 89
* 4951 265
s 9586
= 179 9587
imp 9588 89
all 9589
imp 9590 89
* 1 9587
+ 9592 17
= 272 9593
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9591 9598
imp 9599 89
+ 4786 1
= 9601 9587
imp 9602 89
all 9603
imp 9604 89
+ 9592 1296
= 272 9606
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 9605 9611
imp 9612 89
+ 4951 1
* 5102 272
s 9615
= 9614 9616
imp 9617 89
all 9618
imp 9619 89
* 1 9616
+ 9621 1294
= 300 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
imp 9620 9627
imp 9628 89
= 7 9616
imp 9630 89
all 9631
imp 9632 89
+ 9621 5
= 300 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9633 9639
imp 9640 89
= 1296 1
imp 9641 9642
imp 9629 9643
* 8259 300
s 9645
= 179 9646
imp 9647 89
all 9648
imp 9649 89
* 1 9646
+ 9651 17
= 298 9652
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 9650 9657
imp 9658 89
= 7 9646
imp 9660 89
all 9661
imp 9662 89
+ 9651 5
= 298 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9663 9669
imp 9670 89
imp 9671 114
imp 9659 9672
all 9673
imp 5816 114
imp 5435 9675
all 9676
all 9677
= 901 615
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 614 9683
imp 9684 89
= 901 290
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 287 9690
imp 9691 89
imp 9692 114
imp 9685 9693
all 9694
all 9695
all 9696
spec 769 265 1455
spec 9697 288 9698
spec 9678 1296 9699
spec 9674 899 9700
spec 9644 5 9701
* 4951 894
s 9703
= 9601 9704
imp 9705 89
all 9706
imp 9707 89
* 1 9704
+ 9709 1296
= 901 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9708 9715
imp 9716 89
= 9614 4951
imp 9718 89
all 9719
imp 9720 89
+ 5102 1
= 9722 5102
imp 9723 89
all 9724
imp 9725 89
* 5102 901
s 9727
= 7 9728
imp 9729 89
all 9730
imp 9731 89
* 1 9728
+ 9733 5
= 899 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9732 9739
imp 9740 89
imp 9741 9641
imp 9726 9742
spec 8866 1296 1455
spec 9743 899 9744
spec 102 4786 1455
mp 9721 9745 9746
mp 9717 9747 1455
mp 9613 9702 9748
* 6 272
s 9750
= 260 9751
imp 9752 89
all 9753
imp 9754 89
* 1 9751
+ 9756 122
= 300 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
imp 9755 9762
imp 9763 89
subst 9764 17 1296 1455 1455
mp 9600 9749 9765
+ 8459 2266
s 9767
+ 9768 1
= 9769 9551
imp 9770 89
all 9771
imp 9772 89
+ 9556 9767
= 300 9774
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 9773 9779
imp 9780 89
+ 1294 2282
s 9782
+ 9783 1
= 9784 9569
imp 9785 89
all 9786
imp 9787 89
+ 9574 9782
= 265 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9788 9794
imp 9795 89
imp 9796 89
imp 9781 9797
imp 9798 89
* 4951 137
s 9800
= 7 9801
imp 9802 89
all 9803
imp 9804 89
* 1 9801
+ 9806 5
= 288 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9805 9812
imp 9813 89
+ 2073 1
= 9815 9801
imp 9816 89
all 9817
imp 9818 89
+ 9806 899
= 288 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9819 9825
imp 9826 89
* 5102 288
s 9828
= 9601 9829
imp 9830 89
all 9831
imp 9832 89
* 1 9829
+ 9834 1296
= 265 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
= 7 9829
imp 9843 89
all 9844
imp 9845 89
+ 9834 5
= 265 9847
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 9846 9852
imp 9853 89
= 899 1
imp 9854 9855
imp 9842 9856
* 8259 265
s 9858
= 179 9859
imp 9860 89
all 9861
imp 9862 89
* 1 9859
+ 9864 17
= 272 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9863 9870
imp 9871 89
= 7 9859
imp 9873 89
all 9874
imp 9875 89
+ 9864 5
= 272 9877
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 9876 9882
imp 9883 89
imp 9884 114
imp 9872 9885
all 9886
= 7 8653
imp 9888 89
all 9889
imp 9890 89
+ 8658 5
= 300 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9891 9897
imp 9898 89
imp 9899 114
imp 8666 9900
all 9901
all 9902
= 298 615
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 614 9908
imp 9909 89
= 298 290
imp 9911 89
all 9912
imp 9913 89
imp 9914 89
imp 287 9915
imp 9916 89
imp 9917 114
imp 9910 9918
all 9919
all 9920
all 9921
spec 769 137 1455
spec 9922 122 9923
spec 9903 1296 9924
spec 9887 901 9925
spec 9857 1 9926
* 4951 300
s 9928
= 9815 9929
imp 9930 89
all 9931
imp 9932 89
* 1 9929
+ 9934 899
= 298 9935
imp 9936 89
all 9937
imp 9938 89
imp 9939 89
imp 9933 9940
imp 9941 89
* 5102 298
s 9943
= 7 9944
imp 9945 89
all 9946
imp 9947 89
* 1 9944
+ 9949 5
= 894 9950
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 9948 9955
imp 9956 89
imp 9957 9854
imp 9726 9958
spec 9319 1296 1455
spec 9959 901 9960
mp 9721 9961 9746
mp 9942 9962 1455
mp 9827 9927 9963
* 6 288
s 9965
= 179 9966
imp 9967 89
all 9968
imp 9969 89
* 1 9966
+ 9971 17
= 265 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9970 9977
imp 9978 89
subst 9979 17 1296 1455 1455
mp 9814 9964 9980
* 8391 137
s 9982
= 8410 9983
imp 9984 89
all 9985
imp 9986 89
* 1 9983
+ 9988 8408
= 288 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9987 9994
imp 9995 89
* 8391 265
s 9997
= 8390 9998
imp 9999 89
all 10000
imp 10001 89
* 1 9998
+ 10003 8388
= 272 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10002 10009
imp 10010 89
mp 10011 1455 1455
mp 9996 10012 1455
intro 10013
subst 9799 901 1 9981 10014
subst 9585 899 5 9766 10015
subst 9545 1296 17 9546 10016
mp 2158 1455 10017
intro 10018
mp 8803 9504 10019
intro 10020
dne 10021
intro 10022
intro 10023
intro 10024
gen 10025
gen 10026
gen 10027
mp 8013 1455 10028
mp 8033 1455 1455
mp 8052 10030 1455
intro 10031
mp 8055 10029 10032
intro 10033
mp 8058 8801 10034
intro 10035
mp 8061 8770 10036
intro 10037
mp 8064 8736 10038
intro 10039
mp 8734 8735 10040
intro 10041
mp 8631 8632 10042
intro 10043
mp 8578 8579 10044
intro 10045
intro 10046
mp 8338 1455 1455
intro 10048
intro 10049
mp 8340 1455 10050
intro 10051
dne 10052
mp 8338 10047 10053
intro 10054
mp 8052 1455 1455
intro 10056
intro 10057
mp 8340 1455 10058
intro 10059
dne 10060
mp 8052 10055 10061
intro 10062
mp 8341 10063 1455
mp 8522 1455 10064
intro 10065
gen 10066
mp 8343 1455 10067
intro 10068
dne 10069
mp 8449 1455 10070
intro 10071
gen 10072
mp 8346 8376 10073
intro 10074
dne 10075
intro 10076
mp 8095 1455 1455
intro 10078
intro 10079
mp 8097 1455 10080
intro 10081
dne 10082
mp 8095 10077 10083
intro 10084
mp 8088 1455 1455
intro 10086
intro 10087
mp 8097 1455 10088
intro 10089
dne 10090
mp 8088 10085 10091
intro 10092
mp 8098 10093 1455
mp 8331 1455 10094
intro 10095
gen 10096
mp 8100 1455 10097
intro 10098
dne 10099
mp 8258 1455 10100
intro 10101
gen 10102
mp 8103 8190 10103
intro 10104
dne 10105
intro 10106
mp 976 1455 1455
intro 10108
intro 10109
mp 978 1455 10110
intro 10111
dne 10112
mp 976 10107 10113
intro 10114
mp 960 1455 1455
intro 10116
intro 10117
mp 978 1455 10118
intro 10119
dne 10120
mp 960 10115 10121
intro 10122
mp 979 1455 1455
intro 10124
intro 10125
mp 981 1455 10126
intro 10127
dne 10128
mp 979 10123 10129
intro 10130
mp 942 1455 1455
intro 10132
intro 10133
mp 981 1455 10134
intro 10135
dne 10136
mp 942 10131 10137
intro 10138
mp 982 1455 1455
intro 10140
intro 10141
mp 984 1455 10142
intro 10143
dne 10144
mp 982 10139 10145
intro 10146
mp 984 1455 6372
intro 10148
dne 10149
mp 258 10147 10150
intro 10151
mp 985 1455 1455
intro 10153
intro 10154
mp 987 1455 10155
intro 10156
dne 10157
mp 985 10152 10158
intro 10159
mp 987 1455 6388
intro 10161
dne 10162
mp 242 10160 10163
intro 10164
mp 988 10165 1455
mp 8076 1455 10166
intro 10167
gen 10168
mp 990 1455 10169
intro 10170
dne 10171
mp 8005 1455 10172
intro 10173
gen 10174
mp 993 1455 10175
intro 10176
dne 10177
mp 7934 1455 10178
intro 10179
gen 10180
mp 996 1455 10181
intro 10182
dne 10183
mp 7877 1455 10184
intro 10185
gen 10186
mp 999 1455 10187
intro 10188
dne 10189
intro 10190
gen 10191
gen 10192
gen 10193
gen 10194
gen 10195
mp 1079 7837 10196
intro 10197
imp 9899 89
all 10199
imp 868 89
all 10201
imp 10202 89
= 894 475
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 464 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
all 10213
spec 492 265 1455
spec 10214 288 10215
spec 10203 5 10216
* 712 300
s 10218
= 7 10219
imp 10220 89
all 10221
imp 10222 89
* 1 10219
+ 10224 5
= 298 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 10223 10230
imp 10231 89
= 179 540
imp 10233 89
all 10234
imp 10235 89
* 1 540
+ 10237 17
= 265 10238
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
imp 10236 10243
imp 10244 89
= 7 540
imp 10246 89
all 10247
imp 10248 89
+ 10237 5
= 265 10250
imp 10251 89
all 10252
imp 10253 89
imp 10254 89
imp 10249 10255
imp 10256 89
* 712 265
s 10258
= 179 10259
imp 10260 89
all 10261
imp 10262 89
* 1 10259
+ 10264 17
= 272 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10263 10270
imp 10271 89
= 7 10259
imp 10273 89
all 10274
imp 10275 89
+ 10264 5
= 272 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 10276 10282
imp 10283 89
imp 10284 114
imp 10272 10285
* 714 272
s 10287
= 179 10288
imp 10289 89
all 10290
imp 10291 89
* 1 10288
+ 10293 17
= 300 10294
imp 10295 89
all 10296
imp 10297 89
imp 10298 89
imp 10292 10299
imp 10300 89
= 7 10288
imp 10302 89
all 10303
imp 10304 89
+ 10293 5
= 300 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 10305 10311
imp 10312 89
imp 10313 114
imp 10301 10314
all 10315
spec 6026 17 6047
spec 10316 1 10317
spec 10286 5 10318
= 260 137
imp 10320 89
all 10321
imp 10322 89
= 713 288
imp 10324 89
all 10325
imp 10326 89
imp 10232 10284
imp 10327 10328
imp 8150 836
imp 821 10330
all 10331
spec 10332 17 1455
spec 10329 1 10333
mp 10323 10334 1455
mp 9899 10335 1455
mp 10257 10319 10336
mp 10245 10337 1455
subst 10232 1 5 10338 1455
mp 8666 1455 10339
intro 10340
gen 10341
mp 10200 10217 10342
intro 10343
dne 10344
intro 10345
intro 10346
intro 10347
gen 10348
gen 10349
gen 10350
gen 10351
gen 10352
gen 10353
gen 10354
mp 893 10198 10355
intro 10356
imp 520 426
imp 387 10358
all 10359
+ 288 17
+ 10361 1
= 10362 5
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
imp 10360 10367
imp 10368 89
imp 10369 89
imp 387 10370
imp 10371 89
imp 10372 89
all 10373
+ 265 122
+ 10375 1
= 10376 5
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 429 10381
imp 10382 89
imp 10383 89
imp 387 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
spec 439 123 1455
spec 10389 5 10390
* 714 5
s 10392
= 713 10393
imp 10394 89
all 10395
imp 10396 89
* 1 10393
+ 10398 137
= 17 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
imp 10397 10404
imp 10405 89
= 179 272
imp 10407 89
all 10408
imp 10409 89
imp 10410 8120
all 10411
all 10412
imp 10413 89
imp 10406 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 836 789
imp 821 10423
all 10424
all 10425
imp 10426 89
all 10427
= 8 288
imp 10429 89
all 10430
imp 10431 89
imp 10432 426
imp 387 10433
all 10434
= 7026 5
imp 10436 89
all 10437
imp 10438 89
imp 868 789
imp 10410 10440
all 10441
all 10442
imp 10443 89
all 10444
imp 10445 89
imp 10439 10446
imp 10435 10447
imp 387 10448
= 7037 5
imp 10450 89
all 10451
imp 10452 89
imp 8150 789
imp 664 10454
all 10455
all 10456
imp 10457 89
all 10458
imp 10459 89
imp 10453 10460
imp 429 10461
imp 387 10462
all 10463
= 7052 5
imp 10465 89
all 10466
imp 10467 89
imp 9364 789
imp 664 10469
all 10470
all 10471
imp 10472 89
all 10473
imp 10474 89
imp 10468 10475
imp 429 10476
imp 387 10477
all 10478
all 10479
spec 802 137 1455
spec 10480 122 10481
spec 10464 17 10482
spec 10449 1 10483
mp 387 10484 1455
mp 10360 10485 1455
= 6833 10361
imp 10487 89
all 10488
imp 10489 89
= 7026 10375
imp 10491 89
all 10492
imp 10493 89
imp 10380 10439
imp 10494 10495
= 7037 17
imp 10497 89
all 10498
imp 10499 89
imp 118 10453
imp 10500 10501
all 10502
spec 135 137 1455
spec 10503 3948 10504
spec 10496 1 10505
= 3948 3948
spec 10488 5 1455
refl 3948
law 10509
mp 10507 10508 10510
intro 10511
mp 10490 10506 10512
mp 10366 10513 1455
mp 6913 10486 10514
* 943 5
s 10516
= 961 10517
imp 10518 89
all 10519
imp 10520 89
* 1 10517
+ 10522 288
= 17 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10521 10528
imp 10529 89
= 179 300
imp 10531 89
all 10532
imp 10533 89
imp 10534 8151
all 10535
all 10536
imp 10537 89
imp 10530 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
* 714 122
s 10547
= 713 10548
imp 10549 89
all 10550
imp 10551 89
* 1 10548
+ 10553 137
= 5 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
imp 10552 10559
imp 10560 89
= 137 4879
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 4877 10566
imp 10567 89
= 122 4879
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 4877 10573
imp 10574 89
imp 10568 10575
imp 10410 10576
all 10577
all 10578
imp 10579 89
imp 10561 10580
imp 10581 89
imp 10582 89
all 10583
imp 10432 572
imp 387 10585
all 10586
= 8 265
imp 10588 89
all 10589
imp 10590 89
imp 10591 650
imp 387 10592
all 10593
* 943 137
s 10595
= 179 10596
imp 10597 89
all 10598
imp 10599 89
* 1 10596
+ 10601 17
= 5 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
= 288 672
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 670 10614
imp 10615 89
imp 10616 686
imp 10534 10617
all 10618
all 10619
imp 10620 89
imp 10609 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 422 10626
imp 10594 10627
imp 646 10628
imp 422 524
imp 387 10630
all 10631
= 5 10238
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 10236 10637
imp 10638 89
= 265 829
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 827 10644
imp 10645 89
= 122 829
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 827 10651
imp 10652 89
imp 10646 10653
imp 664 10654
all 10655
all 10656
imp 10657 89
imp 10639 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 520 10663
imp 10632 10664
imp 516 10665
all 10666
spec 702 1 1455
spec 701 5 10668
spec 10667 122 10669
spec 10629 17 10670
mp 383 10671 1455
mp 10587 10672 1455
= 10376 17
imp 10674 89
all 10675
imp 10676 89
= 123 10375
imp 10678 89
all 10679
imp 10680 89
+ 272 137
= 138 10682
imp 10683 89
all 10684
imp 10685 89
+ 10682 1
= 10687 5
imp 10688 89
all 10689
imp 10690 89
imp 10691 774
imp 10686 10692
spec 7289 10361 7290
spec 10693 5 10694
+ 17 288
= 10696 10361
spec 10679 288 1455
spec 3670 288 3671
mp 10697 10698 10699
intro 10700
mp 10681 10695 10701
mp 10677 10702 1455
mp 127 10673 10703
= 944 963
imp 10705 89
all 10706
imp 10707 89
+ 968 265
= 17 10709
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
imp 10708 10714
imp 10715 89
= 179 298
imp 10717 89
all 10718
imp 10719 89
imp 9167 482
imp 10720 10721
all 10722
all 10723
imp 10724 89
imp 10716 10725
imp 10726 89
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
all 10731
imp 10732 89
spec 10731 1 1455
imp 868 10575
imp 10410 10735
all 10736
all 10737
imp 10738 89
imp 10561 10739
imp 10740 89
spec 10541 17 1455
mp 10561 1455 1455
= 260 300
imp 10744 89
all 10745
imp 10746 89
= 288 5563
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 5562 10752
imp 10753 89
= 137 5563
imp 10755 89
all 10756
imp 10757 89
imp 10758 89
imp 5562 10759
imp 10760 89
imp 10754 10761
imp 10747 10762
= 288 829
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 827 10768
imp 10769 89
imp 10646 10770
imp 10720 10771
all 10772
spec 10773 5 1455
spec 10763 1 10774
mp 10410 10775 1455
imp 5816 10754
imp 10747 10777
imp 9167 10646
imp 10720 10779
all 10780
spec 10781 5 1455
spec 10778 1 10782
mp 10410 10783 1455
mp 868 10784 1455
mp 10568 10776 10785
intro 10786
intro 10787
gen 10788
gen 10789
mp 10738 10743 10790
intro 10791
mp 10741 10742 10792
intro 10793
mp 10543 10734 10794
intro 10795
intro 10796
mp 10579 1455 1455
intro 10798
intro 10799
mp 10581 1455 10800
intro 10801
dne 10802
mp 10579 10797 10803
intro 10804
intro 10743
intro 10806
mp 10581 1455 10807
intro 10808
dne 10809
mp 10561 10805 10810
intro 10811
mp 10582 10812 1455
mp 10733 1455 10813
intro 10814
gen 10815
mp 10584 10704 10816
intro 10817
dne 10818
mp 10546 1455 10819
intro 10820
gen 10821
mp 10428 10515 10822
intro 10823
dne 10824
intro 10825
mp 10366 1455 1455
intro 10827
intro 10828
mp 10368 1455 10829
intro 10830
dne 10831
mp 10366 10826 10832
intro 10833
mp 10360 1455 1455
intro 10835
intro 10836
mp 10368 1455 10837
intro 10838
dne 10839
mp 10360 10834 10840
intro 10841
mp 10369 1455 1455
intro 10843
intro 10844
mp 10371 1455 10845
intro 10846
dne 10847
mp 10369 10842 10848
intro 10849
mp 387 1455 1455
intro 10851
intro 10852
mp 10371 1455 10853
intro 10854
dne 10855
mp 387 10850 10856
intro 10857
mp 10372 10858 1455
mp 10422 1455 10859
intro 10860
gen 10861
mp 10374 10391 10862
intro 10863
dne 10864
gen 10865
gen 10866
gen 10867
gen 10868
mp 853 10357 10869
intro 10870
= 179 137
imp 10872 89
all 10873
imp 10874 89
imp 836 10575
imp 10875 10876
all 10877
all 10878
imp 10879 89
all 10880
imp 10881 89
imp 422 10882
all 10883
= 25 17
imp 10885 89
all 10886
imp 10887 89
spec 10883 5 1455
spec 102 5 1455
mp 10888 10889 10890
intro 10891
= 179 712
imp 10893 89
all 10894
imp 10895 89
imp 10896 10876
all 10897
all 10898
imp 10899 89
all 10900
imp 10901 89
imp 579 10902
imp 10883 10903
all 10904
= 2 17
imp 10906 89
all 10907
imp 10908 89
= 179 0
imp 10910 89
all 10911
imp 10912 89
imp 10913 790
all 10914
all 10915
imp 10916 89
all 10917
imp 10918 89
imp 10909 10919
ind 10883
= 0 475
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
imp 464 10926
imp 10927 89
imp 4886 10928
imp 10913 10929
all 10930
all 10931
spec 10917 0 1455
= 179 17
imp 10934 89
all 10935
imp 10936 89
spec 191 5 1455
= 260 5
imp 10939 89
all 10940
imp 10941 89
imp 107 10942
imp 264 10943
= 713 17
imp 10945 89
all 10946
imp 10947 89
imp 118 5872
imp 10948 10949
all 10950
spec 135 6 1455
spec 10951 0 10952
spec 10944 5 10953
mp 10913 10954 1455
spec 107 5 1455
mp 10909 10955 10956
mp 10937 10938 10957
intro 10958
dne 10959
intro 10960
intro 10961
gen 10962
gen 10963
mp 10932 10933 10964
intro 10965
intro 10966
mp 10920 10921 10967
mp 422 1455 1455
= 179 714
imp 10970 89
all 10971
imp 10972 89
imp 868 686
imp 10973 10974
all 10975
all 10976
imp 10977 89
all 10978
imp 10979 89
imp 5570 89
all 10981
imp 836 89
all 10983
imp 10984 89
= 298 475
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 464 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
all 10995
spec 492 288 1455
spec 10996 137 10997
spec 10985 5 10998
= 179 943
imp 11000 89
all 11001
imp 11002 89
imp 8150 10653
imp 11003 11004
all 11005
all 11006
imp 11007 89
all 11008
imp 11009 89
= 179 9326
imp 11011 89
all 11012
imp 11013 89
+ 9331 17
= 5 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11014 11020
imp 11021 89
imp 10770 10653
imp 821 11023
all 11024
all 11025
imp 11026 89
imp 11022 11027
imp 11028 89
imp 11029 89
all 11030
= 243 288
imp 11032 89
all 11033
imp 11034 89
= 59 265
imp 11036 89
all 11037
imp 11038 89
imp 10432 11039
imp 387 11040
all 11041
* 714 265
s 11043
= 179 11044
imp 11045 89
all 11046
imp 11047 89
* 1 11044
+ 11049 17
= 5 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
imp 11048 11055
imp 11056 89
= 265 861
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
imp 859 11062
imp 11063 89
= 122 861
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
imp 859 11069
imp 11070 89
imp 11064 11071
imp 10410 11072
all 11073
all 11074
imp 11075 89
imp 11057 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
imp 10432 11081
imp 11042 11082
imp 11035 11083
= 243 265
imp 11085 89
all 11086
imp 11087 89
= 59 272
imp 11089 89
all 11090
imp 11091 89
imp 422 11092
imp 387 11093
all 11094
= 5 8659
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
imp 8657 11100
imp 11101 89
= 272 8143
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 8141 11107
imp 11108 89
= 122 8143
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 8141 11114
imp 11115 89
imp 11109 11116
imp 664 11117
all 11118
all 11119
imp 11120 89
imp 11102 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 10591 11126
imp 11095 11127
imp 11088 11128
all 11129
= 300 672
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 670 11135
imp 11136 89
imp 11137 686
imp 664 11138
all 11139
all 11140
imp 11141 89
imp 660 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 422 11147
imp 653 11148
imp 646 11149
all 11150
all 11151
spec 702 5 1455
spec 11152 122 11153
spec 11130 17 11154
spec 11084 1 11155
mp 516 11156 1455
= 8 272
imp 11158 89
all 11159
imp 11160 89
imp 11161 11039
imp 387 11162
spec 11163 1 1455
mp 387 11164 1455
= 138 265
imp 11166 89
all 11167
imp 11168 89
= 25 288
imp 11170 89
all 11171
imp 11172 89
imp 6913 118
imp 11173 11174
spec 135 1 1455
spec 134 122 11176
spec 11175 288 11177
mp 520 11178 1455
mp 11169 11179 1455
mp 10591 11165 11180
intro 11181
intro 11182
gen 11183
mp 527 11157 11184
= 7037 137
imp 11186 89
all 11187
imp 11188 89
= 25 300
imp 11190 89
all 11191
imp 11192 89
imp 10468 118
imp 11193 11194
spec 134 265 11176
spec 11195 122 11196
= 8 300
imp 11198 89
all 11199
imp 11200 89
imp 5669 11201
= 8 298
imp 11203 89
all 11204
imp 11205 89
imp 868 11206
all 11207
= 8 894
imp 11209 89
all 11210
imp 11211 89
imp 10210 11212
all 11213
all 11214
spec 707 265 1455
spec 11215 288 11216
spec 11208 17 11217
spec 11202 1 11218
mp 5570 11219 1455
mp 11161 11197 11220
mp 11189 11221 1455
mp 520 11185 11222
= 179 945
imp 11224 89
all 11225
imp 11226 89
imp 9167 11071
imp 11227 11228
all 11229
all 11230
imp 11231 89
all 11232
imp 11233 89
spec 11232 1 1455
= 5 288
imp 11236 89
= 260 272
imp 11238 89
all 11239
imp 11240 89
= 265 6015
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 6014 11246
imp 11247 89
= 137 6015
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 6014 11253
imp 11254 89
imp 11248 11255
imp 11241 11256
= 288 8143
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 8141 11262
imp 11263 89
imp 11109 11264
imp 10534 11265
all 11266
spec 11267 5 1455
spec 11257 1 11268
mp 821 11269 1455
= 7 5316
imp 11271 89
all 11272
imp 11273 89
+ 5321 5
= 901 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11274 11280
imp 11281 89
imp 11282 11248
imp 11241 11283
imp 9205 11109
imp 10534 11285
all 11286
spec 11287 5 1455
spec 11284 1 11288
mp 821 11289 1455
mp 8150 11290 1455
mp 10770 11270 11291
intro 11292
= 25 265
imp 11294 89
all 11295
imp 11296 89
imp 7195 89
imp 11298 10942
imp 131 11299
spec 220 5 1455
spec 11300 288 11301
= 260 6
imp 11303 89
all 11304
imp 11305 89
imp 11306 131
spec 410 5 1455
spec 11307 288 11308
mp 11003 11309 1455
mp 11297 11302 11310
mp 11237 11311 1455
mp 821 11293 11312
mp 10653 1455 11313
intro 11314
* 6 300
s 11316
= 179 11317
imp 11318 89
all 11319
imp 11320 89
* 1 11317
+ 11322 17
= 137 11323
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 11321 11328
imp 11329 89
subst 1750 5 288 1455 1878
* 943 298
s 11332
= 7 11333
imp 11334 89
all 11335
imp 11336 89
* 1 11333
+ 11338 5
= 894 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 11337 11344
imp 11345 89
* 945 300
s 11347
= 7 11348
imp 11349 89
all 11350
imp 11351 89
* 1 11348
+ 11353 5
= 137 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11352 11359
imp 11360 89
= 713 11333
imp 11362 89
all 11363
imp 11364 89
+ 11338 137
= 894 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
* 945 894
s 11374
= 961 11375
imp 11376 89
all 11377
imp 11378 89
* 1 11375
+ 11380 288
= 901 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 11379 11386
imp 11387 89
= 7 11375
imp 11389 89
all 11390
imp 11391 89
+ 11380 5
= 901 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11392 11398
imp 11399 89
imp 11400 6934
imp 11388 11401
* 1522 901
s 11403
= 179 11404
imp 11405 89
all 11406
imp 11407 89
* 1 11404
+ 11409 17
= 899 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11408 11415
imp 11416 89
= 7 11404
imp 11418 89
all 11419
imp 11420 89
+ 11409 5
= 899 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11421 11427
imp 11428 89
imp 11429 114
imp 11417 11430
all 11431
* 259 899
s 11433
= 179 11434
imp 11435 89
all 11436
imp 11437 89
* 1 11434
+ 11439 17
= 1296 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11438 11445
imp 11446 89
= 7 11434
imp 11448 89
all 11449
imp 11450 89
+ 11439 5
= 1296 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11451 11457
imp 11458 89
imp 11459 114
imp 11447 11460
all 11461
all 11462
= 1294 615
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 614 11468
imp 11469 89
= 1294 290
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 287 11475
imp 11476 89
imp 11477 114
imp 11470 11478
all 11479
all 11480
all 11481
spec 769 298 1455
spec 11482 300 11483
spec 11463 288 11484
spec 11432 122 11485
spec 11402 1 11486
mp 11373 11487 1455
mp 11346 11488 1455
subst 11361 122 1 11489 1455
intro 11490
* 6 894
s 11492
= 179 11493
imp 11494 89
all 11495
imp 11496 89
* 1 11493
+ 11498 17
= 901 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11497 11504
imp 11505 89
= 1 265
refl 288
law 11508
subst 11507 288 5 11331 11509
subst 11506 5 288 11510 1455
mp 11346 11491 11511
subst 11330 288 5 11331 11512
mp 10653 1455 11513
intro 11514
mp 11237 11315 11515
intro 11516
dne 11517
intro 11518
intro 11519
gen 11520
gen 11521
mp 11007 11235 11522
intro 11523
intro 11524
mp 11026 1455 1455
intro 11526
intro 11527
mp 11028 1455 11528
intro 11529
dne 11530
mp 11026 11525 11531
intro 11532
mp 11022 1455 1455
intro 11534
intro 11535
mp 11028 1455 11536
intro 11537
dne 11538
mp 11022 11533 11539
intro 11540
mp 11029 11541 1455
mp 11234 1455 11542
intro 11543
gen 11544
mp 11031 11223 11545
intro 11546
dne 11547
mp 11010 1455 11548
intro 11549
gen 11550
mp 10982 10999 11551
intro 11552
dne 11553
mp 10980 1455 11554
intro 11555
gen 11556
mp 10881 10969 11557
intro 11558
dne 11559
intro 11560
= 25 178
imp 11562 89
all 11563
imp 11564 89
imp 196 118
imp 11565 11566
spec 134 203 11176
spec 11567 17 11568
spec 112 1 1455
mp 112 11569 11570
mp 579 11571 1455
mp 422 11561 11572
intro 11573
intro 11574
gen 11575
mp 10905 10968 11576
mp 10884 10892 11577
intro 11578
intro 11579
intro 11580
gen 11581
gen 11582
gen 11583
gen 11584
mp 803 10871 11585
intro 11586
+ 623 5
= 11588 288
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 287 11593
imp 11594 89
+ 623 17
= 11596 288
imp 11597 89
all 11598
imp 11599 89
imp 11600 89
imp 614 11601
imp 11602 89
= 260 9326
imp 11604 89
all 11605
imp 11606 89
* 9326 1
+ 11608 122
= 11609 265
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11607 11614
imp 11615 89
+ 11608 5
= 11617 265
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 9330 11622
imp 11623 89
imp 11624 7195
imp 11616 11625
* 11044 1
+ 11627 17
= 11628 272
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
imp 11048 11633
imp 11634 89
= 7 11044
imp 11636 89
all 11637
imp 11638 89
+ 11627 5
= 11640 272
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 11639 11645
imp 11646 89
imp 11647 114
imp 11635 11648
all 11649
= 738 300
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 737 11655
imp 11656 89
= 446 300
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 444 11662
imp 11663 89
imp 11664 114
imp 11657 11665
all 11666
all 11667
spec 757 137 1455
spec 11668 459 11669
spec 11650 5 11670
spec 11626 1 11671
imp 9339 11624
* 666 1
+ 11674 5
= 11675 272
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 670 11680
imp 11681 89
imp 679 11682
all 11683
= 300 475
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 464 11689
imp 11690 89
= 466 300
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 464 11696
imp 11697 89
imp 11691 11698
all 11699
all 11700
spec 762 137 1455
spec 11701 122 11702
spec 11684 17 11703
spec 11673 5 11704
mp 622 11705 1455
mp 11603 11672 11706
spec 11673 1 11704
mp 297 11708 1455
mp 11595 11707 11709
intro 11710
intro 11711
gen 11712
gen 11713
gen 11714
gen 11715
gen 11716
mp 770 11587 11717
intro 11718
mp 464 1455 1455
intro 11720
intro 11721
mp 481 1455 11722
intro 11723
dne 11724
mp 464 1455 11725
mp 479 1455 1455
intro 11727
intro 11728
mp 481 1455 11729
intro 11730
dne 11731
spec 11598 1 1455
* 283 5
+ 11734 17
= 11735 1
= 1 288
refl 137
law 11738
subst 11737 137 475 1455 11739
= 11735 42
= 623 289
spec 66 460 1455
spec 11742 1 11743
refl 466
law 11745
subst 11741 465 474 11744 11746
subst 11736 475 137 11740 11747
mp 467 11733 11748
intro 11749
mp 11600 1455 11750
intro 11751
gen 11752
mp 478 11732 11753
intro 11754
dne 11755
mp 470 11726 11756
intro 11757
intro 11758
gen 11759
gen 11760
gen 11761
gen 11762
mp 763 11719 11763
intro 11764
imp 724 89
all 11766
= 122 17
+ 719 17
= 720 11769
= 6893 3669
= 137 122
imp 11771 11772
+ 1 288
= 11774 13
= 288 5
imp 11775 11776
all 11777
spec 46 122 1455
spec 11778 17 11779
spec 11773 719 11780
* 714 17
+ 11782 137
= 11783 1
* 714 1
+ 11785 122
+ 11782 122
= 11786 11787
= 260 714
imp 11789 89
all 11790
imp 11791 89
= 713 943
imp 11793 89
all 11794
imp 11795 89
+ 10392 122
= 11797 265
+ 11785 137
= 11799 265
imp 11800 214
imp 11798 11801
imp 11796 11802
= 961 945
imp 11804 89
all 11805
imp 11806 89
+ 10516 137
= 11808 272
* 943 1
+ 11810 288
= 11811 272
imp 11812 214
imp 11809 11813
imp 11807 11814
all 11815
= 944 1522
imp 11817 89
all 11818
imp 11819 89
+ 962 288
= 11821 300
* 945 1
+ 11823 17
= 11824 300
imp 11825 214
imp 11822 11826
imp 11820 11827
all 11828
all 11829
= 713 1338
imp 11831 89
all 11832
imp 11833 89
+ 1538 122
= 11835 298
* 1522 1
+ 11837 17
= 11838 298
imp 11839 214
imp 11836 11840
imp 11834 11841
all 11842
all 11843
all 11844
= 720 894
= 723 894
imp 11847 214
imp 11846 11848
imp 718 11849
all 11850
all 11851
all 11852
all 11853
spec 732 288 1455
spec 11854 137 11855
spec 11845 17 11856
spec 11830 122 11857
spec 11816 1 11858
spec 11803 5 11859
mp 11792 11860 1455
mp 724 11861 1455
mp 721 11862 1455
mp 118 7199 11863
= 961 943
imp 11865 89
all 11866
imp 11867 89
= 11783 265
= 11786 265
imp 11870 422
imp 11869 11871
imp 11868 11872
= 944 945
imp 11874 89
all 11875
imp 11876 89
+ 10516 288
= 11878 272
+ 11810 137
= 11880 272
imp 11881 214
imp 11879 11882
imp 11877 11883
all 11884
= 1521 1522
imp 11886 89
all 11887
imp 11888 89
+ 962 265
= 11890 300
imp 11891 11826
imp 11889 11892
all 11893
all 11894
spec 11845 122 11856
spec 11895 17 11896
spec 11885 5 11897
spec 11873 1 11898
mp 718 11899 1455
mp 721 11900 1455
mp 724 11901 1455
mp 214 11864 11902
subst 1750 5 1 11903 1878
subst 1882 1 5 11904 1890
refl 11769
law 11906
subst 11788 5 1 11905 11907
= 1 11797
refl 723
law 11910
subst 11909 723 288 1455 11911
subst 6473 723 11769 11908 11912
subst 11784 288 11769 11913 1455
mp 11770 11781 11914
mp 11768 1455 11915
intro 11916
gen 11917
mp 11767 1455 11918
intro 11919
dne 11920
mp 37 1455 11921
intro 11922
gen 11923
mp 741 1455 11924
intro 11925
dne 11926
intro 11927
mp 749 1455 1455
intro 11929
intro 11930
mp 751 1455 11931
intro 11932
dne 11933
mp 749 11928 11934
intro 11935
mp 444 1455 1455
intro 11937
intro 11938
mp 751 1455 11939
intro 11940
dne 11941
mp 444 11936 11942
intro 11943
mp 752 11944 1455
intro 11945
mp 742 1455 1455
intro 11947
intro 11948
mp 744 1455 11949
intro 11950
dne 11951
mp 742 11946 11952
intro 11953
mp 737 1455 1455
intro 11955
intro 11956
mp 744 1455 11957
intro 11958
dne 11959
mp 737 11954 11960
intro 11961
mp 745 11962 1455
intro 11963
intro 11964
gen 11965
gen 11966
gen 11967
gen 11968
mp 758 11765 11969
intro 11970
s 11783
+ 11972 1
= 11973 11783
imp 11974 89
all 11975
imp 11976 89
spec 191 720 1455
+ 11797 1
= 11979 11783
imp 11980 89
all 11981
imp 11982 89
= 11973 11797
imp 11984 89
all 11985
imp 11986 89
* 943 122
+ 11988 288
s 11989
+ 11990 1
* 943 17
+ 11992 137
= 11991 11993
imp 11994 89
all 11995
imp 11996 89
+ 11993 1
= 11998 5
imp 11999 89
all 12000
imp 12001 89
= 11991 5
imp 12003 89
all 12004
imp 12005 89
imp 12002 12006
imp 11997 12007
* 945 137
+ 12009 265
s 12010
+ 12011 1
= 12012 17
imp 12013 89
all 12014
imp 12015 89
= 12012 5
imp 12017 89
all 12018
imp 12019 89
imp 118 12020
imp 12016 12021
all 12022
s 720
spec 135 12024 1455
spec 12023 723 12025
spec 12008 720 12026
+ 11782 714
+ 12028 1
= 12029 11797
imp 12030 89
all 12031
imp 12032 89
= 11973 12028
imp 12034 89
all 12035
imp 12036 89
+ 11988 943
= 11991 12038
imp 12039 89
all 12040
imp 12041 89
+ 12038 1
= 12043 5
imp 12044 89
all 12045
imp 12046 89
imp 12047 12006
imp 12042 12048
+ 719 712
spec 12023 12050 12025
spec 12049 723 12051
+ 11782 712
+ 12053 1
= 12054 12028
imp 12055 89
all 12056
imp 12057 89
= 11973 12053
imp 12059 89
all 12060
imp 12061 89
+ 11988 714
= 11991 12063
imp 12064 89
all 12065
imp 12066 89
+ 12063 1
= 12068 5
imp 12069 89
all 12070
imp 12071 89
imp 12072 12006
imp 12067 12073
+ 719 259
spec 12023 12075 12025
spec 12074 12050 12076
= 12024 12075
= 11972 1
imp 12079 12006
spec 120 12024 1455
spec 12080 12075 12081
= 1 12053
addS 719 122
law 12084
refl 12075
law 12086
subst 12083 12075 12024 12085 12087
mp 12078 12082 12088
mp 12062 12077 12089
+ 11782 1
= 12091 11782
imp 12092 89
all 12093
imp 12094 89
+ 11988 1
= 12096 11988
imp 12097 89
all 12098
imp 12099 89
+ 11988 5
= 12068 12101
imp 12102 89
all 12103
imp 12104 89
imp 5882 12105
imp 12100 12106
+ 12009 1
= 12108 12009
imp 12109 89
all 12110
imp 12111 89
+ 12009 17
+ 12113 1
+ 12009 5
= 12114 12115
imp 12116 89
all 12117
imp 12118 89
imp 118 12119
imp 12112 12120
all 12121
* 1522 288
+ 12123 1
= 12124 122
imp 12125 89
all 12126
imp 12127 89
+ 12123 17
+ 12129 1
= 12130 145
imp 12131 89
all 12132
imp 12133 89
imp 118 12134
imp 12128 12135
all 12136
all 12137
spec 154 719 1455
spec 12138 719 12139
spec 12122 259 12140
spec 12107 712 12141
spec 102 719 1455
mp 12095 12142 12143
mp 718 12144 1455
mp 12058 12090 12145
mp 12037 12052 12146
+ 10392 1
= 12148 11797
imp 12149 89
all 12150
imp 12151 89
= 12029 10392
imp 12153 89
all 12154
imp 12155 89
= 12043 11992
imp 12157 89
all 12158
imp 12159 89
+ 11992 1
= 12161 5
imp 12162 89
all 12163
imp 12164 89
imp 12165 12047
imp 12160 12166
+ 12009 945
+ 12168 1
= 12169 17
imp 12170 89
all 12171
imp 12172 89
= 12169 5
imp 12174 89
all 12175
imp 12176 89
imp 118 12177
imp 12173 12178
all 12179
spec 135 12050 1455
spec 12180 722 12181
spec 12167 723 12182
* 714 178
+ 12184 1
= 12185 10392
imp 12186 89
all 12187
imp 12188 89
= 12029 12184
imp 12190 89
all 12191
imp 12192 89
* 943 259
= 12043 12194
imp 12195 89
all 12196
imp 12197 89
+ 12194 1
= 12199 5
imp 12200 89
all 12201
imp 12202 89
imp 12203 12047
imp 12198 12204
* 712 6
spec 12180 12206 12181
spec 12205 722 12207
= 12050 12206
= 12028 1
imp 12210 12047
spec 120 12050 1455
spec 12211 12206 12212
= 1 12184
mulS 712 5
law 12215
refl 12206
law 12217
subst 12214 12206 12050 12216 12218
mp 12209 12213 12219
mp 12193 12208 12220
= 961 714
imp 12222 89
all 12223
imp 12224 89
= 944 943
imp 12226 89
all 12227
imp 12228 89
= 12199 10516
imp 12230 89
all 12231
imp 12232 89
imp 10942 12233
imp 12229 12234
= 1521 945
imp 12236 89
all 12237
imp 12238 89
* 945 17
+ 12240 1
= 12241 962
imp 12242 89
all 12243
imp 12244 89
imp 118 12245
imp 12239 12246
all 12247
= 5935 122
imp 12249 89
all 12250
imp 12251 89
* 1522 17
+ 12253 1
= 12254 158
imp 12255 89
all 12256
imp 12257 89
imp 118 12258
imp 12252 12259
all 12260
all 12261
spec 167 712 1455
spec 12262 712 12263
spec 12248 6 12264
spec 12235 1 12265
spec 102 712 1455
mp 12225 12266 12267
mp 196 12268 1455
mp 12189 12221 12269
mp 12156 12183 12270
= 723 723
spec 12150 17 1455
mp 12272 12273 11911
intro 12274
mp 12152 12271 12275
mp 12033 12147 12276
mp 11987 12027 12277
= 723 720
= 11797 1
imp 12280 12002
spec 120 723 1455
spec 12281 720 12282
= 1 11783
refl 720
law 12285
subst 12284 720 288 1455 12286
subst 12280 288 720 12287 1455
mp 12279 12283 12288
mp 11983 12278 12289
mp 11977 11978 12290
intro 12291
imp 214 89
spec 710 1 1455
spec 709 5 12294
mp 12293 12295 1455
mp 196 12292 12296
intro 12297
dne 12298
intro 12299
intro 12300
intro 12301
gen 12302
gen 12303
gen 12304
gen 12305
gen 12306
gen 12307
mp 733 11971 12308
intro 12309
imp 1882 89
spec 220 1 1455
spec 219 5 12312
mp 214 12313 7076
imp 7195 131
spec 120 5 1455
spec 12315 1 12316
subst 1882 1 5 1455 1890
mp 114 12317 12318
mp 118 1455 12319
intro 12320
mp 12311 12314 12321
intro 12322
gen 12323
gen 12324
mp 711 12310 12325
intro 12326
+ 5 474
= 12328 137
spec 11171 474 1455
* 5 283
+ 17 12331
= 12332 1
spec 3201 474 3202
subst 12333 475 137 11740 12334
mp 12329 12330 12335
intro 12336
mp 11173 1455 12337
intro 12338
gen 12339
mp 478 11732 12340
intro 12341
dne 12342
intro 12343
gen 12344
gen 12345
gen 12346
gen 12347
mp 708 12327 12348
intro 12349
= 7 137
imp 12351 89
all 12352
imp 12353 89
* 9966 1
* 9326 17
s 12356
= 12355 12357
imp 12358 89
all 12359
imp 12360 89
imp 12354 12361
all 12362
imp 12363 89
all 12364
imp 214 524
imp 387 12366
all 12367
* 6 265
s 12369
* 12370 1
* 267 17
s 12372
= 12371 12373
imp 12374 89
all 12375
imp 12376 89
imp 579 12377
all 12378
imp 12379 89
all 12380
imp 12381 89
imp 12368 12382
imp 516 12383
spec 596 17 1455
spec 12384 5 12385
mp 646 12386 1455
mp 653 12387 1455
+ 9331 122
= 5 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 11607 12394
imp 12395 89
imp 836 10653
imp 821 12397
all 12398
all 12399
imp 12400 89
imp 12396 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
s 11734
* 282 288
+ 12408 17
* 12407 12409
+ 288 12410
= 12411 615
imp 12412 89
all 12413
imp 12414 89
imp 12415 89
imp 614 12416
imp 12417 89
* 11044 122
s 12419
* 11043 272
+ 12421 137
* 12420 12422
+ 272 12423
= 12424 672
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
imp 670 12429
imp 12430 89
imp 679 12431
imp 664 12432
all 12433
all 12434
imp 12435 89
imp 12418 12436
imp 12437 89
s 465
* 459 137
+ 12440 5
* 12439 12441
+ 137 12442
spec 12404 12443 1455
= 25 282
imp 12445 89
all 12446
imp 12447 89
imp 131 11306
spec 185 5 1455
spec 12449 459 12450
= 138 282
imp 12452 89
all 12453
imp 12454 89
= 25 137
imp 12456 89
all 12457
imp 12458 89
= 123 288
imp 12460 89
all 12461
imp 12462 89
imp 6913 131
imp 12463 12464
= 138 17
imp 12466 89
all 12467
imp 12468 89
imp 118 774
imp 12469 12470
all 12471
spec 135 5 1455
spec 12472 122 12473
spec 12465 459 12474
mp 12459 12475 1455
+ 6446 1
= 12477 282
imp 12478 89
all 12479
imp 12480 89
= 138 6446
imp 12482 89
all 12483
imp 12484 89
= 6833 5517
imp 12486 89
all 12487
imp 12488 89
+ 5517 1
= 12490 5
imp 12491 89
all 12492
imp 12493 89
imp 12494 6913
imp 12489 12495
= 7026 17
imp 12497 89
all 12498
imp 12499 89
imp 118 10439
imp 12500 12501
all 12502
spec 135 122 1455
spec 12503 228 12504
spec 12496 459 12505
= 122 228
spec 6935 228 6936
= 1 6446
spec 56 122 1455
refl 228
law 12511
subst 12509 228 122 12510 12512
mp 12507 12508 12513
mp 12485 12506 12514
= 138 137
imp 12516 89
all 12517
imp 12518 89
= 243 259
imp 12520 89
all 12521
imp 12522 89
= 243 712
imp 12524 89
all 12525
imp 12526 89
= 12490 719
imp 12528 89
all 12529
imp 12530 89
imp 6913 12531
imp 12527 12532
= 243 714
imp 12534 89
all 12535
imp 12536 89
+ 6509 1
= 12538 10392
imp 12539 89
all 12540
imp 12541 89
imp 118 12542
imp 12537 12543
all 12544
= 12538 158
imp 12546 89
all 12547
imp 12548 89
imp 118 12549
imp 646 12550
all 12551
all 12552
spec 167 51 1455
spec 12553 178 12554
spec 12545 122 12555
spec 12533 122 12556
spec 378 17 1455
mp 12523 12557 12558
spec 102 122 1455
mp 12519 12559 12560
mp 12481 12515 12561
mp 12455 12476 12562
mp 12448 12451 12563
mp 614 1455 12564
* 1 12441
+ 12566 137
* 12567 460
+ 12568 5
= 12443 12569
spec 12413 12567 1455
s 623
* 12572 12409
+ 288 12573
* 1 12409
+ 12575 288
* 12576 283
+ 12577 17
= 12574 12578
s 11608
* 9325 265
+ 12581 5
* 12580 12582
+ 265 12583
* 1 12582
+ 12585 265
* 12586 9326
+ 12587 5
= 12584 12588
all 12589
s 11627
* 11043 17
+ 12592 5
* 12591 12593
+ 17 12594
* 1 12593
+ 12596 17
* 12597 11044
+ 12598 5
= 12595 12599
all 12600
all 12601
spec 609 459 1455
spec 12602 137 12603
spec 12590 5 12604
spec 12579 1 12605
mp 12570 12571 12606
intro 12607
mp 12415 12565 12608
intro 12609
mp 12418 1455 12610
= 11674 12423
imp 12612 89
all 12613
imp 12614 89
* 8653 1
= 12616 5
imp 12617 89
all 12618
imp 12619 89
+ 300 5
= 12621 8659
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 8657 12626
imp 12627 89
imp 12620 12628
imp 8666 12629
+ 12581 122
* 12357 12631
= 179 10219
imp 12633 89
all 12634
imp 12635 89
+ 10224 17
= 298 12637
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 12636 12642
imp 12643 89
* 10219 1
= 12645 5
imp 12646 89
all 12647
imp 12648 89
+ 298 5
= 12650 12637
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12636 12655
imp 12656 89
imp 12649 12657
imp 12644 12658
all 12659
* 5422 1
= 12661 5
imp 12662 89
all 12663
imp 12664 89
+ 894 5
= 12666 5428
imp 12667 89
all 12668
imp 12669 89
imp 12670 89
imp 5426 12671
imp 12672 89
imp 12665 12673
imp 5435 12674
all 12675
all 12676
+ 901 5
= 12678 615
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 614 12683
imp 12684 89
imp 627 12685
imp 9685 12686
all 12687
all 12688
all 12689
spec 641 265 1455
spec 12690 288 12691
spec 12677 5 12692
spec 12660 1 12693
spec 12630 12632 12694
mp 679 12695 1455
= 11674 12420
imp 12697 89
all 12698
imp 12699 89
* 943 272
s 12701
* 12702 137
s 12703
= 12616 12704
imp 12705 89
all 12706
imp 12707 89
* 12704 5
= 12616 12709
imp 12710 89
all 12711
imp 12712 89
imp 12708 12713
= 12645 17
imp 12715 89
all 12716
imp 12717 89
= 12645 69
imp 12719 89
all 12720
imp 12721 89
imp 12718 12722
all 12723
spec 407 9966 1455
spec 12724 12357 12725
spec 12714 12631 12726
= 7 265
imp 12728 89
all 12729
imp 12730 89
* 9751 1
= 12732 12704
imp 12733 89
all 12734
imp 12735 89
imp 12731 12736
spec 12737 5 1455
mp 664 12738 1455
mp 12700 12727 12739
mp 12615 12696 12740
intro 12741
intro 12742
gen 12743
gen 12744
mp 12435 12611 12745
intro 12746
mp 12438 12444 12747
intro 12748
mp 12406 1455 12749
intro 12750
gen 12751
mp 12365 12388 12752
intro 12753
dne 12754
intro 12755
intro 12756
intro 12757
gen 12758
gen 12759
gen 12760
gen 12761
mp 703 12350 12762
intro 12763
mp 614 1455 1455
intro 12765
intro 12766
mp 621 1455 12767
intro 12768
dne 12769
mp 614 1455 12770
mp 619 1455 1455
intro 12772
intro 12773
mp 621 1455 12774
intro 12775
dne 12776
+ 265 17
= 12778 12389
imp 12779 89
all 12780
imp 12781 89
= 11608 17
imp 12783 89
all 12784
+ 272 122
+ 11049 137
= 12786 12787
imp 12788 89
all 12789
imp 12790 89
* 8 9326
+ 12792 122
= 12778 12793
spec 12789 8 1455
* 18 11044
+ 12796 137
= 3669 12797
* 5 9326
+ 12799 122
= 1 272
refl 265
law 12802
subst 12801 265 12800 1455 12803
* 17 11044
+ 12805 137
+ 12806 1
= 12807 12797
* 11044 5
= 1 12809
refl 11608
law 12811
subst 12810 11608 17 1455 12812
subst 2480 17 11608 12813 2482
+ 12806 12809
= 12815 1
* 1 2723
* 1 288
* 5 2723
* 5 288
+ 12820 122
+ 12819 12821
+ 5 12822
+ 12818 12823
+ 12817 12824
+ 1 12825
= 1 12797
= 12797 1
+ 12819 12820
+ 5 12829
+ 12818 12830
+ 12817 12831
+ 1 12832
+ 12833 122
* 288 265
* 5 12835
* 17 12835
* 17 265
+ 12837 12838
+ 17 12839
+ 1393 12840
+ 12836 12841
+ 5 12842
+ 12843 137
= 12844 1
+ 12832 122
+ 1 12846
+ 12842 137
+ 5 12848
= 12849 8
= 12848 1
+ 12831 122
+ 12817 12852
+ 12841 137
+ 12836 12854
+ 12836 1
= 12855 12856
= 12854 1
+ 12830 122
+ 12818 12859
+ 12840 137
+ 1393 12861
+ 1393 1
= 12862 12863
= 12861 1
+ 12829 122
+ 5 12866
+ 12839 137
+ 17 12868
= 12869 25
+ 12839 1
+ 12838 1
+ 12837 12872
= 12871 12873
* 265 272
* 122 12875
+ 12876 5
+ 12877 1
+ 12876 8
= 12878 12879
all 12880
spec 23 12819 1455
spec 12881 12820 12882
spec 12874 122 12883
refl 12867
law 12885
subst 12870 12866 12822 12884 12886
+ 12840 1
+ 17 12871
= 12888 12889
+ 122 8
= 169 12891
all 12892
spec 23 5 1455
spec 12893 12829 12894
spec 12890 122 12895
subst 12865 12867 12823 12887 12896
refl 12860
law 12898
subst 12864 12859 12823 12897 12899
+ 12841 1
+ 1393 12888
= 12901 12902
+ 2475 5
+ 12904 1
+ 2475 8
= 12905 12906
all 12907
spec 23 12818 1455
spec 12908 12830 12909
spec 12903 122 12910
subst 12858 12860 12824 12900 12911
refl 12853
law 12913
subst 12857 12852 12824 12912 12914
+ 12842 1
+ 12836 12901
= 12916 12917
* 17 12875
+ 12919 5
+ 12920 1
+ 12919 8
= 12921 12922
all 12923
spec 23 12817 1455
spec 12924 12831 12925
spec 12918 122 12926
subst 12851 12853 12825 12915 12927
refl 12847
law 12929
subst 12850 12846 12825 12928 12930
+ 12843 1
+ 5 12916
= 12932 12933
spec 23 1 1455
spec 22 12832 12935
spec 12934 122 12936
subst 12845 12847 12826 12931 12937
= 12797 6893
= 12796 1
+ 2723 288
+ 51 12941
* 13 12942
+ 5 17
+ 12835 265
+ 51 12945
* 12944 12946
= 12947 1
+ 12817 12818
+ 1 12949
+ 12950 12830
+ 12836 1393
+ 5 12952
+ 12953 12840
= 12954 1
+ 12949 12830
+ 1 12956
+ 12952 12840
+ 5 12958
= 12959 8
+ 12952 1
+ 12836 12863
= 12961 12962
spec 12924 12818 12925
spec 12963 12830 12964
refl 12957
law 12966
subst 12960 12956 12832 12965 12967
+ 12953 1
+ 5 12961
= 12969 12970
spec 22 12949 12935
spec 12971 12830 12972
subst 12955 12957 12833 12968 12973
* 1 12942
* 5 12942
+ 12975 12976
* 5 12946
* 17 12946
+ 12978 12979
= 12980 1
+ 12950 12976
+ 12953 12979
= 12983 12969
= 12979 1
* 5 51
* 5 12941
+ 12986 12987
* 17 12945
+ 3964 12989
= 12990 1
+ 5 12987
+ 17 12989
= 12993 25
+ 12835 1
* 17 12995
+ 12837 70
= 12996 12997
spec 3088 2723 3089
spec 12998 288 12999
refl 12992
law 13001
subst 12994 12987 12829 13000 13002
+ 1 12989
= 12990 13004
spec 53 5 1455
refl 12988
law 13007
subst 13005 12986 5 13006 13008
subst 12991 12992 12830 13003 13009
* 17 243
+ 3964 70
= 13011 13012
spec 3088 51 3089
spec 13013 12941 13014
subst 12985 12988 12830 13010 13015
refl 12982
law 13017
subst 12984 12976 12830 13016 13018
+ 1 12979
= 12980 13020
= 12978 1
* 1 12941
+ 52 13023
* 5 12945
+ 12986 13025
= 13026 1
+ 1 13023
+ 5 13025
= 13029 8
* 5 12995
+ 12836 59
= 13031 13032
spec 74 1 1455
spec 73 2723 13034
spec 13033 288 13035
refl 13028
law 13037
subst 13030 13023 12949 13036 13038
+ 1 13025
= 13026 13040
spec 53 1 1455
refl 13024
law 13043
subst 13041 52 1 13042 13044
subst 13027 13028 12950 13039 13045
* 5 243
+ 12986 59
= 13047 13048
spec 73 51 13034
spec 13049 12941 13050
subst 13022 13024 12950 13046 13051
refl 12977
law 13053
subst 13021 12975 12950 13052 13054
subst 12981 12982 12951 13019 13055
* 12944 1
+ 59 70
= 13057 13058
spec 80 1 1455
spec 79 5 13060
spec 13059 12942 13061
subst 12948 12977 12951 13056 13062
subst 12948 12951 12833 12974 13063
* 13 9326
* 12944 11044
= 13066 13057
= 11044 1
+ 12941 51
+ 12945 51
= 13070 1
+ 51 288
+ 2723 13072
+ 12835 243
+ 51 12995
= 13074 13075
+ 12875 8
+ 12875 1
+ 5 13078
= 13077 13079
all 13080
spec 34 2723 1455
spec 13081 51 13082
spec 13076 288 13083
+ 2723 2485
+ 12835 2488
= 13086 12995
+ 1 265
= 7026 13088
spec 15 288 1455
spec 13089 51 13090
refl 13085
law 13092
subst 13087 2485 13072 13091 13093
+ 12945 1
+ 12835 7026
= 13095 13096
+ 12875 5
+ 13098 1
= 13099 13077
all 13100
spec 23 2723 1455
spec 13101 288 13102
spec 13097 51 13103
subst 13071 13085 13073 13094 13104
subst 13071 13073 12942 13084 13105
s 12941
= 1 13070
+ 12941 0
s 13109
+ 12945 0
s 13111
= 13112 203
add0 12941
law 13114
refl 13110
law 13116
subst 13113 13109 12941 13115 13117
addS 12941 0
law 13119
subst 13071 13110 13107 13118 13120
refl 13069
law 13122
subst 13108 13069 13107 13121 13123
= 11044 203
= 11043 1
+ 51 137
* 13127 288
* 13072 265
= 13129 1
+ 288 2723
spec 13089 2723 13090
+ 5517 2723
+ 5399 12835
+ 1 12835
= 13134 13135
spec 56 288 1455
refl 13133
law 13138
subst 13136 5517 288 13137 13139
* 13072 1
+ 55 1394
= 13141 13142
spec 3399 137 3400
spec 13143 288 13144
subst 13130 13133 13131 13140 13145
subst 13130 13131 12941 13132 13146
= 11043 1397
= 714 1
+ 137 51
= 6833 11774
spec 15 137 1455
spec 13151 51 13152
= 1 2485
= 2485 1
+ 137 0
s 13156
+ 288 0
s 13158
= 13159 203
add0 137
law 13161
refl 13157
law 13163
subst 13160 13156 137 13162 13164
addS 137 0
law 13166
subst 13155 13157 712 13165 13167
refl 13150
law 13169
subst 13154 13150 712 13168 13170
subst 13149 13150 13127 13153 13171
refl 9325
law 13173
subst 13148 712 13127 13172 13174
subst 13126 13128 12941 13147 13175
refl 9326
law 13177
subst 13125 9325 12941 13176 13178
subst 13068 13107 13069 13124 13179
subst 13068 13069 12942 13106 13180
refl 13065
law 13182
subst 13067 9326 12942 13181 13183
= 12796 11049
spec 3201 1 3202
refl 12792
law 13187
subst 13185 8 13 13186 13188
subst 12940 13065 12943 13184 13189
subst 12940 12943 12833 13064 13190
refl 12793
law 13192
subst 12939 12792 12833 13191 13193
subst 12828 12834 12826 12938 13194
subst 12827 12793 12826 13195 13193
+ 12823 12950
+ 12838 137
+ 12837 13198
+ 17 13199
+ 13200 12953
= 13201 1
+ 12818 12822
+ 12817 13203
+ 1 13204
+ 5 13205
+ 1393 13199
+ 12836 13207
+ 5 13208
+ 17 13209
= 13210 1
+ 5 13204
+ 1 13212
+ 17 13208
+ 5 13214
= 13215 8
= 13214 1
+ 5 13203
+ 12817 13218
+ 17 13207
+ 12836 13220
= 13221 12856
+ 17 12863
+ 1393 25
= 13223 13224
+ 5 123
= 12891 13226
all 13227
spec 34 5 1455
spec 13228 12818 13229
spec 13225 12822 13230
refl 13219
law 13232
subst 13222 13218 12824 13231 13233
+ 17 12856
+ 12836 25
= 13235 13236
spec 13228 12817 13229
spec 13237 13203 13238
subst 13217 13219 12825 13234 13239
refl 13213
law 13241
subst 13216 13212 12825 13240 13242
spec 13228 1 13229
spec 32 13204 13244
subst 13211 13213 12826 13243 13245
+ 12822 12950
+ 5 13247
+ 13199 12953
+ 17 13249
= 13250 25
= 13249 1
+ 12818 12821
+ 12817 13253
+ 1 13254
+ 12819 13255
+ 1393 13198
+ 12836 13257
+ 5 13258
+ 12837 13259
= 13260 1
+ 12819 13254
+ 1 13262
+ 12837 13258
+ 5 13264
= 13265 8
= 13264 1
+ 12819 13253
+ 12817 13268
+ 12837 13257
+ 12836 13270
= 13271 12856
+ 12837 12863
+ 12837 1
+ 1393 13274
= 13273 13275
+ 12876 1
+ 5 13277
= 12879 13278
all 13279
spec 34 12819 1455
spec 13280 12818 13281
spec 13276 12821 13282
refl 13269
law 13284
subst 13272 13268 13203 13283 13285
+ 12837 12856
+ 12836 13274
= 13287 13288
spec 13280 12817 13281
spec 13289 13253 13290
subst 13267 13269 13204 13286 13291
refl 13263
law 13293
subst 13266 13262 13204 13292 13294
+ 12837 8
+ 5 13274
= 13296 13297
spec 13280 1 13281
spec 13298 13254 13299
subst 13261 13263 13205 13295 13300
+ 12821 12950
+ 12819 13302
+ 13198 12953
+ 12837 13304
= 13305 13274
= 13304 1
+ 12818 122
+ 12817 13308
+ 1 13309
+ 12820 13310
+ 1393 137
+ 12836 13312
+ 5 13313
+ 12838 13314
= 13315 1
+ 12820 13309
+ 1 13317
+ 12838 13313
+ 5 13319
= 13320 8
= 13319 1
+ 12820 13308
+ 12817 13323
+ 12838 13312
+ 12836 13325
= 13326 12856
+ 12838 12863
+ 1393 12872
= 13328 13329
* 122 272
+ 13331 8
+ 13331 1
+ 5 13333
= 13332 13334
all 13335
spec 34 12820 1455
spec 13336 12818 13337
spec 13330 122 13338
refl 13324
law 13340
subst 13327 13323 13253 13339 13341
+ 12838 12856
+ 12836 12872
= 13343 13344
spec 13336 12817 13337
spec 13345 13308 13346
subst 13322 13324 13254 13342 13347
refl 13318
law 13349
subst 13321 13317 13254 13348 13350
+ 12838 8
+ 5 12872
= 13352 13353
spec 13336 1 13337
spec 13354 13309 13355
subst 13316 13318 13255 13351 13356
+ 122 12950
+ 12820 13358
+ 137 12953
+ 12838 13360
= 13361 12872
= 13360 1
+ 122 12949
+ 1 13364
+ 137 12952
+ 5 13366
= 13367 8
= 13366 1
+ 122 12818
+ 12817 13370
+ 137 1393
+ 12836 13372
= 13373 12856
spec 6894 12818 6895
refl 13371
law 13376
subst 13374 13370 13308 13375 13377
+ 137 12856
+ 12836 138
= 13379 13380
+ 288 8
+ 5 6833
= 13382 13383
all 13384
spec 34 122 1455
spec 13385 12817 13386
spec 13381 12818 13387
subst 13369 13371 13309 13378 13388
refl 13365
law 13390
subst 13368 13364 13309 13389 13391
spec 13385 1 13386
spec 3823 12949 13393
subst 13363 13365 13310 13392 13394
refl 13359
law 13396
subst 13362 13358 13310 13395 13397
+ 13198 1
+ 12838 138
= 13399 13400
+ 13331 5
+ 13402 1
= 13403 13332
all 13404
spec 23 12820 1455
spec 13405 122 13406
spec 13401 12950 13407
subst 13307 13359 13311 13398 13408
subst 13307 13311 13255 13357 13409
refl 13303
law 13411
subst 13306 13302 13255 13410 13412
+ 13199 1
+ 12837 13399
= 13414 13415
spec 12881 12821 12882
spec 13416 12950 13417
subst 13252 13303 13256 13413 13418
subst 13252 13256 13205 13301 13419
refl 13248
law 13421
subst 13251 13247 13205 13420 13422
+ 13200 1
+ 17 13414
= 13424 13425
spec 12893 12822 12894
spec 13426 12950 13427
subst 13202 13248 13206 13423 13428
subst 13202 13206 12826 13246 13429
+ 12823 11608
+ 13200 12809
= 13432 13424
= 12809 1
* 12942 1
* 12946 5
= 13436 1
* 12941 1
+ 55 13438
* 12945 5
+ 244 13440
= 13441 1
+ 1 13438
+ 5 13440
= 13444 8
= 13440 1
* 2723 1
+ 13447 1394
* 12835 5
+ 13449 2476
= 13450 1
+ 12817 1394
+ 12836 2476
= 13453 12856
= 2054 1397
spec 66 288 1455
spec 13455 1 13456
refl 13452
law 13458
subst 13454 1394 12818 13457 13459
= 13450 7097
= 13449 1
* 137 12818
* 288 1393
= 13464 1
* 2898 288
* 12820 1
* 5 1394
= 13467 13468
spec 85 137 2915
spec 13469 288 13470
* 2942 288
* 3147 265
= 13473 1397
= 1394 12818
spec 66 137 1455
spec 13475 1 13476
refl 13472
law 13478
subst 13474 2942 2898 13477 13479
= 1 13473
* 2476 1
* 265 59
= 13482 13483
all 13484
spec 86 137 1455
spec 13485 1 13486
spec 3150 288 13487
subst 13481 13472 13463 13488 13479
subst 13465 13472 13466 13480 13489
subst 13465 13466 12817 13471 13490
* 137 1394
* 288 2476
= 13493 1394
refl 13492
law 13495
subst 13494 1394 12818 13457 13496
* 12835 1
* 288 2054
= 13498 13499
spec 13485 288 13486
spec 13500 1 13501
subst 13462 13492 13463 13497 13502
subst 13462 13463 12817 13491 13503
refl 13448
law 13505
subst 13461 13447 12817 13504 13506
subst 13451 13452 12949 13460 13507
* 12945 1
+ 13498 2054
= 13509 13510
* 13098 1
* 12875 1
+ 13513 59
= 13512 13514
all 13515
spec 80 2723 1455
spec 13516 288 13517
spec 13511 1 13518
subst 13446 13448 12949 13508 13519
refl 13443
law 13521
subst 13445 13438 12949 13520 13522
+ 1 13440
= 13441 13524
spec 56 1 1455
refl 13439
law 13527
subst 13525 55 1 13526 13528
subst 13442 13443 12950 13523 13529
* 12946 1
+ 55 13509
= 13531 13532
spec 3399 12941 3400
spec 13533 1 13534
subst 13437 13439 12950 13530 13535
= 12809 64
subst 13537 9326 12942 13181 12812
subst 13434 13435 12950 13536 13538
refl 13431
law 13540
subst 13433 11608 12950 13539 13541
+ 1 12809
= 12815 13543
= 12806 1
= 12806 6893
= 12805 1
= 12805 70
refl 12799
law 13549
subst 13548 9326 12942 13181 13550
subst 13547 12976 12830 13016 13551
refl 12800
law 13553
subst 13546 12799 12830 13552 13554
subst 13545 12859 12823 12897 13555
+ 12800 11608
refl 13557
law 13558
subst 13544 12800 12823 13556 13559
subst 12816 13431 13197 13542 13560
subst 12816 13197 12826 13430 13561
subst 12816 12826 12793 13196 13562
subst 12808 11608 17 12814 13563
subst 12798 12800 265 12804 13564
mp 12794 12795 13565
intro 13566
mp 12791 1455 13567
intro 13568
gen 13569
mp 12785 1455 13570
intro 13571
dne 13572
mp 12782 1455 13573
intro 13574
gen 13575
mp 618 12777 13576
intro 13577
dne 13578
mp 632 12771 13579
intro 13580
intro 13581
intro 13582
gen 13583
gen 13584
gen 13585
gen 13586
gen 13587
mp 642 12764 13588
intro 13589
+ 2644 17
* 804 13591
+ 122 13592
= 13593 1
+ 17 2666
+ 5 13595
+ 2664 13596
+ 3411 13597
+ 2797 13598
+ 64 13599
* 5 13591
+ 13601 122
* 13602 712
+ 13603 17
= 1 13604
= 13604 1
+ 2664 13595
+ 3411 13607
+ 2797 13608
+ 64 13609
+ 13610 5
+ 122 2685
+ 2683 13612
+ 3413 13613
+ 2804 13614
+ 2669 13615
+ 13616 17
= 13617 1
+ 13609 5
+ 64 13619
+ 13615 17
+ 2669 13621
+ 2669 1
= 13622 13623
= 13621 1
+ 13608 5
+ 2797 13626
+ 13614 17
+ 2804 13628
= 13629 2937
= 13628 1
+ 13607 5
+ 3411 13632
+ 13613 17
+ 3413 13634
+ 3413 1
= 13635 13636
= 13634 1
+ 13595 5
+ 2664 13639
+ 13612 17
+ 2683 13641
+ 2683 1
= 13642 13643
= 13641 1
+ 5 2666
+ 17 13646
+ 122 25
+ 17 123
= 13648 13649
spec 3824 5 3825
spec 13650 2666 13651
+ 2666 5
+ 17 13653
+ 2685 17
+ 122 13655
= 13656 123
+ 2685 1
+ 1 2685
= 13658 13659
spec 15 2666 1455
spec 13660 5 13661
refl 13654
law 13663
subst 13657 13653 13646 13662 13664
+ 13612 1
+ 122 13658
= 13666 13667
= 6817 3821
all 13669
spec 23 17 1455
spec 13670 2666 13671
spec 13668 5 13672
subst 13645 13654 13647 13665 13673
subst 13645 13647 13596 13652 13674
refl 13640
law 13676
subst 13644 13639 13596 13675 13677
+ 13613 1
+ 2683 13666
= 13679 13680
+ 2701 5
+ 13682 1
+ 2701 8
= 13683 13684
all 13685
spec 23 2664 1455
spec 13686 13595 13687
spec 13681 5 13688
subst 13638 13640 13597 13678 13689
refl 13633
law 13691
subst 13637 13632 13597 13690 13692
+ 13614 1
+ 3413 13679
= 13694 13695
* 17 2723
+ 13697 5
+ 13698 1
+ 13697 8
= 13699 13700
all 13701
spec 23 3411 1455
spec 13702 13607 13703
spec 13696 5 13704
subst 13631 13633 13598 13693 13705
refl 13627
law 13707
subst 13630 13626 13598 13706 13708
+ 13615 1
+ 2804 13694
= 13710 13711
* 17 4554
+ 13713 5
+ 13714 1
+ 13713 8
= 13715 13716
all 13717
spec 23 2797 1455
spec 13718 13608 13719
spec 13712 5 13720
subst 13625 13627 13599 13709 13721
refl 13620
law 13723
subst 13624 13619 13599 13722 13724
+ 13616 1
+ 2669 13710
= 13726 13727
+ 13653 1
+ 2666 8
= 13729 13730
all 13731
spec 23 64 1455
spec 13732 13609 13733
spec 13728 5 13734
subst 13618 13620 13600 13725 13735
= 13604 42
= 13603 1
+ 3411 17
+ 64 13739
* 13740 3961
+ 3413 122
+ 2669 13742
* 13743 13127
= 13744 1
+ 64 2797
+ 13746 13608
+ 2669 2804
+ 13748 1
+ 2669 2937
= 13749 13750
spec 13732 2797 13733
spec 13751 13608 13752
* 64 3961
* 13739 3961
+ 13754 13755
* 2669 13127
* 13742 13127
+ 13757 13758
= 13759 1
+ 13746 13755
+ 13748 13758
= 13762 13749
= 13758 1
+ 3411 2664
+ 13765 13595
+ 3413 2683
+ 13767 1
+ 3413 13643
= 13768 13769
spec 13702 2664 13703
spec 13770 13595 13771
* 3411 3961
* 17 3961
+ 13773 13774
* 3413 13127
* 122 13127
+ 13776 13777
= 13778 1
+ 13765 13774
+ 13767 13777
= 13781 13768
= 13777 1
+ 3964 2666
+ 3966 2685
= 13785 13659
refl 13784
law 13787
subst 13786 3964 17 3970 13788
spec 3976 122 3977
subst 13783 13784 13595 13789 13790
refl 13780
law 13792
subst 13782 13774 13595 13791 13793
+ 1 13777
= 13778 13795
= 13776 1
* 3411 51
* 3411 122
+ 13798 13799
* 3413 51
* 3413 137
+ 13801 13802
= 13803 1
+ 3411 13799
+ 3413 13802
= 13806 13636
= 13802 1
* 2666 122
* 1 13809
* 2685 137
* 5 13811
= 13812 59
spec 3458 122 3459
refl 13810
law 13815
subst 13813 13809 2653 13814 13816
* 3413 1
* 5 3456
= 13818 13819
spec 85 2666 2915
spec 13820 122 13821
subst 13808 13810 2664 13817 13822
refl 13805
law 13824
subst 13807 13799 2664 13823 13825
+ 1 13802
= 13803 13827
spec 53 3411 1455
refl 13800
law 13830
subst 13828 13798 3411 13829 13831
subst 13804 13805 13765 13826 13832
* 3413 243
+ 13801 13818
= 13834 13835
* 13697 8
* 13697 5
* 13697 1
+ 13838 13839
= 13837 13840
all 13841
spec 74 3411 1455
spec 13842 51 13843
spec 13836 122 13844
subst 13797 13800 13765 13833 13845
refl 13775
law 13847
subst 13796 13773 13765 13846 13848
subst 13779 13780 13766 13794 13849
* 13742 1
+ 13818 396
= 13851 13852
* 13698 1
+ 13839 59
= 13854 13855
all 13856
spec 80 3411 1455
spec 13857 17 13858
spec 13853 3961 13859
subst 13764 13775 13766 13850 13860
subst 13764 13766 13608 13772 13861
refl 13761
law 13863
subst 13763 13755 13608 13862 13864
+ 1 13758
= 13759 13866
= 13757 1
* 64 51
+ 13869 3057
* 2669 51
* 2669 137
+ 13871 13872
= 13873 1
+ 64 3057
+ 2669 13872
= 13876 13623
refl 13875
law 13878
subst 13877 3057 2797 3062 13879
+ 1 13872
= 13873 13881
spec 53 64 1455
refl 13870
law 13884
subst 13882 13869 64 13883 13885
subst 13874 13875 13746 13880 13886
* 2669 243
+ 13871 3058
= 13888 13889
* 2666 8
+ 3475 2849
= 13891 13892
all 13893
spec 74 64 1455
spec 13894 51 13895
spec 13890 122 13896
subst 13868 13870 13746 13887 13897
refl 13756
law 13899
subst 13867 13754 13746 13898 13900
subst 13760 13761 13747 13865 13901
* 13743 1
+ 3058 13851
= 13903 13904
* 13653 1
+ 2849 59
= 13906 13907
all 13908
spec 80 64 1455
spec 13909 13739 13910
spec 13905 3961 13911
subst 13745 13756 13747 13902 13912
subst 13745 13747 13610 13753 13913
* 13740 259
* 13743 712
= 13916 13903
= 712 1
spec 6894 51 6895
= 1 13150
= 13150 1
+ 122 0
s 13922
= 13157 203
add0 122
law 13925
refl 13923
law 13927
subst 13924 13922 122 13926 13928
addS 122 0
law 13930
subst 13921 13923 259 13929 13931
refl 1650
law 13933
subst 13920 1650 259 13932 13934
subst 13918 1650 3961 13919 13935
refl 13915
law 13937
subst 13917 259 3961 13936 13938
* 1 712
= 13603 13940
= 13602 1
+ 64 3411
+ 13943 17
+ 2669 3413
+ 13945 1
+ 2669 13636
= 13946 13947
spec 13732 3411 13733
spec 13948 17 13949
= 13602 3669
= 13601 1
* 1 13646
* 5 25
+ 2669 59
= 13954 13955
spec 73 5 13034
spec 13956 2666 13957
= 13601 59
= 13591 1
= 13591 42
refl 599
law 13962
subst 13961 505 2666 3488 13963
subst 13960 13653 13646 13662 13964
refl 602
law 13966
subst 13959 599 13646 13965 13967
subst 13952 13953 13943 13958 13968
refl 603
law 13970
subst 13951 602 13943 13969 13971
subst 13942 13944 13740 13950 13972
refl 604
law 13974
subst 13941 603 13740 13973 13975
subst 13738 13915 13741 13939 13976
subst 13738 13741 13610 13914 13977
refl 605
law 13979
subst 13737 604 13610 13978 13980
subst 13606 13611 13600 13736 13981
subst 13605 605 13600 13982 13980
+ 2664 13646
+ 3411 13984
+ 2797 13985
+ 64 13986
+ 17 13987
+ 17 2685
+ 2683 13989
+ 3413 13990
+ 2804 13991
+ 2669 13992
+ 122 13993
= 13994 1
+ 17 13986
+ 64 13996
+ 122 13992
+ 2669 13998
= 13999 13623
= 13998 1
+ 17 13985
+ 2797 14002
+ 122 13991
+ 2804 14004
= 14005 2937
= 14004 1
+ 17 13984
+ 3411 14008
+ 122 13990
+ 3413 14010
= 14011 13636
= 14010 1
+ 2664 13647
+ 122 13989
+ 2683 14015
= 14016 13643
refl 14014
law 14018
subst 14017 13647 13596 13652 14019
+ 122 13643
+ 2683 123
= 14021 14022
spec 3824 2664 3825
spec 14023 13646 14024
subst 14013 14014 13597 14020 14025
refl 14009
law 14027
subst 14012 14008 13597 14026 14028
+ 122 13636
+ 3413 123
= 14030 14031
spec 3824 3411 3825
spec 14032 13984 14033
subst 14007 14009 13598 14029 14034
refl 14003
law 14036
subst 14006 14002 13598 14035 14037
+ 122 2937
+ 2804 123
= 14039 14040
spec 3824 2797 3825
spec 14041 13985 14042
subst 14001 14003 13599 14038 14043
refl 13997
law 14045
subst 14000 13996 13599 14044 14046
+ 122 13623
+ 2669 123
= 14048 14049
spec 3824 64 3825
spec 14050 13986 14051
subst 13995 13997 13600 14047 14052
= 13593 123
= 13592 1
+ 1 1424
+ 51 14056
* 14057 13646
+ 5 2675
+ 51 14059
* 14060 13989
= 14061 1
+ 2797 13765
+ 64 14063
+ 13646 14064
+ 2804 13767
+ 2669 14066
+ 13989 14067
= 14068 1
+ 2664 2666
+ 3411 14070
+ 2797 14071
+ 64 14072
+ 5 14073
+ 2683 2685
+ 3413 14075
+ 2804 14076
+ 2669 14077
+ 17 14078
= 14079 1
+ 5 14072
+ 64 14081
+ 17 14077
+ 2669 14083
= 14084 13623
= 14083 1
+ 5 14071
+ 2797 14087
+ 17 14076
+ 2804 14089
= 14090 2937
= 14089 1
+ 5 14070
+ 3411 14093
+ 17 14075
+ 3413 14095
= 14096 13636
+ 17 13643
+ 2683 25
= 14098 14099
spec 13228 2664 13229
spec 14100 2666 14101
refl 14094
law 14103
subst 14097 14093 13984 14102 14104
+ 17 13636
+ 3413 25
= 14106 14107
spec 13228 3411 13229
spec 14108 14070 14109
subst 14092 14094 13985 14105 14110
refl 14088
law 14112
subst 14091 14087 13985 14111 14113
+ 17 2937
+ 2804 25
= 14115 14116
spec 13228 2797 13229
spec 14117 14071 14118
subst 14086 14088 13986 14114 14119
refl 14082
law 14121
subst 14085 14081 13986 14120 14122
+ 17 13623
+ 2669 25
= 14124 14125
spec 13228 64 13229
spec 14126 14072 14127
subst 14080 14082 13987 14123 14128
+ 2666 14064
+ 5 14130
+ 2685 14067
+ 17 14132
= 14133 25
= 14132 1
+ 2666 14063
+ 64 14136
+ 2685 14066
+ 2669 14138
= 14139 13623
= 14138 1
+ 2666 13765
+ 2797 14142
+ 2685 13767
+ 2804 14144
= 14145 2937
= 14144 1
+ 2666 2664
+ 3411 14148
+ 2685 2683
+ 3413 14150
= 14151 13636
spec 13660 2664 13661
refl 14149
law 14154
subst 14152 14148 14070 14153 14155
+ 2685 13636
+ 3413 13658
= 14157 14158
+ 2723 8
+ 2723 1
+ 5 14161
= 14160 14162
all 14163
spec 34 2666 1455
spec 14164 3411 14165
spec 14159 2664 14166
subst 14147 14149 14071 14156 14167
refl 14143
law 14169
subst 14146 14142 14071 14168 14170
+ 2685 2937
+ 2804 13658
= 14172 14173
spec 14164 2797 14165
spec 14174 13765 14175
subst 14141 14143 14072 14171 14176
refl 14137
law 14178
subst 14140 14136 14072 14177 14179
+ 2685 13623
+ 2669 13658
= 14181 14182
spec 14164 64 14165
spec 14183 14063 14184
subst 14135 14137 14073 14180 14185
refl 14131
law 14187
subst 14134 14130 14073 14186 14188
+ 13989 1
+ 17 13658
= 14190 14191
spec 12893 2666 12894
spec 14192 14064 14193
subst 14069 14131 14074 14189 14194
subst 14069 14074 13987 14129 14195
* 51 13646
* 14056 13646
+ 14197 14198
* 51 13989
* 14059 13989
+ 14200 14201
= 14202 1
+ 13646 14198
+ 13989 14201
= 14205 14190
= 14201 1
+ 2797 2664
+ 13943 14208
+ 2804 2683
+ 13945 14210
= 14211 1
+ 3411 14208
+ 64 14213
+ 3413 14210
+ 2669 14215
= 14216 13623
+ 3413 2937
+ 2804 13636
= 14218 14219
+ 13697 1
+ 5 14221
= 13700 14222
all 14223
spec 34 3411 1455
spec 14224 2797 14225
spec 14220 2664 14226
refl 14214
law 14228
subst 14217 14213 14063 14227 14229
spec 13948 14208 13949
subst 14212 14214 14064 14230 14231
* 1424 13646
+ 13953 14233
* 5 13989
* 2675 13989
+ 14235 14236
= 14237 1
+ 13943 14233
+ 13945 14236
= 14240 13946
= 14236 1
* 1424 2666
+ 3100 14243
* 2675 2685
+ 3103 14245
= 14246 1
+ 2797 14243
+ 2804 14245
= 14249 2937
= 14245 1
* 122 2666
* 1 14252
* 137 2685
* 5 14254
= 14255 59
= 14254 1
* 505 122
* 2644 137
= 14259 2898
refl 14258
law 14261
subst 14260 505 2666 3488 14262
= 1 14259
* 2644 1
* 137 396
= 14265 14266
spec 3151 17 3152
spec 14267 122 14268
subst 14264 14258 14252 14269 14262
subst 14257 14258 13809 14263 14270
subst 14257 13809 2653 13814 14271
refl 14253
law 14273
subst 14256 14252 2653 14272 14274
spec 3121 2666 3122
subst 14251 14253 2664 14275 14276
refl 14248
law 14278
subst 14250 14243 2664 14277 14279
+ 1 14245
= 14246 14281
refl 14244
law 14283
subst 14282 3100 2797 3124 14284
subst 14247 14248 14208 14280 14285
* 2675 25
+ 3103 3119
= 14287 14288
spec 3176 5 3177
spec 14289 2666 14290
subst 14242 14244 14208 14286 14291
refl 14239
law 14293
subst 14241 14233 14208 14292 14294
+ 1 14236
= 14237 14296
refl 14234
law 14298
subst 14297 13953 13943 13958 14299
subst 14238 14239 14209 14295 14300
* 14059 1
+ 59 3119
= 14302 14303
spec 79 1424 13060
spec 14304 13646 14305
subst 14207 14234 14209 14301 14306
subst 14207 14209 14064 14232 14307
refl 14204
law 14309
subst 14206 14198 14064 14308 14310
+ 1 14201
= 14202 14312
= 14200 1
* 51 2666
+ 244 14315
* 51 2685
+ 6509 14317
= 14318 1
+ 5 14315
+ 17 14317
= 14321 25
spec 56 2666 1455
refl 14320
law 14324
subst 14322 14315 2666 14323 14325
+ 1 14317
= 14318 14327
spec 56 5 1455
refl 14316
law 14330
subst 14328 244 5 14329 14331
subst 14319 14320 13646 14326 14332
* 51 25
+ 6509 55
= 14334 14335
spec 4258 5 4259
spec 14336 2666 14337
subst 14314 14316 13646 14333 14338
refl 14199
law 14340
subst 14313 14197 13646 14339 14341
subst 14203 14204 14065 14311 14342
* 14060 1
+ 55 14302
= 14344 14345
spec 3399 14056 3400
spec 14346 13646 14347
subst 14062 14199 14065 14343 14348
subst 14062 14065 13987 14196 14349
* 14057 599
* 14060 13591
= 14352 14344
refl 14351
law 14354
subst 14353 599 13646 13965 14355
* 1 13591
= 13592 14357
= 804 1
+ 14056 51
+ 14059 51
= 14361 1
+ 51 1424
+ 1 14363
+ 5 243
= 14365 4155
spec 34 1 1455
spec 33 51 14367
spec 14366 1424 14368
+ 1424 51
+ 1 14370
+ 2675 51
+ 5 14372
= 14373 8
+ 1 2675
= 3081 14375
spec 15 1424 1455
spec 14376 51 14377
refl 14371
law 14379
subst 14374 14370 14363 14378 14380
+ 14059 1
+ 5 3081
= 14382 14383
spec 22 1424 12935
spec 14384 51 14385
subst 14362 14371 14364 14381 14386
subst 14362 14364 14057 14369 14387
s 14056
= 1 14361
+ 14056 0
s 14391
+ 14059 0
s 14393
= 14394 203
add0 14056
law 14396
refl 14392
law 14398
subst 14395 14391 14056 14397 14399
addS 14056 0
law 14401
subst 14362 14392 14389 14400 14402
refl 14360
law 14404
subst 14390 14360 14389 14403 14405
= 804 203
= 719 1
* 13127 5
= 14409 1
+ 244 2870
= 14411 1
+ 1 396
+ 5 2870
= 14414 8
refl 14413
law 14416
subst 14415 396 1424 3142 14417
+ 1 2870
= 14411 14419
refl 4268
law 14421
subst 14420 55 1 13526 14422
subst 14412 14413 14056 14418 14423
* 13127 1
+ 55 2942
= 14425 14426
spec 3399 122 3400
spec 14427 1 14428
subst 14410 4268 14056 14424 14429
= 719 64
refl 445
law 14432
subst 14431 259 3961 13936 14433
subst 14408 4267 14056 14430 14434
refl 598
law 14436
subst 14407 445 14056 14435 14437
subst 14359 14389 14360 14406 14438
subst 14359 14360 14057 14388 14439
refl 600
law 14441
subst 14358 598 14057 14440 14442
subst 14055 14351 14058 14356 14443
subst 14055 14058 13987 14350 14444
refl 601
law 14446
subst 14054 600 13987 14445 14447
subst 13594 13988 13600 14053 14448
subst 13594 13600 605 13983 14449
gen 14450
gen 14451
gen 14452
gen 14453
mp 610 13590 14454
intro 14455
imp 579 12361
all 14457
imp 14458 89
all 14459
imp 14460 89
imp 214 14461
all 14462
spec 14462 1 1455
spec 102 1 1455
mp 102 14464 14465
intro 14466
imp 444 12361
all 14468
imp 14469 89
all 14470
imp 14471 89
imp 535 14472
imp 14462 14473
all 14474
= 7 0
imp 14476 89
all 14477
imp 14478 89
imp 14479 588
all 14480
imp 14481 89
all 14482
imp 14483 89
imp 107 14484
ind 14462
* 6 122
s 14487
* 14488 1
* 460 0
s 14490
= 14489 14491
imp 14492 89
all 14493
imp 14494 89
imp 14479 14495
all 14496
spec 14482 0 1455
spec 191 1 1455
imp 107 196
imp 10913 14500
= 260 17
imp 14502 89
all 14503
imp 14504 89
imp 118 10942
imp 14505 14506
all 14507
spec 135 203 1455
spec 14508 0 14509
spec 14501 1 14510
mp 14479 14511 1455
mp 107 14512 7180
mp 190 14499 14513
intro 14514
dne 14515
intro 14516
gen 14517
mp 14497 14498 14518
intro 14519
intro 14520
mp 14485 14486 14521
spec 11567 5 11568
mp 112 14523 11570
mp 535 14524 1455
mp 214 1455 14525
= 7 712
imp 14527 89
all 14528
imp 14529 89
* 11044 17
s 14531
= 12371 14532
imp 14533 89
all 14534
imp 14535 89
imp 14530 14536
all 14537
imp 14538 89
all 14539
imp 14540 89
* 540 5
= 14542 12580
imp 14543 89
all 14544
imp 14545 89
imp 14546 89
all 14547
= 123 122
imp 14549 89
all 14550
imp 14551 89
* 666 5
= 14553 12591
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 12354 14560
imp 12519 14561
imp 11042 14562
imp 11035 14563
imp 10591 11092
imp 387 14565
all 14566
* 823 5
s 12616
= 14568 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
imp 535 14576
imp 11173 14577
imp 14567 14578
imp 11088 14579
all 14580
= 243 272
imp 14582 89
all 14583
imp 14584 89
= 59 300
imp 14586 89
all 14587
imp 14588 89
imp 520 14589
imp 387 14590
all 14591
* 855 5
* 5545 1
s 14594
= 14593 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 535 14602
imp 531 14603
imp 14592 14604
imp 14585 14605
all 14606
all 14607
spec 556 122 1455
spec 14608 17 14609
spec 14581 17 14610
spec 14564 5 14611
mp 516 14612 1455
mp 527 14613 1455
spec 102 17 1455
mp 14552 14614 14615
mp 876 14616 1455
= 7 714
imp 14618 89
all 14619
imp 14620 89
* 12702 17
s 14622
= 12732 14623
imp 14624 89
all 14625
imp 14626 89
imp 14621 14627
all 14628
imp 14629 89
all 14630
imp 14631 89
= 7 943
imp 14633 89
all 14634
imp 14635 89
* 11317 1
* 11348 17
s 14638
= 14637 14639
imp 14640 89
all 14641
imp 14642 89
imp 14636 14643
all 14644
imp 14645 89
all 14646
imp 14647 89
* 137 14623
+ 14649 17
* 12702 14650
s 14651
= 12732 14652
imp 14653 89
all 14654
imp 14655 89
imp 14621 14656
all 14657
* 17 12580
+ 14659 1
spec 14646 14660 1455
* 855 1
= 14662 5
imp 14663 89
all 14664
imp 14665 89
s 12809
* 12420 14667
* 122 14667
+ 14669 5
* 11044 14670
s 14671
= 1 14652
* 12702 1
s 14674
* 137 14675
+ 14676 1
* 12702 14677
s 14678
* 12704 14675
= 14679 14680
* 11348 1
s 14682
* 5 14683
+ 14684 1
* 11348 14685
s 14686
* 11348 5
s 14688
* 14689 14683
= 14687 14690
all 14691
spec 567 11044 1455
spec 14692 122 14693
spec 14681 5 14694
refl 14672
law 14696
subst 14673 14672 14668 14695 14697
imp 2471 89
* 12704 14623
= 12732 14700
imp 14701 89
all 14702
imp 14703 89
* 11348 288
s 14705
= 14662 14706
imp 14707 89
all 14708
imp 14709 89
* 14706 5
= 14662 14711
imp 14712 89
all 14713
imp 14714 89
imp 14710 14715
= 12661 17
imp 14717 89
all 14718
imp 14719 89
= 12661 69
imp 14721 89
all 14722
imp 14723 89
imp 14720 14724
all 14725
* 203 265
s 14727
spec 407 14728 1455
spec 14726 12420 14729
spec 14716 14667 14730
= 7 288
imp 14732 89
all 14733
imp 14734 89
= 14637 14706
imp 14736 89
all 14737
imp 14738 89
imp 12731 14739
spec 14740 1 1455
spec 219 137 12312
spec 410 1 1455
spec 409 137 14743
mp 14621 14744 1455
mp 10432 14742 14745
mp 14699 14746 1455
mp 14735 14741 14747
mp 12736 14731 14748
mp 14704 1455 14749
intro 14750
* 11348 122
s 14752
* 14706 14753
= 14637 14754
imp 14755 89
all 14756
imp 14757 89
subst 1882 1 137 1455 1890
* 943 300
s 14760
* 14761 1
= 14762 5
imp 14763 89
all 14764
imp 14765 89
* 14667 12420
= 1 14700
* 12704 1
* 1 12704
= 14769 14770
spec 66 12420 1455
spec 14771 14667 14772
refl 14668
law 14774
subst 14768 14668 14767 14773 14775
* 10288 1
= 14777 14623
imp 14778 89
all 14779
imp 14780 89
= 14762 14753
imp 14782 89
all 14783
imp 14784 89
* 14753 5
= 14762 14786
imp 14787 89
all 14788
imp 14789 89
imp 14785 14790
* 945 298
s 14792
* 14793 1
= 14794 17
imp 14795 89
all 14796
imp 14797 89
= 14794 69
imp 14799 89
all 14800
imp 14801 89
imp 14798 14802
all 14803
spec 407 10259 1455
spec 14804 14667 14805
spec 14791 12420 14806
* 10259 17
= 14808 14667
spec 14779 17 1455
mp 14809 14810 1455
intro 14811
mp 14781 14807 14812
subst 14766 14767 14668 14776 14813
subst 14758 137 1 14759 14814
mp 14704 1455 14815
intro 14816
mp 14699 14751 14817
intro 14818
dne 14819
subst 14666 14668 14672 14698 14820
intro 14821
gen 14822
mp 14658 14661 14823
intro 14824
mp 14648 1455 14825
intro 14826
gen 14827
mp 14545 1455 14828
intro 14829
dne 14830
mp 14632 1455 14831
intro 14832
gen 14833
mp 14548 14617 14834
intro 14835
dne 14836
mp 14541 1455 14837
intro 14838
gen 14839
mp 14460 14526 14840
intro 14841
dne 14842
intro 14843
intro 14844
gen 14845
mp 14475 14522 14846
mp 14463 14467 14847
intro 14848
intro 14849
gen 14850
gen 14851
mp 597 14456 14852
intro 14853
s 158
* 17 14855
+ 14856 5
* 122 14857
s 14858
= 14859 1
* 5 1460
* 1 14861
+ 2861 2669
+ 14862 14863
+ 51 14864
s 505
* 14866 14855
= 1 14867
= 14867 1
+ 51 2669
+ 51 2861
* 14870 14871
+ 51 2666
+ 51 1421
* 14873 14874
= 14875 1
+ 14862 2669
+ 14871 14877
* 5 2653
+ 14879 2666
+ 14874 14880
= 14881 1
+ 2861 14877
+ 51 14883
+ 1421 14880
+ 51 14885
= 14886 243
+ 14879 1
+ 1421 14888
+ 14879 4550
= 14889 14890
+ 2632 8
+ 5 4625
= 14892 14893
all 14894
spec 34 2861 1455
spec 14895 14862 14896
spec 14891 2669 14897
refl 14884
law 14899
subst 14887 14883 14864 14898 14900
+ 14874 1
+ 51 4550
= 14902 14903
spec 4157 2861 4158
spec 14904 14877 14905
subst 14882 14884 14865 14901 14906
* 51 14871
* 2669 14871
+ 14908 14909
* 51 14874
* 2666 14874
+ 14911 14912
= 14913 1
+ 14871 14909
+ 14874 14912
= 14916 14902
= 14912 1
+ 2669 14862
+ 2666 1
+ 1 2666
= 14920 14921
spec 15 2669 1455
spec 14922 14862 14923
* 2669 2861
+ 13871 14925
* 2666 51
* 2666 1421
+ 14927 14928
= 14929 1
+ 2669 14925
+ 2666 14928
= 14932 14920
= 14928 1
* 5 3543
* 17 3593
= 14936 1
* 64 1460
spec 3060 1460 3061
* 59 1460
* 69 1418
= 14941 2795
refl 14940
law 14943
subst 14942 59 64 3068 14944
= 1 14941
spec 84 1460 3073
subst 14946 14940 14935 14947 14944
subst 14937 14940 14938 14945 14948
subst 14937 14938 14862 14939 14949
* 5 3866
* 17 3868
= 14952 70
refl 14951
law 14954
subst 14953 3866 3543 3884 14955
spec 2851 2861 2857
subst 14934 14951 14935 14956 14957
subst 14934 14935 14862 14950 14958
refl 14931
law 14960
subst 14933 14925 14862 14959 14961
+ 1 14928
= 14929 14963
spec 53 2669 1455
refl 14926
law 14966
subst 14964 13871 2669 14965 14967
subst 14930 14931 14919 14962 14968
* 2666 243
+ 14927 2849
= 14970 14971
* 2685 8
+ 3431 3456
= 14973 14974
all 14975
spec 74 2669 1455
spec 14976 51 14977
spec 14972 2861 14978
subst 14918 14926 14919 14969 14979
subst 14918 14919 14877 14924 14980
refl 14915
law 14982
subst 14917 14909 14877 14981 14983
+ 1 14912
= 14913 14985
= 14911 1
* 51 2861
+ 1880 14988
* 51 1421
+ 1880 14990
= 14991 1
+ 51 14988
+ 51 14990
= 14994 243
spec 56 2861 1455
refl 14993
law 14997
subst 14995 14988 2861 14996 14998
+ 1 14990
= 14991 15000
refl 14989
law 15002
subst 15001 1880 51 1919 15003
subst 14992 14993 14871 14999 15004
spec 4254 2861 4260
subst 14987 14989 14871 15005 15006
refl 14910
law 15008
subst 14986 14908 14871 15007 15009
subst 14914 14915 14878 14984 15010
* 14873 1
+ 55 2849
= 15012 15013
spec 3399 2669 3400
spec 15014 14871 15015
subst 14876 14910 14878 15011 15016
subst 14876 14878 14865 14907 15017
* 14870 558
* 14873 14855
= 15020 15012
= 14855 1
+ 2861 51
+ 1 1421
= 4550 15024
spec 15 2861 1455
spec 15025 51 15026
s 2861
+ 1421 51
= 1 15029
= 15029 1
+ 2861 0
s 15032
+ 1421 0
s 15034
= 15035 203
add0 2861
law 15037
refl 15033
law 15039
subst 15036 15032 2861 15038 15040
addS 2861 0
law 15042
subst 15031 15033 15028 15041 15043
refl 15023
law 15045
subst 15030 15023 15028 15044 15046
= 14855 203
refl 558
law 15049
subst 15048 70 2861 2922 15050
subst 15022 15028 15023 15047 15051
subst 15022 15023 14871 15027 15052
refl 15019
law 15054
subst 15021 558 14871 15053 15055
* 1 14855
= 14867 15057
= 14866 1
+ 2669 51
spec 14922 51 14923
s 2669
+ 2666 51
= 1 15063
= 15063 1
+ 2669 0
s 15066
+ 2666 0
s 15068
= 15069 203
add0 2669
law 15071
refl 15067
law 15073
subst 15070 15066 2669 15072 15074
addS 2669 0
law 15076
subst 15065 15067 15062 15075 15077
refl 15060
law 15079
subst 15064 15060 15062 15078 15080
= 14866 203
refl 563
law 15083
subst 15082 69 2669 2844 15084
subst 15059 15062 15060 15081 15085
subst 15059 15060 14870 15061 15086
refl 564
law 15088
subst 15058 563 14870 15087 15089
subst 14869 15019 14872 15056 15090
subst 14869 14872 14865 15018 15091
subst 14868 564 14865 15092 15089
+ 14864 51
+ 1421 2666
+ 14879 15095
+ 15096 51
= 15097 1
+ 51 14863
+ 14862 15099
+ 14879 243
+ 51 14888
= 15101 15102
* 17 2659
+ 15104 8
+ 15104 1
+ 5 15106
= 15105 15107
all 15108
spec 34 14862 1455
spec 15109 51 15110
spec 15103 14863 15111
+ 14863 51
+ 14862 15113
+ 15095 51
+ 14879 15115
= 15116 14888
= 15115 1
+ 2861 14870
+ 1421 243
= 15120 14903
spec 14895 51 14896
spec 15121 2669 15122
+ 2861 15060
+ 1421 15063
= 15125 4550
refl 15124
law 15127
subst 15126 15060 14870 15061 15128
+ 15095 1
+ 1421 14920
= 15130 15131
+ 4610 1
= 15133 14892
all 15134
spec 23 2861 1455
spec 15135 2669 15136
spec 15132 51 15137
subst 15118 15124 15119 15129 15138
subst 15118 15119 15099 15123 15139
refl 15114
law 15141
subst 15117 15113 15099 15140 15142
+ 15096 1
+ 14879 15130
= 15144 15145
+ 15104 5
+ 15147 1
= 15148 15105
all 15149
spec 23 14862 1455
spec 15150 14863 15151
spec 15146 51 15152
subst 15098 15114 15100 15143 15153
subst 15098 15100 14865 15112 15154
s 14864
= 1 15097
+ 14864 0
s 15158
+ 15096 0
s 15160
= 15161 203
add0 14864
law 15163
refl 15159
law 15165
subst 15162 15158 14864 15164 15166
addS 14864 0
law 15168
subst 15098 15159 15156 15167 15169
refl 15094
law 15171
subst 15157 15094 15156 15170 15172
= 14859 203
= 14858 1
* 1 2669
+ 15176 5
+ 1 15177
* 17 15178
+ 2667 17
+ 5 15180
* 122 15181
= 15182 1
* 17 15177
+ 70 15184
* 122 15180
+ 158 15186
= 15187 1
+ 2861 15184
+ 1421 15186
= 15190 4550
= 15186 1
* 17 15176
+ 15193 69
* 122 2667
+ 15195 505
= 15196 1
+ 14862 69
+ 14879 505
= 15199 14888
refl 15198
law 15201
subst 15200 69 2669 2844 15202
+ 1 505
= 15196 15204
= 15195 1
* 17 2669
* 1 15207
* 5 14252
= 15209 59
= 14252 1
* 2669 17
spec 2851 17 2857
* 69 17
= 14258 1424
refl 15214
law 15216
subst 15215 69 2669 2844 15217
= 1 14258
spec 2869 17 2876
subst 15219 15214 15207 15220 15217
subst 15211 15214 15212 15218 15221
subst 15211 15212 14861 15213 15222
refl 15208
law 15224
subst 15210 15207 14861 15223 15225
* 2861 2669
spec 2914 2669 2916
* 70 2669
* 158 2666
= 15230 3411
refl 15229
law 15232
subst 15231 70 2861 2922 15233
= 1 15230
spec 2854 2669 2927
subst 15235 15229 15193 15236 15233
subst 15206 15229 15227 15234 15237
subst 15206 15227 15208 15228 15238
subst 15206 15208 14862 15226 15239
refl 15194
law 15241
subst 15205 15193 14862 15240 15242
subst 15197 15198 14877 15203 15243
+ 2667 1
* 122 15245
+ 15195 396
= 15246 15247
spec 2945 15176 2946
spec 15248 5 15249
subst 15192 15194 14877 15244 15250
refl 15189
law 15252
subst 15191 15184 14877 15251 15253
+ 1 15186
= 15187 15255
refl 15185
law 15257
subst 15256 70 2861 2922 15258
subst 15188 15189 14883 15254 15259
spec 2945 1 2946
spec 3087 15177 15261
subst 15183 15185 14883 15260 15262
subst 15183 14883 14864 14898 15263
= 14858 396
= 14857 1
+ 15177 1
+ 15180 5
= 15268 1
+ 15176 13
+ 2667 8
+ 5 15245
= 15271 15272
+ 2686 8
+ 2686 1
+ 5 15275
= 15274 15276
all 15277
spec 34 15176 1455
spec 15278 1 15279
spec 15273 5 15280
+ 15176 8
+ 2667 18
= 15283 15245
refl 15282
law 15285
subst 15284 8 13 13186 15286
+ 15180 1
+ 2667 25
= 15288 15289
+ 2686 5
+ 15291 1
= 15292 15274
all 15293
spec 23 15176 1455
spec 15294 5 15295
spec 15290 1 15296
subst 15269 15282 15270 15287 15297
subst 15269 15270 15178 15281 15298
= 14857 13
= 14856 1
* 5 14871
* 17 14874
= 15303 1
+ 5 15176
spec 3201 15176 3202
* 5 2861
+ 12986 15307
+ 3964 2888
= 15309 1
+ 5 15307
+ 17 2888
= 15312 25
= 2888 1
* 64 17
spec 3060 17 3061
* 59 17
= 2896 1424
refl 15317
law 15319
subst 15318 59 64 3068 15320
= 1 2896
spec 84 17 3073
subst 15322 15317 15307 15323 15320
subst 15314 15317 15315 15321 15324
subst 15314 15315 15176 15316 15325
refl 15311
law 15327
subst 15313 15307 15176 15326 15328
+ 1 2888
= 15309 15330
refl 15308
law 15332
subst 15331 12986 5 13006 15333
subst 15310 15311 15305 15329 15334
spec 13013 2861 13014
subst 15304 15308 15305 15335 15336
subst 15304 15305 15177 15306 15337
= 14856 70
refl 559
law 15340
subst 15339 558 14871 15053 15341
subst 15301 15302 15177 15338 15342
refl 560
law 15344
subst 15300 559 15177 15343 15345
subst 15266 15267 15178 15299 15346
refl 561
law 15348
subst 15265 560 15178 15347 15349
subst 15175 15179 14864 15264 15350
refl 562
law 15352
subst 15174 561 14864 15351 15353
subst 14860 15156 15094 15173 15354
subst 14860 15094 14865 15155 15355
subst 14860 14865 564 15093 15356
gen 15357
gen 15358
gen 15359
mp 568 14854 15360
intro 15361
* 267 5
* 10259 1
s 15364
= 15363 15365
imp 15366 89
all 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
= 58 288
imp 15373 89
all 15374
spec 11041 203 1455
spec 378 1 1455
mp 378 15376 15377
= 123 137
imp 15379 89
all 15380
imp 15381 89
imp 774 196
imp 10875 15383
spec 14508 17 14509
spec 15384 122 15385
+ 203 5
= 15387 17
spec 577 5 1455
+ 6 17
= 15390 1
+ 51 13
+ 178 5
= 1 15393
= 15393 1
+ 3663 5
= 15396 1
+ 51 18
= 15398 243
refl 4155
law 15400
subst 15399 8 13 13186 15401
+ 3663 1
+ 51 25
= 15403 15404
spec 4157 5 4158
spec 15405 1 15406
subst 15397 4155 15392 15402 15407
= 15393 13
= 178 1
+ 5 51
spec 3201 51 3202
= 1 1419
= 1419 1
+ 5 0
s 15415
+ 17 0
s 15417
= 15418 203
add0 5
law 15420
refl 15416
law 15422
subst 15419 15415 5 15421 15423
addS 5 0
law 15425
subst 15414 15416 6 15424 15426
refl 15411
law 15428
subst 15413 15411 6 15427 15429
subst 15410 15411 3395 15412 15430
refl 7
law 15432
subst 15409 6 3395 15431 15433
subst 15395 4154 15392 15408 15434
subst 15394 7 15392 15435 15433
+ 243 5
spec 4157 1 4158
spec 4156 5 15438
= 15390 42
= 6 1
spec 15 1 1455
spec 14 51 15442
= 1 15411
= 15411 1
+ 1 0
s 15446
= 15416 203
add0 1
law 15449
refl 15447
law 15451
subst 15448 15446 1 15450 15452
addS 1 0
law 15454
subst 15445 15447 203 15453 15455
refl 1436
law 15457
subst 15444 1436 203 15456 15458
subst 15441 1436 243 15443 15459
refl 15387
law 15461
subst 15440 203 243 15460 15462
subst 15391 15437 15392 15439 15463
subst 15391 15392 7 15436 15464
subst 15391 7 17 1455 15465
mp 15388 15389 15466
intro 15467
mp 579 15386 15468
mp 15382 15469 1455
mp 12354 15378 15470
* 5656 5
s 14777
= 15472 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
all 15478
imp 15479 89
* 267 1
* 266 266
* 266 15482
s 15483
= 15481 15484
imp 15485 89
all 15486
= 243 266
imp 15488 89
all 15489
imp 15490 89
spec 503 536 1455
= 243 719
imp 15493 89
all 15494
imp 15495 89
imp 387 15496
imp 12527 15497
spec 394 178 1455
spec 15498 288 15499
mp 12523 15500 12558
mp 11088 15501 1455
mp 15491 15492 15502
* 5734 5
s 14762
= 15504 15505
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
* 712 17
* 712 5655
* 15513 15514
+ 15515 5
* 5656 15516
= 15517 15473
imp 15518 89
all 15519
imp 15520 89
* 259 5
* 259 266
* 15522 15523
+ 15524 1
spec 15510 15525 1455
* 267 15525
* 10259 15524
s 15528
= 15527 15529
spec 15519 15524 1455
= 15517 1
* 267 15524
+ 15533 15481
* 5656 15515
+ 15535 15472
= 15536 1
+ 15533 15484
* 5655 5655
* 5655 15539
s 15540
+ 15535 15541
= 15542 1
* 665 15524
s 15544
+ 15533 15545
* 8652 15515
s 15547
+ 15535 15548
= 15549 1
+ 267 665
* 15551 15524
s 15552
+ 5656 8652
* 15554 15515
s 15555
* 1 15515
s 15557
= 15556 15558
= 1 10288
= 10288 1
+ 259 178
* 15562 265
s 15563
+ 712 259
* 15565 272
s 15566
= 15567 1
+ 266 665
s 15569
= 1 15554
+ 5656 1
+ 5655 1
s 15573
= 15572 15574
spec 11 266 1455
spec 15575 665 15576
refl 15551
law 15578
subst 15571 15551 15570 15577 15579
= 15567 203
* 15565 1
+ 722 445
= 15582 15583
+ 714 5
* 15585 1
+ 11785 59
= 15586 15587
all 15588
spec 80 259 1455
spec 15589 178 15590
spec 15584 265 15591
refl 15564
law 15593
subst 15581 15563 15569 15592 15594
subst 15568 15570 15551 15580 15595
s 2057
= 10288 15597
+ 259 17
s 15599
= 1 15565
addS 259 17
law 15602
refl 15562
law 15604
subst 15601 15562 15600 15603 15605
= 714 203
+ 712 122
= 1 15608
refl 15599
law 15610
subst 15609 15599 137 1455 15611
refl 712
law 15613
subst 15607 137 15599 15612 15614
subst 13149 15600 15562 15606 15615
refl 10259
law 15617
subst 15598 712 15562 15616 15618
subst 15561 15564 15551 15596 15619
subst 15560 10259 15551 15620 15618
refl 15553
law 15622
subst 15559 15551 10259 15621 15623
+ 15533 15544
s 15625
+ 15535 15547
s 15627
= 15628 203
= 1 15555
* 15554 1
* 5656 1
* 8652 1
+ 15632 15633
= 15631 15634
+ 5734 5
* 15636 1
* 5734 1
+ 15638 59
= 15637 15639
all 15640
spec 80 267 1455
spec 15641 665 15642
spec 15635 15524 15643
refl 15552
law 15645
subst 15630 15552 15625 15644 15646
refl 15626
law 15648
subst 15629 15625 15552 15647 15649
addS 15533 15544
law 15651
subst 15550 15626 15553 15650 15652
subst 15550 15553 15529 15624 15653
+ 15535 203
= 15542 15655
= 1 15547
= 15547 1
* 178 15522
* 265 15523
* 15659 15660
* 272 15514
* 1 15662
= 15663 15540
* 259 15513
= 1 15665
= 15665 1
* 178 5
* 259 15668
* 259 17
* 712 15670
= 15671 722
refl 15669
law 15673
subst 15672 15668 265 1455 15674
+ 2667 1421
+ 2669 15676
+ 5 15677
= 1 15671
= 15671 1
+ 5 2669
* 3961 15681
* 13127 13595
= 15683 1
+ 15681 15676
+ 13595 1
+ 17 14920
= 15686 15687
spec 12893 2669 12894
spec 15688 15676 15689
* 51 15681
* 122 15681
+ 15691 15692
* 51 13595
* 137 13595
+ 15694 15695
= 15696 1
+ 15681 15692
+ 13595 15695
= 15699 15686
= 15695 1
+ 1421 2667
spec 4627 2667 4628
* 122 2669
+ 158 15704
* 137 2666
+ 156 15706
= 15707 1
+ 1421 15704
+ 2632 15706
= 15710 4625
= 15706 1
* 5 505
* 17 2644
= 15714 70
refl 15713
law 15716
subst 15715 505 2666 3488 15717
* 1421 17
spec 4402 17 4403
* 158 17
* 156 122
= 15722 1424
refl 15721
law 15724
subst 15723 158 1421 3115 15725
= 1 15722
spec 4413 17 4414
subst 15727 15721 15704 15728 15725
subst 15712 15721 15719 15726 15729
subst 15712 15719 15713 15720 15730
subst 15712 15713 2667 15718 15731
refl 15709
law 15733
subst 15711 15704 2667 15732 15734
+ 1 15706
= 15707 15736
refl 15705
law 15738
subst 15737 158 1421 3115 15739
subst 15708 15709 15702 15735 15740
* 137 25
+ 156 2942
= 15742 15743
* 288 8
+ 3147 1394
= 15745 15746
all 15747
spec 74 122 1455
spec 15748 5 15749
spec 15744 2669 15750
subst 15701 15705 15702 15741 15751
subst 15701 15702 15676 15703 15752
refl 15698
law 15754
subst 15700 15692 15676 15753 15755
+ 1 15695
= 15696 15757
= 15694 1
* 51 2669
+ 244 15760
+ 6509 14315
= 15762 1
+ 5 15760
+ 17 14315
= 15765 25
spec 56 2669 1455
refl 15764
law 15768
subst 15766 15760 2669 15767 15769
+ 1 14315
= 15762 15771
refl 15761
law 15773
subst 15772 244 5 14329 15774
subst 15763 15764 15681 15770 15775
spec 14336 2669 14337
subst 15759 15761 15681 15776 15777
refl 15693
law 15779
subst 15758 15691 15681 15778 15780
subst 15697 15698 15685 15756 15781
spec 14427 15681 14428
subst 15684 15693 15685 15782 15783
subst 15684 15685 15678 15690 15784
* 3961 15668
* 13127 15670
= 15787 14425
= 15670 1
* 3663 5
* 3961 17
= 15791 1
+ 244 69
+ 6509 505
= 15794 1
+ 5 69
+ 17 505
= 15797 25
refl 15796
law 15799
subst 15798 69 2669 2844 15800
= 15794 15204
refl 15793
law 15803
subst 15802 244 5 14329 15804
subst 15795 15796 15681 15801 15805
spec 4269 5 4270
subst 15792 15793 15681 15806 15807
= 15670 2861
= 259 1
= 1 1650
= 1650 1
= 13923 203
add0 17
law 15814
refl 15418
law 15816
subst 15813 15417 17 15815 15817
addS 17 0
law 15819
subst 15812 15418 178 15818 15820
refl 1419
law 15822
subst 15811 1419 178 15821 15823
subst 15810 1419 3663 3672 15824
refl 15668
law 15826
subst 15809 178 3663 15825 15827
subst 15789 15790 15681 15808 15828
refl 15786
law 15830
subst 15788 15668 15681 15829 15831
* 1 15670
= 15671 15833
subst 15834 259 3961 13936 15674
subst 15680 15786 15682 15832 15835
subst 15680 15682 15678 15785 15836
subst 15679 15669 15678 15837 15674
+ 5 1421
* 3663 15839
+ 17 2632
* 3961 15841
= 15842 1
+ 2669 2667
+ 15839 15844
+ 2666 2686
+ 15841 15846
= 15847 1
+ 1421 15844
+ 5 15849
+ 2632 15846
+ 17 15851
= 15852 25
= 15851 1
+ 2669 15702
+ 2632 2686
+ 2666 15856
= 15857 14920
refl 15855
law 15859
subst 15858 15702 15676 15703 15860
+ 2632 14920
+ 2666 4625
= 15862 15863
+ 4554 8
+ 4554 1
+ 5 15866
= 15865 15867
all 15868
spec 34 1421 1455
spec 15869 2669 15870
spec 15864 2667 15871
subst 15854 15855 15677 15861 15872
refl 15850
law 15874
subst 15853 15849 15677 15873 15875
+ 15841 1
+ 17 4625
= 15877 15878
spec 12893 1421 12894
spec 15879 15844 15880
subst 15848 15850 15678 15876 15881
* 51 15839
* 17 15839
+ 15883 15884
* 51 15841
* 122 15841
+ 15886 15887
= 15888 1
+ 15839 15884
+ 15841 15887
= 15891 15877
= 15887 1
+ 69 2888
+ 505 2890
= 15895 1
+ 2669 2888
+ 2666 2890
= 15898 14920
refl 15897
law 15900
subst 15899 2888 2667 2907 15901
+ 1 2890
= 15895 15903
refl 15894
law 15905
subst 15904 69 2669 2844 15906
subst 15896 15897 15844 15902 15907
* 122 25
+ 505 396
= 15909 15910
spec 2945 5 2946
spec 15911 1421 15912
subst 15893 15894 15844 15908 15913
refl 15890
law 15915
subst 15892 15884 15844 15914 15916
+ 1 15887
= 15888 15918
= 15886 1
+ 244 14990
* 51 2632
+ 6509 15922
= 15923 1
+ 5 14990
+ 17 15922
= 15926 25
spec 56 1421 1455
refl 15925
law 15929
subst 15927 14990 1421 15928 15930
+ 1 15922
= 15923 15932
refl 15921
law 15934
subst 15933 244 5 14329 15935
subst 15924 15925 15839 15931 15936
spec 14336 1421 14337
subst 15920 15921 15839 15937 15938
refl 15885
law 15940
subst 15919 15883 15839 15939 15941
subst 15889 15890 15845 15917 15942
spec 4269 15839 4270
subst 15843 15885 15845 15943 15944
subst 15843 15845 15678 15882 15945
* 3663 15522
* 3961 15513
= 15948 4267
= 15513 1
* 3961 5
* 13127 17
= 15952 1
+ 244 158
+ 6509 156
= 15955 1
+ 5 158
+ 17 156
= 15958 25
refl 15957
law 15960
subst 15959 158 1421 3115 15961
+ 1 156
= 15955 15963
refl 15954
law 15965
subst 15964 244 5 14329 15966
subst 15956 15957 15839 15962 15967
spec 14427 5 14428
subst 15953 15954 15839 15968 15969
= 15513 2861
refl 15522
law 15972
subst 15971 259 3961 13936 15973
subst 15950 15951 15839 15970 15974
refl 15947
law 15976
subst 15949 15522 15839 15975 15977
* 1 15513
= 15665 15979
refl 15659
law 15981
subst 15980 178 3663 15825 15982
subst 15667 15947 15840 15978 15983
subst 15667 15840 15678 15946 15984
subst 15667 15678 15669 15838 15985
subst 15667 15669 266 15675 15986
subst 15666 15659 266 15987 15982
* 5655 1
= 15989 15540
= 1 15662
= 15662 1
* 265 259
* 15993 266
* 272 712
* 15995 5655
* 1 5655
= 15996 15997
= 2220 2057
spec 66 265 1455
spec 15999 259 16000
refl 15994
law 16002
subst 15998 15993 266 16001 16003
= 1 15996
* 15995 1
* 272 722
= 16006 16007
* 301 1
* 300 59
= 16009 16010
all 16011
spec 86 265 1455
spec 16012 259 16013
spec 16008 266 16014
subst 16005 15994 15660 16015 16003
subst 15992 15994 15482 16004 16016
refl 15660
law 16018
subst 15991 15660 15482 16017 16019
refl 15483
law 16021
subst 15990 15482 15660 16020 16022
subst 15664 266 15659 15988 16023
* 15513 1
* 8652 16025
* 15665 2220
= 16026 16027
* 10218 59
* 719 2327
= 16029 16030
all 16031
* 11782 59
* 10392 70
= 16033 16034
all 16035
all 16036
spec 511 178 1455
spec 16037 265 16038
spec 16032 15522 16039
spec 16028 15523 16040
subst 15658 15661 15483 16024 16041
refl 15544
law 16043
subst 15657 15544 15483 16042 16044
refl 15538
law 16046
subst 15656 15483 15544 16045 16047
subst 15543 15546 15529 15654 16048
+ 15535 1
= 15536 16050
refl 15534
law 16052
subst 16051 15481 15484 1455 16053
subst 15537 15538 15529 16049 16054
+ 15515 1
* 5656 16056
+ 15535 15632
= 16057 16058
* 5734 8
+ 15504 15638
= 16060 16061
all 16062
spec 74 267 1455
spec 16063 15524 16064
spec 16059 1 16065
subst 15532 15534 15529 16055 16066
mp 15530 15531 16067
intro 16068
mp 15521 15526 16069
intro 16070
mp 15512 1455 16071
intro 16072
gen 16073
mp 15487 15503 16074
intro 16075
dne 16076
mp 15480 1455 16077
intro 16078
gen 16079
mp 15375 15471 16080
intro 16081
dne 16082
mp 15372 1455 16083
intro 16084
gen 16085
mp 534 1455 16086
intro 16087
dne 16088
intro 16089
intro 16090
intro 16091
intro 16092
gen 16093
gen 16094
gen 16095
gen 16096
mp 557 15362 16097
intro 16098
* 2644 69
= 16100 1
* 122 83
* 122 69
* 137 16103
= 16104 1
* 122 3059
* 156 158
= 1 16107
spec 4413 70 4414
refl 507
law 16110
subst 16108 507 16106 16109 16111
= 16104 2942
= 16103 1
= 1 3478
= 3478 1
= 3478 70
refl 3059
law 16118
subst 16117 70 2861 2922 16119
subst 16116 15307 15176 15326 16120
subst 16115 3059 15176 16121 16119
* 17 64
= 15704 1
* 1 69
= 15713 59
refl 16125
law 16127
subst 16126 69 2669 2844 16128
* 2861 5
spec 2914 5 2916
* 70 5
= 15721 2861
refl 16132
law 16134
subst 16133 70 2861 2922 16135
= 1 15721
spec 2854 5 2927
subst 16137 16132 16123 16138 16135
subst 16124 16132 16130 16136 16139
subst 16124 16130 16125 16131 16140
subst 16124 16125 15176 16129 16141
= 16103 396
refl 83
law 16144
subst 16143 59 64 3068 16145
subst 16114 16123 15176 16142 16146
subst 16114 15176 3059 16122 16147
refl 16102
law 16149
subst 16113 83 3059 16148 16150
subst 16105 16106 507 16112 16151
spec 14267 59 14268
subst 16101 16102 507 16152 16153
gen 16154
gen 16155
gen 16156
gen 16157
mp 512 16099 16158
intro 16159
spec 494 1 1455
mp 387 16161 1455
* 178 1
* 17 1460
s 16164
= 16163 16165
imp 16166 89
all 16167
imp 16168 89
s 59
* 6 16170
= 16171 498
spec 16167 16170 1455
s 64
* 203 16174
* 1 1133
s 16176
= 16175 16177
subst 1750 5 203 1455 1878
* 6 5
s 16180
* 9509 16181
= 16182 1
+ 1133 16176
+ 1133 16184
+ 1133 16185
+ 1 16186
+ 1 16187
+ 1 16188
+ 51 16189
+ 51 16190
* 203 203
* 203 16192
s 16193
* 6 6
* 6 16195
s 16196
= 1 16197
= 16197 1
+ 16190 51
+ 496 497
+ 496 16201
+ 496 16202
+ 5 16203
+ 5 16204
+ 5 16205
+ 51 16206
+ 16207 51
= 16208 1
+ 16189 51
+ 51 16210
+ 16206 51
+ 51 16212
= 16213 243
= 16212 1
+ 51 16188
+ 1 16216
spec 14366 16188 14368
+ 16188 51
+ 1 16219
+ 16205 51
+ 5 16221
= 16222 8
= 16221 1
+ 51 16187
+ 1 16225
spec 14366 16187 14368
+ 16187 51
+ 1 16228
+ 16204 51
+ 5 16230
= 16231 8
= 16230 1
+ 51 16186
+ 1 16234
spec 14366 16186 14368
+ 16186 51
+ 1 16237
+ 16203 51
+ 5 16239
= 16240 8
= 16239 1
+ 51 16185
+ 1133 16243
+ 496 243
+ 496 1
+ 51 16246
= 16245 16247
+ 1460 8
+ 1460 1
+ 5 16250
= 16249 16251
all 16252
spec 34 1133 1455
spec 16253 51 16254
spec 16248 16185 16255
+ 16185 51
+ 1133 16257
+ 16202 51
+ 496 16259
= 16260 16246
= 16259 1
+ 51 16184
+ 1133 16263
spec 16248 16184 16255
+ 16184 51
+ 1133 16266
+ 16201 51
+ 496 16268
= 16269 16246
= 16268 1
+ 51 16176
+ 1133 16272
spec 16248 16176 16255
+ 16176 51
+ 1133 16275
+ 497 51
+ 496 16277
= 16278 16246
+ 497 1
+ 1 497
= 16280 16281
spec 15 16176 1455
spec 16282 51 16283
refl 16276
law 16285
subst 16279 16275 16272 16284 16286
+ 16201 1
+ 496 16280
= 16288 16289
+ 1460 5
+ 16291 1
= 16292 16249
all 16293
spec 23 1133 1455
spec 16294 16176 16295
spec 16290 51 16296
subst 16271 16276 16273 16287 16297
subst 16271 16273 16263 16274 16298
refl 16267
law 16300
subst 16270 16266 16263 16299 16301
+ 16202 1
+ 496 16288
= 16303 16304
spec 16294 16184 16295
spec 16305 51 16306
subst 16262 16267 16264 16302 16307
subst 16262 16264 16243 16265 16308
refl 16258
law 16310
subst 16261 16257 16243 16309 16311
+ 16203 1
+ 496 16303
= 16313 16314
spec 16294 16185 16295
spec 16315 51 16316
subst 16242 16258 16244 16312 16317
subst 16242 16244 16234 16256 16318
refl 16238
law 16320
subst 16241 16237 16234 16319 16321
+ 16204 1
+ 5 16313
= 16323 16324
spec 22 16186 12935
spec 16325 51 16326
subst 16233 16238 16235 16322 16327
subst 16233 16235 16225 16236 16328
refl 16229
law 16330
subst 16232 16228 16225 16329 16331
+ 16205 1
+ 5 16323
= 16333 16334
spec 22 16187 12935
spec 16335 51 16336
subst 16224 16229 16226 16332 16337
subst 16224 16226 16216 16227 16338
refl 16220
law 16340
subst 16223 16219 16216 16339 16341
+ 16206 1
+ 5 16333
= 16343 16344
spec 22 16188 12935
spec 16345 51 16346
subst 16215 16220 16217 16342 16347
subst 16215 16217 16190 16218 16348
refl 16211
law 16350
subst 16214 16210 16190 16349 16351
+ 16207 1
+ 51 16343
= 16353 16354
spec 4157 16189 4158
spec 16355 51 16356
subst 16209 16211 16191 16352 16357
s 16190
= 1 16208
+ 16190 0
s 16361
+ 16207 0
s 16363
= 16364 203
add0 16190
law 16366
refl 16362
law 16368
subst 16365 16361 16190 16367 16369
addS 16190 0
law 16371
subst 16209 16362 16359 16370 16372
refl 16200
law 16374
subst 16360 16200 16359 16373 16375
= 16197 203
= 16196 1
+ 1 1133
+ 1 16379
+ 51 16380
* 243 16381
+ 5 496
+ 5 16383
+ 51 16384
* 3395 16385
= 16386 1
+ 1 16185
+ 16381 16388
+ 5 16202
+ 16385 16390
= 16391 1
+ 16380 16388
+ 51 16393
+ 16384 16390
+ 51 16395
= 16396 243
= 16395 1
+ 16379 16388
+ 1 16399
+ 16383 16390
+ 5 16401
= 16402 8
= 16401 1
+ 1133 16388
+ 1 16405
+ 496 16390
+ 5 16407
= 16408 8
+ 496 8
+ 5 16246
= 16410 16411
spec 16253 1 16254
spec 16412 16185 16413
refl 16406
law 16415
subst 16409 16405 16187 16414 16416
+ 16383 1
= 16418 16411
spec 22 1133 12935
spec 16419 16388 16420
subst 16404 16406 16188 16417 16421
refl 16400
law 16423
subst 16403 16399 16188 16422 16424
+ 16384 1
+ 5 16418
= 16426 16427
spec 22 16379 12935
spec 16428 16388 16429
subst 16398 16400 16189 16425 16430
refl 16394
law 16432
subst 16397 16393 16189 16431 16433
+ 16385 1
+ 51 16426
= 16435 16436
spec 4157 16380 4158
spec 16437 16388 16438
subst 16392 16394 16190 16434 16439
* 51 16381
* 1 16381
+ 16441 16442
* 51 16385
* 5 16385
+ 16444 16445
= 16446 1
+ 16381 16442
+ 16385 16445
= 16449 16435
= 16445 1
* 1 16380
+ 52 16452
* 5 16384
+ 12986 16454
= 16455 1
+ 1 16452
+ 5 16454
= 16458 8
= 16454 1
* 1 16379
+ 1133 16461
* 5 16383
+ 496 16463
= 16464 16246
* 5 8
+ 496 59
= 16466 16467
spec 73 1 13034
spec 16468 1133 16469
refl 16462
law 16471
subst 16465 16461 16184 16470 16472
spec 16468 16379 16469
subst 16460 16462 16185 16473 16474
refl 16457
law 16476
subst 16459 16452 16185 16475 16477
+ 1 16454
= 16455 16479
refl 16453
law 16481
subst 16480 52 1 13042 16482
subst 16456 16457 16388 16478 16483
spec 13049 16380 13050
subst 16451 16453 16388 16484 16485
refl 16448
law 16487
subst 16450 16442 16388 16486 16488
+ 1 16445
= 16446 16490
= 16444 1
* 51 16380
+ 1880 16493
* 51 16384
+ 1880 16495
= 16496 1
+ 51 16493
+ 51 16495
= 16499 243
= 16495 1
* 51 16379
+ 55 16502
* 51 16383
+ 244 16504
= 16505 1
+ 1 16502
+ 5 16504
= 16508 8
= 16504 1
* 51 1133
+ 55 16511
* 51 496
+ 244 16513
= 16514 1
+ 1 16511
+ 5 16513
= 16517 8
spec 56 1133 1455
refl 16516
law 16520
subst 16518 16511 1133 16519 16521
+ 1 16513
= 16514 16523
refl 16512
law 16525
subst 16524 55 1 13526 16526
subst 16515 16516 16379 16522 16527
spec 4258 1 4259
spec 4257 1133 16529
subst 16510 16512 16379 16528 16530
refl 16507
law 16532
subst 16509 16502 16379 16531 16533
+ 1 16504
= 16505 16535
refl 16503
law 16537
subst 16536 55 1 13526 16538
subst 16506 16507 16380 16534 16539
spec 4257 16379 16529
subst 16501 16503 16380 16540 16541
refl 16498
law 16543
subst 16500 16493 16380 16542 16544
+ 1 16495
= 16496 16546
refl 16494
law 16548
subst 16547 1880 51 1919 16549
subst 16497 16498 16381 16545 16550
spec 4254 16380 4260
subst 16492 16494 16381 16551 16552
refl 16443
law 16554
subst 16491 16441 16381 16553 16555
subst 16447 16448 16389 16489 16556
spec 3399 1 3400
spec 3398 16381 16558
subst 16387 16443 16389 16557 16559
subst 16387 16389 16190 16440 16560
* 243 16192
* 3395 16195
= 16563 3396
= 16195 1
* 243 243
* 3395 3395
= 16567 1
+ 243 16379
spec 4156 16379 15438
* 1 243
+ 4252 16571
* 51 3395
* 5 3395
+ 16573 16574
= 16575 1
+ 243 16571
+ 3395 16574
= 16578 4154
= 16574 1
+ 52 1133
+ 12986 496
+ 1 496
= 16582 16583
refl 16581
law 16585
subst 16584 52 1 13042 16586
spec 13049 1 13050
subst 16580 16581 16379 16587 16588
refl 16577
law 16590
subst 16579 16571 16379 16589 16591
+ 1 16574
= 16575 16593
= 16573 1
+ 1880 244
= 16596 1
+ 51 55
+ 51 244
= 16599 243
refl 16598
law 16601
subst 16600 55 1 13526 16602
+ 1 244
= 16596 16604
refl 4253
law 16606
subst 16605 1880 51 1919 16607
subst 16597 16598 243 16603 16608
spec 4254 1 4260
subst 16595 4253 243 16609 16610
refl 16572
law 16612
subst 16594 4252 243 16611 16613
subst 16576 16577 16569 16592 16614
spec 3398 243 16558
subst 16568 16572 16569 16615 16616
subst 16568 16569 16381 16570 16617
* 243 203
* 3395 6
= 16620 3396
refl 16619
law 16622
subst 16621 203 243 15460 16623
* 1 6
= 16195 16625
refl 16192
law 16627
subst 16626 203 243 15460 16628
subst 16565 16619 16566 16624 16629
subst 16565 16566 16381 16618 16630
refl 16562
law 16632
subst 16564 16192 16381 16631 16633
* 1 16195
= 16196 16635
refl 16193
law 16637
subst 16636 203 243 15460 16638
subst 16378 16562 16382 16634 16639
subst 16378 16382 16190 16561 16640
refl 16194
law 16642
subst 16377 16193 16190 16641 16643
subst 16199 16359 16200 16376 16644
subst 16199 16200 16191 16358 16645
subst 16198 16194 16191 16646 16643
+ 51 243
+ 51 16379
* 16648 16649
+ 51 3395
+ 51 16383
* 16651 16652
= 16653 1
+ 1 16388
+ 51 16655
+ 16649 16656
+ 5 16390
+ 51 16658
+ 16652 16659
= 16660 1
+ 16379 16656
+ 51 16662
+ 16383 16659
+ 51 16664
= 16665 243
= 16664 1
+ 1133 16656
+ 1 16668
+ 496 16659
+ 5 16670
= 16671 8
= 16670 1
+ 1133 16655
+ 51 16674
+ 496 16658
+ 51 16676
= 16677 243
= 16676 1
spec 16412 16388 16413
subst 16679 16406 16188 16417 16680
refl 16675
law 16682
subst 16678 16674 16188 16681 16683
spec 16248 16655 16255
subst 16673 16675 16216 16684 16685
refl 16669
law 16687
subst 16672 16668 16216 16686 16688
spec 16419 16656 16420
subst 16667 16669 16217 16689 16690
subst 16667 16217 16190 16218 16691
refl 16663
law 16693
subst 16666 16662 16190 16692 16694
+ 16652 1
+ 51 16418
= 16696 16697
spec 4157 16379 4158
spec 16698 16656 16699
subst 16661 16663 16191 16695 16700
* 51 16649
* 243 16649
+ 16702 16703
* 51 16652
* 3395 16652
+ 16705 16706
= 16707 1
+ 16649 16703
+ 16652 16706
= 16710 16696
= 16706 1
+ 1 16184
+ 16649 16713
+ 5 16201
+ 16652 16715
= 16716 1
+ 16379 16713
+ 51 16718
+ 16383 16715
+ 51 16720
= 16721 243
= 16720 1
+ 1133 16713
+ 1 16724
+ 496 16715
+ 5 16726
= 16727 8
spec 16412 16184 16413
refl 16725
law 16730
subst 16728 16724 16388 16729 16731
spec 16419 16713 16420
subst 16723 16725 16655 16732 16733
refl 16719
law 16735
subst 16722 16718 16655 16734 16736
spec 16698 16713 16699
subst 16717 16719 16656 16737 16738
* 1 16649
+ 16702 16740
* 5 16652
+ 16705 16742
= 16743 1
+ 16649 16740
+ 16652 16742
= 16746 16696
= 16742 1
+ 52 16461
+ 12986 16463
= 16750 1
+ 1 16461
+ 5 16463
= 16753 8
refl 16752
law 16755
subst 16754 16461 16184 16470 16756
+ 1 16463
= 16750 16758
refl 16749
law 16760
subst 16759 52 1 13042 16761
subst 16751 16752 16713 16757 16762
spec 13049 16379 13050
subst 16748 16749 16713 16763 16764
refl 16745
law 16766
subst 16747 16740 16713 16765 16767
+ 1 16742
= 16743 16769
= 16705 1
+ 1880 16502
+ 1880 16504
= 16773 1
+ 51 16502
+ 51 16504
= 16776 243
refl 16775
law 16778
subst 16777 16502 16379 16531 16779
= 16773 16535
refl 16772
law 16782
subst 16781 1880 51 1919 16783
subst 16774 16775 16649 16780 16784
spec 4254 16379 4260
subst 16771 16772 16649 16785 16786
refl 16741
law 16788
subst 16770 16702 16649 16787 16789
subst 16744 16745 16714 16768 16790
spec 3398 16649 16558
subst 16712 16741 16714 16791 16792
subst 16712 16714 16656 16739 16793
refl 16709
law 16795
subst 16711 16703 16656 16794 16796
+ 1 16706
= 16707 16798
refl 16704
law 16800
subst 16799 16702 16649 16787 16801
subst 16708 16709 16657 16797 16802
* 16651 1
+ 55 3396
= 16804 16805
spec 3399 243 3400
spec 16806 16649 16807
subst 16654 16704 16657 16803 16808
subst 16654 16657 16191 16701 16809
* 203 1
s 16811
* 16648 16812
* 16651 16181
= 16814 16804
= 16181 1
+ 16379 51
+ 16383 51
= 16818 1
+ 51 1133
+ 1 16820
spec 14366 1133 14368
+ 1133 51
+ 1 16823
+ 496 51
+ 5 16825
= 16826 8
= 16246 16583
spec 15 1133 1455
spec 16828 51 16829
refl 16824
law 16831
subst 16827 16823 16820 16830 16832
spec 16419 51 16420
subst 16819 16824 16821 16833 16834
subst 16819 16821 16649 16822 16835
s 16379
= 1 16818
+ 16379 0
s 16839
+ 16383 0
s 16841
= 16842 203
add0 16379
law 16844
refl 16840
law 16846
subst 16843 16839 16379 16845 16847
addS 16379 0
law 16849
subst 16819 16840 16837 16848 16850
refl 16817
law 16852
subst 16838 16817 16837 16851 16853
= 16181 203
= 16180 1
* 243 1
* 3395 5
= 16858 1
+ 55 1133
+ 244 496
= 16861 16583
refl 16860
law 16863
subst 16862 55 1 13526 16864
spec 3398 1 16558
subst 16859 16860 16379 16865 16866
= 16180 64
refl 16811
law 16869
subst 16868 203 243 15460 16870
subst 16856 16857 16379 16867 16871
refl 16812
law 16873
subst 16855 16811 16379 16872 16874
subst 16816 16837 16817 16854 16875
subst 16816 16817 16649 16836 16876
refl 16813
law 16878
subst 16815 16812 16649 16877 16879
* 1 16181
= 16182 16881
s 203
= 9509 1
+ 243 51
+ 3395 51
= 16886 1
+ 51 1436
+ 51 15411
= 16889 243
refl 16888
law 16891
subst 16890 1436 243 15443 16892
spec 4156 51 15438
subst 16887 16888 16648 16893 16894
s 243
= 1 16886
+ 243 0
s 16898
+ 3395 0
s 16900
= 16901 203
add0 243
law 16903
refl 16899
law 16905
subst 16902 16898 243 16904 16906
addS 243 0
law 16908
subst 16887 16899 16896 16907 16909
refl 16885
law 16911
subst 16897 16885 16896 16910 16912
= 9509 203
refl 16883
law 16915
subst 16914 203 243 15460 16916
subst 16884 16896 16885 16913 16917
subst 16884 16885 16648 16895 16918
* 16883 16812
refl 16920
law 16921
subst 16882 16883 16648 16919 16922
subst 16183 16813 16650 16880 16923
subst 16183 16650 16191 16810 16924
subst 16183 16191 16194 16647 16925
subst 16178 203 5 16179 16926
mp 16172 16173 16927
intro 16928
mp 16169 1455 16929
intro 16930
gen 16931
mp 206 16162 16932
intro 16933
dne 16934
intro 16935
gen 16936
mp 504 16160 16937
intro 16938
spec 208 1 1455
imp 387 7301
spec 199 0 1455
spec 16941 1 16942
mp 387 16943 1455
mp 7300 16944 7233
intro 16945
mp 202 16940 16946
intro 16947
gen 16948
mp 495 16939 16949
intro 16950
imp 473 89
all 16952
= 11588 17
imp 16954 89
all 16955
imp 16956 89
imp 16957 89
imp 287 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
* 203 5
spec 457 16964 1455
spec 16963 17 16965
imp 297 89
all 16967
imp 16968 89
spec 16967 1 1455
imp 11595 297
* 537 1
+ 16972 5
= 16973 265
imp 16974 89
all 16975
imp 16976 89
imp 16977 89
imp 4877 16978
imp 16979 89
imp 16980 4886
all 16981
= 466 272
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
imp 464 16987
imp 16988 89
imp 16989 4896
all 16990
all 16991
spec 486 122 1455
spec 16992 17 16993
spec 16982 5 16994
spec 16971 1 16995
mp 473 16996 1455
mp 482 16970 16997
intro 16998
mp 16969 1455 16999
intro 17000
gen 17001
mp 16953 16966 17002
intro 17003
dne 17004
gen 17005
gen 17006
gen 17007
mp 493 16951 17008
intro 17009
mp 472 1455 11722
intro 17011
dne 17012
mp 464 1455 17013
mp 470 1455 1455
intro 17015
intro 17016
mp 472 1455 17017
intro 17018
dne 17019
spec 617 1 1455
= 1 11735
subst 17022 466 137 1455 11746
subst 6536 466 475 11747 17023
mp 476 17021 17024
intro 17025
mp 619 1455 17026
intro 17027
gen 17028
mp 469 17020 17029
intro 17030
dne 17031
mp 479 17014 17032
intro 17033
intro 17034
gen 17035
gen 17036
gen 17037
gen 17038
mp 487 17010 17039
intro 17040
= 446 178
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
imp 444 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 456 17051
all 17052
= 7 178
imp 17054 89
all 17055
imp 17056 89
+ 16163 5
= 17058 0
imp 17059 89
all 17060
imp 17061 89
imp 17062 89
imp 17057 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
ind 456
+ 58 0
= 17070 0
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 378 17075
imp 17076 89
spec 17066 0 1455
mp 378 1455 15377
* 203 0
+ 17080 0
= 17081 0
spec 17072 0 1455
* 6 0
+ 17084 0
= 17085 1
mul0 203
law 17087
add0 17080
law 17089
subst 17086 17080 0 17088 17090
mp 17082 17083 17091
intro 17092
mp 17074 17079 17093
intro 17094
mp 17077 17078 17095
intro 17096
mp 17068 17069 17097
+ 722 5
= 17099 259
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 14530 17104
imp 17105 89
imp 17106 89
all 17107
imp 17108 89
mp 450 1455 1455
intro 17110
intro 17111
mp 452 1455 17112
intro 17113
dne 17114
+ 11785 5
= 17116 712
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 14621 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
= 6 259
imp 17127 89
s 178
+ 17129 1
= 17130 712
imp 17131 89
all 17132
imp 17133 89
+ 722 178
= 17135 259
imp 17136 89
all 17137
imp 17138 89
imp 17139 89
imp 17134 17140
imp 17141 89
spec 17124 6 1455
imp 15410 89
= 8804 5
imp 17145 89
all 17146
imp 17147 89
imp 17144 17148
imp 10942 17149
spec 220 6 1455
spec 17150 259 17151
mp 10896 17152 1455
mp 17128 17153 1455
mp 17134 1455 17154
+ 445 6
= 17156 178
spec 17137 1 1455
+ 719 178
= 17159 1
s 446
s 11769
= 17162 203
refl 17161
law 17164
subst 17163 446 17 1455 17165
addS 445 5
law 17167
subst 17160 17161 178 17166 17168
mp 17157 17158 17169
intro 17170
mp 17139 17155 17171
intro 17172
mp 17142 17143 17173
intro 17174
mp 17126 1455 17175
intro 17176
+ 722 0
= 17178 259
imp 17179 89
all 17180
imp 17181 89
imp 17182 89
imp 12527 17183
imp 17184 89
spec 17124 0 1455
spec 378 122 1455
mp 12527 1455 17187
* 259 203
+ 17189 0
= 17190 178
spec 17180 203 1455
+ 12206 0
= 17193 1
+ 445 259
= 12050 1
+ 64 1
+ 64 178
= 17197 17198
= 1 712
= 1 178
refl 6
law 17202
subst 17201 6 259 1455 17203
refl 259
law 17205
subst 17200 259 6 17204 17206
+ 58 6
refl 17208
law 17209
subst 17199 6 259 17207 17210
subst 17196 17156 178 17169 17211
mulS 259 1
law 17213
add0 17189
law 17215
subst 17194 17189 17195 17214 17216
subst 17194 17195 178 17212 17217
mp 17191 17192 17218
intro 17219
mp 17182 17188 17220
intro 17221
mp 17185 17186 17222
intro 17223
mp 17126 1455 17224
intro 17225
mp 17128 17177 17226
intro 17227
dne 17228
mp 17126 1455 17229
intro 17230
gen 17231
mp 449 17115 17232
intro 17233
dne 17234
intro 17235
mp 452 1455 11939
intro 17237
dne 17238
mp 444 17236 17239
mp 17109 1455 17240
intro 17241
gen 17242
mp 455 1455 17243
intro 17244
dne 17245
intro 17246
gen 17247
mp 17053 17098 17248
gen 17249
mp 458 17041 17250
intro 17251
= 8 259
imp 17253 89
all 17254
imp 17255 89
imp 17256 426
imp 387 17257
all 17258
imp 17259 430
imp 17260 89
imp 17261 89
imp 387 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
imp 438 17267
all 17268
imp 1117 426
imp 387 17270
all 17271
imp 17272 210
imp 17273 89
imp 17274 89
imp 387 17275
imp 17276 89
imp 17277 89
all 17278
imp 17279 89
ind 438
= 59 178
imp 17282 89
all 17283
imp 17284 89
imp 1117 17285
imp 387 17286
all 17287
imp 112 89
imp 17288 17289
imp 17290 89
imp 17291 89
imp 378 17292
imp 17293 89
spec 17278 203 1455
= 243 0
imp 17296 89
all 17297
imp 17298 89
spec 191 0 1455
imp 118 387
imp 383 17301
all 17302
spec 135 51 1455
spec 17303 1 17304
spec 17302 0 17305
mp 387 17306 1455
mp 1117 17307 1455
mp 17299 17300 17308
intro 17309
dne 17310
intro 17311
intro 17312
gen 17313
mp 17288 1455 17314
mp 112 17315 11570
intro 17316
mp 17291 17079 17317
intro 17318
mp 17294 17295 17319
intro 17320
mp 17280 17281 17321
= 8 712
imp 17323 89
all 17324
imp 17325 89
imp 17326 426
imp 387 17327
all 17328
imp 774 89
imp 17329 17330
imp 17331 89
imp 17332 89
imp 387 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
* 5 178
= 243 17339
imp 17340 89
all 17341
imp 17342 89
* 17 259
= 59 17344
imp 17345 89
all 17346
imp 17347 89
imp 17256 17348
imp 387 17349
all 17350
= 123 17339
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 17351 17356
imp 17357 89
imp 17358 89
imp 17343 17359
imp 17360 89
spec 17336 16625 1455
= 243 178
imp 17363 89
all 17364
imp 17365 89
spec 394 1 1455
spec 393 6 17367
mp 387 17368 1455
spec 378 5 1455
mp 17366 17369 17370
mp 17343 1455 17371
imp 17201 89
spec 6748 178 6749
imp 520 572
imp 387 17375
spec 17376 1 1455
mp 387 17377 1455
spec 409 17 14743
spec 219 178 12312
mp 17256 17380 1455
mp 17373 17381 1455
mp 444 17379 17382
mp 422 17378 17383
mp 426 17374 17384
mp 17348 1455 17385
intro 17386
= 64 17339
spec 17346 5 1455
= 2861 17344
subst 1882 1 178 1455 1890
* 1 259
= 445 17392
spec 66 178 1455
spec 17393 5 17394
subst 17390 178 1 17391 17395
mp 17388 17389 17396
intro 17397
mp 17348 1455 17398
intro 17399
mp 17373 17387 17400
intro 17401
dne 17402
intro 17403
intro 17404
gen 17405
mp 17351 1455 17406
= 8 17339
imp 17408 89
all 17409
imp 17410 89
spec 7289 1 7290
spec 12471 16625 17412
mp 131 17413 1455
spec 417 1 1455
spec 416 6 17415
mp 17366 17416 17370
mp 17411 17414 17417
mp 17355 17407 17418
intro 17419
mp 17358 17372 17420
intro 17421
mp 17361 17362 17422
intro 17423
intro 17424
mp 131 1455 1455
intro 17426
intro 17427
mp 431 1455 17428
intro 17429
dne 17430
mp 131 17425 17431
intro 17432
mp 429 1455 1455
intro 17434
intro 17435
mp 431 1455 17436
intro 17437
dne 17438
mp 429 17433 17439
intro 17440
mp 432 1455 1455
intro 17442
intro 17443
mp 434 1455 17444
intro 17445
dne 17446
mp 432 17441 17447
intro 17448
mp 434 1455 10853
intro 17450
dne 17451
mp 387 17449 17452
intro 17453
mp 435 17454 1455
mp 17338 1455 17455
intro 17456
gen 17457
mp 437 1455 17458
intro 17459
dne 17460
intro 17461
gen 17462
mp 17269 17322 17463
gen 17464
mp 440 17252 17465
intro 17466
+ 3964 1
= 17468 69
imp 17469 89
all 17470
imp 17471 89
= 25 3964
imp 17473 89
all 17474
imp 17475 89
= 123 3966
imp 17477 89
all 17478
imp 17479 89
+ 3966 1
= 17481 5
imp 17482 89
all 17483
imp 17484 89
imp 17485 131
imp 17480 17486
spec 12472 12986 12473
spec 17487 59 17488
= 5 12986
spec 12315 12986 12316
= 1 3964
refl 12986
law 17493
subst 17492 12986 5 13006 17494
mp 17490 17491 17495
mp 17476 17489 17496
= 17481 158
imp 17498 89
all 17499
imp 17500 89
imp 387 17501
imp 14552 17502
= 157 2870
imp 17504 89
all 17505
imp 17506 89
imp 118 17507
imp 12519 17508
all 17509
= 6833 122
imp 17511 89
all 17512
imp 17513 89
= 6985 158
imp 17515 89
all 17516
imp 17517 89
imp 118 17518
imp 17514 17519
all 17520
all 17521
spec 167 5 1455
spec 17522 5 17523
spec 17510 51 17524
spec 17503 1 17525
mp 10888 17526 10890
mp 387 17527 1455
mp 17472 17497 17528
intro 17529
gen 17530
gen 17531
mp 418 17467 17532
intro 17533
+ 1419 1
= 17535 15411
imp 17536 89
all 17537
imp 17538 89
= 6817 18
imp 17540 89
all 17541
imp 17542 89
imp 17543 12469
all 17544
spec 176 5 1455
spec 17545 1 17546
spec 174 51 17547
= 179 15411
imp 17549 89
all 17550
imp 17551 89
= 17535 178
imp 17553 89
all 17554
imp 17555 89
+ 1650 1
= 17557 259
imp 17558 89
all 17559
imp 17560 89
= 17557 5
imp 17562 89
all 17563
imp 17564 89
imp 10942 17565
imp 17561 17566
+ 13150 1
= 17568 17
imp 17569 89
all 17570
imp 17571 89
= 17568 5
imp 17573 89
all 17574
imp 17575 89
imp 118 17576
imp 17572 17577
all 17578
spec 135 15411 1455
spec 17579 6 17580
spec 17567 1436 17581
= 15411 6
imp 15414 17565
spec 120 15411 1455
spec 17584 6 17585
subst 17201 6 3395 15431 17203
subst 15414 3395 6 17587 15412
mp 17583 17586 17588
mp 17556 17582 17589
= 7 15411
imp 17591 89
all 17592
imp 17593 89
= 260 178
imp 17595 89
all 17596
imp 17597 89
imp 196 10942
imp 17598 17599
spec 10951 203 10952
spec 17600 1436 17601
mp 183 17602 1455
= 203 1436
imp 15441 196
spec 120 203 1455
spec 17605 1436 17606
subst 15444 1436 243 15443 15458
subst 15441 243 1436 17608 15460
mp 17604 17607 17609
mp 17594 17603 17610
mp 17552 17590 17611
mp 17539 17548 17612
intro 17613
gen 17614
gen 17615
mp 411 17534 17616
intro 17617
= 2942 505
imp 17619 89
all 17620
imp 17621 89
* 122 64
= 17623 69
spec 17620 64 1455
* 137 2669
= 17626 1
* 396 5
* 2870 17
= 17629 2861
refl 17628
law 17631
subst 17630 396 17 1455 17632
= 1 17629
spec 2873 5 3153
subst 17634 17628 17623 17635 17632
subst 17627 17628 69 17633 17636
mp 17624 17625 17637
intro 17638
mp 17622 1455 17639
intro 17640
gen 17641
mp 399 1455 17642
intro 17643
dne 17644
intro 17645
gen 17646
gen 17647
gen 17648
mp 408 17618 17649
intro 17650
+ 1880 1
= 17652 69
imp 17653 89
all 17654
imp 17655 89
= 243 1880
imp 17657 89
all 17658
imp 17659 89
= 17652 5
imp 17661 89
all 17662
imp 17663 89
imp 17664 387
imp 17660 17665
spec 17303 1880 17304
spec 17666 59 17667
= 51 1880
= 51 1
imp 17670 387
spec 120 51 1455
spec 17671 1880 17672
= 1 1880
refl 1880
law 17675
subst 17674 1880 51 1919 17676
mp 17669 17673 17677
mp 17660 17668 17678
= 17652 158
imp 17680 89
all 17681
imp 17682 89
imp 387 17683
imp 646 17684
= 12538 2870
imp 17686 89
all 17687
imp 17688 89
imp 118 17689
imp 516 17690
all 17691
spec 12553 5 12554
spec 17692 51 17693
spec 17685 1 17694
mp 383 17695 1455
mp 387 17696 1455
mp 17656 17679 17697
intro 17698
intro 17699
gen 17700
gen 17701
mp 395 17651 17702
intro 17703
imp 107 378
spec 185 0 1455
spec 17705 1 17706
mp 107 17707 7180
gen 17708
mp 379 17704 17709
intro 17710
= 51 235
imp 17712 89
all 17713
imp 17714 89
imp 17715 89
imp 233 17716
imp 17717 89
= 51 274
imp 17719 89
all 17720
imp 17721 89
imp 17722 89
imp 271 17723
imp 17724 89
* 17 300
+ 17726 7044
s 17727
+ 17728 1
= 17729 307
imp 17730 89
all 17731
imp 17732 89
+ 312 17727
= 51 17734
imp 17735 89
all 17736
imp 17737 89
imp 17738 89
imp 17733 17739
imp 17740 89
+ 17 2219
s 17742
+ 17743 1
= 17744 326
imp 17745 89
all 17746
imp 17747 89
+ 331 17742
= 288 17749
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 17748 17754
imp 17755 89
imp 17756 89
imp 17741 17757
imp 17758 89
imp 297 17759
imp 17725 17760
imp 264 17761
all 17762
all 17763
all 17764
imp 17718 349
imp 17766 89
imp 17767 89
imp 17765 17768
imp 17769 89
imp 17770 89
imp 258 17771
imp 17772 89
imp 17773 89
imp 17718 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
spec 370 51 1455
s 1880
= 227 17787
imp 17788 89
all 17789
imp 17790 89
* 1 17787
+ 17792 51
= 51 17793
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 17791 17798
imp 17799 89
* 259 51
s 17801
= 179 17802
imp 17803 89
all 17804
imp 17805 89
* 1 17802
+ 17807 17
= 51 17808
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 17806 17813
imp 17814 89
s 2477
+ 17816 1
* 305 51
s 17818
= 17817 17819
imp 17820 89
all 17821
imp 17822 89
* 1 17819
+ 17824 2477
= 51 17825
imp 17826 89
all 17827
imp 17828 89
imp 17829 89
imp 17823 17830
imp 17831 89
+ 17 2053
s 17833
+ 17834 1
= 17835 326
imp 17836 89
all 17837
imp 17838 89
+ 331 17833
= 288 17840
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 17839 17845
imp 17846 89
imp 17847 89
imp 17832 17848
imp 17849 89
imp 297 17850
imp 17815 17851
imp 264 17852
all 17853
all 17854
all 17855
imp 17800 349
imp 17857 89
imp 17858 89
imp 17856 17859
imp 17860 89
imp 17861 89
imp 258 17862
imp 17863 89
imp 17864 89
imp 17800 17865
imp 17866 89
imp 17867 89
all 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
spec 17783 51 1455
= 0 251
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
imp 249 17879
imp 17880 89
= 0 290
imp 17882 89
all 17883
imp 17884 89
imp 17885 89
imp 287 17886
imp 17887 89
+ 12838 3147
s 17889
+ 17890 1
= 17891 17819
imp 17892 89
all 17893
imp 17894 89
+ 17824 17889
= 51 17896
imp 17897 89
all 17898
imp 17899 89
imp 17900 89
imp 17895 17901
imp 17902 89
+ 17 1393
s 17904
+ 17905 1
= 17906 326
imp 17907 89
all 17908
imp 17909 89
+ 331 17904
= 0 17911
imp 17912 89
all 17913
imp 17914 89
imp 17915 89
imp 17910 17916
imp 17917 89
imp 17918 89
imp 17903 17919
imp 17920 89
imp 17888 17921
imp 17815 17922
imp 264 17923
all 17924
all 17925
all 17926
imp 17881 89
imp 17800 17928
imp 17929 89
imp 17930 89
imp 17927 17931
imp 17932 89
imp 17933 89
imp 17881 17934
imp 17935 89
imp 17936 89
imp 17800 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
spec 17871 0 1455
= 243 17787
imp 17944 89
all 17945
imp 17946 89
+ 17792 0
= 0 17948
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
imp 17947 17953
imp 17954 89
= 7 17802
imp 17956 89
all 17957
imp 17958 89
+ 17807 5
= 0 17960
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
imp 17959 17965
imp 17966 89
+ 3170 2870
s 17968
+ 17969 1
= 17970 17819
imp 17971 89
all 17972
imp 17973 89
+ 17824 17968
= 51 17975
imp 17976 89
all 17977
imp 17978 89
imp 17979 89
imp 17974 17980
imp 17981 89
+ 17 12820
s 17983
+ 17984 1
= 17985 17819
imp 17986 89
all 17987
imp 17988 89
+ 17824 17983
= 0 17990
imp 17991 89
all 17992
imp 17993 89
imp 17994 89
imp 17989 17995
imp 17996 89
imp 17997 89
imp 17982 17998
imp 17999 89
imp 17967 18000
imp 17815 18001
imp 264 18002
all 18003
all 18004
all 18005
imp 17955 89
imp 17800 18007
imp 18008 89
imp 18009 89
imp 18006 18010
imp 18011 89
imp 18012 89
imp 17955 18013
imp 18014 89
imp 18015 89
imp 17800 18016
imp 18017 89
spec 17940 51 1455
+ 226 0
= 18020 17787
spec 17789 0 1455
= 18020 1
= 1 17787
= 17787 1
= 17787 203
refl 17787
law 18027
subst 18026 1880 51 1919 18028
subst 18025 226 3370 3517 18029
subst 18024 17787 3370 18030 18028
+ 3370 0
add0 3370
law 18033
= 18020 15446
refl 18020
law 18036
subst 18035 226 3370 3517 18037
subst 18023 18032 3370 18034 18038
subst 18023 3370 17787 18031 18039
mp 18021 18022 18040
intro 18041
mp 17791 1455 18042
* 0 17787
+ 18044 51
= 51 18045
spec 17795 0 1455
= 1 18045
= 18045 1
= 18045 1436
= 18044 1
* 0 3370
spec 49 3370 1455
= 18044 48
refl 18044
law 18055
subst 18054 17787 3370 18030 18056
subst 18051 18052 0 18053 18057
refl 18045
law 18059
subst 18050 18044 0 18058 18060
subst 18049 1900 51 1901 18061
subst 18048 18045 51 18062 18060
mp 18046 18047 18063
intro 18064
mp 17797 18043 18065
intro 18066
mp 17800 1455 18067
= 3370 17787
spec 17945 51 1455
mp 18069 18070 18031
intro 18071
mp 17947 1455 18072
+ 18044 0
= 0 18074
spec 17950 0 1455
= 1 18074
= 18074 1
+ 0 0
add0 0
law 18080
= 18074 15446
refl 18074
law 18083
subst 18082 18044 0 18058 18084
subst 18078 18079 0 18081 18085
subst 18077 18074 0 18086 18084
mp 18075 18076 18087
intro 18088
mp 17952 18073 18089
intro 18090
mp 17955 1455 18091
= 260 122
imp 18093 89
all 18094
imp 18095 89
spec 191 17 1455
= 2 122
imp 18098 89
all 18099
imp 18100 89
= 713 0
imp 18102 89
all 18103
imp 18104 89
imp 107 5872
imp 18105 18106
spec 5885 0 5886
spec 18107 17 18108
mp 264 18109 1455
spec 107 17 1455
mp 18101 18110 18111
mp 18096 18097 18112
intro 18113
dne 18114
intro 18115
intro 18116
intro 18117
gen 18118
gen 18119
gen 18120
mp 18006 1455 18121
mp 17955 18068 18091
intro 18123
mp 18009 18122 18124
intro 18125
mp 18012 18092 18126
intro 18127
mp 18015 18068 18128
intro 18129
mp 18018 18019 18130
intro 18131
mp 17942 17943 18132
intro 18133
mp 17873 17874 18134
intro 18135
mp 17785 17786 18136
intro 18137
gen 18138
gen 18139
mp 374 17711 18140
intro 18141
spec 10951 1 10952
spec 14507 5 18143
spec 11300 1 11301
mp 118 18145 1455
mp 197 18146 1455
mp 196 18144 18147
mp 214 18148 1455
mp 10937 10938 18149
intro 18150
dne 18151
intro 18152
intro 18153
gen 18154
gen 18155
mp 225 18142 18156
intro 18157
mp 202 16940 1455
= 713 122
imp 18160 89
all 18161
imp 18162 89
spec 18161 1 1455
+ 712 5
= 18165 1
= 1 143
refl 145
law 18168
subst 18167 145 17 1455 18169
subst 2480 17 145 18170 2482
= 18165 138
+ 51 3669
+ 122 203
+ 137 6
= 1 18175
= 18175 1
+ 122 243
+ 137 3395
= 18179 1
+ 51 123
+ 51 3948
= 18182 243
spec 6894 1 6895
refl 18181
law 18185
subst 18183 123 3669 18184 18186
+ 137 243
+ 51 138
= 18188 18189
spec 13385 51 13386
spec 18190 1 18191
subst 18180 18181 18173 18187 18192
= 18175 138
refl 18174
law 18195
subst 18194 203 243 15460 18196
subst 18177 18178 18173 18193 18197
subst 18176 18174 18173 18198 18196
+ 3961 1
+ 13127 5
= 18201 1
+ 13127 1
= 18203 18189
spec 4157 122 4158
spec 18204 1 18205
subst 18202 18181 18173 18187 18206
= 18165 13
refl 260
law 18209
subst 18208 259 3961 13936 18210
subst 18166 18200 18173 18207 18211
subst 18166 18173 18174 18199 18212
subst 18172 203 5 16179 18213
subst 18166 145 17 18171 18214
mp 14502 18164 18215
intro 18216
mp 18163 1455 18217
intro 18218
gen 18219
mp 206 18159 18220
intro 18221
dne 18222
mp 14505 1455 18223
intro 18224
= 122 123
= 1 13922
refl 15417
law 18228
subst 18227 15417 17 15815 18229
subst 18226 0 1 7233 18230
subst 9486 25 5 1455 18231
mp 37 1455 18232
intro 18233
dne 18234
mp 14505 1455 18235
intro 18236
mp 202 18225 18237
intro 18238
dne 18239
mp 14505 1455 18240
intro 18241
gen 18242
mp 117 1455 18243
intro 18244
dne 18245
intro 18246
intro 18247
gen 18248
gen 18249
mp 221 18158 18250
intro 18251
imp 196 89
= 8 178
imp 18254 89
all 18255
imp 18256 89
imp 18253 18257
all 18258
imp 216 18259
all 18260
imp 107 89
imp 18262 1117
all 18263
ind 216
mp 107 1455 7180
intro 18266
dne 18267
intro 18268
gen 18269
mp 18264 18265 18270
= 25 259
imp 18272 89
all 18273
imp 18274 89
spec 185 1 1455
spec 184 17 18276
imp 17330 520
spec 18278 1 1455
imp 774 9495
spec 185 17 1455
spec 18280 1 18281
mp 131 18282 1455
subst 5872 203 5 16179 18283
mp 14505 1455 18284
intro 18285
mp 430 18279 18286
mp 422 18277 18287
subst 17326 203 5 16179 18288
mp 18275 1455 18289
intro 18290
gen 18291
mp 206 18159 18292
intro 18293
dne 18294
mp 18257 1455 18295
intro 18296
spec 107 6 1455
subst 17256 0 1 7233 18298
mp 18257 1455 18299
intro 18300
mp 202 18297 18301
intro 18302
dne 18303
intro 18304
gen 18305
intro 18306
gen 18307
mp 18261 18271 18308
mp 217 18252 18309
intro 18310
= 203 0
imp 18312 89
= 6 203
imp 18314 89
all 18315
imp 18316 89
imp 18313 18317
imp 208 18318
all 18319
= 0 0
imp 18321 89
= 0 203
imp 18323 89
all 18324
imp 18325 89
imp 18322 18326
ind 208
mp 18321 1455 7308
intro 18329
dne 18330
intro 18331
mp 18327 18328 18332
= 203 203
spec 18315 1 1455
refl 203
law 18336
mp 18334 18335 18337
intro 18338
intro 18339
intro 18340
gen 18341
mp 18320 18333 18342
mp 209 18311 18343
intro 18344
mp 196 18144 1455
spec 120 1 1455
spec 119 5 18347
subst 1750 5 1 1455 1878
mp 1882 18348 18349
mp 214 18346 18350
mp 10937 10938 18351
intro 18352
intro 18353
gen 18354
gen 18355
mp 200 18345 18356
intro 18357
nz 1
law 18359
+ 5 203
= 18361 15415
+ 1 6
= 18363 15446
= 6 0
imp 18364 18365
+ 1 178
= 18367 13
= 178 5
imp 18368 18369
all 18370
spec 46 203 1455
spec 18371 0 18372
spec 18366 5 18373
+ 17 6
= 18375 1
= 1 15417
refl 15415
law 18378
subst 18377 15415 5 15421 18379
subst 15395 5 15415 18380 1455
+ 17 3395
= 18382 1
+ 17 243
= 18384 15404
spec 13228 51 13229
spec 18385 1 18386
subst 18383 4155 15392 15402 18387
= 18375 25
refl 18361
law 18390
subst 18389 203 243 15460 18391
subst 18376 14365 15392 18388 18392
subst 18376 15392 7 15436 18393
subst 18376 7 15415 18381 18394
mp 18362 18374 18395
mp 18312 18360 18396
mp 89 1455 18397
intro 18398
gen 18399
mp 189 1455 18400
intro 18401
dne 18402
intro 18403
gen 18404
mp 192 18358 18405
intro 18406
spec 17596 1 1455
+ 259 5
= 18409 203
= 1 145
refl 25
law 18412
subst 18411 25 5 1455 18413
subst 1750 5 25 18414 1878
= 18409 1
+ 51 42
s 25
s 145
= 1 18419
= 18419 1
+ 42 51
+ 5 122
+ 18423 51
= 18424 1
+ 1 3663
spec 14366 17 14368
+ 1 1419
+ 5 1650
= 18429 8
refl 18428
law 18431
subst 18430 1419 3663 3672 18432
+ 18423 1
= 18434 13226
spec 22 17 12935
spec 18435 51 18436
subst 18425 18428 18426 18433 18437
subst 18425 18426 18417 18427 18438
s 42
= 1 18424
+ 42 0
s 18442
+ 18423 0
s 18444
= 18445 203
add0 42
law 18447
refl 18443
law 18449
subst 18446 18442 42 18448 18450
addS 42 0
law 18452
subst 18425 18443 18440 18451 18453
refl 18422
law 18455
subst 18441 18422 18440 18454 18456
= 18419 203
spec 3670 1 3671
refl 18418
law 18460
subst 18458 25 42 18459 18461
subst 18421 18440 18422 18457 18462
subst 18421 18422 18417 18439 18463
subst 18420 18418 18417 18464 18461
+ 3961 5
= 18466 1
+ 51 145
= 18468 243
refl 15404
law 18470
subst 18469 25 42 18459 18471
= 18200 18181
spec 4157 17 4158
spec 18473 1 18474
subst 18467 15404 18417 18472 18475
= 18409 13
refl 179
law 18478
subst 18477 178 3663 15825 18479
subst 18416 15403 18417 18476 18480
subst 18416 18417 18418 18465 18481
subst 18410 25 5 18415 18482
mp 180 18408 18483
intro 18484
mp 17598 1455 18485
intro 18486
gen 18487
mp 117 1455 18488
intro 18489
dne 18490
intro 18491
gen 18492
gen 18493
mp 186 18407 18494
intro 18495
spec 140 1 1455
+ 123 5
= 18498 18
= 6817 123
= 3948 122
imp 18500 18501
= 10362 8
= 10361 5
imp 18503 18504
all 18505
spec 40 123 1455
spec 18506 17 18507
spec 18502 5 18508
+ 3948 17
= 18510 1
+ 1 18423
+ 143 5
= 1 18513
= 18513 1
+ 17 137
+ 18516 5
= 18517 1
+ 5 3669
spec 32 122 13244
+ 17 3948
= 18521 25
refl 13226
law 18523
subst 18522 123 3669 18184 18524
+ 18516 1
+ 17 138
= 18526 18527
spec 12893 122 12894
spec 18528 1 18529
subst 18518 13226 18519 18525 18530
subst 18518 18519 18512 18520 18531
= 18513 13
spec 6894 5 6895
refl 169
law 18535
subst 18533 145 18423 18534 18536
subst 18515 18434 18512 18532 18537
subst 18514 169 18512 18538 18536
+ 3669 5
+ 5 137
+ 18541 17
= 18542 1
+ 1 145
+ 5 143
= 18545 8
refl 18544
law 18547
subst 18546 145 18423 18534 18548
+ 18541 1
= 18550 3822
spec 22 122 12935
spec 18551 5 18552
subst 18543 18544 18512 18549 18553
= 18510 42
refl 18498
law 18556
subst 18555 123 3669 18184 18557
subst 18511 18540 18512 18554 18558
subst 18511 18512 169 18539 18559
subst 18511 169 18 1455 18560
mp 18499 18509 18561
mp 124 18497 18562
intro 18563
mp 142 1455 18564
intro 18565
gen 18566
mp 172 1455 18567
intro 18568
dne 18569
intro 18570
gen 18571
gen 18572
gen 18573
mp 177 18496 18574
intro 18575
* 288 122
+ 18577 1
= 18578 156
imp 18579 89
all 18580
imp 18581 89
* 265 137
+ 18583 1
= 18584 18577
imp 18585 89
all 18586
imp 18587 89
+ 1421 2942
+ 18577 18589
= 18590 156
spec 18586 18589 1455
+ 2632 64
+ 18583 18593
= 18594 1424
= 1 12778
refl 628
law 18597
subst 18596 628 137 1455 18598
subst 11737 137 628 18599 11739
* 12778 5
+ 2632 18601
+ 18583 18602
* 12778 1
= 18603 18604
= 1 3948
refl 123
law 18607
subst 18606 123 17 1455 18608
subst 2480 17 123 18609 2482
= 18603 1
+ 1421 4554
+ 12818 18612
+ 64 18613
* 628 123
* 12778 3948
= 1 18616
= 18616 1
+ 5 288
* 18619 3669
+ 17 265
* 18621 18541
= 18622 1
+ 64 1421
+ 12818 4554
+ 18624 18625
+ 2669 2632
* 137 265
+ 1393 18628
+ 18627 18629
= 18630 1
+ 1421 18625
+ 64 18632
+ 2632 18629
+ 2669 18634
= 18635 13623
+ 2632 12863
+ 1393 4625
= 18637 18638
spec 15869 12818 15870
spec 18639 4554 18640
refl 18633
law 18642
subst 18636 18632 18613 18641 18643
+ 18627 1
+ 2669 4625
= 18645 18646
spec 13732 1421 13733
spec 18647 18625 18648
subst 18631 18633 18614 18644 18649
* 5 3669
* 288 3669
+ 18651 18652
* 17 18541
* 265 18541
+ 18654 18655
= 18656 1
+ 18624 18652
+ 18627 18655
= 18659 18645
= 18655 1
+ 1394 18577
+ 2476 18583
= 18663 1
+ 12818 18577
+ 1393 18583
= 18666 12863
spec 13455 122 13456
refl 18665
law 18669
subst 18667 18577 4554 18668 18670
+ 1 18583
= 18663 18672
refl 18662
law 18674
subst 18673 1394 12818 13457 18675
subst 18664 18665 18625 18671 18676
* 265 8
+ 2476 2054
= 18678 18679
spec 7129 1 7130
spec 18680 122 18681
subst 18661 18662 18625 18677 18682
refl 18658
law 18684
subst 18660 18652 18625 18683 18685
+ 1 18655
= 18656 18687
= 18654 1
+ 59 1421
+ 69 2632
= 18691 4626
refl 18690
law 18693
subst 18692 59 64 3068 18694
spec 3088 1 3089
spec 72 122 18696
subst 18689 18690 18624 18695 18697
refl 18653
law 18699
subst 18688 18651 18624 18698 18700
subst 18657 18658 18626 18686 18701
* 18621 1
+ 70 2054
= 18703 18704
* 145 1
+ 396 59
= 18706 18707
all 18708
spec 80 5 1455
spec 18709 288 18710
spec 18705 3669 18711
subst 18623 18653 18626 18702 18712
subst 18623 18626 18614 18650 18713
* 18619 123
* 18621 3948
= 18716 18703
refl 18715
law 18718
subst 18717 123 3669 18184 18719
* 1 3948
= 18616 18721
spec 13089 5 13090
refl 18615
law 18724
subst 18722 628 18619 18723 18725
subst 18618 18715 18620 18720 18726
subst 18618 18620 18614 18714 18727
subst 18617 18615 18614 18728 18725
+ 12818 1421
+ 64 18730
+ 4554 18731
+ 1393 2632
+ 2669 18733
+ 18628 18734
= 18735 1
+ 4554 18730
+ 64 18737
+ 18628 18733
+ 2669 18739
= 18740 13623
= 18739 1
+ 4554 1421
+ 12818 18743
+ 18628 2632
+ 1393 18745
= 18746 12863
+ 18628 1
+ 1 18628
= 18748 18749
spec 15 4554 1455
spec 18750 1421 18751
refl 18744
law 18753
subst 18747 18743 18612 18752 18754
+ 18628 12863
+ 1393 18748
= 18756 18757
* 288 272
+ 18759 8
+ 18759 1
+ 5 18761
= 18760 18762
all 18763
spec 34 4554 1455
spec 18764 12818 18765
spec 18758 1421 18766
subst 18742 18744 18613 18755 18767
refl 18738
law 18769
subst 18741 18737 18613 18768 18770
+ 18628 13623
+ 2669 18748
= 18772 18773
spec 18764 64 18765
spec 18774 18730 18775
subst 18736 18738 18614 18771 18776
* 628 1
+ 1421 18778
+ 4554 18779
+ 18628 18602
= 18781 18748
= 18602 1
+ 64 12818
+ 1421 18784
+ 2669 1393
+ 2632 18786
= 18787 1
+ 1421 12818
+ 64 18789
+ 2632 1393
+ 2669 18791
= 18792 13623
spec 4627 12818 4628
refl 18790
law 18795
subst 18793 18789 18730 18794 18796
+ 2632 13623
= 18798 18646
spec 15869 64 15870
spec 18799 12818 18800
subst 18788 18790 18731 18797 18801
= 18602 4625
= 18601 1
* 18619 1
* 18621 5
= 18806 1
+ 59 1394
+ 69 2476
= 18809 1
+ 64 1394
+ 2669 2476
= 18812 13623
refl 18811
law 18814
subst 18813 1394 12818 13457 18815
= 18809 7097
refl 18808
law 18818
subst 18817 59 64 3068 18819
subst 18810 18811 18784 18816 18820
spec 18705 1 18711
subst 18807 18808 18784 18821 18822
= 18601 64
refl 18778
law 18825
subst 18824 628 18619 18723 18826
subst 18804 18805 18784 18823 18827
refl 18779
law 18829
subst 18803 18778 18784 18828 18830
subst 18783 18785 18731 18802 18831
refl 18780
law 18833
subst 18782 18779 18731 18832 18834
+ 1 18602
= 18603 18836
+ 18577 18779
refl 18838
law 18839
subst 18837 18577 4554 18668 18840
subst 18611 18780 18732 18835 18841
subst 18611 18732 18614 18777 18842
subst 18611 18614 18615 18729 18843
subst 18605 123 17 18610 18844
subst 18595 628 137 18600 18845
mp 18591 18592 18846
intro 18847
mp 18588 1455 18848
intro 18849
gen 18850
mp 126 1455 18851
intro 18852
dne 18853
mp 18582 1455 18854
intro 18855
gen 18856
mp 141 1455 18857
intro 18858
dne 18859
intro 18860
intro 18861
gen 18862
gen 18863
gen 18864
gen 18865
mp 168 18576 18866
intro 18867
+ 288 122
+ 18869 1
= 18870 143
imp 18871 89
all 18872
imp 18873 89
+ 265 137
+ 18875 1
= 18876 18869
imp 18877 89
all 18878
imp 18879 89
+ 18869 8
= 18881 143
spec 18878 8 1455
+ 18875 18
= 18884 3669
+ 12778 1
= 18884 18886
= 18884 1
+ 122 288
+ 5 18889
+ 1 18890
+ 628 123
+ 12778 3948
= 1 18893
= 18893 1
+ 18619 3669
+ 18621 18541
= 18897 1
+ 1 18889
+ 5 18899
spec 32 18889 13244
+ 288 3669
+ 5 18902
+ 265 18541
+ 17 18904
= 18905 25
= 18904 1
+ 1 18869
+ 5 18875
= 18909 8
spec 13089 122 13090
refl 18908
law 18912
subst 18910 18869 18889 18911 18913
+ 265 8
+ 5 7026
= 18915 18916
+ 272 8
+ 5 7037
= 18918 18919
all 18920
spec 34 288 1455
spec 18921 1 18922
spec 18917 122 18923
subst 18907 18908 18899 18914 18924
refl 18903
law 18926
subst 18906 18902 18899 18925 18927
+ 18621 1
+ 17 7026
= 18929 18930
spec 12893 288 12894
spec 18931 3669 18932
subst 18898 18903 18900 18928 18933
subst 18898 18900 18891 18901 18934
+ 18619 123
+ 18621 3948
= 18937 18929
refl 18936
law 18939
subst 18938 123 3669 18184 18940
+ 1 3948
= 18893 18942
refl 18892
law 18944
subst 18943 628 18619 18723 18945
subst 18895 18936 18896 18941 18946
subst 18895 18896 18891 18935 18947
subst 18894 18892 18891 18948 18945
+ 18889 13
+ 137 265
+ 18951 12944
= 18952 1
+ 1 18619
+ 122 18954
+ 5 18621
+ 137 18956
= 18957 1
+ 122 18619
+ 1 18959
+ 137 18621
+ 5 18961
= 18962 8
+ 137 25
= 18964 18527
spec 13385 5 13386
spec 18965 288 18966
refl 18960
law 18968
subst 18963 18959 18890 18967 18969
spec 3823 18619 13393
subst 18958 18960 18891 18970 18971
+ 288 13
+ 122 18973
+ 265 12944
+ 137 18975
= 18976 138
= 18975 1
+ 1 628
+ 5 12778
= 18980 8
refl 18979
law 18982
subst 18981 628 18619 18723 18983
spec 18917 5 18923
subst 18978 18979 18954 18984 18985
refl 18974
law 18987
subst 18977 18973 18954 18986 18988
+ 18951 1
+ 137 7026
= 18990 18991
= 6828 13382
all 18993
spec 23 122 1455
spec 18994 288 18995
spec 18992 13 18996
subst 18953 18974 18955 18989 18997
subst 18953 18955 18891 18972 18998
+ 18889 8
+ 18951 18
= 19001 18990
refl 19000
law 19003
subst 19002 8 13 13186 19004
+ 1 18
= 18884 19006
refl 18881
law 19008
subst 19007 18869 18889 18911 19009
subst 18888 19000 18950 19005 19010
subst 18888 18950 18891 18999 19011
subst 18888 18891 18892 18949 19012
subst 18887 123 17 18610 19013
subst 18885 628 137 18600 19014
mp 18882 18883 19015
intro 19016
mp 18880 1455 19017
intro 19018
gen 19019
mp 126 1455 19020
intro 19021
dne 19022
mp 18874 1455 19023
intro 19024
gen 19025
mp 141 1455 19026
intro 19027
dne 19028
intro 19029
intro 19030
gen 19031
gen 19032
gen 19033
gen 19034
mp 155 18868 19035
intro 19036
= 3821 17
spec 17512 8 1455
+ 288 18
= 19040 1
= 19040 13
= 1 10361
subst 19043 3948 122 1455 10510
subst 2471 122 3948 19044 2473
+ 1 18541
+ 10361 5
= 1 19047
= 19047 1
+ 10696 5
= 19050 1
+ 5 6893
spec 32 137 13244
+ 17 628
= 19054 25
spec 13151 1 13152
refl 3822
law 19057
subst 19055 138 6893 19056 19058
+ 10696 1
+ 17 6833
= 19060 19061
spec 12893 137 12894
spec 19062 1 19063
subst 19051 3822 19052 19059 19064
subst 19051 19052 19046 19053 19065
= 19047 13
spec 13151 5 13152
refl 6817
law 19069
subst 19067 3948 18541 19068 19070
subst 19049 18550 19046 19066 19071
subst 19048 6817 19046 19072 19070
+ 137 13
+ 288 12944
= 19075 1
+ 5 10361
= 19077 8
refl 18942
law 19079
subst 19078 3948 18541 19068 19080
all 18917
spec 34 137 1455
spec 19082 1 19083
spec 13384 5 19084
subst 19076 18942 19046 19081 19085
= 19040 6833
refl 3821
law 19088
subst 19087 8 13 13186 19089
subst 19041 19074 19046 19086 19090
subst 19041 19046 6817 19073 19091
subst 19042 3948 122 19045 19092
subst 19041 123 17 18610 19093
mp 19038 19039 19094
intro 19095
mp 17514 1455 19096
intro 19097
gen 19098
mp 126 1455 19099
intro 19100
dne 19101
mp 12469 1455 19102
intro 19103
gen 19104
mp 126 1455 19105
intro 19106
dne 19107
intro 19108
intro 19109
gen 19110
gen 19111
gen 19112
mp 136 19037 19113
intro 19114
= 15415 1
spec 116 0 1455
= 15417 1
subst 19118 5 1 1455 15421
mp 19116 19117 19119
intro 19120
intro 19121
gen 19122
gen 19123
mp 121 19115 19124
intro 19125
= 1436 203
spec 110 51 1455
= 1 6
subst 19129 203 243 15460 18337
subst 15445 243 203 19130 15443
mp 19127 19128 19131
intro 19132
gen 19133
mp 113 19126 19134
intro 19135
spec 105 1 1455
spec 3 1 1455
mp 3 19137 19138
intro 19139
gen 19140
mp 108 19136 19141
intro 19142
= 15446 1
spec 100 0 1455
mp 19144 19145 15450
intro 19146
gen 19147
mp 103 19143 19148
intro 19149
* 1 0
= 19151 0
spec 95 0 1455
mul0 1
law 19154
mp 19152 19153 19155
intro 19156
gen 19157
mp 98 19150 19158
intro 19159
spec 90 1 1455
mp 56 19161 13526
intro 19162
gen 19163
mp 93 19160 19164
intro 19165
* 69 203
* 5 203
* 17 19168
= 19167 19169
imp 84 19170
all 19171
* 59 0
* 5 19151
= 19173 19174
ind 84
* 69 0
= 19177 1
* 5 0
= 1904 70
= 1 19179
refl 19151
law 19182
subst 19181 19151 0 19155 19183
refl 19179
law 19185
subst 19180 0 19151 19184 19186
= 1 1904
mul0 5
law 19189
subst 19188 19179 0 19190 19186
subst 7300 19179 19174 19187 19191
mul0 59
law 19193
subst 19178 0 19174 19192 19194
mp 19175 19176 19195
* 505 6
= 19197 1
+ 82 69
+ 2637 505
= 19200 1
+ 83 69
+ 16103 505
= 19203 1
+ 59 5
* 17 19205
+ 69 17
* 122 19207
= 19208 396
* 17 6
= 1 19210
mulS 5 1
law 19212
refl 19168
law 19214
subst 19211 19168 19205 19213 19215
refl 19206
law 19217
subst 19209 19205 19168 19216 19218
= 1 19208
+ 69 1
* 122 19221
+ 16103 396
= 19222 19223
spec 2945 59 2946
spec 19224 5 19225
subst 19220 19206 19202 19226 19218
subst 19204 19206 19169 19219 19227
= 19200 15204
refl 19199
law 19230
subst 19229 82 83 1455 19231
subst 19201 19202 19169 19228 19232
mulS 69 1
law 19234
subst 19198 19199 19169 19233 19235
intro 19236
gen 19237
mp 19172 19196 19238
gen 19239
gen 19240
mp 87 19166 19241
intro 19242
* 6783 5
= 19244 1
* 1 18
* 5 6783
= 19247 1
+ 2861 64
+ 1421 2669
= 19250 1
+ 70 64
+ 158 2669
= 19253 7268
spec 66 1 1455
spec 65 5 19255
refl 19252
law 19257
subst 19254 64 59 19256 19258
+ 1 2669
= 19250 19260
spec 65 17 19255
refl 19249
law 19263
subst 19261 2861 70 19262 19264
subst 19251 19252 77 19259 19265
* 5 123
+ 1421 59
= 19267 19268
spec 73 17 13034
spec 19269 5 19270
subst 19248 19249 77 19266 19271
* 6783 1
* 1 6783
= 19273 19274
spec 66 18 1455
spec 19275 1 19276
subst 19245 19246 77 19272 19277
gen 19278
gen 19279
gen 19280
mp 81 19243 19281
intro 19282
* 17 18361
* 17 203
+ 69 19285
= 19284 19286
imp 72 19287
all 19288
* 5 15446
+ 59 19179
= 19290 19291
ind 72
* 17 15415
= 19294 1
= 69 1
+ 59 0
+ 69 0
= 19298 19221
refl 19297
law 19300
subst 19299 0 19179 19191 19301
= 1 19298
add0 59
law 19304
subst 19303 19297 59 19305 19301
subst 19296 19297 19291 19302 19306
= 19294 70
refl 19290
law 19309
subst 19308 15446 1 15450 19310
subst 19295 59 19291 19307 19311
mp 19292 19293 19312
* 122 18375
= 19314 1
* 17 9
s 18
* 122 19317
= 19318 1
+ 68 17
* 122 18
+ 19321 122
= 19322 1
+ 71 17
+ 505 158
+ 19325 122
= 19326 1
+ 70 17
+ 69 19328
+ 158 122
+ 505 19330
+ 505 1
= 19331 19332
* 122 6
= 1 19334
mulS 17 1
law 19336
refl 19285
law 19338
subst 19335 19285 19328 19337 19339
refl 19329
law 19341
subst 19333 19328 19285 19340 19342
+ 19325 1
+ 505 7268
= 19344 19345
+ 2644 5
+ 19347 1
+ 2644 8
= 19348 19349
all 19350
spec 23 69 1455
spec 19351 70 19352
spec 19346 17 19353
subst 19327 19329 19286 19343 19354
= 19322 3669
refl 19320
law 19357
subst 19356 68 71 1455 19358
subst 19323 19324 19286 19355 19359
mulS 17 8
law 19361
subst 19319 19320 19286 19360 19362
= 19314 396
addS 5 1
law 19365
refl 19284
law 19367
subst 19364 18361 9 19366 19368
subst 19315 19316 19286 19363 19369
intro 19370
gen 19371
mp 19289 19313 19372
gen 19373
gen 19374
mp 75 19283 19375
intro 19376
= 19168 16964
imp 65 19378
all 19379
= 19151 48
ind 65
= 19179 1
subst 7253 48 0 7251 7255
subst 19383 0 48 19384 19155
mp 19381 19382 19385
= 19210 1
= 19207 1
+ 64 5
* 6 17
= 1 19390
spec 62 1 1455
spec 61 5 19392
refl 16964
law 19394
subst 19391 16964 19389 19393 19395
= 19207 42
refl 19205
law 19398
subst 19397 59 64 1455 19399
subst 19388 19389 16964 19396 19400
subst 19387 19205 16964 19401 19213
intro 19402
gen 19403
mp 19380 19386 19404
gen 19405
mp 67 19377 19406
intro 19407
* 6 203
+ 19168 203
= 19409 19410
imp 61 19411
all 19412
+ 19151 0
= 17080 19414
ind 61
= 17084 1
+ 19179 0
= 1 19418
add0 19151
law 19420
refl 19414
law 19422
subst 19419 19414 19151 19421 19423
subst 7300 19151 19414 19424 19184
subst 19417 0 19414 19425 17088
mp 19415 19416 19426
* 178 6
= 19428 1
+ 15668 178
= 19430 1
+ 60 6
+ 69 5
+ 19433 178
= 19434 1
+ 60 5
s 19436
+ 19433 17
s 19438
= 19439 1
+ 19205 1
s 19441
+ 19207 5
s 19443
= 19444 1
+ 19205 203
+ 19207 6
= 19447 18363
refl 19446
law 19449
subst 19448 19205 19168 19216 19450
= 1 19447
addS 19205 1
law 19453
subst 19452 19446 19442 19454 19450
subst 19445 19446 19410 19451 19455
= 19439 203
+ 19433 1
+ 19221 5
= 19458 19459
+ 599 1
+ 19332 5
= 19461 19462
all 19463
spec 29 59 1455
spec 19464 1 19465
spec 19460 5 19466
refl 19437
law 19468
subst 19457 19436 19441 19467 19469
subst 19440 19442 19410 19456 19470
addS 60 5
law 19472
subst 19435 19437 19410 19471 19473
= 19430 18367
subst 19475 58 60 1455 17210
subst 19431 19432 19410 19474 19476
mulS 6 1
law 19478
subst 19429 17208 19410 19477 19479
intro 19480
gen 19481
mp 19413 19427 19482
gen 19483
mp 63 19408 19484
intro 19485
* 51 203
= 19487 203
imp 56 19488
all 19489
* 51 0
= 19491 0
ind 56
mul0 51
law 19494
mp 19492 19493 19495
* 51 6
= 19497 1
+ 55 51
+ 244 51
= 19500 1
+ 55 0
s 19502
+ 244 0
s 19504
= 19505 1
s 55
= 245 203
refl 19507
law 19509
subst 19508 55 1 1455 19510
= 19505 203
add0 55
law 19513
refl 19503
law 19515
subst 19512 19502 55 19514 19516
subst 19506 19507 203 19511 19517
addS 55 0
law 19519
subst 19501 19503 203 19518 19520
mulS 51 1
law 19522
subst 19498 19499 203 19521 19523
intro 19524
gen 19525
mp 19490 19496 19526
mp 57 19486 19527
intro 19528
= 12986 1
+ 19151 1
+ 19179 5
= 19532 1
= 19532 13
refl 19531
law 19535
subst 19534 19151 0 19155 19536
subst 19533 2 1 19138 19537
mulS 1 0
law 19539
subst 19530 19531 1 19538 19540
gen 19541
mp 54 19529 19542
intro 19543
* 0 203
= 19545 0
imp 49 19546
all 19547
= 1893 0
ind 49
mp 19549 19550 1909
* 0 6
= 19552 1
+ 48 0
+ 7252 0
= 19555 1
add0 48
law 19557
subst 19556 48 0 1455 19558
mulS 0 1
law 19560
subst 19553 19554 0 19559 19561
intro 19562
gen 19563
mp 19548 19551 19564
mp 50 19544 19565
intro 19566
= 123 25
imp 19568 11768
= 138 8
= 137 5
imp 19570 19571
all 19572
spec 40 17 1455
spec 19573 5 19574
spec 19569 1 19575
= 145 1
= 18423 1
spec 14 5 15442
subst 19578 13 8 19579 1455
subst 19577 42 8 19580 18459
mp 36 19576 19581
intro 19582
gen 19583
gen 19584
gen 19585
mp 47 19567 19586
intro 19587
+ 17 203
= 19589 18361
imp 19590 37
imp 38 19591
all 19592
= 15415 15446
imp 19594 114
ind 38
subst 19118 15446 1 15450 1455
subst 7195 15415 1 19597 18380
intro 19598
mp 19595 19596 19599
= 18418 9
inj 25 8
law 19602
+ 122 6
= 19604 1
subst 19605 18361 9 19366 1455
= 1 19604
addS 17 1
law 19608
refl 19589
law 19610
subst 19607 19589 18418 19609 19611
subst 18421 19589 9 19606 19612
mp 19601 19603 19613
mp 36 1455 19614
intro 19615
intro 19616
gen 19617
mp 19593 19600 19618
gen 19619
gen 19620
mp 41 19588 19621
intro 19622
+ 122 18
= 19624 1
+ 6783 5
= 19626 1
+ 12944 1
+ 6883 1
= 19629 13649
spec 12893 17 12894
spec 19630 1 19631
= 19626 13
spec 3670 5 3671
refl 19
law 19635
subst 19633 18 12944 19634 19636
subst 19627 19628 31 19632 19637
= 1 19626
+ 6783 1
= 19640 13648
spec 13670 5 13671
spec 19641 1 19642
subst 19639 19 20 19643 19636
subst 19625 19 31 19638 19644
gen 19645
gen 19646
gen 19647
mp 35 19623 19648
intro 19649
+ 17 13
+ 145 17
= 1 19652
spec 13670 1 13671
spec 12892 5 19654
refl 26
law 19656
subst 19653 26 19651 19655 19657
= 19624 123
refl 20
law 19660
subst 19659 8 13 13186 19661
subst 19625 19651 26 19658 19662
subst 19627 20 26 19663 19643
gen 19664
gen 19665
gen 19666
mp 30 19650 19667
intro 19668
+ 18 203
+ 17 18361
= 19670 19671
imp 21 19672
all 19673
+ 8 0
+ 5 15446
= 19675 19676
ind 21
+ 18 0
= 19679 1
= 18 25
= 1 15415
refl 15446
law 19683
subst 19682 15446 1 15450 19684
refl 8
law 19686
subst 19681 1 15446 19685 19687
add0 8
law 19689
subst 19680 8 19676 19688 19690
mp 19677 19678 19691
+ 6783 6
= 19693 1
s 19
s 19626
= 19696 1
s 20
s 19624
= 19699 1
+ 17 9
+ 122 19317
= 19702 123
= 1 18375
subst 19704 18361 9 19366 18391
refl 19701
law 19706
subst 19703 9 18361 19705 19707
= 1 19702
addS 17 8
law 19710
subst 19709 19701 19698 19711 19707
subst 19700 19701 19671 19708 19712
= 19696 203
refl 19695
law 19715
subst 19714 19 20 1455 19716
subst 19697 19698 19671 19713 19717
addS 18 1
law 19719
subst 19694 19695 19671 19718 19720
intro 19721
gen 19722
mp 19674 19692 19723
gen 19724
gen 19725
mp 24 19669 19726
intro 19727
= 18361 15387
imp 14 19729
all 19730
= 15446 2
ind 14
= 1 6818
refl 2
law 19735
subst 19734 2 1 19138 19736
subst 19116 1 2 19737 15450
mp 19732 19733 19738
= 19317 1
s 13
= 1 15390
spec 11 1 1455
spec 10 5 19743
subst 19742 15387 19741 19744 15462
= 19317 203
refl 9
law 19747
subst 19746 8 13 1455 19748
subst 19740 19741 15387 19745 19749
subst 18376 9 15387 19750 19366
intro 19751
gen 19752
mp 19731 19739 19753
gen 19754
mp 16 19728 19755
intro 19756
+ 6 203
s 18361
= 19758 19759
imp 10 19760
all 19761
+ 203 0
= 19763 15447
ind 10
+ 6 0
= 19766 1
subst 18314 1 15446 19685 18337
add0 203
law 19769
subst 19767 203 15447 19768 19770
mp 19764 19765 19771
+ 178 6
= 19773 1
s 7
s 15393
= 19776 1
s 9
s 19317
= 19779 203
refl 19778
law 19781
subst 19780 9 18361 19705 19782
= 19776 203
refl 19775
law 19785
subst 19784 7 9 1455 19786
subst 19777 19778 19759 19783 19787
addS 6 1
law 19789
subst 19774 19775 19759 19788 19790
intro 19791
gen 19792
mp 19762 19772 19793
gen 19794
mp 12 19757 19795
intro 19796
+ 0 203
= 19798 203
imp 3 19799
all 19800
= 18079 0
ind 3
mp 19802 19803 18081
+ 0 6
= 19805 1
s 2
s 6818
= 19808 203
refl 19807
law 19810
subst 19809 2 1 1455 19811
addS 0 1
law 19813
subst 19806 19807 203 19812 19814
intro 19815
gen 19816
mp 19801 19804 19817
mp 4 19797 19818"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0)))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))) :=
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
