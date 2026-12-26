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
= 4 87
imp 204 9
all 205
imp 206 9
* 43 43
v n9
+ 209 1
= 208 210
v n8
= 23 212
imp 213 9
all 214
imp 215 9
+ 212 3
= 217 209
imp 218 9
all 219
imp 220 9
* 5 24
+ 75 222
* 5 3
+ 57 224
= 223 225
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
v n15
= 42 233
imp 234 9
all 235
imp 236 9
v n18
* 31 238
v n17
* 240 24
+ 239 241
s 242
+ 243 3
= 244 94
imp 245 9
all 246
imp 247 9
+ 99 242
= 57 249
imp 250 9
all 251
imp 252 9
imp 253 9
imp 248 254
imp 255 9
* 24 238
+ 31 257
s 258
+ 259 3
= 260 113
imp 261 9
all 262
imp 263 9
+ 118 258
= 75 265
imp 266 9
all 267
imp 268 9
imp 269 9
imp 264 270
imp 271 9
imp 272 9
imp 256 273
imp 274 9
imp 84 275
imp 66 276
imp 237 277
all 278
all 279
all 280
s 43
+ 282 3
s 85
* 284 5
s 285
= 283 286
imp 287 9
all 288
imp 289 9
* 3 286
+ 291 43
= 13 292
imp 293 9
all 294
imp 295 9
imp 296 9
imp 290 297
imp 298 9
s 209
+ 300 3
* 284 24
s 302
= 301 303
imp 304 9
all 305
imp 306 9
* 3 303
+ 308 209
= 31 309
imp 310 9
all 311
imp 312 9
imp 313 9
imp 307 314
imp 315 9
imp 316 9
imp 299 317
imp 318 9
imp 319 9
imp 281 320
imp 321 9
imp 322 9
imp 40 323
imp 324 9
imp 325 9
imp 22 326
imp 327 9
imp 328 9
all 329
imp 330 9
imp 331 9
all 332
imp 333 9
imp 334 9
all 335
imp 336 9
imp 337 9
all 338
imp 339 9
v n14
= 42 341
imp 342 9
all 343
imp 344 9
imp 345 277
all 346
all 347
all 348
s 212
+ 350 3
s 87
* 352 5
s 353
= 351 354
imp 355 9
all 356
imp 357 9
* 3 354
+ 359 212
= 13 360
imp 361 9
all 362
imp 363 9
imp 364 9
imp 358 365
imp 366 9
+ 138 3
* 352 24
s 369
= 368 370
imp 371 9
all 372
imp 373 9
* 3 370
+ 375 57
= 31 376
imp 377 9
all 378
imp 379 9
imp 380 9
imp 374 381
imp 382 9
imp 383 9
imp 367 384
imp 385 9
imp 386 9
imp 349 387
imp 388 9
imp 389 9
imp 40 390
imp 391 9
imp 392 9
imp 22 393
imp 394 9
imp 395 9
all 396
imp 397 9
imp 398 9
all 399
imp 400 9
imp 401 9
all 402
imp 403 9
imp 404 9
all 405
imp 406 9
v n16
= 42 408
imp 409 9
all 410
imp 411 9
imp 412 277
all 413
all 414
all 415
v n13
s 417
* 418 5
s 419
= 137 420
imp 421 9
all 422
imp 423 9
* 3 420
+ 425 50
= 13 426
imp 427 9
all 428
imp 429 9
imp 430 9
imp 424 431
imp 432 9
* 418 24
s 434
= 155 435
imp 436 9
all 437
imp 438 9
* 3 435
+ 440 75
= 31 441
imp 442 9
all 443
imp 444 9
imp 445 9
imp 439 446
imp 447 9
imp 448 9
imp 433 449
imp 450 9
imp 451 9
imp 416 452
imp 453 9
imp 454 9
imp 40 455
imp 456 9
imp 457 9
imp 22 458
imp 459 9
imp 460 9
all 461
imp 462 9
imp 463 9
all 464
imp 465 9
imp 466 9
all 467
imp 468 9
imp 469 9
all 470
imp 471 9
s 2
s 473
* 474 43
* 475 24
+ 212 476
* 475 3
+ 209 478
= 477 479
imp 480 9
all 481
imp 482 9
imp 483 9
all 484
imp 485 9
imp 486 9
+ 212 209
+ 488 476
+ 0 478
= 489 490
imp 491 9
all 492
imp 493 9
imp 494 9
all 495
imp 496 9
imp 487 497
imp 472 498
imp 407 499
imp 340 500
imp 232 501
imp 221 502
imp 216 503
imp 211 504
imp 207 505
all 506
all 507
all 508
all 509
all 510
all 511
all 512
all 513
all 514
all 515
all 516
imp 517 9
imp 203 518
imp 519 9"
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
s 51
+ 221 1
* 51 117
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 132 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
+ 51 1
* 51 5
s 239
= 238 240
imp 241 89
all 242
imp 243 89
* 1 240
+ 245 0
= 17 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
s 117
+ 254 1
= 255 0
imp 256 89
all 257
imp 258 89
v n6
* 254 260
s 261
= 174 262
imp 263 89
all 264
imp 265 89
v n7
* 1 262
+ 268 17
= 267 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 266 274
imp 275 89
* 254 132
s 277
= 7 278
imp 279 89
all 280
imp 281 89
v n5
* 1 278
+ 284 5
= 283 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 282 290
imp 291 89
v n9
* 17 293
v n8
* 295 5
+ 294 296
s 297
+ 298 1
s 254
* 300 260
s 301
= 299 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 297
= 267 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
* 5 293
+ 17 316
s 317
+ 318 1
* 300 132
s 320
= 319 321
imp 322 89
all 323
imp 324 89
* 1 321
+ 326 317
= 283 327
imp 328 89
all 329
imp 330 89
imp 331 89
imp 325 332
imp 333 89
imp 334 89
imp 315 335
imp 336 89
imp 292 337
imp 276 338
imp 259 339
all 340
all 341
all 342
imp 253 89
imp 237 344
imp 345 89
imp 346 89
imp 343 347
imp 348 89
imp 349 89
imp 253 350
imp 351 89
imp 352 89
imp 237 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 361 89
all 362
imp 363 89
imp 364 89
all 365
imp 366 89
all 367
all 368
= 238 6
imp 370 89
all 371
imp 372 89
all 373
= 238 17
imp 375 89
all 376
imp 377 89
= 238 5
imp 379 89
all 380
imp 381 89
= 238 69
imp 383 89
all 384
imp 385 89
imp 382 386
imp 378 387
all 388
all 389
* 117 1
= 391 17
imp 392 89
all 393
imp 394 89
= 391 69
imp 396 89
all 397
imp 398 89
imp 395 399
all 400
all 401
all 402
imp 178 113
all 404
all 405
= 25 69
imp 407 89
all 408
imp 409 89
imp 382 410
all 411
all 412
= 8 117
imp 414 89
all 415
imp 416 89
= 59 17
imp 418 89
all 419
imp 420 89
imp 417 421
imp 382 422
all 423
imp 126 89
imp 424 425
imp 426 89
imp 427 89
imp 382 428
imp 429 89
imp 430 89
all 431
imp 432 89
all 433
all 434
= 7 254
imp 436 89
all 437
imp 438 89
* 254 1
+ 440 5
= 441 17
imp 442 89
all 443
imp 444 89
imp 445 89
imp 439 446
imp 447 89
imp 448 89
all 449
imp 450 89
all 451
all 452
* 173 117
s 454
= 7 455
imp 456 89
all 457
imp 458 89
* 455 1
+ 460 5
= 461 132
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
* 1 455
+ 469 5
= 132 470
imp 471 89
all 472
imp 473 89
imp 474 89
imp 459 475
imp 476 89
imp 468 477
all 478
all 479
all 480
all 481
imp 477 89
all 483
imp 484 89
all 485
all 486
all 487
imp 382 202
all 489
* 5 5
* 5 491
s 492
= 58 493
imp 494 89
all 495
imp 496 89
imp 382 497
all 498
* 117 17
* 500 59
* 153 70
= 501 502
all 503
all 504
all 505
all 506
= 238 132
imp 508 89
all 509
imp 510 89
= 8 132
imp 512 89
all 513
imp 514 89
= 59 283
imp 516 89
all 517
imp 518 89
imp 515 519
imp 382 520
all 521
= 25 117
imp 523 89
all 524
imp 525 89
= 7 17
imp 527 89
all 528
imp 529 89
* 173 283
s 531
* 532 5
* 254 283
s 534
* 535 1
s 536
= 533 537
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 530 544
imp 526 545
imp 522 546
imp 511 547
all 548
all 549
all 550
all 551
s 70
* 5 553
+ 554 1
* 17 555
s 556
s 69
* 558 553
= 557 559
all 560
all 561
all 562
= 59 117
imp 564 89
all 565
imp 566 89
imp 209 567
imp 382 568
all 569
= 7 117
imp 571 89
all 572
imp 573 89
* 6 132
s 575
* 576 1
* 278 17
s 578
= 577 579
imp 580 89
all 581
imp 582 89
imp 574 583
all 584
imp 585 89
all 586
imp 587 89
imp 570 588
imp 378 589
all 590
all 591
s 440
+ 500 5
* 593 594
+ 17 595
* 1 594
+ 597 17
* 598 254
+ 599 5
= 596 600
all 601
all 602
all 603
all 604
= 174 278
imp 606 89
all 607
imp 608 89
+ 284 17
= 283 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 609 615
imp 616 89
* 278 1
= 618 5
imp 619 89
all 620
imp 621 89
+ 283 5
= 623 610
imp 624 89
all 625
imp 626 89
imp 627 89
imp 609 628
imp 629 89
imp 622 630
imp 617 631
all 632
all 633
all 634
all 635
all 636
= 238 117
imp 638 89
all 639
imp 640 89
= 59 132
imp 642 89
all 643
imp 644 89
imp 417 645
imp 382 646
all 647
= 5 610
imp 649 89
all 650
imp 651 89
imp 652 89
imp 609 653
imp 654 89
= 174 283
imp 656 89
all 657
imp 658 89
* 173 260
s 660
= 7 661
imp 662 89
all 663
imp 664 89
* 1 661
+ 666 5
= 267 667
imp 668 89
all 669
imp 670 89
imp 671 89
imp 665 672
imp 673 89
= 117 667
imp 675 89
all 676
imp 677 89
imp 678 89
imp 665 679
imp 680 89
imp 674 681
imp 659 682
all 683
all 684
imp 685 89
imp 655 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 417 691
imp 648 692
imp 641 693
all 694
all 695
all 696
all 697
imp 477 515
all 699
all 700
all 701
all 702
imp 205 530
all 704
all 705
s 132
+ 707 1
s 283
= 708 709
imp 710 89
all 711
imp 712 89
* 707 5
+ 714 117
= 715 283
* 707 1
+ 717 17
= 718 283
imp 719 209
imp 716 720
imp 713 721
all 722
all 723
all 724
all 725
all 726
all 727
= 174 254
imp 729 89
all 730
imp 731 89
+ 440 17
= 733 132
imp 734 89
all 735
imp 736 89
imp 737 89
imp 732 738
imp 739 89
= 441 132
imp 741 89
all 742
imp 743 89
imp 744 89
imp 439 745
imp 746 89
imp 747 109
imp 740 748
all 749
all 750
all 751
all 752
imp 477 468
all 754
all 755
all 756
all 757
imp 292 109
imp 617 759
all 760
all 761
all 762
all 763
all 764
= 133 5
imp 766 89
all 767
imp 768 89
* 173 132
s 770
= 7 771
imp 772 89
all 773
imp 774 89
* 1 771
+ 776 5
= 117 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 775 782
imp 783 89
imp 674 784
imp 659 785
all 786
all 787
imp 788 89
all 789
imp 790 89
imp 769 791
imp 424 792
imp 382 793
all 794
all 795
all 796
all 797
s 714
= 255 799
imp 800 89
all 801
imp 802 89
* 1 799
+ 804 117
= 17 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 803 810
imp 811 89
= 174 260
imp 813 89
all 814
imp 815 89
* 173 267
s 817
= 7 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 5
= 295 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
imp 831 477
imp 816 832
all 833
all 834
imp 835 89
imp 812 836
imp 837 89
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
all 844
all 845
all 846
all 847
* 173 295
s 849
= 7 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 5
= 293 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 863 674
imp 659 864
all 865
all 866
= 174 117
imp 868 89
all 869
imp 870 89
= 283 777
imp 872 89
all 873
imp 874 89
imp 875 89
imp 775 876
imp 877 89
imp 878 674
imp 871 879
imp 867 880
all 881
all 882
all 883
all 884
all 885
all 886
all 887
v n10
= 255 889
imp 890 89
all 891
imp 892 89
v n12
* 17 894
v n11
* 896 5
+ 895 897
s 898
+ 899 1
= 900 302
imp 901 89
all 902
imp 903 89
+ 307 898
= 267 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
* 5 894
+ 17 913
s 914
+ 915 1
= 916 321
imp 917 89
all 918
imp 919 89
+ 326 914
= 283 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 928 89
imp 912 929
imp 930 89
imp 292 931
imp 276 932
imp 893 933
all 934
all 935
all 936
s 260
+ 938 1
s 267
* 940 117
s 941
= 939 942
imp 943 89
all 944
imp 945 89
* 1 942
+ 947 260
= 132 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
+ 709 1
* 940 5
s 957
= 956 958
imp 959 89
all 960
imp 961 89
* 1 958
+ 963 283
= 17 964
imp 965 89
all 966
imp 967 89
imp 968 89
imp 962 969
imp 970 89
imp 971 89
imp 955 972
imp 973 89
imp 974 89
imp 937 975
imp 976 89
imp 977 89
imp 253 978
imp 979 89
imp 980 89
imp 237 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
s 889
= 255 996
imp 997 89
all 998
imp 999 89
imp 1000 933
all 1001
all 1002
all 1003
* 260 293
* 295 283
+ 1005 1006
s 1007
+ 1008 1
s 940
* 1010 117
s 1011
= 1009 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 1007
= 132 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
* 283 293
+ 260 1026
s 1027
+ 1028 1
* 1010 5
s 1030
= 1029 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 1027
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1025 1045
imp 1046 89
imp 1047 89
imp 1004 1048
imp 1049 89
imp 1050 89
imp 253 1051
imp 1052 89
imp 1053 89
imp 237 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 995 1068
all 1069
all 1070
all 1071
all 1072
all 1073
imp 995 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
all 1080
all 1081
all 1082
+ 69 1
= 1084 117
imp 1085 89
imp 574 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 382 1094
all 1095
all 1096
= 17 0
= 1 117
imp 1098 1099
+ 391 5
= 1101 132
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
imp 574 1106
imp 1107 89
imp 641 1108
imp 1109 89
imp 1100 1110
imp 1111 89
imp 1088 1112
all 1113
all 1114
all 1115
all 1116
= 5 0
= 1 17
imp 1118 1119
+ 70 5
= 1121 117
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 530 1126
imp 1127 89
imp 378 1128
imp 1129 89
imp 1120 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
all 1135
all 1136
s 140
+ 1138 1
= 1139 18
imp 1140 89
all 1141
imp 1142 89
= 255 17
imp 1144 89
all 1145
imp 1146 89
imp 1143 1147
all 1148
all 1149
all 1150
= 939 1012
imp 1152 89
all 1153
imp 1154 89
+ 1017 260
= 132 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1155 1161
imp 1162 89
= 956 1031
imp 1164 89
all 1165
imp 1166 89
+ 1036 283
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1167 1173
imp 1174 89
imp 1175 89
imp 1163 1176
imp 1177 89
imp 1178 89
imp 1004 1179
imp 1180 89
imp 1181 89
imp 253 1182
imp 1183 89
imp 1184 89
imp 237 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
= 255 894
imp 1200 89
all 1201
imp 1202 89
v n14
* 17 1204
v n13
* 1206 5
+ 1205 1207
s 1208
+ 1209 1
= 1210 302
imp 1211 89
all 1212
imp 1213 89
+ 307 1208
= 267 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
* 5 1204
+ 17 1223
s 1224
+ 1225 1
= 1226 321
imp 1227 89
all 1228
imp 1229 89
+ 326 1224
= 283 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1230 1236
imp 1237 89
imp 1238 89
imp 1222 1239
imp 1240 89
imp 292 1241
imp 276 1242
imp 1203 1243
all 1244
all 1245
all 1246
s 293
* 1248 117
s 1249
= 939 1250
imp 1251 89
all 1252
imp 1253 89
* 1 1250
+ 1255 260
= 132 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1254 1261
imp 1262 89
* 1248 5
s 1264
= 956 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 283
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1263 1279
imp 1280 89
imp 1281 89
imp 1247 1282
imp 1283 89
imp 1284 89
imp 253 1285
imp 1286 89
imp 1287 89
imp 237 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
* 5 260
* 283 1
+ 1303 1304
= 117 1305
* 1 260
+ 5 1307
= 17 1308
imp 1309 89
imp 1306 1310
imp 1311 89
imp 1312 89
imp 1302 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1199 1321
all 1322
all 1323
all 1324
all 1325
all 1326
* 17 896
* 889 5
+ 1328 1329
s 1330
+ 1331 1
= 1332 302
imp 1333 89
all 1334
imp 1335 89
+ 307 1330
= 267 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
* 5 896
+ 17 1345
s 1346
+ 1347 1
= 1348 321
imp 1349 89
all 1350
imp 1351 89
+ 326 1346
= 283 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1344 1361
imp 1362 89
imp 292 1363
imp 276 1364
imp 259 1365
all 1366
all 1367
all 1368
= 939 224
imp 1370 89
all 1371
imp 1372 89
+ 229 260
= 132 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1373 1379
imp 1380 89
= 956 240
imp 1382 89
all 1383
imp 1384 89
+ 245 283
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 1393 89
imp 1381 1394
imp 1395 89
imp 1396 89
imp 1369 1397
imp 1398 89
imp 1399 89
imp 253 1400
imp 1401 89
imp 1402 89
imp 237 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 5 51
imp 1418 197
imp 1419 89
imp 1417 1420
all 1421
all 1422
all 1423
all 1424
= 222 17
imp 1426 89
all 1427
imp 1428 89
imp 995 378
all 1430
all 1431
all 1432
imp 1429 1433
all 1434
all 1435
= 222 283
imp 1437 89
all 1438
imp 1439 89
* 17 283
* 132 5
+ 1441 1442
= 174 1443
imp 1444 89
all 1445
imp 1446 89
* 5 283
+ 17 1448
= 7 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
imp 995 1456
imp 1440 1457
all 1458
all 1459
all 1460
all 1461
all 1462
s 295
+ 1464 1
= 1465 1250
imp 1466 89
all 1467
imp 1468 89
+ 1255 295
= 132 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1469 1475
imp 1476 89
+ 940 1
= 1478 1265
imp 1479 89
all 1480
imp 1481 89
+ 1270 267
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
imp 1247 1494
imp 1495 89
imp 1496 89
imp 253 1497
imp 1498 89
imp 1499 89
imp 237 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
= 117 5
= 17 1
imp 1516 89
imp 1515 1517
imp 1518 89
imp 1302 1519
imp 1514 1520
all 1521
all 1522
all 1523
all 1524
all 1525
all 1526
all 1527
= 956 260
imp 1529 89
all 1530
imp 1531 89
v n15
* 17 1533
* 1204 5
+ 1534 1535
s 1536
+ 1537 1
= 1538 302
imp 1539 89
all 1540
imp 1541 89
+ 307 1536
= 267 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
* 5 1533
+ 17 1551
s 1552
+ 1553 1
= 1554 321
imp 1555 89
all 1556
imp 1557 89
+ 326 1552
= 283 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1558 1564
imp 1565 89
imp 1566 89
imp 1550 1567
imp 1568 89
imp 292 1569
imp 276 1570
imp 1203 1571
all 1572
all 1573
all 1574
imp 1575 1494
imp 1576 89
imp 1577 89
imp 253 1578
imp 1579 89
imp 1580 89
imp 237 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
= 255 1206
imp 1596 89
all 1597
imp 1598 89
imp 1599 1571
all 1600
all 1601
all 1602
* 996 117
s 1604
= 939 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 260
= 132 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
* 996 5
s 1619
= 956 1620
imp 1621 89
all 1622
imp 1623 89
* 1 1620
+ 1625 283
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1624 1631
imp 1632 89
imp 1633 89
imp 1618 1634
imp 1635 89
imp 1636 89
imp 1603 1637
imp 1638 89
imp 1639 89
imp 253 1640
imp 1641 89
imp 1642 89
imp 237 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
= 708 17
imp 1658 89
all 1659
imp 1660 89
= 255 5
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1661 1666
imp 1667 89
imp 1657 1668
imp 1595 1669
imp 1532 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
imp 1429 1677
all 1678
all 1679
= 708 117
imp 1681 89
all 1682
imp 1683 89
s 138
+ 1685 1
= 1686 140
imp 1687 89
all 1688
imp 1689 89
imp 113 1690
imp 1684 1691
all 1692
all 1693
all 1694
all 1695
* 221 17
= 13 1697
imp 1698 574
imp 1147 1699
all 1700
all 1701
all 1702
= 70 5
imp 1704 89
all 1705
imp 1706 89
imp 197 113
imp 1707 1708
all 1709
all 1710
= 8 0
imp 1712 89
all 1713
imp 1714 89
imp 1715 196
all 1716
= 391 18
imp 1718 89
all 1719
imp 1720 89
= 391 5
imp 1722 89
all 1723
imp 1724 89
imp 1721 1725
imp 395 1726
all 1727
all 1728
all 1729
imp 1721 395
imp 1725 1731
all 1732
all 1733
all 1734
+ 17 153
+ 0 391
= 1736 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 1707
all 1745
all 1746
+ 17 132
* 283 5
+ 1748 1749
+ 17 117
+ 1751 1304
= 1750 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
+ 132 1749
+ 117 1304
= 1760 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1759 1768
all 1769
all 1770
all 1771
all 1772
+ 117 1442
* 132 1
+ 17 1775
= 1774 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
+ 17 1442
+ 117 1775
= 1784 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1783 1792
all 1793
all 1794
all 1795
imp 1768 1759
all 1797
all 1798
all 1799
all 1800
imp 1707 1744
all 1802
all 1803
+ 117 17
+ 1805 1775
= 1774 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 1725
imp 1725 1813
imp 1815 89
imp 1814 1816
imp 1817 89
all 1818
all 1819
all 1820
+ 1751 1
= 1822 5
imp 1823 89
all 1824
imp 1825 89
imp 191 1826
imp 1783 1827
all 1828
all 1829
all 1830
+ 5 117
= 174 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 113
imp 1783 1837
all 1838
all 1839
all 1840
imp 574 109
imp 871 1842
imp 1783 1843
all 1844
all 1845
all 1846
+ 117 1749
+ 17 1304
= 1848 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
= 1760 1849
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1856 1863
imp 1768 1864
all 1865
all 1866
all 1867
all 1868
imp 1098 1118
= 7 132
imp 1871 89
all 1872
imp 1873 89
+ 500 1
= 1875 132
imp 1876 89
imp 1874 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 641 1882
imp 1883 89
imp 1870 1884
imp 1885 89
imp 1088 1886
all 1887
all 1888
all 1889
all 1890
imp 1118 196
imp 378 1091
imp 1893 89
imp 1892 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
all 1899
all 1900
= 255 283
imp 1902 89
all 1903
imp 1904 89
* 132 117
+ 1906 17
= 1907 283
imp 1908 89
imp 1905 1909
imp 1910 89
= 7 283
imp 1912 89
all 1913
imp 1914 89
+ 1442 1
= 1916 283
imp 1917 89
imp 1915 1918
imp 1919 89
imp 1920 1519
imp 1911 1921
all 1922
all 1923
all 1924
all 1925
all 1926
all 1927
imp 1112 1088
imp 1886 1929
imp 641 1930
all 1931
all 1932
all 1933
all 1934
imp 1112 1085
imp 1886 1936
all 1937
all 1938
all 1939
all 1940
+ 132 391
= 1736 1942
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1132 1949
all 1950
all 1951
all 1952
+ 132 69
+ 117 70
= 1954 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1118 1099
= 1121 132
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 530 1968
imp 1969 89
imp 378 1970
imp 1971 89
imp 1963 1972
imp 1973 89
imp 1974 1119
all 1975
imp 191 1976
imp 1962 1977
all 1978
all 1979
all 1980
+ 138 1749
+ 1805 1304
= 1982 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 1768
all 1991
all 1992
all 1993
all 1994
* 117 117
+ 17 51
= 1996 1997
* 1 1
* 17 1999
+ 2000 51
= 491 2001
* 5 117
+ 2003 70
* 2004 2004
* 1 117
+ 5 2006
* 2007 2007
* 17 2008
+ 2009 51
= 2005 2010
imp 2002 2011
imp 1998 2012
all 2013
all 2014
all 2015
all 2016
+ 1 51
= 491 2018
* 117 1999
+ 2020 51
= 491 2021
imp 995 2022
all 2023
all 2024
all 2025
imp 2019 2026
all 2027
all 2028
v n17
* 17 2030
v n16
* 2032 5
+ 2031 2033
s 2034
+ 2035 1
= 2036 302
imp 2037 89
all 2038
imp 2039 89
+ 307 2034
= 267 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
* 5 2030
+ 17 2049
s 2050
+ 2051 1
= 2052 321
imp 2053 89
all 2054
imp 2055 89
+ 326 2050
= 283 2057
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2056 2062
imp 2063 89
imp 2064 89
imp 2048 2065
imp 2066 89
imp 292 2067
imp 276 2068
imp 1203 2069
all 2070
all 2071
all 2072
imp 2073 1494
imp 2074 89
imp 2075 89
imp 253 2076
imp 2077 89
imp 2078 89
imp 237 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
+ 1533 894
= 255 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 2069
all 2099
all 2100
all 2101
+ 894 293
s 2103
* 2104 117
s 2105
= 939 2106
imp 2107 89
all 2108
imp 2109 89
* 1 2106
+ 2111 260
= 132 2112
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2110 2117
imp 2118 89
* 2104 5
s 2120
= 956 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 283
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2134 89
imp 2119 2135
imp 2136 89
imp 2137 89
imp 2102 2138
imp 2139 89
imp 2140 89
imp 253 2141
imp 2142 89
imp 2143 89
imp 237 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
* 260 117
* 1006 17
+ 2159 2160
= 5 2161
* 260 17
* 283 117
+ 2163 2164
= 1 2165
imp 2166 89
imp 2162 2167
imp 2168 89
imp 2158 2169
imp 2093 2170
all 2171
all 2172
all 2173
all 2174
all 2175
imp 995 2176
all 2177
all 2178
all 2179
all 2180
all 2181
* 260 260
+ 283 51
= 2183 2184
* 221 894
= 255 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 1243
all 2191
all 2192
all 2193
* 221 293
s 2195
* 2196 117
s 2197
= 939 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 260
= 132 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
* 2196 5
s 2212
= 956 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 283
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 89
imp 2211 2227
imp 2228 89
imp 2229 89
imp 2194 2230
imp 2231 89
imp 2232 89
imp 253 2233
imp 2234 89
imp 2235 89
imp 237 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
= 1775 1997
imp 2251 89
all 2252
imp 2253 89
= 1775 5
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2254 2259
imp 2260 89
imp 2250 2261
imp 1514 2262
imp 2185 2263
all 2264
all 2265
all 2266
all 2267
all 2268
all 2269
all 2270
* 889 889
+ 293 51
= 2272 2273
+ 260 267
= 2275 295
= 255 1204
imp 2277 89
all 2278
imp 2279 89
v n18
* 17 2281
* 2030 5
+ 2282 2283
s 2284
+ 2285 1
= 2286 302
imp 2287 89
all 2288
imp 2289 89
+ 307 2284
= 267 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
* 5 2281
+ 17 2299
s 2300
+ 2301 1
= 2302 321
imp 2303 89
all 2304
imp 2305 89
+ 326 2300
= 283 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2306 2312
imp 2313 89
imp 2314 89
imp 2298 2315
imp 2316 89
imp 292 2317
imp 276 2318
imp 2280 2319
all 2320
all 2321
all 2322
+ 996 1
s 896
* 2325 117
s 2326
= 2324 2327
imp 2328 89
all 2329
imp 2330 89
* 1 2327
+ 2332 889
= 132 2333
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
imp 2331 2338
imp 2339 89
+ 1248 1
* 2325 5
s 2342
= 2341 2343
imp 2344 89
all 2345
imp 2346 89
* 1 2343
+ 2348 293
= 17 2349
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
imp 2347 2354
imp 2355 89
imp 2356 89
imp 2340 2357
imp 2358 89
imp 2359 89
imp 2323 2360
imp 2361 89
imp 2362 89
imp 253 2363
imp 2364 89
imp 2365 89
imp 237 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
= 255 1533
imp 2381 89
all 2382
imp 2383 89
imp 2384 2319
all 2385
all 2386
all 2387
s 894
* 2389 117
s 2390
= 1465 2391
imp 2392 89
all 2393
imp 2394 89
* 1 2391
+ 2396 295
= 132 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
* 2389 5
s 2405
= 1478 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 267
= 17 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
imp 2419 89
imp 2404 2420
imp 2421 89
imp 2422 89
imp 2388 2423
imp 2424 89
imp 2425 89
imp 253 2426
imp 2427 89
imp 2428 89
imp 237 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
= 255 2032
imp 2444 89
all 2445
imp 2446 89
imp 2447 2319
all 2448
all 2449
all 2450
s 1206
* 2452 117
s 2453
= 939 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 260
= 132 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
* 2452 5
s 2468
= 956 2469
imp 2470 89
all 2471
imp 2472 89
* 1 2469
+ 2474 283
= 17 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2473 2480
imp 2481 89
imp 2482 89
imp 2467 2483
imp 2484 89
imp 2485 89
imp 2451 2486
imp 2487 89
imp 2488 89
imp 253 2489
imp 2490 89
imp 2491 89
imp 237 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
* 293 1
* 2507 17
+ 283 2508
= 2509 2003
* 5 17
+ 132 2511
= 2512 391
imp 2513 89
imp 2510 2514
imp 2515 89
imp 2506 2516
imp 2443 2517
imp 2380 2518
imp 2276 2519
imp 2274 2520
all 2521
all 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
all 2530
all 2531
* 221 295
= 2275 2533
= 2324 2454
imp 2535 89
all 2536
imp 2537 89
+ 2459 889
= 132 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
= 2341 2469
imp 2547 89
all 2548
imp 2549 89
+ 2474 293
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 89
imp 2546 2559
imp 2560 89
imp 2561 89
imp 2451 2562
imp 2563 89
imp 2564 89
imp 253 2565
imp 2566 89
imp 2567 89
imp 237 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
= 939 2327
imp 2583 89
all 2584
imp 2585 89
+ 2332 260
= 132 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
= 956 2343
imp 2595 89
all 2596
imp 2597 89
+ 2348 283
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
imp 2606 89
imp 2594 2607
imp 2608 89
imp 2609 89
imp 2323 2610
imp 2611 89
imp 2612 89
imp 253 2613
imp 2614 89
imp 2615 89
imp 237 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
+ 117 283
* 267 5
+ 2631 2632
* 267 1
+ 0 2634
= 2633 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2630 2642
imp 2443 2643
imp 2582 2644
imp 2534 2645
imp 2274 2646
all 2647
all 2648
all 2649
all 2650
all 2651
all 2652
all 2653
all 2654
all 2655
all 2656
all 2657
+ 17 69
+ 0 70
= 2659 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
all 2667
= 222 894
imp 2669 89
all 2670
imp 2671 89
* 896 896
+ 889 51
= 2673 2674
= 2324 293
imp 2676 89
all 2677
imp 2678 89
+ 267 295
= 2680 2195
= 255 2030
imp 2682 89
all 2683
imp 2684 89
v n19
* 17 2686
* 2281 5
+ 2687 2688
s 2689
+ 2690 1
= 2691 302
imp 2692 89
all 2693
imp 2694 89
+ 307 2689
= 267 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
* 5 2686
+ 17 2704
s 2705
+ 2706 1
= 2707 321
imp 2708 89
all 2709
imp 2710 89
+ 326 2705
= 283 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 2703 2720
imp 2721 89
imp 292 2722
imp 276 2723
imp 2685 2724
all 2725
all 2726
all 2727
+ 2325 1
s 1204
* 2730 117
s 2731
= 2729 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 896
= 132 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
* 2730 5
s 2746
= 2324 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 889
= 17 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
imp 2760 89
imp 2745 2761
imp 2762 89
imp 2763 89
imp 2728 2764
imp 2765 89
imp 2766 89
imp 253 2767
imp 2768 89
imp 2769 89
imp 237 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2447 2724
all 2785
all 2786
all 2787
= 2341 2454
imp 2789 89
all 2790
imp 2791 89
+ 2459 293
= 132 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
= 1465 2469
imp 2801 89
all 2802
imp 2803 89
+ 2474 295
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2804 2810
imp 2811 89
imp 2812 89
imp 2800 2813
imp 2814 89
imp 2815 89
imp 2788 2816
imp 2817 89
imp 2818 89
imp 253 2819
imp 2820 89
imp 2821 89
imp 237 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2384 2724
all 2837
all 2838
all 2839
= 1478 2391
imp 2841 89
all 2842
imp 2843 89
+ 2396 267
= 132 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
= 939 2406
imp 2853 89
all 2854
imp 2855 89
+ 2411 260
= 17 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
imp 2864 89
imp 2852 2865
imp 2866 89
imp 2867 89
imp 2840 2868
imp 2869 89
imp 2870 89
imp 253 2871
imp 2872 89
imp 2873 89
imp 237 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
= 260 0
= 1 132
imp 2889 2890
= 238 267
imp 2892 89
all 2893
imp 2894 89
= 7 267
imp 2896 89
all 2897
imp 2898 89
+ 2634 5
= 2900 283
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2895 2907
imp 2908 89
imp 2891 2909
imp 2910 89
= 42 260
imp 2911 2912
imp 2888 2913
imp 2836 2914
imp 2784 2915
imp 2681 2916
imp 2679 2917
imp 2675 2918
imp 2672 2919
all 2920
all 2921
all 2922
all 2923
all 2924
all 2925
all 2926
all 2927
all 2928
all 2929
all 2930
all 2931
imp 191 89
imp 2933 209
all 2934
all 2935
+ 17 391
= 1736 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
all 2944
all 2945
= 222 295
imp 2947 89
all 2948
imp 2949 89
+ 260 1
= 2951 283
imp 2952 89
all 2953
imp 2954 89
= 1465 1605
imp 2956 89
all 2957
imp 2958 89
+ 1610 295
= 132 2960
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
imp 2959 2965
imp 2966 89
= 1478 1620
imp 2968 89
all 2969
imp 2970 89
+ 1625 267
= 17 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2971 2977
imp 2978 89
imp 2979 89
imp 2967 2980
imp 2981 89
imp 2982 89
imp 1603 2983
imp 2984 89
imp 2985 89
imp 253 2986
imp 2987 89
imp 2988 89
imp 237 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 1575 1282
imp 3004 89
imp 3005 89
imp 253 3006
imp 3007 89
imp 3008 89
imp 237 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
= 133 17
imp 3024 89
all 3025
imp 3026 89
imp 3023 3027
imp 3003 3028
imp 2955 3029
imp 2950 3030
all 3031
all 3032
all 3033
all 3034
all 3035
all 3036
all 3037
all 3038
= 255 2389
imp 3040 89
all 3041
imp 3042 89
imp 3043 1243
all 3044
all 3045
all 3046
s 1248
* 3048 117
s 3049
= 939 3050
imp 3051 89
all 3052
imp 3053 89
* 1 3050
+ 3055 260
= 132 3056
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 3054 3061
imp 3062 89
* 3048 5
s 3064
= 956 3065
imp 3066 89
all 3067
imp 3068 89
* 1 3065
+ 3070 283
= 17 3071
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 3069 3076
imp 3077 89
imp 3078 89
imp 3063 3079
imp 3080 89
imp 3081 89
imp 3047 3082
imp 3083 89
imp 3084 89
imp 253 3085
imp 3086 89
imp 3087 89
imp 237 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
* 117 260
* 283 17
+ 3103 3104
= 5 3105
* 17 260
+ 117 3107
= 1 3108
imp 3109 89
imp 3106 3110
imp 3111 89
imp 3102 3112
imp 1514 3113
all 3114
all 3115
all 3116
all 3117
all 3118
all 3119
all 3120
imp 995 126
all 3122
all 3123
all 3124
imp 1429 3125
all 3126
all 3127
= 222 267
imp 3129 89
all 3130
imp 3131 89
* 221 117
= 3133 5
= 260 221
= 132 0
imp 3136 89
imp 3135 3137
imp 3138 89
imp 3134 3139
imp 3102 3140
imp 1514 3141
imp 2185 3142
imp 3132 3143
all 3144
all 3145
all 3146
all 3147
all 3148
all 3149
all 3150
= 222 1206
imp 3152 89
all 3153
imp 3154 89
= 2729 889
imp 3156 89
all 3157
imp 3158 89
= 255 2281
imp 3160 89
all 3161
imp 3162 89
v n20
* 17 3164
* 2686 5
+ 3165 3166
s 3167
+ 3168 1
= 3169 302
imp 3170 89
all 3171
imp 3172 89
+ 307 3167
= 267 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3173 3179
imp 3180 89
* 5 3164
+ 17 3182
s 3183
+ 3184 1
= 3185 321
imp 3186 89
all 3187
imp 3188 89
+ 326 3183
= 283 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3189 3195
imp 3196 89
imp 3197 89
imp 3181 3198
imp 3199 89
imp 292 3200
imp 276 3201
imp 3163 3202
all 3203
all 3204
all 3205
+ 2389 1
s 1533
* 3208 117
s 3209
= 3207 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 894
= 132 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
* 3208 5
s 3224
= 2729 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 896
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
imp 3238 89
imp 3223 3239
imp 3240 89
imp 3241 89
imp 3206 3242
imp 3243 89
imp 3244 89
imp 253 3245
imp 3246 89
imp 3247 89
imp 237 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 2685 3202
all 3263
all 3264
all 3265
= 2324 2732
imp 3267 89
all 3268
imp 3269 89
+ 2737 889
= 132 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3270 3276
imp 3277 89
= 2341 2747
imp 3279 89
all 3280
imp 3281 89
+ 2752 293
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 89
imp 3278 3291
imp 3292 89
imp 3293 89
imp 3266 3294
imp 3295 89
imp 3296 89
imp 253 3297
imp 3298 89
imp 3299 89
imp 237 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 2447 3202
all 3315
all 3316
all 3317
= 1465 2454
imp 3319 89
all 3320
imp 3321 89
+ 2459 295
= 132 3323
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
imp 3322 3328
imp 3329 89
= 1478 2469
imp 3331 89
all 3332
imp 3333 89
+ 2474 267
= 17 3335
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 3334 3340
imp 3341 89
imp 3342 89
imp 3330 3343
imp 3344 89
imp 3345 89
imp 3318 3346
imp 3347 89
imp 3348 89
imp 253 3349
imp 3350 89
imp 3351 89
imp 237 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
= 117 0
= 5 267
imp 3367 3368
= 174 132
imp 3370 89
all 3371
imp 3372 89
+ 1775 17
= 3374 295
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 3373 3379
imp 3380 89
imp 511 3381
imp 3382 89
imp 3369 3383
imp 3384 89
= 1 283
imp 3367 3386
+ 1775 5
= 3388 260
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 1874 3393
imp 3394 89
imp 511 3395
imp 3396 89
imp 3387 3397
imp 3398 89
imp 3399 191
imp 3385 3400
imp 3366 3401
imp 3314 3402
imp 3262 3403
imp 2679 3404
imp 3159 3405
imp 3155 3406
all 3407
all 3408
all 3409
all 3410
all 3411
all 3412
all 3413
all 3414
all 3415
all 3416
all 3417
all 3418
all 3419
* 894 894
+ 896 51
= 3421 3422
= 238 293
imp 3424 89
all 3425
imp 3426 89
+ 889 1
= 3428 2195
imp 3429 89
all 3430
imp 3431 89
= 293 295
imp 3433 89
= 894 221
= 295 51
= 889 0
= 293 221
imp 3438 89
imp 3437 3439
imp 3440 89
imp 3441 89
imp 3436 3442
imp 3443 89
imp 3444 89
imp 3435 3445
imp 3446 89
imp 3447 89
imp 3448 3404
imp 3434 3449
imp 3432 3450
imp 3159 3451
imp 3427 3452
imp 3423 3453
imp 3155 3454
all 3455
all 3456
all 3457
all 3458
all 3459
all 3460
all 3461
all 3462
all 3463
all 3464
all 3465
all 3466
all 3467
* 0 5
+ 117 3469
+ 17 48
= 3470 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 109
imp 109 3478
imp 3480 89
imp 3479 3481
imp 3482 89
all 3483
all 3484
= 5 117
imp 3136 3486
= 238 283
imp 3488 89
all 3489
imp 3490 89
+ 1304 17
= 3492 132
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 659 3497
imp 3498 89
imp 3491 3499
imp 3500 89
imp 3487 3501
imp 3502 89
imp 3136 1119
+ 1304 5
= 3505 117
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 1915 3510
imp 3511 89
imp 3491 3512
imp 3513 89
imp 3504 3514
imp 3515 89
* 260 5
+ 283 3517
* 260 1
+ 132 3519
= 3518 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 109
imp 109 3527
imp 3529 89
imp 3528 3530
imp 3531 89
imp 3516 3532
imp 3503 3533
all 3534
all 3535
all 3536
all 3537
all 3538
= 222 896
imp 3540 89
all 3541
imp 3542 89
+ 295 1
= 3544 267
imp 3545 89
all 3546
imp 3547 89
+ 267 1
= 3549 2195
imp 3550 89
all 3551
imp 3552 89
+ 267 153
+ 283 391
= 3554 3555
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
= 889 221
= 267 0
imp 3135 89
imp 3564 3565
imp 3566 89
imp 3567 89
imp 3436 3568
imp 3569 89
imp 3570 89
imp 3563 3571
imp 3572 89
imp 3573 89
= 2324 2391
imp 3575 89
all 3576
imp 3577 89
+ 2396 889
= 132 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
= 2341 2406
imp 3587 89
all 3588
imp 3589 89
+ 2411 293
= 17 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3590 3596
imp 3597 89
imp 3598 89
imp 3586 3599
imp 3600 89
imp 3601 89
imp 2388 3602
imp 3603 89
imp 3604 89
imp 253 3605
imp 3606 89
imp 3607 89
imp 237 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
= 1465 2327
imp 3623 89
all 3624
imp 3625 89
+ 2332 295
= 132 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3626 3632
imp 3633 89
= 1478 2343
imp 3635 89
all 3636
imp 3637 89
+ 2348 267
= 17 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
imp 3646 89
imp 3634 3647
imp 3648 89
imp 3649 89
imp 2323 3650
imp 3651 89
imp 3652 89
imp 253 3653
imp 3654 89
imp 3655 89
imp 237 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
= 267 260
imp 2506 3671
imp 3670 3672
imp 3622 3673
imp 3574 3674
imp 3562 3675
imp 3553 3676
imp 3548 3677
imp 2274 3678
imp 3543 3679
all 3680
all 3681
all 3682
all 3683
all 3684
all 3685
all 3686
all 3687
all 3688
all 3689
all 3690
= 3544 2195
imp 3692 89
all 3693
imp 3694 89
= 267 221
imp 2889 89
imp 3696 3697
imp 3698 89
imp 3566 3699
imp 3700 89
imp 3436 3701
imp 3563 3702
imp 3703 3674
imp 3562 3704
imp 3553 3705
imp 3695 3706
imp 2274 3707
imp 3543 3708
all 3709
all 3710
all 3711
all 3712
all 3713
all 3714
all 3715
all 3716
all 3717
all 3718
all 3719
imp 1725 1721
imp 395 3721
all 3722
all 3723
all 3724
* 293 293
+ 295 51
= 3726 3727
imp 2384 2069
all 3729
all 3730
all 3731
imp 3732 3602
imp 3733 89
imp 3734 89
imp 253 3735
imp 3736 89
imp 3737 89
imp 237 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 2280 2069
all 3753
all 3754
all 3755
imp 3756 3650
imp 3757 89
imp 3758 89
imp 253 3759
imp 3760 89
imp 3761 89
imp 237 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
* 221 1533
+ 3777 1204
= 255 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 2069
all 3783
all 3784
all 3785
+ 2186 896
s 3787
* 3788 117
s 3789
= 939 3790
imp 3791 89
all 3792
imp 3793 89
* 1 3790
+ 3795 260
= 132 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
* 3788 5
s 3804
= 956 3805
imp 3806 89
all 3807
imp 3808 89
* 1 3805
+ 3810 283
= 17 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3809 3816
imp 3817 89
imp 3818 89
imp 3803 3819
imp 3820 89
imp 3821 89
imp 3786 3822
imp 3823 89
imp 3824 89
imp 253 3825
imp 3826 89
imp 3827 89
imp 237 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 2642
imp 3776 3843
imp 3752 3844
imp 3728 3845
all 3846
all 3847
all 3848
all 3849
all 3850
all 3851
all 3852
all 3853
all 3854
all 3855
s 221
s 3857
* 3858 293
= 2680 3859
+ 260 295
= 3861 2195
imp 2728 3294
imp 3863 89
imp 3864 89
imp 253 3865
imp 3866 89
imp 3867 89
imp 237 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 2788 3346
imp 3883 89
imp 3884 89
imp 253 3885
imp 3886 89
imp 3887 89
imp 237 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
= 939 2391
imp 3903 89
all 3904
imp 3905 89
+ 2396 260
= 132 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
= 956 2406
imp 3915 89
all 3916
imp 3917 89
+ 2411 283
= 17 3919
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
imp 3918 3924
imp 3925 89
imp 3926 89
imp 3914 3927
imp 3928 89
imp 3929 89
imp 2840 3930
imp 3931 89
imp 3932 89
imp 253 3933
imp 3934 89
imp 3935 89
imp 237 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
+ 117 2632
+ 283 2634
= 3951 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3950 3959
imp 3902 3960
imp 3882 3961
imp 3862 3962
imp 3860 3963
imp 2675 3964
all 3965
all 3966
all 3967
all 3968
all 3969
all 3970
all 3971
all 3972
all 3973
all 3974
all 3975
all 3976
= 238 295
imp 3978 89
all 3979
imp 3980 89
= 3544 293
imp 3982 89
all 3983
imp 3984 89
= 3549 3859
imp 3986 89
all 3987
imp 3988 89
+ 283 153
+ 267 391
= 3990 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
= 260 267
imp 3999 89
* 3858 295
= 2275 4001
imp 4000 4002
imp 2506 4003
imp 3670 4004
imp 3622 4005
imp 3998 4006
imp 3989 4007
imp 3985 4008
imp 3981 4009
imp 2274 4010
imp 3543 4011
all 4012
all 4013
all 4014
all 4015
all 4016
all 4017
all 4018
all 4019
all 4020
all 4021
all 4022
* 3858 1533
+ 4024 1204
= 255 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 2069
all 4030
all 4031
all 4032
* 3858 894
+ 4034 896
s 4035
* 4036 117
s 4037
= 939 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 260
= 132 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
* 4036 5
s 4052
= 956 4053
imp 4054 89
all 4055
imp 4056 89
* 1 4053
+ 4058 283
= 17 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 4057 4064
imp 4065 89
imp 4066 89
imp 4051 4067
imp 4068 89
imp 4069 89
imp 4033 4070
imp 4071 89
imp 4072 89
imp 253 4073
imp 4074 89
imp 4075 89
imp 237 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 3959
imp 3776 4091
imp 3752 4092
imp 3728 4093
all 4094
all 4095
all 4096
all 4097
all 4098
all 4099
all 4100
all 4101
all 4102
all 4103
* 267 267
+ 260 51
= 4105 4106
* 3858 2032
* 4108 889
+ 1533 4109
= 255 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 2319
all 4115
all 4116
all 4117
* 3858 1206
* 4119 267
+ 894 4120
s 4121
* 4122 117
s 4123
= 939 4124
imp 4125 89
all 4126
imp 4127 89
* 1 4124
+ 4129 260
= 132 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4128 4135
imp 4136 89
* 4122 5
s 4138
= 956 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 283
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
imp 4152 89
imp 4137 4153
imp 4154 89
imp 4155 89
imp 4118 4156
imp 4157 89
imp 4158 89
imp 253 4159
imp 4160 89
imp 4161 89
imp 237 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
+ 117 296
* 295 1
+ 260 4178
= 4177 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
imp 4185 89
imp 4176 4186
all 4187
all 4188
all 4189
imp 3023 4190
imp 3003 4191
imp 4107 4192
all 4193
all 4194
all 4195
all 4196
all 4197
all 4198
all 4199
all 4200
* 3858 889
* 4202 5
+ 295 4203
* 4202 1
+ 293 4205
= 4204 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 89
+ 295 293
+ 4215 4203
+ 0 4205
= 4216 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4214 4224
imp 2506 4225
imp 3670 4226
imp 3622 4227
imp 3998 4228
imp 3985 4229
imp 3981 4230
imp 2274 4231
imp 3543 4232
all 4233
all 4234
all 4235
all 4236
all 4237
all 4238
all 4239
all 4240
all 4241
all 4242
all 4243
hyp
mp 1083 4245 4245
mp 4244 4246 4245
intro 4247
intro 4248
* 3858 896
= 7 4250
imp 4251 89
all 4252
imp 4253 89
+ 4203 1
= 4255 295
imp 4256 89
imp 4254 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
= 238 3859
imp 4265 89
all 4266
imp 4267 89
= 1084 293
imp 4269 89
imp 574 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 382 4278
spec 1096 260 4245
spec 4279 4001 4280
= 238 3858
imp 4282 89
all 4283
imp 4284 89
* 3858 5
= 238 4286
imp 4287 89
all 4288
imp 4289 89
imp 382 4290
imp 4285 4291
spec 389 3858 4245
spec 4292 295 4293
spec 373 3857 4245
mp 4285 4294 4295
+ 293 1
= 4297 5
imp 4298 89
all 4299
imp 4300 89
imp 4301 382
imp 3427 4302
imp 113 382
imp 378 4304
all 4305
spec 130 51 4245
spec 4306 267 4307
spec 4303 295 4308
mp 3981 4309 4245
mp 3985 4310 4245
mp 3427 4296 4311
mp 4268 4281 4312
+ 293 889
* 4250 5
+ 4314 4315
* 4250 1
+ 0 4317
= 4316 4318
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
+ 889 896
* 4034 5
+ 4326 4327
* 4034 1
+ 0 4329
= 4328 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
v n22
* 17 4338
v n21
* 4340 5
+ 4339 4341
s 4342
+ 4343 1
= 4344 302
imp 4345 89
all 4346
imp 4347 89
+ 307 4342
= 267 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
* 5 4338
+ 17 4357
s 4358
+ 4359 1
= 4360 321
imp 4361 89
all 4362
imp 4363 89
+ 326 4358
= 283 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4364 4370
imp 4371 89
imp 4372 89
imp 4356 4373
imp 4374 89
imp 292 4375
imp 276 4376
imp 893 4377
all 4378
all 4379
all 4380
imp 4381 975
imp 4382 89
imp 4383 89
imp 253 4384
imp 4385 89
imp 4386 89
imp 237 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
v n23
* 17 4407
* 4338 5
+ 4408 4409
s 4410
+ 4411 1
= 4412 302
imp 4413 89
all 4414
imp 4415 89
+ 307 4410
= 267 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4416 4422
imp 4423 89
* 5 4407
+ 17 4425
s 4426
+ 4427 1
= 4428 321
imp 4429 89
all 4430
imp 4431 89
+ 326 4426
= 283 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 4424 4441
imp 4442 89
imp 292 4443
imp 276 4444
imp 893 4445
all 4446
all 4447
all 4448
imp 4449 975
imp 4450 89
imp 4451 89
imp 253 4452
imp 4453 89
imp 4454 89
imp 237 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
v n24
* 17 4476
+ 4477 897
s 4478
+ 4479 1
= 4480 302
imp 4481 89
all 4482
imp 4483 89
+ 307 4478
= 267 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
* 5 4476
+ 17 4493
s 4494
+ 4495 1
= 4496 321
imp 4497 89
all 4498
imp 4499 89
+ 326 4494
= 283 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 4508 89
imp 4492 4509
imp 4510 89
imp 292 4511
imp 276 4512
imp 893 4513
all 4514
all 4515
all 4516
imp 4517 975
imp 4518 89
imp 4519 89
imp 253 4520
imp 4521 89
imp 4522 89
imp 237 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
all 4543
spec 1082 894 4245
spec 4544 896 4545
spec 4475 1 4546
+ 896 894
* 4119 5
+ 4548 4549
* 4119 1
+ 0 4551
= 4550 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
+ 894 1206
* 3858 1204
* 4561 5
+ 4560 4562
* 4561 1
+ 0 4564
= 4563 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
* 4119 0
+ 4548 4573
= 4574 4552
imp 4575 89
all 4576
imp 4577 89
spec 4570 0 4245
* 4034 0
+ 4326 4580
* 4034 254
+ 0 4582
= 4581 4583
spec 4576 254 4245
= 4574 1
= 4548 1
* 4034 117
+ 4588 17
+ 4589 896
* 4119 132
+ 4591 117
+ 4592 894
= 4593 1
+ 17 896
+ 4588 4595
+ 117 894
+ 4591 4597
= 4598 1
+ 4588 4034
+ 4591 4119
= 4601 1
* 117 894
+ 894 894
+ 894 4604
+ 894 4605
+ 4603 4606
+ 4603 4607
+ 4603 4608
+ 4603 4609
* 4119 707
+ 0 4611
= 1 4612
= 4612 1
+ 0 4610
spec 3 4610 4245
= 4612 2
= 4611 1
+ 51 117
* 4606 4619
+ 1206 1206
+ 1206 4621
+ 1206 4622
+ 51 132
* 4623 4624
= 4625 1
+ 4603 894
+ 4603 4605
+ 4603 4628
+ 4603 4629
+ 4627 4630
* 132 1206
+ 4632 1206
+ 4632 4622
+ 4632 4634
+ 4632 4635
+ 4633 4636
= 4637 1
+ 894 4630
+ 4603 4639
+ 1206 4636
+ 4632 4641
+ 4632 1
= 4642 4643
= 4641 1
+ 894 4629
+ 4603 4646
+ 1206 4635
+ 4632 4648
= 4649 4643
= 4648 1
+ 894 4628
+ 4603 4652
+ 1206 4634
+ 4632 4654
= 4655 4643
+ 1206 4643
+ 1206 1
+ 4632 4658
= 4657 4659
+ 1204 8
+ 1204 1
+ 5 4662
= 4661 4663
all 4664
spec 34 894 4245
spec 4665 4603 4666
spec 4660 4605 4667
refl 4653
law 4669
subst 4656 4652 4607 4668 4670
spec 4660 4628 4667
subst 4651 4653 4608 4671 4672
refl 4647
law 4674
subst 4650 4646 4608 4673 4675
spec 4660 4629 4667
subst 4645 4647 4609 4676 4677
refl 4640
law 4679
subst 4644 4639 4609 4678 4680
+ 4633 1
= 4682 4659
* 283 1204
+ 4684 5
+ 4685 1
+ 4684 8
= 4686 4687
all 4688
spec 23 4603 4245
spec 4689 894 4690
spec 4683 4630 4691
subst 4638 4640 4610 4681 4692
* 894 4619
* 4605 4619
+ 4694 4695
* 1206 4624
* 4622 4624
+ 4697 4698
= 4699 1
+ 4627 4695
+ 4633 4698
= 4702 4682
= 4698 1
+ 4603 4604
+ 4603 4705
+ 4627 4706
+ 4632 4621
+ 4632 4708
+ 4633 4709
= 4710 1
+ 894 4706
+ 4603 4712
+ 1206 4709
+ 4632 4714
= 4715 4643
= 4714 1
+ 894 4705
+ 4603 4718
+ 1206 4708
+ 4632 4720
= 4721 4643
spec 4660 4604 4667
refl 4719
law 4724
subst 4722 4718 4628 4723 4725
spec 4660 4705 4667
subst 4717 4719 4629 4726 4727
refl 4713
law 4729
subst 4716 4712 4629 4728 4730
spec 4683 4706 4691
subst 4711 4713 4630 4731 4732
* 4604 4619
+ 4694 4734
* 4621 4624
+ 4697 4736
= 4737 1
+ 4627 4734
+ 4633 4736
= 4740 4682
= 4736 1
+ 4627 4627
+ 4633 4633
= 4744 1
+ 894 4627
+ 4603 4746
+ 1206 4633
+ 4632 4748
= 4749 4643
spec 4660 894 4667
refl 4747
law 4752
subst 4750 4746 4705 4751 4753
spec 4683 4627 4691
subst 4745 4747 4706 4754 4755
+ 4694 4694
+ 4697 4697
= 4758 1
+ 4627 4694
+ 4633 4697
= 4761 4682
= 4697 1
+ 894 4603
+ 1 1206
= 4658 4765
spec 15 894 4245
spec 4766 4603 4767
* 894 51
* 894 117
+ 4769 4770
* 1206 51
* 1206 132
+ 4772 4773
= 4774 1
+ 894 4770
+ 1206 4773
= 4777 4658
* 1206 1
* 1 1206
= 4779 4780
spec 66 894 4245
spec 4781 117 4782
refl 4776
law 4784
subst 4778 4770 4603 4783 4785
+ 1 4773
= 4774 4787
spec 53 894 4245
refl 4771
law 4790
subst 4788 4769 894 4789 4791
subst 4775 4776 4764 4786 4792
* 1206 238
+ 4772 4779
= 4794 4795
* 1204 8
* 1204 1
+ 1535 4798
= 4797 4799
all 4800
spec 74 894 4245
spec 4801 51 4802
spec 4796 117 4803
subst 4763 4771 4764 4793 4804
subst 4763 4764 4627 4768 4805
refl 4760
law 4807
subst 4762 4694 4627 4806 4808
+ 1 4697
= 4758 4810
refl 4757
law 4812
subst 4811 4694 4627 4806 4813
subst 4759 4760 4743 4809 4814
* 4621 1
+ 4779 4779
= 4816 4817
+ 1204 5
* 4819 1
+ 4798 59
= 4820 4821
all 4822
spec 80 894 4245
spec 4823 894 4824
spec 4818 4619 4825
subst 4742 4757 4743 4815 4826
subst 4742 4743 4706 4756 4827
refl 4739
law 4829
subst 4741 4734 4706 4828 4830
+ 1 4736
= 4737 4832
refl 4735
law 4834
subst 4833 4694 4627 4806 4835
subst 4738 4739 4707 4831 4836
* 4622 1
+ 4779 4816
= 4838 4839
spec 4823 4604 4824
spec 4840 4619 4841
subst 4704 4735 4707 4837 4842
subst 4704 4707 4630 4733 4843
refl 4701
law 4845
subst 4703 4695 4630 4844 4846
+ 1 4698
= 4699 4848
refl 4696
law 4850
subst 4849 4694 4627 4806 4851
subst 4700 4701 4631 4847 4852
* 4623 1
+ 4779 4838
= 4854 4855
spec 4823 4605 4824
spec 4856 4619 4857
subst 4626 4696 4631 4853 4858
subst 4626 4631 4610 4693 4859
* 4606 254
* 4623 707
= 4862 4854
= 707 1
+ 117 51
+ 1 132
= 133 4866
spec 15 117 4245
spec 4867 51 4868
+ 132 51
= 1 4870
= 4870 1
+ 117 0
s 4873
+ 132 0
s 4875
= 4876 198
add0 117
law 4878
refl 4874
law 4880
subst 4877 4873 117 4879 4881
addS 117 0
law 4883
subst 4872 4874 254 4882 4884
refl 4865
law 4886
subst 4871 4865 254 4885 4887
subst 4864 4865 4619 4869 4888
refl 4861
law 4890
subst 4863 254 4619 4889 4891
* 1 707
= 4611 4893
= 4119 1
+ 51 51
+ 51 4896
+ 51 4897
* 4898 894
* 4898 1206
= 4900 1
* 51 894
* 4897 894
+ 4902 4903
* 51 1206
* 4897 1206
+ 4905 4906
= 4907 1
+ 894 4903
+ 1206 4906
= 4910 4658
= 4906 1
* 4896 894
+ 4902 4913
* 4896 1206
+ 4905 4915
= 4916 1
+ 894 4913
+ 1206 4915
= 4919 4658
= 4915 1
+ 4902 4902
+ 4905 4905
= 4923 1
+ 894 4902
+ 1206 4905
= 4926 4658
spec 56 894 4245
refl 4925
law 4929
subst 4927 4902 894 4928 4930
+ 1 4905
= 4923 4932
refl 4922
law 4934
subst 4933 4902 894 4928 4935
subst 4924 4925 4604 4931 4936
* 4896 1
+ 55 55
= 4938 4939
+ 51 5
* 4941 1
+ 55 59
= 4942 4943
all 4944
spec 80 51 4245
spec 4945 51 4946
spec 4940 894 4947
subst 4921 4922 4604 4937 4948
refl 4918
law 4950
subst 4920 4913 4604 4949 4951
+ 1 4915
= 4916 4953
refl 4914
law 4955
subst 4954 4902 894 4928 4956
subst 4917 4918 4605 4952 4957
* 4897 1
+ 55 4938
= 4959 4960
spec 4945 4896 4946
spec 4961 894 4962
subst 4912 4914 4605 4958 4963
refl 4909
law 4965
subst 4911 4903 4605 4964 4966
+ 1 4906
= 4907 4968
refl 4904
law 4970
subst 4969 4902 894 4928 4971
subst 4908 4909 4606 4967 4972
* 4898 1
+ 55 4959
= 4974 4975
spec 4945 4897 4946
spec 4976 894 4977
subst 4901 4904 4606 4973 4978
= 4119 4780
= 3858 1
+ 4897 51
= 4982 1
+ 4896 51
+ 51 4984
= 4985 238
+ 4896 1
+ 51 238
= 4987 4988
+ 4941 1
+ 51 8
= 4990 4991
all 4992
spec 23 51 4245
spec 4993 51 4994
spec 4989 51 4995
refl 4985
law 4997
subst 4986 4984 4897 4996 4998
+ 4897 1
+ 51 4987
= 5000 5001
spec 4993 4896 4994
spec 5002 51 5003
subst 4983 4985 4898 4999 5004
s 4897
= 1 4982
+ 4897 0
s 5008
= 5009 198
add0 4897
law 5011
refl 5009
law 5013
subst 5010 5008 4897 5012 5014
addS 4897 0
law 5016
subst 4983 5009 5006 5015 5017
refl 4982
law 5019
subst 5007 4982 5006 5018 5020
= 3858 198
= 3857 1
s 4896
= 1 4984
= 4984 1
+ 4896 0
s 5027
= 5028 198
add0 4896
law 5030
refl 5028
law 5032
subst 5029 5027 4896 5031 5033
addS 4896 0
law 5035
subst 5026 5028 5024 5034 5036
refl 4984
law 5038
subst 5025 4984 5024 5037 5039
= 3857 198
= 1 4896
= 4896 1
+ 51 0
s 5044
= 5045 198
add0 51
law 5047
refl 5045
law 5049
subst 5046 5044 51 5048 5050
addS 51 0
law 5052
subst 5043 5045 221 5051 5053
refl 4896
law 5055
subst 5042 4896 221 5054 5056
refl 3857
law 5058
subst 5041 221 4896 5057 5059
subst 5023 5024 4984 5040 5060
subst 5023 4984 4897 4996 5061
refl 3858
law 5063
subst 5022 3857 4897 5062 5064
subst 4981 5006 4982 5021 5065
subst 4981 4982 4898 5005 5066
refl 4034
law 5068
subst 4980 3858 4898 5067 5069
subst 4895 4899 4606 4979 5070
refl 4582
law 5072
subst 4894 4034 4606 5071 5073
subst 4618 4861 4620 4892 5074
subst 4618 4620 4610 4860 5075
refl 4583
law 5077
subst 4617 4582 4610 5076 5078
subst 4614 4615 4610 4616 5079
subst 4613 4583 4610 5080 5078
+ 4603 4603
+ 4603 5082
+ 4603 5083
+ 5084 4606
+ 4632 4632
+ 4632 5086
+ 4632 5087
+ 5088 4623
= 5089 1
+ 5083 4606
+ 4603 5091
+ 5087 4623
+ 4632 5093
= 5094 4643
= 5093 1
+ 5082 4606
+ 4603 5097
+ 5086 4623
+ 4632 5099
= 5100 4643
+ 5086 1
+ 4632 4643
= 5102 5103
spec 4689 4603 4690
spec 5104 4606 5105
refl 5098
law 5107
subst 5101 5097 4608 5106 5108
+ 5087 1
+ 4632 5102
= 5110 5111
spec 4689 5082 4690
spec 5112 4606 5113
subst 5096 5098 4609 5109 5114
refl 5092
law 5116
subst 5095 5091 4609 5115 5117
+ 5088 1
+ 4632 5110
= 5119 5120
spec 4689 5083 4690
spec 5121 4606 5122
subst 5090 5092 4610 5118 5123
+ 5084 4034
+ 5088 4119
= 5126 5119
refl 5125
law 5128
subst 5127 4034 4606 5071 5129
+ 1 4119
= 4601 5131
= 4591 1
* 4606 117
* 4623 132
= 5135 1
* 4605 117
+ 4770 5137
* 4622 132
+ 4773 5139
= 5140 1
+ 4603 5137
+ 4632 5139
= 5143 4643
= 5139 1
* 4604 117
+ 4770 5146
* 4621 132
+ 4773 5148
= 5149 1
+ 4603 5146
+ 4632 5148
= 5152 4643
= 5148 1
+ 4770 4770
+ 4773 4773
= 5156 1
+ 4603 4770
+ 4632 4773
= 5159 4643
refl 5158
law 5161
subst 5160 4770 4603 4783 5162
= 5156 4787
refl 5155
law 5165
subst 5164 4770 4603 4783 5166
subst 5157 5158 5082 5163 5167
spec 4818 117 4825
subst 5154 5155 5082 5168 5169
refl 5151
law 5171
subst 5153 5146 5082 5170 5172
+ 1 5148
= 5149 5174
refl 5147
law 5176
subst 5175 4770 4603 4783 5177
subst 5150 5151 5083 5173 5178
spec 4840 117 4841
subst 5145 5147 5083 5179 5180
refl 5142
law 5182
subst 5144 5137 5083 5181 5183
+ 1 5139
= 5140 5185
refl 5138
law 5187
subst 5186 4770 4603 4783 5188
subst 5141 5142 5084 5184 5189
spec 4856 117 4857
subst 5136 5138 5084 5190 5191
* 1 132
= 4591 5193
refl 4588
law 5195
subst 5194 4034 4606 5071 5196
subst 5133 5134 5084 5192 5197
refl 4600
law 5199
subst 5132 4588 5084 5198 5200
subst 4602 5125 5085 5130 5201
subst 4602 5085 4610 5124 5202
subst 4602 4610 4583 5081 5203
+ 4591 1
= 5205 4601
= 1 4597
= 17 896
imp 5208 89
= 255 3164
imp 5210 89
all 5211
imp 5212 89
imp 5213 4377
all 5214
all 5215
all 5216
s 2030
* 5218 117
s 5219
= 2324 5220
imp 5221 89
all 5222
imp 5223 89
* 1 5220
+ 5225 889
= 132 5226
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 5224 5231
imp 5232 89
* 5218 5
s 5234
= 2341 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 293
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
imp 5248 89
imp 5233 5249
imp 5250 89
imp 5251 89
imp 5217 5252
imp 5253 89
imp 5254 89
imp 253 5255
imp 5256 89
imp 5257 89
imp 237 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
= 255 2686
imp 5273 89
all 5274
imp 5275 89
imp 5276 4377
all 5277
all 5278
all 5279
+ 2730 1
s 2032
* 5282 117
s 5283
= 5281 5284
imp 5285 89
all 5286
imp 5287 89
* 1 5284
+ 5289 1204
= 132 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 5288 5295
imp 5296 89
+ 2452 1
* 5282 5
s 5299
= 5298 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 1206
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
imp 5313 89
imp 5297 5314
imp 5315 89
imp 5316 89
imp 5280 5317
imp 5318 89
imp 5319 89
imp 253 5320
imp 5321 89
imp 5322 89
imp 237 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
all 5335
imp 5336 89
+ 896 2634
= 3951 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
= 118 4119
imp 5346 89
all 5347
imp 5348 89
+ 894 1
= 5350 1206
imp 5351 89
all 5352
imp 5353 89
= 238 894
imp 5355 89
all 5356
imp 5357 89
* 1204 1204
+ 1206 51
= 5359 5360
= 222 1533
imp 5362 89
all 5363
imp 5364 89
= 222 2032
imp 5366 89
all 5367
imp 5368 89
* 1533 1533
+ 1204 51
= 5370 5371
= 238 1206
imp 5373 89
all 5374
imp 5375 89
= 4658 1204
imp 5377 89
all 5378
imp 5379 89
= 133 4561
imp 5381 89
all 5382
imp 5383 89
+ 132 296
+ 894 4178
= 5385 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5213 4445
all 5394
all 5395
all 5396
+ 3208 1
= 5398 5220
imp 5399 89
all 5400
imp 5401 89
+ 5225 1533
= 132 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
= 5281 5235
imp 5411 89
all 5412
imp 5413 89
+ 5240 1204
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5422 89
imp 5410 5423
imp 5424 89
imp 5425 89
imp 5397 5426
imp 5427 89
imp 5428 89
imp 253 5429
imp 5430 89
imp 5431 89
imp 237 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
= 255 896
imp 5447 89
all 5448
imp 5449 89
imp 5450 4445
all 5451
all 5452
all 5453
* 1464 117
s 5455
= 1478 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 267
= 132 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
* 1464 5
s 5470
= 939 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 260
= 17 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
imp 5484 89
imp 5469 5485
imp 5486 89
imp 5487 89
imp 5454 5488
imp 5489 89
imp 5490 89
imp 253 5491
imp 5492 89
imp 5493 89
imp 237 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
all 5506
imp 5507 89
= 255 4340
imp 5509 89
all 5510
imp 5511 89
imp 5512 4445
all 5513
all 5514
all 5515
s 2281
* 5517 117
s 5518
= 2729 5519
imp 5520 89
all 5521
imp 5522 89
* 1 5519
+ 5524 896
= 132 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5523 5530
imp 5531 89
* 5517 5
s 5533
= 956 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 283
= 17 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5547 89
imp 5532 5548
imp 5549 89
imp 5550 89
imp 5516 5551
imp 5552 89
imp 5553 89
imp 253 5554
imp 5555 89
imp 5556 89
imp 237 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
= 117 894
imp 5572 89
= 4597 4119
imp 5573 5574
imp 5571 5575
imp 5508 5576
imp 5446 5577
imp 5393 5578
imp 5384 5579
imp 5380 5580
imp 5376 5581
imp 5372 5582
imp 5369 5583
= 222 2030
imp 5585 89
all 5586
imp 5587 89
* 2032 2032
+ 1533 51
= 5589 5590
= 238 1204
imp 5592 89
all 5593
imp 5594 89
= 4662 1533
imp 5596 89
all 5597
imp 5598 89
+ 283 1
= 5600 4024
imp 5601 89
all 5602
imp 5603 89
+ 1206 391
= 3990 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
* 4407 5
+ 4477 5613
s 5614
+ 5615 1
= 5616 302
imp 5617 89
all 5618
imp 5619 89
+ 307 5614
= 267 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5620 5626
imp 5627 89
imp 5628 4509
imp 5629 89
imp 292 5630
imp 276 5631
imp 5512 5632
all 5633
all 5634
all 5635
+ 5282 1
= 5637 5519
imp 5638 89
all 5639
imp 5640 89
+ 5524 2032
= 132 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
= 5398 5534
imp 5650 89
all 5651
imp 5652 89
+ 5539 1533
= 17 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5653 5659
imp 5660 89
imp 5661 89
imp 5649 5662
imp 5663 89
imp 5664 89
imp 5636 5665
imp 5666 89
imp 5667 89
imp 253 5668
imp 5669 89
imp 5670 89
imp 237 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 1203 5632
all 5686
all 5687
all 5688
imp 5689 1494
imp 5690 89
imp 5691 89
imp 253 5692
imp 5693 89
imp 5694 89
imp 237 5695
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
imp 5706 89
all 5707
imp 5708 89
= 255 4338
imp 5710 89
all 5711
imp 5712 89
imp 5713 5632
all 5714
all 5715
all 5716
s 2686
* 5718 117
s 5719
= 939 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 260
= 132 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
* 5718 5
s 5734
= 956 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 283
= 17 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
imp 5748 89
imp 5733 5749
imp 5750 89
imp 5751 89
imp 5717 5752
imp 5753 89
imp 5754 89
imp 253 5755
imp 5756 89
imp 5757 89
imp 237 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
= 132 1206
imp 5773 89
+ 132 1206
= 5775 4561
imp 5774 5776
imp 5772 5777
imp 5709 5778
imp 5685 5779
imp 5612 5780
imp 5604 5781
imp 5599 5782
imp 5595 5783
imp 5591 5784
imp 5588 5785
all 5786
= 222 2281
imp 5788 89
all 5789
imp 5790 89
* 2030 2030
+ 2032 51
= 5792 5793
= 238 1533
imp 5795 89
all 5796
imp 5797 89
+ 1533 1
= 5799 2032
imp 5800 89
all 5801
imp 5802 89
= 2951 4108
imp 5804 89
all 5805
imp 5806 89
+ 260 153
+ 1204 391
= 5808 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
v n25
* 17 5817
* 4476 5
+ 5818 5819
s 5820
+ 5821 1
= 5822 302
imp 5823 89
all 5824
imp 5825 89
+ 307 5820
= 267 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
* 5 5817
+ 17 5835
s 5836
+ 5837 1
= 5838 321
imp 5839 89
all 5840
imp 5841 89
+ 326 5836
= 283 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5842 5848
imp 5849 89
imp 5850 89
imp 5834 5851
imp 5852 89
imp 292 5853
imp 276 5854
imp 5713 5855
all 5856
all 5857
all 5858
+ 5218 1
= 5860 5720
imp 5861 89
all 5862
imp 5863 89
+ 5725 2030
= 132 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
= 5637 5735
imp 5873 89
all 5874
imp 5875 89
+ 5740 2032
= 17 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 5876 5882
imp 5883 89
imp 5884 89
imp 5872 5885
imp 5886 89
imp 5887 89
imp 5859 5888
imp 5889 89
imp 5890 89
imp 253 5891
imp 5892 89
imp 5893 89
imp 237 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
imp 1599 5855
all 5909
all 5910
all 5911
= 2341 1605
imp 5913 89
all 5914
imp 5915 89
+ 1610 293
= 132 5917
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
imp 5916 5922
imp 5923 89
imp 5924 2980
imp 5925 89
imp 5926 89
imp 5912 5927
imp 5928 89
imp 5929 89
imp 253 5930
imp 5931 89
imp 5932 89
imp 237 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
= 255 4407
imp 5948 89
all 5949
imp 5950 89
imp 5951 5855
all 5952
all 5953
all 5954
s 3164
* 5956 117
s 5957
= 939 5958
imp 5959 89
all 5960
imp 5961 89
* 1 5958
+ 5963 260
= 132 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
imp 5962 5969
imp 5970 89
* 5956 5
s 5972
= 956 5973
imp 5974 89
all 5975
imp 5976 89
* 1 5973
+ 5978 283
= 17 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5977 5984
imp 5985 89
imp 5986 89
imp 5971 5987
imp 5988 89
imp 5989 89
imp 5955 5990
imp 5991 89
imp 5992 89
imp 253 5993
imp 5994 89
imp 5995 89
imp 237 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
= 283 1204
imp 6011 89
+ 283 1204
= 6013 4024
imp 6012 6014
imp 6010 6015
imp 5947 6016
imp 5908 6017
imp 5816 6018
imp 5807 6019
imp 5803 6020
imp 5798 6021
imp 5794 6022
imp 5791 6023
all 6024
all 6025
= 222 2686
imp 6027 89
all 6028
imp 6029 89
* 2281 2281
+ 2030 51
= 6031 6032
= 238 2032
imp 6034 89
all 6035
imp 6036 89
+ 2032 1
= 6038 2030
imp 6039 89
all 6040
imp 6041 89
* 3858 2030
= 3549 6043
imp 6044 89
all 6045
imp 6046 89
+ 1533 391
= 3990 6048
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
v n26
* 17 6056
* 5817 5
+ 6057 6058
s 6059
+ 6060 1
= 6061 302
imp 6062 89
all 6063
imp 6064 89
+ 307 6059
= 267 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
* 5 6056
+ 17 6074
s 6075
+ 6076 1
= 6077 321
imp 6078 89
all 6079
imp 6080 89
+ 326 6075
= 283 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 6089 89
imp 6073 6090
imp 6091 89
imp 292 6092
imp 276 6093
imp 5951 6094
all 6095
all 6096
all 6097
+ 5517 1
= 6099 5958
imp 6100 89
all 6101
imp 6102 89
+ 5963 2281
= 132 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6103 6109
imp 6110 89
= 5860 5973
imp 6112 89
all 6113
imp 6114 89
+ 5978 2030
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 89
imp 6111 6124
imp 6125 89
imp 6126 89
imp 6098 6127
imp 6128 89
imp 6129 89
imp 253 6130
imp 6131 89
imp 6132 89
imp 237 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 2280 6094
all 6148
all 6149
all 6150
imp 6151 3650
imp 6152 89
imp 6153 89
imp 253 6154
imp 6155 89
imp 6156 89
imp 237 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
= 255 4476
imp 6172 89
all 6173
imp 6174 89
imp 6175 6094
all 6176
all 6177
all 6178
s 4340
* 6180 117
s 6181
= 939 6182
imp 6183 89
all 6184
imp 6185 89
* 1 6182
+ 6187 260
= 132 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6186 6193
imp 6194 89
* 6180 5
s 6196
= 956 6197
imp 6198 89
all 6199
imp 6200 89
* 1 6197
+ 6202 283
= 17 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 6201 6208
imp 6209 89
imp 6210 89
imp 6195 6211
imp 6212 89
imp 6213 89
imp 6179 6214
imp 6215 89
imp 6216 89
imp 253 6217
imp 6218 89
imp 6219 89
imp 237 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
= 260 1533
imp 6235 89
+ 260 1533
= 6237 4108
imp 6236 6238
imp 6234 6239
imp 6171 6240
imp 6147 6241
imp 6055 6242
imp 6047 6243
imp 6042 6244
imp 6037 6245
imp 6033 6246
imp 6030 6247
all 6248
all 6249
all 6250
= 222 3164
imp 6252 89
all 6253
imp 6254 89
* 2686 2686
+ 2281 51
= 6256 6257
= 238 2030
imp 6259 89
all 6260
imp 6261 89
+ 2030 1
= 6263 2281
imp 6264 89
all 6265
imp 6266 89
* 3858 2281
= 3544 6268
imp 6269 89
all 6270
imp 6271 89
+ 2032 391
= 3990 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
v n27
* 17 6281
* 6056 5
+ 6282 6283
s 6284
+ 6285 1
= 6286 302
imp 6287 89
all 6288
imp 6289 89
+ 307 6284
= 267 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 6290 6296
imp 6297 89
* 5 6281
+ 17 6299
s 6300
+ 6301 1
= 6302 321
imp 6303 89
all 6304
imp 6305 89
+ 326 6300
= 283 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
imp 6306 6312
imp 6313 89
imp 6314 89
imp 6298 6315
imp 6316 89
imp 292 6317
imp 276 6318
imp 6175 6319
all 6320
all 6321
all 6322
+ 5718 1
= 6324 6182
imp 6325 89
all 6326
imp 6327 89
+ 6187 2686
= 132 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6328 6334
imp 6335 89
= 2341 6197
imp 6337 89
all 6338
imp 6339 89
+ 6202 293
= 17 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6340 6346
imp 6347 89
imp 6348 89
imp 6336 6349
imp 6350 89
imp 6351 89
imp 6323 6352
imp 6353 89
imp 6354 89
imp 253 6355
imp 6356 89
imp 6357 89
imp 237 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 2384 6319
all 6373
all 6374
all 6375
imp 6376 2423
imp 6377 89
imp 6378 89
imp 253 6379
imp 6380 89
imp 6381 89
imp 237 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
= 255 5817
imp 6397 89
all 6398
imp 6399 89
imp 6400 6319
all 6401
all 6402
all 6403
s 4338
* 6405 117
s 6406
= 939 6407
imp 6408 89
all 6409
imp 6410 89
* 1 6407
+ 6412 260
= 132 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6411 6418
imp 6419 89
* 6405 5
s 6421
= 956 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 283
= 17 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
imp 6435 89
imp 6420 6436
imp 6437 89
imp 6438 89
imp 6404 6439
imp 6440 89
imp 6441 89
imp 253 6442
imp 6443 89
imp 6444 89
imp 237 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
= 267 2032
imp 6460 89
+ 267 2032
= 6462 6043
imp 6461 6463
imp 6459 6464
imp 6396 6465
imp 6372 6466
imp 6280 6467
imp 6272 6468
imp 6267 6469
imp 6262 6470
imp 6258 6471
imp 6255 6472
all 6473
all 6474
all 6475
all 6476
= 222 4340
imp 6478 89
all 6479
imp 6480 89
* 3164 3164
+ 2686 51
= 6482 6483
= 238 2281
imp 6485 89
all 6486
imp 6487 89
+ 2281 1
= 6489 2686
imp 6490 89
all 6491
imp 6492 89
* 3858 2686
= 4297 6494
imp 6495 89
all 6496
imp 6497 89
v n28
* 17 6499
* 6281 5
+ 6500 6501
s 6502
+ 6503 1
= 6504 302
imp 6505 89
all 6506
imp 6507 89
+ 307 6502
= 267 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
* 5 6499
+ 17 6517
s 6518
+ 6519 1
= 6520 321
imp 6521 89
all 6522
imp 6523 89
+ 326 6518
= 283 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6524 6530
imp 6531 89
imp 6532 89
imp 6516 6533
imp 6534 89
imp 292 6535
imp 276 6536
imp 6400 6537
all 6538
all 6539
all 6540
= 2324 6407
imp 6542 89
all 6543
imp 6544 89
+ 6412 889
= 132 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6545 6551
imp 6552 89
= 2341 6422
imp 6554 89
all 6555
imp 6556 89
+ 6427 293
= 17 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6557 6563
imp 6564 89
imp 6565 89
imp 6553 6566
imp 6567 89
imp 6568 89
imp 6541 6569
imp 6570 89
imp 6571 89
imp 253 6572
imp 6573 89
imp 6574 89
imp 237 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 2447 6537
all 6590
all 6591
all 6592
imp 6593 3346
imp 6594 89
imp 6595 89
imp 253 6596
imp 6597 89
imp 6598 89
imp 237 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
= 255 6056
imp 6614 89
all 6615
imp 6616 89
imp 6617 6537
all 6618
all 6619
all 6620
s 4407
* 6622 117
s 6623
= 939 6624
imp 6625 89
all 6626
imp 6627 89
* 1 6624
+ 6629 260
= 132 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6628 6635
imp 6636 89
* 6622 5
s 6638
= 956 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 283
= 17 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6652 89
imp 6637 6653
imp 6654 89
imp 6655 89
imp 6621 6656
imp 6657 89
imp 6658 89
imp 253 6659
imp 6660 89
imp 6661 89
imp 237 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
= 295 2030
imp 6677 89
+ 295 2030
= 6679 6268
imp 6678 6680
imp 6676 6681
imp 6613 6682
imp 6589 6683
imp 3998 6684
imp 6498 6685
imp 6493 6686
imp 6488 6687
imp 6484 6688
imp 6481 6689
all 6690
all 6691
all 6692
all 6693
all 6694
= 222 4338
imp 6696 89
all 6697
imp 6698 89
* 4340 4340
+ 3164 51
= 6700 6701
= 238 2686
imp 6703 89
all 6704
imp 6705 89
+ 2686 1
= 6707 3164
imp 6708 89
all 6709
imp 6710 89
* 3858 3164
= 3549 6712
imp 6713 89
all 6714
imp 6715 89
v n29
* 17 6717
* 6499 5
+ 6718 6719
s 6720
+ 6721 1
= 6722 302
imp 6723 89
all 6724
imp 6725 89
+ 307 6720
= 267 6727
imp 6728 89
all 6729
imp 6730 89
imp 6731 89
imp 6726 6732
imp 6733 89
* 5 6717
+ 17 6735
s 6736
+ 6737 1
= 6738 321
imp 6739 89
all 6740
imp 6741 89
+ 326 6736
= 283 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6742 6748
imp 6749 89
imp 6750 89
imp 6734 6751
imp 6752 89
imp 292 6753
imp 276 6754
imp 6617 6755
all 6756
all 6757
all 6758
= 2324 6624
imp 6760 89
all 6761
imp 6762 89
+ 6629 889
= 132 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6763 6769
imp 6770 89
= 2341 6639
imp 6772 89
all 6773
imp 6774 89
+ 6644 293
= 17 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6775 6781
imp 6782 89
imp 6783 89
imp 6771 6784
imp 6785 89
imp 6786 89
imp 6759 6787
imp 6788 89
imp 6789 89
imp 253 6790
imp 6791 89
imp 6792 89
imp 237 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 2280 6755
all 6808
all 6809
all 6810
imp 6811 3650
imp 6812 89
imp 6813 89
imp 253 6814
imp 6815 89
imp 6816 89
imp 237 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
= 255 6281
imp 6832 89
all 6833
imp 6834 89
imp 6835 6755
all 6836
all 6837
all 6838
s 4476
* 6840 117
s 6841
= 939 6842
imp 6843 89
all 6844
imp 6845 89
* 1 6842
+ 6847 260
= 132 6848
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
imp 6846 6853
imp 6854 89
* 6840 5
s 6856
= 956 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 283
= 17 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
imp 6870 89
imp 6855 6871
imp 6872 89
imp 6873 89
imp 6839 6874
imp 6875 89
imp 6876 89
imp 253 6877
imp 6878 89
imp 6879 89
imp 237 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
= 260 2281
imp 6895 89
+ 260 2281
= 6897 6494
imp 6896 6898
imp 6894 6899
imp 6831 6900
imp 6807 6901
imp 3998 6902
imp 6716 6903
imp 6711 6904
imp 6706 6905
imp 6702 6906
imp 6699 6907
all 6908
all 6909
all 6910
all 6911
all 6912
all 6913
= 222 4407
imp 6915 89
all 6916
imp 6917 89
* 4338 4338
+ 4340 51
= 6919 6920
= 3544 4340
imp 6922 89
all 6923
imp 6924 89
* 3858 4340
= 3549 6926
imp 6927 89
all 6928
imp 6929 89
v n30
* 17 6931
* 6717 5
+ 6932 6933
s 6934
+ 6935 1
= 6936 302
imp 6937 89
all 6938
imp 6939 89
+ 307 6934
= 267 6941
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6940 6946
imp 6947 89
* 5 6931
+ 17 6949
s 6950
+ 6951 1
= 6952 321
imp 6953 89
all 6954
imp 6955 89
+ 326 6950
= 283 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6956 6962
imp 6963 89
imp 6964 89
imp 6948 6965
imp 6966 89
imp 292 6967
imp 276 6968
imp 2384 6969
all 6970
all 6971
all 6972
imp 6973 3602
imp 6974 89
imp 6975 89
imp 253 6976
imp 6977 89
imp 6978 89
imp 237 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 2280 6969
all 6994
all 6995
all 6996
imp 6997 3650
imp 6998 89
imp 6999 89
imp 253 7000
imp 7001 89
imp 7002 89
imp 237 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
= 255 6499
imp 7018 89
all 7019
imp 7020 89
imp 7021 6969
all 7022
all 7023
all 7024
s 5817
* 7026 117
s 7027
= 939 7028
imp 7029 89
all 7030
imp 7031 89
* 1 7028
+ 7033 260
= 132 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7032 7039
imp 7040 89
* 7026 5
s 7042
= 956 7043
imp 7044 89
all 7045
imp 7046 89
* 1 7043
+ 7048 283
= 17 7049
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
imp 7047 7054
imp 7055 89
imp 7056 89
imp 7041 7057
imp 7058 89
imp 7059 89
imp 7025 7060
imp 7061 89
imp 7062 89
imp 253 7063
imp 7064 89
imp 7065 89
imp 237 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
= 2275 6712
imp 4000 7081
imp 7080 7082
imp 7017 7083
imp 6993 7084
imp 3998 7085
imp 6930 7086
imp 6925 7087
imp 3981 7088
imp 6921 7089
imp 6918 7090
all 7091
all 7092
all 7093
all 7094
all 7095
all 7096
all 7097
= 222 4476
imp 7099 89
all 7100
imp 7101 89
* 4407 4407
+ 4338 51
= 7103 7104
v n31
* 17 7106
* 6931 5
+ 7107 7108
s 7109
+ 7110 1
= 7111 302
imp 7112 89
all 7113
imp 7114 89
+ 307 7109
= 267 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
* 5 7106
+ 17 7124
s 7125
+ 7126 1
= 7127 321
imp 7128 89
all 7129
imp 7130 89
+ 326 7125
= 283 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 7123 7140
imp 7141 89
imp 292 7142
imp 276 7143
imp 2384 7144
all 7145
all 7146
all 7147
imp 7148 3602
imp 7149 89
imp 7150 89
imp 253 7151
imp 7152 89
imp 7153 89
imp 237 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 2280 7144
all 7169
all 7170
all 7171
imp 7172 3650
imp 7173 89
imp 7174 89
imp 253 7175
imp 7176 89
imp 7177 89
imp 237 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 2447 7144
all 7193
all 7194
all 7195
imp 7196 2486
imp 7197 89
imp 7198 89
imp 253 7199
imp 7200 89
imp 7201 89
imp 237 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 4003
imp 7192 7217
imp 7168 7218
imp 3998 7219
imp 3989 7220
imp 3985 7221
imp 3981 7222
imp 7105 7223
imp 7102 7224
all 7225
all 7226
all 7227
all 7228
all 7229
all 7230
all 7231
all 7232
= 222 5817
imp 7234 89
all 7235
imp 7236 89
* 4476 4476
= 7238 2273
v n32
* 17 7240
+ 7241 2283
s 7242
+ 7243 1
= 7244 302
imp 7245 89
all 7246
imp 7247 89
+ 307 7242
= 267 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7248 7254
imp 7255 89
* 5 7240
+ 17 7257
s 7258
+ 7259 1
= 7260 321
imp 7261 89
all 7262
imp 7263 89
+ 326 7258
= 283 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
imp 7264 7270
imp 7271 89
imp 7272 89
imp 7256 7273
imp 7274 89
imp 292 7275
imp 276 7276
imp 2384 7277
all 7278
all 7279
all 7280
imp 7281 3602
imp 7282 89
imp 7283 89
imp 253 7284
imp 7285 89
imp 7286 89
imp 237 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 2280 7277
all 7302
all 7303
all 7304
imp 7305 3650
imp 7306 89
imp 7307 89
imp 253 7308
imp 7309 89
imp 7310 89
imp 237 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 2447 7277
all 7326
all 7327
all 7328
imp 7329 2486
imp 7330 89
imp 7331 89
imp 253 7332
imp 7333 89
imp 7334 89
imp 237 7335
imp 7336 89
imp 7337 89
all 7338
imp 7339 89
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
all 7344
imp 7345 89
imp 7346 89
all 7347
imp 7348 89
imp 7349 4003
imp 7325 7350
imp 7301 7351
imp 3998 7352
imp 3989 7353
imp 3985 7354
imp 3981 7355
imp 7239 7356
imp 7237 7357
all 7358
all 7359
all 7360
all 7361
all 7362
all 7363
all 7364
all 7365
all 7366
spec 4022 1204 4245
spec 7367 1206 7368
spec 7233 894 7369
spec 7098 896 7370
spec 6914 17 7371
spec 6695 293 7372
spec 6477 295 7373
spec 6251 5 7374
spec 6026 1 7375
spec 5787 283 7376
spec 5584 132 7377
mp 5365 7378 4245
mp 5361 7379 4245
mp 5358 7380 4245
mp 5354 7381 4245
= 255 4119
imp 7383 89
all 7384
imp 7385 89
= 118 254
imp 7387 89
all 7388
imp 7389 89
= 133 707
imp 7391 89
all 7392
imp 7393 89
= 708 5
imp 7395 89
all 7396
imp 7397 89
imp 7398 769
imp 7394 7399
= 5600 17
imp 7401 89
all 7402
imp 7403 89
= 5600 5
imp 7405 89
all 7406
imp 7407 89
imp 113 7408
imp 7404 7409
all 7410
spec 130 17 4245
spec 7411 173 7412
spec 7400 4034 7413
spec 107 17 4245
mp 7390 7414 7415
mp 7386 7416 4245
mp 5349 7382 7417
+ 293 2632
= 7419 5338
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
+ 293 2634
= 3951 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
+ 889 4178
= 5385 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
+ 889 296
+ 17 4178
= 7443 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
= 5385 7444
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7451 7458
imp 7442 7459
* 293 5
+ 283 7461
+ 117 2507
= 7462 7463
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
all 7468
imp 7469 89
+ 117 7461
+ 17 2507
= 7471 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
= 7462 7472
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7479 7486
imp 7470 7487
all 7488
+ 132 1329
* 889 1
+ 117 7491
= 7490 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
+ 117 1329
+ 17 7491
= 7500 7501
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
= 7490 7501
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7508 7515
imp 7499 7516
all 7517
all 7518
spec 1868 283 4245
spec 7519 5 7520
spec 7489 267 7521
spec 7460 293 7522
+ 117 2634
= 7419 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
+ 17 296
= 7532 7435
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7451 7539
+ 17 7461
= 7541 7463
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7479 7548
all 7549
spec 1795 283 4245
spec 7550 267 7551
spec 7540 5 7552
* 6712 896
+ 889 7554
= 255 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 4377
all 7560
all 7561
all 7562
* 6043 295
+ 267 7564
s 7565
* 7566 117
s 7567
= 3207 7568
imp 7569 89
all 7570
imp 7571 89
* 1 7568
+ 7573 894
= 132 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7572 7579
imp 7580 89
* 7566 5
s 7582
= 2729 7583
imp 7584 89
all 7585
imp 7586 89
* 1 7583
+ 7588 896
= 17 7589
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
imp 7587 7594
imp 7595 89
imp 7596 89
imp 7581 7597
imp 7598 89
imp 7599 89
imp 7563 7600
imp 7601 89
imp 7602 89
imp 253 7603
imp 7604 89
imp 7605 89
imp 237 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
* 6926 894
+ 896 7621
= 255 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 4445
all 7627
all 7628
all 7629
* 6268 293
+ 295 7631
s 7632
* 7633 117
s 7634
= 5298 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 1206
= 132 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
* 7633 5
s 7649
= 956 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 283
= 17 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
imp 7663 89
imp 7648 7664
imp 7665 89
imp 7666 89
imp 7630 7667
imp 7668 89
imp 7669 89
imp 253 7670
imp 7671 89
imp 7672 89
imp 237 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
+ 132 4178
= 7443 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7687 7695
* 3858 4338
* 7697 1206
+ 894 7698
= 255 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 5632
all 7704
all 7705
all 7706
* 6494 889
+ 293 7708
s 7709
* 7710 117
s 7711
= 939 7712
imp 7713 89
all 7714
imp 7715 89
* 1 7712
+ 7717 260
= 132 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7716 7723
imp 7724 89
* 7710 5
s 7726
= 956 7727
imp 7728 89
all 7729
imp 7730 89
* 1 7727
+ 7732 283
= 17 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7731 7738
imp 7739 89
imp 7740 89
imp 7725 7741
imp 7742 89
imp 7743 89
imp 7707 7744
imp 7745 89
imp 7746 89
imp 253 7747
imp 7748 89
imp 7749 89
imp 237 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
+ 283 2507
= 7471 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7764 7772
all 7773
* 3858 4407
* 7775 889
+ 1206 7776
= 255 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 5855
all 7782
all 7783
all 7784
* 6712 267
+ 889 7786
s 7787
* 7788 117
s 7789
= 939 7790
imp 7791 89
all 7792
imp 7793 89
* 1 7790
+ 7795 260
= 132 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7794 7801
imp 7802 89
* 7788 5
s 7804
= 956 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 283
= 17 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
imp 7818 89
imp 7803 7819
imp 7820 89
imp 7821 89
imp 7785 7822
imp 7823 89
imp 7824 89
imp 253 7825
imp 7826 89
imp 7827 89
imp 237 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
+ 260 7491
= 7500 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 7842 7850
all 7851
all 7852
= 2324 5534
imp 7854 89
all 7855
imp 7856 89
+ 5539 889
= 17 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
imp 7865 89
imp 5532 7866
imp 7867 89
imp 7868 89
imp 5516 7869
imp 7870 89
imp 7871 89
imp 253 7872
imp 7873 89
imp 7874 89
imp 237 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
= 956 5471
imp 7890 89
all 7891
imp 7892 89
+ 5476 283
= 17 7894
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 7893 7899
imp 7900 89
imp 7901 89
imp 5469 7902
imp 7903 89
imp 7904 89
imp 5454 7905
imp 7906 89
imp 7907 89
imp 253 7908
imp 7909 89
imp 7910 89
imp 237 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
* 3858 4476
* 7926 889
+ 1204 7927
= 255 7928
imp 7929 89
all 7930
imp 7931 89
imp 7932 6094
all 7933
all 7934
all 7935
* 6926 267
+ 896 7937
s 7938
* 7939 117
s 7940
= 939 7941
imp 7942 89
all 7943
imp 7944 89
* 1 7941
+ 7946 260
= 132 7947
imp 7948 89
all 7949
imp 7950 89
imp 7951 89
imp 7945 7952
imp 7953 89
* 7939 5
s 7955
= 956 7956
imp 7957 89
all 7958
imp 7959 89
* 1 7956
+ 7961 283
= 17 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7960 7967
imp 7968 89
imp 7969 89
imp 7954 7970
imp 7971 89
imp 7972 89
imp 7936 7973
imp 7974 89
imp 7975 89
imp 253 7976
imp 7977 89
imp 7978 89
imp 237 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
+ 117 897
* 896 1
+ 267 7995
= 7994 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 7993 8003
all 8004
all 8005
all 8006
imp 7925 8007
imp 7889 8008
imp 5372 8009
= 3207 5720
imp 8011 89
all 8012
imp 8013 89
+ 5725 894
= 132 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8014 8020
imp 8021 89
= 2729 5735
imp 8023 89
all 8024
imp 8025 89
+ 5740 896
= 17 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 8026 8032
imp 8033 89
imp 8034 89
imp 8022 8035
imp 8036 89
imp 8037 89
imp 5717 8038
imp 8039 89
imp 8040 89
imp 253 8041
imp 8042 89
imp 8043 89
imp 237 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
imp 5689 1282
imp 8059 89
imp 8060 89
imp 253 8061
imp 8062 89
imp 8063 89
imp 237 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
* 3858 5817
* 8079 889
+ 1533 8080
= 255 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 6319
all 8086
all 8087
all 8088
* 7697 267
+ 894 8090
s 8091
* 8092 117
s 8093
= 939 8094
imp 8095 89
all 8096
imp 8097 89
* 1 8094
+ 8099 260
= 132 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8098 8105
imp 8106 89
* 8092 5
s 8108
= 956 8109
imp 8110 89
all 8111
imp 8112 89
* 1 8109
+ 8114 283
= 17 8115
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8113 8120
imp 8121 89
imp 8122 89
imp 8107 8123
imp 8124 89
imp 8125 89
imp 8089 8126
imp 8127 89
imp 8128 89
imp 253 8129
imp 8130 89
imp 8131 89
imp 237 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
* 894 5
+ 117 8147
* 894 1
+ 260 8149
= 8148 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
all 8155
imp 8156 89
imp 8146 8157
all 8158
all 8159
all 8160
imp 8078 8161
imp 8058 8162
imp 5591 8163
all 8164
= 5298 5958
imp 8166 89
all 8167
imp 8168 89
+ 5963 1206
= 132 8170
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 8169 8175
imp 8176 89
= 1478 5973
imp 8178 89
all 8179
imp 8180 89
+ 5978 267
= 17 8182
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 8181 8187
imp 8188 89
imp 8189 89
imp 8177 8190
imp 8191 89
imp 8192 89
imp 5955 8193
imp 8194 89
imp 8195 89
imp 253 8196
imp 8197 89
imp 8198 89
imp 237 8199
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 5912 1637
imp 8214 89
imp 8215 89
imp 253 8216
imp 8217 89
imp 8218 89
imp 237 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
* 3858 6056
* 8234 889
+ 2032 8235
= 255 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 6537
all 8241
all 8242
all 8243
* 7775 267
+ 1206 8245
s 8246
* 8247 117
s 8248
= 939 8249
imp 8250 89
all 8251
imp 8252 89
* 1 8249
+ 8254 260
= 132 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8253 8260
imp 8261 89
* 8247 5
s 8263
= 956 8264
imp 8265 89
all 8266
imp 8267 89
* 1 8264
+ 8269 283
= 17 8270
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 8268 8275
imp 8276 89
imp 8277 89
imp 8262 8278
imp 8279 89
imp 8280 89
imp 8244 8281
imp 8282 89
imp 8283 89
imp 253 8284
imp 8285 89
imp 8286 89
imp 237 8287
imp 8288 89
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
+ 117 1207
+ 260 4779
= 8302 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
all 8308
imp 8309 89
imp 8301 8310
all 8311
all 8312
all 8313
imp 8233 8314
imp 8213 8315
imp 5794 8316
all 8317
all 8318
= 1465 6182
imp 8320 89
all 8321
imp 8322 89
+ 6187 295
= 132 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8323 8329
imp 8330 89
= 1478 6197
imp 8332 89
all 8333
imp 8334 89
+ 6202 267
= 17 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
imp 8343 89
imp 8331 8344
imp 8345 89
imp 8346 89
imp 6179 8347
imp 8348 89
imp 8349 89
imp 253 8350
imp 8351 89
imp 8352 89
imp 237 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
imp 6151 2610
imp 8368 89
imp 8369 89
imp 253 8370
imp 8371 89
imp 8372 89
imp 237 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
* 3858 6281
* 8388 889
+ 2030 8389
= 255 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 6755
all 8395
all 8396
all 8397
* 7926 267
+ 1204 8399
s 8400
* 8401 117
s 8402
= 939 8403
imp 8404 89
all 8405
imp 8406 89
* 1 8403
+ 8408 260
= 132 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8407 8414
imp 8415 89
* 8401 5
s 8417
= 956 8418
imp 8419 89
all 8420
imp 8421 89
* 1 8418
+ 8423 283
= 17 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8422 8429
imp 8430 89
imp 8431 89
imp 8416 8432
imp 8433 89
imp 8434 89
imp 8398 8435
imp 8436 89
imp 8437 89
imp 253 8438
imp 8439 89
imp 8440 89
imp 237 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 4186
all 8456
all 8457
all 8458
imp 8387 8459
imp 8367 8460
imp 6033 8461
all 8462
all 8463
all 8464
= 1465 6407
imp 8466 89
all 8467
imp 8468 89
+ 6412 295
= 132 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8469 8475
imp 8476 89
= 1478 6422
imp 8478 89
all 8479
imp 8480 89
+ 6427 267
= 17 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8481 8487
imp 8488 89
imp 8489 89
imp 8477 8490
imp 8491 89
imp 8492 89
imp 6404 8493
imp 8494 89
imp 8495 89
imp 253 8496
imp 8497 89
imp 8498 89
imp 237 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
imp 1203 6319
all 8514
all 8515
all 8516
imp 8517 1282
imp 8518 89
imp 8519 89
imp 253 8520
imp 8521 89
imp 8522 89
imp 237 8523
imp 8524 89
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
all 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
* 3858 6499
* 8538 889
+ 1533 8539
= 255 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 6969
all 8545
all 8546
all 8547
* 8079 267
+ 894 8549
s 8550
* 8551 117
s 8552
= 939 8553
imp 8554 89
all 8555
imp 8556 89
* 1 8553
+ 8558 260
= 132 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8557 8564
imp 8565 89
* 8551 5
s 8567
= 956 8568
imp 8569 89
all 8570
imp 8571 89
* 1 8568
+ 8573 283
= 17 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8572 8579
imp 8580 89
imp 8581 89
imp 8566 8582
imp 8583 89
imp 8584 89
imp 8548 8585
imp 8586 89
imp 8587 89
imp 253 8588
imp 8589 89
imp 8590 89
imp 237 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 4186
all 8606
all 8607
all 8608
imp 8537 8609
imp 8513 8610
imp 6258 8611
all 8612
all 8613
all 8614
all 8615
imp 1599 6537
all 8617
all 8618
all 8619
imp 8620 2983
imp 8621 89
imp 8622 89
imp 253 8623
imp 8624 89
imp 8625 89
imp 237 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
all 8638
imp 8639 89
imp 1203 6537
all 8641
all 8642
all 8643
imp 8644 1282
imp 8645 89
imp 8646 89
imp 253 8647
imp 8648 89
imp 8649 89
imp 237 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 4114 7144
all 8665
all 8666
all 8667
imp 8668 4156
imp 8669 89
imp 8670 89
imp 253 8671
imp 8672 89
imp 8673 89
imp 237 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 4186
all 8689
all 8690
all 8691
imp 8664 8692
imp 8640 8693
imp 6484 8694
all 8695
all 8696
all 8697
all 8698
all 8699
= 6700 4106
+ 6718 1535
s 8702
+ 8703 1
= 8704 302
imp 8705 89
all 8706
imp 8707 89
+ 307 8702
= 267 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8708 8714
imp 8715 89
imp 8716 6751
imp 8717 89
imp 292 8718
imp 276 8719
imp 1599 8720
all 8721
all 8722
all 8723
imp 8724 2983
imp 8725 89
imp 8726 89
imp 253 8727
imp 8728 89
imp 8729 89
imp 237 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 1203 8720
all 8745
all 8746
all 8747
imp 8748 1282
imp 8749 89
imp 8750 89
imp 253 8751
imp 8752 89
imp 8753 89
imp 237 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 4114 7277
all 8769
all 8770
all 8771
imp 8772 4156
imp 8773 89
imp 8774 89
imp 253 8775
imp 8776 89
imp 8777 89
imp 237 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 4186
all 8793
all 8794
all 8795
imp 8768 8796
imp 8744 8797
imp 8701 8798
all 8799
all 8800
all 8801
all 8802
all 8803
all 8804
spec 4200 1204 4245
spec 8805 1206 8806
spec 8700 894 8807
spec 8616 17 8808
spec 8465 283 8809
spec 8319 132 8810
spec 8165 5 8811
spec 8010 1 8812
mp 5361 8813 4245
mp 5272 8814 4245
mp 4401 8815 4245
spec 7853 117 8816
spec 7774 267 8817
spec 7696 260 8818
= 255 295
imp 8820 89
all 8821
imp 8822 89
imp 8823 4445
all 8824
all 8825
all 8826
* 709 117
s 8828
= 5298 8829
imp 8830 89
all 8831
imp 8832 89
* 1 8829
+ 8834 1206
= 132 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8833 8840
imp 8841 89
* 709 5
s 8843
= 3207 8844
imp 8845 89
all 8846
imp 8847 89
* 1 8844
+ 8849 894
= 17 8850
imp 8851 89
all 8852
imp 8853 89
imp 8854 89
imp 8848 8855
imp 8856 89
imp 8857 89
imp 8842 8858
imp 8859 89
imp 8860 89
imp 8827 8861
imp 8862 89
imp 8863 89
imp 253 8864
imp 8865 89
imp 8866 89
imp 237 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
+ 17 4588
= 896 1
= 4592 1
+ 17 5084
+ 117 4591
= 1 8886
= 8886 118
refl 8882
law 8889
subst 8888 4588 5084 5198 8890
subst 8887 8882 8885 8891 8890
+ 5084 17
+ 5088 117
= 8894 1
+ 17 5083
+ 4603 8896
+ 4632 118
+ 117 4643
= 8898 8899
+ 4684 1
+ 5 8901
= 4687 8902
all 8903
spec 34 4603 4245
spec 8904 17 8905
spec 8900 5083 8906
+ 5083 17
+ 4603 8908
+ 5087 117
+ 4632 8910
= 8911 4643
= 8910 1
+ 17 5082
+ 4603 8914
spec 8900 5082 8906
+ 5082 17
+ 4603 8917
+ 5086 117
+ 4632 8919
= 8920 4643
= 8919 1
+ 17 4603
+ 4603 8923
spec 8900 4603 8906
+ 4603 17
+ 4603 8926
+ 4632 117
+ 4632 8928
= 8929 4643
+ 1 4632
= 4643 8931
spec 15 4603 4245
spec 8932 17 8933
refl 8927
law 8935
subst 8930 8926 8923 8934 8936
spec 5104 17 5105
subst 8922 8927 8924 8937 8938
subst 8922 8924 8914 8925 8939
refl 8918
law 8941
subst 8921 8917 8914 8940 8942
spec 5112 17 5113
subst 8913 8918 8915 8943 8944
subst 8913 8915 8896 8916 8945
refl 8909
law 8947
subst 8912 8908 8896 8946 8948
spec 5121 17 5122
subst 8895 8909 8897 8949 8950
subst 8895 8897 8885 8907 8951
+ 1 117
= 4592 8953
refl 4589
law 8955
subst 8954 4588 5084 5198 8956
subst 8884 8893 8885 8952 8957
subst 8884 8885 8882 8892 8958
= 1 4592
subst 8960 4589 889 4245 8956
subst 8883 4589 8882 8959 8961
subst 8881 889 8882 8962 4245
mp 7620 8819 8963
mp 7531 7553 8964
mp 7434 7523 8965
mp 7426 8966 4245
mp 5345 7418 8967
mp 5337 8968 4245
mp 4401 8969 4245
mp 5272 8970 4245
+ 894 4562
+ 1206 4564
= 8972 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
+ 896 4573
+ 894 4551
= 8981 8982
imp 8983 89
all 8984
imp 8985 89
spec 8978 0 4245
+ 889 4580
+ 896 4588
= 8988 8989
spec 8984 117 4245
= 8981 1
+ 4588 896
+ 4591 894
= 8994 1
+ 4603 896
+ 4603 8996
+ 4603 8997
+ 4603 8998
+ 894 4591
= 1 9000
= 9000 1
+ 896 5084
+ 894 5088
= 9004 1
+ 896 5083
+ 4603 9006
+ 894 5087
+ 4632 9008
= 9009 4643
= 9008 1
+ 896 5082
+ 4603 9012
+ 894 5086
+ 4632 9014
= 9015 4643
= 9014 1
+ 896 4603
+ 4603 9018
+ 894 4632
+ 4632 9020
= 9021 4643
+ 1 894
= 5350 9023
spec 15 896 4245
spec 9024 4603 9025
refl 9019
law 9027
subst 9022 9018 8996 9026 9028
+ 894 4643
+ 4632 5350
= 9030 9031
+ 1206 8
+ 5 4658
= 9033 9034
all 9035
spec 34 896 4245
spec 9036 4603 9037
spec 9032 4603 9038
subst 9017 9019 8997 9029 9039
refl 9013
law 9041
subst 9016 9012 8997 9040 9042
spec 9032 5082 9038
subst 9011 9013 8998 9043 9044
refl 9007
law 9046
subst 9010 9006 8998 9045 9047
spec 9032 5083 9038
subst 9005 9007 8999 9048 9049
= 9000 5350
refl 8989
law 9052
subst 9051 4588 5084 5198 9053
subst 9002 9003 8999 9050 9054
subst 9001 8989 8999 9055 9053
+ 5084 896
+ 5088 894
= 9058 1
+ 5083 896
+ 4603 9060
+ 5087 894
+ 4632 9062
= 9063 4643
= 9062 1
+ 5082 896
+ 4603 9066
+ 5086 894
+ 4632 9068
= 9069 4643
spec 5104 896 5105
refl 9067
law 9072
subst 9070 9066 8997 9071 9073
spec 5112 896 5113
subst 9065 9067 8998 9074 9075
refl 9061
law 9077
subst 9064 9060 8998 9076 9078
spec 5121 896 5122
subst 9059 9061 8999 9079 9080
= 8994 9023
refl 8993
law 9083
subst 9082 4588 5084 5198 9084
subst 8995 9057 8999 9081 9085
subst 8995 8999 8989 9056 9086
= 5205 8994
refl 17
law 9089
subst 1099 17 896 4245 9090
subst 9088 896 17 9091 9084
subst 8884 8993 8989 9087 9092
subst 8883 4589 8989 9093 8961
+ 889 0
add0 889
law 9096
+ 896 1
= 8981 9098
= 4573 1
* 4606 0
mul0 4606
law 9102
* 1 0
= 4573 9104
refl 4580
law 9106
subst 9105 4034 4606 5071 9107
subst 9100 9101 0 9103 9108
refl 8988
law 9110
subst 9099 4580 0 9109 9111
subst 8992 9095 889 9097 9112
subst 8992 889 8989 9094 9113
mp 8990 8991 9114
intro 9115
mp 8986 8987 9116
intro 9117
mp 8980 4245 9118
intro 9119
mp 5209 8971 9120
refl 4595
law 9122
subst 5207 4595 4034 9121 9123
subst 5206 4034 4595 9124 5200
subst 4599 4600 4583 5204 9125
+ 17 8999
= 1 4598
+ 5084 4595
+ 5088 4597
= 9130 1
+ 17 8998
+ 4603 9132
spec 8900 8998 8906
+ 5083 4595
+ 4603 9135
+ 5087 4597
+ 4632 9137
= 9138 4643
= 9137 1
+ 17 8997
+ 4603 9141
spec 8900 8997 8906
+ 5082 4595
+ 4603 9144
+ 5086 4597
+ 4632 9146
= 9147 4643
= 9146 1
+ 17 8996
+ 4603 9150
spec 8900 8996 8906
+ 4603 4595
+ 4603 9153
+ 4632 4597
+ 4632 9155
= 9156 4643
spec 8900 896 8906
refl 9154
law 9159
subst 9157 9153 9150 9158 9160
spec 5104 4595 5105
subst 9149 9154 9151 9161 9162
subst 9149 9151 9141 9152 9163
refl 9145
law 9165
subst 9148 9144 9141 9164 9166
spec 5112 4595 5113
subst 9140 9145 9142 9167 9168
subst 9140 9142 9132 9143 9169
refl 9136
law 9171
subst 9139 9135 9132 9170 9172
spec 5121 4595 5122
subst 9131 9136 9133 9173 9174
subst 9131 9133 9127 9134 9175
+ 1 4597
= 4598 9177
refl 4596
law 9179
subst 9178 4588 5084 5198 9180
subst 4599 9129 9127 9176 9181
subst 9128 4596 9127 9182 9180
+ 8885 896
+ 117 5088
+ 9185 894
= 9186 1
+ 17 9057
+ 117 9058
= 9189 118
refl 9188
law 9191
subst 9190 9057 8999 9081 9192
+ 9185 1
+ 117 5119
= 9194 9195
+ 132 5
+ 9197 1
+ 132 8
= 9198 9199
all 9200
spec 23 17 4245
spec 9201 5084 9202
spec 9196 896 9203
subst 9187 9188 9127 9193 9204
= 4593 9023
refl 4590
law 9207
subst 9206 4589 8885 8958 9208
subst 4594 9184 9127 9205 9209
subst 4594 9127 4596 9183 9210
subst 4594 4596 4583 9126 9211
= 9023 4593
= 1 896
refl 889
law 9215
subst 9214 889 4589 8961 9216
subst 9213 4589 889 9217 9208
subst 4587 4590 4583 9212 9218
+ 4326 0
add0 4326
law 9221
+ 4548 1
= 4574 9223
refl 4581
law 9225
subst 9224 4580 0 9109 9226
subst 4586 9220 4326 9222 9227
subst 4586 4326 4583 9219 9228
mp 4584 4585 9229
intro 9230
mp 4578 4579 9231
intro 9232
mp 4572 4245 9233
intro 9234
gen 9235
mp 4403 4245 9236
intro 9237
dne 9238
mp 4559 4245 9239
intro 9240
gen 9241
mp 4406 4547 9242
intro 9243
dne 9244
intro 9245
mp 4256 4245 4245
intro 9247
intro 9248
mp 4258 4245 9249
intro 9250
dne 9251
mp 4256 9246 9252
intro 9253
mp 4254 4245 4245
intro 9255
intro 9256
mp 4258 4245 9257
intro 9258
dne 9259
mp 4254 9254 9260
intro 9261
mp 4259 9262 4245
mp 4337 4245 9263
intro 9264
gen 9265
mp 4261 4245 9266
intro 9267
dne 9268
mp 4325 4245 9269
intro 9270
gen 9271
mp 4264 4313 9272
intro 9273
dne 9274
intro 9275
intro 9276
intro 9277
intro 9278
intro 9279
intro 9280
intro 9281
intro 9282
intro 9283
gen 9284
gen 9285
gen 9286
gen 9287
gen 9288
gen 9289
gen 9290
gen 9291
gen 9292
gen 9293
gen 9294
mp 4244 4249 9295
intro 9296
* 4108 996
+ 1533 9298
= 255 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 2319
all 9304
all 9305
all 9306
* 4119 940
+ 894 9308
s 9309
* 9310 117
s 9311
= 939 9312
imp 9313 89
all 9314
imp 9315 89
* 1 9312
+ 9317 260
= 132 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9316 9323
imp 9324 89
* 9310 5
s 9326
= 956 9327
imp 9328 89
all 9329
imp 9330 89
* 1 9327
+ 9332 283
= 17 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9331 9338
imp 9339 89
imp 9340 89
imp 9325 9341
imp 9342 89
imp 9343 89
imp 9307 9344
imp 9345 89
imp 9346 89
imp 253 9347
imp 9348 89
imp 9349 89
imp 237 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 4186
all 9365
all 9366
imp 4189 9367
all 9368
* 4024 0
+ 1204 9370
= 255 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 2069
all 9376
all 9377
all 9378
+ 896 4580
s 9380
* 9381 117
s 9382
= 939 9383
imp 9384 89
all 9385
imp 9386 89
* 1 9383
+ 9388 260
= 132 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9387 9394
imp 9395 89
* 9381 5
s 9397
= 956 9398
imp 9399 89
all 9400
imp 9401 89
* 1 9398
+ 9403 283
= 17 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9402 9409
imp 9410 89
imp 9411 89
imp 9396 9412
imp 9413 89
imp 9414 89
imp 9379 9415
imp 9416 89
imp 9417 89
imp 253 9418
imp 9419 89
imp 9420 89
imp 237 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
imp 9435 3959
all 9436
all 9437
ind 4189
imp 1119 89
imp 3486 9440
imp 3756 2610
imp 9442 89
imp 9443 89
imp 253 9444
imp 9445 89
imp 9446 89
imp 237 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 2388 2868
imp 9462 89
imp 9463 89
imp 253 9464
imp 9465 89
imp 9466 89
imp 237 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
= 2341 2391
imp 9482 89
all 9483
imp 9484 89
+ 2396 293
= 132 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
imp 9485 9491
imp 9492 89
imp 9493 3927
imp 9494 89
imp 9495 89
imp 2388 9496
imp 9497 89
imp 9498 89
imp 253 9499
imp 9500 89
imp 9501 89
imp 237 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
all 9511
imp 9512 89
imp 9513 89
all 9514
imp 9515 89
= 17 132
imp 9517 192
imp 9518 89
imp 9516 9519
imp 9481 9520
imp 2788 2486
imp 9522 89
imp 9523 89
imp 253 9524
imp 9525 89
imp 9526 89
imp 237 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9541 1519
imp 3902 9542
all 9543
= 2341 2732
imp 9545 89
all 9546
imp 9547 89
+ 2737 293
= 132 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9548 9554
imp 9555 89
= 1478 2747
imp 9557 89
all 9558
imp 9559 89
+ 2752 267
= 17 9561
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 9560 9566
imp 9567 89
imp 9568 89
imp 9556 9569
imp 9570 89
imp 9571 89
imp 3266 9572
imp 9573 89
imp 9574 89
imp 253 9575
imp 9576 89
imp 9577 89
imp 237 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
all 9590
imp 9591 89
= 939 2732
imp 9593 89
all 9594
imp 9595 89
+ 2737 260
= 132 9597
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
imp 9596 9602
imp 9603 89
= 956 2747
imp 9605 89
all 9606
imp 9607 89
+ 2752 283
= 17 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9608 9614
imp 9615 89
imp 9616 89
imp 9604 9617
imp 9618 89
imp 9619 89
imp 3266 9620
imp 9621 89
imp 9622 89
imp 253 9623
imp 9624 89
imp 9625 89
imp 237 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
all 9638
imp 9639 89
= 132 5
imp 9641 1517
imp 9642 89
imp 9640 9643
imp 9592 9644
all 9645
all 9646
* 17 4340
* 3164 5
+ 9648 9649
s 9650
+ 9651 1
= 9652 302
imp 9653 89
all 9654
imp 9655 89
+ 307 9650
= 267 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9656 9662
imp 9663 89
* 5 4340
+ 17 9665
s 9666
+ 9667 1
= 9668 321
imp 9669 89
all 9670
imp 9671 89
+ 326 9666
= 283 9673
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
imp 9672 9678
imp 9679 89
imp 9680 89
imp 9664 9681
imp 9682 89
imp 292 9683
imp 276 9684
imp 3163 9685
all 9686
all 9687
all 9688
= 1465 3210
imp 9690 89
all 9691
imp 9692 89
+ 3215 295
= 132 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9693 9699
imp 9700 89
= 1478 3225
imp 9702 89
all 9703
imp 9704 89
+ 3230 267
= 17 9706
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
imp 9705 9711
imp 9712 89
imp 9713 89
imp 9701 9714
imp 9715 89
imp 9716 89
imp 9689 9717
imp 9718 89
imp 9719 89
imp 253 9720
imp 9721 89
imp 9722 89
imp 237 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
= 939 3210
imp 9738 89
all 9739
imp 9740 89
+ 3215 260
= 132 9742
imp 9743 89
all 9744
imp 9745 89
imp 9746 89
imp 9741 9747
imp 9748 89
= 956 3225
imp 9750 89
all 9751
imp 9752 89
+ 3230 283
= 17 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 9753 9759
imp 9760 89
imp 9761 89
imp 9749 9762
imp 9763 89
imp 9764 89
imp 9689 9765
imp 9766 89
imp 9767 89
imp 253 9768
imp 9769 89
imp 9770 89
imp 237 9771
imp 9772 89
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 1519
imp 9737 9786
all 9787
all 9788
all 9789
imp 1203 4377
all 9791
all 9792
all 9793
imp 9794 1494
imp 9795 89
imp 9796 89
imp 253 9797
imp 9798 89
imp 9799 89
imp 237 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9794 1282
imp 9815 89
imp 9816 89
imp 253 9817
imp 9818 89
imp 9819 89
imp 237 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 1519
imp 9814 9835
all 9836
all 9837
all 9838
all 9839
+ 4408 1207
s 9841
+ 9842 1
= 9843 302
imp 9844 89
all 9845
imp 9846 89
+ 307 9841
= 267 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9847 9853
imp 9854 89
imp 9855 4441
imp 9856 89
imp 292 9857
imp 276 9858
imp 1203 9859
all 9860
all 9861
all 9862
imp 9863 1494
imp 9864 89
imp 9865 89
imp 253 9866
imp 9867 89
imp 9868 89
imp 237 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9863 1282
imp 9884 89
imp 9885 89
imp 253 9886
imp 9887 89
imp 9888 89
imp 237 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 1519
imp 9883 9904
all 9905
all 9906
all 9907
all 9908
all 9909
spec 1527 293 4245
spec 9910 295 9911
spec 9840 260 9912
spec 9790 5 9913
spec 9647 1 9914
spec 9544 117 9915
spec 9521 17 9916
imp 8823 2319
all 9918
all 9919
all 9920
= 1478 8829
imp 9922 89
all 9923
imp 9924 89
+ 8834 267
= 132 9926
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 9925 9931
imp 9932 89
= 939 8844
imp 9934 89
all 9935
imp 9936 89
+ 8849 260
= 17 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9937 9943
imp 9944 89
imp 9945 89
imp 9933 9946
imp 9947 89
imp 9948 89
imp 9921 9949
imp 9950 89
imp 9951 89
imp 253 9952
imp 9953 89
imp 9954 89
imp 237 9955
imp 9956 89
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
* 3858 267
* 9970 0
+ 260 9971
* 4001 0
+ 267 9973
= 9974 1
+ 260 0
add0 260
law 9977
= 9974 3549
= 9973 1
+ 267 267
+ 267 9981
+ 267 9982
* 9983 0
mul0 9983
law 9985
= 9973 9104
= 4001 1
* 4898 267
* 4898 295
= 9990 1
* 51 267
* 4897 267
+ 9992 9993
* 51 295
* 4897 295
+ 9995 9996
= 9997 1
+ 267 9993
+ 295 9996
= 10000 3544
= 9996 1
* 4896 267
+ 9992 10003
* 4896 295
+ 9995 10005
= 10006 1
+ 267 10003
+ 295 10005
= 10009 3544
= 10005 1
+ 9992 9992
+ 9995 9995
= 10013 1
+ 267 9992
+ 295 9995
= 10016 3544
spec 56 267 4245
refl 10015
law 10019
subst 10017 9992 267 10018 10020
+ 1 9995
= 10013 10022
refl 10012
law 10024
subst 10023 9992 267 10018 10025
subst 10014 10015 9981 10021 10026
spec 4940 267 4947
subst 10011 10012 9981 10027 10028
refl 10008
law 10030
subst 10010 10003 9981 10029 10031
+ 1 10005
= 10006 10033
refl 10004
law 10035
subst 10034 9992 267 10018 10036
subst 10007 10008 9982 10032 10037
spec 4961 267 4962
subst 10002 10004 9982 10038 10039
refl 9999
law 10041
subst 10001 9993 9982 10040 10042
+ 1 9996
= 9997 10044
refl 9994
law 10046
subst 10045 9992 267 10018 10047
subst 9998 9999 9983 10043 10048
spec 4976 267 4977
subst 9991 9994 9983 10049 10050
* 1 295
= 4001 10052
refl 9970
law 10054
subst 10053 3858 4898 5067 10055
subst 9988 9989 9983 10051 10056
refl 9971
law 10058
subst 9987 9970 9983 10057 10059
subst 9980 9984 0 9986 10060
refl 9972
law 10062
subst 9979 9971 0 10061 10063
subst 9975 9976 260 9978 10064
subst 9969 9972 260 10065 4245
mp 9461 9917 10066
mp 3776 10067 4245
mp 3486 4245 4245
intro 10069
intro 10070
mp 9441 10068 10071
intro 10072
dne 10073
= 7532 7444
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
spec 2945 283 4245
spec 10081 5 10082
subst 7458 5 117 10074 10083
intro 10084
gen 10085
gen 10086
mp 9438 9439 10087
* 6268 894
+ 2030 10089
= 255 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 3202
all 10095
all 10096
all 10097
* 4024 293
+ 1204 10099
s 10100
* 10101 117
s 10102
= 939 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 260
= 132 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
* 10101 5
s 10117
= 956 10118
imp 10119 89
all 10120
imp 10121 89
* 1 10118
+ 10123 283
= 17 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10122 10129
imp 10130 89
imp 10131 89
imp 10116 10132
imp 10133 89
imp 10134 89
imp 10098 10135
imp 10136 89
imp 10137 89
imp 253 10138
imp 10139 89
imp 10140 89
imp 237 10141
imp 10142 89
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
all 10159
imp 893 9685
all 10161
all 10162
all 10163
imp 10164 975
imp 10165 89
imp 10166 89
imp 253 10167
imp 10168 89
imp 10169 89
imp 237 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
* 4001 17
+ 267 10191
+ 4339 897
s 10193
+ 10194 1
= 10195 302
imp 10196 89
all 10197
imp 10198 89
+ 307 10193
= 267 10200
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 10199 10205
imp 10206 89
imp 10207 4373
imp 10208 89
imp 292 10209
imp 276 10210
imp 893 10211
all 10212
all 10213
all 10214
imp 10215 975
imp 10216 89
imp 10217 89
imp 253 10218
imp 10219 89
imp 10220 89
imp 237 10221
imp 10222 89
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
all 10241
spec 1082 889 4245
spec 10242 293 10243
spec 10190 10192 10244
+ 132 7461
+ 267 2507
= 10246 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
all 10252
imp 10253 89
+ 283 1329
+ 295 7491
= 10255 10256
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
= 7500 10256
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
= 10255 7492
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
+ 260 897
+ 132 7995
= 10278 10279
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
+ 132 897
+ 17 7995
= 10287 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
= 10278 10288
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10295 10302
imp 10286 10303
+ 267 8147
+ 117 8149
= 10305 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
+ 17 8149
= 8148 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
= 10305 10314
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10321 10328
imp 10313 10329
all 10330
+ 132 1207
+ 117 4779
= 10332 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
+ 17 4779
= 8302 10341
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
all 10346
imp 10347 89
= 10332 10341
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10348 10355
imp 10340 10356
all 10357
all 10358
spec 1868 295 4245
spec 10359 117 10360
spec 10331 5 10361
spec 10304 260 10362
+ 6268 10090
= 255 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 3202
all 10369
all 10370
all 10371
+ 4024 10100
s 10373
* 10374 117
s 10375
= 1465 10376
imp 10377 89
all 10378
imp 10379 89
* 1 10376
+ 10381 295
= 132 10382
imp 10383 89
all 10384
imp 10385 89
imp 10386 89
imp 10380 10387
imp 10388 89
* 10374 5
s 10390
= 1478 10391
imp 10392 89
all 10393
imp 10394 89
* 1 10391
+ 10396 267
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10395 10402
imp 10403 89
imp 10404 89
imp 10389 10405
imp 10406 89
imp 10407 89
imp 10372 10408
imp 10409 89
imp 10410 89
imp 253 10411
imp 10412 89
imp 10413 89
imp 237 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
= 5298 3210
imp 10429 89
all 10430
imp 10431 89
+ 3215 1206
= 132 10433
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 10432 10438
imp 10439 89
= 3207 3225
imp 10441 89
all 10442
imp 10443 89
+ 3230 894
= 17 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10452 89
imp 10440 10453
imp 10454 89
imp 10455 89
imp 3206 10456
imp 10457 89
imp 10458 89
imp 253 10459
imp 10460 89
imp 10461 89
imp 237 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
* 1206 1206
+ 894 51
= 10477 10478
imp 5276 9685
all 10480
all 10481
all 10482
imp 10483 5317
imp 10484 89
imp 10485 89
imp 253 10486
imp 10487 89
imp 10488 89
imp 237 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
* 6494 1206
+ 2281 10504
= 255 10505
imp 10506 89
all 10507
imp 10508 89
imp 10509 9685
all 10510
all 10511
all 10512
s 4110
* 10514 117
s 10515
= 1478 10516
imp 10517 89
all 10518
imp 10519 89
* 1 10516
+ 10521 267
= 132 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10520 10527
imp 10528 89
* 10514 5
s 10530
= 939 10531
imp 10532 89
all 10533
imp 10534 89
* 1 10531
+ 10536 260
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10535 10542
imp 10543 89
imp 10544 89
imp 10529 10545
imp 10546 89
imp 10547 89
imp 10513 10548
imp 10549 89
imp 10550 89
imp 253 10551
imp 10552 89
imp 10553 89
imp 237 10554
imp 10555 89
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
all 10566
imp 10567 89
+ 6494 10505
= 255 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 9685
all 10574
all 10575
all 10576
+ 4108 4110
s 10578
* 10579 117
s 10580
= 2341 10581
imp 10582 89
all 10583
imp 10584 89
* 1 10581
+ 10586 293
= 132 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10585 10592
imp 10593 89
* 10579 5
s 10595
= 956 10596
imp 10597 89
all 10598
imp 10599 89
* 1 10596
+ 10601 283
= 17 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
imp 10609 89
imp 10594 10610
imp 10611 89
imp 10612 89
imp 10577 10613
imp 10614 89
imp 10615 89
imp 253 10616
imp 10617 89
imp 10618 89
imp 237 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
all 10631
imp 10632 89
imp 10633 10286
imp 10568 10634
imp 10503 10635
imp 10479 10636
imp 5217 5426
imp 10638 89
imp 10639 89
imp 253 10640
imp 10641 89
imp 10642 89
imp 237 10643
imp 10644 89
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
* 6712 1204
+ 2686 10658
= 255 10659
imp 10660 89
all 10661
imp 10662 89
imp 10663 4377
all 10664
all 10665
all 10666
* 6043 896
+ 2032 10668
s 10669
* 10670 117
s 10671
= 1465 10672
imp 10673 89
all 10674
imp 10675 89
* 1 10672
+ 10677 295
= 132 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10676 10683
imp 10684 89
* 10670 5
s 10686
= 1478 10687
imp 10688 89
all 10689
imp 10690 89
* 1 10687
+ 10692 267
= 17 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 10691 10698
imp 10699 89
imp 10700 89
imp 10685 10701
imp 10702 89
imp 10703 89
imp 10667 10704
imp 10705 89
imp 10706 89
imp 253 10707
imp 10708 89
imp 10709 89
imp 237 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
all 10722
imp 10723 89
+ 6712 10659
= 255 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 4377
all 10730
all 10731
all 10732
+ 6043 10669
s 10734
* 10735 117
s 10736
= 939 10737
imp 10738 89
all 10739
imp 10740 89
* 1 10737
+ 10742 260
= 132 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 10741 10748
imp 10749 89
* 10735 5
s 10751
= 956 10752
imp 10753 89
all 10754
imp 10755 89
* 1 10752
+ 10757 283
= 17 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10756 10763
imp 10764 89
imp 10765 89
imp 10750 10766
imp 10767 89
imp 10768 89
imp 10733 10769
imp 10770 89
imp 10771 89
imp 253 10772
imp 10773 89
imp 10774 89
imp 237 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
all 10787
imp 10788 89
+ 283 8149
= 8148 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10789 10797
imp 10724 10798
imp 10657 10799
imp 5361 10800
all 10801
imp 5516 5665
imp 10803 89
imp 10804 89
imp 253 10805
imp 10806 89
imp 10807 89
imp 237 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
* 6926 1533
+ 3164 10823
= 255 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 4445
all 10829
all 10830
all 10831
s 10090
* 10833 117
s 10834
= 2341 10835
imp 10836 89
all 10837
imp 10838 89
* 1 10835
+ 10840 293
= 132 10841
imp 10842 89
all 10843
imp 10844 89
imp 10845 89
imp 10839 10846
imp 10847 89
* 10833 5
s 10849
= 1478 10850
imp 10851 89
all 10852
imp 10853 89
* 1 10850
+ 10855 267
= 17 10856
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
imp 10854 10861
imp 10862 89
imp 10863 89
imp 10848 10864
imp 10865 89
imp 10866 89
imp 10832 10867
imp 10868 89
imp 10869 89
imp 253 10870
imp 10871 89
imp 10872 89
imp 237 10873
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
+ 6926 10824
= 255 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 4445
all 10893
all 10894
all 10895
s 10364
* 10897 117
s 10898
= 939 10899
imp 10900 89
all 10901
imp 10902 89
* 1 10899
+ 10904 260
= 132 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10903 10910
imp 10911 89
* 10897 5
s 10913
= 956 10914
imp 10915 89
all 10916
imp 10917 89
* 1 10914
+ 10919 283
= 17 10920
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
imp 10918 10925
imp 10926 89
imp 10927 89
imp 10912 10928
imp 10929 89
imp 10930 89
imp 10896 10931
imp 10932 89
imp 10933 89
imp 253 10934
imp 10935 89
imp 10936 89
imp 237 10937
imp 10938 89
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 8310
imp 10887 10952
imp 10822 10953
imp 5372 10954
all 10955
all 10956
imp 5717 5888
imp 10958 89
imp 10959 89
imp 253 10960
imp 10961 89
imp 10962 89
imp 237 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
* 7697 2032
+ 4340 10978
= 255 10979
imp 10980 89
all 10981
imp 10982 89
imp 10983 5632
all 10984
all 10985
all 10986
s 10505
* 10988 117
s 10989
= 1465 10990
imp 10991 89
all 10992
imp 10993 89
* 1 10990
+ 10995 295
= 132 10996
imp 10997 89
all 10998
imp 10999 89
imp 11000 89
imp 10994 11001
imp 11002 89
* 10988 5
s 11004
= 1478 11005
imp 11006 89
all 11007
imp 11008 89
* 1 11005
+ 11010 267
= 17 11011
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
imp 11009 11016
imp 11017 89
imp 11018 89
imp 11003 11019
imp 11020 89
imp 11021 89
imp 10987 11022
imp 11023 89
imp 11024 89
imp 253 11025
imp 11026 89
imp 11027 89
imp 237 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
+ 7697 10979
= 255 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 5632
all 11048
all 11049
all 11050
s 10569
* 11052 117
s 11053
= 939 11054
imp 11055 89
all 11056
imp 11057 89
* 1 11054
+ 11059 260
= 132 11060
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 11058 11065
imp 11066 89
* 11052 5
s 11068
= 956 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 283
= 17 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
imp 11082 89
imp 11067 11083
imp 11084 89
imp 11085 89
imp 11051 11086
imp 11087 89
imp 11088 89
imp 253 11089
imp 11090 89
imp 11091 89
imp 237 11092
imp 11093 89
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
+ 117 1535
+ 283 4798
= 11107 11108
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11106 11115
imp 11042 11116
imp 10977 11117
imp 5591 11118
all 11119
all 11120
all 11121
= 2341 5973
imp 11123 89
all 11124
imp 11125 89
+ 5978 293
= 17 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11126 11132
imp 11133 89
imp 11134 89
imp 6111 11135
imp 11136 89
imp 11137 89
imp 5955 11138
imp 11139 89
imp 11140 89
imp 253 11141
imp 11142 89
imp 11143 89
imp 237 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
* 7775 2030
+ 4338 11159
= 255 11160
imp 11161 89
all 11162
imp 11163 89
imp 11164 5855
all 11165
all 11166
all 11167
s 10659
* 11169 117
s 11170
= 1465 11171
imp 11172 89
all 11173
imp 11174 89
* 1 11171
+ 11176 295
= 132 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11175 11182
imp 11183 89
* 11169 5
s 11185
= 1478 11186
imp 11187 89
all 11188
imp 11189 89
* 1 11186
+ 11191 267
= 17 11192
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
imp 11190 11197
imp 11198 89
imp 11199 89
imp 11184 11200
imp 11201 89
imp 11202 89
imp 11168 11203
imp 11204 89
imp 11205 89
imp 253 11206
imp 11207 89
imp 11208 89
imp 237 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
+ 7775 11160
= 255 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 5855
all 11229
all 11230
all 11231
s 10725
* 11233 117
s 11234
= 939 11235
imp 11236 89
all 11237
imp 11238 89
* 1 11235
+ 11240 260
= 132 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11239 11246
imp 11247 89
* 11233 5
s 11249
= 956 11250
imp 11251 89
all 11252
imp 11253 89
* 1 11250
+ 11255 283
= 17 11256
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 11254 11261
imp 11262 89
imp 11263 89
imp 11248 11264
imp 11265 89
imp 11266 89
imp 11232 11267
imp 11268 89
imp 11269 89
imp 253 11270
imp 11271 89
imp 11272 89
imp 237 11273
imp 11274 89
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
* 1533 5
+ 117 11288
* 1533 1
+ 283 11290
= 11289 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11287 11298
imp 11223 11299
imp 11158 11300
imp 5794 11301
all 11302
all 11303
all 11304
all 11305
= 2324 6182
imp 11307 89
all 11308
imp 11309 89
+ 6187 889
= 132 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11310 11316
imp 11317 89
imp 11318 6349
imp 11319 89
imp 11320 89
imp 6179 11321
imp 11322 89
imp 11323 89
imp 253 11324
imp 11325 89
imp 11326 89
imp 237 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 11340 89
* 7926 2281
+ 4407 11342
= 255 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 6094
all 11348
all 11349
all 11350
s 10824
* 11352 117
s 11353
= 1465 11354
imp 11355 89
all 11356
imp 11357 89
* 1 11354
+ 11359 295
= 132 11360
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
imp 11358 11365
imp 11366 89
* 11352 5
s 11368
= 1478 11369
imp 11370 89
all 11371
imp 11372 89
* 1 11369
+ 11374 267
= 17 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11373 11380
imp 11381 89
imp 11382 89
imp 11367 11383
imp 11384 89
imp 11385 89
imp 11351 11386
imp 11387 89
imp 11388 89
imp 253 11389
imp 11390 89
imp 11391 89
imp 237 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
all 11398
imp 11399 89
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
+ 7926 11343
= 255 11407
imp 11408 89
all 11409
imp 11410 89
imp 11411 6094
all 11412
all 11413
all 11414
s 10888
* 11416 117
s 11417
= 939 11418
imp 11419 89
all 11420
imp 11421 89
* 1 11418
+ 11423 260
= 132 11424
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 11422 11429
imp 11430 89
* 11416 5
s 11432
= 956 11433
imp 11434 89
all 11435
imp 11436 89
* 1 11433
+ 11438 283
= 17 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 89
imp 11437 11444
imp 11445 89
imp 11446 89
imp 11431 11447
imp 11448 89
imp 11449 89
imp 11415 11450
imp 11451 89
imp 11452 89
imp 253 11453
imp 11454 89
imp 11455 89
imp 237 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
imp 11470 3959
imp 11406 11471
imp 11341 11472
imp 6033 11473
all 11474
all 11475
all 11476
all 11477
all 11478
imp 6404 6569
imp 11480 89
imp 11481 89
imp 253 11482
imp 11483 89
imp 11484 89
imp 237 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
all 11497
imp 11498 89
imp 2280 6319
all 11500
all 11501
all 11502
imp 11503 3650
imp 11504 89
imp 11505 89
imp 253 11506
imp 11507 89
imp 11508 89
imp 237 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
all 11521
imp 11522 89
+ 8079 1204
= 255 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 6319
all 11529
all 11530
all 11531
+ 7697 896
s 11533
* 11534 117
s 11535
= 939 11536
imp 11537 89
all 11538
imp 11539 89
* 1 11536
+ 11541 260
= 132 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11540 11547
imp 11548 89
* 11534 5
s 11550
= 956 11551
imp 11552 89
all 11553
imp 11554 89
* 1 11551
+ 11556 283
= 17 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11555 11562
imp 11563 89
imp 11564 89
imp 11549 11565
imp 11566 89
imp 11567 89
imp 11532 11568
imp 11569 89
imp 11570 89
imp 253 11571
imp 11572 89
imp 11573 89
imp 237 11574
imp 11575 89
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
imp 11588 3959
imp 11523 11589
imp 11499 11590
imp 6258 11591
all 11592
all 11593
all 11594
all 11595
all 11596
all 11597
* 4202 132
+ 293 11599
imp 2384 6537
all 11601
all 11602
all 11603
imp 11604 3602
imp 11605 89
imp 11606 89
imp 253 11607
imp 11608 89
imp 11609 89
imp 237 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 2280 6537
all 11625
all 11626
all 11627
imp 11628 3650
imp 11629 89
imp 11630 89
imp 253 11631
imp 11632 89
imp 11633 89
imp 237 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
all 11646
imp 11647 89
imp 4029 6537
all 11649
all 11650
all 11651
imp 11652 4070
imp 11653 89
imp 11654 89
imp 253 11655
imp 11656 89
imp 11657 89
imp 237 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 3959
imp 11648 11673
imp 11624 11674
imp 6484 11675
all 11676
all 11677
all 11678
all 11679
all 11680
all 11681
all 11682
= 6700 3727
+ 6718 2033
s 11685
+ 11686 1
= 11687 302
imp 11688 89
all 11689
imp 11690 89
+ 307 11685
= 267 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
imp 11691 11697
imp 11698 89
imp 11699 6751
imp 11700 89
imp 292 11701
imp 276 11702
imp 2384 11703
all 11704
all 11705
all 11706
imp 11707 3602
imp 11708 89
imp 11709 89
imp 253 11710
imp 11711 89
imp 11712 89
imp 237 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 2280 11703
all 11728
all 11729
all 11730
imp 11731 3650
imp 11732 89
imp 11733 89
imp 253 11734
imp 11735 89
imp 11736 89
imp 237 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
imp 4029 11703
all 11752
all 11753
all 11754
imp 11755 4070
imp 11756 89
imp 11757 89
imp 253 11758
imp 11759 89
imp 11760 89
imp 237 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 3959
imp 11751 11776
imp 11727 11777
imp 11684 11778
all 11779
all 11780
all 11781
all 11782
all 11783
all 11784
all 11785
all 11786
spec 4103 894 4245
spec 11787 896 11788
spec 11683 889 11789
spec 11598 11600 11790
spec 11479 295 11791
spec 11306 267 11792
spec 11122 5 11793
spec 10957 1 11794
spec 10802 117 11795
spec 10637 17 11796
mp 3423 11797 4245
mp 10476 11798 4245
mp 10155 11799 4245
imp 8823 9685
all 11801
all 11802
all 11803
= 2341 8829
imp 11805 89
all 11806
imp 11807 89
+ 8834 293
= 132 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 11808 11814
imp 11815 89
= 1465 8844
imp 11817 89
all 11818
imp 11819 89
+ 8849 295
= 17 11821
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
imp 11820 11826
imp 11827 89
imp 11828 89
imp 11816 11829
imp 11830 89
imp 11831 89
imp 11804 11832
imp 11833 89
imp 11834 89
imp 253 11835
imp 11836 89
imp 11837 89
imp 237 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
* 4202 707
+ 293 11853
+ 4202 11600
* 4250 709
+ 889 11856
= 11857 1
* 132 889
+ 889 889
+ 889 11860
+ 889 11861
+ 293 11862
+ 11859 11863
+ 11859 11864
+ 11859 11865
+ 11859 11866
* 4250 283
+ 889 11868
+ 4250 11869
= 1 11870
= 11870 1
+ 11859 293
+ 11859 11873
+ 11859 11874
+ 11859 11875
+ 11862 11876
+ 896 896
+ 896 11878
+ 896 11879
* 283 896
+ 11881 889
+ 11881 11882
+ 11881 11883
+ 11881 11884
+ 11880 11885
= 11886 1
+ 293 11861
+ 11859 11888
+ 11859 11889
+ 11859 11890
+ 11859 11891
+ 889 11892
+ 889 11879
+ 11881 11894
+ 11881 11895
+ 11881 11896
+ 11881 11897
+ 896 11898
= 11899 1
+ 889 11891
+ 11859 11901
+ 896 11897
+ 11881 11903
+ 11881 1
= 11904 11905
= 11903 1
+ 889 11890
+ 11859 11908
+ 896 11896
+ 11881 11910
= 11911 11905
= 11910 1
+ 889 11889
+ 11859 11914
+ 896 11895
+ 11881 11916
= 11917 11905
= 11916 1
+ 889 11888
+ 11859 11920
+ 896 11894
+ 11881 11922
= 11923 11905
+ 896 3428
+ 889 9098
= 11925 11926
+ 894 8
+ 5 5350
= 11928 11929
all 11930
spec 34 889 4245
spec 11931 293 11932
spec 11927 11861 11933
refl 11921
law 11935
subst 11924 11920 11863 11934 11936
+ 896 11905
+ 11881 9098
= 11938 11939
spec 11931 11859 11932
spec 11940 11888 11941
subst 11919 11921 11864 11937 11942
refl 11915
law 11944
subst 11918 11914 11864 11943 11945
spec 11940 11889 11941
subst 11913 11915 11865 11946 11947
refl 11909
law 11949
subst 11912 11908 11865 11948 11950
spec 11940 11890 11941
subst 11907 11909 11866 11951 11952
refl 11902
law 11954
subst 11906 11901 11866 11953 11955
spec 11940 11891 11941
subst 11900 11902 11867 11956 11957
+ 11861 11876
+ 889 11959
+ 11879 11885
+ 896 11961
= 11962 9098
= 11961 1
+ 293 11860
+ 11859 11965
+ 11859 11966
+ 11859 11967
+ 11859 11968
+ 889 11969
+ 889 11878
+ 11881 11971
+ 11881 11972
+ 11881 11973
+ 11881 11974
+ 896 11975
= 11976 1
+ 889 11968
+ 11859 11978
+ 896 11974
+ 11881 11980
= 11981 11905
= 11980 1
+ 889 11967
+ 11859 11984
+ 896 11973
+ 11881 11986
= 11987 11905
= 11986 1
+ 889 11966
+ 11859 11990
+ 896 11972
+ 11881 11992
= 11993 11905
= 11992 1
+ 889 11965
+ 11859 11996
+ 896 11971
+ 11881 11998
= 11999 11905
spec 11927 11860 11933
refl 11997
law 12002
subst 12000 11996 11888 12001 12003
spec 11940 11965 11941
subst 11995 11997 11889 12004 12005
refl 11991
law 12007
subst 11994 11990 11889 12006 12008
spec 11940 11966 11941
subst 11989 11991 11890 12009 12010
refl 11985
law 12012
subst 11988 11984 11890 12011 12013
spec 11940 11967 11941
subst 11983 11985 11891 12014 12015
refl 11979
law 12017
subst 11982 11978 11891 12016 12018
spec 11940 11968 11941
subst 11977 11979 11892 12019 12020
+ 11860 11876
+ 889 12022
+ 11878 11885
+ 896 12024
= 12025 9098
= 12024 1
+ 11859 4314
+ 11859 12028
+ 11859 12029
+ 11859 12030
+ 889 12031
+ 11881 4326
+ 11881 12033
+ 11881 12034
+ 11881 12035
+ 896 12036
= 12037 1
+ 889 12030
+ 11859 12039
+ 896 12035
+ 11881 12041
= 12042 11905
= 12041 1
+ 889 12029
+ 11859 12045
+ 896 12034
+ 11881 12047
= 12048 11905
= 12047 1
+ 889 12028
+ 11859 12051
+ 896 12033
+ 11881 12053
= 12054 11905
= 12053 1
+ 889 4314
+ 11859 12057
+ 896 4326
+ 11881 12059
= 12060 11905
spec 11927 889 11933
refl 12058
law 12063
subst 12061 12057 11965 12062 12064
spec 11940 4314 11941
subst 12056 12058 11966 12065 12066
refl 12052
law 12068
subst 12055 12051 11966 12067 12069
spec 11940 12028 11941
subst 12050 12052 11967 12070 12071
refl 12046
law 12073
subst 12049 12045 11967 12072 12074
spec 11940 12029 11941
subst 12044 12046 11968 12075 12076
refl 12040
law 12078
subst 12043 12039 11968 12077 12079
spec 11940 12030 11941
subst 12038 12040 11969 12080 12081
+ 889 11876
+ 889 12083
+ 896 11885
+ 896 12085
= 12086 9098
= 12085 1
+ 889 11875
+ 11859 12089
+ 896 11884
+ 11881 12091
= 12092 11905
= 12091 1
+ 889 11874
+ 11859 12095
+ 896 11883
+ 11881 12097
= 12098 11905
= 12097 1
+ 889 11873
+ 11859 12101
+ 896 11882
+ 11881 12103
= 12104 11905
= 12103 1
+ 889 293
+ 11859 12107
+ 896 889
+ 11881 12109
= 12110 11905
+ 1 896
= 9098 12112
spec 15 889 4245
spec 12113 293 12114
refl 12108
law 12116
subst 12111 12107 4314 12115 12117
spec 11940 293 11941
subst 12106 12108 12028 12118 12119
refl 12102
law 12121
subst 12105 12101 12028 12120 12122
spec 11940 11873 11941
subst 12100 12102 12029 12123 12124
refl 12096
law 12126
subst 12099 12095 12029 12125 12127
spec 11940 11874 11941
subst 12094 12096 12030 12128 12129
refl 12090
law 12131
subst 12093 12089 12030 12130 12132
spec 11940 11875 11941
subst 12088 12090 12031 12133 12134
refl 12084
law 12136
subst 12087 12083 12031 12135 12137
+ 11878 1
+ 896 9098
= 12139 12140
+ 894 5
+ 12142 1
= 12143 11928
all 12144
spec 23 889 4245
spec 12145 889 12146
spec 12141 11876 12147
subst 12027 12084 12032 12138 12148
subst 12027 12032 11969 12082 12149
refl 12023
law 12151
subst 12026 12022 11969 12150 12152
+ 11879 1
+ 896 12139
= 12154 12155
spec 12145 11860 12146
spec 12156 11876 12157
subst 11964 12023 11970 12153 12158
subst 11964 11970 11892 12021 12159
refl 11960
law 12161
subst 11963 11959 11892 12160 12162
+ 11880 1
+ 896 12154
= 12164 12165
spec 12145 11861 12146
spec 12166 11876 12167
subst 11887 11960 11893 12163 12168
subst 11887 11893 11867 11958 12169
+ 11862 11600
+ 11880 11869
= 12172 12164
= 11869 1
+ 11859 11859
+ 11859 12175
+ 11859 12176
+ 293 12177
+ 11881 11881
+ 11881 12179
+ 11881 12180
+ 889 12181
= 12182 1
+ 293 12176
+ 11859 12184
+ 889 12180
+ 11881 12186
= 12187 11905
= 12186 1
+ 293 12175
+ 11859 12190
+ 889 12179
+ 11881 12192
= 12193 11905
= 12192 1
+ 293 11859
+ 11859 12196
+ 889 11881
+ 11881 12198
= 12199 11905
+ 1 889
= 3428 12201
spec 15 293 4245
spec 12202 11859 12203
refl 12197
law 12205
subst 12200 12196 11873 12204 12206
+ 889 11905
+ 11881 3428
= 12208 12209
+ 896 8
+ 5 9098
= 12211 12212
all 12213
spec 34 293 4245
spec 12214 11859 12215
spec 12210 11859 12216
subst 12195 12197 11874 12207 12217
refl 12191
law 12219
subst 12194 12190 11874 12218 12220
spec 12210 12175 12216
subst 12189 12191 11875 12221 12222
refl 12185
law 12224
subst 12188 12184 11875 12223 12225
spec 12210 12176 12216
subst 12183 12185 11876 12226 12227
= 11869 3428
= 11868 1
* 11862 132
* 11880 283
= 12232 1
* 889 132
* 11861 132
+ 12234 12235
* 896 283
* 11879 283
+ 12237 12238
= 12239 1
+ 11859 12235
+ 11881 12238
= 12242 11905
= 12238 1
* 11860 132
+ 12234 12245
* 11878 283
+ 12237 12247
= 12248 1
+ 11859 12245
+ 11881 12247
= 12251 11905
= 12247 1
+ 12234 12234
+ 12237 12237
= 12255 1
+ 11859 12234
+ 11881 12237
= 12258 11905
* 1 896
= 7995 12260
spec 66 889 4245
spec 12261 132 12262
refl 12257
law 12264
subst 12259 12234 11859 12263 12265
+ 1 12237
= 12255 12267
refl 12254
law 12269
subst 12268 12234 11859 12263 12270
subst 12256 12257 12175 12266 12271
* 11878 1
+ 7995 7995
= 12273 12274
* 12142 1
+ 8149 59
= 12276 12277
all 12278
spec 80 889 4245
spec 12279 889 12280
spec 12275 132 12281
subst 12253 12254 12175 12272 12282
refl 12250
law 12284
subst 12252 12245 12175 12283 12285
+ 1 12247
= 12248 12287
refl 12246
law 12289
subst 12288 12234 11859 12263 12290
subst 12249 12250 12176 12286 12291
* 11879 1
+ 7995 12273
= 12293 12294
spec 12279 11860 12280
spec 12295 132 12296
subst 12244 12246 12176 12292 12297
refl 12241
law 12299
subst 12243 12235 12176 12298 12300
+ 1 12238
= 12239 12302
refl 12236
law 12304
subst 12303 12234 11859 12263 12305
subst 12240 12241 12177 12301 12306
* 11880 1
+ 7995 12293
= 12308 12309
spec 12279 11861 12280
spec 12310 132 12311
subst 12233 12236 12177 12307 12312
* 1 283
= 11868 12314
= 4250 1
* 4898 889
* 4898 896
= 12318 1
* 51 889
* 4897 889
+ 12320 12321
* 51 896
* 4897 896
+ 12323 12324
= 12325 1
+ 889 12321
+ 896 12324
= 12328 9098
= 12324 1
* 4896 889
+ 12320 12331
* 4896 896
+ 12323 12333
= 12334 1
+ 889 12331
+ 896 12333
= 12337 9098
= 12333 1
+ 12320 12320
+ 12323 12323
= 12341 1
+ 889 12320
+ 896 12323
= 12344 9098
spec 56 889 4245
refl 12343
law 12347
subst 12345 12320 889 12346 12348
+ 1 12323
= 12341 12350
refl 12340
law 12352
subst 12351 12320 889 12346 12353
subst 12342 12343 11860 12349 12354
spec 4940 889 4947
subst 12339 12340 11860 12355 12356
refl 12336
law 12358
subst 12338 12331 11860 12357 12359
+ 1 12333
= 12334 12361
refl 12332
law 12363
subst 12362 12320 889 12346 12364
subst 12335 12336 11861 12360 12365
spec 4961 889 4962
subst 12330 12332 11861 12366 12367
refl 12327
law 12369
subst 12329 12321 11861 12368 12370
+ 1 12324
= 12325 12372
refl 12322
law 12374
subst 12373 12320 889 12346 12375
subst 12326 12327 11862 12371 12376
spec 4976 889 4977
subst 12319 12322 11862 12377 12378
= 4250 12260
refl 4202
law 12381
subst 12380 3858 4898 5067 12382
subst 12316 12317 11862 12379 12383
refl 11599
law 12385
subst 12315 4202 11862 12384 12386
subst 12230 12231 12177 12313 12387
refl 11600
law 12389
subst 12229 11599 12177 12388 12390
subst 12174 12178 11876 12228 12391
refl 12171
law 12393
subst 12173 11600 11876 12392 12394
+ 1 11869
= 11870 12396
refl 11855
law 12398
subst 12397 4202 11862 12384 12399
subst 11872 12171 11877 12395 12400
subst 11872 11877 11867 12170 12401
subst 11871 11855 11867 12402 12399
+ 11859 11862
+ 11859 12404
+ 11859 12405
+ 11859 12406
+ 293 12407
+ 11881 11880
+ 11881 12409
+ 11881 12410
+ 11881 12411
+ 889 12412
= 12413 1
+ 293 12406
+ 11859 12415
+ 889 12411
+ 11881 12417
= 12418 11905
= 12417 1
+ 293 12405
+ 11859 12421
+ 889 12410
+ 11881 12423
= 12424 11905
= 12423 1
+ 293 12404
+ 11859 12427
+ 889 12409
+ 11881 12429
= 12430 11905
spec 12210 11862 12216
refl 12428
law 12433
subst 12431 12427 11864 12432 12434
spec 12210 12404 12216
subst 12426 12428 11865 12435 12436
refl 12422
law 12438
subst 12425 12421 11865 12437 12439
spec 12210 12405 12216
subst 12420 12422 11866 12440 12441
refl 12416
law 12443
subst 12419 12415 11866 12442 12444
spec 12210 12406 12216
subst 12414 12416 11867 12445 12446
= 11857 3428
= 11856 1
* 11862 4624
+ 51 283
* 11880 12451
= 12452 1
+ 11859 889
+ 11859 11861
+ 11859 12455
+ 11859 12456
+ 12454 12457
+ 11881 896
+ 11881 11879
+ 11881 12460
+ 11881 12461
+ 12459 12462
= 12463 1
+ 889 12457
+ 11859 12465
+ 896 12462
+ 11881 12467
= 12468 11905
= 12467 1
+ 889 12456
+ 11859 12471
+ 896 12461
+ 11881 12473
= 12474 11905
= 12473 1
+ 889 12455
+ 11859 12477
+ 896 12460
+ 11881 12479
= 12480 11905
spec 11940 11861 11941
refl 12478
law 12483
subst 12481 12477 12404 12482 12484
spec 11940 12455 11941
subst 12476 12478 12405 12485 12486
refl 12472
law 12488
subst 12475 12471 12405 12487 12489
spec 11940 12456 11941
subst 12470 12472 12406 12490 12491
refl 12466
law 12493
subst 12469 12465 12406 12492 12494
+ 12459 1
= 12496 11939
* 260 894
+ 12498 5
+ 12499 1
+ 12498 8
= 12500 12501
all 12502
spec 23 11859 4245
spec 12503 889 12504
spec 12497 12457 12505
subst 12464 12466 12407 12495 12506
* 889 4624
* 11861 4624
+ 12508 12509
* 896 12451
* 11879 12451
+ 12511 12512
= 12513 1
+ 12454 12509
+ 12459 12512
= 12516 12496
= 12512 1
+ 11859 11860
+ 11859 12519
+ 12454 12520
+ 11881 11878
+ 11881 12522
+ 12459 12523
= 12524 1
+ 889 12520
+ 11859 12526
+ 896 12523
+ 11881 12528
= 12529 11905
= 12528 1
+ 889 12519
+ 11859 12532
+ 896 12522
+ 11881 12534
= 12535 11905
spec 11940 11860 11941
refl 12533
law 12538
subst 12536 12532 12455 12537 12539
spec 11940 12519 11941
subst 12531 12533 12456 12540 12541
refl 12527
law 12543
subst 12530 12526 12456 12542 12544
spec 12497 12520 12505
subst 12525 12527 12457 12545 12546
* 11860 4624
+ 12508 12548
* 11878 12451
+ 12511 12550
= 12551 1
+ 12454 12548
+ 12459 12550
= 12554 12496
= 12550 1
+ 12454 12454
+ 12459 12459
= 12558 1
+ 889 12454
+ 11859 12560
+ 896 12459
+ 11881 12562
= 12563 11905
spec 11940 889 11941
refl 12561
law 12566
subst 12564 12560 12519 12565 12567
spec 12497 12454 12505
subst 12559 12561 12520 12568 12569
+ 12508 12508
+ 12511 12511
= 12572 1
+ 12454 12508
+ 12459 12511
= 12575 12496
= 12511 1
+ 889 11859
spec 12113 11859 12114
* 889 51
+ 12580 12234
* 896 51
+ 12582 12237
= 12583 1
+ 889 12234
+ 896 12237
= 12586 9098
refl 12585
law 12588
subst 12587 12234 11859 12263 12589
= 12583 12267
spec 53 889 4245
refl 12581
law 12593
subst 12591 12580 889 12592 12594
subst 12584 12585 12578 12590 12595
* 896 238
+ 12582 7995
= 12597 12598
* 894 8
+ 8147 8149
= 12600 12601
all 12602
spec 74 889 4245
spec 12603 51 12604
spec 12599 132 12605
subst 12577 12581 12578 12596 12606
subst 12577 12578 12454 12579 12607
refl 12574
law 12609
subst 12576 12508 12454 12608 12610
+ 1 12511
= 12572 12612
refl 12571
law 12614
subst 12613 12508 12454 12608 12615
subst 12573 12574 12557 12611 12616
spec 12275 4624 12281
subst 12556 12571 12557 12617 12618
subst 12556 12557 12520 12570 12619
refl 12553
law 12621
subst 12555 12548 12520 12620 12622
+ 1 12550
= 12551 12624
refl 12549
law 12626
subst 12625 12508 12454 12608 12627
subst 12552 12553 12521 12623 12628
spec 12295 4624 12296
subst 12518 12549 12521 12629 12630
subst 12518 12521 12457 12547 12631
refl 12515
law 12633
subst 12517 12509 12457 12632 12634
+ 1 12512
= 12513 12636
refl 12510
law 12638
subst 12637 12508 12454 12608 12639
subst 12514 12515 12458 12635 12640
spec 12310 4624 12311
subst 12453 12510 12458 12641 12642
subst 12453 12458 12407 12507 12643
* 11862 707
* 11880 709
= 12646 12308
= 709 1
+ 1 283
= 5600 12649
spec 15 132 4245
spec 12650 51 12651
= 1 2184
= 2184 1
+ 283 0
s 12655
= 12656 198
add0 132
law 12658
refl 4876
law 12660
subst 12657 4875 132 12659 12661
addS 132 0
law 12663
subst 12654 4876 707 12662 12664
refl 4870
law 12666
subst 12653 4870 707 12665 12667
subst 12648 4870 4624 12652 12668
refl 12645
law 12670
subst 12647 707 4624 12669 12671
* 1 709
= 11856 12673
refl 11853
law 12675
subst 12674 4202 11862 12384 12676
subst 12449 12645 12450 12672 12677
subst 12449 12450 12407 12644 12678
refl 11854
law 12680
subst 12448 11853 12407 12679 12681
subst 11858 12408 11867 12447 12682
subst 11858 11867 11855 12403 12683
subst 11852 11854 11855 12684 4245
mp 10428 11800 12685
mp 10277 10363 12686
= 956 10531
imp 12688 89
all 12689
imp 12690 89
+ 10536 283
= 17 12692
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 12691 12697
imp 12698 89
imp 12699 89
imp 10529 12700
imp 12701 89
imp 12702 89
imp 10513 12703
imp 12704 89
imp 12705 89
imp 253 12706
imp 12707 89
imp 12708 89
imp 237 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
all 12721
imp 12722 89
+ 293 7995
= 10287 12724
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 12723 12731
= 939 10672
imp 12733 89
all 12734
imp 12735 89
+ 10677 260
= 132 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12736 12742
imp 12743 89
= 956 10687
imp 12745 89
all 12746
imp 12747 89
+ 10692 283
= 17 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12748 12754
imp 12755 89
imp 12756 89
imp 12744 12757
imp 12758 89
imp 12759 89
imp 10667 12760
imp 12761 89
imp 12762 89
imp 253 12763
imp 12764 89
imp 12765 89
imp 237 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
+ 889 8149
= 8148 12781
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
all 12786
imp 12787 89
imp 12780 12788
all 12789
spec 12790 5 4245
spec 12732 1 12791
mp 10155 12792 4245
mp 10270 12687 12793
mp 10263 4245 12794
intro 12795
gen 12796
mp 10157 4245 12797
intro 12798
dne 12799
mp 10254 4245 12800
intro 12801
gen 12802
mp 10160 10245 12803
intro 12804
dne 12805
intro 12806
gen 12807
gen 12808
intro 12809
gen 12810
mp 9369 10088 12811
intro 12812
intro 12813
intro 12814
gen 12815
gen 12816
gen 12817
gen 12818
gen 12819
gen 12820
gen 12821
gen 12822
mp 4201 9297 12823
intro 12824
* 221 2030
+ 12826 2032
= 255 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 2724
all 12832
all 12833
all 12834
* 221 1204
+ 12836 1206
s 12837
* 12838 117
s 12839
= 939 12840
imp 12841 89
all 12842
imp 12843 89
* 1 12840
+ 12845 260
= 132 12846
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 12844 12851
imp 12852 89
* 12838 5
s 12854
= 956 12855
imp 12856 89
all 12857
imp 12858 89
* 1 12855
+ 12860 283
= 17 12861
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 12859 12866
imp 12867 89
imp 12868 89
imp 12853 12869
imp 12870 89
imp 12871 89
imp 12835 12872
imp 12873 89
imp 12874 89
imp 253 12875
imp 12876 89
imp 12877 89
imp 237 12878
imp 12879 89
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 893 3202
all 12898
all 12899
all 12900
imp 12901 975
imp 12902 89
imp 12903 89
imp 253 12904
imp 12905 89
imp 12906 89
imp 237 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12924 89
all 12925
imp 12926 89
* 221 267
+ 12928 260
+ 9648 897
s 12930
+ 12931 1
= 12932 302
imp 12933 89
all 12934
imp 12935 89
+ 307 12930
= 267 12937
imp 12938 89
all 12939
imp 12940 89
imp 12941 89
imp 12936 12942
imp 12943 89
imp 12944 9681
imp 12945 89
imp 292 12946
imp 276 12947
imp 893 12948
all 12949
all 12950
all 12951
imp 12952 975
imp 12953 89
imp 12954 89
imp 253 12955
imp 12956 89
imp 12957 89
imp 237 12958
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
all 12978
spec 1082 293 4245
spec 12979 295 12980
spec 12927 12929 12981
= 5385 4179
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
all 12987
imp 12988 89
= 7462 10247
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
all 12994
imp 12995 89
+ 283 117
+ 12997 7461
+ 267 117
+ 12999 2507
= 12998 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
+ 260 17
+ 13008 1329
+ 295 17
+ 13010 7491
= 13009 13011
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
+ 260 1329
= 13019 10256
imp 13020 89
all 13021
imp 13022 89
imp 13023 89
all 13024
imp 13025 89
imp 13018 13026
+ 267 17
+ 13028 897
+ 1805 7995
= 13029 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
+ 267 897
+ 117 7995
= 13038 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13037 13046
all 13047
+ 138 8147
+ 1805 8149
= 13049 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
all 13055
imp 13056 89
+ 132 8147
= 13058 10306
imp 13059 89
all 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 13057 13065
all 13066
all 13067
spec 1994 267 4245
spec 13068 117 13069
spec 13048 283 13070
spec 13027 5 13071
+ 0 7461
= 13073 13000
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
all 13078
imp 13079 89
+ 0 2507
= 12998 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
+ 260 132
+ 13089 1329
+ 0 7491
= 13090 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
+ 0 1329
= 13099 7501
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
all 13104
imp 13105 89
= 13090 7501
imp 13107 89
all 13108
imp 13109 89
imp 13110 89
all 13111
imp 13112 89
imp 13106 13113
imp 13098 13114
+ 267 283
+ 13116 897
= 13117 13039
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
= 7994 10288
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
= 13117 10288
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13131 13138
imp 13124 13139
all 13140
= 13058 10314
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 10321 13148
imp 13065 13149
all 13150
all 13151
spec 1868 267 4245
spec 13152 140 13153
spec 13141 0 13154
spec 13115 623 13155
+ 12826 12827
= 255 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 2724
all 13162
all 13163
all 13164
+ 12836 12837
s 13166
* 13167 117
s 13168
= 1465 13169
imp 13170 89
all 13171
imp 13172 89
* 1 13169
+ 13174 295
= 132 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13173 13180
imp 13181 89
* 13167 5
s 13183
= 1478 13184
imp 13185 89
all 13186
imp 13187 89
* 1 13184
+ 13189 267
= 17 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13188 13195
imp 13196 89
imp 13197 89
imp 13182 13198
imp 13199 89
imp 13200 89
imp 13165 13201
imp 13202 89
imp 13203 89
imp 253 13204
imp 13205 89
imp 13206 89
imp 237 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
= 3207 2732
imp 13222 89
all 13223
imp 13224 89
+ 2737 894
= 132 13226
imp 13227 89
all 13228
imp 13229 89
imp 13230 89
imp 13225 13231
imp 13232 89
= 2729 2747
imp 13234 89
all 13235
imp 13236 89
+ 2752 896
= 17 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13237 13243
imp 13244 89
imp 13245 89
imp 13233 13246
imp 13247 89
imp 13248 89
imp 2728 13249
imp 13250 89
imp 13251 89
imp 253 13252
imp 13253 89
imp 13254 89
imp 237 13255
imp 13256 89
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
all 13267
imp 13268 89
* 221 2281
+ 13270 2030
= 255 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 3202
all 13276
all 13277
all 13278
s 3778
* 13280 117
s 13281
= 1478 13282
imp 13283 89
all 13284
imp 13285 89
* 1 13282
+ 13287 267
= 132 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13286 13293
imp 13294 89
* 13280 5
s 13296
= 939 13297
imp 13298 89
all 13299
imp 13300 89
* 1 13297
+ 13302 260
= 17 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13301 13308
imp 13309 89
imp 13310 89
imp 13295 13311
imp 13312 89
imp 13313 89
imp 13279 13314
imp 13315 89
imp 13316 89
imp 253 13317
imp 13318 89
imp 13319 89
imp 237 13320
imp 13321 89
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
all 13332
imp 13333 89
+ 13270 13271
= 255 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 3202
all 13340
all 13341
all 13342
+ 3777 3778
s 13344
* 13345 117
s 13346
= 2341 13347
imp 13348 89
all 13349
imp 13350 89
* 1 13347
+ 13352 293
= 132 13353
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 13351 13358
imp 13359 89
* 13345 5
s 13361
= 956 13362
imp 13363 89
all 13364
imp 13365 89
* 1 13362
+ 13367 283
= 17 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13366 13373
imp 13374 89
imp 13375 89
imp 13360 13376
imp 13377 89
imp 13378 89
imp 13343 13379
imp 13380 89
imp 13381 89
imp 253 13382
imp 13383 89
imp 13384 89
imp 237 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 13399 13098
imp 13334 13400
imp 10476 13401
imp 3423 13402
* 221 2686
+ 13404 2281
= 255 13405
imp 13406 89
all 13407
imp 13408 89
imp 13409 9685
all 13410
all 13411
all 13412
* 221 2032
+ 13414 1533
s 13415
* 13416 117
s 13417
= 1465 13418
imp 13419 89
all 13420
imp 13421 89
* 1 13418
+ 13423 295
= 132 13424
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 13422 13429
imp 13430 89
* 13416 5
s 13432
= 1478 13433
imp 13434 89
all 13435
imp 13436 89
* 1 13433
+ 13438 267
= 17 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 13437 13444
imp 13445 89
imp 13446 89
imp 13431 13447
imp 13448 89
imp 13449 89
imp 13413 13450
imp 13451 89
imp 13452 89
imp 253 13453
imp 13454 89
imp 13455 89
imp 237 13456
imp 13457 89
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
+ 13404 13405
= 255 13471
imp 13472 89
all 13473
imp 13474 89
imp 13475 9685
all 13476
all 13477
all 13478
+ 13414 13415
s 13480
* 13481 117
s 13482
= 939 13483
imp 13484 89
all 13485
imp 13486 89
* 1 13483
+ 13488 260
= 132 13489
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 13487 13494
imp 13495 89
* 13481 5
s 13497
= 956 13498
imp 13499 89
all 13500
imp 13501 89
* 1 13498
+ 13503 283
= 17 13504
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 13502 13509
imp 13510 89
imp 13511 89
imp 13496 13512
imp 13513 89
imp 13514 89
imp 13479 13515
imp 13516 89
imp 13517 89
imp 253 13518
imp 13519 89
imp 13520 89
imp 237 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
+ 2631 897
+ 0 7995
= 13536 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13535 13544
imp 13470 13545
imp 10503 13546
imp 10479 13547
all 13548
* 221 3164
+ 13550 2686
= 255 13551
imp 13552 89
all 13553
imp 13554 89
imp 13555 4377
all 13556
all 13557
all 13558
s 12827
* 13560 117
s 13561
= 2341 13562
imp 13563 89
all 13564
imp 13565 89
* 1 13562
+ 13567 293
= 132 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13566 13573
imp 13574 89
* 13560 5
s 13576
= 1478 13577
imp 13578 89
all 13579
imp 13580 89
* 1 13577
+ 13582 267
= 17 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13581 13588
imp 13589 89
imp 13590 89
imp 13575 13591
imp 13592 89
imp 13593 89
imp 13559 13594
imp 13595 89
imp 13596 89
imp 253 13597
imp 13598 89
imp 13599 89
imp 237 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
+ 13550 13551
= 255 13615
imp 13616 89
all 13617
imp 13618 89
imp 13619 4377
all 13620
all 13621
all 13622
s 13157
* 13624 117
s 13625
= 939 13626
imp 13627 89
all 13628
imp 13629 89
* 1 13626
+ 13631 260
= 132 13632
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 13630 13637
imp 13638 89
* 13624 5
s 13640
= 956 13641
imp 13642 89
all 13643
imp 13644 89
* 1 13641
+ 13646 283
= 17 13647
imp 13648 89
all 13649
imp 13650 89
imp 13651 89
imp 13645 13652
imp 13653 89
imp 13654 89
imp 13639 13655
imp 13656 89
imp 13657 89
imp 13623 13658
imp 13659 89
imp 13660 89
imp 253 13661
imp 13662 89
imp 13663 89
imp 237 13664
imp 13665 89
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
all 13676
imp 13677 89
+ 117 260
+ 13679 8147
+ 0 8149
= 13680 13681
imp 13682 89
all 13683
imp 13684 89
imp 13685 89
all 13686
imp 13687 89
imp 13678 13688
imp 13614 13689
imp 10657 13690
imp 5361 13691
all 13692
all 13693
* 221 4340
+ 13695 3164
= 255 13696
imp 13697 89
all 13698
imp 13699 89
imp 13700 4445
all 13701
all 13702
all 13703
s 13271
* 13705 117
s 13706
= 1465 13707
imp 13708 89
all 13709
imp 13710 89
* 1 13707
+ 13712 295
= 132 13713
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 13711 13718
imp 13719 89
* 13705 5
s 13721
= 1478 13722
imp 13723 89
all 13724
imp 13725 89
* 1 13722
+ 13727 267
= 17 13728
imp 13729 89
all 13730
imp 13731 89
imp 13732 89
imp 13726 13733
imp 13734 89
imp 13735 89
imp 13720 13736
imp 13737 89
imp 13738 89
imp 13704 13739
imp 13740 89
imp 13741 89
imp 253 13742
imp 13743 89
imp 13744 89
imp 237 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
+ 13695 13696
= 255 13760
imp 13761 89
all 13762
imp 13763 89
imp 13764 4445
all 13765
all 13766
all 13767
s 13335
* 13769 117
s 13770
= 939 13771
imp 13772 89
all 13773
imp 13774 89
* 1 13771
+ 13776 260
= 132 13777
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
imp 13775 13782
imp 13783 89
* 13769 5
s 13785
= 956 13786
imp 13787 89
all 13788
imp 13789 89
* 1 13786
+ 13791 283
= 17 13792
imp 13793 89
all 13794
imp 13795 89
imp 13796 89
imp 13790 13797
imp 13798 89
imp 13799 89
imp 13784 13800
imp 13801 89
imp 13802 89
imp 13768 13803
imp 13804 89
imp 13805 89
imp 253 13806
imp 13807 89
imp 13808 89
imp 237 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
+ 2631 1207
+ 0 4779
= 13824 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
all 13830
imp 13831 89
imp 13823 13832
imp 13759 13833
imp 10822 13834
imp 5372 13835
all 13836
all 13837
all 13838
= 2341 5735
imp 13840 89
all 13841
imp 13842 89
+ 5740 293
= 17 13844
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 13843 13849
imp 13850 89
imp 13851 89
imp 5872 13852
imp 13853 89
imp 13854 89
imp 5717 13855
imp 13856 89
imp 13857 89
imp 253 13858
imp 13859 89
imp 13860 89
imp 237 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13872 89
all 13873
imp 13874 89
* 221 4338
+ 13876 4340
= 255 13877
imp 13878 89
all 13879
imp 13880 89
imp 13881 5632
all 13882
all 13883
all 13884
s 13405
* 13886 117
s 13887
= 1465 13888
imp 13889 89
all 13890
imp 13891 89
* 1 13888
+ 13893 295
= 132 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13892 13899
imp 13900 89
* 13886 5
s 13902
= 1478 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 267
= 17 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
imp 13916 89
imp 13901 13917
imp 13918 89
imp 13919 89
imp 13885 13920
imp 13921 89
imp 13922 89
imp 253 13923
imp 13924 89
imp 13925 89
imp 237 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
+ 13876 13877
= 255 13941
imp 13942 89
all 13943
imp 13944 89
imp 13945 5632
all 13946
all 13947
all 13948
s 13471
* 13950 117
s 13951
= 939 13952
imp 13953 89
all 13954
imp 13955 89
* 1 13952
+ 13957 260
= 132 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13956 13963
imp 13964 89
* 13950 5
s 13966
= 956 13967
imp 13968 89
all 13969
imp 13970 89
* 1 13967
+ 13972 283
= 17 13973
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 13971 13978
imp 13979 89
imp 13980 89
imp 13965 13981
imp 13982 89
imp 13983 89
imp 13949 13984
imp 13985 89
imp 13986 89
imp 253 13987
imp 13988 89
imp 13989 89
imp 237 13990
imp 13991 89
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
+ 2631 1535
+ 0 4798
= 14005 14006
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14004 14013
imp 13940 14014
imp 13875 14015
imp 5591 14016
all 14017
all 14018
all 14019
all 14020
= 2324 5958
imp 14022 89
all 14023
imp 14024 89
+ 5963 889
= 132 14026
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 14025 14031
imp 14032 89
imp 14033 11135
imp 14034 89
imp 14035 89
imp 5955 14036
imp 14037 89
imp 14038 89
imp 253 14039
imp 14040 89
imp 14041 89
imp 237 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 14053 89
all 14054
imp 14055 89
* 221 4407
+ 14057 4338
= 255 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 5855
all 14063
all 14064
all 14065
s 13551
* 14067 117
s 14068
= 1465 14069
imp 14070 89
all 14071
imp 14072 89
* 1 14069
+ 14074 295
= 132 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14073 14080
imp 14081 89
* 14067 5
s 14083
= 1478 14084
imp 14085 89
all 14086
imp 14087 89
* 1 14084
+ 14089 267
= 17 14090
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 14088 14095
imp 14096 89
imp 14097 89
imp 14082 14098
imp 14099 89
imp 14100 89
imp 14066 14101
imp 14102 89
imp 14103 89
imp 253 14104
imp 14105 89
imp 14106 89
imp 237 14107
imp 14108 89
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
all 14119
imp 14120 89
+ 14057 14058
= 255 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 5855
all 14127
all 14128
all 14129
s 13615
* 14131 117
s 14132
= 939 14133
imp 14134 89
all 14135
imp 14136 89
* 1 14133
+ 14138 260
= 132 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14137 14144
imp 14145 89
* 14131 5
s 14147
= 956 14148
imp 14149 89
all 14150
imp 14151 89
* 1 14148
+ 14153 283
= 17 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14152 14159
imp 14160 89
imp 14161 89
imp 14146 14162
imp 14163 89
imp 14164 89
imp 14130 14165
imp 14166 89
imp 14167 89
imp 253 14168
imp 14169 89
imp 14170 89
imp 237 14171
imp 14172 89
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
all 14183
imp 14184 89
imp 14185 2642
imp 14121 14186
imp 14056 14187
imp 5794 14188
all 14189
all 14190
all 14191
all 14192
all 14193
* 221 4476
+ 14195 1204
= 255 14196
imp 14197 89
all 14198
imp 14199 89
imp 14200 6094
all 14201
all 14202
all 14203
+ 13695 896
s 14205
* 14206 117
s 14207
= 939 14208
imp 14209 89
all 14210
imp 14211 89
* 1 14208
+ 14213 260
= 132 14214
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 14212 14219
imp 14220 89
* 14206 5
s 14222
= 956 14223
imp 14224 89
all 14225
imp 14226 89
* 1 14223
+ 14228 283
= 17 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14227 14234
imp 14235 89
imp 14236 89
imp 14221 14237
imp 14238 89
imp 14239 89
imp 14204 14240
imp 14241 89
imp 14242 89
imp 253 14243
imp 14244 89
imp 14245 89
imp 237 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 14260 2642
imp 6171 14261
imp 11341 14262
imp 6033 14263
all 14264
all 14265
all 14266
all 14267
all 14268
all 14269
+ 2195 295
imp 6376 3602
imp 14272 89
imp 14273 89
imp 253 14274
imp 14275 89
imp 14276 89
imp 237 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
imp 3782 6319
all 14292
all 14293
all 14294
imp 14295 3822
imp 14296 89
imp 14297 89
imp 253 14298
imp 14299 89
imp 14300 89
imp 237 14301
imp 14302 89
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 2642
imp 11523 14316
imp 14291 14317
imp 6258 14318
all 14319
all 14320
all 14321
all 14322
all 14323
all 14324
all 14325
= 6482 3727
+ 6500 2033
s 14328
+ 14329 1
= 14330 302
imp 14331 89
all 14332
imp 14333 89
+ 307 14328
= 267 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14334 14340
imp 14341 89
imp 14342 6533
imp 14343 89
imp 292 14344
imp 276 14345
imp 2384 14346
all 14347
all 14348
all 14349
imp 14350 3602
imp 14351 89
imp 14352 89
imp 253 14353
imp 14354 89
imp 14355 89
imp 237 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
imp 2280 14346
all 14371
all 14372
all 14373
imp 14374 3650
imp 14375 89
imp 14376 89
imp 253 14377
imp 14378 89
imp 14379 89
imp 237 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 3782 14346
all 14395
all 14396
all 14397
imp 14398 3822
imp 14399 89
imp 14400 89
imp 253 14401
imp 14402 89
imp 14403 89
imp 237 14404
imp 14405 89
imp 14406 89
all 14407
imp 14408 89
imp 14409 89
all 14410
imp 14411 89
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
imp 14418 2642
imp 14394 14419
imp 14370 14420
imp 14327 14421
all 14422
all 14423
all 14424
all 14425
all 14426
all 14427
all 14428
all 14429
spec 3855 896 4245
spec 14430 889 14431
spec 14326 293 14432
spec 14270 14271 14433
spec 14194 267 14434
spec 14021 260 14435
spec 13839 5 14436
spec 13694 1 14437
spec 13549 117 14438
spec 13403 17 14439
mp 2675 14440 4245
mp 13269 14441 4245
mp 12892 14442 4245
imp 8823 3202
all 14444
all 14445
all 14446
imp 14447 11832
imp 14448 89
imp 14449 89
imp 253 14450
imp 14451 89
imp 14452 89
imp 237 14453
imp 14454 89
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
all 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
+ 3859 295
+ 2195 14271
+ 4202 293
= 14470 1
+ 293 293
+ 293 14472
+ 293 14473
+ 295 14474
* 221 889
+ 14476 293
+ 14476 14477
= 1 14478
= 14478 1
+ 295 14472
+ 14472 14481
+ 11860 11965
= 14483 1
+ 295 14473
+ 293 14485
+ 889 4297
+ 293 3428
= 14487 14488
spec 12214 295 12215
spec 14489 14473 14490
+ 293 14481
+ 293 14492
+ 889 11996
= 14494 3428
spec 14489 14472 14490
refl 14493
law 14497
subst 14495 14492 14485 14496 14498
+ 11860 1
+ 889 3428
= 14500 14501
+ 896 5
+ 14503 1
= 14504 12211
all 14505
spec 23 293 4245
spec 14506 293 14507
spec 14502 14481 14508
subst 14484 14493 14486 14499 14509
subst 14484 14486 14475 14491 14510
+ 14472 14271
+ 11860 14477
= 14513 14500
= 14477 1
+ 14472 295
+ 11860 293
= 14517 1
+ 293 4215
spec 14489 293 14490
+ 293 295
+ 293 14521
+ 889 12107
= 14523 3428
spec 12202 295 12203
refl 14522
law 14526
subst 14524 14521 4215 14525 14527
spec 14502 295 14508
subst 14518 14522 14519 14528 14529
subst 14518 14519 14481 14520 14530
+ 1 293
= 14477 14532
= 14476 1
* 4896 293
= 12331 1
* 51 293
+ 14537 14537
= 12340 1
+ 293 14537
= 12343 3428
spec 56 293 4245
refl 14540
law 14543
subst 14541 14537 293 14542 14544
+ 1 12320
= 12340 14546
refl 14538
law 14548
subst 14547 14537 293 14542 14549
subst 14539 14540 14472 14545 14550
spec 4940 293 4947
subst 14536 14538 14472 14551 14552
* 1 889
= 14476 14554
refl 2195
law 14556
subst 14555 221 4896 5057 14557
subst 14534 14535 14472 14553 14558
refl 14271
law 14560
subst 14533 2195 14472 14559 14561
subst 14515 14516 14481 14531 14562
refl 14512
law 14564
subst 14514 14271 14481 14563 14565
+ 1 14477
= 14478 14567
refl 14469
law 14569
subst 14568 2195 14472 14559 14570
subst 14480 14512 14482 14566 14571
subst 14480 14482 14475 14511 14572
subst 14479 14469 14475 14573 14570
+ 14474 295
+ 11862 293
= 14576 1
+ 14473 295
+ 293 14578
+ 11861 293
+ 889 14580
= 14581 3428
= 14580 1
+ 293 14516
+ 889 14517
= 14585 3428
refl 14584
law 14587
subst 14586 14516 14481 14531 14588
+ 11861 1
+ 889 14500
= 14590 14591
spec 14506 14472 14507
spec 14592 295 14593
subst 14583 14584 14492 14589 14594
subst 14583 14492 14485 14496 14595
refl 14579
law 14597
subst 14582 14578 14485 14596 14598
+ 11862 1
+ 889 14590
= 14600 14601
spec 14506 14473 14507
spec 14602 295 14603
subst 14577 14579 14486 14599 14604
subst 14577 14486 14475 14491 14605
= 14470 14532
= 4202 1
* 4898 293
= 12317 1
* 4897 293
+ 14537 14611
= 12322 1
+ 293 14611
= 12327 3428
= 12321 1
+ 14537 14535
= 12332 1
+ 293 14535
= 12336 3428
refl 14619
law 14621
subst 14620 14535 14472 14553 14622
+ 1 12331
= 12332 14624
refl 14617
law 14626
subst 14625 14537 293 14542 14627
subst 14618 14619 14473 14623 14628
spec 4961 293 4962
subst 14616 14617 14473 14629 14630
refl 14614
law 14632
subst 14615 14611 14473 14631 14633
+ 1 12321
= 12322 14635
refl 14612
law 14637
subst 14636 14537 293 14542 14638
subst 14613 14614 14474 14634 14639
spec 4976 293 4977
subst 14610 14612 14474 14640 14641
= 4202 14554
refl 3859
law 14644
subst 14643 3858 4898 5067 14645
subst 14608 14609 14474 14642 14646
refl 14468
law 14648
subst 14607 3859 14474 14647 14649
subst 14471 14575 14475 14606 14650
subst 14471 14475 14469 14574 14651
subst 14467 14468 14469 14652 4245
mp 13221 14443 14653
mp 13088 13156 14654
+ 12999 7461
= 14656 13081
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
all 14661
imp 14662 89
+ 295 132
+ 14664 1329
= 14665 7501
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
+ 17 1329
+ 14664 7491
= 14673 14674
imp 14675 89
all 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14672 14681
+ 17 897
= 14683 13039
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
imp 13131 14690
all 14691
spec 1795 267 4245
spec 14692 623 14693
spec 14682 0 14694
refl 0
law 14696
= 14673 13091
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
+ 5 283
= 1 13008
+ 1 260
= 2951 14707
spec 15 283 4245
spec 14708 5 14709
refl 623
law 14711
subst 14706 623 14705 14710 14712
imp 2788 2562
imp 14714 89
imp 14715 89
imp 253 14716
imp 14717 89
imp 14718 89
imp 237 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 3266 2764
imp 14734 89
imp 14735 89
imp 253 14736
imp 14737 89
imp 14738 89
imp 237 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
imp 14744 89
all 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
all 14751
imp 14752 89
= 956 13297
imp 14754 89
all 14755
imp 14756 89
+ 13302 283
= 17 14758
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
imp 14757 14763
imp 14764 89
imp 14765 89
imp 13295 14766
imp 14767 89
imp 14768 89
imp 13279 14769
imp 14770 89
imp 14771 89
imp 253 14772
imp 14773 89
imp 14774 89
imp 237 14775
imp 14776 89
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
+ 132 295
+ 14790 1329
= 14791 13091
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
all 14796
imp 14797 89
imp 14789 14798
imp 14753 14799
imp 10476 14800
imp 3423 14801
imp 9689 3242
imp 14803 89
imp 14804 89
imp 253 14805
imp 14806 89
imp 14807 89
imp 237 14808
imp 14809 89
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
all 14814
imp 14815 89
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
all 14820
imp 14821 89
= 939 13418
imp 14823 89
all 14824
imp 14825 89
+ 13423 260
= 132 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
imp 14826 14832
imp 14833 89
= 956 13433
imp 14835 89
all 14836
imp 14837 89
+ 13438 283
= 17 14839
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 14838 14844
imp 14845 89
imp 14846 89
imp 14834 14847
imp 14848 89
imp 14849 89
imp 13413 14850
imp 14851 89
imp 14852 89
imp 253 14853
imp 14854 89
imp 14855 89
imp 237 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
all 14868
imp 14869 89
+ 117 293
+ 14871 897
= 14872 13537
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14870 14879
imp 14822 14880
imp 10503 14881
imp 10479 14882
all 14883
= 5298 5284
imp 14885 89
all 14886
imp 14887 89
+ 5289 1206
= 132 14889
imp 14890 89
all 14891
imp 14892 89
imp 14893 89
imp 14888 14894
imp 14895 89
= 1478 5300
imp 14897 89
all 14898
imp 14899 89
+ 5305 267
= 17 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14900 14906
imp 14907 89
imp 14908 89
imp 14896 14909
imp 14910 89
imp 14911 89
imp 5280 14912
imp 14913 89
imp 14914 89
imp 253 14915
imp 14916 89
imp 14917 89
imp 237 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
= 939 13562
imp 14933 89
all 14934
imp 14935 89
+ 13567 260
= 132 14937
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
imp 14936 14942
imp 14943 89
= 956 13577
imp 14945 89
all 14946
imp 14947 89
+ 13582 283
= 17 14949
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 14948 14954
imp 14955 89
imp 14956 89
imp 14944 14957
imp 14958 89
imp 14959 89
imp 13559 14960
imp 14961 89
imp 14962 89
imp 253 14963
imp 14964 89
imp 14965 89
imp 237 14966
imp 14967 89
imp 14968 89
all 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
+ 117 889
+ 14981 8147
= 14982 13681
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 14980 14989
imp 14932 14990
imp 10657 14991
imp 5361 14992
all 14993
all 14994
= 1465 5220
imp 14996 89
all 14997
imp 14998 89
+ 5225 295
= 132 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14999 15005
imp 15006 89
= 1478 5235
imp 15008 89
all 15009
imp 15010 89
+ 5240 267
= 17 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15011 15017
imp 15018 89
imp 15019 89
imp 15007 15020
imp 15021 89
imp 15022 89
imp 5397 15023
imp 15024 89
imp 15025 89
imp 253 15026
imp 15027 89
imp 15028 89
imp 237 15029
imp 15030 89
imp 15031 89
all 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
= 939 13707
imp 15044 89
all 15045
imp 15046 89
+ 13712 260
= 132 15048
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
imp 15047 15053
imp 15054 89
= 956 13722
imp 15056 89
all 15057
imp 15058 89
+ 13727 283
= 17 15060
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15059 15065
imp 15066 89
imp 15067 89
imp 15055 15068
imp 15069 89
imp 15070 89
imp 13704 15071
imp 15072 89
imp 15073 89
imp 253 15074
imp 15075 89
imp 15076 89
imp 237 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
all 15086
imp 15087 89
imp 15088 89
all 15089
imp 15090 89
imp 15091 13832
imp 15043 15092
imp 10822 15093
imp 5372 15094
all 15095
all 15096
all 15097
= 1465 5519
imp 15099 89
all 15100
imp 15101 89
+ 5524 295
= 132 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
imp 15102 15108
imp 15109 89
= 1478 5534
imp 15111 89
all 15112
imp 15113 89
+ 5539 267
= 17 15115
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 15114 15120
imp 15121 89
imp 15122 89
imp 15110 15123
imp 15124 89
imp 15125 89
imp 5636 15126
imp 15127 89
imp 15128 89
imp 253 15129
imp 15130 89
imp 15131 89
imp 237 15132
imp 15133 89
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
= 939 13888
imp 15147 89
all 15148
imp 15149 89
+ 13893 260
= 132 15151
imp 15152 89
all 15153
imp 15154 89
imp 15155 89
imp 15150 15156
imp 15157 89
= 956 13903
imp 15159 89
all 15160
imp 15161 89
+ 13908 283
= 17 15163
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 15162 15168
imp 15169 89
imp 15170 89
imp 15158 15171
imp 15172 89
imp 15173 89
imp 13885 15174
imp 15175 89
imp 15176 89
imp 253 15177
imp 15178 89
imp 15179 89
imp 237 15180
imp 15181 89
imp 15182 89
all 15183
imp 15184 89
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
all 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
imp 15194 14013
imp 15146 15195
imp 13875 15196
imp 5591 15197
all 15198
all 15199
all 15200
all 15201
= 1465 5720
imp 15203 89
all 15204
imp 15205 89
+ 5725 295
= 132 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 15206 15212
imp 15213 89
= 1478 5735
imp 15215 89
all 15216
imp 15217 89
+ 5740 267
= 17 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15218 15224
imp 15225 89
imp 15226 89
imp 15214 15227
imp 15228 89
imp 15229 89
imp 5859 15230
imp 15231 89
imp 15232 89
imp 253 15233
imp 15234 89
imp 15235 89
imp 237 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
all 15242
imp 15243 89
imp 15244 89
all 15245
imp 15246 89
imp 15247 89
all 15248
imp 15249 89
= 939 14069
imp 15251 89
all 15252
imp 15253 89
+ 14074 260
= 132 15255
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
imp 15254 15260
imp 15261 89
= 956 14084
imp 15263 89
all 15264
imp 15265 89
+ 14089 283
= 17 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 15266 15272
imp 15273 89
imp 15274 89
imp 15262 15275
imp 15276 89
imp 15277 89
imp 14066 15278
imp 15279 89
imp 15280 89
imp 253 15281
imp 15282 89
imp 15283 89
imp 237 15284
imp 15285 89
imp 15286 89
all 15287
imp 15288 89
imp 15289 89
all 15290
imp 15291 89
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 2642
imp 15250 15299
imp 14056 15300
imp 5794 15301
all 15302
all 15303
all 15304
all 15305
all 15306
spec 14270 295 14433
spec 15307 267 15308
spec 15202 260 15309
spec 15098 283 15310
spec 14995 132 15311
spec 14884 5 15312
spec 14802 1 15313
mp 2675 15314 4245
mp 13269 15315 4245
mp 14733 15316 4245
mp 12892 15317 4245
subst 14704 14705 623 14713 15318
subst 14672 0 0 14697 15319
mp 14663 14695 15320
mp 13080 14655 15321
mp 13007 13072 15322
mp 12996 4245 15323
intro 15324
gen 15325
mp 12894 4245 15326
intro 15327
dne 15328
mp 12989 4245 15329
intro 15330
gen 15331
mp 12897 12982 15332
intro 15333
dne 15334
intro 15335
intro 15336
intro 15337
intro 15338
gen 15339
gen 15340
gen 15341
gen 15342
gen 15343
gen 15344
gen 15345
gen 15346
gen 15347
gen 15348
mp 4104 12825 15349
intro 15350
imp 3553 89
imp 4406 89
+ 4408 897
s 15354
+ 15355 1
= 15356 302
imp 15357 89
all 15358
imp 15359 89
+ 307 15354
= 267 15361
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
imp 15360 15366
imp 15367 89
imp 15368 4441
imp 15369 89
imp 292 15370
imp 276 15371
imp 893 15372
all 15373
all 15374
all 15375
imp 15376 975
imp 15377 89
imp 15378 89
imp 253 15379
imp 15380 89
imp 15381 89
imp 237 15382
imp 15383 89
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
all 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
all 15400
imp 15401 89
all 15402
spec 1082 896 4245
spec 15403 889 15404
spec 15353 1 15405
= 4215 4202
= 4314 4250
= 118 2186
imp 15409 89
all 15410
+ 14981 1
+ 2186 889
= 15412 15413
imp 15414 89
all 15415
imp 15416 89
* 221 1206
+ 15418 5
= 9198 15419
imp 15420 89
all 15421
imp 15422 89
= 133 15418
imp 15424 89
all 15425
imp 15426 89
imp 15423 15427
+ 623 1
= 15429 18
imp 15430 89
all 15431
imp 15432 89
imp 15433 7404
all 15434
* 221 896
spec 171 17 4245
spec 15435 15436 15437
spec 15428 293 15438
+ 2186 2186
+ 15440 1
= 15441 15413
imp 15442 89
all 15443
imp 15444 89
= 15412 15440
imp 15446 89
all 15447
imp 15448 89
+ 132 896
+ 15450 1
+ 15418 15418
= 15451 15452
imp 15453 89
all 15454
imp 15455 89
+ 15452 1
= 15457 5
imp 15458 89
all 15459
imp 15460 89
= 15451 5
imp 15462 89
all 15463
imp 15464 89
imp 15461 15465
imp 15456 15466
+ 15436 293
+ 283 894
+ 15469 1
= 15470 17
imp 15471 89
all 15472
imp 15473 89
= 15470 5
imp 15475 89
all 15476
imp 15477 89
imp 113 15478
imp 15474 15479
all 15480
+ 15436 15436
+ 17 293
spec 130 15483 4245
spec 15481 15482 15484
spec 15467 15468 15485
= 15483 15482
= 14981 1
imp 15488 15465
spec 115 15483 4245
spec 15489 15482 15490
+ 293 17
+ 889 117
= 15493 1
= 4034 1
= 1 15440
= 15440 1
+ 11878 11878
+ 4604 1
+ 894 5350
= 15499 15500
+ 1206 5
+ 15502 1
= 15503 9033
all 15504
spec 23 896 4245
spec 15505 896 15506
spec 15501 11878 15507
+ 11878 15436
+ 4604 2186
= 15510 15499
= 2186 1
= 4913 1
= 4922 1
= 4925 5350
spec 56 896 4245
refl 12344
law 15517
subst 15515 12323 896 15516 15518
+ 1 4902
= 4922 15520
refl 12341
law 15522
subst 15521 12323 896 15516 15523
subst 15514 12344 11878 15519 15524
spec 4940 896 4947
subst 15513 12341 11878 15525 15526
* 1 894
= 2186 15528
refl 15436
law 15530
subst 15529 221 4896 5057 15531
subst 15512 12333 11878 15527 15532
refl 15509
law 15534
subst 15511 15436 11878 15533 15535
+ 1 2186
= 15440 15537
refl 15482
law 15539
subst 15538 15436 11878 15533 15540
subst 15497 15509 15498 15536 15541
subst 15497 15498 11880 15508 15542
subst 15496 15482 11880 15543 15540
= 4899 1
= 4904 1
= 4909 5350
= 4903 1
= 4914 1
= 4918 5350
refl 12337
law 15551
subst 15550 12333 11878 15527 15552
+ 1 4913
= 4914 15554
refl 12334
law 15556
subst 15555 12323 896 15516 15557
subst 15549 12337 11879 15553 15558
spec 4961 896 4962
subst 15548 12334 11879 15559 15560
refl 12328
law 15562
subst 15547 12324 11879 15561 15563
+ 1 4903
= 4904 15565
refl 12325
law 15567
subst 15566 12323 896 15516 15568
subst 15546 12328 11880 15564 15569
spec 4976 896 4977
subst 15545 12325 11880 15570 15571
= 4034 15528
refl 4250
law 15574
subst 15573 3858 4898 5067 15575
subst 15495 12318 11880 15572 15576
subst 15495 11880 15482 15544 15577
subst 15494 4250 15482 15578 4245
= 1 15493
spec 12202 17 12203
refl 15492
law 15582
subst 15580 15492 15483 15581 15583
subst 15488 15492 15482 15579 15584
mp 15487 15491 15585
mp 15449 15486 15586
+ 15413 1
= 15588 15413
imp 15589 89
all 15590
imp 15591 89
+ 15418 896
= 15457 15593
imp 15594 89
all 15595
imp 15596 89
+ 15593 1
= 15598 5
imp 15599 89
all 15600
imp 15601 89
imp 15602 15461
imp 15597 15603
+ 12836 12836
+ 15605 1
= 15606 17
imp 15607 89
all 15608
imp 15609 89
= 15606 5
imp 15611 89
all 15612
imp 15613 89
imp 113 15614
imp 15610 15615
all 15616
spec 130 15482 4245
spec 15617 15468 15618
spec 15604 15468 15619
+ 2186 1
= 15621 889
imp 15622 89
all 15623
imp 15624 89
= 15621 2186
imp 15626 89
all 15627
imp 15628 89
+ 15418 1
= 15630 15418
imp 15631 89
all 15632
imp 15633 89
= 15630 5
imp 15635 89
all 15636
imp 15637 89
= 15457 15419
imp 15639 89
all 15640
imp 15641 89
imp 15638 15642
imp 15634 15643
+ 12836 1
= 15645 12836
imp 15646 89
all 15647
imp 15648 89
+ 12836 17
+ 15650 1
+ 12836 5
= 15651 15652
imp 15653 89
all 15654
imp 15655 89
imp 113 15656
imp 15649 15657
all 15658
+ 3777 1
= 15660 117
imp 15661 89
all 15662
imp 15663 89
+ 3777 17
+ 15665 1
= 15666 140
imp 15667 89
all 15668
imp 15669 89
imp 113 15670
imp 15664 15671
all 15672
all 15673
spec 149 15436 4245
spec 15674 15436 15675
spec 15659 15436 15676
spec 15644 293 15677
spec 97 15436 4245
mp 15629 15678 15679
= 3428 2186
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
= 9098 5
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
= 8 896
imp 15691 89
all 15692
imp 15693 89
imp 15690 15694
spec 211 293 4245
spec 15695 15436 15696
mp 15685 15697 4245
mp 15625 15680 15698
mp 15445 15620 15699
= 15468 15468
= 15413 1
imp 15702 15602
spec 115 15468 4245
spec 15703 15468 15704
refl 15468
law 15706
mp 15701 15705 15707
mp 15592 15700 15708
mp 15445 15587 15709
mp 15417 15439 15710
= 4326 4034
= 9098 4119
= 1 894
imp 5450 4377
all 15715
all 15716
all 15717
imp 15718 5488
imp 15719 89
imp 15720 89
imp 253 15721
imp 15722 89
imp 15723 89
imp 237 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
all 15736
imp 15737 89
= 1204 221
= 894 51
= 896 221
imp 15741 89
imp 3367 15742
= 117 221
= 896 0
imp 15745 89
imp 15744 15746
imp 15747 89
imp 15743 15748
imp 15749 89
imp 15740 15750
imp 15739 15751
+ 132 2632
= 15753 5338
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
all 15758
imp 15759 89
= 5350 15418
imp 15761 89
all 15762
imp 15763 89
= 5600 12836
imp 15765 89
all 15766
imp 15767 89
= 4658 12836
imp 15769 89
all 15770
imp 15771 89
+ 283 296
= 15773 5386
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
all 15778
imp 15779 89
= 1533 221
= 1206 51
imp 3435 89
imp 3136 15783
= 132 221
= 894 0
imp 15786 89
imp 15785 15787
imp 15788 89
imp 15784 15789
imp 15790 89
imp 15782 15791
imp 15781 15792
imp 1203 4445
all 15794
all 15795
all 15796
imp 15797 1494
imp 15798 89
imp 15799 89
imp 253 15800
imp 15801 89
imp 15802 89
imp 237 15803
imp 15804 89
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
all 15815
imp 15816 89
= 132 894
imp 5571 15818
imp 5446 15819
imp 15817 15820
imp 15793 15821
imp 15780 15822
imp 15772 15823
imp 15768 15824
imp 5372 15825
imp 5369 15826
= 2951 3777
imp 15828 89
all 15829
imp 15830 89
= 4662 3777
imp 15832 89
all 15833
imp 15834 89
= 5808 5605
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
all 15840
imp 15841 89
= 2032 221
= 1204 51
= 283 0
= 1206 221
imp 15846 89
imp 15845 15847
= 283 221
= 1206 0
imp 15850 89
imp 15849 15851
imp 15852 89
imp 15848 15853
imp 15854 89
imp 15844 15855
imp 15843 15856
imp 1599 5632
all 15858
all 15859
all 15860
= 1465 1620
imp 15862 89
all 15863
imp 15864 89
+ 1625 295
= 17 15866
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 15865 15871
imp 15872 89
imp 15873 89
imp 5924 15874
imp 15875 89
imp 15876 89
imp 15861 15877
imp 15878 89
imp 15879 89
imp 253 15880
imp 15881 89
imp 15882 89
imp 237 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
all 15892
imp 15893 89
imp 15894 89
all 15895
imp 15896 89
= 283 1206
imp 5772 15898
imp 5685 15899
imp 15897 15900
imp 15857 15901
imp 15842 15902
imp 15835 15903
imp 15831 15904
imp 5591 15905
imp 5588 15906
all 15907
= 3549 13414
imp 15909 89
all 15910
imp 15911 89
= 5799 13414
imp 15913 89
all 15914
imp 15915 89
= 3554 5809
imp 15917 89
all 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
= 2030 221
= 1533 51
imp 15739 89
imp 2889 15926
= 1204 0
imp 15928 89
imp 3135 15929
imp 15930 89
imp 15927 15931
imp 15932 89
imp 15925 15933
imp 15924 15934
imp 2280 5855
all 15936
all 15937
all 15938
imp 15939 2360
imp 15940 89
imp 15941 89
imp 253 15942
imp 15943 89
imp 15944 89
imp 237 15945
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
all 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
all 15957
imp 15958 89
imp 5872 15227
imp 15960 89
imp 15961 89
imp 5859 15962
imp 15963 89
imp 15964 89
imp 253 15965
imp 15966 89
imp 15967 89
imp 237 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
= 260 1204
imp 6010 15983
imp 15982 15984
imp 15959 15985
imp 15935 15986
imp 15923 15987
imp 15916 15988
imp 15912 15989
imp 5794 15990
imp 5791 15991
all 15992
all 15993
= 3544 12826
imp 15995 89
all 15996
imp 15997 89
= 6038 12826
imp 15999 89
all 16000
imp 16001 89
+ 295 153
= 16003 3555
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
all 16008
imp 16009 89
= 2281 221
= 2032 51
imp 15781 89
imp 3564 16013
= 1533 0
imp 16015 89
imp 3696 16016
imp 16017 89
imp 16014 16018
imp 16019 89
imp 16012 16020
imp 16011 16021
imp 2384 6094
all 16023
all 16024
all 16025
= 2729 2391
imp 16027 89
all 16028
imp 16029 89
+ 2396 896
= 132 16031
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
imp 16030 16036
imp 16037 89
= 2324 2406
imp 16039 89
all 16040
imp 16041 89
+ 2411 889
= 17 16043
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 16042 16048
imp 16049 89
imp 16050 89
imp 16038 16051
imp 16052 89
imp 16053 89
imp 16026 16054
imp 16055 89
imp 16056 89
imp 253 16057
imp 16058 89
imp 16059 89
imp 237 16060
imp 16061 89
imp 16062 89
all 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
imp 16073 89
= 1465 5958
imp 16075 89
all 16076
imp 16077 89
+ 5963 295
= 132 16079
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
imp 16078 16084
imp 16085 89
imp 16086 8190
imp 16087 89
imp 16088 89
imp 6098 16089
imp 16090 89
imp 16091 89
imp 253 16092
imp 16093 89
imp 16094 89
imp 237 16095
imp 16096 89
imp 16097 89
all 16098
imp 16099 89
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
all 16107
imp 16108 89
= 267 1533
imp 6234 16110
imp 16109 16111
imp 16074 16112
imp 16022 16113
imp 16010 16114
imp 16002 16115
imp 15998 16116
imp 6033 16117
imp 6030 16118
all 16119
all 16120
all 16121
= 4297 13270
imp 16123 89
all 16124
imp 16125 89
= 6263 13270
imp 16127 89
all 16128
imp 16129 89
+ 293 153
= 16131 3555
imp 16132 89
all 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
= 2686 221
= 2030 51
= 295 0
imp 15843 89
imp 16141 16142
= 295 221
= 2032 0
imp 16145 89
imp 16144 16146
imp 16147 89
imp 16143 16148
imp 16149 89
imp 16140 16150
imp 16139 16151
imp 2447 6319
all 16153
all 16154
all 16155
= 3207 2454
imp 16157 89
all 16158
imp 16159 89
+ 2459 894
= 132 16161
imp 16162 89
all 16163
imp 16164 89
imp 16165 89
imp 16160 16166
imp 16167 89
imp 16168 2559
imp 16169 89
imp 16170 89
imp 16156 16171
imp 16172 89
imp 16173 89
imp 253 16174
imp 16175 89
imp 16176 89
imp 237 16177
imp 16178 89
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
all 16189
imp 16190 89
imp 6323 8347
imp 16192 89
imp 16193 89
imp 253 16194
imp 16195 89
imp 16196 89
imp 237 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
all 16209
imp 16210 89
= 295 2032
imp 6459 16212
imp 16211 16213
imp 16191 16214
imp 16152 16215
imp 16138 16216
imp 16130 16217
imp 16126 16218
imp 6258 16219
imp 6255 16220
all 16221
all 16222
all 16223
all 16224
= 3428 13404
imp 16226 89
all 16227
imp 16228 89
= 6489 13404
imp 16230 89
all 16231
imp 16232 89
= 3164 221
= 2281 51
= 293 0
imp 15924 89
imp 16236 16237
= 2030 0
imp 16239 89
imp 3438 16240
imp 16241 89
imp 16238 16242
imp 16243 89
imp 16235 16244
imp 16234 16245
imp 2685 6537
all 16247
all 16248
all 16249
imp 16250 3294
imp 16251 89
imp 16252 89
imp 253 16253
imp 16254 89
imp 16255 89
imp 237 16256
imp 16257 89
imp 16258 89
all 16259
imp 16260 89
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
all 16265
imp 16266 89
imp 16267 89
all 16268
imp 16269 89
imp 6541 8493
imp 16271 89
imp 16272 89
imp 253 16273
imp 16274 89
imp 16275 89
imp 237 16276
imp 16277 89
imp 16278 89
all 16279
imp 16280 89
imp 16281 89
all 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
all 16288
imp 16289 89
= 293 2030
imp 6676 16291
imp 16290 16292
imp 16270 16293
imp 16246 16294
imp 3562 16295
imp 16233 16296
imp 16229 16297
imp 6484 16298
imp 6481 16299
all 16300
all 16301
all 16302
all 16303
all 16304
= 9098 13550
imp 16306 89
all 16307
imp 16308 89
= 3549 13550
imp 16310 89
all 16311
imp 16312 89
= 4340 221
= 2686 51
imp 3437 3565
imp 3563 3697
imp 16317 89
imp 16316 16318
imp 16319 89
imp 16315 16320
imp 16314 16321
imp 3163 6755
all 16323
all 16324
all 16325
= 2324 3210
imp 16327 89
all 16328
imp 16329 89
+ 3215 889
= 132 16331
imp 16332 89
all 16333
imp 16334 89
imp 16335 89
imp 16330 16336
imp 16337 89
= 2341 3225
imp 16339 89
all 16340
imp 16341 89
+ 3230 293
= 17 16343
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 16342 16348
imp 16349 89
imp 16350 89
imp 16338 16351
imp 16352 89
imp 16353 89
imp 16326 16354
imp 16355 89
imp 16356 89
imp 253 16357
imp 16358 89
imp 16359 89
imp 237 16360
imp 16361 89
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
all 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
= 889 260
imp 6894 16375
imp 6831 16376
imp 16374 16377
imp 16322 16378
imp 3562 16379
imp 16313 16380
imp 16309 16381
imp 6702 16382
imp 6699 16383
all 16384
all 16385
all 16386
all 16387
all 16388
all 16389
= 3544 13695
imp 16391 89
all 16392
imp 16393 89
= 3549 13695
imp 16395 89
all 16396
imp 16397 89
= 4338 221
= 3164 51
imp 16400 3701
imp 16399 16401
imp 7080 3671
imp 7017 16403
imp 6993 16404
imp 16402 16405
imp 3562 16406
imp 16398 16407
imp 16394 16408
imp 6921 16409
imp 6918 16410
all 16411
all 16412
all 16413
all 16414
all 16415
all 16416
all 16417
= 4407 221
imp 16419 3702
imp 7216 3671
imp 7192 16421
imp 7168 16422
imp 16420 16423
imp 3562 16424
imp 3553 16425
imp 3695 16426
imp 7105 16427
imp 7102 16428
all 16429
all 16430
all 16431
all 16432
all 16433
all 16434
all 16435
all 16436
= 4476 221
imp 16438 3702
imp 7349 3671
imp 7325 16440
imp 7301 16441
imp 16439 16442
imp 3562 16443
imp 3553 16444
imp 3695 16445
imp 7239 16446
imp 7237 16447
all 16448
all 16449
all 16450
all 16451
all 16452
all 16453
all 16454
all 16455
all 16456
spec 3719 1204 4245
spec 16457 1206 16458
spec 16437 894 16459
spec 16418 117 16460
spec 16390 896 16461
spec 16305 17 16462
spec 16225 5 16463
spec 16122 293 16464
spec 15994 295 16465
spec 15908 283 16466
spec 15827 132 16467
mp 5365 16468 4245
mp 5361 16469 4245
= 15451 15593
imp 16471 89
all 16472
imp 16473 89
= 15429 15652
imp 16475 89
all 16476
imp 16477 89
imp 16478 15768
+ 260 5
+ 16480 1
= 16481 18
imp 16482 89
all 16483
imp 16484 89
= 2951 17
imp 16486 89
all 16487
imp 16488 89
imp 16485 16489
all 16490
spec 171 117 4245
spec 16491 2186 16492
spec 16479 889 16493
= 15470 15605
imp 16495 89
all 16496
imp 16497 89
imp 15614 15478
imp 16498 16499
+ 260 1206
+ 16501 1
= 16502 17
imp 16503 89
all 16504
imp 16505 89
= 16502 5
imp 16507 89
all 16508
imp 16509 89
imp 113 16510
imp 16506 16511
all 16512
spec 130 14981 4245
spec 16513 15440 16514
spec 16500 15413 16515
= 14981 15440
= 15450 1
imp 16518 15478
spec 115 14981 4245
spec 16519 15440 16520
+ 896 132
= 16522 1
= 1 15452
= 15452 1
+ 4604 4604
+ 4621 1
+ 1206 4658
= 16527 16528
+ 4819 1
= 16530 4661
all 16531
spec 23 894 4245
spec 16532 894 16533
spec 16529 4604 16534
+ 4621 15418
= 16536 16527
= 15418 1
= 15418 4780
refl 2186
law 16540
subst 16539 221 4896 5057 16541
subst 16538 4913 4604 4949 16542
refl 15510
law 16544
subst 16537 2186 4604 16543 16545
+ 1 15418
= 15452 16547
refl 15440
law 16549
subst 16548 2186 4604 16543 16550
subst 16525 15510 16526 16546 16551
subst 16525 16526 4606 16535 16552
subst 16524 15440 4606 16553 16550
subst 4895 4606 15440 16554 5071
subst 16523 4034 15440 16555 4245
= 1 16522
spec 12113 117 12114
refl 15493
law 16559
subst 16557 15493 14981 16558 16560
subst 16518 15493 15440 16556 16561
mp 16517 16521 16562
mp 15456 16516 16563
= 15598 15593
imp 16565 89
all 16566
imp 16567 89
+ 12836 894
= 15606 16569
imp 16570 89
all 16571
imp 16572 89
+ 16569 1
= 16574 5
imp 16575 89
all 16576
imp 16577 89
imp 16578 15614
imp 16573 16579
+ 3777 3777
+ 16581 1
= 16582 17
imp 16583 89
all 16584
imp 16585 89
= 16582 5
imp 16587 89
all 16588
imp 16589 89
imp 113 16590
imp 16586 16591
all 16592
spec 130 15440 4245
spec 16593 15413 16594
spec 16580 15413 16595
= 15630 896
imp 16597 89
all 16598
imp 16599 89
= 15645 5
imp 16601 89
all 16602
imp 16603 89
= 15606 15652
imp 16605 89
all 16606
imp 16607 89
imp 16604 16608
imp 15649 16609
= 15660 3777
imp 16611 89
all 16612
imp 16613 89
+ 3777 5
= 15666 16615
imp 16616 89
all 16617
imp 16618 89
imp 113 16619
imp 16614 16620
all 16621
+ 13414 1
= 16623 117
imp 16624 89
all 16625
imp 16626 89
+ 13414 17
+ 16628 1
= 16629 140
imp 16630 89
all 16631
imp 16632 89
imp 113 16633
imp 16627 16634
all 16635
all 16636
spec 149 2186 4245
spec 16637 2186 16638
spec 16622 2186 16639
spec 16610 889 16640
spec 97 2186 4245
mp 15634 16641 16642
= 9098 15418
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
= 5350 5
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
= 8 894
imp 16654 89
all 16655
imp 16656 89
imp 16653 16657
spec 211 889 4245
spec 16658 2186 16659
mp 16648 16660 4245
mp 16600 16643 16661
mp 15597 16596 16662
= 15413 15413
= 15593 1
imp 16665 16578
spec 115 15413 4245
spec 16666 15413 16667
refl 15413
law 16669
mp 16664 16668 16670
mp 16568 16663 16671
mp 15597 16564 16672
mp 16474 16494 16673
mp 15427 16470 16674
= 4658 15418
imp 16676 89
all 16677
imp 16678 89
= 4662 5
imp 16680 89
all 16681
imp 16682 89
= 4658 5
imp 16684 89
all 16685
imp 16686 89
imp 16683 16687
imp 5380 16688
= 4662 17
imp 16690 89
all 16691
imp 16692 89
imp 113 16683
imp 16693 16694
all 16695
spec 130 896 4245
spec 16696 894 16697
spec 16689 2186 16698
mp 5354 16699 4245
+ 4905 1
= 16701 15418
imp 16702 89
all 16703
imp 16704 89
= 4658 4905
imp 16706 89
all 16707
imp 16708 89
* 51 1204
= 4662 16710
imp 16711 89
all 16712
imp 16713 89
+ 16710 1
= 16715 5
imp 16716 89
all 16717
imp 16718 89
imp 16719 16683
imp 16714 16720
= 5799 17
imp 16722 89
all 16723
imp 16724 89
= 5799 5
imp 16726 89
all 16727
imp 16728 89
imp 113 16729
imp 16725 16730
all 16731
spec 130 894 4245
spec 16732 4902 16733
spec 16721 2186 16734
= 894 4902
= 1206 1
imp 16737 16683
spec 115 894 4245
spec 16738 4902 16739
= 1 4905
refl 4902
law 16742
subst 16741 4902 894 4928 16743
mp 16736 16740 16744
mp 16709 16735 16745
= 16715 12836
imp 16747 89
all 16748
imp 16749 89
imp 16604 16719
imp 16750 16751
* 51 1533
+ 16753 1
= 16754 17
imp 16755 89
all 16756
imp 16757 89
= 16754 5
imp 16759 89
all 16760
imp 16761 89
imp 113 16762
imp 16758 16763
all 16764
spec 130 4902 4245
spec 16765 2186 16766
spec 16752 2186 16767
= 4658 1206
imp 16769 89
all 16770
imp 16771 89
= 238 221
imp 16773 89
all 16774
imp 16775 89
* 221 5
= 16715 16777
imp 16778 89
all 16779
imp 16780 89
imp 16683 16781
imp 16776 16782
* 51 17
+ 16784 1
= 16785 16777
imp 16786 89
all 16787
imp 16788 89
imp 113 16789
imp 16776 16790
all 16791
= 16785 153
imp 16793 89
all 16794
imp 16795 89
imp 113 16796
imp 641 16797
all 16798
all 16799
spec 162 51 4245
spec 16800 221 16801
spec 16792 894 16802
spec 16783 894 16803
spec 107 51 4245
mp 16776 16804 16805
spec 97 894 4245
mp 16772 16806 16807
mp 16705 16768 16808
= 2186 2186
imp 16538 16604
spec 115 2186 4245
spec 16811 2186 16812
mp 16810 16813 16541
mp 15634 16809 16814
mp 16705 16746 16815
mp 16679 16700 16816
mp 15764 16675 16817
= 15753 7427
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
all 16823
imp 16824 89
= 15773 7435
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
= 15773 7444
imp 16833 89
all 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 7451 16839
imp 16832 16840
+ 260 7461
= 16842 7463
imp 16843 89
all 16844
imp 16845 89
imp 16846 89
all 16847
imp 16848 89
= 16842 7472
imp 16850 89
all 16851
imp 16852 89
imp 16853 89
all 16854
imp 16855 89
imp 7479 16856
imp 16849 16857
all 16858
spec 7519 17 7520
spec 16859 267 16860
spec 16841 293 16861
+ 132 2634
= 7419 16863
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
spec 7540 17 7552
imp 3163 4377
all 16872
all 16873
all 16874
imp 16875 3242
imp 16876 89
imp 16877 89
imp 253 16878
imp 16879 89
imp 16880 89
imp 237 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
= 8953 2186
= 15493 4034
= 16522 4119
+ 5 132
= 16899 15418
imp 5276 4445
all 16901
all 16902
all 16903
= 956 5300
imp 16905 89
all 16906
imp 16907 89
+ 5305 283
= 17 16909
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 16908 16914
imp 16915 89
imp 16916 89
imp 14896 16917
imp 16918 89
imp 16919 89
imp 16904 16920
imp 16921 89
imp 16922 89
imp 253 16923
imp 16924 89
imp 16925 89
imp 237 16926
imp 16927 89
imp 16928 89
all 16929
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 16934 89
all 16935
imp 16936 89
imp 16937 89
all 16938
imp 16939 89
+ 283 4178
= 7443 16941
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
all 16946
imp 16947 89
imp 16940 16948
imp 15817 16949
imp 7889 16950
imp 16900 16951
imp 16898 16952
imp 5372 16953
+ 894 283
= 16955 4561
+ 17 283
= 16957 12836
imp 5213 5632
all 16959
all 16960
all 16961
= 939 5220
imp 16963 89
all 16964
imp 16965 89
+ 5225 260
= 132 16967
imp 16968 89
all 16969
imp 16970 89
imp 16971 89
imp 16966 16972
imp 16973 89
= 956 5235
imp 16975 89
all 16976
imp 16977 89
+ 5240 283
= 17 16979
imp 16980 89
all 16981
imp 16982 89
imp 16983 89
imp 16978 16984
imp 16985 89
imp 16986 89
imp 16974 16987
imp 16988 89
imp 16989 89
imp 16962 16990
imp 16991 89
imp 16992 89
imp 253 16993
imp 16994 89
imp 16995 89
imp 237 16996
imp 16997 89
imp 16998 89
all 16999
imp 17000 89
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
+ 260 2507
= 7471 17011
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17010 17018
imp 15897 17019
imp 8058 17020
imp 16958 17021
imp 16956 17022
imp 5591 17023
all 17024
+ 1206 260
= 17026 4024
= 13679 3777
= 3207 5973
imp 17029 89
all 17030
imp 17031 89
+ 5978 894
= 17 17033
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 17032 17038
imp 17039 89
imp 17040 89
imp 8177 17041
imp 17042 89
imp 17043 89
imp 5955 17044
imp 17045 89
imp 17046 89
imp 253 17047
imp 17048 89
imp 17049 89
imp 237 17050
imp 17051 89
imp 17052 89
all 17053
imp 17054 89
imp 17055 89
all 17056
imp 17057 89
imp 17058 89
all 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 2340 3647
imp 17065 89
imp 17066 89
imp 15939 17067
imp 17068 89
imp 17069 89
imp 253 17070
imp 17071 89
imp 17072 89
imp 237 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
all 17082
imp 17083 89
imp 17084 89
all 17085
imp 17086 89
imp 5512 5855
all 17088
all 17089
all 17090
= 939 5519
imp 17092 89
all 17093
imp 17094 89
+ 5524 260
= 132 17096
imp 17097 89
all 17098
imp 17099 89
imp 17100 89
imp 17095 17101
imp 17102 89
imp 17103 5548
imp 17104 89
imp 17105 89
imp 17091 17106
imp 17107 89
imp 17108 89
imp 253 17109
imp 17110 89
imp 17111 89
imp 237 17112
imp 17113 89
imp 17114 89
all 17115
imp 17116 89
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
+ 267 7491
= 7500 17127
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
all 17132
imp 17133 89
imp 17126 17134
imp 17087 17135
imp 17064 17136
imp 17028 17137
imp 17027 17138
imp 5794 17139
all 17140
all 17141
+ 1204 267
= 17143 4108
+ 132 267
= 17145 13414
= 5281 6182
imp 17147 89
all 17148
imp 17149 89
+ 6187 1204
= 132 17151
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
imp 17150 17156
imp 17157 89
= 5298 6197
imp 17159 89
all 17160
imp 17161 89
+ 6202 1206
= 17 17163
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 17162 17168
imp 17169 89
imp 17170 89
imp 17158 17171
imp 17172 89
imp 17173 89
imp 6179 17174
imp 17175 89
imp 17176 89
imp 253 17177
imp 17178 89
imp 17179 89
imp 237 17180
imp 17181 89
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
all 17186
imp 17187 89
imp 17188 89
all 17189
imp 17190 89
imp 17191 89
all 17192
imp 17193 89
imp 16026 2423
imp 17195 89
imp 17196 89
imp 253 17197
imp 17198 89
imp 17199 89
imp 237 17200
imp 17201 89
imp 17202 89
all 17203
imp 17204 89
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
all 17212
imp 17213 89
imp 5713 6094
all 17215
all 17216
all 17217
imp 17218 5752
imp 17219 89
imp 17220 89
imp 253 17221
imp 17222 89
imp 17223 89
imp 237 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
imp 17229 89
all 17230
imp 17231 89
imp 17232 89
all 17233
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
+ 283 7995
= 7994 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
all 17244
imp 17245 89
imp 17238 17246
imp 17214 17247
imp 17194 17248
imp 17146 17249
imp 17144 17250
imp 6033 17251
all 17252
all 17253
all 17254
+ 1533 295
= 17256 6043
+ 283 295
= 17258 12826
= 5398 6407
imp 17260 89
all 17261
imp 17262 89
+ 6412 1533
= 132 17264
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
imp 17263 17269
imp 17270 89
imp 17271 6566
imp 17272 89
imp 17273 89
imp 6404 17274
imp 17275 89
imp 17276 89
imp 253 17277
imp 17278 89
imp 17279 89
imp 237 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
imp 17293 89
imp 16156 3346
imp 17295 89
imp 17296 89
imp 253 17297
imp 17298 89
imp 17299 89
imp 237 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
all 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
imp 5951 6319
all 17315
all 17316
all 17317
imp 17318 5990
imp 17319 89
imp 17320 89
imp 253 17321
imp 17322 89
imp 17323 89
imp 237 17324
imp 17325 89
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
all 17336
imp 17337 89
imp 17338 10797
imp 17314 17339
imp 17294 17340
imp 17259 17341
imp 17257 17342
imp 6258 17343
all 17344
all 17345
all 17346
all 17347
+ 2032 293
= 17349 6268
+ 260 293
= 17351 13270
imp 6621 6787
imp 17353 89
imp 17354 89
imp 253 17355
imp 17356 89
imp 17357 89
imp 237 17358
imp 17359 89
imp 17360 89
all 17361
imp 17362 89
imp 17363 89
all 17364
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
all 17370
imp 17371 89
= 1465 2732
imp 17373 89
all 17374
imp 17375 89
+ 2737 295
= 132 17377
imp 17378 89
all 17379
imp 17380 89
imp 17381 89
imp 17376 17382
imp 17383 89
imp 17384 9569
imp 17385 89
imp 17386 89
imp 16250 17387
imp 17388 89
imp 17389 89
imp 253 17390
imp 17391 89
imp 17392 89
imp 237 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 89
all 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 6175 6537
all 17408
all 17409
all 17410
imp 17411 6214
imp 17412 89
imp 17413 89
imp 253 17414
imp 17415 89
imp 17416 89
imp 237 17417
imp 17418 89
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17425 89
all 17426
imp 17427 89
imp 17428 89
all 17429
imp 17430 89
imp 17431 3959
imp 17407 17432
imp 17372 17433
imp 17352 17434
imp 17350 17435
imp 6484 17436
all 17437
all 17438
all 17439
all 17440
all 17441
+ 2030 889
= 17443 6494
+ 260 889
= 17445 13404
= 2324 6842
imp 17447 89
all 17448
imp 17449 89
+ 6847 889
= 132 17451
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
imp 17450 17456
imp 17457 89
= 2341 6857
imp 17459 89
all 17460
imp 17461 89
+ 6862 293
= 17 17463
imp 17464 89
all 17465
imp 17466 89
imp 17467 89
imp 17462 17468
imp 17469 89
imp 17470 89
imp 17458 17471
imp 17472 89
imp 17473 89
imp 6839 17474
imp 17475 89
imp 17476 89
imp 253 17477
imp 17478 89
imp 17479 89
imp 237 17480
imp 17481 89
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
all 17489
imp 17490 89
imp 17491 89
all 17492
imp 17493 89
imp 16326 9717
imp 17495 89
imp 17496 89
imp 253 17497
imp 17498 89
imp 17499 89
imp 237 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 89
all 17509
imp 17510 89
imp 17511 89
all 17512
imp 17513 89
imp 6400 6755
all 17515
all 17516
all 17517
imp 17518 6439
imp 17519 89
imp 17520 89
imp 253 17521
imp 17522 89
imp 17523 89
imp 237 17524
imp 17525 89
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
all 17533
imp 17534 89
imp 17535 89
all 17536
imp 17537 89
imp 17538 3959
imp 17514 17539
imp 17494 17540
imp 17446 17541
imp 17444 17542
imp 6702 17543
all 17544
all 17545
all 17546
all 17547
all 17548
all 17549
+ 267 896
= 17551 6712
+ 260 896
= 17553 13550
= 2324 7028
imp 17555 89
all 17556
imp 17557 89
+ 7033 889
= 132 17559
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
imp 17558 17564
imp 17565 89
= 2341 7043
imp 17567 89
all 17568
imp 17569 89
+ 7048 293
= 17 17571
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
imp 17570 17576
imp 17577 89
imp 17578 89
imp 17566 17579
imp 17580 89
imp 17581 89
imp 7025 17582
imp 17583 89
imp 17584 89
imp 253 17585
imp 17586 89
imp 17587 89
imp 237 17588
imp 17589 89
imp 17590 89
all 17591
imp 17592 89
imp 17593 89
all 17594
imp 17595 89
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
all 17600
imp 17601 89
imp 5276 6969
all 17603
all 17604
all 17605
= 1465 5284
imp 17607 89
all 17608
imp 17609 89
+ 5289 295
= 132 17611
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
imp 17610 17616
imp 17617 89
imp 17618 14909
imp 17619 89
imp 17620 89
imp 17606 17621
imp 17622 89
imp 17623 89
imp 253 17624
imp 17625 89
imp 17626 89
imp 237 17627
imp 17628 89
imp 17629 89
all 17630
imp 17631 89
imp 17632 89
all 17633
imp 17634 89
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 6973 3930
imp 17642 89
imp 17643 89
imp 253 17644
imp 17645 89
imp 17646 89
imp 237 17647
imp 17648 89
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
all 17653
imp 17654 89
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
all 17659
imp 17660 89
imp 17661 3959
imp 17641 17662
imp 17602 17663
imp 17554 17664
imp 17552 17665
imp 6921 17666
all 17667
all 17668
all 17669
all 17670
all 17671
all 17672
all 17673
= 2680 6926
= 3861 13695
= 255 6717
imp 17677 89
all 17678
imp 17679 89
imp 17680 7144
all 17681
all 17682
all 17683
s 6056
* 17685 117
s 17686
= 2324 17687
imp 17688 89
all 17689
imp 17690 89
* 1 17687
+ 17692 889
= 132 17693
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
imp 17691 17698
imp 17699 89
* 17685 5
s 17701
= 2341 17702
imp 17703 89
all 17704
imp 17705 89
* 1 17702
+ 17707 293
= 17 17708
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 17706 17713
imp 17714 89
imp 17715 89
imp 17700 17716
imp 17717 89
imp 17718 89
imp 17684 17719
imp 17720 89
imp 17721 89
imp 253 17722
imp 17723 89
imp 17724 89
imp 237 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17733 89
all 17734
imp 17735 89
imp 17736 89
all 17737
imp 17738 89
imp 7196 3346
imp 17740 89
imp 17741 89
imp 253 17742
imp 17743 89
imp 17744 89
imp 237 17745
imp 17746 89
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
imp 17756 89
all 17757
imp 17758 89
imp 7148 3930
imp 17760 89
imp 17761 89
imp 253 17762
imp 17763 89
imp 17764 89
imp 237 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
all 17771
imp 17772 89
imp 17773 89
all 17774
imp 17775 89
imp 17776 89
all 17777
imp 17778 89
imp 17779 3959
imp 17759 17780
imp 17739 17781
imp 17676 17782
imp 17675 17783
imp 7105 17784
all 17785
all 17786
all 17787
all 17788
all 17789
all 17790
all 17791
all 17792
+ 4407 51
= 7238 17794
* 7106 5
+ 7241 17796
s 17797
+ 17798 1
= 17799 302
imp 17800 89
all 17801
imp 17802 89
+ 307 17797
= 267 17804
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 17803 17809
imp 17810 89
imp 17811 7273
imp 17812 89
imp 292 17813
imp 276 17814
imp 2685 17815
all 17816
all 17817
all 17818
imp 17819 3294
imp 17820 89
imp 17821 89
imp 253 17822
imp 17823 89
imp 17824 89
imp 237 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
all 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 2447 17815
all 17840
all 17841
all 17842
imp 17843 3346
imp 17844 89
imp 17845 89
imp 253 17846
imp 17847 89
imp 17848 89
imp 237 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
all 17858
imp 17859 89
imp 17860 89
all 17861
imp 17862 89
imp 2384 17815
all 17864
all 17865
all 17866
imp 17867 3930
imp 17868 89
imp 17869 89
imp 253 17870
imp 17871 89
imp 17872 89
imp 237 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 89
all 17882
imp 17883 89
imp 17884 89
all 17885
imp 17886 89
imp 17887 3959
imp 17863 17888
imp 17839 17889
imp 3862 17890
imp 3860 17891
imp 17795 17892
all 17893
all 17894
all 17895
all 17896
all 17897
all 17898
all 17899
all 17900
all 17901
* 5817 5817
= 17903 2674
v n33
* 17 17905
+ 17906 2688
s 17907
+ 17908 1
= 17909 302
imp 17910 89
all 17911
imp 17912 89
+ 307 17907
= 267 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 17913 17919
imp 17920 89
* 5 17905
+ 17 17922
s 17923
+ 17924 1
= 17925 321
imp 17926 89
all 17927
imp 17928 89
+ 326 17923
= 283 17930
imp 17931 89
all 17932
imp 17933 89
imp 17934 89
imp 17929 17935
imp 17936 89
imp 17937 89
imp 17921 17938
imp 17939 89
imp 292 17940
imp 276 17941
imp 2685 17942
all 17943
all 17944
all 17945
imp 17946 3294
imp 17947 89
imp 17948 89
imp 253 17949
imp 17950 89
imp 17951 89
imp 237 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
imp 17960 89
all 17961
imp 17962 89
imp 17963 89
all 17964
imp 17965 89
imp 2447 17942
all 17967
all 17968
all 17969
imp 17970 3346
imp 17971 89
imp 17972 89
imp 253 17973
imp 17974 89
imp 17975 89
imp 237 17976
imp 17977 89
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
all 17988
imp 17989 89
imp 2384 17942
all 17991
all 17992
all 17993
imp 17994 3930
imp 17995 89
imp 17996 89
imp 253 17997
imp 17998 89
imp 17999 89
imp 237 18000
imp 18001 89
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
imp 18014 3959
imp 17990 18015
imp 17966 18016
imp 3862 18017
imp 3860 18018
imp 17904 18019
all 18020
all 18021
all 18022
all 18023
all 18024
all 18025
all 18026
all 18027
all 18028
all 18029
spec 3976 1204 4245
spec 18030 1206 18031
spec 17902 894 18032
spec 17793 117 18033
spec 17674 889 18034
spec 17550 1 18035
spec 17442 283 18036
spec 17348 132 18037
spec 17255 17 18038
spec 17142 5 18039
spec 17025 267 18040
spec 16954 260 18041
mp 5361 18042 4245
mp 16897 18043 4245
= 16899 1
= 1 9197
spec 4867 1 4868
refl 118
law 18048
subst 18046 118 8953 18047 18049
subst 18045 118 2186 4245 18050
mp 16896 18044 18051
mp 5272 18052 4245
mp 15738 18053 4245
mp 16895 18054 4245
mp 16870 16871 18055
mp 16825 16862 18056
mp 7426 18057 4245
mp 15760 16818 18058
= 222 51
imp 18060 89
all 18061
imp 18062 89
spec 186 51 4245
= 222 221
imp 18065 89
all 18066
imp 18067 89
= 222 5
imp 18069 89
all 18070
imp 18071 89
imp 18072 18072
imp 18068 18073
imp 113 18072
imp 1429 18075
all 18076
spec 130 221 4245
spec 18077 221 18078
spec 18074 51 18079
spec 97 221 4245
mp 18068 18080 18081
= 8 1204
imp 18083 89
all 18084
imp 18085 89
subst 18086 896 221 4245 4245
subst 18072 894 51 4245 18087
mp 18063 18082 18088
mp 18063 18064 18089
intro 18090
intro 18091
mp 15743 4245 18092
= 238 0
imp 18094 89
all 18095
imp 18096 89
spec 186 0 4245
= 5350 0
imp 18099 89
all 18100
imp 18101 89
imp 16687 382
imp 5376 18103
spec 4306 896 4307
spec 18104 0 18105
mp 5358 18106 4245
= 894 1
imp 18108 16687
spec 115 896 4245
spec 18109 0 18110
mp 15745 18111 4245
mp 18102 18107 18112
mp 18097 18098 18113
intro 18114
intro 18115
mp 15747 18093 18116
intro 18117
intro 18118
intro 18119
mp 15752 18059 18120
mp 15738 18121 4245
mp 5337 18122 4245
mp 5272 18123 4245
refl 117
law 18125
subst 2890 117 896 18124 18126
refl 896
law 18128
subst 15714 896 117 18127 18129
subst 15713 117 896 18130 4245
mp 15712 4245 18131
intro 18132
gen 18133
mp 15411 15711 18134
intro 18135
dne 18136
mp 15408 4245 18137
intro 18138
gen 18139
mp 10186 4245 18140
intro 18141
dne 18142
mp 15407 4245 18143
intro 18144
gen 18145
mp 10189 15406 18146
intro 18147
dne 18148
mp 3860 4245 18149
intro 18150
gen 18151
mp 3988 4245 18152
intro 18153
dne 18154
mp 4002 4245 18155
intro 18156
imp 3696 89
imp 2889 18158
imp 3564 89
imp 3135 18160
imp 18161 89
imp 18159 18162
imp 18163 89
imp 3436 18164
imp 3563 18165
= 3544 14476
imp 18167 89
all 18168
imp 18169 89
= 4297 14476
imp 18171 89
all 18172
imp 18173 89
+ 260 1442
+ 295 1775
= 18175 18176
imp 18177 89
all 18178
imp 18179 89
imp 18180 89
all 18181
imp 18182 89
= 293 51
imp 16144 89
imp 3564 18185
imp 16141 89
imp 3696 18187
imp 18188 89
imp 18186 18189
imp 18190 89
imp 18184 18191
imp 15741 18192
= 1465 2406
imp 18194 89
all 18195
imp 18196 89
+ 2411 295
= 17 18198
imp 18199 89
all 18200
imp 18201 89
imp 18202 89
imp 18197 18203
imp 18204 89
imp 18205 89
imp 9493 18206
imp 18207 89
imp 18208 89
imp 2840 18209
imp 18210 89
imp 18211 89
imp 253 18212
imp 18213 89
imp 18214 89
imp 237 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
= 2729 2454
imp 18230 89
all 18231
imp 18232 89
+ 2459 896
= 132 18234
imp 18235 89
all 18236
imp 18237 89
imp 18238 89
imp 18233 18239
imp 18240 89
= 2324 2469
imp 18242 89
all 18243
imp 18244 89
+ 2474 889
= 17 18246
imp 18247 89
all 18248
imp 18249 89
imp 18250 89
imp 18245 18251
imp 18252 89
imp 18253 89
imp 18241 18254
imp 18255 89
imp 18256 89
imp 2788 18257
imp 18258 89
imp 18259 89
imp 253 18260
imp 18261 89
imp 18262 89
imp 237 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
= 1478 2732
imp 18278 89
all 18279
imp 18280 89
+ 2737 267
= 132 18282
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 18281 18287
imp 18288 89
imp 18289 9617
imp 18290 89
imp 18291 89
imp 2728 18292
imp 18293 89
imp 18294 89
imp 253 18295
imp 18296 89
imp 18297 89
imp 237 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
imp 18303 89
all 18304
imp 18305 89
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
= 267 295
imp 18312 18313
imp 18277 18314
imp 18229 18315
imp 18193 18316
imp 18183 18317
imp 18174 18318
imp 18170 18319
imp 2675 18320
imp 2672 18321
= 4297 15436
imp 18323 89
all 18324
imp 18325 89
= 3428 15436
imp 18327 89
all 18328
imp 18329 89
+ 293 391
= 3554 18331
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
= 889 51
imp 16141 3439
imp 16236 89
imp 16144 18341
imp 18342 89
imp 18340 18343
imp 18344 89
imp 18339 18345
imp 3435 18346
imp 3318 2562
imp 18348 89
imp 18349 89
imp 253 18350
imp 18351 89
imp 18352 89
imp 237 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
imp 18364 89
all 18365
imp 18366 89
imp 3266 13249
imp 18368 89
imp 18369 89
imp 253 18370
imp 18371 89
imp 18372 89
imp 237 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18384 89
all 18385
imp 18386 89
imp 3206 9765
imp 18388 89
imp 18389 89
imp 253 18390
imp 18391 89
imp 18392 89
imp 237 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
all 18405
imp 18406 89
= 295 293
imp 18407 18408
imp 18387 18409
imp 18367 18410
imp 18347 18411
imp 18338 18412
imp 18330 18413
imp 18326 18414
imp 3423 18415
imp 3155 18416
all 18417
= 222 1204
imp 18419 89
all 18420
imp 18421 89
= 9098 2186
imp 18423 89
all 18424
imp 18425 89
+ 889 391
= 16003 18427
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
all 18432
imp 18433 89
= 896 51
imp 3563 89
imp 16236 18436
imp 3437 89
imp 3438 18438
imp 18439 89
imp 18437 18440
imp 18441 89
imp 18435 18442
imp 15846 18443
imp 2685 9685
all 18445
all 18446
all 18447
imp 18448 2764
imp 18449 89
imp 18450 89
imp 253 18451
imp 18452 89
imp 18453 89
imp 237 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
all 18466
imp 18467 89
imp 10440 9714
imp 18469 89
imp 18470 89
imp 9689 18471
imp 18472 89
imp 18473 89
imp 253 18474
imp 18475 89
imp 18476 89
imp 237 18477
imp 18478 89
imp 18479 89
all 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
all 18489
imp 18490 89
= 939 5284
imp 18492 89
all 18493
imp 18494 89
+ 5289 260
= 132 18496
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18495 18501
imp 18502 89
imp 18503 16917
imp 18504 89
imp 18505 89
imp 10483 18506
imp 18507 89
imp 18508 89
imp 253 18509
imp 18510 89
imp 18511 89
imp 237 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
= 293 889
imp 18526 18527
imp 18491 18528
imp 18468 18529
imp 18444 18530
imp 18434 18531
imp 18426 18532
imp 15684 18533
imp 10479 18534
imp 18422 18535
all 18536
all 18537
imp 3437 15742
imp 3563 15746
imp 18540 89
imp 18539 18541
imp 18542 89
imp 15740 18543
imp 15739 18544
imp 5280 17621
imp 18546 89
imp 18547 89
imp 253 18548
imp 18549 89
imp 18550 89
imp 237 18551
imp 18552 89
imp 18553 89
all 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
all 18563
imp 18564 89
imp 5217 16990
imp 18566 89
imp 18567 89
imp 253 18568
imp 18569 89
imp 18570 89
imp 237 18571
imp 18572 89
imp 18573 89
all 18574
imp 18575 89
imp 18576 89
all 18577
imp 18578 89
imp 18579 89
all 18580
imp 18581 89
imp 18582 89
all 18583
imp 18584 89
= 889 896
imp 18585 18586
imp 18565 18587
imp 16895 18588
imp 18545 18589
imp 16138 18590
imp 15764 18591
imp 16647 18592
imp 5361 18593
imp 5365 18594
all 18595
all 18596
all 18597
= 5350 12836
imp 18599 89
all 18600
imp 18601 89
+ 889 153
= 18603 3555
imp 18604 89
all 18605
imp 18606 89
imp 18607 89
all 18608
imp 18609 89
imp 15745 15783
imp 15741 15787
imp 18612 89
imp 18611 18613
imp 18614 89
imp 15782 18615
imp 15781 18616
= 2341 5300
imp 18618 89
all 18619
imp 18620 89
+ 5305 293
= 17 18622
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
imp 18621 18627
imp 18628 89
imp 18629 89
imp 14896 18630
imp 18631 89
imp 18632 89
imp 16904 18633
imp 18634 89
imp 18635 89
imp 253 18636
imp 18637 89
imp 18638 89
imp 237 18639
imp 18640 89
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 5516 17106
imp 18654 89
imp 18655 89
imp 253 18656
imp 18657 89
imp 18658 89
imp 237 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
= 896 894
imp 18673 18674
imp 15043 18675
imp 18653 18676
imp 18617 18677
imp 18610 18678
imp 15772 18679
imp 18602 18680
imp 5372 18681
imp 5369 18682
all 18683
all 18684
all 18685
all 18686
= 4658 3777
imp 18688 89
all 18689
imp 18690 89
imp 15786 15847
imp 3435 15851
imp 18693 89
imp 18692 18694
imp 18695 89
imp 15844 18696
imp 15843 18697
imp 16962 5252
imp 18699 89
imp 18700 89
imp 253 18701
imp 18702 89
imp 18703 89
imp 237 18704
imp 18705 89
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
= 894 1206
imp 5772 18719
imp 15146 18720
imp 18718 18721
imp 18698 18722
imp 3562 18723
imp 15835 18724
imp 18691 18725
imp 5591 18726
imp 5588 18727
all 18728
all 18729
all 18730
all 18731
all 18732
= 4662 13414
imp 18734 89
all 18735
imp 18736 89
imp 15850 3565
imp 15846 3697
imp 18739 89
imp 18738 18740
imp 18741 89
imp 15925 18742
imp 15924 18743
= 2324 5519
imp 18745 89
all 18746
imp 18747 89
+ 5524 889
= 132 18749
imp 18750 89
all 18751
imp 18752 89
imp 18753 89
imp 18748 18754
imp 18755 89
= 2341 5534
imp 18757 89
all 18758
imp 18759 89
+ 5539 293
= 17 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 18760 18766
imp 18767 89
imp 18768 89
imp 18756 18769
imp 18770 89
imp 18771 89
imp 17091 18772
imp 18773 89
imp 18774 89
imp 253 18775
imp 18776 89
imp 18777 89
imp 237 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 18783 89
all 18784
imp 18785 89
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 15939 3650
imp 18793 89
imp 18794 89
imp 253 18795
imp 18796 89
imp 18797 89
imp 237 18798
imp 18799 89
imp 18800 89
all 18801
imp 18802 89
imp 18803 89
all 18804
imp 18805 89
imp 18806 89
all 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
= 1206 260
imp 6010 18813
imp 18812 18814
imp 18792 18815
imp 18744 18816
imp 3562 18817
imp 15912 18818
imp 18737 18819
imp 5794 18820
imp 5791 18821
all 18822
all 18823
all 18824
all 18825
all 18826
all 18827
= 3549 12826
imp 18829 89
all 18830
imp 18831 89
imp 16012 3701
imp 16011 18833
imp 16026 3602
imp 18835 89
imp 18836 89
imp 253 18837
imp 18838 89
imp 18839 89
imp 237 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
all 18852
imp 18853 89
imp 6234 3671
imp 6171 18855
imp 18854 18856
imp 18834 18857
imp 3562 18858
imp 18832 18859
imp 15998 18860
imp 6033 18861
imp 6030 18862
all 18863
all 18864
all 18865
all 18866
all 18867
all 18868
all 18869
imp 16139 3702
imp 16156 2486
imp 18872 89
imp 18873 89
imp 253 18874
imp 18875 89
imp 18876 89
imp 237 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
imp 18888 89
all 18889
imp 18890 89
imp 18891 3671
imp 11523 18892
imp 14291 18893
imp 18871 18894
imp 3562 18895
imp 3553 18896
imp 3695 18897
imp 6258 18898
imp 6255 18899
all 18900
all 18901
all 18902
all 18903
all 18904
all 18905
all 18906
all 18907
= 6482 2273
imp 16234 3702
+ 6500 2283
s 18911
+ 18912 1
= 18913 302
imp 18914 89
all 18915
imp 18916 89
+ 307 18911
= 267 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18917 18923
imp 18924 89
imp 18925 6533
imp 18926 89
imp 292 18927
imp 276 18928
imp 2384 18929
all 18930
all 18931
all 18932
imp 18933 3602
imp 18934 89
imp 18935 89
imp 253 18936
imp 18937 89
imp 18938 89
imp 237 18939
imp 18940 89
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
imp 2280 18929
all 18954
all 18955
all 18956
imp 18957 3650
imp 18958 89
imp 18959 89
imp 253 18960
imp 18961 89
imp 18962 89
imp 237 18963
imp 18964 89
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
imp 2447 18929
all 18978
all 18979
all 18980
imp 18981 2486
imp 18982 89
imp 18983 89
imp 253 18984
imp 18985 89
imp 18986 89
imp 237 18987
imp 18988 89
imp 18989 89
all 18990
imp 18991 89
imp 18992 89
all 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 3671
imp 18977 19002
imp 18953 19003
imp 18910 19004
imp 3562 19005
imp 3553 19006
imp 3695 19007
imp 18909 19008
imp 6481 19009
all 19010
all 19011
all 19012
all 19013
all 19014
all 19015
all 19016
all 19017
all 19018
spec 3719 889 4245
spec 19019 293 19020
spec 18908 295 19021
spec 18870 260 19022
spec 18828 267 19023
spec 18733 117 19024
spec 18687 17 19025
spec 18598 283 19026
spec 18538 132 19027
spec 18418 5 19028
spec 18322 1 19029
mp 3543 19030 4245
mp 2274 19031 4245
mp 3553 19032 4245
= 4297 2195
imp 19034 89
all 19035
imp 19036 89
= 4297 889
imp 19038 89
all 19039
imp 19040 89
= 3428 5
imp 19042 89
all 19043
imp 19044 89
imp 19045 4301
imp 19041 19046
= 3428 17
imp 19048 89
all 19049
imp 19050 89
imp 113 19045
imp 19051 19052
all 19053
spec 130 267 4245
spec 19054 295 19055
spec 19047 2533 19056
mp 3985 19057 4245
+ 14537 1
= 19059 2195
imp 19060 89
all 19061
imp 19062 89
= 4297 14537
imp 19064 89
all 19065
imp 19066 89
= 3428 12320
imp 19068 89
all 19069
imp 19070 89
+ 12320 1
= 19072 5
imp 19073 89
all 19074
imp 19075 89
imp 19076 19045
imp 19071 19077
= 9098 17
imp 19079 89
all 19080
imp 19081 89
imp 113 15689
imp 19082 19083
all 19084
spec 130 295 4245
spec 19085 9995 19086
spec 19078 2533 19087
= 295 9995
= 293 1
imp 19090 19045
spec 115 295 4245
spec 19091 9995 19092
= 1 14537
spec 56 295 4245
refl 9995
law 19096
subst 19094 9995 295 19095 19097
mp 19089 19093 19098
mp 19067 19088 19099
+ 2195 1
= 19101 2195
imp 19102 89
all 19103
imp 19104 89
= 19072 14476
imp 19106 89
all 19107
imp 19108 89
+ 14476 1
= 19110 5
imp 19111 89
all 19112
imp 19113 89
imp 19114 19076
imp 19109 19115
+ 12323 1
= 19117 17
imp 19118 89
all 19119
imp 19120 89
= 19117 5
imp 19122 89
all 19123
imp 19124 89
imp 113 19125
imp 19121 19126
all 19127
spec 130 9995 4245
spec 19128 2533 19129
spec 19116 2533 19130
= 4297 293
imp 19132 89
all 19133
imp 19134 89
= 19072 16777
imp 19136 89
all 19137
imp 19138 89
imp 19045 19139
imp 16776 19140
spec 16792 295 16802
spec 19141 295 19142
mp 16776 19143 16805
spec 97 295 4245
mp 19135 19144 19145
mp 19063 19131 19146
= 2533 2533
= 2195 1
imp 19149 19114
spec 115 2533 4245
spec 19150 2533 19151
refl 2533
law 19153
mp 19148 19152 19154
mp 19105 19147 19155
mp 19063 19100 19156
mp 19037 19058 19157
mp 3695 19033 19158
mp 3998 19159 4245
= 8 889
imp 19161 89
all 19162
imp 19163 89
subst 19164 267 221 4245 4245
subst 18072 295 51 4245 19165
mp 18063 18082 19166
mp 18063 18064 19167
intro 19168
intro 19169
mp 18159 4245 19170
= 3544 0
imp 19172 89
all 19173
imp 19174 89
spec 4303 0 4308
mp 3981 19176 4245
= 295 1
imp 19178 4301
spec 115 267 4245
spec 19179 0 19180
mp 3564 19181 4245
mp 19175 19177 19182
mp 18097 18098 19183
intro 19184
intro 19185
mp 18161 19171 19186
intro 19187
intro 19188
intro 19189
mp 18166 19160 19190
mp 3670 19191 4245
mp 3622 19192 4245
mp 2506 19193 4245
mp 3999 4245 19194
intro 19195
dne 19196
mp 4002 4245 19197
intro 19198
mp 15352 18157 19199
intro 19200
dne 19201
intro 19202
intro 19203
intro 19204
intro 19205
intro 19206
intro 19207
intro 19208
intro 19209
intro 19210
intro 19211
gen 19212
gen 19213
gen 19214
gen 19215
gen 19216
gen 19217
gen 19218
gen 19219
gen 19220
gen 19221
gen 19222
mp 4023 15351 19223
intro 19224
imp 2447 9685
all 19226
all 19227
all 19228
imp 19229 2486
imp 19230 89
imp 19231 89
imp 253 19232
imp 19233 89
imp 19234 89
imp 237 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
all 19247
imp 19248 89
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
spec 15353 260 15405
+ 13404 2032
= 255 19256
imp 19257 89
all 19258
imp 19259 89
imp 19260 9685
all 19261
all 19262
all 19263
+ 13414 1206
s 19265
* 19266 117
s 19267
= 1465 19268
imp 19269 89
all 19270
imp 19271 89
* 1 19268
+ 19273 295
= 132 19274
imp 19275 89
all 19276
imp 19277 89
imp 19278 89
imp 19272 19279
imp 19280 89
* 19266 5
s 19282
= 1478 19283
imp 19284 89
all 19285
imp 19286 89
* 1 19283
+ 19288 267
= 17 19289
imp 19290 89
all 19291
imp 19292 89
imp 19293 89
imp 19287 19294
imp 19295 89
imp 19296 89
imp 19281 19297
imp 19298 89
imp 19299 89
imp 19264 19300
imp 19301 89
imp 19302 89
imp 253 19303
imp 19304 89
imp 19305 89
imp 237 19306
imp 19307 89
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 89
all 19318
imp 19319 89
= 3207 5284
imp 19321 89
all 19322
imp 19323 89
+ 5289 894
= 132 19325
imp 19326 89
all 19327
imp 19328 89
imp 19329 89
imp 19324 19330
imp 19331 89
= 2729 5300
imp 19333 89
all 19334
imp 19335 89
+ 5305 896
= 17 19337
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
imp 19336 19342
imp 19343 89
imp 19344 89
imp 19332 19345
imp 19346 89
imp 19347 89
imp 10483 19348
imp 19349 89
imp 19350 89
imp 253 19351
imp 19352 89
imp 19353 89
imp 237 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 19365 89
all 19366
imp 19367 89
= 5298 5220
imp 19369 89
all 19370
imp 19371 89
+ 5225 1206
= 132 19373
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 19372 19378
imp 19379 89
= 3207 5235
imp 19381 89
all 19382
imp 19383 89
+ 5240 894
= 17 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 19384 19390
imp 19391 89
imp 19392 89
imp 19380 19393
imp 19394 89
imp 19395 89
imp 5217 19396
imp 19397 89
imp 19398 89
imp 253 19399
imp 19400 89
imp 19401 89
imp 237 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
all 19414
imp 19415 89
imp 2685 4377
all 19417
all 19418
all 19419
= 939 2747
imp 19421 89
all 19422
imp 19423 89
+ 2752 260
= 17 19425
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
imp 19424 19430
imp 19431 89
imp 19432 89
imp 18289 19433
imp 19434 89
imp 19435 89
imp 19420 19436
imp 19437 89
imp 19438 89
imp 253 19439
imp 19440 89
imp 19441 89
imp 237 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
all 19448
imp 19449 89
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
+ 13550 2030
= 255 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 4377
all 19462
all 19463
all 19464
+ 12826 1204
s 19466
* 19467 117
s 19468
= 2341 19469
imp 19470 89
all 19471
imp 19472 89
* 1 19469
+ 19474 293
= 132 19475
imp 19476 89
all 19477
imp 19478 89
imp 19479 89
imp 19473 19480
imp 19481 89
* 19467 5
s 19483
= 956 19484
imp 19485 89
all 19486
imp 19487 89
* 1 19484
+ 19489 283
= 17 19490
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
imp 19488 19495
imp 19496 89
imp 19497 89
imp 19482 19498
imp 19499 89
imp 19500 89
imp 19465 19501
imp 19502 89
imp 19503 89
imp 253 19504
imp 19505 89
imp 19506 89
imp 237 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
all 19519
imp 19520 89
imp 19521 13098
imp 19456 19522
imp 19416 19523
imp 5361 19524
= 5281 5519
imp 19526 89
all 19527
imp 19528 89
+ 5524 1204
= 132 19530
imp 19531 89
all 19532
imp 19533 89
imp 19534 89
imp 19529 19535
imp 19536 89
= 5298 5534
imp 19538 89
all 19539
imp 19540 89
+ 5539 1206
= 17 19542
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
imp 19541 19547
imp 19548 89
imp 19549 89
imp 19537 19550
imp 19551 89
imp 19552 89
imp 5516 19553
imp 19554 89
imp 19555 89
imp 253 19556
imp 19557 89
imp 19558 89
imp 237 19559
imp 19560 89
imp 19561 89
all 19562
imp 19563 89
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
all 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 3163 4445
all 19574
all 19575
all 19576
imp 19577 9717
imp 19578 89
imp 19579 89
imp 253 19580
imp 19581 89
imp 19582 89
imp 237 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
all 19595
imp 19596 89
+ 13695 2281
= 255 19598
imp 19599 89
all 19600
imp 19601 89
imp 19602 4445
all 19603
all 19604
all 19605
+ 13270 1533
s 19607
* 19608 117
s 19609
= 939 19610
imp 19611 89
all 19612
imp 19613 89
* 1 19610
+ 19615 260
= 132 19616
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
imp 19614 19621
imp 19622 89
* 19608 5
s 19624
= 956 19625
imp 19626 89
all 19627
imp 19628 89
* 1 19625
+ 19630 283
= 17 19631
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
imp 19629 19636
imp 19637 89
imp 19638 89
imp 19623 19639
imp 19640 89
imp 19641 89
imp 19606 19642
imp 19643 89
imp 19644 89
imp 253 19645
imp 19646 89
imp 19647 89
imp 237 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
imp 19662 13544
imp 19597 19663
imp 19573 19664
imp 5372 19665
all 19666
= 5398 5720
imp 19668 89
all 19669
imp 19670 89
+ 5725 1533
= 132 19672
imp 19673 89
all 19674
imp 19675 89
imp 19676 89
imp 19671 19677
imp 19678 89
= 5281 5735
imp 19680 89
all 19681
imp 19682 89
+ 5740 1204
= 17 19684
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
imp 19683 19689
imp 19690 89
imp 19691 89
imp 19679 19692
imp 19693 89
imp 19694 89
imp 5717 19695
imp 19696 89
imp 19697 89
imp 253 19698
imp 19699 89
imp 19700 89
imp 237 19701
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
imp 5276 5632
all 19716
all 19717
all 19718
= 2341 5284
imp 19720 89
all 19721
imp 19722 89
+ 5289 293
= 132 19724
imp 19725 89
all 19726
imp 19727 89
imp 19728 89
imp 19723 19729
imp 19730 89
imp 19731 14909
imp 19732 89
imp 19733 89
imp 19719 19734
imp 19735 89
imp 19736 89
imp 253 19737
imp 19738 89
imp 19739 89
imp 237 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
imp 19748 89
all 19749
imp 19750 89
imp 19751 89
all 19752
imp 19753 89
+ 13876 2686
= 255 19755
imp 19756 89
all 19757
imp 19758 89
imp 19759 5632
all 19760
all 19761
all 19762
s 19256
* 19764 117
s 19765
= 939 19766
imp 19767 89
all 19768
imp 19769 89
* 1 19766
+ 19771 260
= 132 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19770 19777
imp 19778 89
* 19764 5
s 19780
= 956 19781
imp 19782 89
all 19783
imp 19784 89
* 1 19781
+ 19786 283
= 17 19787
imp 19788 89
all 19789
imp 19790 89
imp 19791 89
imp 19785 19792
imp 19793 89
imp 19794 89
imp 19779 19795
imp 19796 89
imp 19797 89
imp 19763 19798
imp 19799 89
imp 19800 89
imp 253 19801
imp 19802 89
imp 19803 89
imp 237 19804
imp 19805 89
imp 19806 89
all 19807
imp 19808 89
imp 19809 89
all 19810
imp 19811 89
imp 19812 89
all 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
imp 19818 13688
imp 19754 19819
imp 19715 19820
imp 5591 19821
all 19822
all 19823
= 5637 5958
imp 19825 89
all 19826
imp 19827 89
+ 5963 2032
= 132 19829
imp 19830 89
all 19831
imp 19832 89
imp 19833 89
imp 19828 19834
imp 19835 89
= 5398 5973
imp 19837 89
all 19838
imp 19839 89
+ 5978 1533
= 17 19841
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
imp 19840 19846
imp 19847 89
imp 19848 89
imp 19836 19849
imp 19850 89
imp 19851 89
imp 5955 19852
imp 19853 89
imp 19854 89
imp 253 19855
imp 19856 89
imp 19857 89
imp 237 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
all 19867
imp 19868 89
imp 19869 89
all 19870
imp 19871 89
imp 5213 5855
all 19873
all 19874
all 19875
imp 19876 15023
imp 19877 89
imp 19878 89
imp 253 19879
imp 19880 89
imp 19881 89
imp 237 19882
imp 19883 89
imp 19884 89
all 19885
imp 19886 89
imp 19887 89
all 19888
imp 19889 89
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
all 19894
imp 19895 89
+ 14057 3164
= 255 19897
imp 19898 89
all 19899
imp 19900 89
imp 19901 5855
all 19902
all 19903
all 19904
s 19457
* 19906 117
s 19907
= 939 19908
imp 19909 89
all 19910
imp 19911 89
* 1 19908
+ 19913 260
= 132 19914
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 19912 19919
imp 19920 89
* 19906 5
s 19922
= 956 19923
imp 19924 89
all 19925
imp 19926 89
* 1 19923
+ 19928 283
= 17 19929
imp 19930 89
all 19931
imp 19932 89
imp 19933 89
imp 19927 19934
imp 19935 89
imp 19936 89
imp 19921 19937
imp 19938 89
imp 19939 89
imp 19905 19940
imp 19941 89
imp 19942 89
imp 253 19943
imp 19944 89
imp 19945 89
imp 237 19946
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 19960 13832
imp 19896 19961
imp 19872 19962
imp 5794 19963
all 19964
all 19965
all 19966
= 5860 6182
imp 19968 89
all 19969
imp 19970 89
+ 6187 2030
= 132 19972
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
imp 19971 19977
imp 19978 89
imp 19979 6349
imp 19980 89
imp 19981 89
imp 6179 19982
imp 19983 89
imp 19984 89
imp 253 19985
imp 19986 89
imp 19987 89
imp 237 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
all 19994
imp 19995 89
imp 19996 89
all 19997
imp 19998 89
imp 19999 89
all 20000
imp 20001 89
imp 5512 6094
all 20003
all 20004
all 20005
imp 20006 15126
imp 20007 89
imp 20008 89
imp 253 20009
imp 20010 89
imp 20011 89
imp 237 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
+ 14195 4340
= 255 20027
imp 20028 89
all 20029
imp 20030 89
imp 20031 6094
all 20032
all 20033
all 20034
s 19598
* 20036 117
s 20037
= 939 20038
imp 20039 89
all 20040
imp 20041 89
* 1 20038
+ 20043 260
= 132 20044
imp 20045 89
all 20046
imp 20047 89
imp 20048 89
imp 20042 20049
imp 20050 89
* 20036 5
s 20052
= 956 20053
imp 20054 89
all 20055
imp 20056 89
* 1 20053
+ 20058 283
= 17 20059
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
imp 20057 20064
imp 20065 89
imp 20066 89
imp 20051 20067
imp 20068 89
imp 20069 89
imp 20035 20070
imp 20071 89
imp 20072 89
imp 253 20073
imp 20074 89
imp 20075 89
imp 237 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
all 20085
imp 20086 89
imp 20087 89
all 20088
imp 20089 89
imp 20090 14013
imp 20026 20091
imp 20002 20092
imp 6033 20093
all 20094
all 20095
all 20096
all 20097
imp 5713 6319
all 20099
all 20100
all 20101
imp 20102 15230
imp 20103 89
imp 20104 89
imp 253 20105
imp 20106 89
imp 20107 89
imp 237 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
all 20117
imp 20118 89
imp 20119 89
all 20120
imp 20121 89
* 221 5817
+ 20123 4338
= 255 20124
imp 20125 89
all 20126
imp 20127 89
imp 20128 6319
all 20129
all 20130
all 20131
s 19755
* 20133 117
s 20134
= 939 20135
imp 20136 89
all 20137
imp 20138 89
* 1 20135
+ 20140 260
= 132 20141
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 20139 20146
imp 20147 89
* 20133 5
s 20149
= 956 20150
imp 20151 89
all 20152
imp 20153 89
* 1 20150
+ 20155 283
= 17 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
imp 20154 20161
imp 20162 89
imp 20163 89
imp 20148 20164
imp 20165 89
imp 20166 89
imp 20132 20167
imp 20168 89
imp 20169 89
imp 253 20170
imp 20171 89
imp 20172 89
imp 237 20173
imp 20174 89
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
all 20179
imp 20180 89
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
imp 20187 2642
imp 20122 20188
imp 11499 20189
imp 6258 20190
all 20191
all 20192
all 20193
all 20194
all 20195
* 221 6056
+ 20197 1204
= 255 20198
imp 20199 89
all 20200
imp 20201 89
imp 20202 6537
all 20203
all 20204
all 20205
+ 14057 896
s 20207
* 20208 117
s 20209
= 939 20210
imp 20211 89
all 20212
imp 20213 89
* 1 20210
+ 20215 260
= 132 20216
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 20214 20221
imp 20222 89
* 20208 5
s 20224
= 956 20225
imp 20226 89
all 20227
imp 20228 89
* 1 20225
+ 20230 283
= 17 20231
imp 20232 89
all 20233
imp 20234 89
imp 20235 89
imp 20229 20236
imp 20237 89
imp 20238 89
imp 20223 20239
imp 20240 89
imp 20241 89
imp 20206 20242
imp 20243 89
imp 20244 89
imp 253 20245
imp 20246 89
imp 20247 89
imp 237 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
all 20260
imp 20261 89
imp 20262 2642
imp 11648 20263
imp 17372 20264
imp 6484 20265
all 20266
all 20267
all 20268
all 20269
all 20270
all 20271
imp 2384 6755
all 20273
all 20274
all 20275
imp 20276 3602
imp 20277 89
imp 20278 89
imp 253 20279
imp 20280 89
imp 20281 89
imp 237 20282
imp 20283 89
imp 20284 89
all 20285
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
imp 3782 6755
all 20297
all 20298
all 20299
imp 20300 3822
imp 20301 89
imp 20302 89
imp 253 20303
imp 20304 89
imp 20305 89
imp 237 20306
imp 20307 89
imp 20308 89
all 20309
imp 20310 89
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
all 20315
imp 20316 89
imp 20317 89
all 20318
imp 20319 89
imp 20320 2642
imp 6831 20321
imp 20296 20322
imp 6702 20323
all 20324
all 20325
all 20326
all 20327
all 20328
all 20329
all 20330
= 6919 3727
+ 6932 2033
s 20333
+ 20334 1
= 20335 302
imp 20336 89
all 20337
imp 20338 89
+ 307 20333
= 267 20340
imp 20341 89
all 20342
imp 20343 89
imp 20344 89
imp 20339 20345
imp 20346 89
imp 20347 6965
imp 20348 89
imp 292 20349
imp 276 20350
imp 2384 20351
all 20352
all 20353
all 20354
imp 20355 3602
imp 20356 89
imp 20357 89
imp 253 20358
imp 20359 89
imp 20360 89
imp 237 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
all 20373
imp 20374 89
imp 2280 20351
all 20376
all 20377
all 20378
imp 20379 3650
imp 20380 89
imp 20381 89
imp 253 20382
imp 20383 89
imp 20384 89
imp 237 20385
imp 20386 89
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
all 20391
imp 20392 89
imp 20393 89
all 20394
imp 20395 89
imp 20396 89
all 20397
imp 20398 89
imp 3782 20351
all 20400
all 20401
all 20402
imp 20403 3822
imp 20404 89
imp 20405 89
imp 253 20406
imp 20407 89
imp 20408 89
imp 237 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 20417 89
all 20418
imp 20419 89
imp 20420 89
all 20421
imp 20422 89
imp 20423 2642
imp 20399 20424
imp 20375 20425
imp 20332 20426
all 20427
all 20428
all 20429
all 20430
all 20431
all 20432
all 20433
all 20434
spec 3855 1206 4245
spec 20435 894 20436
spec 20331 896 20437
spec 20272 295 20438
spec 20196 267 20439
spec 20098 260 20440
spec 19967 5 20441
spec 19824 1 20442
spec 19667 117 20443
spec 19525 17 20444
mp 10479 20445 4245
mp 19368 20446 4245
mp 19249 20447 4245
imp 8823 4377
all 20449
all 20450
all 20451
imp 20452 11832
imp 20453 89
imp 20454 89
imp 253 20455
imp 20456 89
imp 20457 89
imp 237 20458
imp 20459 89
imp 20460 89
all 20461
imp 20462 89
imp 20463 89
all 20464
imp 20465 89
imp 20466 89
all 20467
imp 20468 89
imp 20469 89
all 20470
imp 20471 89
+ 15436 295
+ 20473 889
= 4314 20474
+ 2186 293
+ 20476 1
= 3428 20477
= 889 20476
imp 20478 20479
= 9098 8
= 896 5
imp 20481 20482
all 20483
spec 40 293 4245
spec 20484 20473 20485
spec 20480 889 20486
= 4326 1
+ 295 889
+ 15436 20489
+ 293 896
+ 2186 20491
= 20492 1
+ 295 11971
+ 20476 896
= 1 20495
= 20495 1
+ 295 11878
+ 20498 889
+ 293 4604
+ 20500 896
= 20501 1
+ 11878 889
+ 295 20503
+ 4604 896
+ 293 20505
= 20506 4297
= 20505 1
+ 894 9098
+ 896 5350
= 20509 20510
spec 9036 889 9037
spec 20511 896 20512
+ 896 12109
+ 894 896
+ 894 20515
= 20516 5350
spec 9024 889 9025
refl 20514
law 20519
subst 20517 12109 4326 20518 20520
spec 15501 889 15507
subst 20508 20514 12059 20521 20522
subst 20508 12059 11971 20513 20523
refl 20504
law 20525
subst 20507 20503 11971 20524 20526
+ 20500 1
+ 293 15499
= 20528 20529
+ 889 5
+ 20531 1
+ 889 8
= 20532 20533
all 20534
spec 23 295 4245
spec 20535 11878 20536
spec 20530 889 20537
subst 20502 20504 20494 20527 20538
= 20495 12112
= 20476 1
+ 11878 295
+ 4604 293
= 20543 1
+ 295 896
+ 896 20545
+ 894 4297
+ 293 5350
= 20547 20548
spec 9036 295 9037
spec 20549 896 20550
+ 896 295
+ 896 20552
+ 894 2103
= 20554 5350
spec 9024 295 9025
refl 20553
law 20557
subst 20555 20552 20545 20556 20558
spec 15501 295 15507
subst 20544 20553 20546 20559 20560
subst 20544 20546 20498 20551 20561
= 20476 14532
refl 20473
law 20564
subst 20563 15436 11878 15533 20565
subst 20541 20542 20498 20562 20566
refl 20474
law 20568
subst 20540 20473 20498 20567 20569
subst 20497 20499 20494 20539 20570
subst 20496 20474 20494 20571 20569
+ 11878 20489
+ 4604 20491
= 20574 1
+ 295 4326
+ 896 20576
+ 293 4548
+ 894 20578
= 20579 1
+ 295 12059
+ 894 4548
+ 293 20582
= 20583 4297
refl 20581
law 20585
subst 20584 12059 11971 20513 20586
spec 20549 4326 20550
subst 20580 20581 20494 20587 20588
+ 896 20489
+ 896 20590
+ 894 20491
+ 894 20592
= 20593 5350
= 20592 1
+ 295 12109
+ 293 20515
= 20597 4297
refl 20596
law 20599
subst 20598 12109 4326 20518 20600
spec 20549 889 20550
subst 20595 20596 20576 20601 20602
refl 20591
law 20604
subst 20594 20590 20576 20603 20605
spec 15501 20489 15507
subst 20575 20591 20577 20606 20607
subst 20575 20577 20494 20589 20608
+ 1 20491
= 20492 20610
refl 20490
law 20612
subst 20611 15436 11878 15533 20613
subst 20493 20573 20494 20609 20614
subst 20493 20494 20474 20572 20615
+ 1 1
= 20617 20610
= 1 2186
= 1 20491
refl 20489
law 20621
subst 20620 20489 15436 4245 20622
subst 20619 15436 20489 20623 15531
+ 20489 20489
refl 20625
law 20626
subst 20618 20489 15436 20624 20627
subst 15497 20490 20474 20616 20628
subst 15495 15482 20474 20629 15578
subst 20488 4250 20474 20630 4245
mp 20475 20487 20631
subst 20472 293 20473 20632 4245
mp 19320 20448 20633
mp 13088 13156 20634
imp 9689 16354
imp 20636 89
imp 20637 89
imp 253 20638
imp 20639 89
imp 20640 89
imp 237 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
all 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
= 20489 15436
= 20491 2186
= 2729 5284
imp 20658 89
all 20659
imp 20660 89
+ 5289 896
= 132 20662
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
imp 20661 20667
imp 20668 89
= 2324 5300
imp 20670 89
all 20671
imp 20672 89
+ 5305 889
= 17 20674
imp 20675 89
all 20676
imp 20677 89
imp 20678 89
imp 20673 20679
imp 20680 89
imp 20681 89
imp 20669 20682
imp 20683 89
imp 20684 89
imp 5280 20685
imp 20686 89
imp 20687 89
imp 253 20688
imp 20689 89
imp 20690 89
imp 237 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
all 20700
imp 20701 89
imp 20702 89
all 20703
imp 20704 89
imp 19420 18292
imp 20706 89
imp 20707 89
imp 253 20708
imp 20709 89
imp 20710 89
imp 237 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
all 20720
imp 20721 89
imp 20722 89
all 20723
imp 20724 89
imp 20725 14798
imp 20705 20726
imp 19416 20727
imp 20657 20728
imp 5361 20729
+ 889 894
= 20731 15418
= 3207 5220
imp 20733 89
all 20734
imp 20735 89
+ 5225 894
= 132 20737
imp 20738 89
all 20739
imp 20740 89
imp 20741 89
imp 20736 20742
imp 20743 89
= 2729 5235
imp 20745 89
all 20746
imp 20747 89
+ 5240 896
= 17 20749
imp 20750 89
all 20751
imp 20752 89
imp 20753 89
imp 20748 20754
imp 20755 89
imp 20756 89
imp 20744 20757
imp 20758 89
imp 20759 89
imp 5397 20760
imp 20761 89
imp 20762 89
imp 253 20763
imp 20764 89
imp 20765 89
imp 237 20766
imp 20767 89
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
all 20772
imp 20773 89
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
all 20778
imp 20779 89
imp 19577 9765
imp 20781 89
imp 20782 89
imp 253 20783
imp 20784 89
imp 20785 89
imp 237 20786
imp 20787 89
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
all 20795
imp 20796 89
imp 20797 89
all 20798
imp 20799 89
imp 20800 14879
imp 20780 20801
imp 19573 20802
imp 20732 20803
imp 5372 20804
all 20805
+ 896 1206
= 20807 12836
= 5298 5519
imp 20809 89
all 20810
imp 20811 89
+ 5524 1206
= 132 20813
imp 20814 89
all 20815
imp 20816 89
imp 20817 89
imp 20812 20818
imp 20819 89
imp 20820 15123
imp 20821 89
imp 20822 89
imp 5636 20823
imp 20824 89
imp 20825 89
imp 253 20826
imp 20827 89
imp 20828 89
imp 237 20829
imp 20830 89
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 20840 89
all 20841
imp 20842 89
imp 19719 18506
imp 20844 89
imp 20845 89
imp 253 20846
imp 20847 89
imp 20848 89
imp 237 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
all 20861
imp 20862 89
imp 20863 14989
imp 20843 20864
imp 19715 20865
imp 20808 20866
imp 5591 20867
all 20868
all 20869
+ 894 1204
= 20871 3777
imp 19876 16990
imp 20873 89
imp 20874 89
imp 253 20875
imp 20876 89
imp 20877 89
imp 237 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
all 20884
imp 20885 89
imp 20886 89
all 20887
imp 20888 89
imp 20889 89
all 20890
imp 20891 89
imp 20892 13832
imp 15250 20893
imp 19872 20894
imp 20872 20895
imp 5794 20896
all 20897
all 20898
all 20899
+ 1206 1533
= 20901 13414
imp 20006 17106
imp 20903 89
imp 20904 89
imp 253 20905
imp 20906 89
imp 20907 89
imp 237 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
all 20914
imp 20915 89
imp 20916 89
all 20917
imp 20918 89
imp 20919 89
all 20920
imp 20921 89
imp 20922 14013
imp 16109 20923
imp 20002 20924
imp 20902 20925
imp 6033 20926
all 20927
all 20928
all 20929
all 20930
+ 1204 2032
= 20932 12826
imp 20102 5752
imp 20934 89
imp 20935 89
imp 253 20936
imp 20937 89
imp 20938 89
imp 237 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
imp 20953 2642
imp 16211 20954
imp 11499 20955
imp 20933 20956
imp 6258 20957
all 20958
all 20959
all 20960
all 20961
all 20962
+ 260 2030
= 20964 13270
imp 11628 2610
imp 20966 89
imp 20967 89
imp 253 20968
imp 20969 89
imp 20970 89
imp 237 20971
imp 20972 89
imp 20973 89
all 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 20982 89
all 20983
imp 20984 89
imp 20985 2642
imp 16290 20986
imp 17372 20987
imp 20965 20988
imp 6484 20989
all 20990
all 20991
all 20992
all 20993
all 20994
all 20995
= 2275 13404
imp 20276 2423
imp 20998 89
imp 20999 89
imp 253 21000
imp 21001 89
imp 21002 89
imp 237 21003
imp 21004 89
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
all 21009
imp 21010 89
imp 21011 89
all 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 6811 2610
imp 21018 89
imp 21019 89
imp 253 21020
imp 21021 89
imp 21022 89
imp 237 21023
imp 21024 89
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
all 21032
imp 21033 89
imp 21034 89
all 21035
imp 21036 89
imp 21037 2642
imp 21017 21038
imp 17494 21039
imp 20997 21040
imp 6702 21041
all 21042
all 21043
all 21044
all 21045
all 21046
all 21047
all 21048
imp 2447 6969
all 21050
all 21051
all 21052
imp 21053 2562
imp 21054 89
imp 21055 89
imp 253 21056
imp 21057 89
imp 21058 89
imp 237 21059
imp 21060 89
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
all 21065
imp 21066 89
imp 21067 89
all 21068
imp 21069 89
imp 21070 89
all 21071
imp 21072 89
imp 6973 2423
imp 21074 89
imp 21075 89
imp 253 21076
imp 21077 89
imp 21078 89
imp 237 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
all 21088
imp 21089 89
imp 21090 89
all 21091
imp 21092 89
imp 6997 2610
imp 21094 89
imp 21095 89
imp 253 21096
imp 21097 89
imp 21098 89
imp 237 21099
imp 21100 89
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
all 21105
imp 21106 89
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
imp 21113 2642
imp 21093 21114
imp 21073 21115
imp 2534 21116
imp 6921 21117
all 21118
all 21119
all 21120
all 21121
all 21122
all 21123
all 21124
all 21125
= 7103 2273
+ 7107 2283
s 21128
+ 21129 1
= 21130 302
imp 21131 89
all 21132
imp 21133 89
+ 307 21128
= 267 21135
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
imp 21134 21140
imp 21141 89
imp 21142 7140
imp 21143 89
imp 292 21144
imp 276 21145
imp 2447 21146
all 21147
all 21148
all 21149
imp 21150 2562
imp 21151 89
imp 21152 89
imp 253 21153
imp 21154 89
imp 21155 89
imp 237 21156
imp 21157 89
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 21167 89
all 21168
imp 21169 89
imp 2384 21146
all 21171
all 21172
all 21173
imp 21174 2423
imp 21175 89
imp 21176 89
imp 253 21177
imp 21178 89
imp 21179 89
imp 237 21180
imp 21181 89
imp 21182 89
all 21183
imp 21184 89
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
all 21189
imp 21190 89
imp 21191 89
all 21192
imp 21193 89
imp 2280 21146
all 21195
all 21196
all 21197
imp 21198 2610
imp 21199 89
imp 21200 89
imp 253 21201
imp 21202 89
imp 21203 89
imp 237 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 21212 89
all 21213
imp 21214 89
imp 21215 89
all 21216
imp 21217 89
imp 21218 2642
imp 21194 21219
imp 21170 21220
imp 2534 21221
imp 21127 21222
all 21223
all 21224
all 21225
all 21226
all 21227
all 21228
all 21229
all 21230
all 21231
spec 2657 1206 4245
spec 21232 894 21233
spec 21126 896 21234
spec 21049 889 21235
spec 20996 295 21236
spec 20963 267 21237
spec 20931 260 21238
spec 20900 283 21239
spec 20870 132 21240
spec 20806 5 21241
spec 20730 1 21242
mp 10479 21243 4245
mp 20656 21244 4245
mp 19368 21245 4245
mp 20655 21246 4245
mp 19249 21247 4245
subst 14704 14705 623 14713 21248
subst 14672 0 0 14697 21249
mp 14663 14695 21250
mp 13080 20635 21251
mp 13007 13072 21252
mp 12996 4245 21253
intro 21254
gen 21255
mp 19251 4245 21256
intro 21257
dne 21258
mp 12989 4245 21259
intro 21260
gen 21261
mp 19254 19255 21262
intro 21263
dne 21264
intro 21265
intro 21266
intro 21267
intro 21268
intro 21269
intro 21270
gen 21271
gen 21272
gen 21273
gen 21274
gen 21275
gen 21276
gen 21277
gen 21278
gen 21279
gen 21280
gen 21281
gen 21282
mp 3977 19225 21283
intro 21284
= 255 12826
imp 21286 89
all 21287
imp 21288 89
imp 21289 2724
all 21290
all 21291
all 21292
s 12836
* 21294 117
s 21295
= 939 21296
imp 21297 89
all 21298
imp 21299 89
* 1 21296
+ 21301 260
= 132 21302
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
imp 21300 21307
imp 21308 89
* 21294 5
s 21310
= 956 21311
imp 21312 89
all 21313
imp 21314 89
* 1 21311
+ 21316 283
= 17 21317
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 21315 21322
imp 21323 89
imp 21324 89
imp 21309 21325
imp 21326 89
imp 21327 89
imp 21293 21328
imp 21329 89
imp 21330 89
imp 253 21331
imp 21332 89
imp 21333 89
imp 237 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 21342 89
all 21343
imp 21344 89
imp 21345 89
all 21346
imp 21347 89
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
all 21352
spec 12927 12928 12981
+ 132 260
+ 21355 296
+ 0 4178
= 21356 21357
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
all 21362
imp 21363 89
+ 283 267
+ 21365 7461
= 21366 13081
imp 21367 89
all 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
= 4178 21355
imp 21374 89
all 21375
imp 21376 89
= 2507 5
imp 21378 89
all 21379
imp 21380 89
imp 21381 14704
spec 1803 267 4245
spec 21382 2631 21383
+ 5 51
* 21385 283
* 1 12234
+ 21386 21387
* 1997 260
* 5 12237
+ 21389 21390
= 21391 1
* 7491 132
+ 1448 21393
+ 21394 283
= 14707 21355
* 897 283
+ 3107 21397
= 1 21398
= 117 21394
* 5 132
+ 21401 12314
= 17 21402
imp 21403 89
imp 21400 21404
= 1465 12840
imp 21406 89
all 21407
imp 21408 89
+ 12845 295
= 132 21410
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 21409 21415
imp 21416 89
= 1478 12855
imp 21418 89
all 21419
imp 21420 89
+ 12860 267
= 17 21422
imp 21423 89
all 21424
imp 21425 89
imp 21426 89
imp 21421 21427
imp 21428 89
imp 21429 89
imp 21417 21430
imp 21431 89
imp 21432 89
imp 12835 21433
imp 21434 89
imp 21435 89
imp 253 21436
imp 21437 89
imp 21438 89
imp 237 21439
imp 21440 89
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
all 21445
imp 21446 89
imp 21447 89
all 21448
imp 21449 89
imp 21450 89
all 21451
imp 21452 89
= 2341 13282
imp 21454 89
all 21455
imp 21456 89
+ 13287 293
= 132 21458
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 21457 21463
imp 21464 89
imp 21465 14766
imp 21466 89
imp 21467 89
imp 13279 21468
imp 21469 89
imp 21470 89
imp 253 21471
imp 21472 89
imp 21473 89
imp 237 21474
imp 21475 89
imp 21476 89
all 21477
imp 21478 89
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 21485 89
all 21486
imp 21487 89
= 132 21398
+ 1441 1303
= 1 21490
imp 21491 89
imp 21489 21492
imp 21493 89
imp 21488 21494
imp 14753 21495
* 117 267
* 894 17
* 21498 260
+ 21497 21499
= 5 21500
* 17 267
+ 3103 21502
= 1 21503
imp 21504 89
imp 21501 21505
imp 21506 89
imp 14870 21507
imp 14822 21508
all 21509
* 132 295
* 1206 117
* 21512 17
+ 21511 21513
= 5 21514
* 117 295
+ 151 21516
= 1 21517
imp 21518 89
imp 21515 21519
imp 21520 89
imp 14980 21521
imp 14932 21522
all 21523
all 21524
* 1204 132
* 21526 17
+ 2164 21527
= 5 21528
+ 3104 1906
= 1 21530
imp 21531 89
imp 21529 21532
imp 21533 89
imp 15091 21534
imp 15043 21535
all 21536
all 21537
all 21538
+ 13876 894
= 255 21540
imp 21541 89
all 21542
imp 21543 89
imp 21544 5632
all 21545
all 21546
all 21547
+ 13404 293
s 21549
* 21550 117
s 21551
= 939 21552
imp 21553 89
all 21554
imp 21555 89
* 1 21552
+ 21557 260
= 132 21558
imp 21559 89
all 21560
imp 21561 89
imp 21562 89
imp 21556 21563
imp 21564 89
* 21550 5
s 21566
= 956 21567
imp 21568 89
all 21569
imp 21570 89
* 1 21567
+ 21572 283
= 17 21573
imp 21574 89
all 21575
imp 21576 89
imp 21577 89
imp 21571 21578
imp 21579 89
imp 21580 89
imp 21565 21581
imp 21582 89
imp 21583 89
imp 21548 21584
imp 21585 89
imp 21586 89
imp 253 21587
imp 21588 89
imp 21589 89
imp 237 21590
imp 21591 89
imp 21592 89
all 21593
imp 21594 89
imp 21595 89
all 21596
imp 21597 89
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
all 21602
imp 21603 89
* 1533 283
* 21605 17
+ 2159 21606
= 5 21607
imp 21608 2167
imp 21609 89
imp 21604 21610
imp 5709 21611
all 21612
all 21613
all 21614
all 21615
= 255 13270
imp 21617 89
all 21618
imp 21619 89
imp 21620 3202
all 21621
all 21622
all 21623
s 3777
* 21625 117
s 21626
= 1478 21627
imp 21628 89
all 21629
imp 21630 89
* 1 21627
+ 21632 267
= 132 21633
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
imp 21631 21638
imp 21639 89
* 21625 5
s 21641
= 956 21642
imp 21643 89
all 21644
imp 21645 89
* 1 21642
+ 21647 283
= 17 21648
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
imp 21646 21653
imp 21654 89
imp 21655 89
imp 21640 21656
imp 21657 89
imp 21658 89
imp 21624 21659
imp 21660 89
imp 21661 89
imp 253 21662
imp 21663 89
imp 21664 89
imp 237 21665
imp 21666 89
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
all 21671
imp 21672 89
imp 21673 89
all 21674
imp 21675 89
imp 21676 89
all 21677
imp 21678 89
imp 1203 5855
all 21680
all 21681
all 21682
imp 21683 1494
imp 21684 89
imp 21685 89
imp 253 21686
imp 21687 89
imp 21688 89
imp 237 21689
imp 21690 89
imp 21691 89
all 21692
imp 21693 89
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
all 21701
imp 21702 89
+ 14057 894
= 255 21704
imp 21705 89
all 21706
imp 21707 89
imp 21708 5855
all 21709
all 21710
all 21711
+ 13550 293
s 21713
* 21714 117
s 21715
= 939 21716
imp 21717 89
all 21718
imp 21719 89
* 1 21716
+ 21721 260
= 132 21722
imp 21723 89
all 21724
imp 21725 89
imp 21726 89
imp 21720 21727
imp 21728 89
* 21714 5
s 21730
= 956 21731
imp 21732 89
all 21733
imp 21734 89
* 1 21731
+ 21736 283
= 17 21737
imp 21738 89
all 21739
imp 21740 89
imp 21741 89
imp 21735 21742
imp 21743 89
imp 21744 89
imp 21729 21745
imp 21746 89
imp 21747 89
imp 21712 21748
imp 21749 89
imp 21750 89
imp 253 21751
imp 21752 89
imp 21753 89
imp 237 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 21762 89
all 21763
imp 21764 89
imp 21765 89
all 21766
imp 21767 89
* 267 117
* 2032 283
* 21770 17
+ 21769 21771
= 5 21772
* 267 17
+ 21774 2164
= 1 21775
imp 21776 89
imp 21773 21777
imp 21778 89
imp 21768 21779
imp 21703 21780
all 21781
all 21782
all 21783
all 21784
all 21785
imp 21679 21786
= 255 13404
imp 21788 89
all 21789
imp 21790 89
imp 21791 9685
all 21792
all 21793
all 21794
s 13414
* 21796 117
s 21797
= 939 21798
imp 21799 89
all 21800
imp 21801 89
* 1 21798
+ 21803 260
= 132 21804
imp 21805 89
all 21806
imp 21807 89
imp 21808 89
imp 21802 21809
imp 21810 89
* 21796 5
s 21812
= 956 21813
imp 21814 89
all 21815
imp 21816 89
* 1 21813
+ 21818 283
= 17 21819
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
imp 21817 21824
imp 21825 89
imp 21826 89
imp 21811 21827
imp 21828 89
imp 21829 89
imp 21795 21830
imp 21831 89
imp 21832 89
imp 253 21833
imp 21834 89
imp 21835 89
imp 237 21836
imp 21837 89
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
all 21842
imp 21843 89
imp 21844 89
all 21845
imp 21846 89
imp 21847 89
all 21848
imp 21849 89
imp 1203 6094
all 21851
all 21852
all 21853
imp 21854 1494
imp 21855 89
imp 21856 89
imp 253 21857
imp 21858 89
imp 21859 89
imp 237 21860
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
all 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
+ 14195 894
= 255 21875
imp 21876 89
all 21877
imp 21878 89
imp 21879 6094
all 21880
all 21881
all 21882
+ 13695 293
s 21884
* 21885 117
s 21886
= 939 21887
imp 21888 89
all 21889
imp 21890 89
* 1 21887
+ 21892 260
= 132 21893
imp 21894 89
all 21895
imp 21896 89
imp 21897 89
imp 21891 21898
imp 21899 89
* 21885 5
s 21901
= 956 21902
imp 21903 89
all 21904
imp 21905 89
* 1 21902
+ 21907 283
= 17 21908
imp 21909 89
all 21910
imp 21911 89
imp 21912 89
imp 21906 21913
imp 21914 89
imp 21915 89
imp 21900 21916
imp 21917 89
imp 21918 89
imp 21883 21919
imp 21920 89
imp 21921 89
imp 253 21922
imp 21923 89
imp 21924 89
imp 237 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
all 21934
imp 21935 89
imp 21936 89
all 21937
imp 21938 89
* 2030 283
* 21940 17
+ 2159 21941
= 5 21942
imp 21943 2167
imp 21944 89
imp 21939 21945
imp 21874 21946
all 21947
all 21948
all 21949
all 21950
all 21951
imp 21850 21952
all 21953
imp 8517 1494
imp 21955 89
imp 21956 89
imp 253 21957
imp 21958 89
imp 21959 89
imp 237 21960
imp 21961 89
imp 21962 89
all 21963
imp 21964 89
imp 21965 89
all 21966
imp 21967 89
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
all 21972
imp 21973 89
imp 2098 6319
all 21975
all 21976
all 21977
imp 21978 2138
imp 21979 89
imp 21980 89
imp 253 21981
imp 21982 89
imp 21983 89
imp 237 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 21995 89
all 21996
imp 21997 89
* 2281 283
* 21999 17
+ 2159 22000
= 5 22001
imp 22002 2167
imp 22003 89
imp 21998 22004
imp 21974 22005
all 22006
all 22007
all 22008
all 22009
all 22010
imp 4401 22011
all 22012
all 22013
imp 1203 14346
all 22015
all 22016
all 22017
imp 22018 1494
imp 22019 89
imp 22020 89
imp 253 22021
imp 22022 89
imp 22023 89
imp 237 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
imp 22032 89
all 22033
imp 22034 89
imp 22035 89
all 22036
imp 22037 89
imp 2098 14346
all 22039
all 22040
all 22041
imp 22042 2138
imp 22043 89
imp 22044 89
imp 253 22045
imp 22046 89
imp 22047 89
imp 237 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
imp 22056 89
all 22057
imp 22058 89
imp 22059 89
all 22060
imp 22061 89
imp 22062 2169
imp 22038 22063
all 22064
all 22065
all 22066
all 22067
all 22068
imp 15396 22069
all 22070
all 22071
all 22072
spec 2181 896 4245
spec 22073 889 22074
spec 22014 2195 22075
spec 21954 5 22076
spec 21787 1 22077
mp 21348 22078 4245
spec 21616 295 22079
spec 21539 283 22080
spec 21525 132 22081
spec 21510 117 22082
spec 21496 17 22083
mp 14733 22084 4245
mp 21453 22085 4245
mp 21400 4245 4245
intro 22087
intro 22088
mp 21405 22086 22089
intro 22090
dne 22091
subst 2890 117 21394 22092 18126
refl 21394
law 22094
subst 21399 21394 117 22093 22095
refl 2631
law 22097
subst 21396 117 21394 22096 22098
* 1 11859
+ 1448 283
+ 22100 22101
+ 21398 260
= 1 22103
= 22103 1
+ 22100 1448
+ 22106 283
* 5 11881
+ 22108 3107
+ 22109 1
+ 3107 1
+ 22108 22111
= 22110 22112
* 17 12498
+ 22114 5
+ 22115 1
+ 22114 8
= 22116 22117
all 22118
spec 23 22100 4245
spec 22119 1448 22120
spec 22113 283 22121
= 22103 14707
= 21398 1
+ 1448 22100
+ 1 3107
= 22111 22126
spec 15 1448 4245
spec 22127 22100 22128
= 21398 22111
= 21397 1
* 14554 132
* 1345 283
= 22133 1
= 21390 59
refl 21387
law 22136
subst 22135 12234 11859 12263 22137
* 1345 1
* 5 7995
= 22139 22140
spec 86 1 4245
spec 85 889 22142
spec 22141 132 22143
subst 22134 21387 22100 22138 22144
= 21397 12314
spec 12261 1 12262
refl 21393
law 22148
subst 22146 7491 14554 22147 22149
subst 22131 22132 22100 22145 22150
subst 22130 21393 22100 22151 22095
subst 22124 22125 22106 22129 22152
refl 21395
law 22154
subst 22123 21394 22106 22153 22155
subst 22105 22107 22102 22122 22156
subst 22104 21395 22102 22157 22155
+ 22101 22100
+ 3107 260
+ 22160 22108
= 22161 1
+ 22100 283
+ 1448 22163
+ 22108 1
+ 3107 22165
= 22166 22112
+ 21497 8
+ 21497 1
+ 5 22169
= 22168 22170
all 22171
spec 34 1448 4245
spec 22172 22100 22173
spec 22167 283 22174
+ 283 22100
+ 1448 22176
+ 260 22108
+ 3107 22178
= 22179 22111
spec 14708 22100 14709
refl 22177
law 22182
subst 22180 22176 22163 22181 22183
+ 22160 1
+ 3107 2951
= 22185 22186
+ 21497 5
+ 22188 1
= 22189 22168
all 22190
spec 23 1448 4245
spec 22191 283 22192
spec 22187 22100 22193
subst 22162 22177 22164 22184 22194
subst 22162 22164 22102 22175 22195
+ 22101 21387
+ 22160 21390
= 22198 22185
refl 22197
law 22200
subst 22199 21387 22100 22138 22201
+ 1 21390
= 21391 22203
= 21389 1
* 4941 283
+ 51 17
* 22207 260
= 22208 1
+ 283 1448
spec 14708 1448 14709
* 51 283
+ 22212 1448
* 51 260
+ 22214 3107
= 22215 22126
spec 56 283 4245
refl 22213
law 22218
subst 22216 22212 283 22217 22219
* 22207 1
+ 55 70
= 22221 22222
spec 4945 5 4946
spec 22223 283 22224
subst 22209 22213 22210 22220 22225
subst 22209 22210 22101 22211 22226
= 21389 1307
= 25 42
spec 15 5 4245
spec 22229 51 22230
refl 21386
law 22232
subst 22228 21385 4941 22231 22233
subst 22205 22206 22101 22227 22234
refl 21388
law 22236
subst 22204 21386 22101 22235 22237
subst 21392 22197 22159 22202 22238
subst 21392 22159 22102 22196 22239
subst 21392 22102 21395 22158 22240
subst 21392 21395 2631 22099 22241
= 4178 21390
imp 22243 89
all 22244
imp 22245 89
= 4178 21389
imp 22247 89
all 22248
imp 22249 89
* 4865 267
= 2507 22251
imp 22252 89
all 22253
imp 22254 89
+ 22251 5
= 2507 22256
imp 22257 89
all 22258
imp 22259 89
imp 21381 22260
imp 22255 22261
= 7491 17
imp 22263 89
all 22264
imp 22265 89
= 7491 5
imp 22267 89
all 22268
imp 22269 89
= 7491 18
imp 22271 89
all 22272
imp 22273 89
imp 22270 22274
imp 22266 22275
all 22276
spec 3724 267 4245
spec 22277 21386 22278
spec 22262 21387 22279
= 4178 1997
imp 22281 89
all 22282
imp 22283 89
= 2507 4865
imp 22285 89
all 22286
imp 22287 89
* 4865 5
= 2507 22289
imp 22290 89
all 22291
imp 22292 89
imp 22288 22293
= 7491 69
imp 22295 89
all 22296
imp 22297 89
imp 22266 22298
all 22299
spec 402 267 4245
spec 22300 21385 22301
spec 22294 283 22302
= 4178 5
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 22284 22308
imp 21381 89
imp 22288 22310
imp 22311 89
imp 21679 22312
imp 10476 22313
imp 3423 22314
= 7491 1997
imp 22316 89
all 22317
imp 22318 89
imp 22270 89
imp 22319 22320
imp 22321 89
imp 21850 22322
imp 10503 22323
imp 10479 22324
all 22325
imp 5410 15020
imp 22327 89
imp 22328 89
imp 5217 22329
imp 22330 89
imp 22331 89
imp 253 22332
imp 22333 89
imp 22334 89
imp 237 22335
imp 22336 89
imp 22337 89
all 22338
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
all 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
= 255 13550
imp 22350 89
all 22351
imp 22352 89
imp 22353 4377
all 22354
all 22355
all 22356
s 12826
* 22358 117
s 22359
= 939 22360
imp 22361 89
all 22362
imp 22363 89
* 1 22360
+ 22365 260
= 132 22366
imp 22367 89
all 22368
imp 22369 89
imp 22370 89
imp 22364 22371
imp 22372 89
* 22358 5
s 22374
= 956 22375
imp 22376 89
all 22377
imp 22378 89
* 1 22375
+ 22380 283
= 17 22381
imp 22382 89
all 22383
imp 22384 89
imp 22385 89
imp 22379 22386
imp 22387 89
imp 22388 89
imp 22373 22389
imp 22390 89
imp 22391 89
imp 22357 22392
imp 22393 89
imp 22394 89
imp 253 22395
imp 22396 89
imp 22397 89
imp 237 22398
imp 22399 89
imp 22400 89
all 22401
imp 22402 89
imp 22403 89
all 22404
imp 22405 89
imp 22406 89
all 22407
imp 22408 89
imp 22409 89
all 22410
imp 22411 89
= 7995 1997
imp 22413 89
all 22414
imp 22415 89
= 7995 5
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
imp 22416 22421
imp 22422 89
imp 22412 22423
imp 22349 22424
imp 5361 22425
all 22426
all 22427
imp 5516 15126
imp 22429 89
imp 22430 89
imp 253 22431
imp 22432 89
imp 22433 89
imp 237 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
all 22446
imp 22447 89
= 255 13695
imp 22449 89
all 22450
imp 22451 89
imp 22452 4445
all 22453
all 22454
all 22455
s 13270
* 22457 117
s 22458
= 939 22459
imp 22460 89
all 22461
imp 22462 89
* 1 22459
+ 22464 260
= 132 22465
imp 22466 89
all 22467
imp 22468 89
imp 22469 89
imp 22463 22470
imp 22471 89
* 22457 5
s 22473
= 956 22474
imp 22475 89
all 22476
imp 22477 89
* 1 22474
+ 22479 283
= 17 22480
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
imp 22478 22485
imp 22486 89
imp 22487 89
imp 22472 22488
imp 22489 89
imp 22490 89
imp 22456 22491
imp 22492 89
imp 22493 89
imp 253 22494
imp 22495 89
imp 22496 89
imp 237 22497
imp 22498 89
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
all 22503
imp 22504 89
imp 22505 89
all 22506
imp 22507 89
imp 22508 89
all 22509
imp 22510 89
imp 22511 2261
imp 22448 22512
imp 5372 22513
all 22514
all 22515
all 22516
imp 2190 5632
all 22518
all 22519
all 22520
imp 22521 2230
imp 22522 89
imp 22523 89
imp 253 22524
imp 22525 89
imp 22526 89
imp 237 22527
imp 22528 89
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
all 22533
imp 22534 89
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 2261
imp 5709 22542
imp 5591 22543
all 22544
all 22545
all 22546
all 22547
= 5792 2184
+ 5818 1207
s 22550
+ 22551 1
= 22552 302
imp 22553 89
all 22554
imp 22555 89
+ 307 22550
= 267 22557
imp 22558 89
all 22559
imp 22560 89
imp 22561 89
imp 22556 22562
imp 22563 89
imp 22564 5851
imp 22565 89
imp 292 22566
imp 276 22567
imp 1203 22568
all 22569
all 22570
all 22571
imp 22572 1494
imp 22573 89
imp 22574 89
imp 253 22575
imp 22576 89
imp 22577 89
imp 237 22578
imp 22579 89
imp 22580 89
all 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
all 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 2190 22568
all 22593
all 22594
all 22595
imp 22596 2230
imp 22597 89
imp 22598 89
imp 253 22599
imp 22600 89
imp 22601 89
imp 237 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
all 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
imp 22616 2261
imp 22592 22617
imp 22549 22618
all 22619
all 22620
all 22621
all 22622
all 22623
spec 2270 896 4245
spec 22624 889 22625
spec 22548 293 22626
spec 22517 267 22627
spec 22428 260 22628
spec 22326 5 22629
spec 22315 1 22630
mp 2675 22631 4245
mp 13269 22632 4245
mp 21348 22633 4245
mp 22284 4245 4245
intro 22635
intro 22636
mp 22309 22634 22637
intro 22638
dne 22639
mp 22284 22303 22640
mp 22250 22280 22641
= 2507 17
imp 22643 89
all 22644
imp 22645 89
= 2507 69
imp 22647 89
all 22648
imp 22649 89
imp 22646 22650
spec 22300 1 22301
spec 22651 12234 22652
mp 22307 4245 4245
intro 22654
intro 22655
mp 22309 22634 22656
intro 22657
dne 22658
mp 22307 22653 22659
mp 22246 22642 22660
subst 21381 21388 2631 22242 22661
mp 21377 21384 22662
mp 21373 4245 22663
intro 22664
gen 22665
mp 21350 4245 22666
intro 22667
dne 22668
mp 21364 4245 22669
intro 22670
gen 22671
mp 21353 21354 22672
intro 22673
dne 22674
intro 22675
intro 22676
intro 22677
intro 22678
gen 22679
gen 22680
gen 22681
gen 22682
gen 22683
gen 22684
gen 22685
gen 22686
gen 22687
gen 22688
mp 3856 21285 22689
intro 22690
= 1775 1805
imp 22692 89
all 22693
imp 22694 89
= 1775 17
imp 22696 89
all 22697
+ 132 117
= 1304 22699
imp 22700 89
all 22701
imp 22702 89
* 132 8
= 22704 1805
spec 22701 8 4245
* 283 18
= 22707 1
+ 1442 1775
+ 3104 1749
= 22710 1
= 1760 133
refl 1785
law 22713
subst 22712 1775 17 4245 22714
+ 1 1749
= 22710 22716
refl 22709
law 22718
subst 22717 1442 117 4245 22719
subst 22711 1785 1805 22715 22720
* 283 25
+ 3104 1304
= 22722 22723
* 260 8
+ 3517 3519
= 22725 22726
all 22727
spec 74 132 4245
spec 22728 5 22729
spec 22724 1 22730
subst 22708 22709 1805 22721 22731
mp 22705 22706 22732
intro 22733
mp 22703 4245 22734
intro 22735
gen 22736
mp 22698 4245 22737
intro 22738
dne 22739
mp 22695 4245 22740
intro 22741
gen 22742
mp 394 4245 22743
intro 22744
dne 22745
intro 22746
intro 22747
gen 22748
gen 22749
gen 22750
mp 3725 22691 22751
intro 22752
imp 3548 89
= 1 267
imp 18159 89
imp 22756 89
imp 3436 22757
imp 22758 89
imp 22759 89
imp 3563 22760
imp 22761 89
imp 22762 89
= 3549 295
imp 22764 89
all 22765
imp 22766 89
imp 18186 89
imp 22768 89
imp 18184 22769
imp 22770 89
imp 22771 89
imp 15741 22772
imp 22773 89
imp 22774 89
imp 22775 18316
imp 18183 22776
imp 18174 22777
imp 3985 22778
imp 2675 22779
imp 2672 22780
imp 18340 89
imp 22782 89
imp 18339 22783
imp 22784 89
imp 22785 89
imp 3435 22786
imp 22787 89
imp 22788 89
imp 22789 18411
imp 18338 22790
imp 18330 22791
imp 19041 22792
imp 3423 22793
imp 3155 22794
all 22795
= 3428 896
imp 22797 89
all 22798
imp 22799 89
imp 18437 89
imp 22801 89
imp 18435 22802
imp 22803 89
imp 22804 89
imp 15846 22805
imp 22806 89
imp 22807 89
imp 22808 18530
imp 18434 22809
imp 18426 22810
imp 22800 22811
imp 10479 22812
imp 18422 22813
all 22814
all 22815
= 9098 894
imp 22817 89
all 22818
imp 22819 89
imp 18539 89
imp 22821 89
imp 15740 22822
imp 22823 89
imp 22824 89
imp 15739 22825
imp 22826 89
imp 22827 89
imp 22828 18589
imp 16138 22829
imp 15764 22830
imp 22820 22831
imp 5361 22832
imp 5365 22833
all 22834
all 22835
all 22836
imp 18611 89
imp 22838 89
imp 15782 22839
imp 22840 89
imp 22841 89
imp 15781 22842
imp 22843 89
imp 22844 89
imp 22845 18677
imp 18610 22846
imp 15772 22847
imp 5354 22848
imp 5372 22849
imp 5369 22850
all 22851
all 22852
all 22853
all 22854
imp 18692 89
imp 22856 89
imp 15844 22857
imp 22858 89
imp 22859 89
imp 15843 22860
imp 22861 89
imp 22862 89
imp 22863 18722
imp 3562 22864
imp 15835 22865
imp 5380 22866
imp 5591 22867
imp 5588 22868
all 22869
all 22870
all 22871
all 22872
all 22873
= 4662 267
imp 22875 89
all 22876
imp 22877 89
imp 18738 89
imp 22879 89
imp 15925 22880
imp 22881 89
imp 22882 89
imp 15924 22883
imp 22884 89
imp 22885 89
imp 22886 18816
imp 3562 22887
imp 15912 22888
imp 22878 22889
imp 5794 22890
imp 5791 22891
all 22892
all 22893
all 22894
all 22895
all 22896
all 22897
imp 16012 3568
imp 22899 89
imp 22900 89
imp 16011 22901
imp 22902 89
imp 22903 89
imp 22904 18857
imp 3562 22905
imp 18832 22906
imp 3548 22907
imp 6033 22908
imp 6030 22909
all 22910
all 22911
all 22912
all 22913
all 22914
all 22915
all 22916
imp 16139 3571
imp 22918 89
imp 22919 89
imp 22920 18894
imp 3562 22921
imp 3553 22922
imp 3548 22923
imp 6258 22924
imp 6255 22925
all 22926
all 22927
all 22928
all 22929
all 22930
all 22931
all 22932
all 22933
imp 16234 3571
imp 22935 89
imp 22936 89
imp 22937 19004
imp 3562 22938
imp 3553 22939
imp 3548 22940
imp 18909 22941
imp 6481 22942
all 22943
all 22944
all 22945
all 22946
all 22947
all 22948
all 22949
all 22950
all 22951
spec 3690 889 4245
spec 22952 293 22953
spec 22934 295 22954
spec 22917 260 22955
spec 22898 267 22956
spec 22874 117 22957
spec 22855 17 22958
spec 22837 283 22959
spec 22816 132 22960
spec 22796 5 22961
spec 22781 1 22962
mp 3543 22963 4245
mp 2274 22964 4245
imp 4301 89
= 8 293
imp 22967 89
all 22968
imp 22969 89
imp 22966 22970
spec 211 267 4245
spec 22971 260 22972
mp 22754 22973 4245
mp 22767 22965 22974
mp 3695 22975 4245
+ 295 1442
= 22977 1776
imp 22978 89
all 22979
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
= 1784 18176
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
imp 22984 22991
+ 17 1749
= 22993 1761
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
all 22998
imp 22999 89
imp 1856 23000
all 23001
spec 1795 5 4245
spec 23002 283 23003
spec 22992 117 23004
mp 3562 23005 4245
mp 3998 22976 23006
mp 3563 4245 4245
mp 3436 23008 4245
mp 3698 4245 4245
intro 23010
intro 23011
mp 3700 23009 23012
intro 23013
dne 23014
mp 3696 23015 4245
mp 2889 23016 4245
intro 23017
mp 3696 4245 4245
intro 23019
intro 23020
mp 18159 4245 23021
intro 23022
dne 23023
mp 3696 23018 23024
intro 23025
mp 2889 4245 4245
intro 23027
intro 23028
mp 18159 4245 23029
intro 23030
dne 23031
mp 2889 23026 23032
intro 23033
mp 22756 4245 4245
intro 23035
intro 23036
mp 22758 4245 23037
intro 23038
dne 23039
mp 22756 23034 23040
intro 23041
mp 3436 4245 4245
intro 23043
intro 23044
mp 22758 4245 23045
intro 23046
dne 23047
mp 3436 23042 23048
intro 23049
mp 22759 4245 4245
intro 23051
intro 23052
mp 22761 4245 23053
intro 23054
dne 23055
mp 22759 23050 23056
intro 23057
intro 23008
intro 23059
mp 22761 4245 23060
intro 23061
dne 23062
mp 3563 23058 23063
intro 23064
mp 22762 23065 4245
intro 23066
mp 22763 23007 23067
mp 3670 23068 4245
mp 3622 23069 4245
mp 2506 23070 4245
refl 260
law 23072
subst 22755 260 267 23071 23073
mp 3671 4245 23074
intro 23075
= 4297 295
imp 23077 89
all 23078
imp 23079 89
+ 260 1775
= 22977 23081
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
all 23086
imp 23087 89
imp 16141 18158
imp 23089 89
imp 23090 89
imp 18184 23091
imp 23092 89
imp 23093 89
imp 15741 23094
imp 23095 89
imp 23096 89
= 295 267
imp 18312 23098
imp 18229 23099
imp 18277 23100
imp 23097 23101
imp 23088 23102
imp 18170 23103
imp 23080 23104
imp 2675 23105
imp 2672 23106
= 3428 293
imp 23108 89
all 23109
imp 23110 89
= 16131 3991
imp 23112 89
all 23113
imp 23114 89
imp 23115 89
all 23116
imp 23117 89
imp 16236 18185
imp 23119 89
imp 23120 89
imp 18339 23121
imp 23122 89
imp 23123 89
imp 3435 23124
imp 23125 89
imp 23126 89
imp 18407 3433
imp 18367 23128
imp 18387 23129
imp 23127 23130
imp 23118 23131
imp 18326 23132
imp 23111 23133
imp 3423 23134
imp 3155 23135
all 23136
= 9098 889
imp 23138 89
all 23139
imp 23140 89
+ 295 391
= 18603 23142
imp 23143 89
all 23144
imp 23145 89
imp 23146 89
all 23147
imp 23148 89
imp 18435 3442
imp 23150 89
imp 23151 89
imp 15846 23152
imp 23153 89
imp 23154 89
imp 9689 10456
imp 23156 89
imp 23157 89
imp 253 23158
imp 23159 89
imp 23160 89
imp 237 23161
imp 23162 89
imp 23163 89
all 23164
imp 23165 89
imp 23166 89
all 23167
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
all 23173
imp 23174 89
imp 2745 9569
imp 23176 89
imp 23177 89
imp 18448 23178
imp 23179 89
imp 23180 89
imp 253 23181
imp 23182 89
imp 23183 89
imp 237 23184
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
imp 23189 89
all 23190
imp 23191 89
imp 23192 89
all 23193
imp 23194 89
imp 23195 89
all 23196
imp 23197 89
= 889 293
imp 18526 23199
imp 23198 23200
imp 23175 23201
imp 23155 23202
imp 23149 23203
imp 15684 23204
imp 23141 23205
imp 10479 23206
imp 18422 23207
all 23208
all 23209
= 5350 896
imp 23211 89
all 23212
imp 23213 89
+ 896 153
= 23215 3555
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
imp 15745 18436
imp 23223 89
imp 23224 89
imp 15740 23225
imp 23226 89
imp 23227 89
imp 15739 23228
imp 23229 89
imp 23230 89
imp 16875 9717
imp 23232 89
imp 23233 89
imp 253 23234
imp 23235 89
imp 23236 89
imp 237 23237
imp 23238 89
imp 23239 89
all 23240
imp 23241 89
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
all 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
= 896 889
imp 18585 23252
imp 23251 23253
imp 5337 23254
imp 23231 23255
imp 23222 23256
imp 16647 23257
imp 23214 23258
imp 5361 23259
imp 5365 23260
all 23261
all 23262
all 23263
= 4658 894
imp 23265 89
all 23266
imp 23267 89
+ 894 153
= 23269 3555
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 15786 15742
imp 23277 89
imp 23278 89
imp 15782 23279
imp 23280 89
imp 23281 89
imp 15781 23282
imp 23283 89
imp 23284 89
imp 5410 5249
imp 23286 89
imp 23287 89
imp 5397 23288
imp 23289 89
imp 23290 89
imp 253 23291
imp 23292 89
imp 23293 89
imp 237 23294
imp 23295 89
imp 23296 89
all 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
all 23306
imp 23307 89
imp 16904 17621
imp 23309 89
imp 23310 89
imp 253 23311
imp 23312 89
imp 23313 89
imp 237 23314
imp 23315 89
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
all 23320
imp 23321 89
imp 23322 89
all 23323
imp 23324 89
imp 23325 89
all 23326
imp 23327 89
= 894 896
imp 18673 23329
imp 23328 23330
imp 23308 23331
imp 23285 23332
imp 23276 23333
imp 18602 23334
imp 23268 23335
imp 5372 23336
imp 5369 23337
all 23338
all 23339
all 23340
all 23341
= 4662 1206
imp 23343 89
all 23344
imp 23345 89
imp 15850 15783
imp 23347 89
imp 23348 89
imp 15844 23349
imp 23350 89
imp 23351 89
imp 15843 23352
imp 23353 89
imp 23354 89
imp 5636 18772
imp 23356 89
imp 23357 89
imp 253 23358
imp 23359 89
imp 23360 89
imp 237 23361
imp 23362 89
imp 23363 89
all 23364
imp 23365 89
imp 23366 89
all 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 16962 15023
imp 23376 89
imp 23377 89
imp 253 23378
imp 23379 89
imp 23380 89
imp 237 23381
imp 23382 89
imp 23383 89
all 23384
imp 23385 89
imp 23386 89
all 23387
imp 23388 89
imp 23389 89
all 23390
imp 23391 89
imp 23392 89
all 23393
imp 23394 89
= 1206 894
imp 5772 23396
imp 23395 23397
imp 23375 23398
imp 23355 23399
imp 3562 23400
imp 18691 23401
imp 23346 23402
imp 5591 23403
imp 5588 23404
all 23405
all 23406
all 23407
all 23408
all 23409
= 5799 267
imp 23411 89
all 23412
imp 23413 89
imp 15928 3565
imp 23415 89
imp 23416 89
imp 15925 23417
imp 23418 89
imp 23419 89
imp 15924 23420
imp 23421 89
imp 23422 89
= 2324 5720
imp 23424 89
all 23425
imp 23426 89
+ 5725 889
= 132 23428
imp 23429 89
all 23430
imp 23431 89
imp 23432 89
imp 23427 23433
imp 23434 89
imp 23435 13852
imp 23436 89
imp 23437 89
imp 5859 23438
imp 23439 89
imp 23440 89
imp 253 23441
imp 23442 89
imp 23443 89
imp 237 23444
imp 23445 89
imp 23446 89
all 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
imp 23455 89
all 23456
imp 23457 89
= 1204 260
imp 6010 23459
imp 18812 23460
imp 23458 23461
imp 23423 23462
imp 3562 23463
imp 15912 23464
imp 23414 23465
imp 5794 23466
imp 5791 23467
all 23468
all 23469
all 23470
all 23471
all 23472
all 23473
spec 22917 267 22955
spec 23474 260 23475
spec 23410 283 23476
spec 23342 132 23477
spec 23264 117 23478
spec 23210 17 23479
spec 23137 5 23480
spec 23107 1 23481
mp 3543 23482 4245
mp 2274 23483 4245
mp 3548 23484 4245
mp 3553 23485 4245
mp 3562 23486 4245
mp 3566 4245 4245
intro 23488
intro 23489
mp 3700 23009 23490
intro 23491
dne 23492
mp 3564 23493 4245
mp 3135 23494 4245
intro 23495
mp 3135 4245 4245
intro 23497
intro 23498
mp 3566 4245 23499
intro 23500
dne 23501
mp 3135 23496 23502
intro 23503
mp 3564 4245 4245
intro 23505
intro 23506
mp 3566 4245 23507
intro 23508
dne 23509
mp 3564 23504 23510
intro 23511
mp 3567 4245 4245
intro 23513
intro 23514
mp 3569 4245 23515
intro 23516
dne 23517
mp 3567 23512 23518
intro 23519
mp 3569 4245 23045
intro 23521
dne 23522
mp 3436 23520 23523
intro 23524
mp 3570 4245 4245
intro 23526
intro 23527
mp 3572 4245 23528
intro 23529
dne 23530
mp 3570 23525 23531
intro 23532
mp 3572 4245 23060
intro 23534
dne 23535
mp 3563 23533 23536
intro 23537
mp 3573 23538 4245
intro 23539
mp 3574 23487 23540
mp 3622 23541 4245
mp 3670 23542 4245
mp 2506 23543 4245
mp 3671 4245 23544
intro 23545
mp 22754 23076 23546
intro 23547
dne 23548
intro 23549
intro 23550
intro 23551
intro 23552
intro 23553
intro 23554
intro 23555
intro 23556
intro 23557
gen 23558
gen 23559
gen 23560
gen 23561
gen 23562
gen 23563
gen 23564
gen 23565
gen 23566
gen 23567
gen 23568
mp 3720 22753 23569
intro 23570
imp 3671 89
= 260 295
imp 23573 89
= 1 260
imp 1098 23575
= 1101 267
imp 23577 89
all 23578
imp 23579 89
imp 23580 89
imp 574 23581
imp 23582 89
imp 641 23583
imp 23584 89
imp 23576 23585
imp 23586 89
imp 23587 89
all 23588
imp 1118 22755
= 1121 295
imp 23591 89
all 23592
imp 23593 89
imp 23594 89
imp 530 23595
imp 23596 89
imp 378 23597
imp 23598 89
imp 23590 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
spec 1136 283 4245
spec 23604 5 23605
imp 3399 89
all 23607
imp 1118 23575
= 1121 267
imp 23610 89
all 23611
imp 23612 89
imp 23613 89
imp 530 23614
imp 23615 89
imp 378 23616
imp 23617 89
imp 23609 23618
imp 23619 89
imp 23620 89
all 23621
imp 23622 89
spec 1136 132 4245
spec 23623 17 23624
imp 1665 1517
spec 194 5 4245
spec 23626 1 23627
imp 3206 9717
imp 23629 89
imp 23630 89
imp 253 23631
imp 23632 89
imp 23633 89
imp 237 23634
imp 23635 89
imp 23636 89
all 23637
imp 23638 89
imp 23639 89
all 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23645 89
all 23646
imp 23647 89
= 295 889
imp 23649 89
= 238 896
imp 23651 89
all 23652
imp 23653 89
= 293 896
imp 23655 89
= 1465 5300
imp 23657 89
all 23658
imp 23659 89
+ 5305 295
= 17 23661
imp 23662 89
all 23663
imp 23664 89
imp 23665 89
imp 23660 23666
imp 23667 89
imp 23668 89
imp 19731 23669
imp 23670 89
imp 23671 89
imp 10483 23672
imp 23673 89
imp 23674 89
imp 253 23675
imp 23676 89
imp 23677 89
imp 237 23678
imp 23679 89
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
all 23687
imp 23688 89
imp 23689 89
all 23690
imp 23691 89
= 17 295
imp 3136 23693
+ 1304 117
= 23695 293
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
imp 1905 23700
imp 23701 89
imp 3491 23702
imp 23703 89
imp 23694 23704
imp 23705 89
imp 3136 23575
= 3505 267
imp 23708 89
all 23709
imp 23710 89
imp 23711 89
imp 1915 23712
imp 23713 89
imp 3491 23714
imp 23715 89
imp 23707 23716
imp 23717 89
imp 23718 1665
imp 23706 23719
imp 23692 23720
imp 18468 23721
imp 23175 23722
imp 23155 23723
imp 23656 23724
imp 15684 23725
imp 3159 23726
imp 5358 23727
imp 10479 23728
imp 18422 23729
= 3207 896
imp 23731 89
all 23732
imp 23733 89
= 889 894
imp 23735 89
= 5 293
imp 15845 23737
= 238 260
imp 23739 89
all 23740
imp 23741 89
+ 3519 17
= 23743 889
imp 23744 89
all 23745
imp 23746 89
imp 23747 89
imp 816 23748
imp 23749 89
imp 23742 23750
imp 23751 89
imp 23738 23752
imp 23753 89
imp 15845 22755
= 7 260
imp 23756 89
all 23757
imp 23758 89
+ 3519 5
= 23760 295
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
imp 23759 23765
imp 23766 89
imp 23742 23767
imp 23768 89
imp 23755 23769
imp 23770 89
imp 23771 191
imp 23754 23772
imp 5272 23773
imp 16895 23774
imp 5337 23775
imp 23231 23776
imp 23736 23777
imp 16647 23778
imp 23734 23779
imp 5376 23780
imp 5361 23781
imp 5365 23782
all 23783
= 5298 894
imp 23785 89
all 23786
imp 23787 89
= 896 1206
imp 23789 89
= 3207 5300
imp 23791 89
all 23792
imp 23793 89
+ 5305 894
= 17 23795
imp 23796 89
all 23797
imp 23798 89
imp 23799 89
imp 23794 23800
imp 23801 89
imp 23802 89
imp 14896 23803
imp 23804 89
imp 23805 89
imp 16904 23806
imp 23807 89
imp 23808 89
imp 253 23809
imp 23810 89
imp 23811 89
imp 237 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
imp 23820 89
all 23821
imp 23822 89
imp 23823 89
all 23824
imp 23825 89
imp 5532 15123
imp 23827 89
imp 23828 89
imp 5516 23829
imp 23830 89
imp 23831 89
imp 253 23832
imp 23833 89
imp 23834 89
imp 237 23835
imp 23836 89
imp 23837 89
all 23838
imp 23839 89
imp 23840 89
all 23841
imp 23842 89
imp 23843 89
all 23844
imp 23845 89
imp 23846 89
all 23847
imp 23848 89
= 5 889
imp 2889 23850
= 174 267
imp 23852 89
all 23853
imp 23854 89
+ 2634 17
= 23856 896
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 23855 23861
imp 23862 89
imp 2895 23863
imp 23864 89
imp 23851 23865
imp 23866 89
= 1 295
imp 2889 23868
= 2900 293
imp 23870 89
all 23871
imp 23872 89
imp 23873 89
imp 2899 23874
imp 23875 89
imp 2895 23876
imp 23877 89
imp 23869 23878
imp 23879 89
imp 23880 191
imp 23867 23881
imp 23849 23882
imp 23826 23883
imp 5446 23884
imp 23285 23885
imp 23790 23886
imp 18602 23887
imp 23788 23888
imp 5595 23889
imp 5372 23890
imp 5369 23891
all 23892
all 23893
= 5281 1206
imp 23895 89
all 23896
imp 23897 89
= 894 1204
imp 23899 89
= 5281 5220
imp 23901 89
all 23902
imp 23903 89
+ 5225 1204
= 132 23905
imp 23906 89
all 23907
imp 23908 89
imp 23909 89
imp 23904 23910
imp 23911 89
= 5298 5235
imp 23913 89
all 23914
imp 23915 89
+ 5240 1206
= 17 23917
imp 23918 89
all 23919
imp 23920 89
imp 23921 89
imp 23916 23922
imp 23923 89
imp 23924 89
imp 23912 23925
imp 23926 89
imp 23927 89
imp 16962 23928
imp 23929 89
imp 23930 89
imp 253 23931
imp 23932 89
imp 23933 89
imp 237 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 23939 89
all 23940
imp 23941 89
imp 23942 89
all 23943
imp 23944 89
imp 23945 89
all 23946
imp 23947 89
imp 5717 15230
imp 23949 89
imp 23950 89
imp 253 23951
imp 23952 89
imp 23953 89
imp 237 23954
imp 23955 89
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
all 23960
imp 23961 89
imp 23962 89
all 23963
imp 23964 89
imp 23965 89
all 23966
imp 23967 89
= 5 896
imp 3367 23969
= 3374 894
imp 23971 89
all 23972
imp 23973 89
imp 23974 89
imp 3373 23975
imp 23976 89
imp 511 23977
imp 23978 89
imp 23970 23979
imp 23980 89
= 1 293
imp 3367 23982
= 3388 889
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
imp 1874 23988
imp 23989 89
imp 511 23990
imp 23991 89
imp 23983 23992
imp 23993 89
imp 23994 191
imp 23981 23995
imp 23968 23996
imp 23948 23997
imp 5685 23998
imp 23355 23999
imp 23900 24000
imp 18691 24001
imp 23898 24002
imp 5798 24003
imp 5591 24004
imp 5588 24005
all 24006
all 24007
all 24008
= 5398 1204
imp 24010 89
all 24011
imp 24012 89
= 1206 1533
imp 24014 89
imp 15928 15847
imp 24016 89
imp 24017 89
imp 15925 24018
imp 24019 89
imp 24020 89
imp 15924 24021
imp 24022 89
imp 24023 89
= 5398 5519
imp 24025 89
all 24026
imp 24027 89
+ 5524 1533
= 132 24029
imp 24030 89
all 24031
imp 24032 89
imp 24033 89
imp 24028 24034
imp 24035 89
imp 24036 18769
imp 24037 89
imp 24038 89
imp 17091 24039
imp 24040 89
imp 24041 89
imp 253 24042
imp 24043 89
imp 24044 89
imp 237 24045
imp 24046 89
imp 24047 89
all 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
all 24057
imp 24058 89
imp 5955 16089
imp 24060 89
imp 24061 89
imp 253 24062
imp 24063 89
imp 24064 89
imp 237 24065
imp 24066 89
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
all 24071
imp 24072 89
imp 24073 89
all 24074
imp 24075 89
imp 24076 89
all 24077
imp 24078 89
= 5 894
imp 3367 24080
= 3374 1206
imp 24082 89
all 24083
imp 24084 89
imp 24085 89
imp 3373 24086
imp 24087 89
imp 511 24088
imp 24089 89
imp 24081 24090
imp 24091 89
= 1 889
imp 3367 24093
= 3388 896
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
imp 1874 24099
imp 24100 89
imp 511 24101
imp 24102 89
imp 24094 24103
imp 24104 89
imp 24105 191
imp 24092 24106
imp 24079 24107
imp 24059 24108
imp 5908 24109
imp 24024 24110
imp 24015 24111
imp 18737 24112
imp 24013 24113
imp 6037 24114
imp 5794 24115
imp 5791 24116
all 24117
all 24118
all 24119
all 24120
= 5637 1533
imp 24122 89
all 24123
imp 24124 89
= 5799 12826
imp 24126 89
all 24127
imp 24128 89
= 1204 2032
imp 24130 89
imp 16015 15926
imp 24132 89
imp 24133 89
imp 16012 24134
imp 24135 89
imp 24136 89
imp 16011 24137
imp 24138 89
imp 24139 89
imp 17218 23438
imp 24141 89
imp 24142 89
imp 253 24143
imp 24144 89
imp 24145 89
imp 237 24146
imp 24147 89
imp 24148 89
all 24149
imp 24150 89
imp 24151 89
all 24152
imp 24153 89
imp 24154 89
all 24155
imp 24156 89
imp 24157 89
all 24158
imp 24159 89
= 5 1206
imp 3367 24161
= 3374 1204
imp 24163 89
all 24164
imp 24165 89
imp 24166 89
imp 3373 24167
imp 24168 89
imp 511 24169
imp 24170 89
imp 24162 24171
imp 24172 89
imp 24173 3400
imp 8367 24174
imp 24160 24175
imp 6147 24176
imp 24140 24177
imp 24131 24178
imp 24129 24179
imp 24125 24180
imp 6262 24181
imp 6033 24182
imp 6030 24183
all 24184
all 24185
all 24186
all 24187
all 24188
= 5860 2032
imp 24190 89
all 24191
imp 24192 89
= 6038 13270
imp 24194 89
all 24195
imp 24196 89
= 1533 2030
imp 24198 89
imp 16145 16013
imp 24200 89
imp 24201 89
imp 16140 24202
imp 24203 89
imp 24204 89
imp 16139 24205
imp 24206 89
imp 24207 89
= 2729 6197
imp 24209 89
all 24210
imp 24211 89
+ 6202 896
= 17 24213
imp 24214 89
all 24215
imp 24216 89
imp 24217 89
imp 24212 24218
imp 24219 89
imp 24220 89
imp 6336 24221
imp 24222 89
imp 24223 89
imp 6323 24224
imp 24225 89
imp 24226 89
imp 253 24227
imp 24228 89
imp 24229 89
imp 237 24230
imp 24231 89
imp 24232 89
all 24233
imp 24234 89
imp 24235 89
all 24236
imp 24237 89
imp 24238 89
all 24239
imp 24240 89
imp 24241 89
all 24242
imp 24243 89
imp 17318 14036
imp 24245 89
imp 24246 89
imp 253 24247
imp 24248 89
imp 24249 89
imp 237 24250
imp 24251 89
imp 24252 89
all 24253
imp 24254 89
imp 24255 89
all 24256
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
imp 24261 89
all 24262
imp 24263 89
= 5 1204
imp 3367 24265
= 3374 1533
imp 24267 89
all 24268
imp 24269 89
imp 24270 89
imp 3373 24271
imp 24272 89
imp 511 24273
imp 24274 89
imp 24266 24275
imp 24276 89
imp 24277 3400
imp 8513 24278
imp 24264 24279
imp 24244 24280
imp 24208 24281
imp 24199 24282
imp 24197 24283
imp 24193 24284
imp 6488 24285
imp 6258 24286
imp 6255 24287
all 24288
all 24289
all 24290
all 24291
all 24292
all 24293
= 6099 2030
imp 24295 89
all 24296
imp 24297 89
= 6263 13404
imp 24299 89
all 24300
imp 24301 89
= 2032 2281
imp 24303 89
imp 16239 16142
imp 24305 89
imp 24306 89
imp 16235 24307
imp 24308 89
imp 24309 89
imp 16234 24310
imp 24311 89
imp 24312 89
= 3207 6407
imp 24314 89
all 24315
imp 24316 89
+ 6412 894
= 132 24318
imp 24319 89
all 24320
imp 24321 89
imp 24322 89
imp 24317 24323
imp 24324 89
= 2729 6422
imp 24326 89
all 24327
imp 24328 89
+ 6427 896
= 17 24330
imp 24331 89
all 24332
imp 24333 89
imp 24334 89
imp 24329 24335
imp 24336 89
imp 24337 89
imp 24325 24338
imp 24339 89
imp 24340 89
imp 6541 24341
imp 24342 89
imp 24343 89
imp 253 24344
imp 24345 89
imp 24346 89
imp 237 24347
imp 24348 89
imp 24349 89
all 24350
imp 24351 89
imp 24352 89
all 24353
imp 24354 89
imp 24355 89
all 24356
imp 24357 89
imp 24358 89
all 24359
imp 24360 89
imp 17411 11321
imp 24362 89
imp 24363 89
imp 253 24364
imp 24365 89
imp 24366 89
imp 237 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
imp 24372 89
all 24373
imp 24374 89
imp 24375 89
all 24376
imp 24377 89
imp 24378 89
all 24379
imp 24380 89
= 1465 6624
imp 24382 89
all 24383
imp 24384 89
+ 6629 295
= 132 24386
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
imp 24385 24391
imp 24392 89
= 1478 6639
imp 24394 89
all 24395
imp 24396 89
+ 6644 267
= 17 24398
imp 24399 89
all 24400
imp 24401 89
imp 24402 89
imp 24397 24403
imp 24404 89
imp 24405 89
imp 24393 24406
imp 24407 89
imp 24408 89
imp 6621 24409
imp 24410 89
imp 24411 89
imp 253 24412
imp 24413 89
imp 24414 89
imp 237 24415
imp 24416 89
imp 24417 89
all 24418
imp 24419 89
imp 24420 89
all 24421
imp 24422 89
imp 24423 89
all 24424
imp 24425 89
imp 24426 89
all 24427
imp 24428 89
imp 24429 3401
imp 24381 24430
imp 24361 24431
imp 24313 24432
imp 24304 24433
imp 24302 24434
imp 24298 24435
imp 6706 24436
imp 6484 24437
imp 6481 24438
all 24439
all 24440
all 24441
all 24442
all 24443
all 24444
all 24445
= 6324 2281
imp 24447 89
all 24448
imp 24449 89
= 6489 2195
imp 24451 89
all 24452
imp 24453 89
= 2030 295
imp 24455 89
= 2281 0
imp 24457 16237
imp 24458 89
imp 24459 89
imp 3436 24460
imp 24461 89
imp 24462 89
imp 16314 24463
imp 24464 89
imp 24465 89
= 3207 6624
imp 24467 89
all 24468
imp 24469 89
+ 6629 894
= 132 24471
imp 24472 89
all 24473
imp 24474 89
imp 24475 89
imp 24470 24476
imp 24477 89
= 2729 6639
imp 24479 89
all 24480
imp 24481 89
+ 6644 896
= 17 24483
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
imp 24482 24488
imp 24489 89
imp 24490 89
imp 24478 24491
imp 24492 89
imp 24493 89
imp 6759 24494
imp 24495 89
imp 24496 89
imp 253 24497
imp 24498 89
imp 24499 89
imp 237 24500
imp 24501 89
imp 24502 89
all 24503
imp 24504 89
imp 24505 89
all 24506
imp 24507 89
imp 24508 89
all 24509
imp 24510 89
imp 24511 89
all 24512
imp 24513 89
imp 17518 6569
imp 24515 89
imp 24516 89
imp 253 24517
imp 24518 89
imp 24519 89
imp 237 24520
imp 24521 89
imp 24522 89
all 24523
imp 24524 89
imp 24525 89
all 24526
imp 24527 89
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
all 24532
imp 24533 89
imp 2447 6755
all 24535
all 24536
all 24537
imp 24538 3346
imp 24539 89
imp 24540 89
imp 253 24541
imp 24542 89
imp 24543 89
imp 237 24544
imp 24545 89
imp 24546 89
all 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
imp 24558 3401
imp 24534 24559
imp 24514 24560
imp 24466 24561
imp 24456 24562
imp 24454 24563
imp 24450 24564
imp 3427 24565
imp 6702 24566
imp 6699 24567
all 24568
all 24569
all 24570
all 24571
all 24572
all 24573
all 24574
all 24575
+ 5956 1
= 24577 889
imp 24578 89
all 24579
imp 24580 89
= 2686 0
imp 24582 3439
imp 24583 89
imp 24584 89
imp 3436 24585
imp 24586 89
imp 24587 89
imp 16399 24588
imp 24589 89
imp 24590 89
imp 6835 6969
all 24592
all 24593
all 24594
= 3207 6842
imp 24596 89
all 24597
imp 24598 89
+ 6847 894
= 132 24600
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
imp 24599 24605
imp 24606 89
= 2729 6857
imp 24608 89
all 24609
imp 24610 89
+ 6862 896
= 17 24612
imp 24613 89
all 24614
imp 24615 89
imp 24616 89
imp 24611 24617
imp 24618 89
imp 24619 89
imp 24607 24620
imp 24621 89
imp 24622 89
imp 24595 24623
imp 24624 89
imp 24625 89
imp 253 24626
imp 24627 89
imp 24628 89
imp 237 24629
imp 24630 89
imp 24631 89
all 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
imp 24640 89
all 24641
imp 24642 89
imp 2685 6969
all 24644
all 24645
all 24646
imp 24647 3294
imp 24648 89
imp 24649 89
imp 253 24650
imp 24651 89
imp 24652 89
imp 237 24653
imp 24654 89
imp 24655 89
all 24656
imp 24657 89
imp 24658 89
all 24659
imp 24660 89
imp 24661 89
all 24662
imp 24663 89
imp 24664 89
all 24665
imp 24666 89
imp 21053 3346
imp 24668 89
imp 24669 89
imp 253 24670
imp 24671 89
imp 24672 89
imp 237 24673
imp 24674 89
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
imp 24681 89
all 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
imp 24687 3401
imp 24667 24688
imp 24643 24689
imp 24591 24690
imp 3434 24691
imp 3432 24692
imp 24581 24693
imp 3427 24694
imp 6921 24695
imp 6918 24696
all 24697
all 24698
all 24699
all 24700
all 24701
all 24702
all 24703
all 24704
all 24705
imp 16419 3445
imp 24707 89
imp 24708 89
imp 3163 7144
all 24710
all 24711
all 24712
imp 24713 3242
imp 24714 89
imp 24715 89
imp 253 24716
imp 24717 89
imp 24718 89
imp 237 24719
imp 24720 89
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
imp 24727 89
all 24728
imp 24729 89
imp 24730 89
all 24731
imp 24732 89
imp 2685 7144
all 24734
all 24735
all 24736
imp 24737 3294
imp 24738 89
imp 24739 89
imp 253 24740
imp 24741 89
imp 24742 89
imp 237 24743
imp 24744 89
imp 24745 89
all 24746
imp 24747 89
imp 24748 89
all 24749
imp 24750 89
imp 24751 89
all 24752
imp 24753 89
imp 24754 89
all 24755
imp 24756 89
imp 17759 3401
imp 24757 24758
imp 24733 24759
imp 24709 24760
imp 3434 24761
imp 3432 24762
imp 3159 24763
imp 3427 24764
imp 7105 24765
imp 7102 24766
all 24767
all 24768
all 24769
all 24770
all 24771
all 24772
all 24773
all 24774
all 24775
all 24776
= 7238 3422
imp 16438 3445
imp 24779 89
imp 24780 89
+ 7241 3166
s 24782
+ 24783 1
= 24784 302
imp 24785 89
all 24786
imp 24787 89
+ 307 24782
= 267 24789
imp 24790 89
all 24791
imp 24792 89
imp 24793 89
imp 24788 24794
imp 24795 89
imp 24796 7273
imp 24797 89
imp 292 24798
imp 276 24799
imp 3163 24800
all 24801
all 24802
all 24803
imp 24804 3242
imp 24805 89
imp 24806 89
imp 253 24807
imp 24808 89
imp 24809 89
imp 237 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
imp 24815 89
all 24816
imp 24817 89
imp 24818 89
all 24819
imp 24820 89
imp 24821 89
all 24822
imp 24823 89
imp 2685 24800
all 24825
all 24826
all 24827
imp 24828 3294
imp 24829 89
imp 24830 89
imp 253 24831
imp 24832 89
imp 24833 89
imp 237 24834
imp 24835 89
imp 24836 89
all 24837
imp 24838 89
imp 24839 89
all 24840
imp 24841 89
imp 24842 89
all 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
imp 2447 24800
all 24849
all 24850
all 24851
imp 24852 3346
imp 24853 89
imp 24854 89
imp 253 24855
imp 24856 89
imp 24857 89
imp 237 24858
imp 24859 89
imp 24860 89
all 24861
imp 24862 89
imp 24863 89
all 24864
imp 24865 89
imp 24866 89
all 24867
imp 24868 89
imp 24869 89
all 24870
imp 24871 89
imp 24872 3401
imp 24848 24873
imp 24824 24874
imp 24781 24875
imp 3434 24876
imp 3432 24877
imp 3159 24878
imp 3427 24879
imp 24778 24880
imp 7237 24881
all 24882
all 24883
all 24884
all 24885
all 24886
all 24887
all 24888
all 24889
all 24890
all 24891
all 24892
spec 3467 894 4245
spec 24893 896 24894
spec 24777 293 24895
spec 24706 295 24896
spec 24576 889 24897
spec 24446 267 24898
spec 24294 260 24899
spec 24189 283 24900
spec 24121 132 24901
spec 24009 117 24902
spec 23894 17 24903
spec 23784 5 24904
spec 23730 1 24905
mp 3155 24906 4245
mp 3423 24907 4245
= 0 889
imp 24909 89
= 2 896
imp 24911 89
all 24912
imp 24913 89
= 0 1
imp 24915 89
imp 24916 382
imp 102 24917
spec 215 0 4245
spec 24918 889 24919
spec 102 889 4245
mp 24914 24920 24921
subst 196 0 889 4245 14697
mp 3437 4245 24923
intro 24924
mp 24910 24922 24925
mp 23654 24908 24926
= 889 1
imp 24928 89
= 2729 5
imp 24930 89
all 24931
imp 24932 89
imp 24929 24933
imp 15689 24934
spec 215 293 4245
spec 24935 295 24936
mp 23111 24937 4245
mp 3434 24938 4245
mp 2679 24927 24939
mp 18326 24940 4245
mp 23650 24941 4245
mp 23127 24942 4245
mp 18387 24943 4245
mp 18367 24944 4245
mp 23648 24945 4245
mp 3385 24946 4245
mp 3399 24947 4245
mp 191 23628 24948
+ 293 1749
+ 267 1304
= 24950 24951
imp 24952 89
all 24953
imp 24954 89
imp 24955 89
all 24956
imp 24957 89
imp 24958 109
imp 109 24958
imp 24960 89
imp 24959 24961
+ 889 3517
+ 295 3519
= 24963 24964
imp 24965 89
all 24966
imp 24967 89
imp 24968 89
all 24969
imp 24970 89
imp 24971 1516
imp 1516 24971
imp 24973 89
imp 24972 24974
imp 24975 89
imp 23718 24976
imp 23706 24977
+ 896 2632
= 24979 7427
imp 24980 89
all 24981
imp 24982 89
imp 24983 89
all 24984
imp 24985 89
imp 24986 109
imp 109 24986
imp 24988 89
imp 24987 24989
imp 24990 89
imp 23771 24991
imp 23754 24992
all 24993
imp 2889 1119
= 2900 117
imp 24996 89
all 24997
imp 24998 89
imp 24999 89
imp 2899 25000
imp 25001 89
imp 2895 25002
imp 25003 89
imp 24995 25004
imp 25005 89
+ 894 296
= 25007 7688
imp 25008 89
all 25009
imp 25010 89
imp 25011 89
all 25012
imp 25013 89
imp 25014 109
imp 109 25014
imp 25016 89
imp 25015 25017
imp 25018 89
imp 25006 25019
imp 23867 25020
all 25021
all 25022
imp 3564 3486
= 174 295
imp 25025 89
all 25026
imp 25027 89
+ 4178 17
= 25029 132
imp 25030 89
all 25031
imp 25032 89
imp 25033 89
imp 25028 25034
imp 25035 89
imp 3981 25036
imp 25037 89
imp 25024 25038
imp 25039 89
imp 3564 1119
= 7 295
imp 25042 89
all 25043
imp 25044 89
+ 4178 5
= 25046 117
imp 25047 89
all 25048
imp 25049 89
imp 25050 89
imp 25045 25051
imp 25052 89
imp 3981 25053
imp 25054 89
imp 25041 25055
imp 25056 89
+ 132 2507
= 7462 25058
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
all 25063
imp 25064 89
imp 25065 109
imp 109 25065
imp 25067 89
imp 25066 25068
imp 25069 89
imp 25057 25070
imp 25040 25071
all 25072
all 25073
all 25074
spec 3538 117 4245
spec 25075 267 25076
spec 25023 283 25077
spec 24994 5 25078
spec 24978 1 25079
mp 3385 25080 4245
mp 3399 25081 4245
mp 24959 4245 4245
intro 25083
intro 25084
mp 24962 25082 25085
intro 25086
dne 25087
mp 24958 25088 4245
mp 109 24949 25089
intro 25090
dne 25091
mp 3433 4245 25092
intro 25093
gen 25094
mp 23608 23625 25095
intro 25096
dne 25097
mp 23098 4245 25098
intro 25099
gen 25100
mp 23589 23606 25101
intro 25102
dne 25103
mp 3671 4245 25104
intro 25105
= 0 283
imp 382 24916
spec 194 0 4245
spec 25108 283 25109
imp 18241 2483
imp 25111 89
imp 25112 89
imp 2788 25113
imp 25114 89
imp 25115 89
imp 253 25116
imp 25117 89
imp 25118 89
imp 237 25119
imp 25120 89
imp 25121 89
all 25122
imp 25123 89
imp 25124 89
all 25125
imp 25126 89
imp 25127 89
all 25128
imp 25129 89
imp 25130 89
all 25131
imp 25132 89
imp 25133 2895
imp 9640 378
all 25135
imp 10184 378
all 25137
all 25138
imp 10235 378
all 25140
all 25141
all 25142
imp 2672 25143
spec 1435 889 4245
spec 25144 293 25145
mp 3543 25146 4245
spec 25139 267 25147
spec 25136 283 25148
spec 25134 132 25149
mp 3622 25150 4245
mp 23742 25110 25151
= 939 17
imp 25153 89
all 25154
imp 25155 89
= 3554 1737
imp 25157 89
all 25158
imp 25159 89
imp 25160 89
all 25161
imp 25162 89
= 1478 117
imp 25164 89
all 25165
imp 25166 89
= 260 1
imp 574 25168
imp 25167 25169
imp 22984 25170
imp 1874 109
imp 3373 25172
imp 1856 25173
all 25174
spec 1846 5 4245
spec 25175 283 25176
spec 25171 0 25177
+ 117 153
= 25179 1737
imp 25180 89
all 25181
imp 25182 89
imp 25183 89
all 25184
imp 25185 89
+ 117 391
= 3554 25187
imp 25188 89
all 25189
imp 25190 89
imp 25191 89
all 25192
imp 25193 89
+ 132 1775
= 22977 25195
imp 25196 89
all 25197
imp 25198 89
imp 25199 89
all 25200
imp 25201 89
+ 132 1442
= 25203 1776
imp 25204 89
all 25205
imp 25206 89
imp 25207 89
all 25208
imp 25209 89
imp 25210 22984
imp 25202 25211
= 24950 1761
imp 25213 89
all 25214
imp 25215 89
imp 25216 89
all 25217
imp 25218 89
= 24950 1849
imp 25220 89
all 25221
imp 25222 89
imp 25223 89
all 25224
imp 25225 89
imp 1856 25226
imp 25219 25227
all 25228
+ 132 3517
+ 117 3519
= 25230 25231
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
+ 117 3517
+ 17 3519
= 25239 25240
imp 25241 89
all 25242
imp 25243 89
imp 25244 89
all 25245
imp 25246 89
= 25230 25240
imp 25248 89
all 25249
imp 25250 89
imp 25251 89
all 25252
imp 25253 89
imp 25247 25254
imp 25238 25255
all 25256
all 25257
spec 1868 5 4245
spec 25258 283 25259
spec 25229 5 25260
spec 25212 0 25261
imp 2451 3346
imp 25263 89
imp 25264 89
imp 253 25265
imp 25266 89
imp 25267 89
imp 237 25268
imp 25269 89
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
all 25277
imp 25278 89
imp 25279 89
all 25280
imp 25281 89
= 1465 2747
imp 25283 89
all 25284
imp 25285 89
+ 2752 295
= 17 25287
imp 25288 89
all 25289
imp 25290 89
imp 25291 89
imp 25286 25292
imp 25293 89
imp 25294 89
imp 9556 25295
imp 25296 89
imp 25297 89
imp 2728 25298
imp 25299 89
imp 25300 89
imp 253 25301
imp 25302 89
imp 25303 89
imp 237 25304
imp 25305 89
imp 25306 89
all 25307
imp 25308 89
imp 25309 89
all 25310
imp 25311 89
imp 25312 89
all 25313
imp 25314 89
imp 25315 89
all 25316
imp 25317 89
= 132 17
= 117 1
imp 25320 89
imp 25319 25321
imp 25322 89
imp 18312 25323
imp 25318 25324
imp 3206 16354
imp 25326 89
imp 25327 89
imp 253 25328
imp 25329 89
imp 25330 89
imp 237 25331
imp 25332 89
imp 25333 89
all 25334
imp 25335 89
imp 25336 89
all 25337
imp 25338 89
imp 25339 89
all 25340
imp 25341 89
imp 25342 89
all 25343
imp 25344 89
= 283 5
= 132 1
imp 25347 89
imp 25346 25348
imp 25349 89
imp 18407 25350
imp 25345 25351
all 25352
imp 20669 14909
imp 25354 89
imp 25355 89
imp 10483 25356
imp 25357 89
imp 25358 89
imp 253 25359
imp 25360 89
imp 25361 89
imp 237 25362
imp 25363 89
imp 25364 89
all 25365
imp 25366 89
imp 25367 89
all 25368
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 25373 89
all 25374
imp 25375 89
= 260 5
imp 25377 1517
imp 25378 89
imp 18526 25379
imp 25376 25380
all 25381
all 25382
imp 5217 15023
imp 25384 89
imp 25385 89
imp 253 25386
imp 25387 89
imp 25388 89
imp 237 25389
imp 25390 89
imp 25391 89
all 25392
imp 25393 89
imp 25394 89
all 25395
imp 25396 89
imp 25397 89
all 25398
imp 25399 89
imp 25400 89
all 25401
imp 25402 89
imp 18585 1519
imp 25403 25404
all 25405
all 25406
all 25407
imp 15797 1282
imp 25409 89
imp 25410 89
imp 253 25411
imp 25412 89
imp 25413 89
imp 237 25414
imp 25415 89
imp 25416 89
all 25417
imp 25418 89
imp 25419 89
all 25420
imp 25421 89
imp 25422 89
all 25423
imp 25424 89
imp 25425 89
all 25426
imp 25427 89
imp 25428 1519
imp 15817 25429
all 25430
all 25431
all 25432
all 25433
+ 4477 1207
s 25435
+ 25436 1
= 25437 302
imp 25438 89
all 25439
imp 25440 89
+ 307 25435
= 267 25442
imp 25443 89
all 25444
imp 25445 89
imp 25446 89
imp 25441 25447
imp 25448 89
imp 25449 4509
imp 25450 89
imp 292 25451
imp 276 25452
imp 1203 25453
all 25454
all 25455
all 25456
imp 25457 1494
imp 25458 89
imp 25459 89
imp 253 25460
imp 25461 89
imp 25462 89
imp 237 25463
imp 25464 89
imp 25465 89
all 25466
imp 25467 89
imp 25468 89
all 25469
imp 25470 89
imp 25471 89
all 25472
imp 25473 89
imp 25474 89
all 25475
imp 25476 89
imp 25457 1282
imp 25478 89
imp 25479 89
imp 253 25480
imp 25481 89
imp 25482 89
imp 237 25483
imp 25484 89
imp 25485 89
all 25486
imp 25487 89
imp 25488 89
all 25489
imp 25490 89
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
all 25495
imp 25496 89
imp 25497 1519
imp 25477 25498
all 25499
all 25500
all 25501
all 25502
all 25503
spec 1527 889 4245
spec 25504 293 25505
spec 25434 295 25506
spec 25408 117 25507
spec 25383 17 25508
spec 25353 5 25509
spec 25325 1 25510
imp 8823 2724
all 25512
all 25513
all 25514
imp 25515 11832
imp 25516 89
imp 25517 89
imp 253 25518
imp 25519 89
imp 25520 89
imp 237 25521
imp 25522 89
imp 25523 89
all 25524
imp 25525 89
imp 25526 89
all 25527
imp 25528 89
imp 25529 89
all 25530
imp 25531 89
imp 25532 89
all 25533
imp 25534 89
subst 25535 260 295 4245 4245
mp 25282 25511 25536
mp 2506 25537 4245
mp 1515 4245 4245
intro 25539
intro 25540
mp 1518 25538 25541
intro 25542
dne 25543
subst 22984 117 5 25544 4245
mp 25194 25262 25545
spec 2667 5 4245
mp 25186 25546 25547
mp 25163 25178 25548
= 956 5
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
imp 25156 25554
= 1465 293
imp 25556 89
all 25557
imp 25558 89
= 2341 889
imp 25560 89
all 25561
imp 25562 89
= 939 5
imp 25564 89
all 25565
imp 25566 89
imp 25567 89
imp 25167 25568
imp 25569 89
imp 18312 25570
imp 18277 25571
imp 25563 25572
= 2324 896
imp 25574 89
all 25575
imp 25576 89
= 1465 17
imp 25578 89
all 25579
imp 25580 89
= 1478 5
imp 25582 89
all 25583
imp 25584 89
imp 25585 89
imp 25581 25586
imp 25587 89
imp 18407 25588
imp 18387 25589
imp 25577 25590
all 25591
= 2729 894
imp 25593 89
all 25594
imp 25595 89
= 2341 17
imp 25597 89
all 25598
imp 25599 89
imp 25600 1666
imp 25601 89
imp 18526 25602
imp 18491 25603
imp 25596 25604
all 25605
all 25606
= 3207 1206
imp 25608 89
all 25609
imp 25610 89
imp 18585 1668
imp 18565 25612
imp 25611 25613
all 25614
all 25615
all 25616
= 956 1204
imp 25618 89
all 25619
imp 25620 89
imp 18673 1668
imp 15817 25622
imp 25621 25623
all 25624
all 25625
all 25626
all 25627
imp 15861 1637
imp 25629 89
imp 25630 89
imp 253 25631
imp 25632 89
imp 25633 89
imp 237 25634
imp 25635 89
imp 25636 89
all 25637
imp 25638 89
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
all 25646
imp 25647 89
imp 25648 1668
imp 5709 25649
imp 1532 25650
all 25651
all 25652
all 25653
all 25654
all 25655
+ 5818 1535
s 25657
+ 25658 1
= 25659 302
imp 25660 89
all 25661
imp 25662 89
+ 307 25657
= 267 25664
imp 25665 89
all 25666
imp 25667 89
imp 25668 89
imp 25663 25669
imp 25670 89
imp 25671 5851
imp 25672 89
imp 292 25673
imp 276 25674
imp 1203 25675
all 25676
all 25677
all 25678
imp 25679 1494
imp 25680 89
imp 25681 89
imp 253 25682
imp 25683 89
imp 25684 89
imp 237 25685
imp 25686 89
imp 25687 89
all 25688
imp 25689 89
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
all 25694
imp 25695 89
imp 25696 89
all 25697
imp 25698 89
imp 1599 25675
all 25700
all 25701
all 25702
imp 25703 1637
imp 25704 89
imp 25705 89
imp 253 25706
imp 25707 89
imp 25708 89
imp 237 25709
imp 25710 89
imp 25711 89
all 25712
imp 25713 89
imp 25714 89
all 25715
imp 25716 89
imp 25717 89
all 25718
imp 25719 89
imp 25720 89
all 25721
imp 25722 89
imp 25723 1668
imp 25699 25724
imp 1532 25725
all 25726
all 25727
all 25728
all 25729
all 25730
all 25731
imp 2672 25732
spec 1679 889 4245
spec 25733 293 25734
mp 3543 25735 4245
spec 25656 295 25736
spec 25628 267 25737
spec 25617 283 25738
spec 25607 132 25739
spec 25592 5 25740
spec 25573 1 25741
= 2341 5
imp 25743 89
all 25744
imp 25745 89
imp 19178 89
imp 25747 25746
imp 4301 25748
spec 215 267 4245
spec 25749 260 25750
mp 3548 25751 4245
mp 23572 25752 4245
subst 25746 260 295 4245 25753
mp 25559 25742 25754
mp 3622 25755 4245
mp 2506 25756 4245
mp 25156 4245 4245
intro 25758
intro 25759
mp 25555 25757 25760
intro 25761
dne 25762
mp 25156 25549 25763
imp 18312 641
imp 18407 378
all 25766
spec 25139 295 25147
spec 25767 5 25768
spec 25765 1 25769
mp 2506 25770 4245
mp 378 25764 25771
refl 283
law 25773
subst 23575 283 0 25772 25774
mp 25107 25152 25775
intro 25776
dne 25777
mp 3671 4245 25778
intro 25779
mp 23574 25106 25780
intro 25781
dne 25782
mp 3671 4245 25783
intro 25784
= 1465 295
imp 25786 89
all 25787
imp 25788 89
spec 186 267 4245
= 2 295
imp 25791 89
all 25792
imp 25793 89
= 1465 0
imp 25795 89
all 25796
imp 25797 89
= 2341 0
imp 25799 89
all 25800
imp 25801 89
imp 102 25746
imp 25802 25803
= 2324 17
imp 25805 89
all 25806
imp 25807 89
= 2324 5
imp 25809 89
all 25810
imp 25811 89
imp 113 25812
imp 25808 25813
all 25814
spec 130 940 4245
spec 25815 0 25816
spec 25804 267 25817
= 3549 0
imp 25819 89
all 25820
imp 25821 89
= 1465 267
imp 25823 89
all 25824
imp 25825 89
= 2341 295
imp 25827 89
all 25828
imp 25829 89
= 3544 5
imp 25831 89
all 25832
imp 25833 89
imp 25834 25746
imp 25830 25835
spec 25815 260 25816
spec 25836 0 25837
mp 25826 25838 25753
* 221 1
= 25840 0
refl 295
law 25842
subst 23982 295 0 4245 25843
* 221 0
= 25845 1
* 4896 0
mul0 4896
law 25848
= 25845 9104
refl 25845
law 25851
subst 25850 221 4896 5057 25852
subst 25846 25847 0 25849 25853
subst 25841 0 295 25844 25854
subst 25834 2533 0 25855 4245
mp 25822 25839 25856
mp 25798 25818 25857
spec 102 267 4245
mp 25794 25858 25859
mp 25789 25790 25860
intro 25861
dne 25862
mp 3671 4245 25863
intro 25864
mp 18187 25785 25865
intro 25866
dne 25867
mp 3671 4245 25868
intro 25869
mp 3671 4245 4245
intro 25871
mp 23572 25870 25872
intro 25873
dne 25874
intro 25875
intro 25876
intro 25877
intro 25878
intro 25879
intro 25880
intro 25881
intro 25882
intro 25883
gen 25884
gen 25885
gen 25886
gen 25887
gen 25888
gen 25889
gen 25890
gen 25891
gen 25892
gen 25893
gen 25894
mp 3691 23571 25895
intro 25896
+ 17 2634
= 15753 25898
imp 25899 89
all 25900
imp 25901 89
imp 25902 89
all 25903
imp 25904 89
= 255 260
imp 25906 89
all 25907
imp 25908 89
imp 23759 1516
imp 25909 25910
imp 25905 25911
= 4177 7444
imp 25913 89
all 25914
imp 25915 89
imp 25916 89
all 25917
imp 25918 89
imp 2899 109
imp 23855 25920
imp 25919 25921
all 25922
spec 1846 132 4245
spec 25923 5 25924
spec 25912 1 25925
= 3518 25240
imp 25927 89
all 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
+ 283 3519
= 25239 25934
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
all 25939
imp 25940 89
+ 260 2634
= 15753 25942
imp 25943 89
all 25944
imp 25945 89
imp 25946 89
all 25947
imp 25948 89
+ 260 2632
= 25950 25898
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
all 25955
imp 25956 89
imp 25957 25905
imp 25949 25958
+ 117 4178
= 15773 25960
imp 25961 89
all 25962
imp 25963 89
imp 25964 89
all 25965
imp 25966 89
imp 25919 16839
imp 25967 25968
all 25969
= 10246 7463
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
all 25975
imp 25976 89
= 10246 7472
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
all 25982
imp 25983 89
imp 7479 25984
imp 25977 25985
all 25986
all 25987
spec 1868 132 4245
spec 25988 5 25989
spec 25970 117 25990
spec 25959 1 25991
imp 15845 2890
= 23760 283
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
imp 23759 25998
imp 25999 89
imp 23742 26000
imp 26001 89
imp 25993 26002
imp 26003 89
+ 17 2632
= 26005 25942
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 26004 26012
imp 1118 3386
= 1121 260
imp 26015 89
all 26016
imp 26017 89
imp 26018 89
imp 530 26019
imp 26020 89
imp 378 26021
imp 26022 89
imp 26014 26023
imp 26024 89
= 1736 3991
imp 26026 89
all 26027
imp 26028 89
imp 26029 89
all 26030
imp 26031 89
imp 26025 26032
all 26033
spec 1952 117 4245
spec 26034 132 26035
spec 26013 5 26036
mp 3503 26037 4245
mp 25941 25992 26038
= 25950 3952
imp 26040 89
all 26041
imp 26042 89
imp 26043 89
all 26044
imp 26045 89
+ 283 2632
= 26047 25898
imp 26048 89
all 26049
imp 26050 89
imp 26051 89
all 26052
imp 26053 89
imp 26054 25957
imp 26046 26055
+ 267 296
= 26057 25960
imp 26058 89
all 26059
imp 26060 89
imp 26061 89
all 26062
imp 26063 89
= 26057 7444
imp 26065 89
all 26066
imp 26067 89
imp 26068 89
all 26069
imp 26070 89
imp 25919 26071
imp 26064 26072
all 26073
spec 25988 117 25989
spec 26074 17 26075
spec 26056 1 26076
mp 3527 26077 4245
+ 17 3517
= 26079 3520
imp 26080 89
all 26081
imp 26082 89
imp 26083 89
all 26084
imp 26085 89
= 3951 25898
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
= 26005 7524
imp 26094 89
all 26095
imp 26096 89
imp 26097 89
all 26098
imp 26099 89
imp 26093 26100
= 7532 25960
imp 26102 89
all 26103
imp 26104 89
imp 26105 89
all 26106
imp 26107 89
imp 25919 26108
all 26109
spec 1795 132 4245
spec 26110 1 26111
spec 26101 17 26112
imp 15845 1099
= 23760 132
imp 26115 89
all 26116
imp 26117 89
imp 26118 89
imp 23759 26119
imp 26120 89
imp 23742 26121
imp 26122 89
imp 26114 26123
imp 26124 89
= 26005 3952
imp 26126 89
all 26127
imp 26128 89
imp 26129 89
all 26130
imp 26131 89
imp 26125 26132
imp 1118 2890
= 1121 283
imp 26135 89
all 26136
imp 26137 89
imp 26138 89
imp 530 26139
imp 26140 89
imp 378 26141
imp 26142 89
imp 26134 26143
imp 26144 89
+ 260 391
= 1736 26146
imp 26147 89
all 26148
imp 26149 89
imp 26150 89
all 26151
imp 26152 89
imp 26145 26153
all 26154
spec 1952 17 4245
spec 26155 132 26156
spec 26133 1 26157
mp 3516 26158 4245
mp 26086 26113 26159
mp 25254 26078 26160
mp 25933 26039 26161
mp 25247 25926 26162
mp 3500 4245 4245
intro 26164
intro 26165
mp 3502 4245 26166
intro 26167
dne 26168
= 0 132
imp 26170 89
= 2 283
imp 26172 89
all 26173
imp 26174 89
spec 24918 132 24919
spec 102 132 4245
mp 26175 26176 26177
subst 196 0 132 4245 14697
mp 3136 4245 26179
intro 26180
mp 26171 26178 26181
mp 3491 26169 26182
mp 659 4245 4245
intro 26184
intro 26185
mp 3498 26183 26186
intro 26187
dne 26188
mp 659 26163 26189
mp 3513 4245 4245
intro 26191
intro 26192
mp 3515 4245 26193
intro 26194
dne 26195
mp 3491 26196 26182
mp 1915 4245 4245
intro 26198
intro 26199
mp 3511 26197 26200
intro 26201
dne 26202
mp 1915 26190 26203
mp 109 4245 26204
intro 26205
= 1 5
mp 3504 4245 4245
intro 26208
intro 26209
mp 3515 4245 26210
intro 26211
dne 26212
mp 3136 26213 4245
refl 1
law 26215
subst 26207 1 17 26214 26216
+ 283 3469
+ 132 48
= 26218 26219
imp 26220 89
all 26221
imp 26222 89
imp 26223 89
all 26224
imp 26225 89
= 117 17
imp 26226 26227
imp 26227 26226
imp 26229 89
imp 26228 26230
+ 260 3469
= 26232 3471
imp 26233 89
all 26234
imp 26235 89
imp 26236 89
all 26237
imp 26238 89
imp 26239 25347
imp 25347 26239
imp 26241 89
imp 26240 26242
imp 26243 89
spec 3484 117 4245
spec 26244 17 26245
mp 26228 4245 4245
intro 26247
intro 26248
mp 26231 26246 26249
intro 26250
dne 26251
+ 260 69
+ 283 70
= 26253 26254
imp 26255 89
all 26256
imp 26257 89
imp 26258 89
all 26259
imp 26260 89
subst 26261 132 0 4245 4245
mp 26226 26252 26262
subst 25347 17 1 26217 26263
mp 3487 4245 4245
intro 26265
intro 26266
mp 3502 4245 26267
intro 26268
dne 26269
mp 3136 26270 4245
subst 1516 117 1 26264 26271
mp 109 4245 26272
intro 26273
mp 3137 26206 26274
intro 26275
dne 26276
intro 26277
mp 3528 4245 26278
= 25239 3520
imp 26280 89
all 26281
imp 26282 89
imp 26283 89
all 26284
imp 26285 89
= 3518 25231
imp 26287 89
all 26288
imp 26289 89
imp 26290 89
all 26291
imp 26292 89
= 25950 16863
imp 26294 89
all 26295
imp 26296 89
imp 26297 89
all 26298
imp 26299 89
imp 25905 25957
imp 26300 26301
spec 26074 5 26075
spec 26302 17 26303
= 26005 16863
imp 26305 89
all 26306
imp 26307 89
imp 26308 89
all 26309
imp 26310 89
imp 25905 26311
spec 26110 5 26111
spec 26312 117 26313
mp 25941 26314 26038
mp 26293 26304 26315
refl 5
law 26317
subst 1119 5 1 4245 26318
subst 26132 1 5 26319 26159
mp 26286 26316 26320
intro 26321
mp 3529 26279 26322
intro 26323
intro 26324
intro 26325
gen 26326
gen 26327
gen 26328
gen 26329
gen 26330
mp 3539 25897 26331
intro 26332
* 0 17
+ 132 26334
= 26335 1
= 3470 1
+ 17 0
add0 17
law 26339
= 3470 118
spec 49 1 4245
refl 3471
law 26343
subst 26341 48 0 26342 26344
subst 26337 26338 17 26340 26345
subst 26336 3471 17 26346 4245
= 1 26335
= 26335 133
spec 49 5 4245
refl 3470
law 26351
subst 26349 3469 0 26350 26352
subst 26336 4873 117 4879 26353
subst 26348 3470 117 26354 26352
subst 25347 3470 17 26347 26355
mp 26227 4245 26356
intro 26357
gen 26358
mp 3474 4245 26359
intro 26360
dne 26361
mp 37 4245 26362
intro 26363
gen 26364
mp 3477 4245 26365
intro 26366
dne 26367
intro 26368
mp 3479 4245 26369
+ 132 3469
= 26371 3471
imp 26372 89
all 26373
imp 26374 89
imp 26375 89
all 26376
imp 26377 89
+ 17 3469
= 26379 3471
imp 26380 89
all 26381
imp 26382 89
imp 26383 89
all 26384
imp 26385 89
spec 2945 0 4245
spec 26386 5 26387
subst 26378 5 1 4245 26388
intro 26389
mp 3480 26370 26390
intro 26391
gen 26392
gen 26393
mp 3485 26333 26394
intro 26395
imp 2679 89
imp 893 5632
all 26398
all 26399
all 26400
imp 26401 975
imp 26402 89
imp 26403 89
imp 253 26404
imp 26405 89
imp 26406 89
imp 237 26407
imp 26408 89
imp 26409 89
all 26410
imp 26411 89
imp 26412 89
all 26413
imp 26414 89
imp 26415 89
all 26416
imp 26417 89
imp 26418 89
all 26419
imp 26420 89
imp 26421 89
all 26422
imp 26423 89
imp 26424 89
all 26425
imp 26426 89
+ 5818 897
s 26428
+ 26429 1
= 26430 302
imp 26431 89
all 26432
imp 26433 89
+ 307 26428
= 267 26435
imp 26436 89
all 26437
imp 26438 89
imp 26439 89
imp 26434 26440
imp 26441 89
imp 26442 5851
imp 26443 89
imp 292 26444
imp 276 26445
imp 893 26446
all 26447
all 26448
all 26449
imp 26450 975
imp 26451 89
imp 26452 89
imp 253 26453
imp 26454 89
imp 26455 89
imp 237 26456
imp 26457 89
imp 26458 89
all 26459
imp 26460 89
imp 26461 89
all 26462
imp 26463 89
imp 26464 89
all 26465
imp 26466 89
imp 26467 89
all 26468
imp 26469 89
imp 26470 89
all 26471
imp 26472 89
imp 26473 89
all 26474
imp 26475 89
all 26476
spec 1082 1206 4245
spec 26477 894 26478
spec 26427 1 26479
= 956 132
imp 26481 89
all 26482
imp 26483 89
= 5281 894
imp 26485 89
all 26486
imp 26487 89
imp 26488 89
= 1206 896
imp 26490 89
= 4662 2186
imp 26492 89
all 26493
= 4658 2186
imp 26495 89
all 26496
imp 26497 89
= 5799 1204
imp 26499 89
all 26500
imp 26501 89
imp 16683 16729
imp 26502 26503
= 6038 17
imp 26505 89
all 26506
imp 26507 89
= 6038 5
imp 26509 89
all 26510
imp 26511 89
imp 113 26512
imp 26508 26513
all 26514
spec 130 1206 4245
spec 26515 894 26516
spec 26504 15436 26517
= 4662 2730
imp 26519 89
all 26520
imp 26521 89
= 5799 3208
imp 26523 89
all 26524
imp 26525 89
= 5398 5
imp 26527 89
all 26528
imp 26529 89
imp 26530 16729
imp 26526 26531
spec 26515 2452 26516
spec 26532 894 26533
spec 107 1206 4245
mp 26522 26534 26535
mp 23898 26536 4245
mp 23346 26518 26537
mp 26498 26538 4245
= 939 283
imp 26540 89
all 26541
imp 26542 89
imp 893 6094
all 26544
all 26545
all 26546
imp 26547 975
imp 26548 89
imp 26549 89
imp 253 26550
imp 26551 89
imp 26552 89
imp 237 26553
imp 26554 89
imp 26555 89
all 26556
imp 26557 89
imp 26558 89
all 26559
imp 26560 89
imp 26561 89
all 26562
imp 26563 89
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
all 26568
imp 26569 89
imp 26570 89
all 26571
imp 893 6319
all 26573
all 26574
all 26575
imp 26576 975
imp 26577 89
imp 26578 89
imp 253 26579
imp 26580 89
imp 26581 89
imp 237 26582
imp 26583 89
imp 26584 89
all 26585
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
imp 26590 89
all 26591
imp 26592 89
imp 26593 89
all 26594
imp 26595 89
imp 26596 89
all 26597
imp 26598 89
imp 26599 89
all 26600
imp 26601 89
+ 6500 897
s 26603
+ 26604 1
= 26605 302
imp 26606 89
all 26607
imp 26608 89
+ 307 26603
= 267 26610
imp 26611 89
all 26612
imp 26613 89
imp 26614 89
imp 26609 26615
imp 26616 89
imp 26617 6533
imp 26618 89
imp 292 26619
imp 276 26620
imp 893 26621
all 26622
all 26623
all 26624
imp 26625 975
imp 26626 89
imp 26627 89
imp 253 26628
imp 26629 89
imp 26630 89
imp 237 26631
imp 26632 89
imp 26633 89
all 26634
imp 26635 89
imp 26636 89
all 26637
imp 26638 89
imp 26639 89
all 26640
imp 26641 89
imp 26642 89
all 26643
imp 26644 89
imp 26645 89
all 26646
imp 26647 89
imp 26648 89
all 26649
imp 26650 89
all 26651
spec 1082 2032 4245
spec 26652 1533 26653
spec 26602 1 26654
= 1478 260
imp 26656 89
all 26657
imp 26658 89
+ 295 283
s 26660
+ 26661 1
= 26662 13116
imp 26663 89
all 26664
imp 26665 89
+ 293 5
s 26667
+ 26668 1
+ 295 5
= 26669 26670
imp 26671 89
all 26672
imp 26673 89
imp 26674 25830
s 20531
+ 26676 1
= 26677 18
imp 26678 89
all 26679
imp 26680 89
imp 26681 25808
all 26682
spec 1150 267 4245
spec 26683 260 26684
spec 26675 132 26685
+ 293 260
s 26687
+ 26688 1
= 26689 5
imp 26690 89
all 26691
imp 26692 89
+ 267 5
= 13010 1
= 1 13116
= 260 896
imp 16236 26697
= 238 889
imp 26699 89
all 26700
imp 26701 89
= 1478 889
imp 26703 89
all 26704
imp 26705 89
+ 7491 267
= 26707 894
imp 26708 89
all 26709
imp 26710 89
imp 26711 89
imp 26706 26712
imp 26713 89
imp 26702 26714
imp 26715 89
imp 26698 26716
imp 26717 89
imp 1599 6094
all 26719
all 26720
all 26721
imp 26722 15877
imp 26723 89
imp 26724 89
imp 253 26725
imp 26726 89
imp 26727 89
imp 237 26728
imp 26729 89
imp 26730 89
all 26731
imp 26732 89
imp 26733 89
all 26734
imp 26735 89
imp 26736 89
all 26737
imp 26738 89
imp 26739 89
all 26740
imp 26741 89
imp 6098 19852
imp 26743 89
imp 26744 89
imp 253 26745
imp 26746 89
imp 26747 89
imp 237 26748
imp 26749 89
imp 26750 89
all 26751
imp 26752 89
imp 26753 89
all 26754
imp 26755 89
imp 26756 89
all 26757
imp 26758 89
imp 26759 89
all 26760
imp 26761 89
= 5281 5720
imp 26763 89
all 26764
imp 26765 89
+ 5725 1204
= 132 26767
imp 26768 89
all 26769
imp 26770 89
imp 26771 89
imp 26766 26772
imp 26773 89
= 5298 5735
imp 26775 89
all 26776
imp 26777 89
+ 5740 1206
= 17 26779
imp 26780 89
all 26781
imp 26782 89
imp 26783 89
imp 26778 26784
imp 26785 89
imp 26786 89
imp 26774 26787
imp 26788 89
imp 26789 89
imp 17218 26790
imp 26791 89
imp 26792 89
imp 253 26793
imp 26794 89
imp 26795 89
imp 237 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26801 89
all 26802
imp 26803 89
imp 26804 89
all 26805
imp 26806 89
imp 26807 89
all 26808
imp 26809 89
+ 283 1533
= 26811 12836
= 5398 2032
imp 26813 89
all 26814
imp 26815 89
= 5637 2030
imp 26817 89
all 26818
imp 26819 89
+ 260 2032
= 26821 3777
= 5398 5958
imp 26823 89
all 26824
imp 26825 89
+ 5963 1533
= 132 26827
imp 26828 89
all 26829
imp 26830 89
imp 26831 89
imp 26826 26832
imp 26833 89
= 5281 5973
imp 26835 89
all 26836
imp 26837 89
+ 5978 1204
= 17 26839
imp 26840 89
all 26841
imp 26842 89
imp 26843 89
imp 26838 26844
imp 26845 89
imp 26846 89
imp 26834 26847
imp 26848 89
imp 26849 89
imp 17318 26850
imp 26851 89
imp 26852 89
imp 253 26853
imp 26854 89
imp 26855 89
imp 237 26856
imp 26857 89
imp 26858 89
all 26859
imp 26860 89
imp 26861 89
all 26862
imp 26863 89
imp 26864 89
all 26865
imp 26866 89
imp 26867 89
all 26868
imp 26869 89
= 5637 6197
imp 26871 89
all 26872
imp 26873 89
+ 6202 2032
= 17 26875
imp 26876 89
all 26877
imp 26878 89
imp 26879 89
imp 26874 26880
imp 26881 89
imp 26882 89
imp 19979 26883
imp 26884 89
imp 26885 89
imp 6323 26886
imp 26887 89
imp 26888 89
imp 253 26889
imp 26890 89
imp 26891 89
imp 237 26892
imp 26893 89
imp 26894 89
all 26895
imp 26896 89
imp 26897 89
all 26898
imp 26899 89
imp 26900 89
all 26901
imp 26902 89
imp 26903 89
all 26904
imp 26905 89
imp 11503 2360
imp 26907 89
imp 26908 89
imp 253 26909
imp 26910 89
imp 26911 89
imp 237 26912
imp 26913 89
imp 26914 89
all 26915
imp 26916 89
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
all 26921
imp 26922 89
imp 26923 89
all 26924
imp 26925 89
imp 3437 15714
= 7 896
imp 26928 89
all 26929
imp 26930 89
+ 7995 5
= 26932 1206
imp 26933 89
all 26934
imp 26935 89
imp 26936 89
imp 26931 26937
imp 26938 89
imp 23654 26939
imp 26940 89
imp 26927 26941
imp 26942 89
= 12649 889
imp 26943 26944
imp 26926 26945
imp 26906 26946
imp 26870 26947
imp 26822 26948
imp 26820 26949
imp 6258 26950
imp 6255 26951
= 5860 2281
imp 26953 89
all 26954
imp 26955 89
+ 267 2030
= 26957 13414
= 5637 6182
imp 26959 89
all 26960
imp 26961 89
+ 6187 2032
= 132 26963
imp 26964 89
all 26965
imp 26966 89
imp 26967 89
imp 26962 26968
imp 26969 89
= 5398 6197
imp 26971 89
all 26972
imp 26973 89
+ 6202 1533
= 17 26975
imp 26976 89
all 26977
imp 26978 89
imp 26979 89
imp 26974 26980
imp 26981 89
imp 26982 89
imp 26970 26983
imp 26984 89
imp 26985 89
imp 17411 26986
imp 26987 89
imp 26988 89
imp 253 26989
imp 26990 89
imp 26991 89
imp 237 26992
imp 26993 89
imp 26994 89
all 26995
imp 26996 89
imp 26997 89
all 26998
imp 26999 89
imp 27000 89
all 27001
imp 27002 89
imp 27003 89
all 27004
imp 27005 89
= 6099 6407
imp 27007 89
all 27008
imp 27009 89
+ 6412 2281
= 132 27011
imp 27012 89
all 27013
imp 27014 89
imp 27015 89
imp 27010 27016
imp 27017 89
= 5860 6422
imp 27019 89
all 27020
imp 27021 89
+ 6427 2030
= 17 27023
imp 27024 89
all 27025
imp 27026 89
imp 27027 89
imp 27022 27028
imp 27029 89
imp 27030 89
imp 27018 27031
imp 27032 89
imp 27033 89
imp 6541 27034
imp 27035 89
imp 27036 89
imp 253 27037
imp 27038 89
imp 27039 89
imp 237 27040
imp 27041 89
imp 27042 89
all 27043
imp 27044 89
imp 27045 89
all 27046
imp 27047 89
imp 27048 89
all 27049
imp 27050 89
imp 27051 89
all 27052
imp 27053 89
imp 16038 2865
imp 27055 89
imp 27056 89
imp 11604 27057
imp 27058 89
imp 27059 89
imp 253 27060
imp 27061 89
imp 27062 89
imp 237 27063
imp 27064 89
imp 27065 89
all 27066
imp 27067 89
imp 27068 89
all 27069
imp 27070 89
imp 27071 89
all 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
= 1 1206
imp 15745 27078
= 7 894
imp 27080 89
all 27081
imp 27082 89
+ 8149 5
= 27084 1204
imp 27085 89
all 27086
imp 27087 89
imp 27088 89
imp 27083 27089
imp 27090 89
imp 5358 27091
imp 27092 89
imp 27079 27093
imp 27094 89
= 14707 896
imp 27095 27096
imp 27077 27097
imp 27054 27098
imp 27006 27099
imp 26958 27100
imp 26956 27101
imp 6484 27102
imp 6481 27103
all 27104
= 6099 2686
imp 27106 89
all 27107
imp 27108 89
+ 295 2281
= 27110 12826
= 5860 6407
imp 27112 89
all 27113
imp 27114 89
+ 6412 2030
= 132 27116
imp 27117 89
all 27118
imp 27119 89
imp 27120 89
imp 27115 27121
imp 27122 89
= 5637 6422
imp 27124 89
all 27125
imp 27126 89
+ 6427 2032
= 17 27128
imp 27129 89
all 27130
imp 27131 89
imp 27132 89
imp 27127 27133
imp 27134 89
imp 27135 89
imp 27123 27136
imp 27137 89
imp 27138 89
imp 17518 27139
imp 27140 89
imp 27141 89
imp 253 27142
imp 27143 89
imp 27144 89
imp 237 27145
imp 27146 89
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
all 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
imp 27156 89
all 27157
imp 27158 89
= 6324 6624
imp 27160 89
all 27161
imp 27162 89
+ 6629 2686
= 132 27164
imp 27165 89
all 27166
imp 27167 89
imp 27168 89
imp 27163 27169
imp 27170 89
= 6099 6639
imp 27172 89
all 27173
imp 27174 89
+ 6644 2281
= 17 27176
imp 27177 89
all 27178
imp 27179 89
imp 27180 89
imp 27175 27181
imp 27182 89
imp 27183 89
imp 27171 27184
imp 27185 89
imp 27186 89
imp 6759 27187
imp 27188 89
imp 27189 89
imp 253 27190
imp 27191 89
imp 27192 89
imp 237 27193
imp 27194 89
imp 27195 89
all 27196
imp 27197 89
imp 27198 89
all 27199
imp 27200 89
imp 27201 89
all 27202
imp 27203 89
imp 27204 89
all 27205
imp 27206 89
= 1478 2454
imp 27208 89
all 27209
imp 27210 89
+ 2459 267
= 132 27212
imp 27213 89
all 27214
imp 27215 89
imp 27216 89
imp 27211 27217
imp 27218 89
= 939 2469
imp 27220 89
all 27221
imp 27222 89
+ 2474 260
= 17 27224
imp 27225 89
all 27226
imp 27227 89
imp 27228 89
imp 27223 27229
imp 27230 89
imp 27231 89
imp 27219 27232
imp 27233 89
imp 27234 89
imp 24538 27235
imp 27236 89
imp 27237 89
imp 253 27238
imp 27239 89
imp 27240 89
imp 237 27241
imp 27242 89
imp 27243 89
all 27244
imp 27245 89
imp 27246 89
all 27247
imp 27248 89
imp 27249 89
all 27250
imp 27251 89
imp 27252 89
all 27253
imp 27254 89
= 1 1204
imp 15786 27256
= 7 1206
imp 27258 89
all 27259
imp 27260 89
+ 4779 5
= 27262 1533
imp 27263 89
all 27264
imp 27265 89
imp 27266 89
imp 27261 27267
imp 27268 89
imp 5376 27269
imp 27270 89
imp 27257 27271
imp 27272 89
= 42 894
imp 27273 27274
imp 27255 27275
imp 27207 27276
imp 27159 27277
imp 27111 27278
imp 27109 27279
imp 6702 27280
imp 6699 27281
all 27282
all 27283
= 6324 3164
imp 27285 89
all 27286
imp 27287 89
+ 293 2686
= 27289 13270
imp 6617 6969
all 27291
all 27292
all 27293
= 6099 6624
imp 27295 89
all 27296
imp 27297 89
+ 6629 2281
= 132 27299
imp 27300 89
all 27301
imp 27302 89
imp 27303 89
imp 27298 27304
imp 27305 89
= 5860 6639
imp 27307 89
all 27308
imp 27309 89
+ 6644 2030
= 17 27311
imp 27312 89
all 27313
imp 27314 89
imp 27315 89
imp 27310 27316
imp 27317 89
imp 27318 89
imp 27306 27319
imp 27320 89
imp 27321 89
imp 27294 27322
imp 27323 89
imp 27324 89
imp 253 27325
imp 27326 89
imp 27327 89
imp 237 27328
imp 27329 89
imp 27330 89
all 27331
imp 27332 89
imp 27333 89
all 27334
imp 27335 89
imp 27336 89
all 27337
imp 27338 89
imp 27339 89
all 27340
imp 27341 89
= 24577 6842
imp 27343 89
all 27344
imp 27345 89
+ 6847 3164
= 132 27347
imp 27348 89
all 27349
imp 27350 89
imp 27351 89
imp 27346 27352
imp 27353 89
= 1465 6857
imp 27355 89
all 27356
imp 27357 89
+ 6862 295
= 17 27359
imp 27360 89
all 27361
imp 27362 89
imp 27363 89
imp 27358 27364
imp 27365 89
imp 27366 89
imp 27354 27367
imp 27368 89
imp 27369 89
imp 24595 27370
imp 27371 89
imp 27372 89
imp 253 27373
imp 27374 89
imp 27375 89
imp 237 27376
imp 27377 89
imp 27378 89
all 27379
imp 27380 89
imp 27381 89
all 27382
imp 27383 89
imp 27384 89
all 27385
imp 27386 89
imp 27387 89
all 27388
imp 27389 89
imp 24647 19436
imp 27391 89
imp 27392 89
imp 253 27393
imp 27394 89
imp 27395 89
imp 237 27396
imp 27397 89
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
all 27402
imp 27403 89
imp 27404 89
all 27405
imp 27406 89
imp 27407 89
all 27408
imp 27409 89
= 1 1533
imp 15850 27411
= 7 1204
imp 27413 89
all 27414
imp 27415 89
+ 4798 5
= 27417 2032
imp 27418 89
all 27419
imp 27420 89
imp 27421 89
imp 27416 27422
imp 27423 89
imp 5595 27424
imp 27425 89
imp 27412 27426
imp 27427 89
= 42 1206
imp 27428 27429
imp 27410 27430
imp 27390 27431
imp 27342 27432
imp 27290 27433
imp 27288 27434
imp 6921 27435
imp 6918 27436
all 27437
all 27438
all 27439
= 24577 4340
imp 27441 89
all 27442
imp 27443 89
+ 889 3164
= 27445 13404
imp 6835 7144
all 27447
all 27448
all 27449
= 6324 6842
imp 27451 89
all 27452
imp 27453 89
+ 6847 2686
= 132 27455
imp 27456 89
all 27457
imp 27458 89
imp 27459 89
imp 27454 27460
imp 27461 89
= 6099 6857
imp 27463 89
all 27464
imp 27465 89
+ 6862 2281
= 17 27467
imp 27468 89
all 27469
imp 27470 89
imp 27471 89
imp 27466 27472
imp 27473 89
imp 27474 89
imp 27462 27475
imp 27476 89
imp 27477 89
imp 27450 27478
imp 27479 89
imp 27480 89
imp 253 27481
imp 27482 89
imp 27483 89
imp 237 27484
imp 27485 89
imp 27486 89
all 27487
imp 27488 89
imp 27489 89
all 27490
imp 27491 89
imp 27492 89
all 27493
imp 27494 89
imp 27495 89
all 27496
imp 27497 89
imp 7021 7144
all 27499
all 27500
all 27501
= 2341 7028
imp 27503 89
all 27504
imp 27505 89
+ 7033 293
= 132 27507
imp 27508 89
all 27509
imp 27510 89
imp 27511 89
imp 27506 27512
imp 27513 89
= 1465 7043
imp 27515 89
all 27516
imp 27517 89
+ 7048 295
= 17 27519
imp 27520 89
all 27521
imp 27522 89
imp 27523 89
imp 27518 27524
imp 27525 89
imp 27526 89
imp 27514 27527
imp 27528 89
imp 27529 89
imp 27502 27530
imp 27531 89
imp 27532 89
imp 253 27533
imp 27534 89
imp 27535 89
imp 237 27536
imp 27537 89
imp 27538 89
all 27539
imp 27540 89
imp 27541 89
all 27542
imp 27543 89
imp 27544 89
all 27545
imp 27546 89
imp 27547 89
all 27548
imp 27549 89
= 1478 3210
imp 27551 89
all 27552
imp 27553 89
+ 3215 267
= 132 27555
imp 27556 89
all 27557
imp 27558 89
imp 27559 89
imp 27554 27560
imp 27561 89
= 939 3225
imp 27563 89
all 27564
imp 27565 89
+ 3230 260
= 17 27567
imp 27568 89
all 27569
imp 27570 89
imp 27571 89
imp 27566 27572
imp 27573 89
imp 27574 89
imp 27562 27575
imp 27576 89
imp 27577 89
imp 24713 27578
imp 27579 89
imp 27580 89
imp 253 27581
imp 27582 89
imp 27583 89
imp 237 27584
imp 27585 89
imp 27586 89
all 27587
imp 27588 89
imp 27589 89
all 27590
imp 27591 89
imp 27592 89
all 27593
imp 27594 89
imp 27595 89
all 27596
imp 27597 89
imp 15928 2890
= 7 1533
imp 27600 89
all 27601
imp 27602 89
+ 11290 5
= 27604 283
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
imp 27603 27609
imp 27610 89
imp 5798 27611
imp 27612 89
imp 27599 27613
imp 27614 89
= 42 1204
imp 27615 27616
imp 27598 27617
imp 27550 27618
imp 27498 27619
imp 27446 27620
imp 27444 27621
imp 7105 27622
imp 7102 27623
all 27624
all 27625
all 27626
all 27627
+ 6180 1
= 27629 4338
imp 27630 89
all 27631
imp 27632 89
+ 896 4340
= 27634 13550
imp 7021 17815
all 27636
all 27637
all 27638
= 24577 7028
imp 27640 89
all 27641
imp 27642 89
+ 7033 3164
= 132 27644
imp 27645 89
all 27646
imp 27647 89
imp 27648 89
imp 27643 27649
imp 27650 89
= 2324 7043
imp 27652 89
all 27653
imp 27654 89
+ 7048 889
= 17 27656
imp 27657 89
all 27658
imp 27659 89
imp 27660 89
imp 27655 27661
imp 27662 89
imp 27663 89
imp 27651 27664
imp 27665 89
imp 27666 89
imp 27639 27667
imp 27668 89
imp 27669 89
imp 253 27670
imp 27671 89
imp 27672 89
imp 237 27673
imp 27674 89
imp 27675 89
all 27676
imp 27677 89
imp 27678 89
all 27679
imp 27680 89
imp 27681 89
all 27682
imp 27683 89
imp 27684 89
all 27685
imp 27686 89
imp 17680 17815
all 27688
all 27689
all 27690
= 2341 17687
imp 27692 89
all 27693
imp 27694 89
+ 17692 293
= 132 27696
imp 27697 89
all 27698
imp 27699 89
imp 27700 89
imp 27695 27701
imp 27702 89
= 1465 17702
imp 27704 89
all 27705
imp 27706 89
+ 17707 295
= 17 27708
imp 27709 89
all 27710
imp 27711 89
imp 27712 89
imp 27707 27713
imp 27714 89
imp 27715 89
imp 27703 27716
imp 27717 89
imp 27718 89
imp 27691 27719
imp 27720 89
imp 27721 89
imp 253 27722
imp 27723 89
imp 27724 89
imp 237 27725
imp 27726 89
imp 27727 89
all 27728
imp 27729 89
imp 27730 89
all 27731
imp 27732 89
imp 27733 89
all 27734
imp 27735 89
imp 27736 89
all 27737
imp 27738 89
imp 5276 17815
all 27740
all 27741
all 27742
= 1478 5284
imp 27744 89
all 27745
imp 27746 89
+ 5289 267
= 132 27748
imp 27749 89
all 27750
imp 27751 89
imp 27752 89
imp 27747 27753
imp 27754 89
= 939 5300
imp 27756 89
all 27757
imp 27758 89
+ 5305 260
= 17 27760
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
imp 27759 27765
imp 27766 89
imp 27767 89
imp 27755 27768
imp 27769 89
imp 27770 89
imp 27743 27771
imp 27772 89
imp 27773 89
imp 253 27774
imp 27775 89
imp 27776 89
imp 237 27777
imp 27778 89
imp 27779 89
all 27780
imp 27781 89
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
all 27786
imp 27787 89
imp 27788 89
all 27789
imp 27790 89
imp 16015 2890
= 7 2032
imp 27793 89
all 27794
imp 27795 89
* 2032 1
+ 27797 5
= 27798 283
imp 27799 89
all 27800
imp 27801 89
imp 27802 89
imp 27796 27803
imp 27804 89
imp 6037 27805
imp 27806 89
imp 27792 27807
imp 27808 89
= 42 1533
imp 27809 27810
imp 27791 27811
imp 27739 27812
imp 27687 27813
imp 27635 27814
imp 27633 27815
imp 17795 27816
imp 7237 27817
all 27818
all 27819
all 27820
all 27821
all 27822
= 222 6056
imp 27824 89
all 27825
imp 27826 89
+ 4476 51
= 17903 27828
+ 6405 1
= 27830 4407
imp 27831 89
all 27832
imp 27833 89
+ 894 4338
= 27835 13695
* 7240 5
+ 17906 27837
s 27838
+ 27839 1
= 27840 302
imp 27841 89
all 27842
imp 27843 89
+ 307 27838
= 267 27845
imp 27846 89
all 27847
imp 27848 89
imp 27849 89
imp 27844 27850
imp 27851 89
imp 27852 17938
imp 27853 89
imp 292 27854
imp 276 27855
imp 17680 27856
all 27857
all 27858
all 27859
= 2729 17687
imp 27861 89
all 27862
imp 27863 89
+ 17692 896
= 132 27865
imp 27866 89
all 27867
imp 27868 89
imp 27869 89
imp 27864 27870
imp 27871 89
= 2324 17702
imp 27873 89
all 27874
imp 27875 89
+ 17707 889
= 17 27877
imp 27878 89
all 27879
imp 27880 89
imp 27881 89
imp 27876 27882
imp 27883 89
imp 27884 89
imp 27872 27885
imp 27886 89
imp 27887 89
imp 27860 27888
imp 27889 89
imp 27890 89
imp 253 27891
imp 27892 89
imp 27893 89
imp 237 27894
imp 27895 89
imp 27896 89
all 27897
imp 27898 89
imp 27899 89
all 27900
imp 27901 89
imp 27902 89
all 27903
imp 27904 89
imp 27905 89
all 27906
imp 27907 89
= 255 6931
imp 27909 89
all 27910
imp 27911 89
imp 27912 27856
all 27913
all 27914
all 27915
s 6281
* 27917 117
s 27918
= 2341 27919
imp 27920 89
all 27921
imp 27922 89
* 1 27919
+ 27924 293
= 132 27925
imp 27926 89
all 27927
imp 27928 89
imp 27929 89
imp 27923 27930
imp 27931 89
* 27917 5
s 27933
= 1465 27934
imp 27935 89
all 27936
imp 27937 89
* 1 27934
+ 27939 295
= 17 27940
imp 27941 89
all 27942
imp 27943 89
imp 27944 89
imp 27938 27945
imp 27946 89
imp 27947 89
imp 27932 27948
imp 27949 89
imp 27950 89
imp 27916 27951
imp 27952 89
imp 27953 89
imp 253 27954
imp 27955 89
imp 27956 89
imp 237 27957
imp 27958 89
imp 27959 89
all 27960
imp 27961 89
imp 27962 89
all 27963
imp 27964 89
imp 27965 89
all 27966
imp 27967 89
imp 27968 89
all 27969
imp 27970 89
imp 5213 27856
all 27972
all 27973
all 27974
= 1478 5220
imp 27976 89
all 27977
imp 27978 89
+ 5225 267
= 132 27980
imp 27981 89
all 27982
imp 27983 89
imp 27984 89
imp 27979 27985
imp 27986 89
= 939 5235
imp 27988 89
all 27989
imp 27990 89
+ 5240 260
= 17 27992
imp 27993 89
all 27994
imp 27995 89
imp 27996 89
imp 27991 27997
imp 27998 89
imp 27999 89
imp 27987 28000
imp 28001 89
imp 28002 89
imp 27975 28003
imp 28004 89
imp 28005 89
imp 253 28006
imp 28007 89
imp 28008 89
imp 237 28009
imp 28010 89
imp 28011 89
all 28012
imp 28013 89
imp 28014 89
all 28015
imp 28016 89
imp 28017 89
all 28018
imp 28019 89
imp 28020 89
all 28021
imp 28022 89
imp 28023 2913
imp 27971 28024
imp 27908 28025
imp 27836 28026
imp 27834 28027
imp 27829 28028
imp 27827 28029
all 28030
all 28031
all 28032
all 28033
all 28034
all 28035
= 222 6281
imp 28037 89
all 28038
imp 28039 89
* 6056 6056
+ 5817 51
= 28041 28042
+ 6622 1
= 28044 4476
imp 28045 89
all 28046
imp 28047 89
+ 267 4407
= 28049 13876
v n34
* 17 28051
* 17905 5
+ 28052 28053
s 28054
+ 28055 1
= 28056 302
imp 28057 89
all 28058
imp 28059 89
+ 307 28054
= 267 28061
imp 28062 89
all 28063
imp 28064 89
imp 28065 89
imp 28060 28066
imp 28067 89
* 5 28051
+ 17 28069
s 28070
+ 28071 1
= 28072 321
imp 28073 89
all 28074
imp 28075 89
+ 326 28070
= 283 28077
imp 28078 89
all 28079
imp 28080 89
imp 28081 89
imp 28076 28082
imp 28083 89
imp 28084 89
imp 28068 28085
imp 28086 89
imp 292 28087
imp 276 28088
imp 27912 28089
all 28090
all 28091
all 28092
= 2729 27919
imp 28094 89
all 28095
imp 28096 89
+ 27924 896
= 132 28098
imp 28099 89
all 28100
imp 28101 89
imp 28102 89
imp 28097 28103
imp 28104 89
= 2324 27934
imp 28106 89
all 28107
imp 28108 89
+ 27939 889
= 17 28110
imp 28111 89
all 28112
imp 28113 89
imp 28114 89
imp 28109 28115
imp 28116 89
imp 28117 89
imp 28105 28118
imp 28119 89
imp 28120 89
imp 28093 28121
imp 28122 89
imp 28123 89
imp 253 28124
imp 28125 89
imp 28126 89
imp 237 28127
imp 28128 89
imp 28129 89
all 28130
imp 28131 89
imp 28132 89
all 28133
imp 28134 89
imp 28135 89
all 28136
imp 28137 89
imp 28138 89
all 28139
imp 28140 89
= 255 7106
imp 28142 89
all 28143
imp 28144 89
imp 28145 28089
all 28146
all 28147
all 28148
s 6499
* 28150 117
s 28151
= 2341 28152
imp 28153 89
all 28154
imp 28155 89
* 1 28152
+ 28157 293
= 132 28158
imp 28159 89
all 28160
imp 28161 89
imp 28162 89
imp 28156 28163
imp 28164 89
* 28150 5
s 28166
= 1465 28167
imp 28168 89
all 28169
imp 28170 89
* 1 28167
+ 28172 295
= 17 28173
imp 28174 89
all 28175
imp 28176 89
imp 28177 89
imp 28171 28178
imp 28179 89
imp 28180 89
imp 28165 28181
imp 28182 89
imp 28183 89
imp 28149 28184
imp 28185 89
imp 28186 89
imp 253 28187
imp 28188 89
imp 28189 89
imp 237 28190
imp 28191 89
imp 28192 89
all 28193
imp 28194 89
imp 28195 89
all 28196
imp 28197 89
imp 28198 89
all 28199
imp 28200 89
imp 28201 89
all 28202
imp 28203 89
imp 2384 28089
all 28205
all 28206
all 28207
imp 28208 2868
imp 28209 89
imp 28210 89
imp 253 28211
imp 28212 89
imp 28213 89
imp 237 28214
imp 28215 89
imp 28216 89
all 28217
imp 28218 89
imp 28219 89
all 28220
imp 28221 89
imp 28222 89
all 28223
imp 28224 89
imp 28225 89
all 28226
imp 28227 89
imp 28228 2913
imp 28204 28229
imp 28141 28230
imp 28050 28231
imp 28048 28232
imp 28043 28233
imp 28040 28234
all 28235
all 28236
all 28237
all 28238
all 28239
all 28240
all 28241
= 222 6499
imp 28243 89
all 28244
imp 28245 89
* 6281 6281
+ 6056 51
= 28247 28248
+ 6840 1
= 28250 293
imp 28251 89
all 28252
imp 28253 89
= 2680 14057
v n35
* 17 28256
* 28051 5
+ 28257 28258
s 28259
+ 28260 1
= 28261 302
imp 28262 89
all 28263
imp 28264 89
+ 307 28259
= 267 28266
imp 28267 89
all 28268
imp 28269 89
imp 28270 89
imp 28265 28271
imp 28272 89
* 5 28256
+ 17 28274
s 28275
+ 28276 1
= 28277 321
imp 28278 89
all 28279
imp 28280 89
+ 326 28275
= 283 28282
imp 28283 89
all 28284
imp 28285 89
imp 28286 89
imp 28281 28287
imp 28288 89
imp 28289 89
imp 28273 28290
imp 28291 89
imp 292 28292
imp 276 28293
imp 28145 28294
all 28295
all 28296
all 28297
= 2729 28152
imp 28299 89
all 28300
imp 28301 89
+ 28157 896
= 132 28303
imp 28304 89
all 28305
imp 28306 89
imp 28307 89
imp 28302 28308
imp 28309 89
= 2324 28167
imp 28311 89
all 28312
imp 28313 89
+ 28172 889
= 17 28315
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
imp 28314 28320
imp 28321 89
imp 28322 89
imp 28310 28323
imp 28324 89
imp 28325 89
imp 28298 28326
imp 28327 89
imp 28328 89
imp 253 28329
imp 28330 89
imp 28331 89
imp 237 28332
imp 28333 89
imp 28334 89
all 28335
imp 28336 89
imp 28337 89
all 28338
imp 28339 89
imp 28340 89
all 28341
imp 28342 89
imp 28343 89
all 28344
imp 28345 89
imp 2447 28294
all 28347
all 28348
all 28349
imp 28350 2816
imp 28351 89
imp 28352 89
imp 253 28353
imp 28354 89
imp 28355 89
imp 237 28356
imp 28357 89
imp 28358 89
all 28359
imp 28360 89
imp 28361 89
all 28362
imp 28363 89
imp 28364 89
all 28365
imp 28366 89
imp 28367 89
all 28368
imp 28369 89
imp 2384 28294
all 28371
all 28372
all 28373
imp 28374 2868
imp 28375 89
imp 28376 89
imp 253 28377
imp 28378 89
imp 28379 89
imp 237 28380
imp 28381 89
imp 28382 89
all 28383
imp 28384 89
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
all 28389
imp 28390 89
imp 28391 89
all 28392
imp 28393 89
imp 28394 2913
imp 28370 28395
imp 28346 28396
imp 28255 28397
imp 28254 28398
imp 28249 28399
imp 28246 28400
all 28401
all 28402
all 28403
all 28404
all 28405
all 28406
all 28407
all 28408
= 222 6717
imp 28410 89
all 28411
imp 28412 89
* 6499 6499
+ 6281 51
= 28414 28415
v n36
* 17 28417
* 28256 5
+ 28418 28419
s 28420
+ 28421 1
= 28422 302
imp 28423 89
all 28424
imp 28425 89
+ 307 28420
= 267 28427
imp 28428 89
all 28429
imp 28430 89
imp 28431 89
imp 28426 28432
imp 28433 89
* 5 28417
+ 17 28435
s 28436
+ 28437 1
= 28438 321
imp 28439 89
all 28440
imp 28441 89
+ 326 28436
= 283 28443
imp 28444 89
all 28445
imp 28446 89
imp 28447 89
imp 28442 28448
imp 28449 89
imp 28450 89
imp 28434 28451
imp 28452 89
imp 292 28453
imp 276 28454
imp 2685 28455
all 28456
all 28457
all 28458
imp 28459 2764
imp 28460 89
imp 28461 89
imp 253 28462
imp 28463 89
imp 28464 89
imp 237 28465
imp 28466 89
imp 28467 89
all 28468
imp 28469 89
imp 28470 89
all 28471
imp 28472 89
imp 28473 89
all 28474
imp 28475 89
imp 28476 89
all 28477
imp 28478 89
imp 2447 28455
all 28480
all 28481
all 28482
imp 28483 2816
imp 28484 89
imp 28485 89
imp 253 28486
imp 28487 89
imp 28488 89
imp 237 28489
imp 28490 89
imp 28491 89
all 28492
imp 28493 89
imp 28494 89
all 28495
imp 28496 89
imp 28497 89
all 28498
imp 28499 89
imp 28500 89
all 28501
imp 28502 89
imp 2384 28455
all 28504
all 28505
all 28506
imp 28507 2868
imp 28508 89
imp 28509 89
imp 253 28510
imp 28511 89
imp 28512 89
imp 237 28513
imp 28514 89
imp 28515 89
all 28516
imp 28517 89
imp 28518 89
all 28519
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 28524 89
all 28525
imp 28526 89
imp 28527 2913
imp 28503 28528
imp 28479 28529
imp 2681 28530
imp 2679 28531
imp 28416 28532
imp 28413 28533
all 28534
all 28535
all 28536
all 28537
all 28538
all 28539
all 28540
all 28541
all 28542
= 222 6931
imp 28544 89
all 28545
imp 28546 89
* 6717 6717
= 28548 2674
v n37
* 17 28550
+ 28551 2688
s 28552
+ 28553 1
= 28554 302
imp 28555 89
all 28556
imp 28557 89
+ 307 28552
= 267 28559
imp 28560 89
all 28561
imp 28562 89
imp 28563 89
imp 28558 28564
imp 28565 89
* 5 28550
+ 17 28567
s 28568
+ 28569 1
= 28570 321
imp 28571 89
all 28572
imp 28573 89
+ 326 28568
= 283 28575
imp 28576 89
all 28577
imp 28578 89
imp 28579 89
imp 28574 28580
imp 28581 89
imp 28582 89
imp 28566 28583
imp 28584 89
imp 292 28585
imp 276 28586
imp 2685 28587
all 28588
all 28589
all 28590
imp 28591 2764
imp 28592 89
imp 28593 89
imp 253 28594
imp 28595 89
imp 28596 89
imp 237 28597
imp 28598 89
imp 28599 89
all 28600
imp 28601 89
imp 28602 89
all 28603
imp 28604 89
imp 28605 89
all 28606
imp 28607 89
imp 28608 89
all 28609
imp 28610 89
imp 2447 28587
all 28612
all 28613
all 28614
imp 28615 2816
imp 28616 89
imp 28617 89
imp 253 28618
imp 28619 89
imp 28620 89
imp 237 28621
imp 28622 89
imp 28623 89
all 28624
imp 28625 89
imp 28626 89
all 28627
imp 28628 89
imp 28629 89
all 28630
imp 28631 89
imp 28632 89
all 28633
imp 28634 89
imp 2384 28587
all 28636
all 28637
all 28638
imp 28639 2868
imp 28640 89
imp 28641 89
imp 253 28642
imp 28643 89
imp 28644 89
imp 237 28645
imp 28646 89
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
all 28651
imp 28652 89
imp 28653 89
all 28654
imp 28655 89
imp 28656 89
all 28657
imp 28658 89
imp 28659 2913
imp 28635 28660
imp 28611 28661
imp 2681 28662
imp 2679 28663
imp 28549 28664
imp 28547 28665
all 28666
all 28667
all 28668
all 28669
all 28670
all 28671
all 28672
all 28673
all 28674
all 28675
spec 2931 2281 4245
spec 28676 2030 28677
spec 28543 1204 28678
spec 28409 1533 28679
spec 28242 283 28680
spec 28036 293 28681
spec 27823 295 28682
spec 27628 896 28683
spec 27440 889 28684
spec 27284 132 28685
spec 27105 117 28686
spec 26952 260 28687
mp 6030 28688 4245
mp 6033 28689 4245
= 1204 1533
imp 28691 89
= 1533 1
imp 28693 89
= 5637 5
imp 28695 89
all 28696
imp 28697 89
imp 28694 28698
imp 26512 28699
spec 215 1204 4245
spec 28700 1533 28701
imp 24125 89
= 5860 5
imp 28704 89
all 28705
imp 28706 89
imp 28707 89
= 8 2030
imp 28709 89
all 28710
imp 28711 89
imp 28708 28712
spec 2935 1533 4245
spec 28713 1204 28714
mp 28703 28715 4245
mp 5803 28702 28716
= 1533 1204
refl 1204
law 28719
subst 27411 1204 1533 4245 28720
mp 28718 4245 28721
intro 28722
mp 28692 28717 28723
mp 26816 28690 28724
= 26821 1
+ 1533 283
+ 2032 260
= 1 28728
+ 1 2032
= 6038 28730
spec 15 1533 4245
spec 28731 283 28732
refl 28727
law 28734
subst 28729 28727 26811 28733 28735
subst 28726 28727 12836 4245 28736
mp 26812 28725 28737
mp 26810 28738 4245
mp 26762 28739 4245
mp 26742 28740 4245
mp 26718 28741 4245
refl 13089
law 28743
subst 26696 13089 293 28742 28744
= 267 1206
imp 16236 28746
= 1465 889
imp 28748 89
all 28749
imp 28750 89
+ 7491 295
= 28752 1204
imp 28753 89
all 28754
imp 28755 89
imp 28756 89
imp 28751 28757
imp 28758 89
imp 26702 28759
imp 28760 89
imp 28747 28761
imp 28762 89
= 6099 6182
imp 28764 89
all 28765
imp 28766 89
+ 6187 2281
= 132 28768
imp 28769 89
all 28770
imp 28771 89
imp 28772 89
imp 28767 28773
imp 28774 89
= 5860 6197
imp 28776 89
all 28777
imp 28778 89
+ 6202 2030
= 17 28780
imp 28781 89
all 28782
imp 28783 89
imp 28784 89
imp 28779 28785
imp 28786 89
imp 28787 89
imp 28775 28788
imp 28789 89
imp 28790 89
imp 6179 28791
imp 28792 89
imp 28793 89
imp 253 28794
imp 28795 89
imp 28796 89
imp 237 28797
imp 28798 89
imp 28799 89
all 28800
imp 28801 89
imp 28802 89
all 28803
imp 28804 89
imp 28805 89
all 28806
imp 28807 89
imp 28808 89
all 28809
imp 28810 89
+ 17 2032
= 28812 12836
= 5398 2030
imp 28814 89
all 28815
imp 28816 89
= 5637 2281
imp 28818 89
all 28819
imp 28820 89
+ 117 2030
= 28822 3777
= 6324 6407
imp 28824 89
all 28825
imp 28826 89
+ 6412 2686
= 132 28828
imp 28829 89
all 28830
imp 28831 89
imp 28832 89
imp 28827 28833
imp 28834 89
= 6099 6422
imp 28836 89
all 28837
imp 28838 89
+ 6427 2281
= 17 28840
imp 28841 89
all 28842
imp 28843 89
imp 28844 89
imp 28839 28845
imp 28846 89
imp 28847 89
imp 28835 28848
imp 28849 89
imp 28850 89
imp 6404 28851
imp 28852 89
imp 28853 89
imp 253 28854
imp 28855 89
imp 28856 89
imp 237 28857
imp 28858 89
imp 28859 89
all 28860
imp 28861 89
imp 28862 89
all 28863
imp 28864 89
imp 28865 89
all 28866
imp 28867 89
imp 28868 89
all 28869
imp 28870 89
imp 5450 6319
all 28872
all 28873
all 28874
imp 28875 5488
imp 28876 89
imp 28877 89
imp 253 28878
imp 28879 89
imp 28880 89
imp 237 28881
imp 28882 89
imp 28883 89
all 28884
imp 28885 89
imp 28886 89
all 28887
imp 28888 89
imp 28889 89
all 28890
imp 28891 89
imp 28892 89
all 28893
imp 28894 89
imp 3437 27256
= 26932 1533
imp 28897 89
all 28898
imp 28899 89
imp 28900 89
imp 26931 28901
imp 28902 89
imp 23654 28903
imp 28904 89
imp 28896 28905
imp 28906 89
= 42 889
imp 28907 28908
imp 28895 28909
imp 28871 28910
imp 26870 28911
imp 28823 28912
imp 28821 28913
imp 6258 28914
imp 6255 28915
= 5860 2686
imp 28917 89
all 28918
imp 28919 89
+ 132 2281
= 28921 13414
= 24577 6624
imp 28923 89
all 28924
imp 28925 89
+ 6629 3164
= 132 28927
imp 28928 89
all 28929
imp 28930 89
imp 28931 89
imp 28926 28932
imp 28933 89
= 6324 6639
imp 28935 89
all 28936
imp 28937 89
+ 6644 2686
= 17 28939
imp 28940 89
all 28941
imp 28942 89
imp 28943 89
imp 28938 28944
imp 28945 89
imp 28946 89
imp 28934 28947
imp 28948 89
imp 28949 89
imp 6621 28950
imp 28951 89
imp 28952 89
imp 253 28953
imp 28954 89
imp 28955 89
imp 237 28956
imp 28957 89
imp 28958 89
all 28959
imp 28960 89
imp 28961 89
all 28962
imp 28963 89
imp 28964 89
all 28965
imp 28966 89
imp 28967 89
all 28968
imp 28969 89
= 939 1265
imp 28971 89
all 28972
imp 28973 89
+ 1270 260
= 17 28975
imp 28976 89
all 28977
imp 28978 89
imp 28979 89
imp 28974 28980
imp 28981 89
imp 28982 89
imp 1477 28983
imp 28984 89
imp 28985 89
imp 8644 28986
imp 28987 89
imp 28988 89
imp 253 28989
imp 28990 89
imp 28991 89
imp 237 28992
imp 28993 89
imp 28994 89
all 28995
imp 28996 89
imp 28997 89
all 28998
imp 28999 89
imp 29000 89
all 29001
imp 29002 89
imp 29003 89
all 29004
imp 29005 89
imp 15745 27411
= 27084 2032
imp 29008 89
all 29009
imp 29010 89
imp 29011 89
imp 27083 29012
imp 29013 89
imp 5358 29014
imp 29015 89
imp 29007 29016
imp 29017 89
= 8953 896
imp 29018 29019
imp 29006 29020
imp 28970 29021
imp 27006 29022
imp 28922 29023
imp 28920 29024
imp 6484 29025
imp 6481 29026
all 29027
= 6099 3164
imp 29029 89
all 29030
imp 29031 89
+ 283 2686
= 29033 12826
= 27629 6842
imp 29035 89
all 29036
imp 29037 89
+ 6847 4340
= 132 29039
imp 29040 89
all 29041
imp 29042 89
imp 29043 89
imp 29038 29044
imp 29045 89
= 24577 6857
imp 29047 89
all 29048
imp 29049 89
+ 6862 3164
= 17 29051
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
imp 29050 29056
imp 29057 89
imp 29058 89
imp 29046 29059
imp 29060 89
imp 29061 89
imp 6839 29062
imp 29063 89
imp 29064 89
imp 253 29065
imp 29066 89
imp 29067 89
imp 237 29068
imp 29069 89
imp 29070 89
all 29071
imp 29072 89
imp 29073 89
all 29074
imp 29075 89
imp 29076 89
all 29077
imp 29078 89
imp 29079 89
all 29080
imp 29081 89
imp 1599 6755
all 29083
all 29084
all 29085
= 1478 1605
imp 29087 89
all 29088
imp 29089 89
+ 1610 267
= 132 29091
imp 29092 89
all 29093
imp 29094 89
imp 29095 89
imp 29090 29096
imp 29097 89
= 939 1620
imp 29099 89
all 29100
imp 29101 89
+ 1625 260
= 17 29103
imp 29104 89
all 29105
imp 29106 89
imp 29107 89
imp 29102 29108
imp 29109 89
imp 29110 89
imp 29098 29111
imp 29112 89
imp 29113 89
imp 29086 29114
imp 29115 89
imp 29116 89
imp 253 29117
imp 29118 89
imp 29119 89
imp 237 29120
imp 29121 89
imp 29122 89
all 29123
imp 29124 89
imp 29125 89
all 29126
imp 29127 89
imp 29128 89
all 29129
imp 29130 89
imp 29131 89
all 29132
imp 29133 89
= 1 2032
imp 15786 29135
= 27262 2030
imp 29137 89
all 29138
imp 29139 89
imp 29140 89
imp 27261 29141
imp 29142 89
imp 5376 29143
imp 29144 89
imp 29136 29145
imp 29146 89
imp 29147 27274
imp 29134 29148
imp 29082 29149
imp 27159 29150
imp 29034 29151
imp 29032 29152
imp 6702 29153
imp 6699 29154
all 29155
all 29156
= 6324 4340
imp 29158 89
all 29159
imp 29160 89
+ 260 3164
= 29162 13270
= 27830 7028
imp 29164 89
all 29165
imp 29166 89
+ 7033 4338
= 132 29168
imp 29169 89
all 29170
imp 29171 89
imp 29172 89
imp 29167 29173
imp 29174 89
imp 29175 27527
imp 29176 89
imp 29177 89
imp 7025 29178
imp 29179 89
imp 29180 89
imp 253 29181
imp 29182 89
imp 29183 89
imp 237 29184
imp 29185 89
imp 29186 89
all 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
= 1478 2327
imp 29199 89
all 29200
imp 29201 89
+ 2332 267
= 132 29203
imp 29204 89
all 29205
imp 29206 89
imp 29207 89
imp 29202 29208
imp 29209 89
= 939 2343
imp 29211 89
all 29212
imp 29213 89
+ 2348 260
= 17 29215
imp 29216 89
all 29217
imp 29218 89
imp 29219 89
imp 29214 29220
imp 29221 89
imp 29222 89
imp 29210 29223
imp 29224 89
imp 29225 89
imp 6997 29226
imp 29227 89
imp 29228 89
imp 253 29229
imp 29230 89
imp 29231 89
imp 237 29232
imp 29233 89
imp 29234 89
all 29235
imp 29236 89
imp 29237 89
all 29238
imp 29239 89
imp 29240 89
all 29241
imp 29242 89
imp 29243 89
all 29244
imp 29245 89
= 1 2030
imp 15850 29247
= 27417 2281
imp 29249 89
all 29250
imp 29251 89
imp 29252 89
imp 27416 29253
imp 29254 89
imp 5595 29255
imp 29256 89
imp 29248 29257
imp 29258 89
imp 29259 27429
imp 29246 29260
imp 29198 29261
imp 27342 29262
imp 29163 29263
imp 29161 29264
imp 6921 29265
imp 6918 29266
all 29267
all 29268
all 29269
= 24577 4338
imp 29271 89
all 29272
imp 29273 89
+ 267 4340
= 29275 13404
imp 17684 27719
imp 29277 89
imp 29278 89
imp 253 29279
imp 29280 89
imp 29281 89
imp 237 29282
imp 29283 89
imp 29284 89
all 29285
imp 29286 89
imp 29287 89
all 29288
imp 29289 89
imp 29290 89
all 29291
imp 29292 89
imp 29293 89
all 29294
imp 29295 89
imp 7148 2868
imp 29297 89
imp 29298 89
imp 253 29299
imp 29300 89
imp 29301 89
imp 237 29302
imp 29303 89
imp 29304 89
all 29305
imp 29306 89
imp 29307 89
all 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
imp 29313 89
all 29314
imp 29315 89
imp 29316 27617
imp 29296 29317
imp 27498 29318
imp 29276 29319
imp 29274 29320
imp 7105 29321
imp 7102 29322
all 29323
all 29324
all 29325
all 29326
= 27629 4407
imp 29328 89
all 29329
imp 29330 89
+ 295 4338
= 29332 13550
imp 27912 17815
all 29334
all 29335
all 29336
imp 29337 27951
imp 29338 89
imp 29339 89
imp 253 29340
imp 29341 89
imp 29342 89
imp 237 29343
imp 29344 89
imp 29345 89
all 29346
imp 29347 89
imp 29348 89
all 29349
imp 29350 89
imp 29351 89
all 29352
imp 29353 89
imp 29354 89
all 29355
imp 29356 89
imp 17843 27235
imp 29358 89
imp 29359 89
imp 253 29360
imp 29361 89
imp 29362 89
imp 237 29363
imp 29364 89
imp 29365 89
all 29366
imp 29367 89
imp 29368 89
all 29369
imp 29370 89
imp 29371 89
all 29372
imp 29373 89
imp 29374 89
all 29375
imp 29376 89
imp 29377 27811
imp 29357 29378
imp 27687 29379
imp 29333 29380
imp 29331 29381
imp 17795 29382
imp 7237 29383
all 29384
all 29385
all 29386
all 29387
all 29388
= 27830 4476
imp 29390 89
all 29391
imp 29392 89
+ 293 4407
= 29394 13695
imp 28145 27856
all 29396
all 29397
all 29398
imp 29399 28184
imp 29400 89
imp 29401 89
imp 253 29402
imp 29403 89
imp 29404 89
imp 237 29405
imp 29406 89
imp 29407 89
all 29408
imp 29409 89
imp 29410 89
all 29411
imp 29412 89
imp 29413 89
all 29414
imp 29415 89
imp 29416 89
all 29417
imp 29418 89
imp 2685 27856
all 29420
all 29421
all 29422
imp 29423 19436
imp 29424 89
imp 29425 89
imp 253 29426
imp 29427 89
imp 29428 89
imp 237 29429
imp 29430 89
imp 29431 89
all 29432
imp 29433 89
imp 29434 89
all 29435
imp 29436 89
imp 29437 89
all 29438
imp 29439 89
imp 29440 89
all 29441
imp 29442 89
imp 29443 2913
imp 29419 29444
imp 27908 29445
imp 29395 29446
imp 29393 29447
imp 27829 29448
imp 27827 29449
all 29450
all 29451
all 29452
all 29453
all 29454
all 29455
= 28044 5817
imp 29457 89
all 29458
imp 29459 89
+ 267 4476
= 29461 13876
= 255 7240
imp 29463 89
all 29464
imp 29465 89
imp 29466 28089
all 29467
all 29468
all 29469
s 6717
* 29471 117
s 29472
= 2341 29473
imp 29474 89
all 29475
imp 29476 89
* 1 29473
+ 29478 293
= 132 29479
imp 29480 89
all 29481
imp 29482 89
imp 29483 89
imp 29477 29484
imp 29485 89
* 29471 5
s 29487
= 1465 29488
imp 29489 89
all 29490
imp 29491 89
* 1 29488
+ 29493 295
= 17 29494
imp 29495 89
all 29496
imp 29497 89
imp 29498 89
imp 29492 29499
imp 29500 89
imp 29501 89
imp 29486 29502
imp 29503 89
imp 29504 89
imp 29470 29505
imp 29506 89
imp 29507 89
imp 253 29508
imp 29509 89
imp 29510 89
imp 237 29511
imp 29512 89
imp 29513 89
all 29514
imp 29515 89
imp 29516 89
all 29517
imp 29518 89
imp 29519 89
all 29520
imp 29521 89
imp 29522 89
all 29523
imp 29524 89
imp 29525 28229
imp 28141 29526
imp 29462 29527
imp 29460 29528
imp 28043 29529
imp 28040 29530
all 29531
all 29532
all 29533
all 29534
all 29535
all 29536
all 29537
spec 28409 2032 28679
spec 29538 17 29539
spec 29456 293 29540
spec 29389 295 29541
spec 29327 1206 29542
spec 29270 894 29543
spec 29157 5 29544
spec 29028 1 29545
spec 28916 267 29546
mp 6030 29547 4245
mp 6033 29548 4245
= 5799 2030
imp 29550 89
all 29551
imp 29552 89
spec 28700 2032 28701
= 5860 1533
imp 29555 89
all 29556
imp 29557 89
imp 29558 89
= 6099 5
imp 29560 89
all 29561
imp 29562 89
imp 29563 89
= 8 2281
imp 29565 89
all 29566
imp 29567 89
imp 29564 29568
spec 2935 2032 4245
spec 29569 1204 29570
mp 29559 29571 4245
mp 29553 29554 29572
= 2032 1204
subst 27411 1204 2032 4245 28720
mp 29574 4245 29575
intro 29576
mp 24131 29573 29577
mp 28817 29549 29578
= 28822 1
+ 2032 17
+ 2030 117
= 1 29582
+ 1 2030
= 6263 29584
spec 15 2032 4245
spec 29585 17 29586
refl 29581
law 29588
subst 29583 29581 28812 29587 29589
subst 29580 29581 12836 4245 29590
mp 28813 29579 29591
mp 26810 29592 4245
mp 28811 29593 4245
mp 26567 29594 4245
mp 28763 29595 4245
subst 26695 293 13089 28745 29596
+ 293 117
= 7 29598
imp 29599 89
all 29600
imp 29601 89
+ 267 132
= 1 26660
+ 1 295
= 3544 29605
spec 15 267 4245
spec 29606 132 29607
refl 29603
law 29609
subst 29604 29603 17145 29608 29610
s 17351
+ 29612 1
= 29613 5
imp 29614 89
all 29615
imp 29616 89
+ 5 267
= 1 13010
spec 29606 5 29607
refl 26694
law 29621
subst 29619 26694 29618 29620 29622
= 3544 295
imp 29624 89
all 29625
imp 29626 89
= 956 17
imp 29628 89
all 29629
imp 29630 89
= 939 117
imp 29632 89
all 29633
imp 29634 89
= 29613 140
imp 29636 89
all 29637
imp 29638 89
imp 4301 29639
imp 29635 29640
= 1478 132
imp 29642 89
all 29643
imp 29644 89
s 13028
+ 29646 1
= 29647 9197
imp 29648 89
all 29649
imp 29650 89
imp 113 29651
imp 29645 29652
all 29653
= 1465 117
imp 29655 89
all 29656
imp 29657 89
s 13010
+ 29659 1
= 29660 140
imp 29661 89
all 29662
imp 29663 89
imp 113 29664
imp 29658 29665
all 29666
all 29667
spec 1695 132 4245
spec 29668 5 29669
spec 29654 267 29670
spec 29641 267 29671
imp 7398 89
imp 29631 29673
imp 28875 7905
imp 29675 89
imp 29676 89
imp 253 29677
imp 29678 89
imp 29679 89
imp 237 29680
imp 29681 89
imp 29682 89
all 29683
imp 29684 89
imp 29685 89
all 29686
imp 29687 89
imp 29688 89
all 29689
imp 29690 89
imp 29691 89
all 29692
imp 29693 89
imp 29635 25554
imp 29695 89
imp 29694 29696
imp 26926 29697
imp 29645 29698
= 1465 283
imp 29700 89
all 29701
imp 29702 89
imp 11604 16054
imp 29704 89
imp 29705 89
imp 253 29706
imp 29707 89
imp 29708 89
imp 237 29709
imp 29710 89
imp 29711 89
all 29712
imp 29713 89
imp 29714 89
all 29715
imp 29716 89
imp 29717 89
all 29718
imp 29719 89
imp 29720 89
all 29721
imp 29722 89
= 1478 17
imp 29724 89
all 29725
imp 29726 89
imp 29727 25568
imp 29728 89
imp 8664 29729
imp 29723 29730
imp 29703 29731
all 29732
= 2341 260
imp 29734 89
all 29735
imp 29736 89
imp 16168 3343
imp 29738 89
imp 29739 89
imp 24538 29740
imp 29741 89
imp 29742 89
imp 253 29743
imp 29744 89
imp 29745 89
imp 237 29746
imp 29747 89
imp 29748 89
all 29749
imp 29750 89
imp 29751 89
all 29752
imp 29753 89
imp 29754 89
all 29755
imp 29756 89
imp 29757 89
all 29758
imp 29759 89
imp 29086 1637
imp 29761 89
imp 29762 89
imp 253 29763
imp 29764 89
imp 29765 89
imp 237 29766
imp 29767 89
imp 29768 89
all 29769
imp 29770 89
imp 29771 89
all 29772
imp 29773 89
imp 29774 89
all 29775
imp 29776 89
imp 29777 89
all 29778
imp 29779 89
imp 25581 1666
imp 29781 89
imp 29780 29782
imp 29760 29783
imp 29737 29784
all 29785
all 29786
= 2324 267
imp 29788 89
all 29789
imp 29790 89
imp 24647 17387
imp 29792 89
imp 29793 89
imp 253 29794
imp 29795 89
imp 29796 89
imp 237 29797
imp 29798 89
imp 29799 89
all 29800
imp 29801 89
imp 29802 89
all 29803
imp 29804 89
imp 29805 89
all 29806
imp 29807 89
imp 29808 89
all 29809
imp 29810 89
imp 21113 1668
imp 29811 29812
imp 29791 29813
all 29814
all 29815
all 29816
= 956 295
imp 29818 89
all 29819
imp 29820 89
imp 1203 7144
all 29822
all 29823
all 29824
imp 29825 1494
imp 29826 89
imp 29827 89
imp 253 29828
imp 29829 89
imp 29830 89
imp 237 29831
imp 29832 89
imp 29833 89
all 29834
imp 29835 89
imp 29836 89
all 29837
imp 29838 89
imp 29839 89
all 29840
imp 29841 89
imp 29842 89
all 29843
imp 29844 89
imp 17779 1668
imp 29845 29846
imp 29821 29847
all 29848
all 29849
all 29850
all 29851
imp 1203 17815
all 29853
all 29854
all 29855
imp 29856 1494
imp 29857 89
imp 29858 89
imp 253 29859
imp 29860 89
imp 29861 89
imp 237 29862
imp 29863 89
imp 29864 89
all 29865
imp 29866 89
imp 29867 89
all 29868
imp 29869 89
imp 29870 89
all 29871
imp 29872 89
imp 29873 89
all 29874
imp 29875 89
imp 1599 17815
all 29877
all 29878
all 29879
imp 29880 1637
imp 29881 89
imp 29882 89
imp 253 29883
imp 29884 89
imp 29885 89
imp 237 29886
imp 29887 89
imp 29888 89
all 29889
imp 29890 89
imp 29891 89
all 29892
imp 29893 89
imp 29894 89
all 29895
imp 29896 89
imp 29897 89
all 29898
imp 29899 89
imp 29900 1668
imp 29876 29901
imp 1532 29902
all 29903
all 29904
all 29905
all 29906
all 29907
+ 17906 1535
s 29909
+ 29910 1
= 29911 302
imp 29912 89
all 29913
imp 29914 89
+ 307 29909
= 267 29916
imp 29917 89
all 29918
imp 29919 89
imp 29920 89
imp 29915 29921
imp 29922 89
imp 29923 17938
imp 29924 89
imp 292 29925
imp 276 29926
imp 1203 29927
all 29928
all 29929
all 29930
imp 29931 1494
imp 29932 89
imp 29933 89
imp 253 29934
imp 29935 89
imp 29936 89
imp 237 29937
imp 29938 89
imp 29939 89
all 29940
imp 29941 89
imp 29942 89
all 29943
imp 29944 89
imp 29945 89
all 29946
imp 29947 89
imp 29948 89
all 29949
imp 29950 89
imp 1599 29927
all 29952
all 29953
all 29954
imp 29955 1637
imp 29956 89
imp 29957 89
imp 253 29958
imp 29959 89
imp 29960 89
imp 237 29961
imp 29962 89
imp 29963 89
all 29964
imp 29965 89
imp 29966 89
all 29967
imp 29968 89
imp 29969 89
all 29970
imp 29971 89
imp 29972 89
all 29973
imp 29974 89
imp 29975 1668
imp 29951 29976
imp 1532 29977
all 29978
all 29979
all 29980
all 29981
all 29982
all 29983
imp 6255 29984
spec 1679 2281 4245
spec 29985 2030 29986
mp 6030 29987 4245
spec 29908 17 29988
spec 29852 283 29989
spec 29817 132 29990
spec 29787 117 29991
spec 29733 5 29992
spec 29699 1 29993
s 20964
+ 29995 1
= 29996 28822
imp 29997 89
all 29998
imp 29999 89
s 26694
+ 30001 1
= 30002 9197
imp 30003 89
all 30004
imp 30005 89
imp 30006 29645
s 26670
+ 30008 1
= 30009 18
imp 30010 89
all 30011
imp 30012 89
imp 30013 25581
all 30014
spec 1150 283 4245
spec 30015 17 30016
spec 30007 2032 30017
+ 267 2281
s 30019
+ 30020 1
= 30021 5
imp 30022 89
all 30023
imp 30024 89
= 28728 1
= 3777 1
subst 29583 29581 12836 4245 29589
subst 30027 29581 28812 29587 30028
subst 30026 12836 28812 30029 4245
subst 28726 28727 28812 30030 28736
= 7 26957
imp 30032 89
all 30033
imp 30034 89
+ 2032 283
+ 283 2032
spec 29585 283 29586
+ 2281 267
s 30039
+ 30040 1
= 30041 5
imp 30042 89
all 30043
imp 30044 89
= 2951 260
imp 30046 89
all 30047
imp 30048 89
= 3549 5
imp 30050 89
all 30051
imp 30052 89
+ 2030 5
= 30041 30054
imp 30055 89
all 30056
imp 30057 89
imp 30053 30058
imp 24298 30059
+ 2686 17
s 30061
+ 30062 1
+ 2281 5
= 30063 30064
imp 30065 89
all 30066
imp 30067 89
imp 113 30068
imp 24450 30069
all 30070
= 24577 117
imp 30072 89
all 30073
imp 30074 89
+ 3164 17
s 30076
+ 30077 1
= 30078 140
imp 30079 89
all 30080
imp 30081 89
imp 113 30082
imp 30075 30083
all 30084
all 30085
spec 1695 2032 4245
spec 30086 1533 30087
spec 30071 283 30088
spec 30060 283 30089
mp 24193 30090 4245
spec 97 283 4245
mp 30049 30091 30092
subst 30045 28727 26811 28733 30093
subst 30035 30036 30037 30038 30094
subst 30025 26811 28812 30031 30095
mp 30000 30018 30096
mp 29635 29994 30097
mp 26742 30098 4245
mp 26567 30099 4245
mp 29631 4245 4245
intro 30101
intro 30102
mp 29674 30100 30103
intro 30104
dne 30105
mp 29631 29672 30106
spec 97 267 4245
mp 29627 30107 30108
subst 29617 29618 26694 29623 30109
subst 29602 17145 29603 29611 30110
subst 26693 26694 13089 29597 30111
mp 26666 26686 30112
mp 25826 4245 30113
intro 30114
gen 30115
mp 26569 4245 30116
intro 30117
dne 30118
mp 26659 4245 30119
intro 30120
gen 30121
mp 26572 26655 30122
intro 30123
dne 30124
mp 26543 4245 30125
intro 30126
gen 30127
mp 26494 26539 30128
intro 30129
dne 30130
mp 26484 4245 30131
intro 30132
= 132 889
imp 2889 30134
= 956 267
imp 30136 89
all 30137
imp 30138 89
+ 2634 283
= 30140 896
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
imp 30139 30145
imp 30146 89
imp 2895 30147
imp 30148 89
imp 30135 30149
imp 30150 89
imp 3564 9214
= 25046 894
imp 30153 89
all 30154
imp 30155 89
imp 30156 89
imp 25045 30157
imp 30158 89
imp 3981 30159
imp 30160 89
imp 30152 30161
imp 30162 89
imp 30163 196
= 25007 21357
imp 30165 89
all 30166
imp 30167 89
imp 30168 89
all 30169
imp 30170 89
+ 1206 69
= 30172 2660
imp 30173 89
all 30174
imp 30175 89
imp 30176 89
all 30177
imp 30178 89
imp 1118 15714
= 1121 1206
imp 30181 89
all 30182
imp 30183 89
imp 30184 89
imp 530 30185
imp 30186 89
imp 378 30187
imp 30188 89
imp 30180 30189
imp 30190 89
imp 30191 196
all 30192
imp 382 30193
imp 30179 30194
+ 1204 69
= 30196 1955
imp 30197 89
all 30198
imp 30199 89
imp 30200 89
all 30201
imp 30202 89
imp 1118 27078
= 1121 1204
imp 30205 89
all 30206
imp 30207 89
imp 30208 89
imp 530 30209
imp 30210 89
imp 378 30211
imp 30212 89
imp 30204 30213
imp 30214 89
imp 30215 1119
all 30216
imp 191 30217
imp 30203 30218
all 30219
spec 1980 889 4245
spec 30220 0 30221
spec 30195 260 30222
= 7541 13081
imp 30224 89
all 30225
imp 30226 89
imp 30227 89
all 30228
imp 30229 89
= 293 283
imp 30231 89
imp 16375 30232
imp 16904 20685
imp 30234 89
imp 30235 89
imp 253 30236
imp 30237 89
imp 30238 89
imp 237 30239
imp 30240 89
imp 30241 89
all 30242
imp 30243 89
imp 30244 89
all 30245
imp 30246 89
imp 30247 89
all 30248
imp 30249 89
imp 30250 89
all 30251
imp 30252 89
= 5398 5284
imp 30254 89
all 30255
imp 30256 89
+ 5289 1533
= 132 30258
imp 30259 89
all 30260
imp 30261 89
imp 30262 89
imp 30257 30263
imp 30264 89
= 5281 5300
imp 30266 89
all 30267
imp 30268 89
+ 5305 1204
= 17 30270
imp 30271 89
all 30272
imp 30273 89
imp 30274 89
imp 30269 30275
imp 30276 89
imp 30277 89
imp 30265 30278
imp 30279 89
imp 30280 89
imp 16904 30281
imp 30282 89
imp 30283 89
imp 253 30284
imp 30285 89
imp 30286 89
imp 237 30287
imp 30288 89
imp 30289 89
all 30290
imp 30291 89
imp 30292 89
all 30293
imp 30294 89
imp 30295 89
all 30296
imp 30297 89
imp 30298 89
all 30299
imp 30300 89
= 5637 5220
imp 30302 89
all 30303
imp 30304 89
+ 5225 2032
= 132 30306
imp 30307 89
all 30308
imp 30309 89
imp 30310 89
imp 30305 30311
imp 30312 89
= 5398 5235
imp 30314 89
all 30315
imp 30316 89
+ 5240 1533
= 17 30318
imp 30319 89
all 30320
imp 30321 89
imp 30322 89
imp 30317 30323
imp 30324 89
imp 30325 89
imp 30313 30326
imp 30327 89
imp 30328 89
imp 16962 30329
imp 30330 89
imp 30331 89
imp 253 30332
imp 30333 89
imp 30334 89
imp 237 30335
imp 30336 89
imp 30337 89
all 30338
imp 30339 89
imp 30340 89
all 30341
imp 30342 89
imp 30343 89
all 30344
imp 30345 89
imp 30346 89
all 30347
imp 30348 89
imp 20744 16987
imp 30350 89
imp 30351 89
imp 16962 30352
imp 30353 89
imp 30354 89
imp 253 30355
imp 30356 89
imp 30357 89
imp 237 30358
imp 30359 89
imp 30360 89
all 30361
imp 30362 89
imp 30363 89
all 30364
imp 30365 89
imp 30366 89
all 30367
imp 30368 89
imp 30369 89
all 30370
imp 30371 89
= 896 267
imp 30373 24929
imp 30374 89
imp 30372 30375
imp 30349 30376
= 5860 5519
imp 30378 89
all 30379
imp 30380 89
+ 5524 2030
= 132 30382
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
imp 30381 30387
imp 30388 89
= 5637 5534
imp 30390 89
all 30391
imp 30392 89
+ 5539 2032
= 17 30394
imp 30395 89
all 30396
imp 30397 89
imp 30398 89
imp 30393 30399
imp 30400 89
imp 30401 89
imp 30389 30402
imp 30403 89
imp 30404 89
imp 17091 30405
imp 30406 89
imp 30407 89
imp 253 30408
imp 30409 89
imp 30410 89
imp 237 30411
imp 30412 89
imp 30413 89
all 30414
imp 30415 89
imp 30416 89
all 30417
imp 30418 89
imp 30419 89
all 30420
imp 30421 89
imp 30422 89
all 30423
imp 30424 89
= 894 5
imp 8883 89
imp 30426 30427
imp 30428 89
imp 17126 30429
imp 30425 30430
all 30431
= 6099 5720
imp 30433 89
all 30434
imp 30435 89
+ 5725 2281
= 132 30437
imp 30438 89
all 30439
imp 30440 89
imp 30441 89
imp 30436 30442
imp 30443 89
imp 30444 15227
imp 30445 89
imp 30446 89
imp 17218 30447
imp 30448 89
imp 30449 89
imp 253 30450
imp 30451 89
imp 30452 89
imp 237 30453
imp 30454 89
imp 30455 89
all 30456
imp 30457 89
imp 30458 89
all 30459
imp 30460 89
imp 30461 89
all 30462
imp 30463 89
imp 30464 89
all 30465
imp 30466 89
= 1206 5
imp 30468 1517
imp 30469 89
imp 17238 30470
imp 30467 30471
all 30472
all 30473
imp 17318 16089
imp 30475 89
imp 30476 89
imp 253 30477
imp 30478 89
imp 30479 89
imp 237 30480
imp 30481 89
imp 30482 89
all 30483
imp 30484 89
imp 30485 89
all 30486
imp 30487 89
imp 30488 89
all 30489
imp 30490 89
imp 30491 89
all 30492
imp 30493 89
imp 17338 1519
imp 30494 30495
all 30496
all 30497
all 30498
imp 8644 1494
imp 30500 89
imp 30501 89
imp 253 30502
imp 30503 89
imp 30504 89
imp 237 30505
imp 30506 89
imp 30507 89
all 30508
imp 30509 89
imp 30510 89
all 30511
imp 30512 89
imp 30513 89
all 30514
imp 30515 89
imp 30516 89
all 30517
imp 30518 89
imp 8664 1519
imp 30519 30520
all 30521
all 30522
all 30523
all 30524
+ 6718 1207
s 30526
+ 30527 1
= 30528 302
imp 30529 89
all 30530
imp 30531 89
+ 307 30526
= 267 30533
imp 30534 89
all 30535
imp 30536 89
imp 30537 89
imp 30532 30538
imp 30539 89
imp 30540 6751
imp 30541 89
imp 292 30542
imp 276 30543
imp 1203 30544
all 30545
all 30546
all 30547
imp 30548 1494
imp 30549 89
imp 30550 89
imp 253 30551
imp 30552 89
imp 30553 89
imp 237 30554
imp 30555 89
imp 30556 89
all 30557
imp 30558 89
imp 30559 89
all 30560
imp 30561 89
imp 30562 89
all 30563
imp 30564 89
imp 30565 89
all 30566
imp 30567 89
imp 30548 1282
imp 30569 89
imp 30570 89
imp 253 30571
imp 30572 89
imp 30573 89
imp 237 30574
imp 30575 89
imp 30576 89
all 30577
imp 30578 89
imp 30579 89
all 30580
imp 30581 89
imp 30582 89
all 30583
imp 30584 89
imp 30585 89
all 30586
imp 30587 89
imp 30588 1519
imp 30568 30589
all 30590
all 30591
all 30592
all 30593
all 30594
spec 1527 1533 4245
spec 30595 1204 30596
spec 30525 896 30597
spec 30499 889 30598
spec 30474 293 30599
spec 30432 260 30600
spec 30377 283 30601
imp 8823 5632
all 30603
all 30604
all 30605
= 5637 8829
imp 30607 89
all 30608
imp 30609 89
+ 8834 2032
= 132 30611
imp 30612 89
all 30613
imp 30614 89
imp 30615 89
imp 30610 30616
imp 30617 89
= 5398 8844
imp 30619 89
all 30620
imp 30621 89
+ 8849 1533
= 17 30623
imp 30624 89
all 30625
imp 30626 89
imp 30627 89
imp 30622 30628
imp 30629 89
imp 30630 89
imp 30618 30631
imp 30632 89
imp 30633 89
imp 30606 30634
imp 30635 89
imp 30636 89
imp 253 30637
imp 30638 89
imp 30639 89
imp 237 30640
imp 30641 89
imp 30642 89
all 30643
imp 30644 89
imp 30645 89
all 30646
imp 30647 89
imp 30648 89
all 30649
imp 30650 89
imp 30651 89
all 30652
imp 30653 89
subst 30654 1206 896 4245 4245
mp 30301 30602 30655
mp 30253 30656 4245
mp 16375 4245 4245
intro 30658
intro 30659
mp 30233 30657 30660
intro 30661
dne 30662
subst 9214 889 260 30663 9216
spec 2667 260 4245
subst 30230 260 889 30664 30665
mp 30171 30223 30666
imp 30372 3981
imp 17126 378
all 30669
imp 26567 378
all 30671
all 30672
+ 6282 897
s 30674
+ 30675 1
= 30676 302
imp 30677 89
all 30678
imp 30679 89
+ 307 30674
= 267 30681
imp 30682 89
all 30683
imp 30684 89
imp 30685 89
imp 30680 30686
imp 30687 89
imp 30688 6315
imp 30689 89
imp 292 30690
imp 276 30691
imp 893 30692
all 30693
all 30694
all 30695
imp 30696 975
imp 30697 89
imp 30698 89
imp 253 30699
imp 30700 89
imp 30701 89
imp 237 30702
imp 30703 89
imp 30704 89
all 30705
imp 30706 89
imp 30707 89
all 30708
imp 30709 89
imp 30710 89
all 30711
imp 30712 89
imp 30713 89
all 30714
imp 30715 89
imp 30716 378
all 30717
all 30718
all 30719
imp 5588 30720
spec 1435 1533 4245
spec 30721 1204 30722
mp 5369 30723 4245
spec 30673 896 30724
spec 30670 260 30725
spec 30668 283 30726
mp 30253 30727 4245
mp 2895 30667 30728
spec 30164 132 30729
mp 30151 30730 4245
refl 132
law 30732
subst 3386 132 0 30731 30733
= 0 117
imp 30735 89
= 2 132
imp 30737 89
all 30738
imp 30739 89
spec 24918 117 24919
spec 102 117 4245
mp 30740 30741 30742
= 174 17
imp 30744 89
all 30745
imp 30746 89
spec 186 5 4245
= 3549 17
imp 30749 89
all 30750
imp 30751 89
imp 25834 1665
imp 8823 30753
imp 113 7398
imp 1661 30755
all 30756
spec 130 6 4245
spec 30757 260 30758
spec 30754 5 30759
imp 23759 89
imp 23855 30761
= 708 1206
imp 30763 89
all 30764
imp 30765 89
imp 5450 5632
all 30767
all 30768
all 30769
imp 30770 5488
imp 30771 89
imp 30772 89
imp 253 30773
imp 30774 89
imp 30775 89
imp 237 30776
imp 30777 89
imp 30778 89
all 30779
imp 30780 89
imp 30781 89
all 30782
imp 30783 89
imp 30784 89
all 30785
imp 30786 89
imp 30787 89
all 30788
imp 30789 89
imp 8823 2933
imp 30791 89
imp 30372 30792
imp 30790 30793
imp 30766 30794
imp 17126 1668
imp 21703 30796
imp 25621 30797
all 30798
= 939 1533
imp 30800 89
all 30801
imp 30802 89
imp 26722 5927
imp 30804 89
imp 30805 89
imp 253 30806
imp 30807 89
imp 30808 89
imp 237 30809
imp 30810 89
imp 30811 89
all 30812
imp 30813 89
imp 30814 89
all 30815
imp 30816 89
imp 30817 89
all 30818
imp 30819 89
imp 30820 89
all 30821
imp 30822 89
imp 29631 1666
imp 30824 89
imp 17238 30825
imp 30823 30826
imp 30803 30827
all 30828
all 30829
= 1478 2032
imp 30831 89
all 30832
imp 30833 89
imp 17338 1668
imp 11523 30835
imp 30834 30836
all 30837
all 30838
all 30839
= 956 2030
imp 30841 89
all 30842
imp 30843 89
imp 17431 1668
imp 30519 30845
imp 30844 30846
all 30847
all 30848
all 30849
all 30850
imp 1203 6755
all 30852
all 30853
all 30854
imp 30855 1494
imp 30856 89
imp 30857 89
imp 253 30858
imp 30859 89
imp 30860 89
imp 237 30861
imp 30862 89
imp 30863 89
all 30864
imp 30865 89
imp 30866 89
all 30867
imp 30868 89
imp 30869 89
all 30870
imp 30871 89
imp 30872 89
all 30873
imp 30874 89
imp 29780 1668
imp 30875 30876
imp 1532 30877
all 30878
all 30879
all 30880
all 30881
all 30882
+ 6932 1535
s 30884
+ 30885 1
= 30886 302
imp 30887 89
all 30888
imp 30889 89
+ 307 30884
= 267 30891
imp 30892 89
all 30893
imp 30894 89
imp 30895 89
imp 30890 30896
imp 30897 89
imp 30898 6965
imp 30899 89
imp 292 30900
imp 276 30901
imp 1203 30902
all 30903
all 30904
all 30905
imp 30906 1494
imp 30907 89
imp 30908 89
imp 253 30909
imp 30910 89
imp 30911 89
imp 237 30912
imp 30913 89
imp 30914 89
all 30915
imp 30916 89
imp 30917 89
all 30918
imp 30919 89
imp 30920 89
all 30921
imp 30922 89
imp 30923 89
all 30924
imp 30925 89
imp 1599 30902
all 30927
all 30928
all 30929
imp 30930 1637
imp 30931 89
imp 30932 89
imp 253 30933
imp 30934 89
imp 30935 89
imp 237 30936
imp 30937 89
imp 30938 89
all 30939
imp 30940 89
imp 30941 89
all 30942
imp 30943 89
imp 30944 89
all 30945
imp 30946 89
imp 30947 89
all 30948
imp 30949 89
imp 30950 1668
imp 30926 30951
imp 1532 30952
all 30953
all 30954
all 30955
all 30956
all 30957
all 30958
imp 5588 30959
spec 1679 1533 4245
spec 30960 1204 30961
mp 5369 30962 4245
spec 30883 896 30963
spec 30851 17 30964
spec 30840 5 30965
spec 30830 1 30966
spec 30799 260 30967
spec 30795 283 30968
+ 17 894
= 30970 15436
= 5298 1204
imp 30972 89
all 30973
imp 30974 89
= 4765 2186
imp 30976 27261
imp 30975 30977
= 5281 17
imp 30979 89
all 30980
imp 30981 89
= 13 15418
imp 30983 27416
imp 30982 30984
all 30985
spec 1702 896 4245
spec 30986 894 30987
spec 30978 17 30988
imp 18674 89
imp 18108 89
= 5298 5
imp 30992 89
all 30993
imp 30994 89
imp 30991 30995
imp 16687 30996
spec 215 896 4245
spec 30997 894 30998
imp 23788 89
= 5281 5
imp 31001 89
all 31002
imp 31003 89
imp 31004 89
imp 31005 18086
spec 2935 894 4245
spec 31006 896 31007
mp 31000 31008 4245
mp 5354 30999 31009
subst 15714 896 894 4245 18129
mp 23329 4245 31011
intro 31012
mp 30990 31010 31013
mp 25611 30989 31014
+ 117 1206
= 31016 1
+ 894 17
+ 1206 117
= 1 31019
spec 4766 17 4767
refl 31018
law 31022
subst 31020 31018 30970 31021 31023
subst 31017 31018 15436 4245 31024
mp 30971 31015 31025
mp 1203 30969 31026
mp 4469 31027 4245
mp 30253 31028 4245
mp 23855 4245 4245
intro 31030
intro 31031
mp 30762 31029 31032
intro 31033
dne 31034
mp 23855 30760 31035
= 267 1
imp 31037 25834
spec 115 260 4245
spec 31038 5 31039
= 117 295
imp 2889 31041
= 708 267
imp 31043 89
all 31044
imp 31045 89
+ 2634 132
= 31047 293
imp 31048 89
all 31049
imp 31050 89
imp 31051 89
imp 31046 31052
imp 31053 89
imp 2895 31054
imp 31055 89
imp 31042 31056
imp 31057 89
imp 5397 19396
imp 31059 89
imp 31060 89
imp 253 31061
imp 31062 89
imp 31063 89
imp 237 31064
imp 31065 89
imp 31066 89
all 31067
imp 31068 89
imp 31069 89
all 31070
imp 31071 89
imp 31072 89
all 31073
imp 31074 89
imp 31075 89
all 31076
imp 31077 89
= 31016 2186
imp 16962 20760
imp 31080 89
imp 31081 89
imp 253 31082
imp 31083 89
imp 31084 89
imp 237 31085
imp 31086 89
imp 31087 89
all 31088
imp 31089 89
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
all 31097
imp 31098 89
imp 5636 19553
imp 31100 89
imp 31101 89
imp 253 31102
imp 31103 89
imp 31104 89
imp 237 31105
imp 31106 89
imp 31107 89
all 31108
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 31113 89
all 31114
imp 31115 89
imp 31116 89
all 31117
imp 31118 89
imp 3564 23982
= 25046 889
imp 31121 89
all 31122
imp 31123 89
imp 31124 89
imp 25045 31125
imp 31126 89
imp 3981 31127
imp 31128 89
imp 31120 31129
imp 31130 89
= 42 267
imp 31131 31132
imp 30790 31133
imp 31119 31134
imp 31099 31135
imp 31079 31136
imp 30975 31137
imp 5591 31138
imp 5588 31139
= 5281 1533
imp 31141 89
all 31142
imp 31143 89
+ 132 1204
= 31145 15418
= 3207 5534
imp 31147 89
all 31148
imp 31149 89
+ 5539 894
= 17 31151
imp 31152 89
all 31153
imp 31154 89
imp 31155 89
imp 31150 31156
imp 31157 89
imp 31158 89
imp 20820 31159
imp 31160 89
imp 31161 89
imp 17091 31162
imp 31163 89
imp 31164 89
imp 253 31165
imp 31166 89
imp 31167 89
imp 237 31168
imp 31169 89
imp 31170 89
all 31171
imp 31172 89
imp 31173 89
all 31174
imp 31175 89
imp 31176 89
all 31177
imp 31178 89
imp 31179 89
all 31180
imp 31181 89
imp 5859 19695
imp 31183 89
imp 31184 89
imp 253 31185
imp 31186 89
imp 31187 89
imp 237 31188
imp 31189 89
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
all 31200
imp 31201 89
imp 21683 28986
imp 31203 89
imp 31204 89
imp 253 31205
imp 31206 89
imp 31207 89
imp 237 31208
imp 31209 89
imp 31210 89
all 31211
imp 31212 89
imp 31213 89
all 31214
imp 31215 89
imp 31216 89
all 31217
imp 31218 89
imp 31219 89
all 31220
imp 31221 89
imp 16141 24093
= 7 293
imp 31224 89
all 31225
imp 31226 89
+ 2507 5
= 31228 896
imp 31229 89
all 31230
imp 31231 89
imp 31232 89
imp 31227 31233
imp 31234 89
imp 3427 31235
imp 31236 89
imp 31223 31237
imp 31238 89
= 8953 295
imp 31239 31240
imp 31222 31241
imp 31202 31242
imp 31182 31243
imp 31146 31244
imp 31144 31245
imp 5794 31246
imp 5791 31247
all 31248
imp 26722 29114
imp 31250 89
imp 31251 89
imp 253 31252
imp 31253 89
imp 31254 89
imp 237 31255
imp 31256 89
imp 31257 89
all 31258
imp 31259 89
imp 31260 89
all 31261
imp 31262 89
imp 31263 89
all 31264
imp 31265 89
imp 31266 89
all 31267
imp 31268 89
imp 16236 9214
= 7 889
imp 31271 89
all 31272
imp 31273 89
+ 7491 5
= 31275 894
imp 31276 89
all 31277
imp 31278 89
imp 31279 89
imp 31274 31280
imp 31281 89
imp 26702 31282
imp 31283 89
imp 31270 31284
imp 31285 89
= 42 293
imp 31286 31287
imp 31269 31288
imp 26762 31289
imp 26810 31290
imp 26812 31291
imp 26816 31292
imp 6033 31293
imp 6030 31294
all 31295
all 31296
= 1465 6197
imp 31298 89
all 31299
imp 31300 89
+ 6202 295
= 17 31302
imp 31303 89
all 31304
imp 31305 89
imp 31306 89
imp 31301 31307
imp 31308 89
imp 31309 89
imp 19979 31310
imp 31311 89
imp 31312 89
imp 6323 31313
imp 31314 89
imp 31315 89
imp 253 31316
imp 31317 89
imp 31318 89
imp 237 31319
imp 31320 89
imp 31321 89
all 31322
imp 31323 89
imp 31324 89
all 31325
imp 31326 89
imp 31327 89
all 31328
imp 31329 89
imp 31330 89
all 31331
imp 31332 89
imp 11503 29226
imp 31334 89
imp 31335 89
imp 253 31336
imp 31337 89
imp 31338 89
imp 237 31339
imp 31340 89
imp 31341 89
all 31342
imp 31343 89
imp 31344 89
all 31345
imp 31346 89
imp 31347 89
all 31348
imp 31349 89
imp 31350 89
all 31351
imp 31352 89
imp 26943 28908
imp 31353 31354
imp 31333 31355
imp 26870 31356
imp 26822 31357
imp 26820 31358
imp 6258 31359
imp 6255 31360
all 31361
all 31362
all 31363
= 2341 6407
imp 31365 89
all 31366
imp 31367 89
+ 6412 293
= 132 31369
imp 31370 89
all 31371
imp 31372 89
imp 31373 89
imp 31368 31374
imp 31375 89
= 1465 6422
imp 31377 89
all 31378
imp 31379 89
+ 6427 295
= 17 31381
imp 31382 89
all 31383
imp 31384 89
imp 31385 89
imp 31380 31386
imp 31387 89
imp 31388 89
imp 31376 31389
imp 31390 89
imp 31391 89
imp 6541 31392
imp 31393 89
imp 31394 89
imp 253 31395
imp 31396 89
imp 31397 89
imp 237 31398
imp 31399 89
imp 31400 89
all 31401
imp 31402 89
imp 31403 89
all 31404
imp 31405 89
imp 31406 89
all 31407
imp 31408 89
imp 31409 89
all 31410
imp 31411 89
imp 11604 2868
imp 31413 89
imp 31414 89
imp 253 31415
imp 31416 89
imp 31417 89
imp 237 31418
imp 31419 89
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
all 31424
imp 31425 89
imp 31426 89
all 31427
imp 31428 89
imp 31429 89
all 31430
imp 31431 89
imp 15745 2890
= 27084 283
imp 31434 89
all 31435
imp 31436 89
imp 31437 89
imp 27083 31438
imp 31439 89
imp 5358 31440
imp 31441 89
imp 31433 31442
imp 31443 89
= 42 896
imp 31444 31445
imp 31432 31446
imp 31412 31447
imp 27006 31448
imp 26958 31449
imp 26956 31450
imp 6484 31451
imp 6481 31452
all 31453
all 31454
all 31455
all 31456
= 2324 6422
imp 31458 89
all 31459
imp 31460 89
+ 6427 889
= 17 31462
imp 31463 89
all 31464
imp 31465 89
imp 31466 89
imp 31461 31467
imp 31468 89
imp 31469 89
imp 27123 31470
imp 31471 89
imp 31472 89
imp 17518 31473
imp 31474 89
imp 31475 89
imp 253 31476
imp 31477 89
imp 31478 89
imp 237 31479
imp 31480 89
imp 31481 89
all 31482
imp 31483 89
imp 31484 89
all 31485
imp 31486 89
imp 31487 89
all 31488
imp 31489 89
imp 31490 89
all 31491
imp 31492 89
= 2341 6624
imp 31494 89
all 31495
imp 31496 89
+ 6629 293
= 132 31498
imp 31499 89
all 31500
imp 31501 89
imp 31502 89
imp 31497 31503
imp 31504 89
= 1465 6639
imp 31506 89
all 31507
imp 31508 89
+ 6644 295
= 17 31510
imp 31511 89
all 31512
imp 31513 89
imp 31514 89
imp 31509 31515
imp 31516 89
imp 31517 89
imp 31505 31518
imp 31519 89
imp 31520 89
imp 6759 31521
imp 31522 89
imp 31523 89
imp 253 31524
imp 31525 89
imp 31526 89
imp 237 31527
imp 31528 89
imp 31529 89
all 31530
imp 31531 89
imp 31532 89
all 31533
imp 31534 89
imp 31535 89
all 31536
imp 31537 89
imp 31538 89
all 31539
imp 31540 89
imp 15786 2890
= 27262 283
imp 31543 89
all 31544
imp 31545 89
imp 31546 89
imp 27261 31547
imp 31548 89
imp 5376 31549
imp 31550 89
imp 31542 31551
imp 31552 89
imp 31553 27274
imp 27255 31554
imp 31541 31555
imp 31493 31556
imp 27111 31557
imp 27109 31558
imp 6702 31559
imp 6699 31560
all 31561
all 31562
all 31563
all 31564
all 31565
= 2729 6624
imp 31567 89
all 31568
imp 31569 89
+ 6629 896
= 132 31571
imp 31572 89
all 31573
imp 31574 89
imp 31575 89
imp 31570 31576
imp 31577 89
= 2324 6639
imp 31579 89
all 31580
imp 31581 89
+ 6644 889
= 17 31583
imp 31584 89
all 31585
imp 31586 89
imp 31587 89
imp 31582 31588
imp 31589 89
imp 31590 89
imp 31578 31591
imp 31592 89
imp 31593 89
imp 27294 31594
imp 31595 89
imp 31596 89
imp 253 31597
imp 31598 89
imp 31599 89
imp 237 31600
imp 31601 89
imp 31602 89
all 31603
imp 31604 89
imp 31605 89
all 31606
imp 31607 89
imp 31608 89
all 31609
imp 31610 89
imp 31611 89
all 31612
imp 31613 89
= 2341 6842
imp 31615 89
all 31616
imp 31617 89
+ 6847 293
= 132 31619
imp 31620 89
all 31621
imp 31622 89
imp 31623 89
imp 31618 31624
imp 31625 89
imp 31626 27367
imp 31627 89
imp 31628 89
imp 24595 31629
imp 31630 89
imp 31631 89
imp 253 31632
imp 31633 89
imp 31634 89
imp 237 31635
imp 31636 89
imp 31637 89
all 31638
imp 31639 89
imp 31640 89
all 31641
imp 31642 89
imp 31643 89
all 31644
imp 31645 89
imp 31646 89
all 31647
imp 31648 89
imp 27410 2913
imp 31649 31650
imp 31614 31651
imp 27290 31652
imp 27288 31653
imp 6921 31654
imp 6918 31655
all 31656
all 31657
all 31658
all 31659
all 31660
all 31661
+ 267 3164
= 31663 13404
= 2729 6842
imp 31665 89
all 31666
imp 31667 89
+ 6847 896
= 132 31669
imp 31670 89
all 31671
imp 31672 89
imp 31673 89
imp 31668 31674
imp 31675 89
= 2324 6857
imp 31677 89
all 31678
imp 31679 89
+ 6862 889
= 17 31681
imp 31682 89
all 31683
imp 31684 89
imp 31685 89
imp 31680 31686
imp 31687 89
imp 31688 89
imp 31676 31689
imp 31690 89
imp 31691 89
imp 27450 31692
imp 31693 89
imp 31694 89
imp 253 31695
imp 31696 89
imp 31697 89
imp 237 31698
imp 31699 89
imp 31700 89
all 31701
imp 31702 89
imp 31703 89
all 31704
imp 31705 89
imp 31706 89
all 31707
imp 31708 89
imp 31709 89
all 31710
imp 31711 89
imp 29316 2913
imp 27550 31713
imp 31712 31714
imp 31664 31715
imp 27444 31716
imp 7105 31717
imp 7102 31718
all 31719
all 31720
all 31721
all 31722
all 31723
all 31724
all 31725
= 27629 293
imp 31727 89
all 31728
imp 31729 89
= 2680 13550
= 2729 7028
imp 31732 89
all 31733
imp 31734 89
+ 7033 896
= 132 31736
imp 31737 89
all 31738
imp 31739 89
imp 31740 89
imp 31735 31741
imp 31742 89
imp 31743 27664
imp 31744 89
imp 31745 89
imp 27639 31746
imp 31747 89
imp 31748 89
imp 253 31749
imp 31750 89
imp 31751 89
imp 237 31752
imp 31753 89
imp 31754 89
all 31755
imp 31756 89
imp 31757 89
all 31758
imp 31759 89
imp 31760 89
all 31761
imp 31762 89
imp 31763 89
all 31764
imp 31765 89
imp 17843 2816
imp 31767 89
imp 31768 89
imp 253 31769
imp 31770 89
imp 31771 89
imp 237 31772
imp 31773 89
imp 31774 89
all 31775
imp 31776 89
imp 31777 89
all 31778
imp 31779 89
imp 31780 89
all 31781
imp 31782 89
imp 31783 89
all 31784
imp 31785 89
imp 17867 2868
imp 31787 89
imp 31788 89
imp 253 31789
imp 31790 89
imp 31791 89
imp 237 31792
imp 31793 89
imp 31794 89
all 31795
imp 31796 89
imp 31797 89
all 31798
imp 31799 89
imp 31800 89
all 31801
imp 31802 89
imp 31803 89
all 31804
imp 31805 89
imp 31806 2913
imp 31786 31807
imp 31766 31808
imp 31731 31809
imp 31730 31810
imp 17795 31811
imp 7237 31812
all 31813
all 31814
all 31815
all 31816
all 31817
all 31818
all 31819
all 31820
imp 29423 2764
imp 31822 89
imp 31823 89
imp 253 31824
imp 31825 89
imp 31826 89
imp 237 31827
imp 31828 89
imp 31829 89
all 31830
imp 31831 89
imp 31832 89
all 31833
imp 31834 89
imp 31835 89
all 31836
imp 31837 89
imp 31838 89
all 31839
imp 31840 89
imp 2447 27856
all 31842
all 31843
all 31844
imp 31845 2816
imp 31846 89
imp 31847 89
imp 253 31848
imp 31849 89
imp 31850 89
imp 237 31851
imp 31852 89
imp 31853 89
all 31854
imp 31855 89
imp 31856 89
all 31857
imp 31858 89
imp 31859 89
all 31860
imp 31861 89
imp 31862 89
all 31863
imp 31864 89
imp 2384 27856
all 31866
all 31867
all 31868
imp 31869 2868
imp 31870 89
imp 31871 89
imp 253 31872
imp 31873 89
imp 31874 89
imp 237 31875
imp 31876 89
imp 31877 89
all 31878
imp 31879 89
imp 31880 89
all 31881
imp 31882 89
imp 31883 89
all 31884
imp 31885 89
imp 31886 89
all 31887
imp 31888 89
imp 31889 2913
imp 31865 31890
imp 31841 31891
imp 2681 31892
imp 2679 31893
imp 27829 31894
imp 27827 31895
all 31896
all 31897
all 31898
all 31899
all 31900
all 31901
all 31902
all 31903
all 31904
= 28041 2674
+ 28052 2688
s 31907
+ 31908 1
= 31909 302
imp 31910 89
all 31911
imp 31912 89
+ 307 31907
= 267 31914
imp 31915 89
all 31916
imp 31917 89
imp 31918 89
imp 31913 31919
imp 31920 89
imp 31921 28085
imp 31922 89
imp 292 31923
imp 276 31924
imp 2685 31925
all 31926
all 31927
all 31928
imp 31929 2764
imp 31930 89
imp 31931 89
imp 253 31932
imp 31933 89
imp 31934 89
imp 237 31935
imp 31936 89
imp 31937 89
all 31938
imp 31939 89
imp 31940 89
all 31941
imp 31942 89
imp 31943 89
all 31944
imp 31945 89
imp 31946 89
all 31947
imp 31948 89
imp 2447 31925
all 31950
all 31951
all 31952
imp 31953 2816
imp 31954 89
imp 31955 89
imp 253 31956
imp 31957 89
imp 31958 89
imp 237 31959
imp 31960 89
imp 31961 89
all 31962
imp 31963 89
imp 31964 89
all 31965
imp 31966 89
imp 31967 89
all 31968
imp 31969 89
imp 31970 89
all 31971
imp 31972 89
imp 2384 31925
all 31974
all 31975
all 31976
imp 31977 2868
imp 31978 89
imp 31979 89
imp 253 31980
imp 31981 89
imp 31982 89
imp 237 31983
imp 31984 89
imp 31985 89
all 31986
imp 31987 89
imp 31988 89
all 31989
imp 31990 89
imp 31991 89
all 31992
imp 31993 89
imp 31994 89
all 31995
imp 31996 89
imp 31997 2913
imp 31973 31998
imp 31949 31999
imp 2681 32000
imp 2679 32001
imp 31906 32002
imp 28040 32003
all 32004
all 32005
all 32006
all 32007
all 32008
all 32009
all 32010
all 32011
all 32012
all 32013
spec 2931 1533 4245
spec 32014 1204 32015
spec 31905 896 32016
spec 31821 894 32017
spec 31726 17 32018
spec 31662 260 32019
spec 31566 283 32020
spec 31457 295 32021
spec 31364 267 32022
spec 31297 5 32023
spec 31249 1 32024
spec 31140 117 32025
mp 5369 32026 4245
mp 5372 32027 4245
mp 25611 32028 31014
mp 30971 32029 31025
mp 30253 32030 4245
mp 31078 32031 4245
mp 4469 32032 4245
mp 31058 32033 4245
= 17 42
subst 2890 117 0 4245 18126
+ 0 17
= 1 32037
+ 0 5
spec 3 5 4245
refl 32039
law 32041
subst 32038 32039 5 32040 32042
subst 32035 0 117 32036 32043
subst 1516 140 260 32034 32044
subst 1119 5 260 32045 26318
mp 25377 31040 32046
mp 30752 31036 32047
mp 30747 30748 32048
intro 32049
subst 196 0 117 4245 14697
mp 3367 32050 32051
intro 32052
mp 30736 30743 32053
subst 1915 0 132 30734 32054
mp 26484 4245 32055
intro 32056
mp 26491 30133 32057
intro 32058
dne 32059
mp 26484 4245 32060
intro 32061
= 894 198
imp 32063 89
all 32064
spec 489 896 4245
mp 5358 32066 4245
+ 295 260
= 7 32068
imp 32069 89
all 32070
imp 32071 89
+ 1206 132
= 12649 26660
imp 28907 27256
= 5281 889
imp 32076 89
all 32077
imp 32078 89
+ 1533 897
+ 1533 7995
= 32080 32081
imp 32082 89
all 32083
imp 32084 89
imp 32085 89
all 32086
imp 32087 89
+ 2032 69
+ 2032 70
= 32089 32090
imp 32091 89
all 32092
imp 32093 89
imp 32094 89
all 32095
imp 32096 89
imp 1118 27411
= 1121 2032
imp 32099 89
all 32100
imp 32101 89
imp 32102 89
imp 530 32103
imp 32104 89
imp 378 32105
imp 32106 89
imp 32098 32107
imp 32108 89
imp 32109 27411
all 32110
imp 26530 32111
imp 32097 32112
+ 2030 69
= 32114 1955
imp 32115 89
all 32116
imp 32117 89
imp 32118 89
all 32119
imp 32120 89
imp 1118 29135
= 1121 2030
imp 32123 89
all 32124
imp 32125 89
imp 32126 89
imp 530 32127
imp 32128 89
imp 378 32129
imp 32130 89
imp 32122 32131
imp 32132 89
imp 32133 1119
all 32134
imp 191 32135
imp 32121 32136
all 32137
spec 1980 1206 4245
spec 32138 1206 32139
spec 32113 293 32140
+ 17 8147
= 32142 10314
imp 32143 89
all 32144
imp 32145 89
imp 32146 89
all 32147
imp 32148 89
spec 2945 293 4245
spec 32149 1206 32150
mp 32088 32141 32151
= 5298 293
imp 32153 89
all 32154
imp 32155 89
imp 32156 89
imp 32079 32157
= 6099 2032
imp 32159 89
all 32160
imp 32161 89
imp 26834 5987
imp 32163 89
imp 32164 89
imp 17318 32165
imp 32166 89
imp 32167 89
imp 253 32168
imp 32169 89
imp 32170 89
imp 237 32171
imp 32172 89
imp 32173 89
all 32174
imp 32175 89
imp 32176 89
all 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
imp 32182 89
all 32183
imp 32184 89
= 5398 896
imp 32186 89
all 32187
imp 32188 89
imp 32189 31005
imp 32190 89
imp 32185 32191
imp 28871 32192
imp 32162 32193
= 6324 2030
imp 32195 89
all 32196
imp 32197 89
= 5637 17
imp 32199 89
all 32200
imp 32201 89
imp 26530 89
imp 32202 32203
imp 32204 89
imp 17431 32205
imp 28970 32206
imp 32198 32207
all 32208
= 24577 2281
imp 32210 89
all 32211
imp 32212 89
= 1478 6857
imp 32214 89
all 32215
imp 32216 89
+ 6862 267
= 17 32218
imp 32219 89
all 32220
imp 32221 89
imp 32222 89
imp 32217 32223
imp 32224 89
imp 32225 89
imp 29046 32226
imp 32227 89
imp 32228 89
imp 6839 32229
imp 32230 89
imp 32231 89
imp 253 32232
imp 32233 89
imp 32234 89
imp 237 32235
imp 32236 89
imp 32237 89
all 32238
imp 32239 89
imp 32240 89
all 32241
imp 32242 89
imp 32243 89
all 32244
imp 32245 89
imp 32246 89
all 32247
imp 32248 89
= 5860 17
imp 32250 89
all 32251
imp 32252 89
imp 32253 1666
imp 32254 89
imp 17538 32255
imp 32249 32256
imp 32213 32257
all 32258
all 32259
= 27629 2686
imp 32261 89
all 32262
imp 32263 89
= 1465 7028
imp 32265 89
all 32266
imp 32267 89
+ 7033 295
= 132 32269
imp 32270 89
all 32271
imp 32272 89
imp 32273 89
imp 32268 32274
imp 32275 89
= 1478 7043
imp 32277 89
all 32278
imp 32279 89
+ 7048 267
= 17 32281
imp 32282 89
all 32283
imp 32284 89
imp 32285 89
imp 32280 32286
imp 32287 89
imp 32288 89
imp 32276 32289
imp 32290 89
imp 32291 89
imp 7025 32292
imp 32293 89
imp 32294 89
imp 253 32295
imp 32296 89
imp 32297 89
imp 237 32298
imp 32299 89
imp 32300 89
all 32301
imp 32302 89
imp 32303 89
all 32304
imp 32305 89
imp 32306 89
all 32307
imp 32308 89
imp 32309 89
all 32310
imp 32311 89
imp 27294 6656
imp 32313 89
imp 32314 89
imp 253 32315
imp 32316 89
imp 32317 89
imp 237 32318
imp 32319 89
imp 32320 89
all 32321
imp 32322 89
imp 32323 89
all 32324
imp 32325 89
imp 32326 89
all 32327
imp 32328 89
imp 32329 89
all 32330
imp 32331 89
imp 32332 1668
imp 32312 32333
imp 32264 32334
all 32335
all 32336
all 32337
= 956 3164
imp 32339 89
all 32340
imp 32341 89
imp 27450 6874
imp 32343 89
imp 32344 89
imp 253 32345
imp 32346 89
imp 32347 89
imp 237 32348
imp 32349 89
imp 32350 89
all 32351
imp 32352 89
imp 32353 89
all 32354
imp 32355 89
imp 32356 89
all 32357
imp 32358 89
imp 32359 89
all 32360
imp 32361 89
imp 32362 1668
imp 29845 32363
imp 32342 32364
all 32365
all 32366
all 32367
all 32368
spec 29908 1204 29988
spec 32369 2032 32370
spec 32338 1206 32371
spec 32260 894 32372
spec 32209 293 32373
spec 32194 295 32374
mp 29558 32375 4245
mp 28811 32376 4245
mp 26810 32377 4245
mp 32079 4245 4245
intro 32379
intro 32380
mp 32158 32378 32381
intro 32382
dne 32383
mp 32079 32152 32384
spec 32075 267 32385
mp 28763 32386 4245
refl 267
law 32388
subst 23868 267 1206 32387 32389
refl 1206
law 32391
subst 27256 1206 267 32390 32392
subst 32074 267 1206 32393 29610
+ 1533 260
s 32395
+ 32396 1
= 32397 5
imp 32398 89
all 32399
imp 32400 89
s 1697
+ 32402 1
= 32403 889
imp 32404 89
all 32405
imp 32406 89
+ 1204 283
s 32408
+ 32409 1
= 32410 32402
imp 32411 89
all 32412
imp 32413 89
s 3133
= 32397 32415
imp 32416 89
all 32417
imp 32418 89
+ 32415 1
= 32420 5
imp 32421 89
all 32422
imp 32423 89
imp 32424 32401
imp 32419 32425
+ 2032 267
s 32427
+ 32428 1
= 32429 17
imp 32430 89
all 32431
imp 32432 89
= 32429 5
imp 32434 89
all 32435
imp 32436 89
imp 113 32437
imp 32433 32438
all 32439
s 16777
s 32073
spec 130 32442 4245
spec 32440 32441 32443
spec 32426 293 32444
+ 32408 1
= 32446 1697
imp 32447 89
all 32448
imp 32449 89
+ 32395 1
= 32451 5
imp 32452 89
all 32453
imp 32454 89
= 32397 6
imp 32456 89
all 32457
imp 32458 89
imp 32455 32459
spec 180 32073 4245
spec 32460 16777 32461
= 32446 32408
imp 32463 89
all 32464
imp 32465 89
= 32451 32395
imp 32467 89
all 32468
imp 32469 89
imp 32455 32455
imp 32470 32471
+ 32427 1
= 32473 17
imp 32474 89
all 32475
imp 32476 89
= 32473 5
imp 32478 89
all 32479
imp 32480 89
imp 113 32481
imp 32477 32482
all 32483
spec 130 32073 4245
spec 32484 32073 32485
spec 32472 16777 32486
= 32073 32073
= 32408 1
imp 32489 32455
spec 115 32073 4245
spec 32490 32073 32491
refl 32073
law 32493
mp 32488 32492 32494
mp 32466 32487 32495
+ 17 17
+ 32497 1
= 32498 1697
imp 32499 89
all 32500
imp 32501 89
= 32446 32497
imp 32503 89
all 32504
imp 32505 89
+ 117 117
= 32451 32507
imp 32508 89
all 32509
imp 32510 89
+ 32507 1
= 32512 5
imp 32513 89
all 32514
imp 32515 89
imp 32516 32455
imp 32511 32517
+ 5 5
spec 32484 32519 32485
spec 32518 16777 32520
= 5799 117
imp 32522 89
all 32523
imp 32524 89
= 2951 5
imp 32526 89
all 32527
imp 32528 89
= 32451 140
imp 32530 89
all 32531
imp 32532 89
imp 32529 32533
imp 32525 32534
= 6038 132
imp 32536 89
all 32537
imp 32538 89
+ 29581 1
= 32540 9197
imp 32541 89
all 32542
imp 32543 89
imp 113 32544
imp 32539 32545
all 32546
= 6263 117
imp 32548 89
all 32549
imp 32550 89
+ 2030 17
+ 32552 1
= 32553 140
imp 32554 89
all 32555
imp 32556 89
imp 113 32557
imp 32551 32558
all 32559
all 32560
spec 149 1206 4245
spec 32561 5 32562
spec 32547 132 32563
spec 32535 5 32564
= 6489 132
imp 32566 89
all 32567
imp 32568 89
imp 29694 32525
imp 28871 32570
imp 32569 32571
imp 6255 32572
= 6707 283
imp 32574 89
all 32575
imp 32576 89
imp 8664 26508
imp 28970 32578
imp 32577 32579
imp 6481 32580
all 32581
+ 3164 1
= 32583 260
imp 32584 89
all 32585
imp 32586 89
= 6263 17
imp 32588 89
all 32589
imp 32590 89
imp 29780 32591
imp 32249 32592
imp 32587 32593
imp 6699 32594
all 32595
all 32596
+ 4340 1
= 32598 267
imp 32599 89
all 32600
imp 32601 89
imp 21113 3027
imp 32312 32603
imp 32602 32604
imp 6918 32605
all 32606
all 32607
all 32608
+ 4338 1
= 32610 283
imp 32611 89
all 32612
imp 32613 89
= 1465 17687
imp 32615 89
all 32616
imp 32617 89
+ 17692 295
= 132 32619
imp 32620 89
all 32621
imp 32622 89
imp 32623 89
imp 32618 32624
imp 32625 89
= 1478 17702
imp 32627 89
all 32628
imp 32629 89
+ 17707 267
= 17 32631
imp 32632 89
all 32633
imp 32634 89
imp 32635 89
imp 32630 32636
imp 32637 89
imp 32638 89
imp 32626 32639
imp 32640 89
imp 32641 89
imp 17684 32642
imp 32643 89
imp 32644 89
imp 253 32645
imp 32646 89
imp 32647 89
imp 237 32648
imp 32649 89
imp 32650 89
all 32651
imp 32652 89
imp 32653 89
all 32654
imp 32655 89
imp 32656 89
all 32657
imp 32658 89
imp 32659 89
all 32660
imp 32661 89
imp 29825 1282
imp 32663 89
imp 32664 89
imp 253 32665
imp 32666 89
imp 32667 89
imp 237 32668
imp 32669 89
imp 32670 89
all 32671
imp 32672 89
imp 32673 89
all 32674
imp 32675 89
imp 32676 89
all 32677
imp 32678 89
imp 32679 89
all 32680
imp 32681 89
imp 32682 3027
imp 32662 32683
imp 32614 32684
imp 7102 32685
all 32686
all 32687
all 32688
all 32689
imp 29880 2983
imp 32691 89
imp 32692 89
imp 253 32693
imp 32694 89
imp 32695 89
imp 237 32696
imp 32697 89
imp 32698 89
all 32699
imp 32700 89
imp 32701 89
all 32702
imp 32703 89
imp 32704 89
all 32705
imp 32706 89
imp 32707 89
all 32708
imp 32709 89
imp 29856 1282
imp 32711 89
imp 32712 89
imp 253 32713
imp 32714 89
imp 32715 89
imp 237 32716
imp 32717 89
imp 32718 89
all 32719
imp 32720 89
imp 32721 89
all 32722
imp 32723 89
imp 32724 89
all 32725
imp 32726 89
imp 32727 89
all 32728
imp 32729 89
imp 32730 3027
imp 32710 32731
imp 2955 32732
imp 7237 32733
all 32734
all 32735
all 32736
all 32737
all 32738
imp 29955 2983
imp 32740 89
imp 32741 89
imp 253 32742
imp 32743 89
imp 32744 89
imp 237 32745
imp 32746 89
imp 32747 89
all 32748
imp 32749 89
imp 32750 89
all 32751
imp 32752 89
imp 32753 89
all 32754
imp 32755 89
imp 32756 89
all 32757
imp 32758 89
imp 29931 1282
imp 32760 89
imp 32761 89
imp 253 32762
imp 32763 89
imp 32764 89
imp 237 32765
imp 32766 89
imp 32767 89
all 32768
imp 32769 89
imp 32770 89
all 32771
imp 32772 89
imp 32773 89
all 32774
imp 32775 89
imp 32776 89
all 32777
imp 32778 89
imp 32779 3027
imp 32759 32780
imp 2955 32781
imp 27827 32782
all 32783
all 32784
all 32785
all 32786
all 32787
all 32788
spec 3038 2281 4245
spec 32789 2030 32790
spec 32739 2032 32791
spec 32690 17 32792
spec 32609 1206 32793
spec 32597 894 32794
spec 32582 5 32795
spec 32573 1 32796
mp 6030 32797 4245
= 5860 254
imp 32799 89
all 32800
imp 32801 89
= 6099 6
imp 32803 89
all 32804
imp 32805 89
= 6489 5
imp 32807 89
all 32808
imp 32809 89
imp 32806 32810
spec 405 2032 4245
spec 32811 17 32812
subst 29563 1204 173 4245 4245
mp 32802 32813 32814
mp 32551 32798 32815
mp 28811 32816 4245
mp 26567 32817 4245
mp 16693 32565 32818
= 2951 117
imp 32820 89
all 32821
imp 32822 89
= 3549 132
imp 32824 89
all 32825
imp 32826 89
imp 29694 32823
imp 26926 32828
imp 32827 32829
imp 6255 32830
= 3544 283
imp 32832 89
all 32833
imp 32834 89
imp 8664 30752
imp 29723 32836
imp 32835 32837
imp 6481 32838
all 32839
= 4297 260
imp 32841 89
all 32842
imp 32843 89
= 3544 17
imp 32845 89
all 32846
imp 32847 89
imp 29780 32848
imp 29760 32849
imp 32844 32850
imp 6699 32851
all 32852
all 32853
= 3428 267
imp 32855 89
all 32856
imp 32857 89
imp 29811 32603
imp 32858 32859
imp 6918 32860
all 32861
all 32862
all 32863
= 9098 283
imp 32865 89
all 32866
imp 32867 89
imp 24713 9717
imp 32869 89
imp 32870 89
imp 253 32871
imp 32872 89
imp 32873 89
imp 237 32874
imp 32875 89
imp 32876 89
all 32877
imp 32878 89
imp 32879 89
all 32880
imp 32881 89
imp 32882 89
all 32883
imp 32884 89
imp 32885 89
all 32886
imp 32887 89
imp 32888 32683
imp 32868 32889
imp 7102 32890
all 32891
all 32892
all 32893
all 32894
spec 32739 283 32791
spec 32895 17 32896
spec 32864 132 32897
spec 32854 117 32898
spec 32840 5 32899
spec 32831 1 32900
mp 6030 32901 4245
= 939 254
imp 32903 89
all 32904
imp 32905 89
= 1478 6
imp 32907 89
all 32908
imp 32909 89
imp 32910 30053
spec 405 283 4245
spec 32911 17 32912
= 28730 3777
imp 32914 27796
imp 26820 32915
= 13 13414
= 7 2030
imp 32918 89
all 32919
imp 32920 89
imp 32917 32921
imp 32253 32922
all 32923
spec 1702 1204 4245
spec 32924 1533 32925
spec 32916 283 32926
mp 26816 32927 28724
mp 26812 32928 28737
subst 25585 1204 173 4245 32929
mp 32906 32913 32930
mp 32823 32902 32931
mp 26742 32932 4245
mp 26567 32933 4245
mp 7404 32819 32934
mp 32506 32521 32935
= 32519 16777
= 32497 1
imp 32938 32516
spec 115 32519 4245
spec 32939 16777 32940
= 1 1697
= 1697 1
* 4896 5
* 4896 17
= 32945 1
+ 239 239
+ 16784 16784
= 32948 1
+ 5 239
+ 17 16784
= 32951 25
spec 56 5 4245
refl 32950
law 32954
subst 32952 239 5 32953 32955
+ 1 16784
= 32948 32957
refl 32947
law 32959
subst 32958 239 5 32953 32960
subst 32949 32950 32519 32956 32961
spec 4940 5 4947
subst 32946 32947 32519 32962 32963
* 1 17
= 1697 32965
refl 16777
law 32967
subst 32966 221 4896 5057 32968
subst 32943 32944 32519 32964 32969
subst 32942 16777 32519 32970 32968
mp 32937 32941 32971
mp 32502 32936 32972
mp 32450 32496 32973
mp 32450 32462 32974
mp 32414 32445 32975
= 16777 293
imp 32977 89
+ 1697 1
= 32979 889
imp 32980 89
all 32981
imp 32982 89
+ 3133 1
= 32984 5
imp 32985 89
all 32986
imp 32987 89
imp 32943 89
imp 32989 32424
imp 32988 32990
spec 215 16777 4245
spec 32991 293 32992
* 2030 1
+ 2299 32994
= 293 32995
* 1 2281
+ 5 32997
= 295 32998
imp 32999 89
imp 32996 33000
imp 1000 6094
all 33002
all 33003
all 33004
= 5281 1012
imp 33006 89
all 33007
imp 33008 89
+ 1017 1204
= 132 33010
imp 33011 89
all 33012
imp 33013 89
imp 33014 89
imp 33009 33015
imp 33016 89
= 5298 1031
imp 33018 89
all 33019
imp 33020 89
+ 1036 1206
= 17 33022
imp 33023 89
all 33024
imp 33025 89
imp 33026 89
imp 33021 33027
imp 33028 89
imp 33029 89
imp 33017 33030
imp 33031 89
imp 33032 89
imp 33005 33033
imp 33034 89
imp 33035 89
imp 253 33036
imp 33037 89
imp 33038 89
imp 237 33039
imp 33040 89
imp 33041 89
all 33042
imp 33043 89
imp 33044 89
all 33045
imp 33046 89
imp 33047 89
all 33048
imp 33049 89
imp 33050 89
all 33051
imp 33052 89
= 255 2325
imp 33054 89
all 33055
imp 33056 89
imp 33057 6319
all 33058
all 33059
all 33060
s 1464
* 33062 117
s 33063
= 5398 33064
imp 33065 89
all 33066
imp 33067 89
* 1 33064
+ 33069 1533
= 132 33070
imp 33071 89
all 33072
imp 33073 89
imp 33074 89
imp 33068 33075
imp 33076 89
* 33062 5
s 33078
= 956 33079
imp 33080 89
all 33081
imp 33082 89
* 1 33079
+ 33084 283
= 17 33085
imp 33086 89
all 33087
imp 33088 89
imp 33089 89
imp 33083 33090
imp 33091 89
imp 33092 89
imp 33077 33093
imp 33094 89
imp 33095 89
imp 33061 33096
imp 33097 89
imp 33098 89
imp 253 33099
imp 33100 89
imp 33101 89
imp 237 33102
imp 33103 89
imp 33104 89
all 33105
imp 33106 89
imp 33107 89
all 33108
imp 33109 89
imp 33110 89
all 33111
imp 33112 89
imp 33113 89
all 33114
imp 33115 89
= 889 2689
= 1 2705
imp 33118 89
imp 33117 33119
imp 33120 89
imp 33116 33121
imp 28895 33122
imp 3043 6537
all 33124
all 33125
all 33126
imp 33127 3082
imp 33128 89
imp 33129 89
imp 253 33130
imp 33131 89
imp 33132 89
imp 237 33133
imp 33134 89
imp 33135 89
all 33136
imp 33137 89
imp 33138 89
all 33139
imp 33140 89
imp 33141 89
all 33142
imp 33143 89
imp 33144 89
all 33145
imp 33146 89
* 117 3164
* 2686 17
+ 33148 33149
= 5 33150
+ 117 3165
= 1 33152
imp 33153 89
imp 33151 33154
imp 33155 89
imp 33147 33156
imp 30519 33157
all 33158
imp 29086 5927
imp 33160 89
imp 33161 89
imp 253 33162
imp 33163 89
imp 33164 89
imp 237 33165
imp 33166 89
imp 33167 89
all 33168
imp 33169 89
imp 33170 89
all 33171
imp 33172 89
imp 33173 89
all 33174
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
= 255 2452
imp 33180 89
all 33181
imp 33182 89
imp 33183 6755
all 33184
all 33185
all 33186
s 996
* 33188 117
s 33189
= 939 33190
imp 33191 89
all 33192
imp 33193 89
* 1 33190
+ 33195 260
= 132 33196
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
imp 33194 33201
imp 33202 89
* 33188 5
s 33204
= 956 33205
imp 33206 89
all 33207
imp 33208 89
* 1 33205
+ 33210 283
= 17 33211
imp 33212 89
all 33213
imp 33214 89
imp 33215 89
imp 33209 33216
imp 33217 89
imp 33218 89
imp 33203 33219
imp 33220 89
imp 33221 89
imp 33187 33222
imp 33223 89
imp 33224 89
imp 253 33225
imp 33226 89
imp 33227 89
imp 237 33228
imp 33229 89
imp 33230 89
all 33231
imp 33232 89
imp 33233 89
all 33234
imp 33235 89
imp 33236 89
all 33237
imp 33238 89
imp 33239 89
all 33240
imp 33241 89
* 132 4340
* 3164 17
+ 33243 33244
= 5 33245
+ 132 9648
= 1 33247
imp 33248 89
imp 33246 33249
imp 33250 89
imp 33242 33251
imp 33179 33252
all 33253
all 33254
= 255 2730
imp 33256 89
all 33257
imp 33258 89
imp 33259 6969
all 33260
all 33261
all 33262
s 2325
* 33264 117
s 33265
= 939 33266
imp 33267 89
all 33268
imp 33269 89
* 1 33266
+ 33271 260
= 132 33272
imp 33273 89
all 33274
imp 33275 89
imp 33276 89
imp 33270 33277
imp 33278 89
* 33264 5
s 33280
= 956 33281
imp 33282 89
all 33283
imp 33284 89
* 1 33281
+ 33286 283
= 17 33287
imp 33288 89
all 33289
imp 33290 89
imp 33291 89
imp 33285 33292
imp 33293 89
imp 33294 89
imp 33279 33295
imp 33296 89
imp 33297 89
imp 33263 33298
imp 33299 89
imp 33300 89
imp 253 33301
imp 33302 89
imp 33303 89
imp 237 33304
imp 33305 89
imp 33306 89
all 33307
imp 33308 89
imp 33309 89
all 33310
imp 33311 89
imp 33312 89
all 33313
imp 33314 89
imp 33315 89
all 33316
imp 33317 89
* 117 4338
* 4340 17
+ 33319 33320
= 5 33321
+ 117 4339
= 1 33323
imp 33324 89
imp 33322 33325
imp 33326 89
imp 33318 33327
imp 7017 33328
all 33329
all 33330
all 33331
imp 3043 7144
all 33333
all 33334
all 33335
imp 33336 3082
imp 33337 89
imp 33338 89
imp 253 33339
imp 33340 89
imp 33341 89
imp 237 33342
imp 33343 89
imp 33344 89
all 33345
imp 33346 89
imp 33347 89
all 33348
imp 33349 89
imp 33350 89
all 33351
imp 33352 89
imp 33353 89
all 33354
imp 33355 89
* 117 4407
* 4338 17
+ 33357 33358
= 5 33359
+ 117 4408
= 1 33361
imp 33362 89
imp 33360 33363
imp 33364 89
imp 33356 33365
imp 29845 33366
all 33367
all 33368
all 33369
all 33370
+ 7241 1207
s 33372
+ 33373 1
= 33374 302
imp 33375 89
all 33376
imp 33377 89
+ 307 33372
= 267 33379
imp 33380 89
all 33381
imp 33382 89
imp 33383 89
imp 33378 33384
imp 33385 89
imp 33386 7273
imp 33387 89
imp 292 33388
imp 276 33389
imp 1203 33390
all 33391
all 33392
all 33393
imp 33394 1494
imp 33395 89
imp 33396 89
imp 253 33397
imp 33398 89
imp 33399 89
imp 237 33400
imp 33401 89
imp 33402 89
all 33403
imp 33404 89
imp 33405 89
all 33406
imp 33407 89
imp 33408 89
all 33409
imp 33410 89
imp 33411 89
all 33412
imp 33413 89
imp 3043 33390
all 33415
all 33416
all 33417
imp 33418 3082
imp 33419 89
imp 33420 89
imp 253 33421
imp 33422 89
imp 33423 89
imp 237 33424
imp 33425 89
imp 33426 89
all 33427
imp 33428 89
imp 33429 89
all 33430
imp 33431 89
imp 33432 89
all 33433
imp 33434 89
imp 33435 89
all 33436
imp 33437 89
* 117 4476
+ 33439 3104
= 5 33440
+ 117 4477
= 1 33442
imp 33443 89
imp 33441 33444
imp 33445 89
imp 33438 33446
imp 33414 33447
all 33448
all 33449
all 33450
all 33451
all 33452
spec 3120 2281 4245
spec 33453 2030 33454
spec 33371 17 33455
spec 33332 5 33456
spec 33255 1 33457
spec 33159 293 33458
spec 33123 295 33459
mp 26567 33460 4245
imp 8823 6319
all 33462
all 33463
all 33464
= 5398 8829
imp 33466 89
all 33467
imp 33468 89
+ 8834 1533
= 132 33470
imp 33471 89
all 33472
imp 33473 89
imp 33474 89
imp 33469 33475
imp 33476 89
= 5281 8844
imp 33478 89
all 33479
imp 33480 89
+ 8849 1204
= 17 33482
imp 33483 89
all 33484
imp 33485 89
imp 33486 89
imp 33481 33487
imp 33488 89
imp 33489 89
imp 33477 33490
imp 33491 89
imp 33492 89
imp 33465 33493
imp 33494 89
imp 33495 89
imp 253 33496
imp 33497 89
imp 33498 89
imp 237 33499
imp 33500 89
imp 33501 89
all 33502
imp 33503 89
imp 33504 89
all 33505
imp 33506 89
imp 33507 89
all 33508
imp 33509 89
imp 33510 89
all 33511
imp 33512 89
subst 33513 1204 173 4245 4245
mp 33053 33461 33514
mp 32996 4245 4245
intro 33516
intro 33517
mp 33001 33515 33518
intro 33519
dne 33520
refl 293
law 33522
subst 24093 293 32995 33521 33523
+ 2687 1
= 33525 2689
imp 33526 89
all 33527
imp 33528 89
= 32979 2687
imp 33530 89
all 33531
imp 33532 89
= 32984 33148
imp 33534 89
all 33535
imp 33536 89
+ 33148 1
= 33538 5
imp 33539 89
all 33540
imp 33541 89
imp 33542 32988
imp 33537 33543
* 221 132
+ 33545 1
= 33546 17
imp 33547 89
all 33548
imp 33549 89
= 33546 5
imp 33551 89
all 33552
imp 33553 89
imp 113 33554
imp 33550 33555
all 33556
spec 130 16777 4245
spec 33557 2299 33558
spec 33544 32995 33559
= 32979 1697
imp 33561 89
all 33562
imp 33563 89
= 32984 3133
imp 33565 89
all 33566
imp 33567 89
imp 32988 32988
imp 33568 33569
spec 33557 16777 33558
spec 33570 2299 33571
= 16777 16777
imp 32943 32988
spec 115 16777 4245
spec 33574 16777 33575
mp 33573 33576 32968
mp 33564 33572 33577
+ 33149 1
= 33579 2687
imp 33580 89
all 33581
imp 33582 89
= 32979 33149
imp 33584 89
all 33585
imp 33586 89
* 3164 117
= 32984 33588
imp 33589 89
all 33590
imp 33591 89
+ 33588 1
= 33593 5
imp 33594 89
all 33595
imp 33596 89
imp 33597 32988
imp 33592 33598
spec 33557 2688 33558
spec 33599 2299 33600
= 25 17
imp 33602 89
all 33603
imp 33604 89
= 32984 9649
imp 33606 89
all 33607
imp 33608 89
imp 126 33609
imp 6255 33610
= 32979 4341
imp 33612 89
all 33613
imp 33614 89
imp 113 33615
imp 6481 33616
all 33617
= 222 117
imp 33619 89
all 33620
imp 33621 89
= 32979 153
imp 33623 89
all 33624
imp 33625 89
imp 113 33626
imp 33622 33627
all 33628
all 33629
spec 162 221 4245
spec 33630 2281 33631
spec 33618 5 33632
spec 33611 5 33633
mp 6030 33634 4245
spec 97 5 4245
mp 33605 33635 33636
mp 33587 33601 33637
= 2688 2299
= 33149 1
imp 33640 33597
spec 115 2688 4245
spec 33641 2299 33642
* 2686 1
* 1 2686
= 33644 33645
spec 66 2281 4245
spec 33646 5 33647
mp 33639 33643 33648
mp 33583 33638 33649
mp 33533 33578 33650
mp 33533 33560 33651
+ 2687 0
+ 33653 1
= 33654 2689
imp 33655 89
all 33656
imp 33657 89
= 33525 33653
imp 33659 89
all 33660
imp 33661 89
+ 33148 0
= 33538 33663
imp 33664 89
all 33665
imp 33666 89
+ 33663 1
= 33668 5
imp 33669 89
all 33670
imp 33671 89
imp 33672 33542
imp 33667 33673
+ 33243 1
= 33675 17
imp 33676 89
all 33677
imp 33678 89
= 33675 5
imp 33680 89
all 33681
imp 33682 89
imp 113 33683
imp 33679 33684
all 33685
+ 2299 0
spec 130 2299 4245
spec 33686 33687 33688
spec 33674 32995 33689
= 2299 33687
= 2687 1
imp 33692 33542
spec 115 2299 4245
spec 33693 33687 33694
= 1 33653
add0 2299
law 33697
refl 33687
law 33699
subst 33696 33687 2299 33698 33700
mp 33691 33695 33701
mp 33662 33690 33702
+ 2689 1
= 33704 2689
imp 33705 89
all 33706
imp 33707 89
= 33668 33150
imp 33709 89
all 33710
imp 33711 89
+ 33150 1
= 33713 5
imp 33714 89
all 33715
imp 33716 89
imp 33717 33672
imp 33712 33718
+ 33243 0
+ 33720 1
= 33721 17
imp 33722 89
all 33723
imp 33724 89
= 33721 5
imp 33726 89
all 33727
imp 33728 89
imp 113 33729
imp 33725 33730
all 33731
spec 130 33687 4245
spec 33732 32995 33733
spec 33719 32995 33734
= 2 2688
imp 33736 89
all 33737
imp 33738 89
= 33525 2687
imp 33740 89
all 33741
imp 33742 89
= 33538 33148
imp 33744 89
all 33745
imp 33746 89
+ 33148 5
= 33668 33748
imp 33749 89
all 33750
imp 33751 89
imp 102 33752
imp 33747 33753
= 33675 33243
imp 33755 89
all 33756
imp 33757 89
+ 33243 17
+ 33759 1
+ 33243 5
= 33760 33761
imp 33762 89
all 33763
imp 33764 89
imp 113 33765
imp 33758 33766
all 33767
* 283 4338
+ 33769 1
= 33770 117
imp 33771 89
all 33772
imp 33773 89
+ 33769 17
+ 33775 1
= 33776 140
imp 33777 89
all 33778
imp 33779 89
imp 113 33780
imp 33774 33781
all 33782
all 33783
spec 149 2299 4245
spec 33784 2299 33785
spec 33768 0 33786
spec 33754 32994 33787
spec 97 2299 4245
mp 33743 33788 33789
spec 102 32994 4245
mp 33739 33790 33791
mp 33658 33735 33792
= 32995 32995
= 2689 1
imp 33795 33717
spec 115 32995 4245
spec 33796 32995 33797
refl 32995
law 33799
mp 33794 33798 33800
mp 33708 33793 33801
mp 33658 33703 33802
mp 33529 33652 33803
subst 32988 32995 293 33524 33804
mp 32983 32993 33805
imp 15844 24202
imp 33807 89
imp 33808 89
imp 16011 33809
imp 33810 89
imp 1098 89
imp 16011 33812
= 1697 889
imp 3367 89
imp 16139 33815
imp 33816 89
imp 33814 33817
imp 33116 33818
imp 28895 33819
imp 6258 33820
imp 6255 33821
imp 16234 3137
imp 33823 89
imp 3134 33824
imp 33147 33825
imp 30519 33826
imp 6484 33827
imp 6481 33828
all 33829
= 33545 5
imp 15845 89
imp 16314 33832
imp 33833 89
imp 33831 33834
imp 33242 33835
imp 33179 33836
imp 6702 33837
imp 6699 33838
all 33839
all 33840
imp 16399 3697
imp 33842 89
imp 3134 33843
imp 33318 33844
imp 7017 33845
imp 6921 33846
imp 6918 33847
all 33848
all 33849
all 33850
imp 16419 3137
imp 33852 89
imp 3134 33853
imp 33356 33854
imp 29845 33855
imp 7105 33856
imp 7102 33857
all 33858
all 33859
all 33860
all 33861
= 7238 2184
imp 16438 3137
imp 33864 89
imp 3134 33865
imp 33438 33866
imp 33414 33867
imp 33863 33868
imp 7237 33869
all 33870
all 33871
all 33872
all 33873
all 33874
spec 3150 2281 4245
spec 33875 2030 33876
spec 33862 17 33877
spec 33851 5 33878
spec 33841 1 33879
spec 33830 293 33880
spec 33822 295 33881
mp 6030 33882 4245
mp 6033 33883 4245
mp 26567 33884 4245
mp 33053 33885 33514
mp 32977 33886 4245
mp 16011 4245 4245
intro 33888
intro 33889
mp 33813 33887 33890
intro 33891
dne 33892
mp 16011 4245 33893
= 198 51
mp 1098 4245 4245
intro 33896
intro 33897
mp 33813 33887 33898
intro 33899
dne 33900
subst 1099 17 0 33901 9090
refl 51
law 33903
subst 33895 0 17 33902 33904
subst 28693 173 51 33905 4245
mp 15844 4245 33906
= 6263 0
imp 33908 89
all 33909
imp 33910 89
spec 1716 2032 4245
subst 32810 17 0 33901 32815
mp 33911 33912 33913
mp 16145 4245 33914
= 2032 1
= 25840 221
subst 27411 1204 51 33906 28720
* 221 51
= 33919 1
= 1 221
refl 221
law 33922
subst 33921 221 4896 5057 33923
* 4896 51
= 33925 1
* 51 51
+ 33927 33927
= 33928 1
+ 51 33927
= 33930 238
spec 56 51 4245
refl 33930
law 33933
subst 33931 33927 51 33932 33934
+ 1 33927
= 33928 33936
refl 33928
law 33938
subst 33937 33927 51 33932 33939
subst 33929 33930 4896 33935 33940
spec 4940 51 4947
subst 33926 33928 4896 33941 33942
= 33919 52
refl 33919
law 33945
subst 33944 221 4896 5057 33946
subst 33920 33925 4896 33943 33947
subst 33920 4896 221 33924 33948
subst 33917 51 1204 33918 33949
subst 30026 12836 221 33950 4245
= 2032 6038
= 2951 0
imp 33953 89
all 33954
imp 33955 89
spec 1716 283 4245
subst 30053 17 0 33901 32931
mp 33956 33957 33958
subst 23575 283 0 33959 25774
+ 2032 0
= 1 33961
+ 1533 0
add0 1533
law 33964
refl 33963
law 33966
subst 33962 33963 1533 33965 33967
subst 33952 0 283 33960 33968
subst 33916 28727 221 33951 33969
mp 15781 33915 33970
intro 33971
mp 24201 33907 33972
intro 33973
mp 33808 33894 33974
intro 33975
mp 33811 4245 33976
intro 33977
mp 32978 33806 33978
mp 32407 32976 33979
subst 32401 293 13089 28745 33980
subst 32072 32073 29603 32394 33981
mp 26666 26686 33982
mp 25826 4245 33983
intro 33984
gen 33985
mp 26569 4245 33986
intro 33987
dne 33988
mp 26659 4245 33989
intro 33990
gen 33991
mp 26572 26655 33992
intro 33993
dne 33994
mp 26543 4245 33995
intro 33996
gen 33997
mp 32065 32067 33998
intro 33999
dne 34000
mp 26484 4245 34001
intro 34002
mp 26489 32062 34003
intro 34004
dne 34005
mp 26484 4245 34006
intro 34007
gen 34008
mp 4471 4245 34009
intro 34010
dne 34011
mp 1684 4245 34012
intro 34013
gen 34014
mp 4474 26480 34015
intro 34016
dne 34017
mp 1147 4245 34018
intro 34019
gen 34020
mp 3431 4245 34021
intro 34022
dne 34023
mp 191 4245 34024
intro 34025
imp 10483 23806
imp 34027 89
imp 34028 89
imp 253 34029
imp 34030 89
imp 34031 89
imp 237 34032
imp 34033 89
imp 34034 89
all 34035
imp 34036 89
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
all 34041
imp 34042 89
imp 34043 89
all 34044
imp 34045 89
= 2729 3210
imp 34047 89
all 34048
imp 34049 89
+ 3215 896
= 132 34051
imp 34052 89
all 34053
imp 34054 89
imp 34055 89
imp 34050 34056
imp 34057 89
= 2324 3225
imp 34059 89
all 34060
imp 34061 89
+ 3230 889
= 17 34063
imp 34064 89
all 34065
imp 34066 89
imp 34067 89
imp 34062 34068
imp 34069 89
imp 34070 89
imp 34058 34071
imp 34072 89
imp 34073 89
imp 9689 34074
imp 34075 89
imp 34076 89
imp 253 34077
imp 34078 89
imp 34079 89
imp 237 34080
imp 34081 89
imp 34082 89
all 34083
imp 34084 89
imp 34085 89
all 34086
imp 34087 89
imp 34088 89
all 34089
imp 34090 89
imp 34091 89
all 34092
imp 34093 89
imp 18448 25298
imp 34095 89
imp 34096 89
imp 253 34097
imp 34098 89
imp 34099 89
imp 237 34100
imp 34101 89
imp 34102 89
all 34103
imp 34104 89
imp 34105 89
all 34106
imp 34107 89
imp 34108 89
all 34109
imp 34110 89
imp 34111 89
all 34112
imp 34113 89
imp 34114 23720
imp 34094 34115
imp 34046 34116
imp 3159 34117
imp 23734 34118
imp 18422 34119
imp 5217 23928
imp 34121 89
imp 34122 89
imp 253 34123
imp 34124 89
imp 34125 89
imp 237 34126
imp 34127 89
imp 34128 89
all 34129
imp 34130 89
imp 34131 89
all 34132
imp 34133 89
imp 34134 89
all 34135
imp 34136 89
imp 34137 89
all 34138
imp 34139 89
imp 5280 19348
imp 34141 89
imp 34142 89
imp 253 34143
imp 34144 89
imp 34145 89
imp 237 34146
imp 34147 89
imp 34148 89
all 34149
imp 34150 89
imp 34151 89
all 34152
imp 34153 89
imp 34154 89
all 34155
imp 34156 89
imp 34157 89
all 34158
imp 34159 89
imp 16875 16354
imp 34161 89
imp 34162 89
imp 253 34163
imp 34164 89
imp 34165 89
imp 237 34166
imp 34167 89
imp 34168 89
all 34169
imp 34170 89
imp 34171 89
all 34172
imp 34173 89
imp 34174 89
all 34175
imp 34176 89
imp 34177 89
all 34178
imp 34179 89
imp 34180 23773
imp 34160 34181
imp 34140 34182
imp 23734 34183
imp 23788 34184
imp 5365 34185
all 34186
= 5281 5534
imp 34188 89
all 34189
imp 34190 89
+ 5539 1204
= 17 34192
imp 34193 89
all 34194
imp 34195 89
imp 34196 89
imp 34191 34197
imp 34198 89
imp 34199 89
imp 24036 34200
imp 34201 89
imp 34202 89
imp 5516 34203
imp 34204 89
imp 34205 89
imp 253 34206
imp 34207 89
imp 34208 89
imp 237 34209
imp 34210 89
imp 34211 89
all 34212
imp 34213 89
imp 34214 89
all 34215
imp 34216 89
imp 34217 89
all 34218
imp 34219 89
imp 34220 89
all 34221
imp 34222 89
imp 16904 25356
imp 34224 89
imp 34225 89
imp 253 34226
imp 34227 89
imp 34228 89
imp 237 34229
imp 34230 89
imp 34231 89
all 34232
imp 34233 89
imp 34234 89
all 34235
imp 34236 89
imp 34237 89
all 34238
imp 34239 89
imp 34240 89
all 34241
imp 34242 89
imp 34243 23882
imp 31078 34244
imp 34223 34245
imp 23788 34246
imp 23898 34247
imp 5369 34248
all 34249
all 34250
= 5637 5720
imp 34252 89
all 34253
imp 34254 89
+ 5725 2032
= 132 34256
imp 34257 89
all 34258
imp 34259 89
imp 34260 89
imp 34255 34261
imp 34262 89
= 5398 5735
imp 34264 89
all 34265
imp 34266 89
+ 5740 1533
= 17 34268
imp 34269 89
all 34270
imp 34271 89
imp 34272 89
imp 34267 34273
imp 34274 89
imp 34275 89
imp 34263 34276
imp 34277 89
imp 34278 89
imp 5717 34279
imp 34280 89
imp 34281 89
imp 253 34282
imp 34283 89
imp 34284 89
imp 237 34285
imp 34286 89
imp 34287 89
all 34288
imp 34289 89
imp 34290 89
all 34291
imp 34292 89
imp 34293 89
all 34294
imp 34295 89
imp 34296 89
all 34297
imp 34298 89
imp 23395 23996
imp 31119 34300
imp 34299 34301
imp 23898 34302
imp 24013 34303
imp 5588 34304
all 34305
all 34306
all 34307
= 5860 5958
imp 34309 89
all 34310
imp 34311 89
+ 5963 2030
= 132 34313
imp 34314 89
all 34315
imp 34316 89
imp 34317 89
imp 34312 34318
imp 34319 89
= 5637 5973
imp 34321 89
all 34322
imp 34323 89
+ 5978 2032
= 17 34325
imp 34326 89
all 34327
imp 34328 89
imp 34329 89
imp 34324 34330
imp 34331 89
imp 34332 89
imp 34320 34333
imp 34334 89
imp 34335 89
imp 5955 34336
imp 34337 89
imp 34338 89
imp 253 34339
imp 34340 89
imp 34341 89
imp 237 34342
imp 34343 89
imp 34344 89
all 34345
imp 34346 89
imp 34347 89
all 34348
imp 34349 89
imp 34350 89
all 34351
imp 34352 89
imp 34353 89
all 34354
imp 34355 89
imp 19679 13852
imp 34357 89
imp 34358 89
imp 5859 34359
imp 34360 89
imp 34361 89
imp 253 34362
imp 34363 89
imp 34364 89
imp 237 34365
imp 34366 89
imp 34367 89
all 34368
imp 34369 89
imp 34370 89
all 34371
imp 34372 89
imp 34373 89
all 34374
imp 34375 89
imp 34376 89
all 34377
imp 34378 89
imp 17091 15126
imp 34380 89
imp 34381 89
imp 253 34382
imp 34383 89
imp 34384 89
imp 237 34385
imp 34386 89
imp 34387 89
all 34388
imp 34389 89
imp 34390 89
all 34391
imp 34392 89
imp 34393 89
all 34394
imp 34395 89
imp 34396 89
all 34397
imp 34398 89
imp 34399 24107
imp 34379 34400
imp 34356 34401
imp 24013 34402
imp 24125 34403
imp 5791 34404
all 34405
all 34406
all 34407
all 34408
imp 6098 14036
imp 34410 89
imp 34411 89
imp 253 34412
imp 34413 89
imp 34414 89
imp 237 34415
imp 34416 89
imp 34417 89
all 34418
imp 34419 89
imp 34420 89
all 34421
imp 34422 89
imp 34423 89
all 34424
imp 34425 89
imp 34426 89
all 34427
imp 34428 89
imp 17218 15230
imp 34430 89
imp 34431 89
imp 253 34432
imp 34433 89
imp 34434 89
imp 237 34435
imp 34436 89
imp 34437 89
all 34438
imp 34439 89
imp 34440 89
all 34441
imp 34442 89
imp 34443 89
all 34444
imp 34445 89
imp 34446 89
all 34447
imp 34448 89
imp 34449 24174
imp 34429 34450
imp 28811 34451
imp 24125 34452
imp 24193 34453
imp 6030 34454
all 34455
all 34456
all 34457
all 34458
all 34459
imp 28835 24338
imp 34461 89
imp 34462 89
imp 6404 34463
imp 34464 89
imp 34465 89
imp 253 34466
imp 34467 89
imp 34468 89
imp 237 34469
imp 34470 89
imp 34471 89
all 34472
imp 34473 89
imp 34474 89
all 34475
imp 34476 89
imp 34477 89
all 34478
imp 34479 89
imp 34480 89
all 34481
imp 34482 89
imp 6323 11321
imp 34484 89
imp 34485 89
imp 253 34486
imp 34487 89
imp 34488 89
imp 237 34489
imp 34490 89
imp 34491 89
all 34492
imp 34493 89
imp 34494 89
all 34495
imp 34496 89
imp 34497 89
all 34498
imp 34499 89
imp 34500 89
all 34501
imp 34502 89
imp 30494 24278
imp 34503 34504
imp 34483 34505
imp 24193 34506
imp 24298 34507
imp 6255 34508
all 34509
all 34510
all 34511
all 34512
all 34513
all 34514
imp 6621 24494
imp 34516 89
imp 34517 89
imp 253 34518
imp 34519 89
imp 34520 89
imp 237 34521
imp 34522 89
imp 34523 89
all 34524
imp 34525 89
imp 34526 89
all 34527
imp 34528 89
imp 34529 89
all 34530
imp 34531 89
imp 34532 89
all 34533
imp 34534 89
imp 17411 8347
imp 34536 89
imp 34537 89
imp 253 34538
imp 34539 89
imp 34540 89
imp 237 34541
imp 34542 89
imp 34543 89
all 34544
imp 34545 89
imp 34546 89
all 34547
imp 34548 89
imp 34549 89
all 34550
imp 34551 89
imp 34552 89
all 34553
imp 34554 89
imp 34555 3401
imp 6589 34556
imp 34535 34557
imp 24298 34558
imp 24450 34559
imp 6481 34560
all 34561
all 34562
all 34563
all 34564
all 34565
all 34566
all 34567
= 24577 2686
imp 34569 89
all 34570
imp 34571 89
= 6324 293
imp 34573 89
all 34574
imp 34575 89
imp 6839 24623
imp 34577 89
imp 34578 89
imp 253 34579
imp 34580 89
imp 34581 89
imp 237 34582
imp 34583 89
imp 34584 89
all 34585
imp 34586 89
imp 34587 89
all 34588
imp 34589 89
imp 34590 89
all 34591
imp 34592 89
imp 34593 89
all 34594
imp 34595 89
imp 6807 24559
imp 34596 34597
imp 34576 34598
imp 34572 34599
imp 6699 34600
all 34601
all 34602
all 34603
all 34604
all 34605
all 34606
all 34607
all 34608
= 27629 889
imp 34610 89
all 34611
imp 34612 89
= 3207 7028
imp 34614 89
all 34615
imp 34616 89
+ 7033 894
= 132 34618
imp 34619 89
all 34620
imp 34621 89
imp 34622 89
imp 34617 34623
imp 34624 89
= 2729 7043
imp 34626 89
all 34627
imp 34628 89
+ 7048 896
= 17 34630
imp 34631 89
all 34632
imp 34633 89
imp 34634 89
imp 34629 34635
imp 34636 89
imp 34637 89
imp 34625 34638
imp 34639 89
imp 34640 89
imp 7025 34641
imp 34642 89
imp 34643 89
imp 253 34644
imp 34645 89
imp 34646 89
imp 237 34647
imp 34648 89
imp 34649 89
all 34650
imp 34651 89
imp 34652 89
all 34653
imp 34654 89
imp 34655 89
all 34656
imp 34657 89
imp 34658 89
all 34659
imp 34660 89
imp 34661 24689
imp 2679 34662
imp 34613 34663
imp 6918 34664
all 34665
all 34666
all 34667
all 34668
all 34669
all 34670
all 34671
all 34672
all 34673
imp 2679 24760
imp 3159 34675
imp 7102 34676
all 34677
all 34678
all 34679
all 34680
all 34681
all 34682
all 34683
all 34684
all 34685
all 34686
imp 2679 24875
imp 3159 34688
imp 7237 34689
all 34690
all 34691
all 34692
all 34693
all 34694
all 34695
all 34696
all 34697
all 34698
all 34699
all 34700
spec 3419 894 4245
spec 34701 896 34702
spec 34687 889 34703
spec 34674 293 34704
spec 34609 295 34705
spec 34568 267 34706
spec 34515 260 34707
spec 34460 283 34708
spec 34409 132 34709
spec 34308 117 34710
spec 34251 17 34711
spec 34187 5 34712
spec 34120 1 34713
mp 3155 34714 4245
mp 3159 34715 4245
mp 2679 34716 4245
mp 3262 34717 4245
mp 3314 34718 4245
mp 3366 34719 4245
mp 3385 34720 4245
mp 3399 34721 4245
mp 191 4245 34722
intro 34723
mp 26397 34026 34724
intro 34725
dne 34726
intro 34727
intro 34728
intro 34729
intro 34730
intro 34731
intro 34732
intro 34733
intro 34734
intro 34735
intro 34736
intro 34737
intro 34738
gen 34739
gen 34740
gen 34741
gen 34742
gen 34743
gen 34744
gen 34745
gen 34746
gen 34747
gen 34748
gen 34749
gen 34750
gen 34751
mp 3468 26396 34752
intro 34753
imp 3136 23868
= 3505 293
imp 34756 89
all 34757
imp 34758 89
imp 34759 89
imp 1915 34760
imp 34761 89
imp 3491 34762
imp 34763 89
imp 34755 34764
imp 34765 89
imp 34766 23868
= 1465 132
imp 34768 89
all 34769
imp 34770 89
+ 293 1304
= 24950 34772
imp 34773 89
all 34774
imp 34775 89
imp 34776 89
all 34777
imp 34778 89
+ 889 69
+ 889 70
= 34780 34781
imp 34782 89
all 34783
imp 34784 89
imp 34785 89
all 34786
imp 34787 89
imp 1118 23982
= 1121 889
imp 34790 89
all 34791
imp 34792 89
imp 34793 89
imp 530 34794
imp 34795 89
imp 378 34796
imp 34797 89
imp 34789 34798
imp 34799 89
imp 34800 23982
all 34801
imp 25746 34802
imp 34788 34803
+ 896 69
= 34805 1955
imp 34806 89
all 34807
imp 34808 89
imp 34809 89
all 34810
imp 34811 89
imp 1118 24093
= 1121 896
imp 34814 89
all 34815
imp 34816 89
imp 34817 89
imp 530 34818
imp 34819 89
imp 378 34820
imp 34821 89
imp 34813 34822
imp 34823 89
imp 34824 1119
all 34825
imp 191 34826
imp 34812 34827
all 34828
spec 1980 267 4245
spec 34829 267 34830
spec 34804 117 34831
= 26079 25240
imp 34833 89
all 34834
imp 34835 89
imp 34836 89
all 34837
imp 34838 89
spec 2945 117 4245
spec 34839 267 34840
mp 34779 34832 34841
= 2951 132
imp 34843 89
all 34844
imp 34845 89
= 1465 260
imp 34847 89
all 34848
imp 34849 89
= 2341 267
imp 34851 89
all 34852
imp 34853 89
imp 30053 25746
imp 34854 34855
spec 25815 283 25816
spec 34856 117 34857
= 1478 283
imp 34859 89
all 34860
imp 34861 89
imp 34862 89
imp 34850 34863
imp 34058 9762
imp 34865 89
imp 34866 89
imp 9689 34867
imp 34868 89
imp 34869 89
imp 253 34870
imp 34871 89
imp 34872 89
imp 237 34873
imp 34874 89
imp 34875 89
all 34876
imp 34877 89
imp 34878 89
all 34879
imp 34880 89
imp 34881 89
all 34882
imp 34883 89
imp 34884 89
all 34885
imp 34886 89
= 1465 5
imp 34888 89
all 34889
imp 34890 89
imp 34891 89
imp 34854 34892
imp 34893 89
imp 34887 34894
imp 34046 34895
imp 23734 34896
imp 5280 18506
imp 34898 89
imp 34899 89
imp 253 34900
imp 34901 89
imp 34902 89
imp 237 34903
imp 34904 89
imp 34905 89
all 34906
imp 34907 89
imp 34908 89
all 34909
imp 34910 89
imp 34911 89
all 34912
imp 34913 89
imp 34914 89
all 34915
imp 34916 89
imp 25746 89
imp 25808 34918
imp 34919 89
imp 34917 34920
imp 34140 34921
imp 23788 34922
all 34923
imp 24036 15123
imp 34925 89
imp 34926 89
imp 5516 34927
imp 34928 89
imp 34929 89
imp 253 34930
imp 34931 89
imp 34932 89
imp 237 34933
imp 34934 89
imp 34935 89
all 34936
imp 34937 89
imp 34938 89
all 34939
imp 34940 89
imp 34941 89
all 34942
imp 34943 89
imp 34944 89
all 34945
imp 34946 89
imp 5397 16990
imp 34948 89
imp 34949 89
imp 253 34950
imp 34951 89
imp 34952 89
imp 237 34953
imp 34954 89
imp 34955 89
all 34956
imp 34957 89
imp 34958 89
all 34959
imp 34960 89
imp 34961 89
all 34962
imp 34963 89
imp 34964 89
all 34965
imp 34966 89
= 2729 17
imp 34968 89
all 34969
imp 34970 89
imp 34971 1666
imp 34972 89
imp 34967 34973
imp 34947 34974
imp 23898 34975
all 34976
all 34977
imp 5636 17106
imp 34979 89
imp 34980 89
imp 253 34981
imp 34982 89
imp 34983 89
imp 237 34984
imp 34985 89
imp 34986 89
all 34987
imp 34988 89
imp 34989 89
all 34990
imp 34991 89
imp 34992 89
all 34993
imp 34994 89
imp 34995 89
all 34996
imp 34997 89
imp 34998 1668
imp 23968 34999
imp 24013 35000
all 35001
all 35002
all 35003
= 956 1533
imp 35005 89
all 35006
imp 35007 89
imp 5859 5752
imp 35009 89
imp 35010 89
imp 253 35011
imp 35012 89
imp 35013 89
imp 237 35014
imp 35015 89
imp 35016 89
all 35017
imp 35018 89
imp 35019 89
all 35020
imp 35021 89
imp 35022 89
all 35023
imp 35024 89
imp 35025 89
all 35026
imp 35027 89
imp 35028 1668
imp 21703 35029
imp 35008 35030
all 35031
all 35032
all 35033
all 35034
imp 26722 1637
imp 35036 89
imp 35037 89
imp 253 35038
imp 35039 89
imp 35040 89
imp 237 35041
imp 35042 89
imp 35043 89
all 35044
imp 35045 89
imp 35046 89
all 35047
imp 35048 89
imp 35049 89
all 35050
imp 35051 89
imp 35052 89
all 35053
imp 35054 89
imp 35055 1668
imp 21874 35056
imp 1532 35057
all 35058
all 35059
all 35060
all 35061
all 35062
+ 6282 1535
s 35064
+ 35065 1
= 35066 302
imp 35067 89
all 35068
imp 35069 89
+ 307 35064
= 267 35071
imp 35072 89
all 35073
imp 35074 89
imp 35075 89
imp 35070 35076
imp 35077 89
imp 35078 6315
imp 35079 89
imp 292 35080
imp 276 35081
imp 1203 35082
all 35083
all 35084
all 35085
imp 35086 1494
imp 35087 89
imp 35088 89
imp 253 35089
imp 35090 89
imp 35091 89
imp 237 35092
imp 35093 89
imp 35094 89
all 35095
imp 35096 89
imp 35097 89
all 35098
imp 35099 89
imp 35100 89
all 35101
imp 35102 89
imp 35103 89
all 35104
imp 35105 89
imp 1599 35082
all 35107
all 35108
all 35109
imp 35110 1637
imp 35111 89
imp 35112 89
imp 253 35113
imp 35114 89
imp 35115 89
imp 237 35116
imp 35117 89
imp 35118 89
all 35119
imp 35120 89
imp 35121 89
all 35122
imp 35123 89
imp 35124 89
all 35125
imp 35126 89
imp 35127 89
all 35128
imp 35129 89
imp 35130 1668
imp 35106 35131
imp 1532 35132
all 35133
all 35134
all 35135
all 35136
all 35137
all 35138
imp 18422 35139
spec 1679 894 4245
spec 35140 896 35141
mp 3155 35142 4245
spec 35063 293 35143
spec 35035 889 35144
spec 35004 267 35145
spec 34978 260 35146
spec 34924 283 35147
spec 34897 132 35148
mp 3159 35149 4245
mp 3262 35150 4245
mp 3314 35151 4245
mp 34850 4245 4245
intro 35153
intro 35154
mp 34864 35152 35155
intro 35156
dne 35157
mp 34850 34858 35158
= 939 132
imp 35160 89
all 35161
imp 35162 89
= 2951 938
imp 35164 89
all 35165
imp 35166 89
= 3549 940
imp 35168 89
all 35169
imp 35170 89
imp 25585 30053
imp 35171 35172
imp 113 25834
imp 32848 35174
all 35175
spec 130 283 4245
spec 35176 709 35177
spec 35173 117 35178
spec 107 283 4245
mp 35167 35179 35180
= 956 117
imp 35182 89
all 35183
imp 35184 89
imp 35185 89
imp 35163 35186
imp 9556 9617
imp 35188 89
imp 35189 89
imp 18448 35190
imp 35191 89
imp 35192 89
imp 253 35193
imp 35194 89
imp 35195 89
imp 237 35196
imp 35197 89
imp 35198 89
all 35199
imp 35200 89
imp 35201 89
all 35202
imp 35203 89
imp 35204 89
all 35205
imp 35206 89
imp 35207 89
all 35208
imp 35209 89
imp 34862 25568
imp 35211 89
imp 35210 35212
imp 34094 35213
imp 3159 35214
imp 16875 9765
imp 35216 89
imp 35217 89
imp 253 35218
imp 35219 89
imp 35220 89
imp 237 35221
imp 35222 89
imp 35223 89
all 35224
imp 35225 89
imp 35226 89
all 35227
imp 35228 89
imp 35229 89
all 35230
imp 35231 89
imp 35232 89
all 35233
imp 35234 89
imp 35235 25588
imp 34160 35236
imp 23734 35237
all 35238
imp 19380 15020
imp 35240 89
imp 35241 89
imp 5397 35242
imp 35243 89
imp 35244 89
imp 253 35245
imp 35246 89
imp 35247 89
imp 237 35248
imp 35249 89
imp 35250 89
all 35251
imp 35252 89
imp 35253 89
all 35254
imp 35255 89
imp 35256 89
all 35257
imp 35258 89
imp 35259 89
all 35260
imp 35261 89
imp 16904 18506
imp 35263 89
imp 35264 89
imp 253 35265
imp 35266 89
imp 35267 89
imp 237 35268
imp 35269 89
imp 35270 89
all 35271
imp 35272 89
imp 35273 89
all 35274
imp 35275 89
imp 35276 89
all 35277
imp 35278 89
imp 35279 89
all 35280
imp 35281 89
imp 35282 25602
imp 35262 35283
imp 23788 35284
all 35285
all 35286
imp 17010 1668
imp 15146 35288
imp 23898 35289
all 35290
all 35291
all 35292
all 30799
all 35294
all 35295
spec 35063 295 35143
spec 35296 293 35297
spec 35293 283 35298
spec 35287 132 35299
spec 35239 117 35300
spec 35215 17 35301
mp 2679 35302 4245
mp 3314 35303 4245
mp 3366 35304 4245
mp 35163 4245 4245
intro 35306
intro 35307
mp 35187 35305 35308
intro 35309
dne 35310
mp 35163 35181 35311
mp 34846 35159 35312
mp 34771 34842 35313
spec 34767 5 35314
mp 3385 35315 4245
subst 1119 5 267 35316 26318
imp 23718 23575
+ 267 1749
= 35319 24951
imp 35320 89
all 35321
imp 35322 89
imp 35323 89
all 35324
imp 35325 89
+ 295 69
+ 295 70
= 35327 35328
imp 35329 89
all 35330
imp 35331 89
imp 35332 89
all 35333
imp 35334 89
imp 23601 22755
all 35336
imp 25585 35337
imp 35335 35338
+ 293 69
= 35340 1955
imp 35341 89
all 35342
imp 35343 89
imp 35344 89
all 35345
imp 35346 89
imp 1118 23868
= 1121 293
imp 35349 89
all 35350
imp 35351 89
imp 35352 89
imp 530 35353
imp 35354 89
imp 378 35355
imp 35356 89
imp 35348 35357
imp 35358 89
imp 35359 1119
all 35360
imp 191 35361
imp 35347 35362
all 35363
spec 1980 283 4245
spec 35364 283 35365
spec 35339 117 35366
spec 34839 283 34840
mp 35326 35367 35368
mp 35163 35369 35311
spec 35318 1 35370
mp 3399 35371 4245
subst 26207 1 283 35372 26216
subst 25746 283 1 35373 35158
subst 530 267 5 35317 35374
intro 35375
intro 35376
intro 35377
intro 35378
intro 35379
intro 35380
intro 35381
intro 35382
gen 35383
gen 35384
gen 35385
gen 35386
gen 35387
gen 35388
gen 35389
gen 35390
gen 35391
gen 35392
gen 35393
gen 35394
gen 35395
mp 3420 34754 35396
intro 35397
s 33545
+ 35399 1
= 35400 33545
imp 35401 89
all 35402
imp 35403 89
spec 186 3133 4245
= 25 33545
imp 35406 89
all 35407
imp 35408 89
= 35400 17
imp 35410 89
all 35411
imp 35412 89
* 221 283
s 35414
+ 35415 1
= 35416 117
imp 35417 89
all 35418
imp 35419 89
= 35416 5
imp 35421 89
all 35422
imp 35423 89
imp 126 35424
imp 35420 35425
* 221 260
s 35427
+ 35428 1
= 35429 17
imp 35430 89
all 35431
imp 35432 89
= 35429 5
imp 35434 89
all 35435
imp 35436 89
imp 113 35437
imp 35433 35438
all 35439
spec 130 32415 4245
spec 35440 5 35441
spec 35426 3133 35442
imp 1603 15877
imp 35444 89
imp 35445 89
imp 253 35446
imp 35447 89
imp 35448 89
imp 237 35449
imp 35450 89
imp 35451 89
all 35452
imp 35453 89
imp 35454 89
all 35455
imp 35456 89
imp 35457 89
all 35458
imp 35459 89
imp 35460 89
all 35461
imp 35462 89
imp 33183 1571
all 35464
all 35465
all 35466
= 1478 33190
imp 35468 89
all 35469
imp 35470 89
+ 33195 267
= 132 35472
imp 35473 89
all 35474
imp 35475 89
imp 35476 89
imp 35471 35477
imp 35478 89
imp 35479 33219
imp 35480 89
imp 35481 89
imp 35467 35482
imp 35483 89
imp 35484 89
imp 253 35485
imp 35486 89
imp 35487 89
imp 237 35488
imp 35489 89
imp 35490 89
all 35491
imp 35492 89
imp 35493 89
all 35494
imp 35495 89
imp 35496 89
all 35497
imp 35498 89
imp 35499 89
all 35500
imp 35501 89
* 132 267
+ 35503 2159
= 17 35504
+ 132 21497
= 1 35506
imp 35507 89
imp 35505 35508
imp 35509 89
imp 35502 35510
imp 35463 35511
* 17 2032
+ 35513 11288
s 35514
+ 35515 1
= 35516 302
imp 35517 89
all 35518
imp 35519 89
+ 307 35514
= 267 35521
imp 35522 89
all 35523
imp 35524 89
imp 35525 89
imp 35520 35526
imp 35527 89
* 5 2032
+ 17 35529
s 35530
+ 35531 1
= 35532 321
imp 35533 89
all 35534
imp 35535 89
+ 326 35530
= 283 35537
imp 35538 89
all 35539
imp 35540 89
imp 35541 89
imp 35536 35542
imp 35543 89
imp 35544 89
imp 35528 35545
imp 35546 89
imp 292 35547
imp 276 35548
imp 2280 35549
all 35550
all 35551
all 35552
imp 35553 2360
imp 35554 89
imp 35555 89
imp 253 35556
imp 35557 89
imp 35558 89
imp 237 35559
imp 35560 89
imp 35561 89
all 35562
imp 35563 89
imp 35564 89
all 35565
imp 35566 89
imp 35567 89
all 35568
imp 35569 89
imp 35570 89
all 35571
imp 35572 89
imp 33259 35549
all 35574
all 35575
all 35576
imp 35577 33298
imp 35578 89
imp 35579 89
imp 253 35580
imp 35581 89
imp 35582 89
imp 237 35583
imp 35584 89
imp 35585 89
all 35586
imp 35587 89
imp 35588 89
all 35589
imp 35590 89
imp 35591 89
all 35592
imp 35593 89
imp 35594 89
all 35595
imp 35596 89
* 283 295
* 267 132
+ 35598 35599
= 5 35600
+ 283 21511
= 1 35602
imp 35603 89
imp 35601 35604
imp 35605 89
imp 35597 35606
imp 35573 35607
all 35608
imp 16038 2420
imp 35610 89
imp 35611 89
imp 3732 35612
imp 35613 89
imp 35614 89
imp 253 35615
imp 35616 89
imp 35617 89
imp 237 35618
imp 35619 89
imp 35620 89
all 35621
imp 35622 89
imp 35623 89
all 35624
imp 35625 89
imp 35626 89
all 35627
imp 35628 89
imp 35629 89
all 35630
imp 35631 89
= 255 3208
imp 35633 89
all 35634
imp 35635 89
imp 35636 2069
all 35637
all 35638
all 35639
s 2389
* 35641 117
s 35642
= 939 35643
imp 35644 89
all 35645
imp 35646 89
* 1 35643
+ 35648 260
= 132 35649
imp 35650 89
all 35651
imp 35652 89
imp 35653 89
imp 35647 35654
imp 35655 89
* 35641 5
s 35657
= 956 35658
imp 35659 89
all 35660
imp 35661 89
* 1 35658
+ 35663 283
= 17 35664
imp 35665 89
all 35666
imp 35667 89
imp 35668 89
imp 35662 35669
imp 35670 89
imp 35671 89
imp 35656 35672
imp 35673 89
imp 35674 89
imp 35640 35675
imp 35676 89
imp 35677 89
imp 253 35678
imp 35679 89
imp 35680 89
imp 237 35681
imp 35682 89
imp 35683 89
all 35684
imp 35685 89
imp 35686 89
all 35687
imp 35688 89
imp 35689 89
all 35690
imp 35691 89
imp 35692 89
all 35693
imp 35694 89
* 295 17
+ 1005 35696
= 5 35697
+ 260 294
= 1 35699
imp 35700 89
imp 35698 35701
imp 35702 89
imp 35695 35703
imp 35632 35704
all 35705
all 35706
= 255 5282
imp 35708 89
all 35709
imp 35710 89
imp 35711 2319
all 35712
all 35713
all 35714
s 2452
* 35716 117
s 35717
= 939 35718
imp 35719 89
all 35720
imp 35721 89
* 1 35718
+ 35723 260
= 132 35724
imp 35725 89
all 35726
imp 35727 89
imp 35728 89
imp 35722 35729
imp 35730 89
* 35716 5
s 35732
= 956 35733
imp 35734 89
all 35735
imp 35736 89
* 1 35733
+ 35738 283
= 17 35739
imp 35740 89
all 35741
imp 35742 89
imp 35743 89
imp 35737 35744
imp 35745 89
imp 35746 89
imp 35731 35747
imp 35748 89
imp 35749 89
imp 35715 35750
imp 35751 89
imp 35752 89
imp 253 35753
imp 35754 89
imp 35755 89
imp 237 35756
imp 35757 89
imp 35758 89
all 35759
imp 35760 89
imp 35761 89
all 35762
imp 35763 89
imp 35764 89
all 35765
imp 35766 89
imp 35767 89
all 35768
imp 35769 89
* 117 889
* 293 17
+ 35771 35772
= 5 35773
* 17 889
+ 117 35775
= 1 35776
imp 35777 89
imp 35774 35778
imp 35779 89
imp 35770 35780
imp 25282 35781
all 35782
all 35783
all 35784
imp 1203 2724
all 35786
all 35787
all 35788
imp 35789 1494
imp 35790 89
imp 35791 89
imp 253 35792
imp 35793 89
imp 35794 89
imp 237 35795
imp 35796 89
imp 35797 89
all 35798
imp 35799 89
imp 35800 89
all 35801
imp 35802 89
imp 35803 89
all 35804
imp 35805 89
imp 35806 89
all 35807
imp 35808 89
imp 3043 2724
all 35810
all 35811
all 35812
imp 35813 3082
imp 35814 89
imp 35815 89
imp 253 35816
imp 35817 89
imp 35818 89
imp 237 35819
imp 35820 89
imp 35821 89
all 35822
imp 35823 89
imp 35824 89
all 35825
imp 35826 89
imp 35827 89
all 35828
imp 35829 89
imp 35830 89
all 35831
imp 35832 89
* 117 896
* 889 17
+ 35834 35835
= 5 35836
+ 117 1328
= 1 35838
imp 35839 89
imp 35837 35840
imp 35841 89
imp 35833 35842
imp 35809 35843
all 35844
all 35845
all 35846
all 35847
+ 3165 1207
s 35849
+ 35850 1
= 35851 302
imp 35852 89
all 35853
imp 35854 89
+ 307 35849
= 267 35856
imp 35857 89
all 35858
imp 35859 89
imp 35860 89
imp 35855 35861
imp 35862 89
imp 35863 3198
imp 35864 89
imp 292 35865
imp 276 35866
imp 1203 35867
all 35868
all 35869
all 35870
imp 35871 1494
imp 35872 89
imp 35873 89
imp 253 35874
imp 35875 89
imp 35876 89
imp 237 35877
imp 35878 89
imp 35879 89
all 35880
imp 35881 89
imp 35882 89
all 35883
imp 35884 89
imp 35885 89
all 35886
imp 35887 89
imp 35888 89
all 35889
imp 35890 89
imp 3043 35867
all 35892
all 35893
all 35894
imp 35895 3082
imp 35896 89
imp 35897 89
imp 253 35898
imp 35899 89
imp 35900 89
imp 237 35901
imp 35902 89
imp 35903 89
all 35904
imp 35905 89
imp 35906 89
all 35907
imp 35908 89
imp 35909 89
all 35910
imp 35911 89
imp 35912 89
all 35913
imp 35914 89
+ 4603 3104
= 5 35916
+ 117 895
= 1 35918
imp 35919 89
imp 35917 35920
imp 35921 89
imp 35915 35922
imp 35891 35923
all 35924
all 35925
all 35926
all 35927
all 35928
spec 3120 260 4245
spec 35929 283 35930
spec 35848 132 35931
spec 35785 117 35932
spec 35707 17 35933
spec 35609 5 35934
spec 35512 1 35935
mp 1514 35936 4245
mp 3102 35937 4245
mp 3106 4245 4245
intro 35939
intro 35940
mp 3111 35938 35941
intro 35942
dne 35943
subst 1119 5 3105 35944 26318
s 35503
+ 35946 1
= 35947 35504
imp 35948 89
all 35949
imp 35950 89
= 35400 35946
imp 35952 89
all 35953
imp 35954 89
s 35598
= 35416 35956
imp 35957 89
all 35958
imp 35959 89
+ 35956 1
= 35961 5
imp 35962 89
all 35963
imp 35964 89
imp 35965 35424
imp 35960 35966
s 3103
spec 35440 35968 35441
spec 35967 3105 35969
= 33546 35503
imp 35971 89
all 35972
imp 35973 89
+ 35414 1
= 35975 5
imp 35976 89
all 35977
imp 35978 89
= 35416 6
imp 35980 89
all 35981
imp 35982 89
imp 35979 35983
spec 180 3133 4245
spec 35984 3103 35985
= 33546 33545
imp 35987 89
all 35988
imp 35989 89
= 35975 35414
imp 35991 89
all 35992
imp 35993 89
imp 35979 35979
imp 35994 35995
+ 35427 1
= 35997 17
imp 35998 89
all 35999
imp 36000 89
= 35997 5
imp 36002 89
all 36003
imp 36004 89
imp 113 36005
imp 36001 36006
all 36007
spec 130 3133 4245
spec 36008 3133 36009
spec 35996 3103 36010
= 3133 3133
= 33545 1
imp 36013 35979
spec 115 3133 4245
spec 36014 3133 36015
refl 3133
law 36017
mp 36012 36016 36018
mp 35990 36011 36019
+ 35599 1
= 36021 35503
imp 36022 89
all 36023
imp 36024 89
= 33546 35599
imp 36026 89
all 36027
imp 36028 89
= 35975 1006
imp 36030 89
all 36031
imp 36032 89
+ 1006 1
= 36034 5
imp 36035 89
all 36036
imp 36037 89
imp 36038 35979
imp 36033 36039
spec 36008 2159 36009
spec 36040 3103 36041
= 133 132
imp 36043 89
all 36044
imp 36045 89
= 35975 296
imp 36047 89
all 36048
imp 36049 89
imp 7408 36050
imp 2950 36051
= 222 293
imp 36053 89
all 36054
imp 36055 89
= 32979 7461
imp 36057 89
all 36058
imp 36059 89
imp 113 36060
imp 36056 36061
all 36062
spec 33630 260 33631
spec 36063 117 36064
spec 36052 117 36065
mp 3132 36066 4245
spec 97 117 4245
mp 36046 36067 36068
mp 36029 36042 36069
= 2159 3103
= 35599 1
imp 36072 36038
spec 115 2159 4245
spec 36073 3103 36074
* 1 267
= 2634 36076
spec 66 260 4245
spec 36077 117 36078
mp 36071 36075 36079
mp 36025 36070 36080
mp 35974 36020 36081
mp 35974 35986 36082
mp 35955 35970 36083
+ 35503 51
+ 36085 1
= 36086 35504
imp 36087 89
all 36088
imp 36089 89
= 35947 36085
imp 36091 89
all 36092
imp 36093 89
+ 35598 51
= 35961 36095
imp 36096 89
all 36097
imp 36098 89
+ 36095 1
= 36100 5
imp 36101 89
all 36102
imp 36103 89
imp 36104 35965
imp 36099 36105
s 1005
+ 36107 1
= 36108 17
imp 36109 89
all 36110
imp 36111 89
= 36108 5
imp 36113 89
all 36114
imp 36115 89
imp 113 36116
imp 36112 36117
all 36118
+ 3103 51
spec 130 35968 4245
spec 36119 36120 36121
spec 36106 3105 36122
= 35968 36120
= 35946 1
imp 36125 35965
spec 115 35968 4245
spec 36126 36120 36127
+ 51 3103
= 1 36085
+ 35503 1
+ 1 35503
= 36131 36132
spec 15 3103 4245
spec 36133 51 36134
refl 36120
law 36136
subst 36130 36120 36129 36135 36137
= 36085 1
+ 3103 0
s 36140
+ 35503 0
s 36142
= 36143 198
add0 3103
law 36145
refl 36141
law 36147
subst 36144 36140 3103 36146 36148
addS 3103 0
law 36150
subst 36139 36141 35968 36149 36151
subst 36130 36120 35968 36152 36137
subst 36125 36120 36129 36135 36153
subst 36125 36129 36120 36138 36154
mp 36124 36128 36155
mp 36094 36123 36156
+ 35504 1
= 36158 35504
imp 36159 89
all 36160
imp 36161 89
= 36100 35600
imp 36163 89
all 36164
imp 36165 89
+ 35600 1
= 36167 5
imp 36168 89
all 36169
imp 36170 89
imp 36171 36104
imp 36166 36172
+ 1005 51
+ 36174 1
= 36175 17
imp 36176 89
all 36177
imp 36178 89
= 36175 5
imp 36180 89
all 36181
imp 36182 89
imp 113 36183
imp 36179 36184
all 36185
spec 130 36120 4245
spec 36186 3105 36187
spec 36173 3105 36188
= 238 2159
imp 36190 89
all 36191
imp 36192 89
= 36131 35503
imp 36194 89
all 36195
imp 36196 89
+ 35598 1
= 36198 35598
imp 36199 89
all 36200
imp 36201 89
+ 35598 5
= 36100 36203
imp 36204 89
all 36205
imp 36206 89
imp 382 36207
imp 36202 36208
+ 1005 1
= 36210 1005
imp 36211 89
all 36212
imp 36213 89
+ 1005 17
+ 36215 1
+ 1005 5
= 36216 36217
imp 36218 89
all 36219
imp 36220 89
imp 113 36221
imp 36214 36222
all 36223
* 267 889
+ 36225 1
= 36226 117
imp 36227 89
all 36228
imp 36229 89
+ 36225 17
+ 36231 1
= 36232 140
imp 36233 89
all 36234
imp 36235 89
imp 113 36236
imp 36230 36237
all 36238
all 36239
spec 149 3103 4245
spec 36240 3103 36241
spec 36224 51 36242
spec 36209 3104 36243
spec 97 3103 4245
mp 36197 36244 36245
= 238 2632
imp 36247 89
all 36248
imp 36249 89
imp 382 36250
imp 2895 36251
spec 389 283 4245
spec 36252 17 36253
= 4987 4106
imp 36255 89
all 36256
imp 36257 89
= 4990 26694
imp 36259 89
all 36260
imp 36261 89
imp 36262 2895
= 4990 18
imp 36264 89
all 36265
imp 36266 89
imp 36267 378
all 36268
spec 171 51 4245
spec 36269 283 36270
spec 36263 51 36271
= 222 4106
imp 36273 89
all 36274
imp 36275 89
= 4987 221
imp 36277 89
all 36278
imp 36279 89
= 4987 5
imp 36281 89
all 36282
imp 36283 89
imp 18072 36284
imp 36280 36285
= 4987 17
imp 36287 89
all 36288
imp 36289 89
imp 113 36284
imp 36290 36291
all 36292
spec 130 4896 4245
spec 36293 221 36294
spec 36286 2184 36295
= 4896 221
imp 5043 36284
spec 115 4896 4245
spec 36298 221 36299
mp 36297 36300 33924
mp 36280 36296 36301
+ 4105 1
= 36303 4106
imp 36304 89
all 36305
imp 36306 89
= 222 4105
imp 36308 89
all 36309
imp 36310 89
* 295 295
= 222 36312
imp 36313 89
all 36314
imp 36315 89
+ 36312 1
= 36317 5
imp 36318 89
all 36319
imp 36320 89
imp 36321 18072
imp 36316 36322
spec 18077 2183 18078
spec 36323 2184 36324
+ 3858 1
= 36326 4105
imp 36327 89
all 36328
imp 36329 89
= 222 3858
imp 36331 89
all 36332
imp 36333 89
= 36326 5
imp 36335 89
all 36336
imp 36337 89
imp 36338 18072
imp 36334 36339
spec 18077 3858 18078
spec 36340 2183 36341
+ 221 221
= 36343 3858
spec 36332 221 4245
= 36343 1
= 1 3858
subst 36347 3858 4898 5067 5064
+ 4896 4896
spec 4989 4896 4995
+ 4896 221
= 36351 4987
refl 36351
law 36353
subst 36352 221 4896 5057 36354
+ 1 221
= 36343 36356
refl 36343
law 36358
subst 36357 221 4896 5057 36359
subst 36346 36351 36349 36355 36360
subst 36346 36349 4898 36350 36361
subst 36346 4898 3858 36348 36362
mp 36344 36345 36363
intro 36364
mp 36334 36342 36365
* 221 221
+ 36367 1
= 36368 4105
imp 36369 89
all 36370
imp 36371 89
= 36326 36367
imp 36373 89
all 36374
imp 36375 89
= 36368 5
imp 36377 89
all 36378
imp 36379 89
imp 36380 36338
imp 36376 36381
= 36326 17
imp 36383 89
all 36384
imp 36385 89
imp 113 36338
imp 36386 36387
all 36388
spec 130 3858 4245
spec 36389 36367 36390
spec 36382 2183 36391
= 3858 36367
imp 4981 36338
spec 115 3858 4245
spec 36394 36367 36395
= 1 36367
= 36367 1
* 4896 4896
= 36399 1
* 51 4896
+ 36401 36401
= 36402 1
+ 4896 36401
= 36404 4987
= 36401 1
* 51 238
+ 33927 55
= 36407 36408
* 51 8
+ 239 55
= 36410 36411
all 36412
spec 74 51 4245
spec 36413 51 36414
spec 36409 51 36415
subst 36406 33928 4896 33941 36416
refl 36404
law 36418
subst 36405 36401 4896 36417 36419
+ 1 36401
= 36402 36421
refl 36402
law 36423
subst 36422 36401 4896 36417 36424
subst 36403 36404 36349 36420 36425
spec 4940 4896 4947
subst 36400 36402 36349 36426 36427
subst 36400 36349 4898 36350 36428
* 4896 221
= 36430 4938
refl 36430
law 36432
subst 36431 221 4896 5057 36433
* 1 221
= 36367 36435
refl 36367
law 36437
subst 36436 221 4896 5057 36438
subst 36398 36430 36399 36434 36439
subst 36398 36399 4898 36429 36440
subst 36397 36367 4898 36441 36438
subst 4981 4898 36367 36442 5067
mp 36393 36396 36443
mp 36376 36392 36444
= 36303 4105
imp 36446 89
all 36447
imp 36448 89
= 36368 36312
imp 36450 89
all 36451
imp 36452 89
imp 36321 36380
imp 36453 36454
= 36368 17
imp 36456 89
all 36457
imp 36458 89
imp 113 36380
imp 36459 36460
all 36461
spec 130 36367 4245
spec 36462 2183 36463
spec 36455 2183 36464
= 36368 296
imp 36466 89
all 36467
imp 36468 89
imp 18072 36469
imp 2950 36470
spec 36063 221 36064
spec 36471 260 36472
mp 3132 36473 4245
mp 3132 36474 4245
mp 36372 36465 36475
= 2183 2183
= 4105 1
imp 36478 36321
spec 115 2183 4245
spec 36479 2183 36480
refl 2183
law 36482
mp 36477 36481 36483
mp 36449 36476 36484
mp 36372 36445 36485
mp 36330 36366 36486
mp 36311 36325 36487
spec 36479 2184 36480
mp 2185 36489 4245
mp 36307 36488 36490
mp 36276 36302 36491
mp 36258 36272 36492
mp 23742 36254 36493
= 5600 117
imp 36495 89
all 36496
imp 36497 89
imp 32529 382
imp 23742 36499
spec 4306 132 4307
spec 36500 17 36501
mp 3491 36502 26182
imp 5924 1634
imp 36504 89
imp 36505 89
imp 1603 36506
imp 36507 89
imp 36508 89
imp 253 36509
imp 36510 89
imp 36511 89
imp 237 36512
imp 36513 89
imp 36514 89
all 36515
imp 36516 89
imp 36517 89
all 36518
imp 36519 89
imp 36520 89
all 36521
imp 36522 89
imp 36523 89
all 36524
imp 36525 89
imp 36526 32529
imp 35553 2610
imp 36528 89
imp 36529 89
imp 253 36530
imp 36531 89
imp 36532 89
imp 237 36533
imp 36534 89
imp 36535 89
all 36536
imp 36537 89
imp 36538 89
all 36539
imp 36540 89
imp 36541 89
all 36542
imp 36543 89
imp 36544 89
all 36545
imp 36546 89
imp 36547 30053
all 36548
imp 893 2069
all 36550
all 36551
all 36552
imp 36553 975
imp 36554 89
imp 36555 89
imp 253 36556
imp 36557 89
imp 36558 89
imp 237 36559
imp 36560 89
imp 36561 89
all 36562
imp 36563 89
imp 36564 89
all 36565
imp 36566 89
imp 36567 89
all 36568
imp 36569 89
imp 36570 89
all 36571
imp 36572 89
imp 36573 126
all 36574
all 36575
+ 2282 897
s 36577
+ 36578 1
= 36579 302
imp 36580 89
all 36581
imp 36582 89
+ 307 36577
= 267 36584
imp 36585 89
all 36586
imp 36587 89
imp 36588 89
imp 36583 36589
imp 36590 89
imp 36591 2315
imp 36592 89
imp 292 36593
imp 276 36594
imp 893 36595
all 36596
all 36597
all 36598
imp 36599 975
imp 36600 89
imp 36601 89
imp 253 36602
imp 36603 89
imp 36604 89
imp 237 36605
imp 36606 89
imp 36607 89
all 36608
imp 36609 89
imp 36610 89
all 36611
imp 36612 89
imp 36613 89
all 36614
imp 36615 89
imp 36616 89
all 36617
imp 36618 89
imp 36619 126
all 36620
all 36621
all 36622
imp 2950 36623
spec 3127 260 4245
spec 36624 283 36625
mp 3132 36626 4245
spec 36576 132 36627
spec 36549 117 36628
spec 36527 17 36629
mp 1514 36630 4245
mp 36498 36503 36631
mp 641 36494 36632
mp 36193 36246 36633
mp 36090 36189 36634
= 3105 3105
= 35504 1
imp 36637 36171
spec 115 3105 4245
spec 36638 3105 36639
refl 3105
law 36641
mp 36636 36640 36642
mp 36162 36635 36643
mp 36090 36157 36644
mp 35951 36084 36645
subst 35424 3105 5 35945 36646
mp 35413 35443 36647
= 5 3133
imp 1516 126
spec 115 5 4245
spec 36650 3133 36651
= 1 33545
subst 36653 3133 5 4245 36018
mp 36649 36652 36654
mp 35409 36648 36655
mp 35404 35405 36656
intro 36657
dne 36658
mp 3139 4245 36659
intro 36660
= 117 51
imp 36662 33812
imp 259 1243
all 36664
all 36665
all 36666
= 1465 224
imp 36668 89
all 36669
imp 36670 89
+ 229 295
= 132 36672
imp 36673 89
all 36674
imp 36675 89
imp 36676 89
imp 36671 36677
imp 36678 89
= 1478 240
imp 36680 89
all 36681
imp 36682 89
+ 245 267
= 17 36684
imp 36685 89
all 36686
imp 36687 89
imp 36688 89
imp 36683 36689
imp 36690 89
imp 36691 89
imp 36679 36692
imp 36693 89
imp 36694 89
imp 36667 36695
imp 36696 89
imp 36697 89
imp 253 36698
imp 36699 89
imp 36700 89
imp 237 36701
imp 36702 89
imp 36703 89
all 36704
imp 36705 89
imp 36706 89
all 36707
imp 36708 89
imp 36709 89
all 36710
imp 36711 89
imp 36712 89
all 36713
imp 36714 89
imp 259 1571
all 36716
all 36717
all 36718
= 2341 224
imp 36720 89
all 36721
imp 36722 89
+ 229 293
= 132 36724
imp 36725 89
all 36726
imp 36727 89
imp 36728 89
imp 36723 36729
imp 36730 89
imp 36731 1394
imp 36732 89
imp 36733 89
imp 36719 36734
imp 36735 89
imp 36736 89
imp 253 36737
imp 36738 89
imp 36739 89
imp 237 36740
imp 36741 89
imp 36742 89
all 36743
imp 36744 89
imp 36745 89
all 36746
imp 36747 89
imp 36748 89
all 36749
imp 36750 89
imp 36751 89
all 36752
imp 36753 89
= 132 51
imp 36755 197
imp 36756 89
imp 36754 36757
imp 259 35549
all 36759
all 36760
all 36761
imp 36762 1397
imp 36763 89
imp 36764 89
imp 253 36765
imp 36766 89
imp 36767 89
imp 237 36768
imp 36769 89
imp 36770 89
all 36771
imp 36772 89
imp 36773 89
all 36774
imp 36775 89
imp 36776 89
all 36777
imp 36778 89
imp 36779 89
all 36780
imp 36781 89
imp 36782 1420
all 36783
+ 2031 1329
s 36785
+ 36786 1
= 36787 302
imp 36788 89
all 36789
imp 36790 89
+ 307 36785
= 267 36792
imp 36793 89
all 36794
imp 36795 89
imp 36796 89
imp 36791 36797
imp 36798 89
imp 36799 2065
imp 36800 89
imp 292 36801
imp 276 36802
imp 259 36803
all 36804
all 36805
all 36806
imp 36807 1397
imp 36808 89
imp 36809 89
imp 253 36810
imp 36811 89
imp 36812 89
imp 237 36813
imp 36814 89
imp 36815 89
all 36816
imp 36817 89
imp 36818 89
all 36819
imp 36820 89
imp 36821 89
all 36822
imp 36823 89
imp 36824 89
all 36825
imp 36826 89
imp 36827 1420
all 36828
all 36829
spec 1424 260 4245
spec 36830 283 36831
spec 36784 117 36832
spec 36758 17 36833
imp 8823 1571
all 36835
all 36836
all 36837
imp 36838 11832
imp 36839 89
imp 36840 89
imp 253 36841
imp 36842 89
imp 36843 89
imp 237 36844
imp 36845 89
imp 36846 89
all 36847
imp 36848 89
imp 36849 89
all 36850
imp 36851 89
imp 36852 89
all 36853
imp 36854 89
imp 36855 89
all 36856
imp 36857 89
subst 36858 132 0 4245 4245
mp 36715 36834 36859
mp 36662 4245 4245
intro 36861
intro 36862
mp 36663 36860 36863
intro 36864
dne 36865
subst 2890 117 51 36866 18126
subst 33917 51 117 36867 33949
subst 1516 3133 221 36868 36654
subst 36637 5 221 36869 35945
+ 36076 2159
= 267 36871
+ 9992 3519
= 267 36873
mp 36663 36860 33898
intro 36875
dne 36876
subst 1099 17 0 36877 9090
* 260 0
+ 9992 36879
= 1 36880
* 283 0
+ 22214 36882
= 36880 1
+ 260 36882
+ 267 36879
= 36886 3549
mul0 283
law 36888
refl 36885
law 36890
subst 36887 36882 0 36889 36891
+ 1 36879
= 36880 36893
spec 56 260 4245
refl 36883
law 36896
subst 36894 22214 260 36895 36897
subst 36884 36885 9976 36892 36898
subst 36884 9976 260 9978 36899
subst 36881 36883 260 36900 36897
subst 36874 0 17 36878 36901
subst 36872 51 117 36867 36902
subst 31037 3105 221 36870 36903
mp 3135 4245 36904
mp 3136 36905 4245
intro 36906
mp 3139 4245 36907
intro 36908
mp 3137 36661 36909
intro 36910
dne 36911
intro 36912
intro 36913
intro 36914
intro 36915
intro 36916
gen 36917
gen 36918
gen 36919
gen 36920
gen 36921
gen 36922
gen 36923
mp 3151 35398 36924
intro 36925
imp 1199 1665
all 36927
all 36928
imp 3124 36929
all 36930
imp 1417 102
all 36932
all 36933
ind 3124
spec 102 1 4245
intro 36936
gen 36937
gen 36938
mp 36934 36935 36939
* 17 1206
+ 36941 8147
s 36942
+ 36943 1
= 36944 302
imp 36945 89
all 36946
imp 36947 89
+ 307 36942
= 267 36949
imp 36950 89
all 36951
imp 36952 89
imp 36953 89
imp 36948 36954
imp 36955 89
* 5 1206
+ 17 36957
s 36958
+ 36959 1
= 36960 321
imp 36961 89
all 36962
imp 36963 89
+ 326 36958
= 283 36965
imp 36966 89
all 36967
imp 36968 89
imp 36969 89
imp 36964 36970
imp 36971 89
imp 36972 89
imp 36956 36973
imp 36974 89
imp 292 36975
imp 276 36976
imp 33057 36977
all 36978
all 36979
all 36980
= 1478 33064
imp 36982 89
all 36983
imp 36984 89
+ 33069 267
= 132 36986
imp 36987 89
all 36988
imp 36989 89
imp 36990 89
imp 36985 36991
imp 36992 89
imp 36993 33093
imp 36994 89
imp 36995 89
imp 36981 36996
imp 36997 89
imp 36998 89
imp 253 36999
imp 37000 89
imp 37001 89
imp 237 37002
imp 37003 89
imp 37004 89
all 37005
imp 37006 89
imp 37007 89
all 37008
imp 37009 89
imp 37010 89
all 37011
imp 37012 89
imp 37013 89
all 37014
imp 37015 89
* 5 267
+ 37017 3519
= 132 37018
+ 5 36076
= 17 37020
imp 37021 89
imp 37019 37022
imp 37023 89
imp 37024 89
imp 1657 37025
imp 37026 89
imp 37027 89
all 37028
imp 37029 89
imp 37030 89
all 37031
imp 37032 89
imp 37016 37033
* 5 295
+ 37035 2634
= 117 37036
+ 5 10052
= 17 37038
imp 37039 89
imp 37037 37040
imp 37041 89
imp 37042 89
imp 36547 37043
imp 37044 89
imp 37045 89
all 37046
imp 37047 89
imp 37048 89
all 37049
imp 37050 89
imp 3102 37051
all 37052
imp 1000 1571
all 37054
all 37055
all 37056
imp 37057 1179
imp 37058 89
imp 37059 89
imp 253 37060
imp 37061 89
imp 37062 89
imp 237 37063
imp 37064 89
imp 37065 89
all 37066
imp 37067 89
imp 37068 89
all 37069
imp 37070 89
imp 37071 89
all 37072
imp 37073 89
imp 37074 89
all 37075
imp 37076 89
imp 2073 1282
imp 37078 89
imp 37079 89
imp 253 37080
imp 37081 89
imp 37082 89
imp 237 37083
imp 37084 89
imp 37085 89
all 37086
imp 37087 89
imp 37088 89
all 37089
imp 37090 89
imp 37091 89
all 37092
imp 37093 89
imp 37094 89
all 37095
imp 37096 89
+ 316 4178
= 117 37098
* 1 293
+ 5 37100
= 17 37101
imp 37102 89
imp 37099 37103
imp 37104 89
imp 37105 89
imp 37097 37106
imp 37107 89
imp 37108 89
all 37109
imp 37110 89
imp 37111 89
all 37112
imp 37113 89
imp 37077 37114
all 37115
all 37116
+ 35513 897
s 37118
+ 37119 1
= 37120 302
imp 37121 89
all 37122
imp 37123 89
+ 307 37118
= 267 37125
imp 37126 89
all 37127
imp 37128 89
imp 37129 89
imp 37124 37130
imp 37131 89
imp 37132 35545
imp 37133 89
imp 292 37134
imp 276 37135
imp 1000 37136
all 37137
all 37138
all 37139
imp 37140 1179
imp 37141 89
imp 37142 89
imp 253 37143
imp 37144 89
imp 37145 89
imp 237 37146
imp 37147 89
imp 37148 89
all 37149
imp 37150 89
imp 37151 89
all 37152
imp 37153 89
imp 37154 89
all 37155
imp 37156 89
imp 37157 89
all 37158
imp 37159 89
+ 2282 1207
s 37161
+ 37162 1
= 37163 302
imp 37164 89
all 37165
imp 37166 89
+ 307 37161
= 267 37168
imp 37169 89
all 37170
imp 37171 89
imp 37172 89
imp 37167 37173
imp 37174 89
imp 37175 2315
imp 37176 89
imp 292 37177
imp 276 37178
imp 1203 37179
all 37180
all 37181
all 37182
imp 37183 1282
imp 37184 89
imp 37185 89
imp 253 37186
imp 37187 89
imp 37188 89
imp 237 37189
imp 37190 89
imp 37191 89
all 37192
imp 37193 89
imp 37194 89
all 37195
imp 37196 89
imp 37197 89
all 37198
imp 37199 89
imp 37200 89
all 37201
imp 37202 89
* 5 889
+ 37204 1304
= 117 37205
+ 5 14554
= 17 37207
imp 37208 89
imp 37206 37209
imp 37210 89
imp 37211 89
imp 37203 37212
imp 37213 89
imp 37214 89
all 37215
imp 37216 89
imp 37217 89
all 37218
imp 37219 89
imp 37160 37220
all 37221
all 37222
all 37223
spec 1326 132 4245
spec 37224 117 37225
spec 37117 17 37226
spec 37053 5 37227
spec 37034 1 37228
mp 1199 37229 4245
subst 1099 17 1308 4245 9090
+ 17 37017
= 7 37232
imp 37233 89
all 37234
imp 37235 89
= 956 6
imp 37237 89
all 37238
imp 37239 89
= 939 173
imp 37241 89
all 37242
imp 37243 89
imp 191 25567
imp 37244 37245
imp 113 25585
imp 29727 37247
all 37248
spec 130 707 4245
spec 37249 198 37250
spec 37246 1308 37251
= 939 6
imp 37253 89
all 37254
imp 37255 89
imp 32529 37256
spec 180 132 4245
spec 37257 1 37258
imp 29098 1634
imp 37260 89
imp 37261 89
imp 1603 37262
imp 37263 89
imp 37264 89
imp 253 37265
imp 37266 89
imp 37267 89
imp 237 37268
imp 37269 89
imp 37270 89
all 37271
imp 37272 89
imp 37273 89
all 37274
imp 37275 89
imp 37276 89
all 37277
imp 37278 89
imp 37279 89
all 37280
imp 37281 89
imp 37282 32529
spec 36549 5 4245
spec 37283 1 37284
mp 1302 37285 4245
mp 7408 37259 37286
mp 37240 37252 37287
+ 21502 3517
= 174 37289
imp 37290 89
all 37291
imp 37292 89
imp 37236 89
imp 37293 37294
+ 21516 2632
= 255 37296
imp 37297 89
all 37298
imp 37299 89
+ 117 37035
= 7 37301
imp 37302 89
all 37303
imp 37304 89
imp 37305 89
imp 37300 37306
imp 37307 89
imp 37282 37308
imp 2950 37309
= 174 297
imp 37311 89
all 37312
imp 37313 89
= 7 317
imp 37315 89
all 37316
imp 37317 89
imp 37318 89
imp 37314 37319
imp 37320 89
imp 36547 37321
imp 36056 37322
all 37323
= 222 889
imp 37325 89
all 37326
imp 37327 89
+ 35775 7461
= 174 37329
imp 37330 89
all 37331
imp 37332 89
+ 17 37204
= 7 37334
imp 37335 89
all 37336
imp 37337 89
imp 37338 89
imp 37333 37339
imp 37340 89
imp 36573 37341
imp 37328 37342
all 37343
all 37344
+ 1328 1442
= 174 37346
imp 37347 89
all 37348
imp 37349 89
= 7 1346
imp 37351 89
all 37352
imp 37353 89
imp 37354 89
imp 37350 37355
imp 37356 89
imp 36619 37357
imp 3543 37358
all 37359
all 37360
all 37361
spec 1462 260 4245
spec 37362 283 37363
spec 37345 132 37364
spec 37324 5 37365
spec 37310 1 37366
mp 3132 37367 4245
mp 1302 37368 4245
mp 37236 4245 4245
intro 37370
intro 37371
mp 37295 37369 37372
intro 37373
dne 37374
mp 37236 37288 37375
subst 25567 1308 17 37231 37376
intro 37377
mp 1309 4245 4245
intro 37379
intro 37380
mp 1311 4245 37381
intro 37382
dne 37383
mp 1309 37378 37384
intro 37385
mp 1306 4245 4245
intro 37387
intro 37388
mp 1311 4245 37389
intro 37390
dne 37391
mp 1306 37386 37392
intro 37393
mp 1312 4245 4245
intro 37395
intro 37396
mp 1314 4245 37397
intro 37398
dne 37399
mp 1312 37394 37400
intro 37401
mp 1302 4245 4245
intro 37403
intro 37404
mp 1314 4245 37405
intro 37406
dne 37407
mp 1302 37402 37408
intro 37409
mp 1315 37410 4245
mp 35185 4245 37411
intro 37412
gen 37413
mp 1317 4245 37414
intro 37415
dne 37416
mp 1661 4245 37417
intro 37418
gen 37419
mp 1320 37230 37420
intro 37421
dne 37422
intro 37423
gen 37424
gen 37425
intro 37426
gen 37427
mp 36931 36940 37428
intro 37429
gen 37430
gen 37431
mp 3128 36926 37432
intro 37433
imp 3732 3930
imp 37435 89
imp 37436 89
imp 253 37437
imp 37438 89
imp 37439 89
imp 237 37440
imp 37441 89
imp 37442 89
all 37443
imp 37444 89
imp 37445 89
all 37446
imp 37447 89
imp 37448 89
all 37449
imp 37450 89
imp 37451 89
all 37452
imp 37453 89
= 132 37098
imp 37455 37103
imp 37456 89
imp 37457 89
imp 37454 37458
imp 37459 89
imp 37460 89
all 37461
imp 37462 89
imp 37463 89
all 37464
imp 37465 89
imp 35502 37466
+ 37204 2507
= 117 37468
imp 37469 37209
imp 37470 89
imp 37471 89
imp 2506 37472
imp 37473 89
imp 37474 89
all 37475
imp 37476 89
imp 37477 89
all 37478
imp 37479 89
imp 35597 37480
all 37481
imp 1000 2069
all 37483
all 37484
all 37485
imp 37486 1179
imp 37487 89
imp 37488 89
imp 253 37489
imp 37490 89
imp 37491 89
imp 237 37492
imp 37493 89
imp 37494 89
all 37495
imp 37496 89
imp 37497 89
all 37498
imp 37499 89
imp 37500 89
all 37501
imp 37502 89
imp 37503 89
all 37504
imp 37505 89
imp 35789 1282
imp 37507 89
imp 37508 89
imp 253 37509
imp 37510 89
imp 37511 89
imp 237 37512
imp 37513 89
imp 37514 89
all 37515
imp 37516 89
imp 37517 89
all 37518
imp 37519 89
imp 37520 89
all 37521
imp 37522 89
imp 37523 89
all 37524
imp 37525 89
+ 1345 7491
= 117 37527
+ 5 12260
= 17 37529
imp 37530 89
imp 37528 37531
imp 37532 89
imp 37533 89
imp 37526 37534
imp 37535 89
imp 37536 89
all 37537
imp 37538 89
imp 37539 89
all 37540
imp 37541 89
imp 37506 37542
all 37543
all 37544
imp 1000 36595
all 37546
all 37547
all 37548
imp 37549 1179
imp 37550 89
imp 37551 89
imp 253 37552
imp 37553 89
imp 37554 89
imp 237 37555
imp 37556 89
imp 37557 89
all 37558
imp 37559 89
imp 37560 89
all 37561
imp 37562 89
imp 37563 89
all 37564
imp 37565 89
imp 37566 89
all 37567
imp 37568 89
imp 35871 1282
imp 37570 89
imp 37571 89
imp 253 37572
imp 37573 89
imp 37574 89
imp 237 37575
imp 37576 89
imp 37577 89
all 37578
imp 37579 89
imp 37580 89
all 37581
imp 37582 89
imp 37583 89
all 37584
imp 37585 89
imp 37586 89
all 37587
imp 37588 89
+ 913 1304
= 117 37590
+ 5 15528
= 17 37592
imp 37593 89
imp 37591 37594
imp 37595 89
imp 37596 89
imp 37589 37597
imp 37598 89
imp 37599 89
all 37600
imp 37601 89
imp 37602 89
all 37603
imp 37604 89
imp 37569 37605
all 37606
all 37607
all 37608
spec 1326 260 4245
spec 37609 283 37610
spec 37545 132 37611
spec 37482 5 37612
spec 37467 1 37613
mp 3102 37614 4245
= 5 35506
imp 37616 89
imp 35505 37617
imp 37618 89
= 117 35600
= 17 35602
imp 37621 89
imp 37620 37622
imp 37623 89
+ 37100 296
= 37625 1007
= 5 283
imp 2890 89
imp 37627 37628
imp 3732 2868
imp 37630 89
imp 37631 89
imp 253 37632
imp 37633 89
imp 37634 89
imp 237 37635
imp 37636 89
imp 37637 89
all 37638
imp 37639 89
imp 37640 89
all 37641
imp 37642 89
imp 37643 89
all 37644
imp 37645 89
imp 37646 89
all 37647
imp 37648 89
imp 16038 3927
imp 37650 89
imp 37651 89
imp 3732 37652
imp 37653 89
imp 37654 89
imp 253 37655
imp 37656 89
imp 37657 89
imp 237 37658
imp 37659 89
imp 37660 89
all 37661
imp 37662 89
imp 37663 89
all 37664
imp 37665 89
imp 37666 89
all 37667
imp 37668 89
imp 37669 89
all 37670
imp 37671 89
= 17 260
imp 37673 192
imp 37674 89
imp 37672 37675
imp 37649 37676
imp 2506 1519
imp 25282 37678
all 37679
imp 2728 9572
imp 37681 89
imp 37682 89
imp 253 37683
imp 37684 89
imp 37685 89
imp 237 37686
imp 37687 89
imp 37688 89
all 37689
imp 37690 89
imp 37691 89
all 37692
imp 37693 89
imp 37694 89
all 37695
imp 37696 89
imp 37697 89
all 37698
imp 37699 89
imp 2728 9620
imp 37701 89
imp 37702 89
imp 253 37703
imp 37704 89
imp 37705 89
imp 237 37706
imp 37707 89
imp 37708 89
all 37709
imp 37710 89
imp 37711 89
all 37712
imp 37713 89
imp 37714 89
all 37715
imp 37716 89
imp 37717 89
all 37718
imp 37719 89
imp 37720 9643
imp 37700 37721
all 37722
all 37723
imp 18407 1519
imp 23648 37725
all 37726
all 37727
all 37728
imp 1203 9685
all 37730
all 37731
all 37732
imp 37733 1494
imp 37734 89
imp 37735 89
imp 253 37736
imp 37737 89
imp 37738 89
imp 237 37739
imp 37740 89
imp 37741 89
all 37742
imp 37743 89
imp 37744 89
all 37745
imp 37746 89
imp 37747 89
all 37748
imp 37749 89
imp 37750 89
all 37751
imp 37752 89
imp 37733 1282
imp 37754 89
imp 37755 89
imp 253 37756
imp 37757 89
imp 37758 89
imp 237 37759
imp 37760 89
imp 37761 89
all 37762
imp 37763 89
imp 37764 89
all 37765
imp 37766 89
imp 37767 89
all 37768
imp 37769 89
imp 37770 89
all 37771
imp 37772 89
imp 37773 1519
imp 37753 37774
all 37775
all 37776
all 37777
all 37778
+ 4339 1207
s 37780
+ 37781 1
= 37782 302
imp 37783 89
all 37784
imp 37785 89
+ 307 37780
= 267 37787
imp 37788 89
all 37789
imp 37790 89
imp 37791 89
imp 37786 37792
imp 37793 89
imp 37794 4373
imp 37795 89
imp 292 37796
imp 276 37797
imp 1203 37798
all 37799
all 37800
all 37801
imp 37802 1494
imp 37803 89
imp 37804 89
imp 253 37805
imp 37806 89
imp 37807 89
imp 237 37808
imp 37809 89
imp 37810 89
all 37811
imp 37812 89
imp 37813 89
all 37814
imp 37815 89
imp 37816 89
all 37817
imp 37818 89
imp 37819 89
all 37820
imp 37821 89
imp 37802 1282
imp 37823 89
imp 37824 89
imp 253 37825
imp 37826 89
imp 37827 89
imp 237 37828
imp 37829 89
imp 37830 89
all 37831
imp 37832 89
imp 37833 89
all 37834
imp 37835 89
imp 37836 89
all 37837
imp 37838 89
imp 37839 89
all 37840
imp 37841 89
imp 37842 1519
imp 37822 37843
all 37844
all 37845
all 37846
all 37847
all 37848
spec 1527 295 4245
spec 37849 267 37850
spec 37779 260 37851
spec 37729 5 37852
spec 37724 1 37853
spec 37680 283 37854
spec 37677 132 37855
mp 36547 37856 4245
mp 35573 37857 4245
mp 37627 4245 4245
intro 37859
intro 37860
mp 37629 37858 37861
intro 37862
dne 37863
subst 1119 5 283 37864 26318
+ 1005 4178
= 37866 1007
mp 2890 4245 4245
intro 37868
intro 37869
mp 37629 37858 37870
intro 37871
dne 37872
subst 26207 1 132 37873 26216
refl 35600
law 37875
subst 37867 132 1 37874 37876
subst 37626 283 5 37865 37877
subst 25347 37036 35600 37878 4245
mp 37620 4245 37879
+ 1 316
= 37881 1027
+ 260 37100
= 37883 1027
refl 35602
law 37885
subst 37884 132 1 37874 37886
subst 37882 283 5 37865 37887
subst 25320 37038 35602 37888 4245
mp 37621 37880 37889
intro 37890
intro 37891
mp 37039 4245 4245
intro 37893
intro 37894
mp 37041 4245 37895
intro 37896
dne 37897
mp 37039 37892 37898
intro 37899
mp 37037 4245 4245
intro 37901
intro 37902
mp 37041 4245 37903
intro 37904
dne 37905
mp 37037 37900 37906
intro 37907
mp 37042 4245 4245
intro 37909
intro 37910
mp 37044 4245 37911
intro 37912
dne 37913
mp 37042 37908 37914
intro 37915
mp 36547 4245 4245
intro 37917
intro 37918
mp 37044 4245 37919
intro 37920
dne 37921
mp 36547 37916 37922
intro 37923
mp 37045 37924 4245
mp 37624 4245 37925
intro 37926
gen 37927
mp 37047 4245 37928
intro 37929
dne 37930
mp 37619 4245 37931
intro 37932
gen 37933
mp 37050 37615 37934
intro 37935
dne 37936
intro 37937
intro 37938
gen 37939
gen 37940
gen 37941
gen 37942
gen 37943
gen 37944
gen 37945
mp 3121 37434 37946
intro 37947
= 283 132
imp 37949 89
= 5600 709
imp 37951 89
all 37952
imp 37953 89
imp 25553 7408
imp 37954 37955
imp 113 32529
imp 16489 37957
all 37958
spec 130 117 4245
spec 37959 254 37960
spec 37956 5 37961
spec 107 117 4245
mp 7394 37962 37963
= 2341 2327
imp 37965 89
all 37966
imp 37967 89
+ 2332 293
= 132 37969
imp 37970 89
all 37971
imp 37972 89
imp 37973 89
imp 37968 37974
imp 37975 89
= 1465 2343
imp 37977 89
all 37978
imp 37979 89
+ 2348 295
= 17 37981
imp 37982 89
all 37983
imp 37984 89
imp 37985 89
imp 37980 37986
imp 37987 89
imp 37988 89
imp 37976 37989
imp 37990 89
imp 37991 89
imp 35553 37992
imp 37993 89
imp 37994 89
imp 253 37995
imp 37996 89
imp 37997 89
imp 237 37998
imp 37999 89
imp 38000 89
all 38001
imp 38002 89
imp 38003 89
all 38004
imp 38005 89
imp 38006 89
all 38007
imp 38008 89
imp 38009 89
all 38010
imp 38011 89
imp 1599 35549
all 38013
all 38014
all 38015
imp 38016 37262
imp 38017 89
imp 38018 89
imp 253 38019
imp 38020 89
imp 38021 89
imp 237 38022
imp 38023 89
imp 38024 89
all 38025
imp 38026 89
imp 38027 89
all 38028
imp 38029 89
imp 38030 89
all 38031
imp 38032 89
imp 38033 89
all 38034
imp 38035 89
imp 35185 29673
imp 38037 89
imp 38036 38038
imp 38012 38039
imp 26659 38040
imp 25555 89
imp 9461 38042
imp 3752 38043
imp 25826 38044
all 38045
imp 18241 3343
imp 38047 89
imp 38048 89
imp 2451 38049
imp 38050 89
imp 38051 89
imp 253 38052
imp 38053 89
imp 38054 89
imp 237 38055
imp 38056 89
imp 38057 89
all 38058
imp 38059 89
imp 38060 89
all 38061
imp 38062 89
imp 38063 89
all 38064
imp 38065 89
imp 38066 89
all 38067
imp 38068 89
imp 2388 3930
imp 38070 89
imp 38071 89
imp 253 38072
imp 38073 89
imp 38074 89
imp 237 38075
imp 38076 89
imp 38077 89
all 38078
imp 38079 89
imp 38080 89
all 38081
imp 38082 89
imp 38083 89
all 38084
imp 38085 89
imp 38086 89
all 38087
imp 38088 89
imp 29727 1666
imp 38090 89
imp 38089 38091
imp 38069 38092
imp 25830 38093
all 38094
all 38095
imp 2728 17387
imp 38097 89
imp 38098 89
imp 253 38099
imp 38100 89
imp 38101 89
imp 237 38102
imp 38103 89
imp 38104 89
all 38105
imp 38106 89
imp 38107 89
all 38108
imp 38109 89
imp 38110 89
all 38111
imp 38112 89
imp 38113 89
all 38114
imp 38115 89
imp 9541 1668
imp 38116 38117
imp 2679 38118
all 38119
all 38120
all 38121
= 956 889
imp 38123 89
all 38124
imp 38125 89
imp 1203 3202
all 38127
all 38128
all 38129
imp 38130 1494
imp 38131 89
imp 38132 89
imp 253 38133
imp 38134 89
imp 38135 89
imp 237 38136
imp 38137 89
imp 38138 89
all 38139
imp 38140 89
imp 38141 89
all 38142
imp 38143 89
imp 38144 89
all 38145
imp 38146 89
imp 38147 89
all 38148
imp 38149 89
imp 9640 1668
imp 38150 38151
imp 38126 38152
all 38153
all 38154
all 38155
all 38156
imp 1599 9685
all 38158
all 38159
all 38160
imp 38161 1637
imp 38162 89
imp 38163 89
imp 253 38164
imp 38165 89
imp 38166 89
imp 237 38167
imp 38168 89
imp 38169 89
all 38170
imp 38171 89
imp 38172 89
all 38173
imp 38174 89
imp 38175 89
all 38176
imp 38177 89
imp 38178 89
all 38179
imp 38180 89
imp 38181 1668
imp 37753 38182
imp 1532 38183
all 38184
all 38185
all 38186
all 38187
all 38188
+ 4339 1535
s 38190
+ 38191 1
= 38192 302
imp 38193 89
all 38194
imp 38195 89
+ 307 38190
= 267 38197
imp 38198 89
all 38199
imp 38200 89
imp 38201 89
imp 38196 38202
imp 38203 89
imp 38204 4373
imp 38205 89
imp 292 38206
imp 276 38207
imp 1203 38208
all 38209
all 38210
all 38211
imp 38212 1494
imp 38213 89
imp 38214 89
imp 253 38215
imp 38216 89
imp 38217 89
imp 237 38218
imp 38219 89
imp 38220 89
all 38221
imp 38222 89
imp 38223 89
all 38224
imp 38225 89
imp 38226 89
all 38227
imp 38228 89
imp 38229 89
all 38230
imp 38231 89
imp 1599 38208
all 38233
all 38234
all 38235
imp 38236 1637
imp 38237 89
imp 38238 89
imp 253 38239
imp 38240 89
imp 38241 89
imp 237 38242
imp 38243 89
imp 38244 89
all 38245
imp 38246 89
imp 38247 89
all 38248
imp 38249 89
imp 38250 89
all 38251
imp 38252 89
imp 38253 89
all 38254
imp 38255 89
imp 38256 1668
imp 38232 38257
imp 1532 38258
all 38259
all 38260
all 38261
all 38262
all 38263
all 38264
imp 36056 38265
spec 1679 267 4245
spec 38266 260 38267
mp 2950 38268 4245
spec 38189 132 38269
spec 38157 283 38270
spec 38122 117 38271
spec 38096 17 38272
spec 38046 5 38273
spec 38041 1 38274
imp 25168 89
imp 38276 25585
imp 30053 38277
spec 215 283 4245
spec 38278 132 38279
mp 2955 38280 4245
mp 37950 38281 4245
mp 26543 38275 38282
mp 3003 38283 4245
mp 3023 38284 4245
mp 1661 4245 4245
intro 38286
intro 38287
mp 1667 38285 38288
intro 38289
dne 38290
mp 1661 37964 38291
mp 3027 4245 38292
intro 38293
imp 25347 7408
spec 115 117 4245
spec 38295 5 38296
imp 38016 15877
imp 38298 89
imp 38299 89
imp 253 38300
imp 38301 89
imp 38302 89
imp 237 38303
imp 38304 89
imp 38305 89
all 38306
imp 38307 89
imp 38308 89
all 38309
imp 38310 89
imp 38311 89
all 38312
imp 38313 89
imp 38314 89
all 38315
imp 38316 89
imp 38036 25323
imp 38317 38318
imp 3756 2360
imp 38320 89
imp 38321 89
imp 253 38322
imp 38323 89
imp 38324 89
imp 237 38325
imp 38326 89
imp 38327 89
all 38328
imp 38329 89
imp 38330 89
all 38331
imp 38332 89
imp 38333 89
all 38334
imp 38335 89
imp 38336 89
all 38337
imp 38338 89
imp 9461 25350
imp 38339 38340
all 38341
imp 2388 35612
imp 38343 89
imp 38344 89
imp 253 38345
imp 38346 89
imp 38347 89
imp 237 38348
imp 38349 89
imp 38350 89
all 38351
imp 38352 89
imp 38353 89
all 38354
imp 38355 89
imp 38356 89
all 38357
imp 38358 89
imp 38359 89
all 38360
imp 38361 89
imp 38089 25379
imp 38362 38363
all 38364
all 38365
all 9544
all 38367
imp 38130 1282
imp 38369 89
imp 38370 89
imp 253 38371
imp 38372 89
imp 38373 89
imp 237 38374
imp 38375 89
imp 38376 89
all 38377
imp 38378 89
imp 38379 89
all 38380
imp 38381 89
imp 38382 89
all 38383
imp 38384 89
imp 38385 89
all 38386
imp 38387 89
imp 38388 1519
imp 38150 38389
all 38390
all 38391
all 38392
all 38393
+ 9648 1207
s 38395
+ 38396 1
= 38397 302
imp 38398 89
all 38399
imp 38400 89
+ 307 38395
= 267 38402
imp 38403 89
all 38404
imp 38405 89
imp 38406 89
imp 38401 38407
imp 38408 89
imp 38409 9681
imp 38410 89
imp 292 38411
imp 276 38412
imp 1203 38413
all 38414
all 38415
all 38416
imp 38417 1494
imp 38418 89
imp 38419 89
imp 253 38420
imp 38421 89
imp 38422 89
imp 237 38423
imp 38424 89
imp 38425 89
all 38426
imp 38427 89
imp 38428 89
all 38429
imp 38430 89
imp 38431 89
all 38432
imp 38433 89
imp 38434 89
all 38435
imp 38436 89
imp 38417 1282
imp 38438 89
imp 38439 89
imp 253 38440
imp 38441 89
imp 38442 89
imp 237 38443
imp 38444 89
imp 38445 89
all 38446
imp 38447 89
imp 38448 89
all 38449
imp 38450 89
imp 38451 89
all 38452
imp 38453 89
imp 38454 89
all 38455
imp 38456 89
imp 38457 1519
imp 38437 38458
all 38459
all 38460
all 38461
all 38462
all 38463
spec 1527 267 4245
spec 38464 260 38465
spec 38394 132 38466
spec 38368 117 38467
spec 38366 17 38468
spec 38342 5 38469
spec 38319 1 38470
imp 8823 35549
all 38472
all 38473
all 38474
imp 38475 11832
imp 38476 89
imp 38477 89
imp 253 38478
imp 38479 89
imp 38480 89
imp 237 38481
imp 38482 89
imp 38483 89
all 38484
imp 38485 89
imp 38486 89
all 38487
imp 38488 89
imp 38489 89
all 38490
imp 38491 89
imp 38492 89
all 38493
imp 38494 89
subst 38495 283 132 4245 4245
mp 1595 38471 38496
mp 3023 38497 4245
mp 1518 38498 25541
intro 38499
dne 38500
mp 1515 38297 38501
mp 3027 4245 38502
intro 38503
mp 37950 38294 38504
intro 38505
dne 38506
intro 38507
intro 38508
intro 38509
intro 38510
gen 38511
gen 38512
gen 38513
gen 38514
gen 38515
gen 38516
gen 38517
gen 38518
mp 3039 37948 38519
intro 38520
* 17 0
+ 5 38522
+ 5 70
= 38523 38524
imp 38525 89
all 38526
imp 38527 89
spec 2942 0 4245
* 5 0
+ 1 38530
= 38531 38531
spec 38526 0 4245
refl 38531
law 38534
mp 38532 38533 38535
intro 38536
mp 38528 38529 38537
intro 38538
gen 38539
gen 38540
mp 2946 38521 38541
intro 38542
imp 209 89
spec 705 1 4245
spec 704 5 38545
mp 38544 38546 4245
mp 191 4245 38547
intro 38548
dne 38549
intro 38550
gen 38551
gen 38552
mp 2936 38543 38553
intro 38554
= 118 267
imp 38556 89
all 38557
= 255 267
imp 38559 89
all 38560
imp 38561 89
spec 7400 260 7413
mp 7390 38563 7415
imp 816 89
imp 38562 38565
= 2341 896
imp 38567 89
all 38568
imp 38569 89
imp 3223 9762
imp 38571 89
imp 38572 89
imp 3206 38573
imp 38574 89
imp 38575 89
imp 253 38576
imp 38577 89
imp 38578 89
imp 237 38579
imp 38580 89
imp 38581 89
all 38582
imp 38583 89
imp 38584 89
all 38585
imp 38586 89
imp 38587 89
all 38588
imp 38589 89
imp 38590 89
all 38591
imp 38592 89
= 708 295
imp 38594 89
all 38595
imp 38596 89
imp 38597 1666
imp 38598 89
imp 38593 38599
imp 3366 38600
imp 38570 38601
= 2324 894
imp 38603 89
all 38604
imp 38605 89
imp 29674 89
imp 18526 38607
imp 34114 38608
imp 38606 38609
all 38610
= 2729 1206
imp 38612 89
all 38613
imp 38614 89
imp 16338 9714
imp 38616 89
imp 38617 89
imp 16875 38618
imp 38619 89
imp 38620 89
imp 253 38621
imp 38622 89
imp 38623 89
imp 237 38624
imp 38625 89
imp 38626 89
all 38627
imp 38628 89
imp 38629 89
all 38630
imp 38631 89
imp 38632 89
all 38633
imp 38634 89
imp 38635 89
all 38636
imp 38637 89
imp 25156 1666
imp 38639 89
imp 18585 38640
imp 38638 38641
imp 38615 38642
all 38643
all 38644
= 3207 1204
imp 38646 89
all 38647
imp 38648 89
imp 23328 25622
imp 38649 38650
all 38651
all 38652
all 38653
imp 5772 1668
imp 5709 38655
imp 35008 38656
all 38657
all 38658
all 38659
all 38660
imp 8233 1668
imp 21703 38662
imp 1532 38663
all 38664
all 38665
all 38666
all 38667
all 38668
+ 6057 1535
s 38670
+ 38671 1
= 38672 302
imp 38673 89
all 38674
imp 38675 89
+ 307 38670
= 267 38677
imp 38678 89
all 38679
imp 38680 89
imp 38681 89
imp 38676 38682
imp 38683 89
imp 38684 6090
imp 38685 89
imp 292 38686
imp 276 38687
imp 1203 38688
all 38689
all 38690
all 38691
imp 38692 1494
imp 38693 89
imp 38694 89
imp 253 38695
imp 38696 89
imp 38697 89
imp 237 38698
imp 38699 89
imp 38700 89
all 38701
imp 38702 89
imp 38703 89
all 38704
imp 38705 89
imp 38706 89
all 38707
imp 38708 89
imp 38709 89
all 38710
imp 38711 89
imp 1599 38688
all 38713
all 38714
all 38715
imp 38716 1637
imp 38717 89
imp 38718 89
imp 253 38719
imp 38720 89
imp 38721 89
imp 237 38722
imp 38723 89
imp 38724 89
all 38725
imp 38726 89
imp 38727 89
all 38728
imp 38729 89
imp 38730 89
all 38731
imp 38732 89
imp 38733 89
all 38734
imp 38735 89
imp 38736 1668
imp 38712 38737
imp 1532 38738
all 38739
all 38740
all 38741
all 38742
all 38743
all 38744
imp 3155 38745
spec 1679 896 4245
spec 38746 889 38747
mp 2672 38748 4245
spec 38669 293 38749
spec 38661 267 38750
spec 38654 17 38751
spec 38645 5 38752
spec 38611 260 38753
spec 38602 283 38754
= 14532 14476
imp 38756 26931
imp 3159 38757
= 3207 17
imp 38759 89
all 38760
imp 38761 89
= 13 15436
imp 38763 27083
imp 38762 38764
all 38765
spec 1702 293 4245
spec 38766 295 38767
spec 38758 267 38768
mp 2679 38769 4245
mp 2681 38770 4245
mp 28751 38755 38771
mp 2888 38772 4245
mp 2784 38773 4245
mp 38562 4245 4245
intro 38775
intro 38776
mp 38566 38774 38777
intro 38778
dne 38779
mp 38562 38564 38780
= 1832 267
= 4866 295
imp 3564 37627
= 25029 260
imp 38785 89
all 38786
imp 38787 89
imp 38788 89
imp 25028 38789
imp 38790 89
imp 3981 38791
imp 38792 89
imp 38784 38793
imp 38794 89
imp 16141 23575
= 31228 267
imp 38797 89
all 38798
imp 38799 89
imp 38800 89
imp 31227 38801
imp 38802 89
imp 3427 38803
imp 38804 89
imp 38796 38805
imp 38806 89
imp 38807 26207
+ 267 7461
= 38809 7472
imp 38810 89
all 38811
imp 38812 89
imp 38813 89
all 38814
imp 38815 89
= 35327 1955
imp 38817 89
all 38818
imp 38819 89
imp 38820 89
all 38821
imp 38822 89
imp 23601 1119
all 38824
imp 191 38825
imp 38823 38826
spec 35364 1 35365
spec 38827 267 38828
+ 13116 7461
+ 16957 2507
= 38830 38831
imp 38832 89
all 38833
imp 38834 89
imp 38835 89
all 38836
imp 38837 89
+ 13010 1329
+ 1805 7491
= 38839 38840
imp 38841 89
all 38842
imp 38843 89
imp 38844 89
all 38845
imp 38846 89
+ 295 1329
= 38848 7492
imp 38849 89
all 38850
imp 38851 89
imp 38852 89
all 38853
imp 38854 89
imp 38847 38855
+ 15492 897
= 38857 13030
imp 38858 89
all 38859
imp 38860 89
imp 38861 89
all 38862
imp 38863 89
+ 293 897
= 38865 13039
imp 38866 89
all 38867
imp 38868 89
imp 38869 89
all 38870
imp 38871 89
imp 38864 38872
all 38873
spec 13068 283 13069
spec 38874 1 38875
spec 38856 117 38876
= 13073 38831
imp 38878 89
all 38879
imp 38880 89
imp 38881 89
all 38882
imp 38883 89
= 38830 13081
imp 38885 89
all 38886
imp 38887 89
imp 38888 89
all 38889
imp 38890 89
+ 32068 1329
= 38892 13091
imp 38893 89
all 38894
imp 38895 89
imp 38896 89
all 38897
imp 38898 89
= 38892 7501
imp 38900 89
all 38901
imp 38902 89
imp 38903 89
all 38904
imp 38905 89
imp 13106 38906
imp 38899 38907
+ 293 267
+ 38909 897
= 38910 13039
imp 38911 89
all 38912
imp 38913 89
imp 38914 89
all 38915
imp 38916 89
= 38910 10288
imp 38918 89
all 38919
imp 38920 89
imp 38921 89
all 38922
imp 38923 89
imp 13131 38924
imp 38917 38925
all 38926
spec 13152 12997 13153
spec 38927 0 38928
spec 38908 8953 38929
= 14521 14476
= 12107 15436
imp 34887 38899
imp 34114 38933
imp 34046 38934
imp 38932 38935
imp 10479 38936
= 12109 2186
+ 117 267
+ 38939 897
= 38940 13537
imp 38941 89
all 38942
imp 38943 89
imp 38944 89
all 38945
imp 38946 89
imp 34917 38947
imp 34180 38948
imp 34140 38949
imp 38938 38950
imp 5361 38951
all 38952
= 20515 15418
+ 117 295
+ 38955 8147
= 38956 13681
imp 38957 89
all 38958
imp 38959 89
imp 38960 89
all 38961
imp 38962 89
imp 34967 38963
imp 34243 38964
imp 34223 38965
imp 38954 38966
imp 5372 38967
all 38968
all 38969
+ 1206 894
= 38971 12836
imp 34998 13832
imp 23395 38973
imp 34299 38974
imp 38972 38975
imp 5591 38976
all 38977
all 38978
all 38979
+ 1204 1206
= 38981 3777
imp 34320 11135
imp 38983 89
imp 38984 89
imp 5955 38985
imp 38986 89
imp 38987 89
imp 253 38988
imp 38989 89
imp 38990 89
imp 237 38991
imp 38992 89
imp 38993 89
all 38994
imp 38995 89
imp 38996 89
all 38997
imp 38998 89
imp 38999 89
all 39000
imp 39001 89
imp 39002 89
all 39003
imp 39004 89
imp 35028 14013
imp 34399 39006
imp 39005 39007
imp 38982 39008
imp 5794 39009
all 39010
all 39011
all 39012
all 39013
+ 1533 1204
= 39015 13414
imp 6098 5990
imp 39017 89
imp 39018 89
imp 253 39019
imp 39020 89
imp 39021 89
imp 237 39022
imp 39023 89
imp 39024 89
all 39025
imp 39026 89
imp 39027 89
all 39028
imp 39029 89
imp 39030 89
all 39031
imp 39032 89
imp 39033 89
all 39034
imp 39035 89
imp 39036 2642
imp 34449 39037
imp 11341 39038
imp 39016 39039
imp 6033 39040
all 39041
all 39042
all 39043
all 39044
all 39045
= 6237 12826
imp 11503 2610
imp 39048 89
imp 39049 89
imp 253 39050
imp 39051 89
imp 39052 89
imp 237 39053
imp 39054 89
imp 39055 89
all 39056
imp 39057 89
imp 39058 89
all 39059
imp 39060 89
imp 39061 89
all 39062
imp 39063 89
imp 39064 89
all 39065
imp 39066 89
imp 39067 2642
imp 30494 39068
imp 11499 39069
imp 39047 39070
imp 6258 39071
all 39072
all 39073
all 39074
all 39075
all 39076
all 39077
= 2275 13270
imp 11604 2423
imp 39080 89
imp 39081 89
imp 253 39082
imp 39083 89
imp 39084 89
imp 237 39085
imp 39086 89
imp 39087 89
all 39088
imp 39089 89
imp 39090 89
all 39091
imp 39092 89
imp 39093 89
all 39094
imp 39095 89
imp 39096 89
all 39097
imp 39098 89
imp 39099 20986
imp 17372 39100
imp 39079 39101
imp 6484 39102
all 39103
all 39104
all 39105
all 39106
all 39107
all 39108
all 39109
imp 24538 2562
imp 39111 89
imp 39112 89
imp 253 39113
imp 39114 89
imp 39115 89
imp 237 39116
imp 39117 89
imp 39118 89
all 39119
imp 39120 89
imp 39121 89
all 39122
imp 39123 89
imp 39124 89
all 39125
imp 39126 89
imp 39127 89
all 39128
imp 39129 89
imp 39130 21039
imp 2534 39131
imp 6702 39132
all 39133
all 39134
all 39135
all 39136
all 39137
all 39138
all 39139
all 39140
= 6919 2273
+ 6932 2283
s 39143
+ 39144 1
= 39145 302
imp 39146 89
all 39147
imp 39148 89
+ 307 39143
= 267 39150
imp 39151 89
all 39152
imp 39153 89
imp 39154 89
imp 39149 39155
imp 39156 89
imp 39157 6965
imp 39158 89
imp 292 39159
imp 276 39160
imp 2447 39161
all 39162
all 39163
all 39164
imp 39165 2562
imp 39166 89
imp 39167 89
imp 253 39168
imp 39169 89
imp 39170 89
imp 237 39171
imp 39172 89
imp 39173 89
all 39174
imp 39175 89
imp 39176 89
all 39177
imp 39178 89
imp 39179 89
all 39180
imp 39181 89
imp 39182 89
all 39183
imp 39184 89
imp 2384 39161
all 39186
all 39187
all 39188
imp 39189 2423
imp 39190 89
imp 39191 89
imp 253 39192
imp 39193 89
imp 39194 89
imp 237 39195
imp 39196 89
imp 39197 89
all 39198
imp 39199 89
imp 39200 89
all 39201
imp 39202 89
imp 39203 89
all 39204
imp 39205 89
imp 39206 89
all 39207
imp 39208 89
imp 2280 39161
all 39210
all 39211
all 39212
imp 39213 2610
imp 39214 89
imp 39215 89
imp 253 39216
imp 39217 89
imp 39218 89
imp 237 39219
imp 39220 89
imp 39221 89
all 39222
imp 39223 89
imp 39224 89
all 39225
imp 39226 89
imp 39227 89
all 39228
imp 39229 89
imp 39230 89
all 39231
imp 39232 89
imp 39233 2642
imp 39209 39234
imp 39185 39235
imp 2534 39236
imp 39142 39237
all 39238
all 39239
all 39240
all 39241
all 39242
all 39243
all 39244
all 39245
all 39246
spec 2657 894 4245
spec 39247 896 39248
spec 39141 889 39249
spec 39110 295 39250
spec 39078 293 39251
spec 39046 267 39252
spec 39014 260 39253
spec 38980 117 39254
spec 38970 17 39255
spec 38953 283 39256
spec 38937 132 39257
mp 3423 39258 4245
= 12107 1
subst 39260 4215 14476 4245 14525
mp 38931 39259 39261
mp 3262 39262 4245
mp 3366 39263 4245
mp 3314 39264 4245
mp 38891 38930 39265
+ 16957 7461
= 39267 13081
imp 39268 89
all 39269
imp 39270 89
imp 39271 89
all 39272
imp 39273 89
+ 13679 1329
= 39275 7501
imp 39276 89
all 39277
imp 39278 89
imp 39279 89
all 39280
imp 39281 89
+ 13679 7491
= 14673 39283
imp 39284 89
all 39285
imp 39286 89
imp 39287 89
all 39288
imp 39289 89
imp 39282 39290
spec 14692 8953 14693
spec 39291 0 39292
subst 18046 118 267 4245 18049
subst 19178 118 8953 18047 39294
spec 2667 267 4245
subst 14704 267 8953 39295 39296
mp 39274 39293 39297
mp 38884 39266 39298
mp 38838 38877 39299
mp 38816 38829 39300
spec 3 1 4245
s 32037
+ 39303 1
= 39304 5
imp 39305 89
all 39306
imp 39307 89
= 39304 623
imp 39309 89
all 39310
imp 39311 89
imp 113 39312
imp 3491 39313
= 39304 16480
imp 39315 89
all 39316
imp 39317 89
imp 113 39318
imp 23742 39319
all 39320
= 39304 140
imp 39322 89
all 39323
imp 39324 89
imp 113 39325
imp 641 39326
all 39327
all 39328
spec 1695 0 4245
spec 39329 117 39330
spec 39321 1 39331
spec 39314 1 39332
imp 35210 3491
imp 35235 378
all 39335
imp 4469 378
all 39337
all 39338
imp 4537 378
all 39340
all 39341
all 39342
imp 18422 39343
spec 1435 894 4245
spec 39344 896 39345
mp 3155 39346 4245
spec 39339 295 39347
spec 39336 117 39348
spec 39334 17 39349
mp 3366 39350 4245
mp 511 39333 39351
spec 97 1 4245
mp 97 39352 39353
subst 39308 118 267 4245 39354
subst 31227 2 1 39302 39355
mp 25045 39301 39356
spec 38808 5 39357
mp 38795 39358 4245
subst 1119 5 1 39359 26318
subst 18045 118 267 4245 18050
subst 38783 1 5 39360 39361
mp 38782 4245 39362
intro 39363
gen 39364
mp 38558 38781 39365
intro 39366
dne 39367
intro 39368
intro 39369
intro 39370
intro 39371
intro 39372
intro 39373
intro 39374
intro 39375
gen 39376
gen 39377
gen 39378
gen 39379
gen 39380
gen 39381
gen 39382
gen 39383
gen 39384
gen 39385
gen 39386
gen 39387
mp 2932 38555 39388
intro 39389
+ 5 38530
+ 0 59
= 39391 39392
imp 39393 89
all 39394
imp 39395 89
spec 2665 0 4245
+ 1 9104
+ 0 52
= 39398 39399
spec 39394 51 4245
= 39391 1
* 5 51
+ 0 39403
= 1 39404
= 39404 1
= 39404 2
spec 53 1 4245
refl 39399
law 39409
subst 39407 52 1 39408 39410
subst 39406 2 1 39302 39411
subst 39405 39399 1 39412 39410
+ 1 0
add0 1
law 39415
= 39391 8
mul0 1
law 39418
refl 39398
law 39420
subst 39417 9104 0 39419 39421
subst 39402 39414 1 39416 39422
subst 39402 1 39399 39413 39423
mp 39400 39401 39424
intro 39425
mp 39396 39397 39426
intro 39427
gen 39428
mp 2668 39390 39429
intro 39430
= 939 21627
imp 39432 89
all 39433
imp 39434 89
+ 21632 260
= 132 39436
imp 39437 89
all 39438
imp 39439 89
imp 39440 89
imp 39435 39441
imp 39442 89
imp 39443 21656
imp 39444 89
imp 39445 89
imp 21624 39446
imp 39447 89
imp 39448 89
imp 253 39449
imp 39450 89
imp 39451 89
imp 237 39452
imp 39453 89
imp 39454 89
all 39455
imp 39456 89
imp 39457 89
all 39458
imp 39459 89
imp 39460 89
all 39461
imp 39462 89
imp 39463 89
all 39464
imp 39465 89
imp 39466 89
all 39467
imp 39468 89
imp 39469 89
all 39470
spec 10190 2533 10244
* 8147 283
+ 39473 21355
= 4178 39474
imp 39475 89
all 39476
imp 39477 89
= 4178 39473
imp 39479 89
all 39480
imp 39481 89
* 1206 17
* 39483 260
= 2507 39484
imp 39485 89
all 39486
imp 39487 89
+ 39484 5
= 2507 39489
imp 39490 89
all 39491
imp 39492 89
imp 39493 21381
imp 39488 39494
imp 22274 22270
imp 22266 39496
all 39497
* 7995 132
spec 1729 267 4245
spec 39498 39499 39500
spec 39495 2631 39501
* 896 132
* 1 39503
* 894 283
* 5 39505
= 39506 1
* 132 896
* 1 39508
= 1 39473
= 39473 1
* 12260 132
* 913 283
= 39513 1
= 39506 59
= 8149 15528
spec 66 896 4245
spec 39516 132 39517
refl 39504
law 39519
subst 39515 39503 39508 39518 39520
* 913 1
* 5 8149
= 39522 39523
spec 85 896 22142
spec 39524 132 39525
subst 39514 39504 39509 39521 39526
= 39473 12314
spec 39516 1 39517
refl 39499
law 39530
subst 39528 7995 12260 39529 39531
subst 39511 39512 39509 39527 39532
subst 39510 39499 39509 39533 39531
subst 39507 39509 39499 39534 39521
spec 22651 39503 22652
= 1478 21798
imp 39537 89
all 39538
imp 39539 89
+ 21803 267
= 132 39541
imp 39542 89
all 39543
imp 39544 89
imp 39545 89
imp 39540 39546
imp 39547 89
imp 39548 21827
imp 39549 89
imp 39550 89
imp 21795 39551
imp 39552 89
imp 39553 89
imp 253 39554
imp 39555 89
imp 39556 89
imp 237 39557
imp 39558 89
imp 39559 89
all 39560
imp 39561 89
imp 39562 89
all 39563
imp 39564 89
imp 39565 89
all 39566
imp 39567 89
imp 39568 89
all 39569
imp 39570 89
imp 39571 22312
imp 34046 39572
imp 10479 39573
imp 22412 22322
imp 34140 39575
imp 5361 39576
all 39577
imp 22511 22423
imp 34947 39579
imp 5372 39580
all 39581
all 39582
= 255 13876
imp 39584 89
all 39585
imp 39586 89
imp 39587 5632
all 39588
all 39589
all 39590
s 13404
* 39592 117
s 39593
= 939 39594
imp 39595 89
all 39596
imp 39597 89
* 1 39594
+ 39599 260
= 132 39600
imp 39601 89
all 39602
imp 39603 89
imp 39604 89
imp 39598 39605
imp 39606 89
* 39592 5
s 39608
= 956 39609
imp 39610 89
all 39611
imp 39612 89
* 1 39609
+ 39614 283
= 17 39615
imp 39616 89
all 39617
imp 39618 89
imp 39619 89
imp 39613 39620
imp 39621 89
imp 39622 89
imp 39607 39623
imp 39624 89
imp 39625 89
imp 39591 39626
imp 39627 89
imp 39628 89
imp 253 39629
imp 39630 89
imp 39631 89
imp 237 39632
imp 39633 89
imp 39634 89
all 39635
imp 39636 89
imp 39637 89
all 39638
imp 39639 89
imp 39640 89
all 39641
imp 39642 89
imp 39643 89
all 39644
imp 39645 89
imp 39646 2261
imp 23968 39647
imp 5591 39648
all 39649
all 39650
all 39651
imp 2190 5855
all 39653
all 39654
all 39655
imp 39656 2230
imp 39657 89
imp 39658 89
imp 253 39659
imp 39660 89
imp 39661 89
imp 237 39662
imp 39663 89
imp 39664 89
all 39665
imp 39666 89
imp 39667 89
all 39668
imp 39669 89
imp 39670 89
all 39671
imp 39672 89
imp 39673 89
all 39674
imp 39675 89
imp 39676 2261
imp 21703 39677
imp 5794 39678
all 39679
all 39680
all 39681
all 39682
= 6031 2184
+ 6057 1207
s 39685
+ 39686 1
= 39687 302
imp 39688 89
all 39689
imp 39690 89
+ 307 39685
= 267 39692
imp 39693 89
all 39694
imp 39695 89
imp 39696 89
imp 39691 39697
imp 39698 89
imp 39699 6090
imp 39700 89
imp 292 39701
imp 276 39702
imp 1203 39703
all 39704
all 39705
all 39706
imp 39707 1494
imp 39708 89
imp 39709 89
imp 253 39710
imp 39711 89
imp 39712 89
imp 237 39713
imp 39714 89
imp 39715 89
all 39716
imp 39717 89
imp 39718 89
all 39719
imp 39720 89
imp 39721 89
all 39722
imp 39723 89
imp 39724 89
all 39725
imp 39726 89
imp 2190 39703
all 39728
all 39729
all 39730
imp 39731 2230
imp 39732 89
imp 39733 89
imp 253 39734
imp 39735 89
imp 39736 89
imp 237 39737
imp 39738 89
imp 39739 89
all 39740
imp 39741 89
imp 39742 89
all 39743
imp 39744 89
imp 39745 89
all 39746
imp 39747 89
imp 39748 89
all 39749
imp 39750 89
imp 39751 2261
imp 39727 39752
imp 39684 39753
all 39754
all 39755
all 39756
all 39757
all 39758
spec 2270 894 4245
spec 39759 896 39760
spec 39683 889 39761
spec 39652 267 39762
spec 39583 260 39763
spec 39578 5 39764
spec 39574 1 39765
mp 3423 39766 4245
mp 3262 39767 4245
mp 39466 39768 4245
mp 22309 39769 22656
intro 39770
dne 39771
mp 22307 39536 39772
subst 21381 39504 39499 39535 39773
mp 39482 39502 39774
+ 39499 2631
= 22160 1
+ 117 39499
+ 39778 283
+ 132 39473
+ 39780 260
= 39781 1
+ 39509 2631
= 1 39474
+ 1 21355
= 39474 39785
refl 39776
law 39787
subst 39786 39499 39509 39533 39788
subst 39784 39776 39783 39789 39788
+ 39509 117
+ 39791 283
* 283 894
* 5 39793
+ 39794 132
+ 39795 1
+ 39794 133
= 39796 39797
* 260 1206
* 17 39799
+ 39800 5
+ 39801 1
+ 39800 8
= 39802 39803
all 39804
spec 23 39509 4245
spec 39805 117 39806
spec 39798 283 39807
= 39781 14707
= 39780 1
+ 117 39509
spec 4867 39509 4868
= 39780 133
refl 39778
law 39814
subst 39813 39499 39509 39533 39815
subst 39810 39811 39791 39812 39816
refl 39779
law 39818
subst 39809 39778 39791 39817 39819
subst 39782 39792 39783 39808 39820
subst 39782 39783 39776 39790 39821
= 14707 39781
= 1 3107
= 1 39780
= 39778 1448
+ 17 21401
= 39827 1304
imp 39828 89
imp 39826 39829
= 4215 14476
= 4314 15436
* 8149 283
+ 132 39833
= 39834 3107
+ 117 1441
= 39836 3519
imp 39837 89
imp 39835 39838
imp 39839 89
imp 39571 39840
imp 34094 39841
imp 34114 39842
imp 39832 39843
imp 10479 39844
= 4326 2186
* 4779 260
+ 283 39847
= 39848 37017
+ 132 1303
= 39850 2634
imp 39851 89
imp 39849 39852
imp 39853 89
imp 22412 39854
imp 34160 39855
imp 34180 39856
imp 39846 39857
imp 5361 39858
all 39859
= 4548 15418
* 4798 17
+ 260 39862
= 39863 37035
+ 283 2511
= 39865 4178
imp 39866 89
imp 39864 39867
imp 39868 89
imp 22511 39869
imp 35262 39870
imp 30253 39871
imp 39861 39872
imp 5372 39873
all 39874
all 39875
= 4560 12836
* 11290 17
+ 267 39878
= 39879 2003
+ 260 2511
= 39881 391
imp 39882 89
imp 39880 39883
imp 39884 89
imp 39646 39885
imp 15146 39886
imp 31099 39887
imp 39877 39888
imp 5591 39889
all 39890
all 39891
all 39892
+ 1206 1204
= 39894 3777
imp 20820 18769
imp 39896 89
imp 39897 89
imp 17091 39898
imp 39899 89
imp 39900 89
imp 253 39901
imp 39902 89
imp 39903 89
imp 237 39904
imp 39905 89
imp 39906 89
all 39907
imp 39908 89
imp 39909 89
all 39910
imp 39911 89
imp 39912 89
all 39913
imp 39914 89
imp 39915 89
all 39916
imp 39917 89
= 255 14057
imp 39919 89
all 39920
imp 39921 89
imp 39922 5855
all 39923
all 39924
all 39925
s 13550
* 39927 117
s 39928
= 939 39929
imp 39930 89
all 39931
imp 39932 89
* 1 39929
+ 39934 260
= 132 39935
imp 39936 89
all 39937
imp 39938 89
imp 39939 89
imp 39933 39940
imp 39941 89
* 39927 5
s 39943
= 956 39944
imp 39945 89
all 39946
imp 39947 89
* 1 39944
+ 39949 283
= 17 39950
imp 39951 89
all 39952
imp 39953 89
imp 39954 89
imp 39948 39955
imp 39956 89
imp 39957 89
imp 39942 39958
imp 39959 89
imp 39960 89
imp 39926 39961
imp 39962 89
imp 39963 89
imp 253 39964
imp 39965 89
imp 39966 89
imp 237 39967
imp 39968 89
imp 39969 89
all 39970
imp 39971 89
imp 39972 89
all 39973
imp 39974 89
imp 39975 89
all 39976
imp 39977 89
imp 39978 89
all 39979
imp 39980 89
* 27797 17
+ 295 39982
= 39983 2003
imp 39984 2514
imp 39985 89
imp 39981 39986
imp 15250 39987
imp 39918 39988
imp 39895 39989
imp 5794 39990
all 39991
all 39992
all 39993
all 39994
+ 1204 1533
= 39996 13414
= 255 14195
imp 39998 89
all 39999
imp 40000 89
imp 40001 6094
all 40002
all 40003
all 40004
s 13695
* 40006 117
s 40007
= 939 40008
imp 40009 89
all 40010
imp 40011 89
* 1 40008
+ 40013 260
= 132 40014
imp 40015 89
all 40016
imp 40017 89
imp 40018 89
imp 40012 40019
imp 40020 89
* 40006 5
s 40022
= 956 40023
imp 40024 89
all 40025
imp 40026 89
* 1 40023
+ 40028 283
= 17 40029
imp 40030 89
all 40031
imp 40032 89
imp 40033 89
imp 40027 40034
imp 40035 89
imp 40036 89
imp 40021 40037
imp 40038 89
imp 40039 89
imp 40005 40040
imp 40041 89
imp 40042 89
imp 253 40043
imp 40044 89
imp 40045 89
imp 237 40046
imp 40047 89
imp 40048 89
all 40049
imp 40050 89
imp 40051 89
all 40052
imp 40053 89
imp 40054 89
all 40055
imp 40056 89
imp 40057 89
all 40058
imp 40059 89
* 32994 17
+ 283 40061
= 40062 2003
imp 40063 2514
imp 40064 89
imp 40060 40065
imp 16109 40066
imp 24160 40067
imp 39997 40068
imp 6033 40069
all 40070
all 40071
all 40072
all 40073
all 40074
= 26821 12826
= 255 20123
imp 40077 89
all 40078
imp 40079 89
imp 40080 6319
all 40081
all 40082
all 40083
s 13876
* 40085 117
s 40086
= 939 40087
imp 40088 89
all 40089
imp 40090 89
* 1 40087
+ 40092 260
= 132 40093
imp 40094 89
all 40095
imp 40096 89
imp 40097 89
imp 40091 40098
imp 40099 89
* 40085 5
s 40101
= 956 40102
imp 40103 89
all 40104
imp 40105 89
* 1 40102
+ 40107 283
= 17 40108
imp 40109 89
all 40110
imp 40111 89
imp 40112 89
imp 40106 40113
imp 40114 89
imp 40115 89
imp 40100 40116
imp 40117 89
imp 40118 89
imp 40084 40119
imp 40120 89
imp 40121 89
imp 253 40122
imp 40123 89
imp 40124 89
imp 237 40125
imp 40126 89
imp 40127 89
all 40128
imp 40129 89
imp 40130 89
all 40131
imp 40132 89
imp 40133 89
all 40134
imp 40135 89
imp 40136 89
all 40137
imp 40138 89
* 2281 1
* 40140 17
+ 283 40141
= 40142 2003
imp 40143 2514
imp 40144 89
imp 40139 40145
imp 16211 40146
imp 26926 40147
imp 40076 40148
imp 6258 40149
all 40150
all 40151
all 40152
all 40153
all 40154
all 40155
imp 11628 2360
imp 40157 89
imp 40158 89
imp 253 40159
imp 40160 89
imp 40161 89
imp 237 40162
imp 40163 89
imp 40164 89
all 40165
imp 40166 89
imp 40167 89
all 40168
imp 40169 89
imp 40170 89
all 40171
imp 40172 89
imp 40173 89
all 40174
imp 40175 89
= 255 20197
imp 40177 89
all 40178
imp 40179 89
imp 40180 6537
all 40181
all 40182
all 40183
s 14057
* 40185 117
s 40186
= 939 40187
imp 40188 89
all 40189
imp 40190 89
* 1 40187
+ 40192 260
= 132 40193
imp 40194 89
all 40195
imp 40196 89
imp 40197 89
imp 40191 40198
imp 40199 89
* 40185 5
s 40201
= 956 40202
imp 40203 89
all 40204
imp 40205 89
* 1 40202
+ 40207 283
= 17 40208
imp 40209 89
all 40210
imp 40211 89
imp 40212 89
imp 40206 40213
imp 40214 89
imp 40215 89
imp 40200 40216
imp 40217 89
imp 40218 89
imp 40184 40219
imp 40220 89
imp 40221 89
imp 253 40222
imp 40223 89
imp 40224 89
imp 237 40225
imp 40226 89
imp 40227 89
all 40228
imp 40229 89
imp 40230 89
all 40231
imp 40232 89
imp 40233 89
all 40234
imp 40235 89
imp 40236 89
all 40237
imp 40238 89
* 33644 17
+ 283 40240
= 40241 2003
imp 40242 2514
imp 40243 89
imp 40239 40244
imp 39099 40245
imp 40176 40246
imp 39079 40247
imp 6484 40248
all 40249
all 40250
all 40251
all 40252
all 40253
all 40254
all 40255
imp 6811 2360
imp 40257 89
imp 40258 89
imp 253 40259
imp 40260 89
imp 40261 89
imp 237 40262
imp 40263 89
imp 40264 89
all 40265
imp 40266 89
imp 40267 89
all 40268
imp 40269 89
imp 40270 89
all 40271
imp 40272 89
imp 40273 89
all 40274
imp 40275 89
imp 24538 2486
imp 40277 89
imp 40278 89
imp 253 40279
imp 40280 89
imp 40281 89
imp 237 40282
imp 40283 89
imp 40284 89
all 40285
imp 40286 89
imp 40287 89
all 40288
imp 40289 89
imp 40290 89
all 40291
imp 40292 89
imp 40293 89
all 40294
imp 40295 89
* 3164 1
* 40297 17
+ 283 40298
= 40299 2003
imp 40300 2514
imp 40301 89
imp 40296 40302
imp 21017 40303
imp 40276 40304
imp 2276 40305
imp 6702 40306
all 40307
all 40308
all 40309
all 40310
all 40311
all 40312
all 40313
all 40314
imp 39213 2360
imp 40316 89
imp 40317 89
imp 253 40318
imp 40319 89
imp 40320 89
imp 237 40321
imp 40322 89
imp 40323 89
all 40324
imp 40325 89
imp 40326 89
all 40327
imp 40328 89
imp 40329 89
all 40330
imp 40331 89
imp 40332 89
all 40333
imp 40334 89
imp 39165 2486
imp 40336 89
imp 40337 89
imp 253 40338
imp 40339 89
imp 40340 89
imp 237 40341
imp 40342 89
imp 40343 89
all 40344
imp 40345 89
imp 40346 89
all 40347
imp 40348 89
imp 40349 89
all 40350
imp 40351 89
imp 40352 89
all 40353
imp 40354 89
imp 40355 2516
imp 39209 40356
imp 40335 40357
imp 2276 40358
imp 39142 40359
all 40360
all 40361
all 40362
all 40363
all 40364
all 40365
all 40366
all 40367
all 40368
spec 2531 894 4245
spec 40369 896 40370
spec 40315 14476 40371
spec 40256 293 40372
spec 40156 295 40373
spec 40075 117 40374
spec 39995 17 40375
spec 39893 283 40376
spec 39876 132 40377
spec 39860 5 40378
spec 39845 1 40379
mp 3423 40380 4245
mp 39831 40381 4245
mp 3366 40382 4245
mp 3314 40383 4245
mp 39466 40384 4245
mp 39826 4245 4245
intro 40386
intro 40387
mp 39830 40385 40388
intro 40389
dne 40390
subst 39825 39778 1448 40391 39815
refl 1448
law 40393
subst 39824 1448 39778 40392 40394
subst 39823 39778 1448 40395 39819
subst 39777 39779 39776 39822 40396
mp 22309 39769 22637
intro 40398
dne 40399
mp 22284 22303 40400
subst 21381 21386 22101 22235 40401
subst 21381 22101 39776 40397 40402
mp 39478 39775 40403
mp 21377 21384 40404
mp 21373 4245 40405
intro 40406
gen 40407
mp 39468 4245 40408
intro 40409
dne 40410
mp 21364 4245 40411
intro 40412
gen 40413
mp 39471 39472 40414
intro 40415
dne 40416
intro 40417
intro 40418
intro 40419
intro 40420
intro 40421
gen 40422
gen 40423
gen 40424
gen 40425
gen 40426
gen 40427
gen 40428
gen 40429
gen 40430
gen 40431
gen 40432
mp 2658 39431 40433
intro 40434
* 1329 117
+ 260 40436
= 40437 5193
* 293 132
* 40439 17
+ 2164 40440
= 5 40441
imp 40442 21532
= 255 39996
imp 40444 89
all 40445
imp 40446 89
imp 40447 2319
all 40448
all 40449
all 40450
s 4548
* 40452 117
s 40453
= 939 40454
imp 40455 89
all 40456
imp 40457 89
* 1 40454
+ 40459 260
= 132 40460
imp 40461 89
all 40462
imp 40463 89
imp 40464 89
imp 40458 40465
imp 40466 89
* 40452 5
s 40468
= 956 40469
imp 40470 89
all 40471
imp 40472 89
* 1 40469
+ 40474 283
= 17 40475
imp 40476 89
all 40477
imp 40478 89
imp 40479 89
imp 40473 40480
imp 40481 89
imp 40482 89
imp 40467 40483
imp 40484 89
imp 40485 89
imp 40451 40486
imp 40487 89
imp 40488 89
imp 253 40489
imp 40490 89
imp 40491 89
imp 237 40492
imp 40493 89
imp 40494 89
all 40495
imp 40496 89
imp 40497 89
all 40498
imp 40499 89
imp 40500 89
all 40501
imp 40502 89
imp 40503 89
all 40504
imp 40505 89
+ 1533 2032
= 255 40507
imp 40508 89
all 40509
imp 40510 89
imp 40511 2724
all 40512
all 40513
all 40514
s 4560
* 40516 117
s 40517
= 1478 40518
imp 40519 89
all 40520
imp 40521 89
* 1 40518
+ 40523 267
= 132 40524
imp 40525 89
all 40526
imp 40527 89
imp 40528 89
imp 40522 40529
imp 40530 89
* 40516 5
s 40532
= 956 40533
imp 40534 89
all 40535
imp 40536 89
* 1 40533
+ 40538 283
= 17 40539
imp 40540 89
all 40541
imp 40542 89
imp 40543 89
imp 40537 40544
imp 40545 89
imp 40546 89
imp 40531 40547
imp 40548 89
imp 40549 89
imp 40515 40550
imp 40551 89
imp 40552 89
imp 253 40553
imp 40554 89
imp 40555 89
imp 237 40556
imp 40557 89
imp 40558 89
all 40559
imp 40560 89
imp 40561 89
all 40562
imp 40563 89
imp 40564 89
all 40565
imp 40566 89
imp 40567 89
all 40568
imp 40569 89
* 260 132
* 889 283
* 40572 117
+ 40571 40573
= 17 40574
* 283 132
+ 2159 40576
= 1 40577
imp 40578 89
imp 40575 40579
imp 40580 89
imp 40570 40581
imp 2836 40582
+ 2032 2030
= 255 40584
imp 40585 89
all 40586
imp 40587 89
imp 40588 3202
all 40589
all 40590
all 40591
s 39894
* 40593 117
s 40594
= 939 40595
imp 40596 89
all 40597
imp 40598 89
* 1 40595
+ 40600 260
= 132 40601
imp 40602 89
all 40603
imp 40604 89
imp 40605 89
imp 40599 40606
imp 40607 89
* 40593 5
s 40609
= 956 40610
imp 40611 89
all 40612
imp 40613 89
* 1 40610
+ 40615 283
= 17 40616
imp 40617 89
all 40618
imp 40619 89
imp 40620 89
imp 40614 40621
imp 40622 89
imp 40623 89
imp 40608 40624
imp 40625 89
imp 40626 89
imp 40592 40627
imp 40628 89
imp 40629 89
imp 253 40630
imp 40631 89
imp 40632 89
imp 237 40633
imp 40634 89
imp 40635 89
all 40636
imp 40637 89
imp 40638 89
all 40639
imp 40640 89
imp 40641 89
all 40642
imp 40643 89
imp 40644 89
all 40645
imp 40646 89
* 267 283
* 896 260
* 40649 132
+ 40648 40650
= 5 40651
* 260 283
+ 35599 40653
= 1 40654
imp 40655 89
imp 40652 40656
imp 40657 89
imp 40647 40658
imp 3314 40659
all 40660
imp 34058 9714
imp 40662 89
imp 40663 89
imp 9689 40664
imp 40665 89
imp 40666 89
imp 253 40667
imp 40668 89
imp 40669 89
imp 237 40670
imp 40671 89
imp 40672 89
all 40673
imp 40674 89
imp 40675 89
all 40676
imp 40677 89
imp 40678 89
all 40679
imp 40680 89
imp 40681 89
all 40682
imp 40683 89
+ 2030 2281
= 255 40685
imp 40686 89
all 40687
imp 40688 89
imp 40689 9685
all 40690
all 40691
all 40692
s 39996
* 40694 117
s 40695
= 939 40696
imp 40697 89
all 40698
imp 40699 89
* 1 40696
+ 40701 260
= 132 40702
imp 40703 89
all 40704
imp 40705 89
imp 40706 89
imp 40700 40707
imp 40708 89
* 40694 5
s 40710
= 956 40711
imp 40712 89
all 40713
imp 40714 89
* 1 40711
+ 40716 283
= 17 40717
imp 40718 89
all 40719
imp 40720 89
imp 40721 89
imp 40715 40722
imp 40723 89
imp 40724 89
imp 40709 40725
imp 40726 89
imp 40727 89
imp 40693 40728
imp 40729 89
imp 40730 89
imp 253 40731
imp 40732 89
imp 40733 89
imp 237 40734
imp 40735 89
imp 40736 89
all 40737
imp 40738 89
imp 40739 89
all 40740
imp 40741 89
imp 40742 89
all 40743
imp 40744 89
imp 40745 89
all 40746
imp 40747 89
* 295 260
* 894 267
* 40750 17
+ 40749 40751
= 5 40752
* 267 260
+ 35696 40754
= 1 40755
imp 40756 89
imp 40753 40757
imp 40758 89
imp 40748 40759
imp 40684 40760
all 40761
all 40762
+ 2281 2686
= 255 40764
imp 40765 89
all 40766
imp 40767 89
imp 40768 4377
all 40769
all 40770
all 40771
s 40507
* 40773 117
s 40774
= 939 40775
imp 40776 89
all 40777
imp 40778 89
* 1 40775
+ 40780 260
= 132 40781
imp 40782 89
all 40783
imp 40784 89
imp 40785 89
imp 40779 40786
imp 40787 89
* 40773 5
s 40789
= 956 40790
imp 40791 89
all 40792
imp 40793 89
* 1 40790
+ 40795 283
= 17 40796
imp 40797 89
all 40798
imp 40799 89
imp 40800 89
imp 40794 40801
imp 40802 89
imp 40803 89
imp 40788 40804
imp 40805 89
imp 40806 89
imp 40772 40807
imp 40808 89
imp 40809 89
imp 253 40810
imp 40811 89
imp 40812 89
imp 237 40813
imp 40814 89
imp 40815 89
all 40816
imp 40817 89
imp 40818 89
all 40819
imp 40820 89
imp 40821 89
all 40822
imp 40823 89
imp 40824 89
all 40825
imp 40826 89
* 293 117
* 1206 295
* 40829 17
+ 40828 40830
= 5 40831
* 295 117
+ 35772 40833
= 1 40834
imp 40835 89
imp 40832 40836
imp 40837 89
imp 40827 40838
imp 18565 40839
all 40840
all 40841
all 40842
+ 2686 894
= 255 40844
imp 40845 89
all 40846
imp 40847 89
imp 40848 4445
all 40849
all 40850
all 40851
s 17349
* 40853 117
s 40854
= 939 40855
imp 40856 89
all 40857
imp 40858 89
* 1 40855
+ 40860 260
= 132 40861
imp 40862 89
all 40863
imp 40864 89
imp 40865 89
imp 40859 40866
imp 40867 89
* 40853 5
s 40869
= 956 40870
imp 40871 89
all 40872
imp 40873 89
* 1 40870
+ 40875 283
= 17 40876
imp 40877 89
all 40878
imp 40879 89
imp 40880 89
imp 40874 40881
imp 40882 89
imp 40883 89
imp 40868 40884
imp 40885 89
imp 40886 89
imp 40852 40887
imp 40888 89
imp 40889 89
imp 253 40890
imp 40891 89
imp 40892 89
imp 237 40893
imp 40894 89
imp 40895 89
all 40896
imp 40897 89
imp 40898 89
all 40899
imp 40900 89
imp 40901 89
all 40902
imp 40903 89
imp 40904 89
all 40905
imp 40906 89
* 889 117
* 1204 293
* 40909 17
+ 40908 40910
= 5 40911
+ 35835 40828
= 1 40913
imp 40914 89
imp 40912 40915
imp 40916 89
imp 40907 40917
imp 15817 40918
all 40919
all 40920
all 40921
all 40922
imp 2840 37652
imp 40924 89
imp 40925 89
imp 253 40926
imp 40927 89
imp 40928 89
imp 237 40929
imp 40930 89
imp 40931 89
all 40932
imp 40933 89
imp 40934 89
all 40935
imp 40936 89
imp 40937 89
all 40938
imp 40939 89
imp 40940 89
all 40941
imp 40942 89
+ 3164 894
= 255 40944
imp 40945 89
all 40946
imp 40947 89
imp 40948 5632
all 40949
all 40950
all 40951
+ 2030 293
s 40953
* 40954 117
s 40955
= 939 40956
imp 40957 89
all 40958
imp 40959 89
* 1 40956
+ 40961 260
= 132 40962
imp 40963 89
all 40964
imp 40965 89
imp 40966 89
imp 40960 40967
imp 40968 89
* 40954 5
s 40970
= 956 40971
imp 40972 89
all 40973
imp 40974 89
* 1 40971
+ 40976 283
= 17 40977
imp 40978 89
all 40979
imp 40980 89
imp 40981 89
imp 40975 40982
imp 40983 89
imp 40984 89
imp 40969 40985
imp 40986 89
imp 40987 89
imp 40952 40988
imp 40989 89
imp 40990 89
imp 253 40991
imp 40992 89
imp 40993 89
imp 237 40994
imp 40995 89
imp 40996 89
all 40997
imp 40998 89
imp 40999 89
all 41000
imp 41001 89
imp 41002 89
all 41003
imp 41004 89
imp 41005 89
all 41006
imp 41007 89
* 896 117
+ 41009 21606
= 5 41010
* 896 17
+ 41012 2164
= 1 41013
imp 41014 89
imp 41011 41015
imp 41016 89
imp 41008 41017
imp 5709 41018
all 41019
all 41020
all 41021
all 41022
all 41023
imp 40943 41024
imp 3318 2486
imp 41026 89
imp 41027 89
imp 253 41028
imp 41029 89
imp 41030 89
imp 237 41031
imp 41032 89
imp 41033 89
all 41034
imp 41035 89
imp 41036 89
all 41037
imp 41038 89
imp 41039 89
all 41040
imp 41041 89
imp 41042 89
all 41043
imp 41044 89
+ 4340 894
= 255 41046
imp 41047 89
all 41048
imp 41049 89
imp 41050 5855
all 41051
all 41052
all 41053
+ 2281 293
s 41055
* 41056 117
s 41057
= 939 41058
imp 41059 89
all 41060
imp 41061 89
* 1 41058
+ 41063 260
= 132 41064
imp 41065 89
all 41066
imp 41067 89
imp 41068 89
imp 41062 41069
imp 41070 89
* 41056 5
s 41072
= 956 41073
imp 41074 89
all 41075
imp 41076 89
* 1 41073
+ 41078 283
= 17 41079
imp 41080 89
all 41081
imp 41082 89
imp 41083 89
imp 41077 41084
imp 41085 89
imp 41086 89
imp 41071 41087
imp 41088 89
imp 41089 89
imp 41054 41090
imp 41091 89
imp 41092 89
imp 253 41093
imp 41094 89
imp 41095 89
imp 237 41096
imp 41097 89
imp 41098 89
all 41099
imp 41100 89
imp 41101 89
all 41102
imp 41103 89
imp 41104 89
all 41105
imp 41106 89
imp 41107 89
all 41108
imp 41109 89
+ 2159 21771
= 5 41111
imp 41112 2167
imp 41113 89
imp 41110 41114
imp 21703 41115
all 41116
all 41117
all 41118
all 41119
all 41120
imp 41045 41121
all 41122
imp 2098 6094
all 41124
all 41125
all 41126
imp 41127 2138
imp 41128 89
imp 41129 89
imp 253 41130
imp 41131 89
imp 41132 89
imp 237 41133
imp 41134 89
imp 41135 89
all 41136
imp 41137 89
imp 41138 89
all 41139
imp 41140 89
imp 41141 89
all 41142
imp 41143 89
imp 41144 89
all 41145
imp 41146 89
imp 41147 21945
imp 21874 41148
all 41149
all 41150
all 41151
all 41152
all 41153
imp 10184 41154
all 41155
all 41156
+ 6282 2033
s 41158
+ 41159 1
= 41160 302
imp 41161 89
all 41162
imp 41163 89
+ 307 41158
= 267 41165
imp 41166 89
all 41167
imp 41168 89
imp 41169 89
imp 41164 41170
imp 41171 89
imp 41172 6315
imp 41173 89
imp 292 41174
imp 276 41175
imp 1203 41176
all 41177
all 41178
all 41179
imp 41180 1494
imp 41181 89
imp 41182 89
imp 253 41183
imp 41184 89
imp 41185 89
imp 237 41186
imp 41187 89
imp 41188 89
all 41189
imp 41190 89
imp 41191 89
all 41192
imp 41193 89
imp 41194 89
all 41195
imp 41196 89
imp 41197 89
all 41198
imp 41199 89
imp 2098 41176
all 41201
all 41202
all 41203
imp 41204 2138
imp 41205 89
imp 41206 89
imp 253 41207
imp 41208 89
imp 41209 89
imp 237 41210
imp 41211 89
imp 41212 89
all 41213
imp 41214 89
imp 41215 89
all 41216
imp 41217 89
imp 41218 89
all 41219
imp 41220 89
imp 41221 89
all 41222
imp 41223 89
imp 41224 2169
imp 41200 41225
all 41226
all 41227
all 41228
all 41229
all 41230
imp 10235 41231
all 41232
all 41233
all 41234
spec 2181 889 4245
spec 41235 293 41236
spec 41157 260 41237
spec 41123 283 41238
spec 41025 132 41239
mp 2380 41240 4245
spec 40923 267 41241
spec 40843 117 41242
spec 40763 17 41243
spec 40661 5 41244
spec 40583 1 41245
mp 2443 41246 4245
imp 25515 9949
imp 41248 89
imp 41249 89
imp 253 41250
imp 41251 89
imp 41252 89
imp 237 41253
imp 41254 89
imp 41255 89
all 41256
imp 41257 89
imp 41258 89
all 41259
imp 41260 89
imp 41261 89
all 41262
imp 41263 89
imp 41264 89
all 41265
imp 41266 89
= 1 2680
refl 2275
law 41269
subst 41268 2275 295 4245 41270
subst 41267 295 2275 41271 4245
mp 40506 41247 41272
mp 40442 4245 4245
intro 41274
intro 41275
mp 40443 41273 41276
intro 41277
dne 41278
subst 1119 5 40441 41279 26318
* 7491 117
+ 260 41281
* 40574 132
= 41282 41283
mp 21531 4245 4245
intro 41285
intro 41286
mp 40443 41273 41287
intro 41288
dne 41289
subst 26207 1 21530 41290 26216
* 889 40577
* 41292 117
+ 260 41293
= 41294 1
* 293 283
* 41296 17
* 41297 17
+ 283 41298
* 40439 117
* 41300 17
+ 41299 41301
* 40441 117
* 889 260
* 41304 117
* 41305 117
+ 260 41306
* 40572 132
* 41308 117
+ 41307 41309
= 41310 1
* 283 1996
* 40440 117
+ 41312 41313
* 132 132
* 260 41315
* 40573 132
+ 41316 41317
= 41318 1
* 132 293
* 117 41320
* 17 41321
* 117 283
* 117 41323
+ 41322 41324
= 1 41283
= 41283 1
* 17 41320
+ 41328 41323
* 41329 117
* 283 889
* 117 41331
* 132 260
+ 41332 41333
* 41334 132
= 41335 1
* 41328 117
* 41323 117
+ 41337 41338
* 41332 132
* 41333 132
+ 41340 41341
= 41342 1
+ 41322 41338
* 132 41331
* 117 41345
+ 41346 41341
+ 41346 1
= 41347 41348
= 41341 1
* 117 2164
* 132 40571
= 41352 1775
= 3519 1307
spec 66 283 4245
spec 41354 117 41355
refl 41351
law 41357
subst 41353 2164 41323 41356 41358
* 41333 1
* 132 3519
= 41360 41361
* 1749 1
* 283 59
= 41363 41364
all 41365
spec 86 117 4245
spec 41366 283 41367
spec 41362 117 41368
subst 41350 41351 41324 41359 41369
refl 41344
law 41371
subst 41349 41338 41324 41370 41372
+ 1 41341
= 41342 41374
= 41340 1
* 41320 117
* 17 41377
* 41331 132
* 117 41379
= 41380 391
= 41379 1
* 117 293
* 132 41383
* 283 11859
= 41385 1
* 117 132
* 41387 293
* 132 283
* 41389 1
* 132 1304
= 41390 41391
spec 41366 132 41367
spec 41392 293 41393
* 1906 293
* 40576 889
= 41396 14554
= 1304 12314
spec 66 132 4245
spec 41398 117 41399
refl 41395
law 41401
subst 41397 1906 41387 41400 41402
= 1 41396
* 40576 1
* 283 1775
= 41405 41406
* 3517 1
* 260 59
= 41408 41409
all 41410
spec 86 132 4245
spec 41411 117 41412
spec 41407 293 41413
subst 41404 41395 41384 41414 41402
subst 41386 41395 41388 41403 41415
subst 41386 41388 41321 41394 41416
* 132 40828
* 283 12234
= 41419 1304
= 7491 14554
spec 66 293 4245
spec 41421 117 41422
refl 41418
law 41424
subst 41420 40828 41383 41423 41425
* 41331 1
* 283 7491
= 41427 41428
spec 41411 293 41412
spec 41429 117 41430
subst 41382 41418 41384 41426 41431
subst 41382 41384 41321 41417 41432
refl 41378
law 41434
subst 41381 41377 41321 41433 41435
* 41332 1
* 117 41427
= 41437 41438
* 1442 1
* 132 59
= 41440 41441
all 41442
spec 86 17 4245
spec 41443 41320 41444
spec 41439 117 41445
subst 41376 41378 41322 41436 41446
refl 41339
law 41448
subst 41375 41337 41322 41447 41449
subst 41343 41344 41325 41373 41450
* 41334 1
+ 41437 41360
= 41452 41453
* 260 896
* 132 41455
+ 41456 5
* 41457 1
* 41456 1
+ 41459 59
= 41458 41460
all 41461
spec 80 41328 4245
spec 41462 41323 41463
spec 41454 117 41464
subst 41336 41339 41325 41451 41465
= 41283 5193
= 40574 1
+ 41323 41328
+ 41333 1
+ 1 41333
= 41470 41471
spec 15 41323 4245
spec 41472 41328 41473
+ 41323 40440
+ 41333 40573
= 41476 41470
= 40573 1
* 41320 17
* 41331 117
= 41480 1
* 132 294
* 283 35771
= 41483 1
* 17 132
* 41485 293
* 41323 1
* 117 1304
= 41487 41488
spec 41443 132 41444
spec 41489 293 41490
* 151 293
* 2164 889
= 41493 14554
spec 41398 17 41399
refl 41492
law 41496
subst 41494 151 41485 41495 41497
= 1 41493
* 2164 1
* 283 391
= 41500 41501
spec 41411 17 41412
spec 41502 293 41503
subst 41499 41492 41482 41504 41497
subst 41484 41492 41486 41498 41505
subst 41484 41486 41328 41491 41506
* 132 35772
* 283 40908
= 41509 1304
spec 41421 17 41422
refl 41508
law 41512
subst 41510 35772 294 41511 41513
spec 41429 17 41430
subst 41481 41508 41482 41514 41515
subst 41481 41482 41328 41507 41516
= 40573 2006
spec 41421 132 41422
refl 40440
law 41520
subst 41518 40439 41320 41519 41521
subst 41478 41479 41328 41517 41522
refl 41475
law 41524
subst 41477 40440 41328 41523 41525
+ 1 40573
= 40574 41527
refl 40441
law 41529
subst 41528 2164 41323 41356 41530
subst 41468 41475 41469 41526 41531
subst 41468 41469 41329 41474 41532
refl 41303
law 41534
subst 41467 40441 41329 41533 41535
subst 41327 41330 41325 41466 41536
subst 41326 41303 41325 41537 41535
+ 41324 41322
* 132 41333
+ 41540 1
+ 1 41540
= 41541 41542
spec 15 41324 4245
spec 41543 41322 41544
+ 41324 41313
+ 41540 41317
= 41547 41541
= 41317 1
= 41317 5193
refl 41313
law 41551
subst 41550 40440 41328 41523 41552
subst 41549 41337 41322 41447 41553
refl 41546
law 41555
subst 41548 41313 41322 41554 41556
+ 1 41317
= 41318 41558
= 41316 1
* 2164 117
* 40571 132
= 41562 5193
refl 41561
law 41564
subst 41563 2164 41323 41356 41565
= 1 41562
* 40571 1
* 260 1775
= 41568 41569
* 2632 1
* 267 59
= 41571 41572
all 41573
spec 86 283 4245
spec 41574 117 41575
spec 41570 117 41576
subst 41567 41561 41312 41577 41565
subst 41560 41561 41338 41566 41578
subst 41560 41338 41351 41369 41579
subst 41560 41351 41324 41359 41580
refl 41314
law 41582
subst 41559 41312 41324 41581 41583
subst 41319 41546 41539 41557 41584
subst 41319 41539 41325 41545 41585
subst 41319 41325 41303 41538 41586
+ 3519 41317
= 41310 41588
* 17 17
* 293 41590
+ 41591 51
= 1 41315
imp 2800 2483
imp 41594 89
imp 41595 89
imp 2788 41596
imp 41597 89
imp 41598 89
imp 253 41599
imp 41600 89
imp 41601 89
imp 237 41602
imp 41603 89
imp 41604 89
all 41605
imp 41606 89
imp 41607 89
all 41608
imp 41609 89
imp 41610 89
all 41611
imp 41612 89
imp 41613 89
all 41614
imp 41615 89
* 889 1999
+ 41617 51
= 41315 41618
imp 41616 41619
* 896 1999
+ 41621 51
= 491 41622
imp 9640 41623
all 41624
* 894 1999
+ 41626 51
= 491 41627
imp 10184 41628
all 41629
all 41630
= 2673 2018
imp 10235 2022
all 41633
all 41634
all 41635
imp 41632 41636
spec 2028 889 4245
spec 41637 293 41638
mp 2274 41639 4245
spec 41631 267 41640
spec 41625 117 41641
spec 41620 17 41642
mp 2443 41643 4245
refl 1996
law 41645
subst 41593 1996 41592 41644 41646
* 17 1026
* 17 41648
+ 41322 283
+ 41649 41650
* 283 41592
+ 41652 41313
* 889 1996
+ 41654 51
* 260 41655
+ 41656 41317
= 1 41657
= 41657 1
+ 41649 283
+ 41660 41322
* 260 889
* 117 41662
* 117 41663
+ 41664 260
+ 41665 41346
= 41666 1
+ 283 41322
+ 41649 41668
+ 260 41346
+ 41664 41670
+ 41664 1
= 41671 41672
spec 14708 41322 14709
refl 41669
law 41675
subst 41673 41668 41650 41674 41676
+ 41665 1
+ 41664 2951
= 41678 41679
* 267 896
* 132 41681
* 132 41682
+ 41683 5
+ 41684 1
+ 41683 8
= 41685 41686
all 41687
spec 23 41649 4245
spec 41688 283 41689
spec 41680 41322 41690
subst 41667 41669 41651 41677 41691
+ 41660 41313
+ 41665 41317
= 41694 41678
refl 41693
law 41696
subst 41695 41313 41322 41554 41697
= 41657 41558
= 41656 1
* 17 294
+ 51 41701
* 283 41702
* 117 35771
+ 51 41704
* 260 41705
= 41706 1
+ 283 41649
spec 14708 41649 14709
* 283 51
* 283 41701
+ 41710 41711
* 260 51
* 260 41704
+ 41713 41714
= 41715 1
+ 283 41711
+ 260 41714
= 41718 2951
= 41714 1
* 283 294
* 17 41721
* 260 35771
* 117 41723
= 41724 391
= 41723 1
* 1441 293
* 3103 1
* 117 3519
= 41728 41729
spec 41443 283 41444
spec 41730 293 41731
* 3104 293
* 2159 889
= 41734 14554
spec 41354 17 41355
refl 41733
law 41737
subst 41735 3104 1441 41736 41738
= 1 41734
* 2159 1
* 260 391
= 41741 41742
spec 41574 17 41575
spec 41743 293 41744
subst 41740 41733 41721 41745 41738
subst 41726 41733 41727 41739 41746
subst 41726 41727 41648 41732 41747
refl 41722
law 41749
subst 41725 41721 41648 41748 41750
* 1441 294
spec 41730 294 41731
* 3104 294
* 2159 35771
* 1 35771
= 41755 41756
refl 41754
law 41758
subst 41757 3104 1441 41736 41759
= 1 41755
spec 41743 294 41744
subst 41761 41754 41711 41762 41759
subst 41720 41754 41752 41760 41763
subst 41720 41752 41722 41753 41764
subst 41720 41722 41649 41751 41765
refl 41717
law 41767
subst 41719 41711 41649 41766 41768
+ 1 41714
= 41715 41770
spec 53 283 4245
refl 41712
law 41773
subst 41771 41710 283 41772 41774
subst 41716 41717 41708 41769 41775
* 260 238
+ 41713 3519
= 41777 41778
* 267 8
+ 2632 2634
= 41780 41781
all 41782
spec 74 283 4245
spec 41783 51 41784
spec 41779 41701 41785
subst 41707 41712 41708 41776 41786
subst 41707 41708 41660 41709 41787
= 41656 3519
= 41655 1
+ 41701 51
+ 41704 1
+ 1 41704
= 41792 41793
spec 15 41701 4245
spec 41794 51 41795
= 41655 2018
= 41654 1
* 17 35772
* 117 40908
= 41800 391
refl 41799
law 41802
subst 41801 35772 294 41511 41803
* 294 17
* 35771 1
* 117 7491
= 41806 41807
spec 41443 293 41444
spec 41808 17 41809
* 35772 17
* 40908 117
= 41812 2006
refl 41811
law 41814
subst 41813 35772 294 41511 41815
= 1 41812
* 40908 1
* 889 391
= 41818 41819
* 897 1
* 896 59
= 41821 41822
all 41823
spec 86 293 4245
spec 41824 17 41825
spec 41820 17 41826
subst 41817 41811 41591 41827 41815
subst 41798 41811 41805 41816 41828
subst 41798 41805 41799 41810 41829
subst 41798 41799 41701 41804 41830
refl 41592
law 41832
subst 41797 41591 41701 41831 41833
subst 41790 41791 41702 41796 41834
refl 41652
law 41836
subst 41789 41592 41702 41835 41837
subst 41700 41703 41660 41788 41838
refl 41653
law 41840
subst 41699 41652 41660 41839 41841
subst 41659 41693 41661 41698 41842
subst 41659 41661 41651 41692 41843
subst 41658 41653 41651 41844 41841
+ 41660 41301
+ 41665 41309
= 41847 41678
= 41309 1
* 41321 17
* 41345 117
= 41851 1
* 117 41328
* 132 41332
= 41854 1
* 17 117
* 41856 41320
* 41387 1
* 117 1775
= 41858 41859
spec 41443 117 41444
spec 41860 41320 41861
* 500 41320
* 1906 41331
* 1 41331
= 41864 41865
= 1775 5193
spec 66 117 4245
spec 41867 17 41868
refl 41863
law 41870
subst 41866 500 41856 41869 41871
= 1 41864
* 1906 1
* 132 391
= 41874 41875
spec 41366 17 41367
spec 41876 41320 41877
subst 41873 41863 41853 41878 41871
subst 41855 41863 41857 41872 41879
subst 41855 41857 41322 41862 41880
* 117 41479
* 132 41480
= 41883 1775
refl 41882
law 41885
subst 41884 41479 41328 41517 41886
* 41345 1
* 132 41427
= 41888 41889
spec 41366 41320 41367
spec 41890 17 41891
subst 41852 41882 41853 41887 41892
subst 41852 41853 41322 41881 41893
= 41309 2006
= 41308 1
= 41308 5193
refl 41300
law 41898
subst 41897 40439 41320 41519 41899
subst 41896 41377 41321 41433 41900
refl 41301
law 41902
subst 41895 41300 41321 41901 41903
subst 41849 41850 41322 41894 41904
refl 41846
law 41906
subst 41848 41301 41322 41905 41907
+ 1 41309
= 41310 41909
= 41307 1
= 41307 2951
= 41306 1
* 41648 17
* 41663 117
= 41915 1
* 1026 17
* 17 41917
* 41662 117
* 117 41919
= 41920 391
= 41919 1
* 283 35772
* 260 40908
= 41924 3519
refl 41923
law 41926
subst 41925 35772 294 41511 41927
* 41662 1
* 260 7491
= 41929 41930
spec 41574 293 41575
spec 41931 17 41932
subst 41922 41923 41721 41928 41933
subst 41922 41721 41648 41748 41934
refl 41918
law 41936
subst 41921 41917 41648 41935 41937
* 41663 1
* 117 41929
= 41939 41940
spec 41443 1026 41444
spec 41941 17 41942
subst 41916 41918 41649 41938 41943
= 41306 2006
= 41305 1
= 41305 2006
spec 41421 283 41422
refl 41297
law 41949
subst 41947 41296 1026 41948 41950
subst 41946 41917 41648 41935 41951
refl 41298
law 41953
subst 41945 41297 41648 41952 41954
subst 41913 41914 41649 41944 41955
refl 41299
law 41957
subst 41912 41298 41649 41956 41958
subst 41911 41708 41660 41709 41959
refl 41302
law 41961
subst 41910 41299 41660 41960 41962
subst 41311 41846 41661 41908 41963
subst 41311 41661 41651 41692 41964
subst 41311 41651 41653 41845 41965
subst 41589 41592 1996 41647 41966
subst 41311 41314 41303 41587 41967
= 1 41310
subst 41969 41302 41651 41965 41962
+ 41649 41322
+ 283 41971
+ 41664 41346
+ 260 41973
= 41974 1
+ 260 41672
= 41976 41679
+ 267 8
+ 5 3549
= 41978 41979
all 41980
spec 34 283 4245
spec 41981 41649 41982
spec 41977 41322 41983
subst 41975 41669 41651 41677 41984
= 41294 2951
* 293 21530
* 41987 17
= 41293 1
+ 41648 41321
* 41990 17
+ 41663 41345
* 41992 117
= 41993 1
+ 41914 41850
+ 41915 41851
= 41996 1
+ 41649 41850
+ 41664 41851
= 41999 41672
refl 41998
law 42001
subst 42000 41850 41322 41894 42002
+ 1 41851
= 41996 42004
refl 41995
law 42006
subst 42005 41914 41649 41944 42007
subst 41997 41998 41971 42003 42008
* 41992 1
+ 41939 41888
= 42010 42011
+ 41682 5
* 42013 1
* 41682 1
+ 42015 59
= 42014 42016
all 42017
spec 80 41648 4245
spec 42018 41321 42019
spec 42012 17 42020
subst 41994 41995 41971 42009 42021
= 41293 2006
= 41292 1
+ 1441 41387
* 293 42025
+ 3103 41389
* 889 42027
= 42028 1
* 293 1441
* 293 41387
+ 42030 42031
* 889 3103
* 889 41389
+ 42033 42034
= 42035 1
+ 41648 42031
+ 41663 42034
+ 41663 1
= 42038 42039
= 42034 1
* 117 40439
* 132 40572
= 42043 1775
refl 42042
law 42045
subst 42044 40439 41320 41519 42046
* 41383 132
* 11859 1
* 132 7491
= 42049 42050
spec 41366 293 41367
spec 42051 132 42052
* 40828 132
* 12234 283
= 42055 12314
refl 42054
law 42057
subst 42056 40828 41383 41423 42058
= 1 42055
* 12234 1
* 889 1775
= 42061 42062
spec 41824 117 41825
spec 42063 132 42064
subst 42060 42054 42031 42065 42058
subst 42041 42054 42048 42059 42066
subst 42041 42048 42042 42053 42067
subst 42041 42042 41321 42047 42068
refl 42037
law 42070
subst 42040 42031 41321 42069 42071
+ 1 42034
= 42035 42073
= 42033 1
* 17 41296
* 117 41304
= 42077 391
refl 42076
law 42079
subst 42078 41296 1026 41948 42080
* 294 283
spec 41808 283 41809
* 35772 283
* 40908 260
= 42085 1307
refl 42084
law 42087
subst 42086 35772 294 41511 42088
= 1 42085
spec 41820 283 41826
subst 42090 42084 42030 42091 42088
subst 42075 42084 42082 42089 42092
subst 42075 42082 42076 42083 42093
subst 42075 42076 41648 42081 42094
refl 42032
law 42096
subst 42074 42030 41648 42095 42097
subst 42036 42037 41990 42072 42098
+ 3103 1
* 889 42100
+ 42033 7491
= 42101 42102
* 896 8
+ 897 7995
= 42104 42105
all 42106
spec 74 293 4245
spec 42107 1441 42108
spec 42103 41387 42109
subst 42029 42032 41990 42099 42110
= 41292 7491
= 40577 1
+ 1441 1906
+ 3103 40576
= 42115 42100
refl 42114
law 42117
subst 42116 1906 41387 41400 42118
+ 1 40576
= 40577 42120
refl 21530
law 42122
subst 42121 3104 1441 41736 42123
subst 42113 42114 42025 42119 42124
refl 41987
law 42126
subst 42112 21530 42025 42125 42127
subst 42024 42026 41990 42111 42128
refl 41988
law 42130
subst 42023 41987 41990 42129 42131
subst 41989 41991 41971 42022 42132
+ 283 41988
refl 42134
law 42135
subst 41986 41988 41971 42133 42136
subst 41295 41972 41651 41985 42137
subst 41295 41651 41302 41970 42138
subst 41295 41302 41303 41968 42139
subst 41284 21530 1 41291 42140
subst 40438 40441 5 41280 42141
mp 2510 4245 42142
+ 283 2006
= 42144 1442
* 40574 117
+ 283 42146
= 42147 1775
= 42147 1
* 2164 17
+ 132 42150
* 40440 17
+ 42151 42152
* 117 21530
* 40571 117
+ 283 42155
* 40573 117
+ 42156 42157
= 42158 1
* 3104 117
* 132 1996
+ 42160 42161
* 2159 132
* 283 41315
+ 42163 42164
= 42165 1
* 17 41323
* 117 41387
+ 42167 42168
* 132 40577
= 1 42170
= 42170 1
* 117 42025
* 132 42027
= 42174 1
* 117 1441
+ 42176 42168
* 132 3103
* 132 41389
+ 42178 42179
+ 1 42179
= 42180 42181
= 42178 1
* 41856 283
spec 41860 283 41861
* 500 283
* 1906 260
= 42187 1307
refl 42186
law 42189
subst 42188 500 41856 41869 42190
= 1 42187
spec 41876 283 41877
subst 42192 42186 42176 42193 42190
subst 42183 42186 42184 42191 42194
subst 42183 42184 42167 42185 42195
refl 42177
law 42197
subst 42182 42176 42167 42196 42198
* 132 42100
+ 42178 1775
= 42200 42201
* 283 8
+ 1749 1304
= 42203 42204
all 42205
spec 74 117 4245
spec 42206 1441 42207
spec 42202 41387 42208
subst 42175 42177 42169 42199 42209
= 42170 1775
refl 42154
law 42212
subst 42211 21530 42025 42125 42213
subst 42172 42173 42169 42210 42214
subst 42171 42154 42169 42215 42213
+ 42167 42161
* 117 41333
+ 42218 42164
+ 42218 1
= 42219 42220
= 42164 1
* 117 1906
* 132 40576
= 42224 1775
refl 42223
law 42226
subst 42225 1906 41387 41400 42227
* 41387 117
spec 41392 117 41393
* 1906 117
* 40576 132
= 42232 5193
refl 42231
law 42234
subst 42233 1906 41387 41400 42235
= 1 42232
spec 41407 117 41413
subst 42237 42231 42161 42238 42235
subst 42222 42231 42229 42236 42239
subst 42222 42229 42223 42230 42240
subst 42222 42223 42168 42228 42241
refl 42217
law 42243
subst 42221 42161 42168 42242 42244
+ 1 42164
= 42165 42246
= 42163 1
* 1441 117
* 3103 132
= 42250 1
* 17 2164
* 117 40571
= 42253 391
refl 42252
law 42255
subst 42254 2164 41323 41356 42256
spec 41730 117 41731
subst 42251 42252 42167 42257 42258
= 42163 5193
refl 42160
law 42261
subst 42260 3104 1441 41736 42262
subst 42248 42249 42167 42259 42263
refl 42162
law 42265
subst 42247 42160 42167 42264 42266
subst 42166 42217 42169 42245 42267
subst 42166 42169 42154 42216 42268
+ 42163 1304
= 42158 42270
* 17 41328
+ 42167 132
+ 42272 42273
* 132 41592
+ 42160 42275
* 283 41655
+ 42163 42277
= 1 42278
= 42278 1
+ 42272 132
+ 42167 42281
* 117 41332
+ 42283 1
+ 42218 42284
+ 42283 42220
= 42285 42286
* 283 267
* 132 42288
+ 42289 8
+ 42289 1
+ 5 42291
= 42290 42292
all 42293
spec 34 42167 4245
spec 42294 42272 42295
spec 42287 132 42296
+ 42167 42275
+ 42218 42277
= 42299 42220
= 42277 1
* 132 41702
* 283 41705
= 42303 1
+ 132 42272
spec 12650 42272 12651
* 132 51
* 132 41701
+ 42307 42308
* 283 41704
+ 41710 42310
= 42311 1
+ 132 42308
+ 283 42310
= 42314 5600
= 42310 1
* 17 41482
* 117 41483
= 42318 391
refl 42317
law 42320
subst 42319 41482 41328 41507 42321
* 41485 294
spec 41489 294 41490
* 151 294
* 2164 35771
= 42326 41756
refl 42325
law 42328
subst 42327 151 41485 41495 42329
= 1 42326
spec 41502 294 41503
subst 42331 42325 42308 42332 42329
subst 42316 42325 42323 42330 42333
subst 42316 42323 42317 42324 42334
subst 42316 42317 42272 42322 42335
refl 42313
law 42337
subst 42315 42308 42272 42336 42338
+ 1 42310
= 42311 42340
spec 53 132 4245
refl 42309
law 42343
subst 42341 42307 132 42342 42344
subst 42312 42313 42305 42339 42345
* 283 238
+ 41710 1304
= 42347 42348
spec 22728 51 22729
spec 42349 41701 42350
subst 42304 42309 42305 42346 42351
subst 42304 42305 42281 42306 42352
= 42277 1304
refl 42275
law 42355
subst 42354 41592 41702 41835 42356
subst 42301 42302 42281 42353 42357
refl 42298
law 42359
subst 42300 42275 42281 42358 42360
+ 1 42277
= 42278 42362
refl 42276
law 42364
subst 42363 42160 42167 42264 42365
subst 42280 42298 42282 42361 42366
subst 42280 42282 42274 42297 42367
subst 42279 42276 42274 42368 42365
+ 42273 42272
+ 42218 283
+ 42371 42283
= 42372 1
+ 42167 42305
+ 283 42283
+ 42218 42375
= 42376 42220
refl 42374
law 42378
subst 42377 42305 42281 42306 42379
+ 42371 1
+ 42218 5600
= 42381 42382
+ 42289 5
+ 42384 1
= 42385 42290
all 42386
spec 23 42167 4245
spec 42387 132 42388
spec 42383 42272 42389
subst 42373 42374 42282 42380 42390
subst 42373 42282 42274 42297 42391
+ 42273 42152
+ 42371 42157
= 42394 42381
= 42157 1
* 41328 17
* 41332 117
= 42398 1
* 17 41479
* 117 41480
= 42401 391
refl 42400
law 42403
subst 42402 41479 41328 41517 42404
spec 41439 17 41445
subst 42399 42400 42272 42405 42406
= 42157 2006
refl 42152
law 42409
subst 42408 40440 41328 41523 42410
subst 42396 42397 42272 42407 42411
refl 42393
law 42413
subst 42395 42152 42272 42412 42414
+ 1 42157
= 42158 42416
= 42156 1
+ 132 42167
spec 12650 42167 12651
= 42156 5600
= 42155 1
* 41323 17
* 41333 117
= 42424 1
* 117 3104
* 132 2159
= 42427 1775
refl 42426
law 42429
subst 42428 3104 1441 41736 42430
spec 41362 17 41368
subst 42425 42426 42176 42431 42432
subst 42425 42176 42167 42196 42433
= 42155 2006
refl 42150
law 42436
subst 42435 2164 41323 41356 42437
subst 42422 42423 42167 42434 42438
refl 42151
law 42440
subst 42421 42150 42167 42439 42441
subst 42418 42419 42273 42420 42442
refl 42153
law 42444
subst 42417 42151 42273 42443 42445
subst 42159 42393 42370 42415 42446
subst 42159 42370 42274 42392 42447
subst 42159 42274 42276 42369 42448
subst 42271 41592 1996 41647 42449
subst 42159 42162 42154 42269 42450
= 1 42158
subst 42452 42153 42274 42448 42445
+ 42272 42167
+ 132 42454
+ 42283 42218
+ 283 42456
= 42457 1
+ 42272 42419
+ 283 42218
+ 42283 42460
= 42461 42284
refl 42459
law 42463
subst 42462 42419 42273 42420 42464
+ 283 42284
+ 42283 5600
= 42466 42467
+ 260 8
+ 5 2951
= 42469 42470
all 42471
spec 34 132 4245
spec 42472 42272 42473
spec 42468 42167 42474
subst 42458 42459 42274 42465 42475
= 42147 5600
* 40441 17
= 42146 1
* 41329 17
* 41334 117
= 42481 1
+ 42397 42423
+ 42398 42424
= 42484 1
+ 42272 42423
+ 42283 42424
= 42487 42284
refl 42486
law 42489
subst 42488 42423 42167 42434 42490
+ 1 42424
= 42484 42492
refl 42483
law 42494
subst 42493 42397 42272 42407 42495
subst 42485 42486 42454 42491 42496
spec 41454 17 41464
subst 42482 42483 42454 42497 42498
= 42146 2006
refl 42478
law 42501
subst 42500 40441 41329 41533 42502
subst 42479 42480 42454 42499 42503
+ 132 42478
refl 42505
law 42506
subst 42477 42478 42454 42504 42507
subst 42149 42455 42274 42476 42508
subst 42149 42274 42153 42453 42509
subst 42149 42153 42154 42451 42510
subst 42148 21530 1 41291 42511
subst 42145 40441 5 41280 42512
mp 2513 42143 42513
intro 42514
intro 42515
intro 42516
intro 42517
intro 42518
intro 42519
gen 42520
gen 42521
gen 42522
gen 42523
gen 42524
gen 42525
gen 42526
gen 42527
gen 42528
gen 42529
gen 42530
mp 2532 40435 42531
intro 42532
* 117 3133
= 42534 21385
spec 2252 3133 4245
* 132 33545
= 42537 1
+ 1996 1996
+ 41315 41315
= 42540 1
* 3104 17
+ 1996 42542
+ 42543 51
= 2018 1997
* 2159 117
+ 41315 42546
= 1 42547
= 5 42543
+ 500 41856
= 1 42550
imp 42551 89
imp 42549 42552
= 255 4604
imp 42554 89
all 42555
imp 42556 89
imp 42557 1243
all 42558
all 42559
all 42560
s 14472
* 42562 117
s 42563
= 939 42564
imp 42565 89
all 42566
imp 42567 89
* 1 42564
+ 42569 260
= 132 42570
imp 42571 89
all 42572
imp 42573 89
imp 42574 89
imp 42568 42575
imp 42576 89
* 42562 5
s 42578
= 956 42579
imp 42580 89
all 42581
imp 42582 89
* 1 42579
+ 42584 283
= 17 42585
imp 42586 89
all 42587
imp 42588 89
imp 42589 89
imp 42583 42590
imp 42591 89
imp 42592 89
imp 42577 42593
imp 42594 89
imp 42595 89
imp 42561 42596
imp 42597 89
imp 42598 89
imp 253 42599
imp 42600 89
imp 42601 89
imp 237 42602
imp 42603 89
imp 42604 89
all 42605
imp 42606 89
imp 42607 89
all 42608
imp 42609 89
imp 42610 89
all 42611
imp 42612 89
imp 42613 89
all 42614
imp 42615 89
= 255 4621
imp 42617 89
all 42618
imp 42619 89
imp 42620 1571
all 42621
all 42622
all 42623
s 11860
* 42625 117
s 42626
= 1478 42627
imp 42628 89
all 42629
imp 42630 89
* 1 42627
+ 42632 267
= 132 42633
imp 42634 89
all 42635
imp 42636 89
imp 42637 89
imp 42631 42638
imp 42639 89
* 42625 5
s 42641
= 956 42642
imp 42643 89
all 42644
imp 42645 89
* 1 42642
+ 42647 283
= 17 42648
imp 42649 89
all 42650
imp 42651 89
imp 42652 89
imp 42646 42653
imp 42654 89
imp 42655 89
imp 42640 42656
imp 42657 89
imp 42658 89
imp 42624 42659
imp 42660 89
imp 42661 89
imp 253 42662
imp 42663 89
imp 42664 89
imp 237 42665
imp 42666 89
imp 42667 89
all 42668
imp 42669 89
imp 42670 89
all 42671
imp 42672 89
imp 42673 89
all 42674
imp 42675 89
imp 42676 89
all 42677
imp 42678 89
= 17 42547
+ 1906 41387
= 1 42681
imp 42682 89
imp 42680 42683
imp 42684 89
imp 42679 42685
imp 35463 42686
+ 1204 1204
= 255 42688
imp 42689 89
all 42690
imp 42691 89
imp 42692 35549
all 42693
all 42694
all 42695
s 11878
* 42697 117
s 42698
= 939 42699
imp 42700 89
all 42701
imp 42702 89
* 1 42699
+ 42704 260
= 132 42705
imp 42706 89
all 42707
imp 42708 89
imp 42709 89
imp 42703 42710
imp 42711 89
* 42697 5
s 42713
= 956 42714
imp 42715 89
all 42716
imp 42717 89
* 1 42714
+ 42719 283
= 17 42720
imp 42721 89
all 42722
imp 42723 89
imp 42724 89
imp 42718 42725
imp 42726 89
imp 42727 89
imp 42712 42728
imp 42729 89
imp 42730 89
imp 42696 42731
imp 42732 89
imp 42733 89
imp 253 42734
imp 42735 89
imp 42736 89
imp 237 42737
imp 42738 89
imp 42739 89
all 42740
imp 42741 89
imp 42742 89
all 42743
imp 42744 89
imp 42745 89
all 42746
imp 42747 89
imp 42748 89
all 42749
imp 42750 89
* 283 283
* 35599 132
+ 42752 42753
= 5 42754
+ 40576 41389
= 1 42756
imp 42757 89
imp 42755 42758
imp 42759 89
imp 42751 42760
imp 35573 42761
all 42762
+ 1533 1533
= 255 42764
imp 42765 89
all 42766
imp 42767 89
imp 42768 2069
all 42769
all 42770
all 42771
s 4604
* 42773 117
s 42774
= 939 42775
imp 42776 89
all 42777
imp 42778 89
* 1 42775
+ 42780 260
= 132 42781
imp 42782 89
all 42783
imp 42784 89
imp 42785 89
imp 42779 42786
imp 42787 89
* 42773 5
s 42789
= 956 42790
imp 42791 89
all 42792
imp 42793 89
* 1 42790
+ 42795 283
= 17 42796
imp 42797 89
all 42798
imp 42799 89
imp 42800 89
imp 42794 42801
imp 42802 89
imp 42803 89
imp 42788 42804
imp 42805 89
imp 42806 89
imp 42772 42807
imp 42808 89
imp 42809 89
imp 253 42810
imp 42811 89
imp 42812 89
imp 237 42813
imp 42814 89
imp 42815 89
all 42816
imp 42817 89
imp 42818 89
all 42819
imp 42820 89
imp 42821 89
all 42822
imp 42823 89
imp 42824 89
all 42825
imp 42826 89
+ 2183 2160
= 5 42828
* 283 260
+ 2163 42830
= 1 42831
imp 42832 89
imp 42829 42833
imp 42834 89
imp 42827 42835
imp 35632 42836
all 42837
all 42838
+ 2032 2032
= 255 42840
imp 42841 89
all 42842
imp 42843 89
imp 42844 2319
all 42845
all 42846
all 42847
s 4621
* 42849 117
s 42850
= 939 42851
imp 42852 89
all 42853
imp 42854 89
* 1 42851
+ 42856 260
= 132 42857
imp 42858 89
all 42859
imp 42860 89
imp 42861 89
imp 42855 42862
imp 42863 89
* 42849 5
s 42865
= 956 42866
imp 42867 89
all 42868
imp 42869 89
* 1 42866
+ 42871 283
= 17 42872
imp 42873 89
all 42874
imp 42875 89
imp 42876 89
imp 42870 42877
imp 42878 89
imp 42879 89
imp 42864 42880
imp 42881 89
imp 42882 89
imp 42848 42883
imp 42884 89
imp 42885 89
imp 253 42886
imp 42887 89
imp 42888 89
imp 237 42889
imp 42890 89
imp 42891 89
all 42892
imp 42893 89
imp 42894 89
all 42895
imp 42896 89
imp 42897 89
all 42898
imp 42899 89
imp 42900 89
all 42901
imp 42902 89
* 293 260
* 42904 17
+ 21769 42905
= 5 42906
+ 21774 2159
= 1 42908
imp 42909 89
imp 42907 42910
imp 42911 89
imp 42903 42912
imp 25282 42913
all 42914
all 42915
all 42916
+ 2030 894
= 255 42918
imp 42919 89
all 42920
imp 42921 89
imp 42922 2724
all 42923
all 42924
all 42925
+ 1204 293
s 42927
* 42928 117
s 42929
= 939 42930
imp 42931 89
all 42932
imp 42933 89
* 1 42930
+ 42935 260
= 132 42936
imp 42937 89
all 42938
imp 42939 89
imp 42940 89
imp 42934 42941
imp 42942 89
* 42928 5
s 42944
= 956 42945
imp 42946 89
all 42947
imp 42948 89
* 1 42945
+ 42950 283
= 17 42951
imp 42952 89
all 42953
imp 42954 89
imp 42955 89
imp 42949 42956
imp 42957 89
imp 42958 89
imp 42943 42959
imp 42960 89
imp 42961 89
imp 42926 42962
imp 42963 89
imp 42964 89
imp 253 42965
imp 42966 89
imp 42967 89
imp 237 42968
imp 42969 89
imp 42970 89
all 42971
imp 42972 89
imp 42973 89
all 42974
imp 42975 89
imp 42976 89
all 42977
imp 42978 89
imp 42979 89
all 42980
imp 42981 89
* 889 267
* 42983 17
+ 40833 42984
= 5 42985
+ 35696 21769
= 1 42987
imp 42988 89
imp 42986 42989
imp 42990 89
imp 42982 42991
imp 35809 42992
all 42993
all 42994
all 42995
all 42996
+ 2281 894
= 255 42998
imp 42999 89
all 43000
imp 43001 89
imp 43002 3202
all 43003
all 43004
all 43005
+ 1533 293
s 43007
* 43008 117
s 43009
= 939 43010
imp 43011 89
all 43012
imp 43013 89
* 1 43010
+ 43015 260
= 132 43016
imp 43017 89
all 43018
imp 43019 89
imp 43020 89
imp 43014 43021
imp 43022 89
* 43008 5
s 43024
= 956 43025
imp 43026 89
all 43027
imp 43028 89
* 1 43025
+ 43030 283
= 17 43031
imp 43032 89
all 43033
imp 43034 89
imp 43035 89
imp 43029 43036
imp 43037 89
imp 43038 89
imp 43023 43039
imp 43040 89
imp 43041 89
imp 43006 43042
imp 43043 89
imp 43044 89
imp 253 43045
imp 43046 89
imp 43047 89
imp 237 43048
imp 43049 89
imp 43050 89
all 43051
imp 43052 89
imp 43053 89
all 43054
imp 43055 89
imp 43056 89
all 43057
imp 43058 89
imp 43059 89
all 43060
imp 43061 89
* 12237 17
+ 40828 43063
= 5 43064
+ 35772 2164
= 1 43066
imp 43067 89
imp 43065 43068
imp 43069 89
imp 43062 43070
imp 38150 43071
all 43072
all 43073
all 43074
all 43075
all 43076
imp 36526 43077
imp 40848 9685
all 43079
all 43080
all 43081
imp 43082 40887
imp 43083 89
imp 43084 89
imp 253 43085
imp 43086 89
imp 43087 89
imp 237 43088
imp 43089 89
imp 43090 89
all 43091
imp 43092 89
imp 43093 89
all 43094
imp 43095 89
imp 43096 89
all 43097
imp 43098 89
imp 43099 89
all 43100
imp 43101 89
* 39505 17
+ 2159 43103
= 5 43104
imp 43105 2167
imp 43106 89
imp 43102 43107
imp 37753 43108
all 43109
all 43110
all 43111
all 43112
all 43113
imp 36547 43114
all 43115
imp 2098 4377
all 43117
all 43118
all 43119
imp 43120 2138
imp 43121 89
imp 43122 89
imp 253 43123
imp 43124 89
imp 43125 89
imp 237 43126
imp 43127 89
imp 43128 89
all 43129
imp 43130 89
imp 43131 89
all 43132
imp 43133 89
imp 43134 89
all 43135
imp 43136 89
imp 43137 89
all 43138
imp 43139 89
* 1206 283
* 43141 17
+ 2159 43142
= 5 43143
imp 43144 2167
imp 43145 89
imp 43140 43146
imp 9814 43147
all 43148
all 43149
all 43150
all 43151
all 43152
imp 36573 43153
all 43154
all 43155
+ 4408 2033
s 43157
+ 43158 1
= 43159 302
imp 43160 89
all 43161
imp 43162 89
+ 307 43157
= 267 43164
imp 43165 89
all 43166
imp 43167 89
imp 43168 89
imp 43163 43169
imp 43170 89
imp 43171 4441
imp 43172 89
imp 292 43173
imp 276 43174
imp 1203 43175
all 43176
all 43177
all 43178
imp 43179 1494
imp 43180 89
imp 43181 89
imp 253 43182
imp 43183 89
imp 43184 89
imp 237 43185
imp 43186 89
imp 43187 89
all 43188
imp 43189 89
imp 43190 89
all 43191
imp 43192 89
imp 43193 89
all 43194
imp 43195 89
imp 43196 89
all 43197
imp 43198 89
imp 2098 43175
all 43200
all 43201
all 43202
imp 43203 2138
imp 43204 89
imp 43205 89
imp 253 43206
imp 43207 89
imp 43208 89
imp 237 43209
imp 43210 89
imp 43211 89
all 43212
imp 43213 89
imp 43214 89
all 43215
imp 43216 89
imp 43217 89
all 43218
imp 43219 89
imp 43220 89
all 43221
imp 43222 89
imp 43223 2169
imp 43199 43224
all 43225
all 43226
all 43227
all 43228
all 43229
imp 36619 43230
all 43231
all 43232
all 43233
spec 2181 260 4245
spec 43234 283 43235
spec 43156 132 43236
spec 43116 117 43237
spec 43078 17 43238
mp 1514 43239 4245
spec 42997 132 43240
spec 42917 117 43241
spec 42839 17 43242
spec 42763 5 43243
spec 42687 1 43244
mp 1514 43245 4245
imp 36838 9949
imp 43247 89
imp 43248 89
imp 253 43249
imp 43250 89
imp 43251 89
imp 237 43252
imp 43253 89
imp 43254 89
all 43255
imp 43256 89
imp 43257 89
all 43258
imp 43259 89
imp 43260 89
all 43261
imp 43262 89
imp 43263 89
all 43264
imp 43265 89
+ 132 132
= 35414 1
* 4896 132
* 4896 283
= 43270 1
* 51 132
+ 43272 43272
+ 22212 22212
= 43274 1
+ 132 43272
+ 283 22212
= 43277 5600
spec 56 132 4245
refl 43276
law 43280
subst 43278 43272 132 43279 43281
+ 1 22212
= 43274 43283
refl 43273
law 43285
subst 43284 43272 132 43279 43286
subst 43275 43276 43267 43282 43287
spec 4940 132 4947
subst 43271 43273 43267 43288 43289
= 35414 12314
refl 33545
law 43292
subst 43291 221 4896 5057 43293
subst 43268 43269 43267 43290 43294
subst 43266 33545 43267 43295 4245
mp 42616 43246 43296
mp 42549 4245 4245
intro 43298
intro 43299
mp 42553 43297 43300
intro 43301
dne 43302
subst 1119 5 42543 43303 26318
refl 42543
law 43305
subst 42548 42543 5 43304 43306
refl 21385
law 43308
subst 42545 5 42543 43307 43309
+ 1 42546
+ 43311 51
= 20617 43312
* 283 41590
+ 43314 51
* 260 1999
+ 43316 51
= 41315 43317
imp 36526 43318
* 267 1999
+ 43320 51
= 491 43321
imp 36547 43322
all 43323
* 295 1999
+ 43325 51
= 491 43326
imp 36573 43327
all 43328
all 43329
= 4105 2018
imp 36619 2022
all 43332
all 43333
all 43334
imp 43331 43335
spec 2028 260 4245
spec 43336 283 43337
mp 2185 43338 4245
spec 43330 132 43339
spec 43324 117 43340
spec 43319 17 43341
mp 1514 43342 4245
subst 41593 1996 43315 43343 41646
* 260 1996
+ 43345 51
+ 43346 43346
= 43347 1
* 17 1441
+ 43349 43349
+ 51 43350
+ 51 43351
+ 43315 42542
+ 43353 51
+ 43346 42546
+ 43355 51
= 1 43356
= 43356 1
+ 43351 51
* 117 3103
+ 43360 43360
+ 51 43361
+ 43362 51
= 43363 1
+ 43350 51
+ 51 43365
+ 43361 51
+ 51 43367
= 43368 238
= 43367 1
+ 51 43349
+ 43349 43371
+ 43360 238
+ 43360 1
+ 51 43374
= 43373 43375
* 132 35503
+ 43377 8
+ 43377 1
+ 5 43379
= 43378 43380
all 43381
spec 34 43349 4245
spec 43382 51 43383
spec 43376 43349 43384
+ 43349 51
+ 43349 43386
+ 43360 51
+ 43360 43388
= 43389 43374
+ 1 43360
= 43374 43391
spec 15 43349 4245
spec 43392 51 43393
refl 43387
law 43395
subst 43390 43386 43371 43394 43396
+ 43361 1
+ 43360 43374
= 43398 43399
+ 43377 5
+ 43401 1
= 43402 43378
all 43403
spec 23 43349 4245
spec 43404 43349 43405
spec 43400 51 43406
subst 43370 43387 43372 43397 43407
subst 43370 43372 43351 43385 43408
refl 43366
law 43410
subst 43369 43365 43351 43409 43411
+ 43362 1
+ 51 43398
= 43413 43414
spec 4993 43350 4994
spec 43415 51 43416
subst 43364 43366 43352 43412 43417
= 43356 2018
= 43355 1
+ 43371 43349
+ 51 43360
+ 43422 1
= 43423 43375
spec 4993 43349 4994
spec 43424 43349 43425
+ 43371 42542
+ 43422 42546
= 43428 43423
= 42546 1
* 1441 17
* 3103 117
= 43432 1
* 17 3104
* 117 2159
= 43435 391
refl 43434
law 43437
subst 43436 3104 1441 41736 43438
spec 41730 17 41731
subst 43433 43434 43349 43439 43440
= 42546 2006
refl 42542
law 43443
subst 43442 3104 1441 41736 43444
subst 43430 43431 43349 43441 43445
refl 43427
law 43447
subst 43429 42542 43349 43446 43448
= 43355 43311
= 43346 1
= 43346 2018
= 43345 1
= 1 42546
spec 41743 17 41744
subst 43454 42542 43314 43455 43444
subst 43453 42542 43431 43445 43456
subst 43453 43431 43434 43440 43457
subst 43453 43434 43349 43439 43458
refl 43315
law 43460
subst 43452 43314 43349 43459 43461
subst 43451 43386 43371 43394 43462
refl 43353
law 43464
subst 43450 43315 43371 43463 43465
subst 43420 43427 43421 43449 43466
subst 43420 43421 43351 43426 43467
refl 43354
law 43469
subst 43419 43353 43351 43468 43470
subst 43358 43359 43352 43418 43471
subst 43357 43354 43352 43472 43470
+ 43371 43371
+ 43422 43422
= 43475 1
+ 51 43372
+ 43360 43422
+ 51 43478
= 43479 238
refl 43477
law 43481
subst 43480 43372 43351 43385 43482
spec 43424 43371 43425
subst 43476 43477 43352 43483 43484
+ 43371 43315
+ 43422 43346
= 43487 43423
refl 43486
law 43489
subst 43488 43315 43371 43463 43490
+ 1 43346
= 43347 43492
+ 43315 43315
refl 43494
law 43495
subst 43493 43315 43371 43463 43496
subst 43348 43486 43474 43491 43497
subst 43348 43474 43352 43485 43498
subst 43348 43352 43354 43473 43499
subst 43313 43315 1996 43344 43500
subst 42541 42544 21385 43310 43501
* 117 32507
* 132 133
+ 41315 1775
= 43504 43505
spec 42206 117 42207
spec 43506 117 43507
= 42537 1775
* 4896 117
= 43269 1
+ 223 223
= 43273 1
+ 117 223
= 43276 133
spec 56 117 4245
refl 43514
law 43517
subst 43515 223 117 43516 43518
+ 1 43272
= 43273 43520
refl 43512
law 43522
subst 43521 223 117 43516 43523
subst 43513 43514 32507 43519 43524
spec 4940 117 4947
subst 43511 43512 32507 43525 43526
= 33545 5193
subst 43528 221 4896 5057 36018
subst 36013 43510 32507 43527 43529
refl 42534
law 43531
subst 43509 3133 32507 43530 43532
subst 42538 43503 42539 43508 43533
subst 42538 42539 21385 43502 43534
mp 42535 42536 43535
intro 43536
mp 2254 4245 43537
* 117 1697
= 43539 1
spec 2256 1697 4245
* 132 3133
= 43542 1
mp 42551 4245 4245
intro 43544
intro 43545
mp 42553 43297 43546
intro 43547
dne 43548
subst 26207 1 42550 43549 26216
+ 41856 41856
+ 1 41387
= 42681 43552
refl 42550
law 43554
subst 43553 500 41856 41869 43555
subst 42682 42550 43551 43556 43555
* 117 32497
* 132 32507
= 43559 1
+ 500 500
+ 1906 1906
= 43562 1
+ 41856 500
+ 41387 1906
+ 41387 1
= 43565 43566
refl 43564
law 43568
subst 43567 500 41856 41869 43569
+ 1 1906
= 43562 43571
refl 43561
law 43573
subst 43572 500 41856 41869 43574
subst 43563 43564 43551 43570 43575
* 132 118
+ 1906 1775
= 43577 43578
spec 42206 17 42207
spec 43579 17 43580
subst 43560 43561 43551 43576 43581
= 43542 1775
= 3133 1
= 43510 1
= 43512 1
= 43514 118
spec 56 17 4245
refl 32951
law 43589
subst 43587 16784 17 43588 43590
+ 1 223
= 43512 43592
refl 32948
law 43594
subst 43593 16784 17 43588 43595
subst 43586 32951 32497 43591 43596
spec 4940 17 4947
subst 43585 32948 32497 43597 43598
= 3133 2006
refl 1697
law 43601
subst 43600 221 4896 5057 43602
subst 43584 32945 32497 43599 43603
refl 43539
law 43605
subst 43583 1697 32497 43604 43606
subst 43543 43558 43551 43582 43607
subst 43543 43551 42550 43557 43608
subst 43543 42550 1 43550 43609
mp 43540 43541 43610
intro 43611
mp 2258 43538 43612
intro 43613
intro 43614
intro 43615
intro 43616
gen 43617
gen 43618
gen 43619
gen 43620
gen 43621
gen 43622
gen 43623
mp 2271 42533 43624
intro 43625
imp 3043 2069
all 43627
all 43628
all 43629
= 1465 3050
imp 43631 89
all 43632
imp 43633 89
+ 3055 295
= 132 43635
imp 43636 89
all 43637
imp 43638 89
imp 43639 89
imp 43634 43640
imp 43641 89
= 1478 3065
imp 43643 89
all 43644
imp 43645 89
+ 3070 267
= 17 43647
imp 43648 89
all 43649
imp 43650 89
imp 43651 89
imp 43646 43652
imp 43653 89
imp 43654 89
imp 43642 43655
imp 43656 89
imp 43657 89
imp 43630 43658
imp 43659 89
imp 43660 89
imp 253 43661
imp 43662 89
imp 43663 89
imp 237 43664
imp 43665 89
imp 43666 89
all 43667
imp 43668 89
imp 43669 89
all 43670
imp 43671 89
imp 43672 89
all 43673
imp 43674 89
imp 43675 89
all 43676
imp 43677 89
+ 1533 2389
= 255 43679
imp 43680 89
all 43681
imp 43682 89
imp 43683 2069
all 43684
all 43685
all 43686
+ 894 1248
s 43688
* 43689 117
s 43690
= 939 43691
imp 43692 89
all 43693
imp 43694 89
* 1 43691
+ 43696 260
= 132 43697
imp 43698 89
all 43699
imp 43700 89
imp 43701 89
imp 43695 43702
imp 43703 89
* 43689 5
s 43705
= 956 43706
imp 43707 89
all 43708
imp 43709 89
* 1 43706
+ 43711 283
= 17 43712
imp 43713 89
all 43714
imp 43715 89
imp 43716 89
imp 43710 43717
imp 43718 89
imp 43719 89
imp 43704 43720
imp 43721 89
imp 43722 89
imp 43687 43723
imp 43724 89
imp 43725 89
imp 253 43726
imp 43727 89
imp 43728 89
imp 237 43729
imp 43730 89
imp 43731 89
all 43732
imp 43733 89
imp 43734 89
all 43735
imp 43736 89
imp 43737 89
all 43738
imp 43739 89
imp 43740 89
all 43741
imp 43742 89
imp 43743 2169
imp 43678 43744
all 43745
all 43746
all 43747
all 43748
imp 2175 43749
all 43750
imp 36762 36695
imp 43752 89
imp 43753 89
imp 253 43754
imp 43755 89
imp 43756 89
imp 237 43757
imp 43758 89
imp 43759 89
all 43760
imp 43761 89
imp 43762 89
all 43763
imp 43764 89
imp 43765 89
all 43766
imp 43767 89
imp 43768 89
all 43769
imp 43770 89
+ 1204 0
= 255 43772
imp 43773 89
all 43774
imp 43775 89
imp 43776 35549
all 43777
all 43778
all 43779
+ 896 0
s 43781
* 43782 117
s 43783
= 939 43784
imp 43785 89
all 43786
imp 43787 89
* 1 43784
+ 43789 260
= 132 43790
imp 43791 89
all 43792
imp 43793 89
imp 43794 89
imp 43788 43795
imp 43796 89
* 43782 5
s 43798
= 956 43799
imp 43800 89
all 43801
imp 43802 89
* 1 43799
+ 43804 283
= 17 43805
imp 43806 89
all 43807
imp 43808 89
imp 43809 89
imp 43803 43810
imp 43811 89
imp 43812 89
imp 43797 43813
imp 43814 89
imp 43815 89
imp 43780 43816
imp 43817 89
imp 43818 89
imp 253 43819
imp 43820 89
imp 43821 89
imp 237 43822
imp 43823 89
imp 43824 89
all 43825
imp 43826 89
imp 43827 89
all 43828
imp 43829 89
imp 43830 89
all 43831
imp 43832 89
imp 43833 89
all 43834
imp 43835 89
* 35599 17
+ 2164 43837
= 5 43838
imp 43839 21532
imp 43840 89
imp 43836 43841
imp 43771 43842
all 43843
all 43844
all 43845
all 43846
ind 2175
* 1006 117
+ 3519 43849
= 17 43850
imp 259 2069
all 43852
all 43853
all 43854
imp 43855 36734
imp 43856 89
imp 43857 89
imp 253 43858
imp 43859 89
imp 43860 89
imp 237 43861
imp 43862 89
imp 43863 89
all 43864
imp 43865 89
imp 43866 89
all 43867
imp 43868 89
imp 43869 89
all 43870
imp 43871 89
imp 43872 89
all 43873
imp 43874 89
imp 43875 36757
imp 259 2319
all 43877
all 43878
all 43879
imp 43880 1397
imp 43881 89
imp 43882 89
imp 253 43883
imp 43884 89
imp 43885 89
imp 237 43886
imp 43887 89
imp 43888 89
all 43889
imp 43890 89
imp 43891 89
all 43892
imp 43893 89
imp 43894 89
all 43895
imp 43896 89
imp 43897 89
all 43898
imp 43899 89
imp 43900 1420
all 43901
+ 2687 1329
s 43903
+ 43904 1
= 43905 302
imp 43906 89
all 43907
imp 43908 89
+ 307 43903
= 267 43910
imp 43911 89
all 43912
imp 43913 89
imp 43914 89
imp 43909 43915
imp 43916 89
imp 43917 2720
imp 43918 89
imp 292 43919
imp 276 43920
imp 259 43921
all 43922
all 43923
all 43924
imp 43925 1397
imp 43926 89
imp 43927 89
imp 253 43928
imp 43929 89
imp 43930 89
imp 237 43931
imp 43932 89
imp 43933 89
all 43934
imp 43935 89
imp 43936 89
all 43937
imp 43938 89
imp 43939 89
all 43940
imp 43941 89
imp 43942 89
all 43943
imp 43944 89
imp 43945 1420
all 43946
all 43947
spec 1424 295 4245
spec 43948 267 43949
spec 43902 117 43950
spec 43876 17 43951
mp 43771 43952 4245
mp 36663 43953 36863
intro 43954
dne 43955
subst 2890 117 51 43956 18126
* 1006 1
+ 41713 43958
= 17 43959
mp 36663 43953 33898
intro 43961
dne 43962
subst 1099 17 0 43963 9090
* 35599 0
+ 41710 43965
* 1006 0
+ 41713 43967
= 1 43968
= 43968 1
add0 283
law 43971
+ 283 43965
+ 260 43967
= 43974 2951
= 43967 1
* 35503 0
mul0 35503
law 43978
= 43967 9104
= 4178 10052
spec 66 267 4245
spec 43981 132 43982
refl 43965
law 43984
subst 43980 35599 35503 43983 43985
subst 43976 43977 0 43979 43986
refl 43973
law 43988
subst 43975 43965 0 43987 43989
+ 1 43967
= 43968 43991
refl 43966
law 43993
subst 43992 41710 283 41772 43994
subst 43970 43973 12655 43990 43995
subst 43970 12655 283 43972 43996
subst 43969 43966 283 43997 43994
imp 8823 2069
all 43999
all 44000
all 44001
imp 44002 9949
imp 44003 89
imp 44004 89
imp 253 44005
imp 44006 89
imp 44007 89
imp 237 44008
imp 44009 89
imp 44010 89
all 44011
imp 44012 89
imp 44013 89
all 44014
imp 44015 89
imp 44016 89
all 44017
imp 44018 89
imp 44019 89
all 44020
imp 44021 89
subst 44022 9976 260 9978 4245
mp 36547 37856 44023
mp 35573 44024 4245
mp 37629 44025 37861
intro 44026
dne 44027
subst 1516 283 43966 43998 44028
subst 43960 0 17 43964 44029
subst 43851 51 117 43957 44030
mp 43839 4245 44031
+ 2159 1304
= 5 44033
+ 3519 41710
= 5 44035
+ 36882 42307
+ 36879 41710
= 1 44038
= 44038 1
+ 0 132
spec 3 132 4245
+ 0 42307
+ 0 41710
= 44044 2
refl 44043
law 44046
subst 44045 42307 132 42342 44047
+ 1 41710
= 44038 44049
refl 44037
law 44051
subst 44050 36882 0 36889 44052
subst 44040 44043 44041 44048 44053
subst 44040 44041 132 44042 44054
subst 44039 44037 132 44055 44052
mp 37629 44025 37870
intro 44057
dne 44058
subst 109 132 44037 44056 44059
subst 44036 0 17 43964 44060
subst 44034 51 117 43957 44061
mp 21531 44032 44062
intro 44063
intro 44064
intro 44065
gen 44066
gen 44067
gen 44068
gen 44069
mp 43847 43848 44070
imp 2280 2724
all 44072
all 44073
all 44074
imp 44075 2610
imp 44076 89
imp 44077 89
imp 253 44078
imp 44079 89
imp 44080 89
imp 237 44081
imp 44082 89
imp 44083 89
all 44084
imp 44085 89
imp 44086 89
all 44087
imp 44088 89
imp 44089 89
all 44090
imp 44091 89
imp 44092 89
all 44093
imp 44094 89
= 283 37527
= 132 37529
imp 44097 89
imp 44096 44098
imp 44099 89
imp 44100 89
imp 44095 44101
imp 44102 89
imp 44103 89
all 44104
imp 44105 89
imp 44106 89
all 44107
imp 33183 2319
all 44109
all 44110
all 44111
= 2341 33190
imp 44113 89
all 44114
imp 44115 89
+ 33195 293
= 132 44117
imp 44118 89
all 44119
imp 44120 89
imp 44121 89
imp 44116 44122
imp 44123 89
imp 44124 33219
imp 44125 89
imp 44126 89
imp 44112 44127
imp 44128 89
imp 44129 89
imp 253 44130
imp 44131 89
imp 44132 89
imp 237 44133
imp 44134 89
imp 44135 89
all 44136
imp 44137 89
imp 44138 89
all 44139
imp 44140 89
imp 44141 89
all 44142
imp 44143 89
imp 44144 89
all 44145
imp 44146 89
imp 2384 3202
all 44148
all 44149
all 44150
imp 44151 3930
imp 44152 89
imp 44153 89
imp 253 44154
imp 44155 89
imp 44156 89
imp 237 44157
imp 44158 89
imp 44159 89
all 44160
imp 44161 89
imp 44162 89
all 44163
imp 44164 89
imp 44165 89
all 44166
imp 44167 89
imp 44168 89
all 44169
imp 44170 89
+ 913 7995
= 260 44172
imp 44173 37594
imp 44174 89
imp 44175 89
imp 44171 44176
imp 44177 89
imp 44178 89
all 44179
imp 44180 89
imp 44181 89
all 44182
imp 44183 89
imp 44147 44184
imp 33259 2724
all 44186
all 44187
all 44188
imp 44189 33298
imp 44190 89
imp 44191 89
imp 253 44192
imp 44193 89
imp 44194 89
imp 237 44195
imp 44196 89
imp 44197 89
all 44198
imp 44199 89
imp 44200 89
all 44201
imp 44202 89
imp 44203 89
all 44204
imp 44205 89
imp 44206 89
all 44207
imp 44208 89
+ 36957 8149
= 117 44210
+ 5 4780
= 17 44212
imp 44213 89
imp 44211 44214
imp 44215 89
imp 44216 89
imp 19249 44217
imp 44218 89
imp 44219 89
all 44220
imp 44221 89
imp 44222 89
all 44223
imp 44224 89
imp 44209 44225
all 44226
imp 1000 3202
all 44228
all 44229
all 44230
imp 44231 1179
imp 44232 89
imp 44233 89
imp 253 44234
imp 44235 89
imp 44236 89
imp 237 44237
imp 44238 89
imp 44239 89
all 44240
imp 44241 89
imp 44242 89
all 44243
imp 44244 89
imp 44245 89
all 44246
imp 44247 89
imp 44248 89
all 44249
imp 44250 89
+ 1223 4779
= 117 44252
* 1 1204
+ 5 44254
= 17 44255
imp 44256 89
imp 44253 44257
imp 44258 89
imp 44259 89
imp 9834 44260
imp 44261 89
imp 44262 89
all 44263
imp 44264 89
imp 44265 89
all 44266
imp 44267 89
imp 44251 44268
all 44269
all 44270
imp 1000 12948
all 44272
all 44273
all 44274
imp 44275 1179
imp 44276 89
imp 44277 89
imp 253 44278
imp 44279 89
imp 44280 89
imp 237 44281
imp 44282 89
imp 44283 89
all 44284
imp 44285 89
imp 44286 89
all 44287
imp 44288 89
imp 44289 89
all 44290
imp 44291 89
imp 44292 89
all 44293
imp 44294 89
+ 1551 1304
= 117 44296
* 1 1533
+ 5 44298
= 17 44299
imp 44300 89
imp 44297 44301
imp 44302 89
imp 44303 89
imp 9903 44304
imp 44305 89
imp 44306 89
all 44307
imp 44308 89
imp 44309 89
all 44310
imp 44311 89
imp 44295 44312
all 44313
all 44314
all 44315
spec 1326 293 4245
spec 44316 295 44317
spec 44271 132 44318
spec 44227 117 44319
spec 44185 17 44320
mp 43678 44321 4245
* 42904 117
+ 35599 44323
= 17 44324
+ 21769 40571
= 5 44326
imp 44327 89
imp 44325 44328
imp 44329 89
* 42983 132
+ 1006 44331
= 117 44332
* 295 132
+ 44334 40648
= 17 44335
imp 44336 89
imp 44333 44337
imp 44338 89
+ 2686 2032
= 255 44340
imp 44341 89
all 44342
imp 44343 89
imp 44344 9685
all 44345
all 44346
all 44347
+ 2032 1206
s 44349
* 44350 117
s 44351
= 939 44352
imp 44353 89
all 44354
imp 44355 89
* 1 44352
+ 44357 260
= 132 44358
imp 44359 89
all 44360
imp 44361 89
imp 44362 89
imp 44356 44363
imp 44364 89
* 44350 5
s 44366
= 956 44367
imp 44368 89
all 44369
imp 44370 89
* 1 44367
+ 44372 283
= 17 44373
imp 44374 89
all 44375
imp 44376 89
imp 44377 89
imp 44371 44378
imp 44379 89
imp 44380 89
imp 44365 44381
imp 44382 89
imp 44383 89
imp 44348 44384
imp 44385 89
imp 44386 89
imp 253 44387
imp 44388 89
imp 44389 89
imp 237 44390
imp 44391 89
imp 44392 89
all 44393
imp 44394 89
imp 44395 89
all 44396
imp 44397 89
imp 44398 89
all 44399
imp 44400 89
imp 44401 89
all 44402
imp 44403 89
= 283 44210
= 132 44212
imp 44406 89
imp 44405 44407
imp 44408 89
imp 44409 89
imp 44404 44410
imp 44411 89
imp 44412 89
all 44413
imp 44414 89
imp 44415 89
all 44416
+ 2030 1204
s 44418
= 255 44419
imp 44420 89
all 44421
imp 44422 89
imp 44423 2724
all 44424
all 44425
all 44426
+ 1204 896
s 44428
s 44429
* 44430 117
s 44431
= 1465 44432
imp 44433 89
all 44434
imp 44435 89
* 1 44432
+ 44437 295
= 132 44438
imp 44439 89
all 44440
imp 44441 89
imp 44442 89
imp 44436 44443
imp 44444 89
* 44430 5
s 44446
= 1478 44447
imp 44448 89
all 44449
imp 44450 89
* 1 44447
+ 44452 267
= 17 44453
imp 44454 89
all 44455
imp 44456 89
imp 44457 89
imp 44451 44458
imp 44459 89
imp 44460 89
imp 44445 44461
imp 44462 89
imp 44463 89
imp 44427 44464
imp 44465 89
imp 44466 89
imp 253 44467
imp 44468 89
imp 44469 89
imp 237 44470
imp 44471 89
imp 44472 89
all 44473
imp 44474 89
imp 44475 89
all 44476
imp 44477 89
imp 44478 89
all 44479
imp 44480 89
imp 44481 89
all 44482
imp 44483 89
+ 2281 1533
s 44485
= 255 44486
imp 44487 89
all 44488
imp 44489 89
imp 44490 3202
all 44491
all 44492
all 44493
s 2094
s 44495
* 44496 117
s 44497
= 2341 44498
imp 44499 89
all 44500
imp 44501 89
* 1 44498
+ 44503 293
= 132 44504
imp 44505 89
all 44506
imp 44507 89
imp 44508 89
imp 44502 44509
imp 44510 89
* 44496 5
s 44512
= 956 44513
imp 44514 89
all 44515
imp 44516 89
* 1 44513
+ 44518 283
= 17 44519
imp 44520 89
all 44521
imp 44522 89
imp 44523 89
imp 44517 44524
imp 44525 89
imp 44526 89
imp 44511 44527
imp 44528 89
imp 44529 89
imp 44494 44530
imp 44531 89
imp 44532 89
imp 253 44533
imp 44534 89
imp 44535 89
imp 237 44536
imp 44537 89
imp 44538 89
all 44539
imp 44540 89
imp 44541 89
all 44542
imp 44543 89
imp 44544 89
all 44545
imp 44546 89
imp 44547 89
all 44548
imp 44549 89
+ 3164 2030
= 255 44551
imp 44552 89
all 44553
imp 44554 89
imp 44555 4377
all 44556
all 44557
all 44558
* 44419 117
s 44560
= 939 44561
imp 44562 89
all 44563
imp 44564 89
* 1 44561
+ 44566 260
= 132 44567
imp 44568 89
all 44569
imp 44570 89
imp 44571 89
imp 44565 44572
imp 44573 89
* 44419 5
s 44575
= 956 44576
imp 44577 89
all 44578
imp 44579 89
* 1 44576
+ 44581 283
= 17 44582
imp 44583 89
all 44584
imp 44585 89
imp 44586 89
imp 44580 44587
imp 44588 89
imp 44589 89
imp 44574 44590
imp 44591 89
imp 44592 89
imp 44559 44593
imp 44594 89
imp 44595 89
imp 253 44596
imp 44597 89
imp 44598 89
imp 237 44599
imp 44600 89
imp 44601 89
all 44602
imp 44603 89
imp 44604 89
all 44605
imp 44606 89
imp 44607 89
all 44608
imp 44609 89
imp 44610 89
all 44611
imp 44612 89
= 260 44252
imp 44614 44257
imp 44615 89
imp 44616 89
imp 44613 44617
imp 44618 89
imp 44619 89
all 44620
imp 44621 89
imp 44622 89
all 44623
imp 44624 89
imp 44550 44625
s 44340
= 255 44627
imp 44628 89
all 44629
imp 44630 89
imp 44631 9685
all 44632
all 44633
all 44634
s 44350
* 44636 117
s 44637
= 939 44638
imp 44639 89
all 44640
imp 44641 89
* 1 44638
+ 44643 260
= 132 44644
imp 44645 89
all 44646
imp 44647 89
imp 44648 89
imp 44642 44649
imp 44650 89
* 44636 5
s 44652
= 956 44653
imp 44654 89
all 44655
imp 44656 89
* 1 44653
+ 44658 283
= 17 44659
imp 44660 89
all 44661
imp 44662 89
imp 44663 89
imp 44657 44664
imp 44665 89
imp 44666 89
imp 44651 44667
imp 44668 89
imp 44669 89
imp 44635 44670
imp 44671 89
imp 44672 89
imp 253 44673
imp 44674 89
imp 44675 89
imp 237 44676
imp 44677 89
imp 44678 89
all 44679
imp 44680 89
imp 44681 89
all 44682
imp 44683 89
imp 44684 89
all 44685
imp 44686 89
imp 44687 89
all 44688
imp 44689 89
+ 4340 2281
= 255 44691
imp 44692 89
all 44693
imp 44694 89
imp 44695 4445
all 44696
all 44697
all 44698
* 44486 117
s 44700
= 939 44701
imp 44702 89
all 44703
imp 44704 89
* 1 44701
+ 44706 260
= 132 44707
imp 44708 89
all 44709
imp 44710 89
imp 44711 89
imp 44705 44712
imp 44713 89
* 44486 5
s 44715
= 956 44716
imp 44717 89
all 44718
imp 44719 89
* 1 44716
+ 44721 283
= 17 44722
imp 44723 89
all 44724
imp 44725 89
imp 44726 89
imp 44720 44727
imp 44728 89
imp 44729 89
imp 44714 44730
imp 44731 89
imp 44732 89
imp 44699 44733
imp 44734 89
imp 44735 89
imp 253 44736
imp 44737 89
imp 44738 89
imp 237 44739
imp 44740 89
imp 44741 89
all 44742
imp 44743 89
imp 44744 89
all 44745
imp 44746 89
imp 44747 89
all 44748
imp 44749 89
imp 44750 89
all 44751
imp 44752 89
+ 1551 4798
= 117 44754
imp 44755 44301
imp 44756 89
imp 44757 89
imp 44753 44758
imp 44759 89
imp 44760 89
all 44761
imp 44762 89
imp 44763 89
all 44764
imp 44765 89
imp 44690 44766
all 44767
imp 1000 4377
all 44769
all 44770
all 44771
imp 44772 1179
imp 44773 89
imp 44774 89
imp 253 44775
imp 44776 89
imp 44777 89
imp 237 44778
imp 44779 89
imp 44780 89
all 44781
imp 44782 89
imp 44783 89
all 44784
imp 44785 89
imp 44786 89
all 44787
imp 44788 89
imp 44789 89
all 44790
imp 44791 89
+ 35529 11290
= 117 44793
* 1 2032
+ 5 44795
= 17 44796
imp 44797 89
imp 44794 44798
imp 44799 89
imp 44800 89
imp 8078 44801
imp 44802 89
imp 44803 89
all 44804
imp 44805 89
imp 44806 89
all 44807
imp 44808 89
imp 44792 44809
all 44810
all 44811
imp 1000 15372
all 44813
all 44814
all 44815
imp 44816 1179
imp 44817 89
imp 44818 89
imp 253 44819
imp 44820 89
imp 44821 89
imp 237 44822
imp 44823 89
imp 44824 89
all 44825
imp 44826 89
imp 44827 89
all 44828
imp 44829 89
imp 44830 89
all 44831
imp 44832 89
imp 44833 89
all 44834
imp 44835 89
imp 22572 1282
imp 44837 89
imp 44838 89
imp 253 44839
imp 44840 89
imp 44841 89
imp 237 44842
imp 44843 89
imp 44844 89
all 44845
imp 44846 89
imp 44847 89
all 44848
imp 44849 89
imp 44850 89
all 44851
imp 44852 89
imp 44853 89
all 44854
imp 44855 89
+ 2049 1304
= 117 44857
* 1 2030
+ 5 44859
= 17 44860
imp 44861 89
imp 44858 44862
imp 44863 89
imp 44864 89
imp 44856 44865
imp 44866 89
imp 44867 89
all 44868
imp 44869 89
imp 44870 89
all 44871
imp 44872 89
imp 44836 44873
all 44874
all 44875
all 44876
spec 1326 896 4245
spec 44877 889 44878
spec 44812 26687 44879
spec 44768 117 44880
spec 44626 17 44881
+ 293 938
+ 889 940
= 44884 1
+ 51 17351
+ 889 267
s 44887
= 1 44888
= 44888 1
+ 17351 51
+ 267 889
+ 44892 51
= 44893 1
+ 51 293
+ 260 44895
+ 267 238
+ 51 3549
= 44897 44898
+ 295 8
+ 5 3544
= 44900 44901
all 44902
spec 34 260 4245
spec 44903 51 44904
spec 44899 293 44905
+ 260 2273
+ 267 2674
= 44908 3549
spec 12202 51 12203
refl 44907
law 44911
subst 44909 2273 44895 44910 44912
+ 44892 1
+ 267 3428
= 44914 44915
+ 26670 1
= 44917 44900
all 44918
spec 23 260 4245
spec 44919 293 44920
spec 44916 51 44921
subst 44894 44907 44896 44913 44922
subst 44894 44896 44886 44906 44923
= 1 44893
+ 17351 0
s 44926
+ 44892 0
s 44928
= 44929 198
add0 17351
law 44931
refl 44927
law 44933
subst 44930 44926 17351 44932 44934
addS 17351 0
law 44936
subst 44894 44927 29612 44935 44937
refl 44891
law 44939
subst 44925 44891 29612 44938 44940
= 44888 198
spec 12202 260 12203
refl 26688
law 44944
subst 44942 26687 17351 44943 44945
subst 44890 29612 44891 44941 44946
subst 44890 44891 44886 44924 44947
subst 44889 26688 44886 44948 44945
+ 51 260
+ 293 44950
+ 51 267
+ 889 44952
= 44953 1
+ 51 26687
+ 51 44887
= 44956 238
refl 44955
law 44958
subst 44957 26687 17351 44943 44959
+ 889 238
+ 51 3428
= 44961 44962
spec 12214 51 12215
spec 44963 260 44964
subst 44954 44955 44886 44960 44965
= 44884 3428
= 940 1
+ 1 267
= 3549 44969
spec 15 260 4245
spec 44970 51 44971
+ 267 51
= 1 44973
= 44973 1
s 9976
+ 267 0
s 44977
= 44978 198
refl 44976
law 44980
subst 44979 9976 260 9978 44981
addS 260 0
law 44983
subst 44975 44976 938 44982 44984
refl 4106
law 44986
subst 44974 4106 938 44985 44987
subst 44968 4106 44950 44972 44988
refl 44883
law 44990
subst 44967 938 44950 44989 44991
subst 44885 44951 44886 44966 44992
subst 44885 44886 26688 44949 44993
subst 14467 44883 26688 44994 4245
mp 44484 44882 44995
* 896 295
* 44997 283
+ 42904 44998
= 132 44999
+ 41296 40749
= 117 45001
imp 45002 89
imp 45000 45003
imp 45004 89
* 894 293
* 45006 260
+ 42983 45007
= 283 45008
* 293 267
+ 41304 45010
= 132 45011
imp 45012 89
imp 45009 45013
imp 45014 89
* 1206 889
* 45016 267
+ 44997 45017
= 1 45018
subst 23575 283 44210 4245 25774
+ 44254 1207
= 45021 45018
* 45006 17
+ 40908 45023
= 5 45024
imp 45025 40915
imp 19229 3346
imp 45027 89
imp 45028 89
imp 253 45029
imp 45030 89
imp 45031 89
imp 237 45032
imp 45033 89
imp 45034 89
all 45035
imp 45036 89
imp 45037 89
all 45038
imp 45039 89
imp 45040 89
all 45041
imp 45042 89
imp 45043 89
all 45044
imp 45045 89
imp 19420 25298
imp 45047 89
imp 45048 89
imp 253 45049
imp 45050 89
imp 45051 89
imp 237 45052
imp 45053 89
imp 45054 89
all 45055
imp 45056 89
imp 45057 89
all 45058
imp 45059 89
imp 45060 89
all 45061
imp 45062 89
imp 45063 89
all 45064
imp 45065 89
= 1478 44561
imp 45067 89
all 45068
imp 45069 89
+ 44566 267
= 132 45071
imp 45072 89
all 45073
imp 45074 89
imp 45075 89
imp 45070 45076
imp 45077 89
imp 45078 44590
imp 45079 89
imp 45080 89
imp 44559 45081
imp 45082 89
imp 45083 89
imp 253 45084
imp 45085 89
imp 45086 89
imp 237 45087
imp 45088 89
imp 45089 89
all 45090
imp 45091 89
imp 45092 89
all 45093
imp 45094 89
imp 45095 89
all 45096
imp 45097 89
imp 45098 89
all 45099
imp 45100 89
* 45016 117
+ 39503 45102
= 17 45103
+ 41009 12234
= 1 45105
imp 45106 89
imp 45104 45107
imp 45108 89
imp 45101 45109
imp 45066 45110
imp 19577 16354
imp 45112 89
imp 45113 89
imp 253 45114
imp 45115 89
imp 45116 89
imp 237 45117
imp 45118 89
imp 45119 89
all 45120
imp 45121 89
imp 45122 89
all 45123
imp 45124 89
imp 45125 89
all 45126
imp 45127 89
imp 45128 89
all 45129
imp 45130 89
* 1204 896
* 45132 132
+ 39505 45133
= 5 45134
* 894 132
+ 45136 12237
= 1 45137
imp 45138 89
imp 45135 45139
imp 45140 89
imp 44753 45141
imp 45131 45142
all 45143
imp 19719 25356
imp 45145 89
imp 45146 89
imp 253 45147
imp 45148 89
imp 45149 89
imp 237 45150
imp 45151 89
imp 45152 89
all 45153
imp 45154 89
imp 45155 89
all 45156
imp 45157 89
imp 45158 89
all 45159
imp 45160 89
imp 45161 89
all 45162
imp 45163 89
+ 4338 2686
= 255 45165
imp 45166 89
all 45167
imp 45168 89
imp 45169 5632
all 45170
all 45171
all 45172
* 44627 117
s 45174
= 939 45175
imp 45176 89
all 45177
imp 45178 89
* 1 45175
+ 45180 260
= 132 45181
imp 45182 89
all 45183
imp 45184 89
imp 45185 89
imp 45179 45186
imp 45187 89
* 44627 5
s 45189
= 956 45190
imp 45191 89
all 45192
imp 45193 89
* 1 45190
+ 45195 283
= 17 45196
imp 45197 89
all 45198
imp 45199 89
imp 45200 89
imp 45194 45201
imp 45202 89
imp 45203 89
imp 45188 45204
imp 45205 89
imp 45206 89
imp 45173 45207
imp 45208 89
imp 45209 89
imp 253 45210
imp 45211 89
imp 45212 89
imp 237 45213
imp 45214 89
imp 45215 89
all 45216
imp 45217 89
imp 45218 89
all 45219
imp 45220 89
imp 45221 89
all 45222
imp 45223 89
imp 45224 89
all 45225
imp 45226 89
* 1206 260
* 1533 894
* 45229 17
+ 45228 45230
= 5 45231
* 894 260
+ 39483 45233
= 1 45234
imp 45235 89
imp 45232 45236
imp 45237 89
imp 45227 45238
imp 45164 45239
all 45240
all 45241
+ 4407 3164
= 255 45243
imp 45244 89
all 45245
imp 45246 89
imp 45247 5855
all 45248
all 45249
all 45250
s 44551
* 45252 117
s 45253
= 939 45254
imp 45255 89
all 45256
imp 45257 89
* 1 45254
+ 45259 260
= 132 45260
imp 45261 89
all 45262
imp 45263 89
imp 45264 89
imp 45258 45265
imp 45266 89
* 45252 5
s 45268
= 956 45269
imp 45270 89
all 45271
imp 45272 89
* 1 45269
+ 45274 283
= 17 45275
imp 45276 89
all 45277
imp 45278 89
imp 45279 89
imp 45273 45280
imp 45281 89
imp 45282 89
imp 45267 45283
imp 45284 89
imp 45285 89
imp 45251 45286
imp 45287 89
imp 45288 89
imp 253 45289
imp 45290 89
imp 45291 89
imp 237 45292
imp 45293 89
imp 45294 89
all 45295
imp 45296 89
imp 45297 89
all 45298
imp 45299 89
imp 45300 89
all 45301
imp 45302 89
imp 45303 89
all 45304
imp 45305 89
* 1204 117
* 2032 1206
* 45308 17
+ 45307 45309
= 5 45310
* 1204 17
+ 45312 21512
= 1 45313
imp 45314 89
imp 45311 45315
imp 45316 89
imp 45306 45317
imp 19896 45318
all 45319
all 45320
all 45321
spec 45322 117 4245
spec 45242 17 45323
spec 45144 5 45324
spec 45111 1 45325
mp 45046 45326 4245
mp 44404 45327 4245
mp 45025 4245 4245
intro 45329
intro 45330
mp 45026 45328 45331
intro 45332
dne 45333
subst 1119 5 45024 45334 26318
* 45103 1204
+ 45336 4779
= 45337 45018
mp 40914 4245 4245
intro 45339
intro 45340
mp 45026 45328 45341
intro 45342
dne 45343
subst 26207 1 40913 45344 26216
* 1206 45105
+ 45336 45346
+ 7995 45017
= 45347 45348
* 117 1206
+ 45350 21498
subst 23868 267 45351 4245 32389
* 132 1204
+ 45353 21512
* 896 45354
* 45016 1
+ 45355 45356
= 45347 45357
+ 117 36941
subst 22755 260 45359 4245 23073
= 45347 1
* 894 1206
* 293 45362
* 17 45363
* 889 894
* 17 45365
* 293 894
* 117 45367
* 889 1206
* 117 45369
+ 45368 45370
+ 45366 45371
+ 45364 45372
* 889 45351
* 45006 45359
+ 45374 45375
* 117 1204
+ 132 45377
* 45016 45378
+ 45355 45379
= 1 45380
= 45380 1
+ 45366 45370
+ 45364 45368
+ 45383 45384
* 896 1206
* 117 45386
* 896 1204
* 132 45388
+ 45387 45389
* 1206 1204
* 889 45391
* 117 45392
* 132 45369
+ 45393 45394
+ 45390 45395
= 45396 1
+ 45364 45371
+ 45366 45398
+ 45393 1
+ 45387 45400
+ 45387 1
+ 45393 45402
= 45401 45403
* 894 1204
* 132 45405
+ 45406 8
+ 45406 1
+ 5 45408
= 45407 45409
all 45410
spec 34 45366 4245
spec 45411 45364 45412
spec 45404 45371 45413
+ 45370 45384
+ 45366 45415
+ 45389 45395
+ 45387 45417
= 45418 45402
= 45417 1
+ 45370 45368
+ 45364 45421
+ 45389 45394
+ 45393 45423
= 45424 45400
+ 45389 1
+ 1 45389
= 45426 45427
spec 15 45370 4245
spec 45428 45368 45429
refl 45422
law 45431
subst 45425 45421 45371 45430 45432
+ 45389 45400
+ 45393 45426
= 45434 45435
* 894 1533
* 283 45437
+ 45438 8
+ 45438 1
+ 5 45440
= 45439 45441
all 45442
spec 34 45370 4245
spec 45443 45364 45444
spec 45436 45368 45445
subst 45420 45422 45398 45433 45446
refl 45416
law 45448
subst 45419 45415 45398 45447 45449
+ 45390 1
+ 45387 45426
= 45451 45452
+ 45406 5
+ 45454 1
= 45455 45407
all 45456
spec 23 45366 4245
spec 45457 45370 45458
spec 45453 45384 45459
subst 45397 45416 45399 45450 45460
subst 45397 45399 45373 45414 45461
+ 45383 45375
+ 45390 45379
= 45464 45451
= 45379 1
+ 36941 117
* 45367 45467
+ 45377 132
* 45369 45469
= 45470 1
* 45367 36941
* 45367 117
+ 45472 45473
* 45369 45377
* 45369 132
+ 45475 45476
= 45477 1
+ 45364 45473
+ 45393 45476
= 45480 45400
= 45476 1
* 293 4603
* 889 4632
= 45484 1
* 41383 894
spec 42051 894 42052
* 40828 894
* 12234 1206
= 45489 4780
refl 45488
law 45491
subst 45490 40828 41383 41423 45492
= 1 45489
spec 42063 894 42064
subst 45494 45488 45483 45495 45492
subst 45485 45488 45486 45493 45496
subst 45485 45486 45368 45487 45497
* 293 4770
* 889 4773
= 45500 7491
refl 45499
law 45502
subst 45501 4770 4603 4783 45503
* 45369 1
* 889 4779
= 45505 45506
spec 41824 894 41825
spec 45507 117 45508
subst 45482 45499 45483 45504 45509
subst 45482 45483 45368 45498 45510
refl 45479
law 45512
subst 45481 45473 45368 45511 45513
+ 1 45476
= 45477 45515
= 45475 1
* 17 45362
* 293 45518
* 117 45391
* 889 45520
= 45521 1
* 294 45362
spec 41808 45362 41809
* 35772 45362
* 40908 45391
* 1 45391
= 45526 45527
refl 45525
law 45529
subst 45528 35772 294 41511 45530
= 1 45526
spec 41820 45362 41826
subst 45532 45525 45519 45533 45530
subst 45522 45525 45523 45531 45534
subst 45522 45523 45364 45524 45535
* 894 36941
* 293 45537
* 1206 45377
* 889 45539
= 45540 7491
= 45539 1
* 895 1206
* 45350 1
* 117 4779
= 45544 45545
spec 41443 894 41444
spec 45546 1206 45547
* 21498 1206
* 21512 1204
= 45550 44254
spec 4781 17 4782
refl 45549
law 45553
subst 45551 21498 895 45552 45554
= 1 45550
* 21512 1
* 1206 391
= 45557 45558
* 1535 1
* 1204 59
= 45560 45561
all 45562
spec 86 894 4245
spec 45563 17 45564
spec 45559 1206 45565
subst 45556 45549 45537 45566 45554
subst 45542 45549 45543 45555 45567
subst 45542 45543 45518 45548 45568
refl 45538
law 45570
subst 45541 45537 45518 45569 45571
spec 45507 36941 45508
subst 45517 45538 45519 45572 45573
subst 45517 45519 45364 45536 45574
refl 45474
law 45576
subst 45516 45472 45364 45575 45577
subst 45478 45479 45384 45514 45578
+ 45377 1
* 45369 45580
+ 45475 45505
= 45581 45582
* 45388 8
* 45388 5
* 45388 1
+ 45585 45586
= 45584 45587
all 45588
spec 74 45367 4245
spec 45589 36941 45590
spec 45583 117 45591
subst 45471 45474 45384 45579 45592
* 45367 45359
* 45369 45378
= 45595 45505
spec 4867 36941 4868
refl 45594
law 45598
subst 45596 45359 45467 45597 45599
* 1 45378
= 45379 45601
spec 4781 293 4782
refl 45375
law 45604
subst 45602 45006 45367 45603 45605
subst 45466 45594 45468 45600 45606
subst 45466 45468 45384 45593 45607
refl 45463
law 45609
subst 45465 45375 45384 45608 45610
+ 1 45379
= 45380 45612
= 45355 1
+ 895 45350
* 889 45615
+ 45350 45353
* 896 45617
= 45618 1
* 889 895
* 889 45350
+ 45620 45621
* 896 45350
* 896 45353
+ 45623 45624
= 45625 1
+ 45366 45621
+ 45387 45624
= 45628 45402
= 45624 1
* 35771 1206
* 39508 1
* 132 7995
= 45632 45633
spec 41366 889 41367
spec 45634 1206 45635
* 40908 1206
* 39503 1204
= 45638 44254
spec 12261 117 12262
refl 45637
law 45641
subst 45639 40908 35771 45640 45642
= 1 45638
* 39503 1
* 896 1775
= 45645 45646
* 8147 1
* 894 59
= 45648 45649
all 45650
spec 86 889 4245
spec 45651 117 45652
spec 45647 1206 45653
subst 45644 45637 45621 45654 45642
subst 45630 45637 45631 45643 45655
subst 45630 45631 45370 45636 45656
refl 45627
law 45658
subst 45629 45621 45370 45657 45659
+ 1 45624
= 45625 45661
= 45623 1
* 35775 894
* 35834 1
* 117 7995
= 45665 45666
spec 41443 889 41444
spec 45667 894 45668
* 35835 894
* 41009 1206
= 45671 4780
spec 12261 17 12262
refl 45670
law 45674
subst 45672 35835 35775 45673 45675
= 1 45671
* 41009 1
* 896 391
= 45678 45679
spec 45651 17 45652
spec 45680 894 45681
subst 45677 45670 45620 45682 45675
subst 45663 45670 45664 45676 45683
subst 45663 45664 45366 45669 45684
refl 45622
law 45686
subst 45662 45620 45366 45685 45687
subst 45626 45627 45383 45660 45688
+ 45350 1
* 896 45690
+ 45623 7995
= 45691 45692
spec 12603 895 12604
spec 45693 45350 45694
subst 45619 45622 45383 45689 45695
= 45355 7995
= 45354 1
+ 45350 895
+ 45353 1
+ 1 45353
= 45700 45701
spec 15 45350 4245
spec 45702 895 45703
= 45354 45700
refl 45351
law 45706
subst 45705 21498 895 45552 45707
subst 45698 45699 45615 45704 45708
refl 45374
law 45710
subst 45697 45351 45615 45709 45711
subst 45614 45616 45383 45696 45712
refl 45376
law 45714
subst 45613 45374 45383 45713 45715
subst 45382 45463 45385 45611 45716
subst 45382 45385 45373 45462 45717
subst 45381 45376 45373 45718 45715
+ 45364 45370
+ 45366 45368
+ 45720 45721
+ 45393 45389
+ 45387 45394
+ 45723 45724
= 45725 1
+ 45370 45721
+ 45364 45727
+ 45389 45724
+ 45393 45729
= 45730 45400
= 45729 1
+ 45366 45421
+ 45387 45423
= 45734 45402
refl 45733
law 45736
subst 45735 45421 45371 45430 45737
+ 45389 45402
= 45739 45452
spec 45443 45366 45444
spec 45740 45368 45741
subst 45732 45733 45372 45738 45742
refl 45728
law 45744
subst 45731 45727 45372 45743 45745
+ 45723 1
= 45747 45435
* 1204 1533
* 896 45749
* 132 45750
+ 45751 5
+ 45752 1
+ 45751 8
= 45753 45754
all 45755
spec 23 45364 4245
spec 45756 45370 45757
spec 45748 45721 45758
subst 45726 45728 45373 45746 45759
* 894 40913
+ 45720 45761
+ 45723 45346
= 45763 45747
= 45346 1
+ 35775 41383
* 894 45766
+ 35834 11859
* 1206 45768
= 45769 1
* 894 35775
* 894 41383
+ 45771 45772
* 1206 35834
* 1206 11859
+ 45774 45775
= 45776 1
+ 45366 45772
+ 45387 45775
= 45779 45402
= 45775 1
* 117 45006
* 132 45016
= 45783 1775
refl 45782
law 45785
subst 45784 45006 45367 45603 45786
* 4603 293
* 4632 1
* 132 4779
= 45789 45790
spec 41366 894 41367
spec 45791 293 45792
* 4770 293
* 4773 889
= 45795 14554
refl 45794
law 45797
subst 45796 4770 4603 4783 45798
= 1 45795
* 4773 1
* 1206 1775
= 45801 45802
spec 45563 117 45564
spec 45803 293 45804
subst 45800 45794 45772 45805 45798
subst 45781 45794 45788 45799 45806
subst 45781 45788 45782 45793 45807
subst 45781 45782 45368 45787 45808
refl 45778
law 45810
subst 45780 45772 45368 45809 45811
+ 1 45775
= 45776 45813
= 45774 1
* 894 889
* 17 45816
* 1206 896
* 117 45818
= 45819 391
spec 4781 889 4782
refl 45817
law 45822
subst 45820 45816 45365 45821 45823
* 895 889
spec 45546 889 45547
* 21498 889
* 21512 896
= 45828 12260
refl 45827
law 45830
subst 45829 21498 895 45552 45831
= 1 45828
spec 45559 889 45565
subst 45833 45827 45771 45834 45831
subst 45815 45827 45825 45832 45835
subst 45815 45825 45817 45826 45836
subst 45815 45817 45366 45824 45837
refl 45773
law 45839
subst 45814 45771 45366 45838 45840
subst 45777 45778 45721 45812 45841
+ 35834 1
* 1206 45843
+ 45774 4779
= 45844 45845
spec 4801 35775 4802
spec 45846 41383 45847
subst 45770 45773 45721 45842 45848
= 45346 4779
= 45105 1
+ 35775 40828
+ 35834 12234
= 45853 45843
refl 45852
law 45855
subst 45854 40828 41383 41423 45856
+ 1 12234
= 45105 45858
refl 40913
law 45860
subst 45859 35835 35775 45673 45861
subst 45851 45852 45766 45857 45862
refl 45761
law 45864
subst 45850 40913 45766 45863 45865
subst 45765 45767 45721 45849 45866
refl 45762
law 45868
subst 45764 45761 45721 45867 45869
+ 1 45346
= 45347 45871
* 45024 1206
= 45336 1
* 17 45367
+ 45875 35771
* 45876 1206
+ 45370 39508
* 45878 1204
= 45879 1
* 45875 1206
+ 45881 45631
* 45370 1204
* 39508 1204
+ 45883 45884
= 45885 1
+ 45364 45631
+ 45393 45884
= 45888 45400
refl 45887
law 45890
subst 45889 45631 45370 45636 45891
+ 1 45884
= 45885 45893
= 45883 1
* 45367 1206
* 17 45896
* 45369 1204
* 117 45898
= 45899 391
spec 45507 1206 45508
refl 45897
law 45902
subst 45900 45896 45363 45901 45903
* 45370 1
* 117 45505
= 45905 45906
spec 41443 45367 41444
spec 45907 1206 45908
subst 45895 45897 45364 45904 45909
refl 45882
law 45911
subst 45894 45881 45364 45910 45912
subst 45886 45887 45720 45892 45913
* 45878 1
+ 45905 45632
= 45915 45916
+ 45389 5
* 45918 1
* 45389 1
+ 45920 59
= 45919 45921
all 45922
spec 80 45875 4245
spec 45923 35771 45924
spec 45917 1206 45925
subst 45880 45882 45720 45914 45926
= 45336 44254
= 45103 1
+ 35771 45875
+ 39508 1
+ 1 39508
= 45931 45932
spec 15 35771 4245
spec 45933 45875 45934
+ 35771 45023
+ 39508 45102
= 45937 45931
= 45102 1
* 45367 17
* 45369 117
= 45941 1
* 293 895
= 45621 1
* 294 894
spec 41808 894 41809
* 35772 894
= 45637 4780
refl 45947
law 45949
subst 45948 35772 294 41511 45950
= 1 45637
spec 41820 894 41826
subst 45952 45947 45943 45953 45950
subst 45944 45947 45945 45951 45954
subst 45944 45945 45875 45946 45955
* 293 21498
* 889 21512
= 45958 7491
refl 45957
law 45960
subst 45959 21498 895 45552 45961
spec 45507 17 45508
subst 45942 45957 45943 45962 45963
subst 45942 45943 45875 45956 45964
= 45102 2006
refl 45023
law 45967
subst 45966 45006 45367 45603 45968
subst 45939 45940 45875 45965 45969
refl 45936
law 45971
subst 45938 45023 45875 45970 45972
+ 1 45102
= 45103 45974
refl 45024
law 45976
subst 45975 40908 35771 45640 45977
subst 45929 45936 45930 45973 45978
subst 45929 45930 45876 45935 45979
refl 45873
law 45981
subst 45928 45024 45876 45980 45982
subst 45874 45877 45720 45927 45983
+ 45873 45761
refl 45985
law 45986
subst 45872 45873 45720 45984 45987
subst 45361 45762 45722 45870 45988
subst 45361 45722 45373 45760 45989
subst 45361 45373 45376 45719 45990
subst 45358 45359 260 45360 45991
subst 45349 45351 267 45352 45992
subst 45338 40913 1 45345 45993
subst 45022 45024 5 45335 45994
subst 45019 44210 283 45020 45995
mp 45009 4245 45996
* 896 267
* 889 295
+ 45998 45999
= 1 46000
subst 3386 132 44212 4245 30733
+ 1 1223
= 46003 46000
+ 45103 44254
= 46005 46000
* 45105 1204
+ 45103 46007
+ 45998 7491
= 46008 46009
* 889 45354
+ 7995 46011
= 46008 46012
= 46008 1
* 17 45369
* 293 1206
* 117 46016
+ 46017 35771
+ 46015 46018
+ 45875 46019
* 889 45359
* 293 45351
+ 46021 46022
* 896 45378
+ 46024 46011
= 1 46025
= 46025 1
+ 46015 35771
+ 45875 46017
+ 46028 46029
* 117 45388
+ 46031 39508
* 889 1204
* 132 46033
+ 45370 46034
+ 46032 46035
= 46036 1
+ 45875 46018
+ 46015 46038
+ 45370 1
+ 46031 46040
+ 46031 1
+ 45370 46042
= 46041 46043
* 132 45437
+ 46045 8
+ 46045 1
+ 5 46047
= 46046 46048
all 46049
spec 34 46015 4245
spec 46050 45875 46051
spec 46044 46018 46052
+ 35771 46029
+ 46015 46054
+ 39508 46035
+ 46031 46056
= 46057 46042
= 46056 1
+ 35771 46017
+ 45875 46060
+ 39508 46034
+ 45370 46062
= 46063 46040
spec 45933 46017 45934
refl 46061
law 46066
subst 46064 46060 46018 46065 46067
+ 39508 46040
+ 45370 45931
= 46069 46070
+ 39793 8
+ 39793 1
+ 5 46073
= 46072 46074
all 46075
spec 34 35771 4245
spec 46076 45875 46077
spec 46071 46017 46078
subst 46059 46061 46038 46068 46079
refl 46055
law 46081
subst 46058 46054 46038 46080 46082
+ 46032 1
+ 46031 45931
= 46084 46085
+ 46045 5
+ 46087 1
= 46088 46046
all 46089
spec 23 46015 4245
spec 46090 35771 46091
spec 46086 46029 46092
subst 46037 46055 46039 46083 46093
subst 46037 46039 46020 46053 46094
+ 46028 46022
+ 46032 46011
= 46097 46084
= 46011 1
* 293 45615
* 889 45617
= 46101 1
* 293 45350
+ 45943 46103
* 889 45353
+ 45621 46105
= 46106 1
+ 45875 46103
+ 45370 46105
= 46109 46040
= 46105 1
* 41383 1206
spec 42051 1206 42052
* 40828 1206
* 12234 1204
= 46115 44254
refl 46114
law 46117
subst 46116 40828 41383 41423 46118
= 1 46115
spec 42063 1206 42064
subst 46120 46114 46103 46121 46118
subst 46111 46114 46112 46119 46122
subst 46111 46112 46017 46113 46123
refl 46108
law 46125
subst 46110 46103 46017 46124 46126
+ 1 46105
= 46106 46128
refl 46104
law 46130
subst 46129 45943 45875 45956 46131
subst 46107 46108 46029 46127 46132
* 889 45690
+ 45621 7491
= 46134 46135
spec 42107 895 42108
spec 46136 45350 46137
subst 46102 46104 46029 46133 46138
= 46011 7491
refl 46022
law 46141
subst 46140 45351 45615 45709 46142
subst 46099 46100 46029 46139 46143
refl 46096
law 46145
subst 46098 46022 46029 46144 46146
+ 1 46011
= 46025 46148
= 46024 1
* 889 45467
* 896 45469
= 46152 1
* 889 36941
+ 46154 40908
* 896 45377
+ 46156 39503
= 46157 1
+ 46015 40908
+ 46031 39503
= 46160 46042
refl 46159
law 46162
subst 46161 40908 35771 45640 46163
+ 1 39503
= 46157 46165
= 46156 1
* 35775 1206
spec 45667 1206 45668
* 35835 1206
* 41009 1204
= 46171 44254
refl 46170
law 46173
subst 46172 35835 35775 45673 46174
= 1 46171
spec 45680 1206 45681
subst 46176 46170 46154 46177 46174
subst 46167 46170 46168 46175 46178
subst 46167 46168 46015 46169 46179
refl 46155
law 46181
subst 46166 46154 46015 46180 46182
subst 46158 46159 46028 46164 46183
* 896 45580
+ 46156 7995
= 46185 46186
spec 12603 36941 12604
spec 46187 117 46188
subst 46153 46155 46028 46184 46189
= 46024 7995
refl 46021
law 46192
subst 46191 45359 45467 45597 46193
subst 46150 46151 46028 46190 46194
refl 46023
law 46196
subst 46149 46021 46028 46195 46197
subst 46027 46096 46030 46147 46198
subst 46027 46030 46020 46095 46199
subst 46026 46023 46020 46200 46197
+ 46015 46017
+ 45876 46202
+ 46031 46034
+ 45878 46204
= 46205 1
+ 35771 46202
+ 45875 46207
+ 39508 46204
+ 45370 46209
= 46210 46040
= 46209 1
+ 46015 46060
+ 46031 46062
= 46214 46042
refl 46213
law 46216
subst 46215 46060 46018 46065 46217
+ 39508 46042
= 46219 46085
spec 46076 46015 46077
spec 46220 46017 46221
subst 46212 46213 46019 46218 46222
refl 46208
law 46224
subst 46211 46207 46019 46223 46225
+ 45878 1
= 46227 46070
+ 45918 1
+ 45389 8
= 46229 46230
all 46231
spec 23 45875 4245
spec 46232 35771 46233
spec 46228 46202 46234
subst 46206 46208 46020 46226 46235
* 40913 1206
+ 45876 46237
+ 45878 46007
= 46239 46227
= 46007 1
* 45766 1206
* 45768 1204
= 46243 1
+ 46168 46112
* 35834 1204
* 11859 1204
+ 46246 46247
= 46248 1
+ 46015 46112
+ 46031 46247
= 46251 46042
refl 46250
law 46253
subst 46252 46112 46017 46113 46254
+ 1 46247
= 46248 46256
refl 46245
law 46258
subst 46257 46168 46015 46169 46259
subst 46249 46250 46202 46255 46260
* 45768 1
+ 45665 42049
= 46262 46263
* 132 894
+ 46265 5
* 46266 1
* 46265 1
+ 46268 59
= 46267 46269
all 46270
spec 80 35775 4245
spec 46271 41383 46272
spec 46264 1206 46273
subst 46244 46245 46202 46261 46274
= 46007 44254
refl 46237
law 46277
subst 46276 40913 45766 45863 46278
subst 46241 46242 46202 46275 46279
refl 46238
law 46281
subst 46240 46237 46202 46280 46282
+ 1 46007
= 46008 46284
+ 45024 46237
refl 46286
law 46287
subst 46285 45024 45876 45980 46288
subst 46014 46238 46203 46283 46289
subst 46014 46203 46020 46236 46290
subst 46014 46020 46023 46201 46291
subst 46013 45359 260 45360 46292
subst 46010 45351 267 45352 46293
subst 46006 40913 1 45345 46294
subst 46004 45024 5 45335 46295
subst 46001 44212 132 46002 46296
mp 45012 45997 46297
intro 46298
intro 46299
mp 44406 4245 4245
intro 46301
intro 46302
mp 44408 4245 46303
intro 46304
dne 46305
mp 44406 46300 46306
intro 46307
mp 44405 4245 4245
intro 46309
intro 46310
mp 44408 4245 46311
intro 46312
dne 46313
mp 44405 46308 46314
intro 46315
mp 44409 4245 4245
intro 46317
intro 46318
mp 44411 4245 46319
intro 46320
dne 46321
mp 44409 46316 46322
intro 46323
mp 44404 4245 4245
intro 46325
intro 46326
mp 44411 4245 46327
intro 46328
dne 46329
mp 44404 46324 46330
intro 46331
mp 44412 46332 4245
mp 45015 4245 46333
intro 46334
gen 46335
mp 44414 4245 46336
intro 46337
dne 46338
mp 45005 4245 46339
intro 46340
gen 46341
mp 44417 44996 46342
intro 46343
dne 46344
intro 46345
mp 44097 4245 4245
intro 46347
intro 46348
mp 44099 4245 46349
intro 46350
dne 46351
mp 44097 46346 46352
intro 46353
mp 44096 4245 4245
intro 46355
intro 46356
mp 44099 4245 46357
intro 46358
dne 46359
mp 44096 46354 46360
intro 46361
mp 44100 4245 4245
intro 46363
intro 46364
mp 44102 4245 46365
intro 46366
dne 46367
mp 44100 46362 46368
intro 46369
mp 44095 4245 4245
intro 46371
intro 46372
mp 44102 4245 46373
intro 46374
dne 46375
mp 44095 46370 46376
intro 46377
mp 44103 46378 4245
mp 44339 4245 46379
intro 46380
gen 46381
mp 44105 4245 46382
intro 46383
dne 46384
mp 44330 4245 46385
intro 46386
gen 46387
mp 44108 44322 46388
intro 46389
dne 46390
intro 46391
intro 46392
gen 46393
gen 46394
gen 46395
gen 46396
intro 46397
gen 46398
mp 43751 44071 46399
intro 46400
gen 46401
gen 46402
gen 46403
gen 46404
gen 46405
mp 2182 43626 46406
intro 46407
imp 1199 2022
all 46409
all 46410
imp 2025 46411
all 46412
imp 1417 2002
all 46414
all 46415
ind 2025
* 117 491
+ 46418 51
= 1999 46419
imp 259 933
all 46421
all 46422
all 46423
= 1478 224
imp 46425 89
all 46426
imp 46427 89
+ 229 267
= 132 46429
imp 46430 89
all 46431
imp 46432 89
imp 46433 89
imp 46428 46434
imp 46435 89
imp 46436 1394
imp 46437 89
imp 46438 89
imp 46424 46439
imp 46440 89
imp 46441 89
imp 253 46442
imp 46443 89
imp 46444 89
imp 237 46445
imp 46446 89
imp 46447 89
all 46448
imp 46449 89
imp 46450 89
all 46451
imp 46452 89
imp 46453 89
all 46454
imp 46455 89
imp 46456 89
all 46457
imp 46458 89
= 17 51
imp 46460 197
imp 46461 89
imp 46459 46462
imp 259 36977
all 46464
all 46465
all 46466
imp 46467 1397
imp 46468 89
imp 46469 89
imp 253 46470
imp 46471 89
imp 46472 89
imp 237 46473
imp 46474 89
imp 46475 89
all 46476
imp 46477 89
imp 46478 89
all 46479
imp 46480 89
imp 46481 89
all 46482
imp 46483 89
imp 46484 89
all 46485
imp 46486 89
imp 46487 1420
all 46488
+ 1205 1329
s 46490
+ 46491 1
= 46492 302
imp 46493 89
all 46494
imp 46495 89
+ 307 46490
= 267 46497
imp 46498 89
all 46499
imp 46500 89
imp 46501 89
imp 46496 46502
imp 46503 89
imp 46504 1239
imp 46505 89
imp 292 46506
imp 276 46507
imp 259 46508
all 46509
all 46510
all 46511
imp 46512 1397
imp 46513 89
imp 46514 89
imp 253 46515
imp 46516 89
imp 46517 89
imp 237 46518
imp 46519 89
imp 46520 89
all 46521
imp 46522 89
imp 46523 89
all 46524
imp 46525 89
imp 46526 89
all 46527
imp 46528 89
imp 46529 89
all 46530
imp 46531 89
imp 46532 1420
all 46533
all 46534
spec 1424 117 4245
spec 46535 17 46536
spec 46489 5 46537
spec 46463 1 46538
mp 1417 46539 4245
mp 1418 4245 4245
intro 46541
intro 46542
mp 1419 46540 46543
intro 46544
dne 46545
subst 1119 5 51 46546 26318
= 33927 2021
mp 196 4245 4245
intro 46549
intro 46550
mp 1419 46540 46551
intro 46552
dne 46553
subst 26207 1 0 46554 26216
= 33927 1
* 0 0
* 17 46557
+ 46558 51
* 117 46557
+ 46560 51
= 1 46561
= 46561 1
+ 0 51
spec 3 51 4245
= 46561 2018
= 46560 1
mul0 17
law 46568
= 46560 391
mul0 0
law 46571
refl 46558
law 46573
subst 46570 46557 0 46572 46574
subst 46567 38522 0 46569 46575
refl 46559
law 46577
subst 46566 46558 0 46576 46578
subst 46563 46564 51 46565 46579
subst 46562 46559 51 46580 46578
subst 46556 51 46559 46581 33932
subst 46548 0 1 46555 46582
subst 46420 51 5 46547 46583
intro 46584
gen 46585
gen 46586
mp 46416 46417 46587
* 132 491
+ 46589 51
= 41590 46590
= 1996 43315
= 1999 43346
subst 2890 117 1305 4245 18126
* 37289 37289
= 46595 43317
* 283 1999
+ 46597 51
= 491 46598
= 41590 43317
+ 21502 3519
* 46601 46601
+ 17 36076
* 46603 46603
* 260 46604
+ 46605 51
= 46602 46606
imp 46600 46607
imp 4107 46608
= 36312 44973
* 37036 37036
* 37038 37038
* 267 46612
+ 46613 51
= 46611 46614
imp 43322 46615
imp 46610 46616
all 46617
= 3726 1997
+ 316 70
* 46620 46620
* 37101 37101
* 17 46622
+ 46623 51
= 46621 46624
imp 2002 46625
imp 46619 46626
all 46627
all 46628
spec 2016 260 4245
spec 46629 283 46630
spec 46618 5 46631
spec 46609 1 46632
mp 2185 46633 4245
imp 37282 46600
spec 43324 5 4245
spec 46635 1 46636
mp 1302 46637 4245
mp 46599 46634 46638
subst 46596 1308 17 37231 46639
subst 46593 1305 117 46594 46640
intro 46641
mp 1309 46642 37384
intro 46643
mp 1306 46644 37392
intro 46645
mp 1312 46646 37400
intro 46647
mp 1302 46648 37408
intro 46649
mp 1315 46650 4245
mp 46592 4245 46651
intro 46652
gen 46653
mp 1317 4245 46654
intro 46655
dne 46656
mp 46591 4245 46657
intro 46658
gen 46659
mp 1320 37230 46660
intro 46661
dne 46662
intro 46663
gen 46664
gen 46665
intro 46666
gen 46667
mp 46413 46588 46668
intro 46669
gen 46670
gen 46671
mp 2029 46408 46672
intro 46673
+ 41485 153
* 46675 46675
= 46676 1
* 1996 491
* 500 5
* 46679 1
* 221 46680
+ 46678 46681
* 41590 1999
+ 46682 46683
* 41315 41590
* 1906 17
* 46686 5
* 221 46687
+ 46685 46688
+ 46689 46678
= 46690 1
* 17 491
+ 46692 46681
* 17 1996
* 46694 1999
+ 46693 46695
+ 46696 51
* 117 41590
+ 46698 46688
* 117 41315
* 46700 491
+ 46699 46701
+ 46702 51
= 46703 1
* 1 46694
* 1 46705
* 5 41856
* 1 46707
* 5 2511
+ 46708 46709
+ 46708 46710
+ 46706 46711
+ 51 46712
* 39827 39827
* 117 46714
+ 46715 51
= 1 46716
= 46716 1
+ 46712 51
* 5 46700
* 5 46720
* 17 41387
* 5 46722
* 17 41856
+ 46723 46724
+ 46723 46725
+ 46721 46726
+ 46727 51
= 46728 1
+ 51 46711
+ 46706 46730
+ 46721 238
+ 46721 1
+ 51 46733
= 46732 46734
* 132 42752
* 17 46736
* 17 46737
+ 46738 8
+ 46738 1
+ 5 46740
= 46739 46741
all 46742
spec 34 46706 4245
spec 46743 51 46744
spec 46735 46711 46745
+ 46711 51
+ 46706 46747
+ 46726 51
+ 46721 46749
= 46750 46733
= 46749 1
+ 51 46710
+ 46708 46753
+ 46723 238
+ 46723 1
+ 51 46756
= 46755 46757
* 117 41389
* 17 46759
+ 46760 8
+ 46760 1
+ 5 46762
= 46761 46763
all 46764
spec 34 46708 4245
spec 46765 51 46766
spec 46758 46710 46767
+ 46710 51
+ 46708 46769
+ 46725 51
+ 46723 46771
= 46772 46756
= 46771 1
+ 51 46709
+ 46708 46775
spec 46758 46709 46767
+ 46709 51
+ 46708 46778
+ 46724 51
+ 46723 46780
= 46781 46756
+ 46724 1
+ 1 46724
= 46783 46784
spec 15 46709 4245
spec 46785 51 46786
refl 46779
law 46788
subst 46782 46778 46775 46787 46789
+ 46725 1
+ 46723 46783
= 46791 46792
+ 46760 5
+ 46794 1
= 46795 46761
all 46796
spec 23 46708 4245
spec 46797 46709 46798
spec 46793 51 46799
subst 46774 46779 46776 46790 46800
subst 46774 46776 46753 46777 46801
refl 46770
law 46803
subst 46773 46769 46753 46802 46804
+ 46726 1
+ 46723 46791
= 46806 46807
spec 46797 46710 46798
spec 46808 51 46809
subst 46752 46770 46754 46805 46810
subst 46752 46754 46730 46768 46811
refl 46748
law 46813
subst 46751 46747 46730 46812 46814
+ 46727 1
+ 46721 46806
= 46816 46817
+ 46738 5
+ 46819 1
= 46820 46739
all 46821
spec 23 46706 4245
spec 46822 46711 46823
spec 46818 51 46824
subst 46729 46748 46731 46815 46825
subst 46729 46731 46713 46746 46826
= 46716 2018
= 46715 1
* 1 1996
* 1 46830
* 1 2003
+ 46832 491
+ 46832 46833
+ 46831 46834
* 17 46835
* 5 41315
* 5 46837
* 5 41485
+ 46839 41590
+ 46839 46840
+ 46838 46841
* 117 46842
= 46843 1
* 17 46831
* 17 46834
+ 46845 46846
* 117 46838
* 117 46841
+ 46848 46849
= 46850 1
+ 46706 46846
+ 46721 46849
= 46853 46733
= 46849 1
* 17 46832
* 17 46833
+ 46856 46857
* 117 46839
* 117 46840
+ 46859 46860
= 46861 1
+ 46708 46857
+ 46723 46860
= 46864 46756
= 46860 1
+ 46856 46692
+ 46859 46698
= 46868 1
+ 46708 46692
+ 46723 46698
= 46871 46756
= 46698 1
* 5 69
* 17 500
= 46875 70
= 391 2006
spec 66 17 4245
spec 46877 5 46878
refl 46874
law 46880
subst 46876 69 2511 46879 46881
* 2511 5
* 41856 1
* 17 391
= 46884 46885
* 153 1
* 117 59
= 46887 46888
all 46889
spec 86 5 4245
spec 46890 17 46891
spec 46886 5 46892
* 69 5
* 500 17
= 46895 32965
refl 46894
law 46897
subst 46896 69 2511 46879 46898
= 1 46895
* 500 1
* 117 70
= 46901 46902
spec 41443 5 41444
spec 46903 5 46904
subst 46900 46894 46692 46905 46898
subst 46873 46894 46883 46899 46906
subst 46873 46883 46874 46893 46907
subst 46873 46874 46709 46882 46908
refl 46870
law 46910
subst 46872 46692 46709 46909 46911
+ 1 46698
= 46868 46913
= 46859 1
* 17 2003
* 1 46916
* 117 41485
* 5 46918
= 46919 59
= 46918 1
* 2511 117
spec 46886 117 46892
* 69 117
* 500 132
= 46925 5193
refl 46924
law 46927
subst 46926 69 2511 46879 46928
= 1 46925
spec 46903 117 46904
subst 46930 46924 46916 46931 46928
subst 46921 46924 46922 46929 46932
subst 46921 46922 46707 46923 46933
refl 46917
law 46935
subst 46920 46916 46707 46934 46936
* 32965 2003
* 2003 1
* 5 391
= 46939 46940
spec 85 17 22142
spec 46941 2003 46942
* 70 2003
* 153 41485
* 1 41485
= 46945 46946
spec 46877 1 46878
refl 46944
law 46949
subst 46947 70 32965 46948 46950
= 1 46945
spec 41443 1 41444
spec 46889 2003 46953
subst 46952 46944 46856 46954 46950
subst 46915 46944 46938 46951 46955
subst 46915 46938 46917 46943 46956
subst 46915 46917 46708 46937 46957
refl 46867
law 46959
subst 46914 46856 46708 46958 46960
subst 46869 46870 46710 46912 46961
+ 46839 1
* 117 46963
+ 46859 391
= 46964 46965
= 22704 22709
all 46967
spec 74 17 4245
spec 46968 46832 46969
spec 46966 491 46970
subst 46866 46867 46710 46962 46971
refl 46863
law 46973
subst 46865 46857 46710 46972 46974
+ 1 46860
= 46861 46976
refl 46858
law 46978
subst 46977 46856 46708 46958 46979
subst 46862 46863 46711 46975 46980
spec 46966 46833 46970
subst 46855 46858 46711 46981 46982
refl 46852
law 46984
subst 46854 46846 46711 46983 46985
+ 1 46849
= 46850 46987
= 46848 1
* 17 46830
* 1 46990
* 117 46837
* 5 46992
= 46993 59
= 46992 1
* 32965 1996
spec 46941 1996 46942
* 70 1996
* 153 41315
* 1 41315
= 46999 47000
refl 46998
law 47002
subst 47001 70 32965 46948 47003
= 1 46999
spec 46889 1996 46953
subst 47005 46998 46990 47006 47003
subst 46995 46998 46996 47004 47007
subst 46995 46996 46705 46997 47008
refl 46991
law 47010
subst 46994 46990 46705 47009 47011
* 32965 46830
spec 46941 46830 46942
* 70 46830
* 153 46837
* 1 46837
= 47016 47017
refl 47015
law 47019
subst 47018 70 32965 46948 47020
= 1 47016
spec 46889 46830 46953
subst 47022 47015 46845 47023 47020
subst 46989 47015 47013 47021 47024
subst 46989 47013 46991 47014 47025
subst 46989 46991 46706 47012 47026
refl 46847
law 47028
subst 46988 46845 46706 47027 47029
subst 46851 46852 46712 46986 47030
+ 46838 1
* 117 47032
+ 46848 391
= 47033 47034
spec 46968 46831 46969
spec 47035 46834 47036
subst 46844 46847 46712 47031 47037
= 46715 391
= 46714 1
+ 2006 5
* 47041 47041
+ 21401 17
* 47043 47043
= 47044 1
+ 46831 46832
+ 47046 46833
+ 46838 46839
+ 47048 1
+ 46838 46963
= 47049 47050
* 17 42752
* 17 47052
+ 47053 5
+ 47054 1
+ 47053 8
= 47055 47056
all 47057
spec 23 46831 4245
spec 47058 46832 47059
spec 47051 46833 47060
* 2006 47041
* 5 47041
+ 47062 47063
* 21401 47043
* 17 47043
+ 47065 47066
= 47067 1
+ 47046 47063
+ 47048 47066
= 47070 47049
= 47066 1
* 5 2006
+ 47073 491
* 17 21401
+ 47075 41590
+ 1 41590
= 47076 47077
= 47075 1
* 64 117
* 2511 1
* 5 70
= 47081 47082
spec 85 5 22142
spec 47083 117 47084
* 59 117
* 69 132
= 47087 5193
= 70 32965
spec 66 5 4245
spec 47089 1 47090
refl 47086
law 47092
subst 47088 59 64 47091 47093
= 1 47087
spec 46890 1 46891
spec 84 117 47096
subst 47095 47086 47073 47097 47093
subst 47079 47086 47080 47094 47098
subst 47079 47080 46832 47085 47099
refl 47074
law 47101
subst 47078 47073 46832 47100 47102
+ 21401 1
* 17 47104
+ 47075 70
= 47105 47106
* 117 8
+ 153 391
= 47108 47109
all 47110
spec 74 5 4245
spec 47111 2006 47112
spec 47107 5 47113
subst 47072 47074 46833 47103 47114
refl 47069
law 47116
subst 47071 47063 46833 47115 47117
+ 1 47066
= 47067 47119
= 47065 1
* 2006 2006
* 2006 5
+ 47122 47123
* 21401 21401
* 21401 17
+ 47125 47126
= 47127 1
+ 46831 47123
+ 46838 47126
= 47130 47032
= 47126 1
* 1 153
* 5 151
= 47134 59
spec 41867 5 41868
refl 47133
law 47137
subst 47135 153 2003 47136 47138
* 21401 1
* 5 1775
= 47140 47141
spec 85 117 22142
spec 47142 5 47143
subst 47132 47133 46832 47139 47144
refl 47129
law 47146
subst 47131 47123 46832 47145 47147
+ 1 47126
= 47127 47149
= 47125 1
* 117 2006
* 1 47152
* 132 21401
* 5 47154
= 47155 59
= 47154 1
* 2006 117
spec 47142 117 47143
* 391 117
* 1442 132
= 47161 5193
spec 41867 1 41868
refl 47160
law 47164
subst 47162 391 2006 47163 47165
= 1 47161
spec 41366 1 41367
spec 41442 117 47168
subst 47167 47160 47152 47169 47165
subst 47157 47160 47158 47166 47170
subst 47157 47158 46830 47159 47171
refl 47153
law 47173
subst 47156 47152 46830 47172 47174
spec 47142 2006 47143
subst 47151 47153 46831 47175 47176
refl 47124
law 47178
subst 47150 47122 46831 47177 47179
subst 47128 47129 47046 47148 47180
* 21401 47104
+ 47125 47140
= 47182 47183
* 1441 8
* 1441 5
* 1441 1
+ 47186 47187
= 47185 47188
all 47189
spec 74 2006 4245
spec 47190 2006 47191
spec 47184 5 47192
subst 47121 47124 47046 47181 47193
refl 47064
law 47195
subst 47120 47062 47046 47194 47196
subst 47068 47069 47047 47118 47197
* 47043 1
+ 47140 70
= 47199 47200
+ 1441 5
* 47202 1
+ 47187 59
= 47203 47204
all 47205
spec 80 2006 4245
spec 47206 5 47207
spec 47201 47041 47208
subst 47045 47064 47047 47198 47209
subst 47045 47047 46835 47061 47210
* 47041 2007
* 47043 39827
= 47213 47199
spec 22229 2006 22230
refl 47212
law 47216
subst 47214 2007 47041 47215 47217
* 1 39827
= 46714 47219
refl 2008
law 47221
subst 47220 2007 47041 47215 47222
subst 47040 47212 47042 47218 47223
subst 47040 47042 46835 47211 47224
refl 2009
law 47226
subst 47039 2008 46835 47225 47227
subst 46829 46836 46712 47038 47228
refl 2010
law 47230
subst 46828 2009 46712 47229 47231
subst 46718 46719 46713 46827 47232
subst 46717 2010 46713 47233 47231
= 46703 2018
= 46702 1
+ 46711 46706
+ 46726 46721
= 47238 1
+ 46706 46710
+ 46708 47240
+ 46723 46733
+ 46721 46756
= 47242 47243
spec 46765 46706 46766
spec 47244 46710 47245
+ 46710 46706
+ 46708 47247
+ 46725 46721
+ 46723 47249
= 47250 46756
= 47249 1
+ 46706 46709
+ 46708 47253
spec 47244 46709 47245
+ 46709 46706
+ 46708 47256
+ 46724 46721
+ 46723 47258
= 47259 46756
spec 46785 46706 46786
refl 47257
law 47262
subst 47260 47256 47253 47261 47263
spec 46793 46706 46799
subst 47252 47257 47254 47264 47265
subst 47252 47254 47240 47255 47266
refl 47248
law 47268
subst 47251 47247 47240 47267 47269
spec 46808 46706 46809
subst 47239 47248 47241 47270 47271
subst 47239 47241 46712 47246 47272
+ 46711 46695
+ 46726 46701
= 47275 46806
= 46701 1
* 1996 1999
* 17 47278
* 41315 491
* 117 47280
= 47281 391
= 47280 1
* 1 2006
* 117 47284
* 5 21401
* 132 47286
= 47287 1
* 391 2006
* 1442 21401
* 1 21401
= 47290 47291
refl 47289
law 47293
subst 47292 391 2006 47163 47294
= 1 47290
spec 41442 2006 47168
subst 47296 47289 47285 47297 47294
subst 47288 47289 47122 47295 47298
subst 47288 47122 47153 47176 47299
subst 47288 47153 46831 47175 47300
* 117 2020
* 132 46589
= 47303 1775
= 46589 1
* 1 391
* 5 1442
= 47307 59
refl 47306
law 47309
subst 47308 391 2006 47163 47310
* 2006 1
spec 47142 1 47143
* 391 1
* 1442 5
= 47315 64
refl 47314
law 47317
subst 47316 391 2006 47163 47318
= 1 47315
spec 41442 1 47168
subst 47320 47314 2020 47321 47318
subst 47305 47314 47312 47319 47322
subst 47305 47312 47306 47313 47323
subst 47305 47306 47284 47311 47324
refl 47302
law 47326
subst 47304 2020 47284 47325 47327
* 41315 1
* 132 1775
= 47329 47330
spec 41366 117 41367
spec 47331 1999 47332
subst 47283 47302 47285 47328 47333
subst 47283 47285 46831 47301 47334
refl 47279
law 47336
subst 47282 47278 46831 47335 47337
* 46700 1
* 117 47329
= 47339 47340
spec 41443 1996 41444
spec 47341 1999 47342
subst 47277 47279 46845 47338 47343
subst 47277 46845 46706 47027 47344
refl 47274
law 47346
subst 47276 46695 46706 47345 47347
+ 1 46701
= 46702 47349
= 46699 1
+ 46708 46708
+ 46709 47352
+ 46723 46723
+ 46724 47354
= 47355 1
+ 46709 46708
+ 46708 47357
+ 46724 46723
+ 46723 47359
= 47360 46756
spec 46785 46708 46786
refl 47358
law 47363
subst 47361 47357 46710 47362 47364
+ 46724 46756
= 47366 46792
+ 42168 8
+ 42168 1
+ 5 47369
= 47368 47370
all 47371
spec 34 46709 4245
spec 47372 46708 47373
spec 47367 46708 47374
subst 47356 47358 46711 47365 47375
+ 46709 46681
+ 46724 46688
= 47378 46783
= 46688 1
* 4896 46708
* 4896 46723
= 47382 1
* 51 46708
+ 47384 47384
* 51 46723
+ 47386 47386
= 47387 1
+ 46708 47384
+ 46723 47386
= 47390 46756
spec 56 46708 4245
refl 47389
law 47393
subst 47391 47384 46708 47392 47394
+ 1 47386
= 47387 47396
refl 47385
law 47398
subst 47397 47384 46708 47392 47399
subst 47388 47389 47352 47395 47400
spec 4940 46708 4947
subst 47383 47385 47352 47401 47402
* 4896 46680
* 4896 46687
= 47405 4938
= 46687 1
* 46707 1
* 46722 5
= 47409 1
* 1 41856
* 5 47411
* 5 41387
* 17 47413
= 47414 1
* 64 41856
spec 47083 41856 47084
* 59 41856
* 69 41387
* 1 41387
= 47419 47420
refl 47418
law 47422
subst 47421 59 64 47091 47423
= 1 47419
spec 84 41856 47096
subst 47425 47418 47412 47426 47423
subst 47415 47418 47416 47424 47427
subst 47415 47416 46708 47417 47428
* 5 46884
* 41387 5
* 17 47431
= 47432 70
= 47431 1
* 17 2006
* 117 21401
= 47436 1
* 32965 117
spec 46941 117 46942
* 70 117
* 153 132
= 47441 5193
refl 47440
law 47443
subst 47442 70 32965 46948 47444
= 1 47441
spec 46889 117 46953
subst 47446 47440 47435 47447 47444
subst 47437 47440 47438 47445 47448
subst 47437 47438 47411 47439 47449
* 117 1442
= 47451 391
refl 46885
law 47453
subst 47452 391 2006 47163 47454
spec 41860 1 41861
subst 47434 46885 47435 47455 47456
subst 47434 47435 47411 47450 47457
refl 47430
law 47459
subst 47433 46884 47411 47458 47460
* 46722 1
* 17 41858
= 47462 47463
spec 46890 41856 46891
spec 47464 1 47465
subst 47410 47430 47412 47461 47466
subst 47410 47412 46708 47429 47467
= 46687 64
= 46686 1
* 41856 5
* 41387 17
= 47472 1
* 17 153
* 117 151
= 47475 391
refl 47474
law 47477
subst 47476 153 2003 47136 47478
spec 41860 5 41861
subst 47473 47474 46916 47479 47480
subst 47473 46916 46707 46934 47481
= 46686 32965
refl 46679
law 47484
subst 47483 500 41856 41869 47485
subst 47470 47471 46707 47482 47486
refl 46680
law 47488
subst 47469 46679 46707 47487 47489
subst 47407 47408 46708 47468 47490
refl 47404
law 47492
subst 47406 46680 46708 47491 47493
* 1 46687
= 46688 47495
refl 46681
law 47497
subst 47496 221 4896 5057 47498
subst 47380 47404 47381 47494 47499
subst 47380 47381 47352 47403 47500
refl 47377
law 47502
subst 47379 46681 47352 47501 47503
+ 1 46688
= 46699 47505
refl 46693
law 47507
subst 47506 46692 46709 46909 47508
subst 47351 47377 47353 47504 47509
subst 47351 47353 46711 47376 47510
refl 46696
law 47512
subst 47350 46693 46711 47511 47513
subst 47236 47274 47237 47348 47514
subst 47236 47237 46712 47273 47515
refl 46697
law 47517
subst 47235 46696 46712 47516 47518
subst 46704 46719 46713 46827 47519
subst 46704 46713 2010 47234 47520
* 1 41590
+ 47522 46688
+ 47523 46678
* 391 491
+ 46699 47525
+ 47526 51
= 47524 47527
subst 41593 1996 1997 4245 41646
* 4865 1
+ 47530 46688
+ 47531 46678
+ 391 46688
* 117 4865
* 47534 491
+ 47533 47535
+ 47536 51
= 47532 47537
= 1 41590
refl 491
law 47540
subst 47539 491 2001 4245 47541
* 4865 46419
+ 47543 46688
+ 47544 46678
= 47545 1
* 1 32965
* 1 47522
+ 46708 17
+ 46708 47549
+ 47548 47550
+ 47548 47551
+ 47547 47552
+ 51 47553
* 17 2001
+ 47555 46681
* 17 1997
* 47557 1999
+ 47556 47558
+ 47559 51
* 117 46419
+ 47561 46688
+ 47562 47535
+ 47563 51
= 1 47564
= 47564 1
+ 47553 51
* 5 2003
* 5 1996
* 5 47569
+ 46723 117
+ 46723 47571
+ 47570 47572
+ 47570 47573
+ 47568 47574
+ 47575 51
= 47576 1
+ 51 47552
+ 47547 47578
+ 47568 238
+ 47568 1
+ 51 47581
= 47580 47582
* 17 41485
+ 47584 8
+ 47584 1
+ 5 47586
= 47585 47587
all 47588
spec 34 47547 4245
spec 47589 51 47590
spec 47583 47552 47591
+ 47552 51
+ 47547 47593
+ 47574 51
+ 47568 47595
= 47596 47581
= 47595 1
+ 51 47551
+ 47548 47599
+ 47570 238
+ 47570 1
+ 51 47602
= 47601 47603
* 17 41315
* 17 47605
+ 47606 8
+ 47606 1
+ 5 47608
= 47607 47609
all 47610
spec 34 47548 4245
spec 47611 51 47612
spec 47604 47551 47613
+ 47551 51
+ 47548 47615
+ 47573 51
+ 47570 47617
= 47618 47602
= 47617 1
+ 51 47550
+ 47548 47621
spec 47604 47550 47613
+ 47550 51
+ 47548 47624
+ 47572 51
+ 47570 47626
= 47627 47602
= 47626 1
+ 51 47549
+ 46708 47630
spec 46758 47549 46767
+ 47549 51
+ 46708 47633
+ 47571 51
+ 46723 47635
= 47636 46756
= 47635 1
+ 46708 22207
spec 46758 17 46767
+ 46708 1997
+ 46723 4865
= 47642 46756
= 118 8953
spec 15 17 4245
spec 47644 51 47645
refl 47641
law 47647
subst 47643 1997 22207 47646 47648
+ 47571 1
+ 46723 118
= 47650 47651
spec 46797 17 46798
spec 47652 51 47653
subst 47638 47641 47639 47649 47654
subst 47638 47639 47630 47640 47655
refl 47634
law 47657
subst 47637 47633 47630 47656 47658
+ 47572 1
+ 46723 47650
= 47660 47661
spec 46797 47549 46798
spec 47662 51 47663
subst 47629 47634 47631 47659 47664
subst 47629 47631 47621 47632 47665
refl 47625
law 47667
subst 47628 47624 47621 47666 47668
+ 47573 1
+ 47570 47660
= 47670 47671
+ 47606 5
+ 47673 1
= 47674 47607
all 47675
spec 23 47548 4245
spec 47676 47550 47677
spec 47672 51 47678
subst 47620 47625 47622 47669 47679
subst 47620 47622 47599 47623 47680
refl 47616
law 47682
subst 47619 47615 47599 47681 47683
+ 47574 1
+ 47570 47670
= 47685 47686
spec 47676 47551 47677
spec 47687 51 47688
subst 47598 47616 47600 47684 47689
subst 47598 47600 47578 47614 47690
refl 47594
law 47692
subst 47597 47593 47578 47691 47693
+ 47575 1
+ 47568 47685
= 47695 47696
+ 47584 5
+ 47698 1
= 47699 47585
all 47700
spec 23 47547 4245
spec 47701 47552 47702
spec 47697 51 47703
subst 47577 47594 47579 47694 47704
subst 47577 47579 47554 47592 47705
= 47564 2018
= 47563 1
+ 47547 47548
+ 47551 47709
+ 47568 47570
+ 47573 47711
= 47712 1
+ 47547 47551
+ 47548 47714
+ 47570 47581
+ 47568 47602
= 47716 47717
spec 47611 47547 47612
spec 47718 47551 47719
+ 47550 47709
+ 47548 47721
+ 47572 47711
+ 47570 47723
= 47724 47602
= 47723 1
+ 47548 47549
+ 47547 47727
+ 46708 47728
+ 47570 47571
+ 47568 47730
+ 46723 47731
= 47732 1
+ 46708 47727
+ 47547 47734
+ 46723 47730
+ 47568 47736
= 47737 47581
+ 46723 47602
+ 47570 46756
= 47739 47740
spec 46765 47548 46766
spec 47741 47549 47742
refl 47735
law 47744
subst 47738 47734 47551 47743 47745
+ 46723 47581
+ 47568 46756
= 47747 47748
spec 46765 47547 46766
spec 47749 47727 47750
subst 47733 47735 47714 47746 47751
+ 47549 47709
+ 46708 47753
+ 47571 47711
+ 46723 47755
= 47756 46756
= 47755 1
+ 47548 17
+ 47547 47759
+ 46708 47760
+ 47570 117
+ 47568 47762
+ 46723 47763
= 47764 1
+ 46708 47759
+ 47547 47766
+ 46723 47762
+ 47568 47768
= 47769 47581
spec 47741 17 47742
refl 47767
law 47772
subst 47770 47766 47727 47771 47773
spec 47749 47759 47750
subst 47765 47767 47728 47774 47775
+ 17 47709
+ 46708 47777
+ 117 47711
+ 46723 47779
= 47780 46756
= 47779 1
+ 17 47548
+ 47547 47783
+ 117 47570
+ 47568 47785
= 47786 47581
spec 47644 47548 47645
refl 47784
law 47789
subst 47787 47783 47759 47788 47790
+ 117 47581
+ 47568 118
= 47792 47793
+ 5 133
= 9199 47795
all 47796
spec 34 17 4245
spec 47797 47547 47798
spec 47794 47548 47799
subst 47782 47784 47760 47791 47800
refl 47778
law 47802
subst 47781 47777 47760 47801 47803
spec 47652 47709 47653
subst 47758 47778 47761 47804 47805
subst 47758 47761 47728 47776 47806
refl 47754
law 47808
subst 47757 47753 47728 47807 47809
spec 47662 47709 47663
subst 47726 47754 47729 47810 47811
subst 47726 47729 47714 47752 47812
refl 47722
law 47814
subst 47725 47721 47714 47813 47815
spec 47672 47709 47678
subst 47713 47722 47715 47816 47817
subst 47713 47715 47553 47720 47818
+ 47551 47558
+ 47573 47535
= 47821 47670
= 47535 1
+ 17 41590
* 47824 1999
+ 117 1996
* 47826 491
= 47827 1
+ 2000 46683
+ 46418 46678
= 47830 1
+ 47547 46683
+ 47568 46678
= 47833 47581
= 46678 1
* 17 47547
* 117 47568
= 47837 1
* 17 32965
* 1 47839
* 117 2003
* 5 47841
= 47842 59
= 47841 1
* 32965 17
spec 46941 17 46942
* 70 17
* 153 117
= 47848 2006
refl 47847
law 47850
subst 47849 70 32965 46948 47851
= 1 47848
spec 46889 17 46953
subst 47853 47847 47839 47854 47851
subst 47844 47847 47845 47852 47855
subst 47844 47845 47522 47846 47856
refl 47840
law 47858
subst 47843 47839 47522 47857 47859
* 32965 32965
spec 46941 32965 46942
* 70 32965
* 153 2003
= 47864 46832
refl 47863
law 47866
subst 47865 70 32965 46948 47867
= 1 47864
spec 46889 32965 46953
subst 47869 47863 47836 47870 47867
subst 47838 47863 47861 47868 47871
subst 47838 47861 47840 47862 47872
subst 47838 47840 47548 47860 47873
* 17 2000
* 117 46418
= 47876 391
= 46418 1
* 1 70
* 5 153
= 47880 59
refl 47879
law 47882
subst 47881 70 32965 46948 47883
* 32965 1
spec 46941 1 46942
* 70 1
* 153 5
= 47888 64
refl 47887
law 47890
subst 47889 70 32965 46948 47891
= 1 47888
spec 46889 1 46953
subst 47893 47887 2000 47894 47891
subst 47878 47887 47885 47892 47895
subst 47878 47885 47879 47886 47896
subst 47878 47879 47547 47884 47897
refl 47875
law 47899
subst 47877 2000 47547 47898 47900
* 1996 1
* 117 391
= 47902 47903
spec 41443 17 41444
spec 47904 1999 47905
subst 47835 47875 47836 47901 47906
subst 47835 47836 47548 47874 47907
refl 47832
law 47909
subst 47834 46683 47548 47908 47910
+ 1 46678
= 47830 47912
refl 47829
law 47914
subst 47913 2000 47547 47898 47915
subst 47831 47832 47709 47911 47916
* 47826 1
+ 391 47902
= 47918 47919
* 9197 1
+ 1775 59
= 47921 47922
all 47923
spec 80 17 4245
spec 47924 41590 47925
spec 47920 1999 47926
subst 47828 47829 47709 47917 47927
* 1 491
= 47535 47929
= 47534 1
* 17 22207
* 117 4619
= 47933 1
* 17 51
+ 47935 41590
* 117 51
+ 47937 1996
+ 1 1996
= 47938 47939
spec 53 17 4245
refl 47936
law 47942
subst 47940 47935 17 47941 47943
* 117 238
+ 47937 391
= 47945 47946
spec 46968 51 46969
spec 47947 17 47948
subst 47934 47936 47824 47944 47949
= 47534 391
refl 47557
law 47952
subst 47951 1997 22207 47646 47953
subst 47931 47932 47824 47950 47954
refl 47558
law 47956
subst 47930 47557 47824 47955 47957
subst 47823 47825 47709 47928 47958
refl 47820
law 47960
subst 47822 47558 47709 47959 47961
+ 1 47535
= 47563 47963
= 47562 1
+ 47759 47352
+ 47762 47354
= 47967 1
+ 17 47352
+ 47548 47969
+ 117 47354
+ 47570 47971
= 47972 47602
= 47971 1
+ 17 46708
+ 46708 47975
+ 117 46723
+ 46723 47977
= 47978 46756
spec 47644 46708 47645
refl 47976
law 47981
subst 47979 47975 47549 47980 47982
+ 117 46756
= 47984 47651
spec 47797 46708 47798
spec 47985 46708 47986
subst 47974 47976 47550 47983 47987
refl 47970
law 47989
subst 47973 47969 47550 47988 47990
+ 47762 1
+ 47570 118
= 47992 47993
spec 47676 17 47677
spec 47994 47352 47995
subst 47968 47970 47551 47991 47996
+ 47759 46681
+ 47762 46688
= 47999 47992
refl 47998
law 48001
subst 48000 46681 47352 47501 48002
= 47562 47505
= 47561 1
+ 51 47547
* 17 48006
+ 51 47568
* 117 48008
= 48009 1
+ 47935 47836
+ 47937 47837
= 48012 1
+ 17 47836
+ 117 47837
= 48015 118
refl 48014
law 48017
subst 48016 47836 47548 47874 48018
+ 1 47837
= 48012 48020
refl 48011
law 48022
subst 48021 47935 17 47941 48023
subst 48013 48014 47783 48019 48024
spec 47947 47547 47948
subst 48010 48011 47783 48025 48026
subst 48010 47783 47759 47788 48027
= 47561 391
= 46419 1
+ 47547 51
+ 1 47568
= 47581 48032
spec 15 47547 4245
spec 48033 51 48034
= 46419 2018
refl 2001
law 48037
subst 48036 2000 47547 47898 48038
subst 48030 48031 48006 48035 48039
refl 47555
law 48041
subst 48029 2001 48006 48040 48042
subst 48005 48007 47759 48028 48043
refl 47556
law 48045
subst 48004 47555 47759 48044 48046
subst 47965 47998 47966 48003 48047
subst 47965 47966 47551 47997 48048
refl 47559
law 48050
subst 47964 47556 47551 48049 48051
subst 47708 47820 47710 47962 48052
subst 47708 47710 47553 47819 48053
refl 47560
law 48055
subst 47707 47559 47553 48054 48056
subst 47566 47567 47554 47706 48057
subst 47565 47560 47554 48058 48056
+ 51 47714
+ 48060 47548
+ 47568 47573
+ 51 48062
+ 48063 47570
= 48064 1
+ 47714 47548
+ 51 48066
+ 48062 47570
+ 51 48068
= 48069 238
= 48068 1
+ 47551 47548
+ 47547 48072
+ 47573 47570
+ 47568 48074
= 48075 47581
= 48074 1
+ 47550 47548
+ 47548 48078
+ 47572 47570
+ 47570 48080
= 48081 47602
= 48080 1
+ 47549 47548
+ 46708 48084
+ 47571 47570
+ 46723 48086
= 48087 46756
= 48086 1
+ 46708 47783
+ 46723 47785
= 48091 46756
refl 48090
law 48093
subst 48092 47783 47759 47788 48094
spec 47652 47548 47653
subst 48089 48090 47766 48095 48096
subst 48089 47766 47727 47771 48097
refl 48085
law 48099
subst 48088 48084 47727 48098 48100
spec 47662 47548 47663
subst 48083 48085 47734 48101 48102
subst 48083 47734 47551 47743 48103
refl 48079
law 48105
subst 48082 48078 47551 48104 48106
spec 47672 47548 47678
subst 48077 48079 47552 48107 48108
refl 48073
law 48110
subst 48076 48072 47552 48109 48111
+ 48062 1
+ 47568 47670
= 48113 48114
spec 47701 47551 47702
spec 48115 47548 48116
subst 48071 48073 47553 48112 48117
refl 48067
law 48119
subst 48070 48066 47553 48118 48120
+ 48063 1
+ 51 48113
= 48122 48123
spec 4993 47714 4994
spec 48124 47548 48125
subst 48065 48067 47554 48121 48126
+ 48060 46683
+ 48063 46678
= 48129 48122
refl 48128
law 48131
subst 48130 46683 47548 47908 48132
= 47545 47912
* 1997 2001
+ 48135 46681
= 47544 1
+ 51 47760
+ 48138 47352
+ 51 47763
+ 48140 47354
= 48141 1
+ 47760 47352
+ 51 48143
+ 47763 47354
+ 51 48145
= 48146 238
= 48145 1
+ 47547 47966
+ 47568 47967
= 48150 47581
refl 48149
law 48152
subst 48151 47966 47551 47997 48153
+ 47763 1
+ 47568 47992
= 48155 48156
spec 47701 47759 47702
spec 48157 47352 48158
subst 48148 48149 47714 48154 48159
refl 48144
law 48161
subst 48147 48143 47714 48160 48162
+ 48140 1
+ 51 48155
= 48164 48165
spec 4993 47760 4994
spec 48166 47352 48167
subst 48142 48144 48060 48163 48168
+ 48138 46681
+ 48140 46688
= 48171 48164
refl 48170
law 48173
subst 48172 46681 47352 47501 48174
= 47544 47505
= 47543 1
* 22207 48006
* 4619 48008
= 48179 1
+ 48006 47759
+ 48008 1
= 48182 47582
spec 4993 47547 4994
spec 48183 47759 48184
* 51 48006
+ 48186 48007
* 51 48008
+ 48188 48009
= 48189 1
+ 48006 48007
+ 48008 48009
= 48192 48182
refl 48191
law 48194
subst 48193 48007 47759 48028 48195
+ 1 48009
= 48189 48197
= 48188 1
* 51 47547
+ 33927 48200
* 51 47568
+ 33927 48202
= 48203 1
+ 51 48200
+ 51 48202
= 48206 238
spec 56 47547 4245
refl 48205
law 48209
subst 48207 48200 47547 48208 48210
+ 1 48202
= 48203 48212
refl 48201
law 48214
subst 48213 33927 51 33932 48215
subst 48204 48205 48006 48211 48216
spec 36409 47547 36415
subst 48199 48201 48006 48217 48218
refl 48187
law 48220
subst 48198 48186 48006 48219 48221
subst 48190 48191 48181 48196 48222
* 4619 1
+ 55 391
= 48224 48225
spec 4945 17 4946
spec 48226 48006 48227
subst 48180 48187 48181 48223 48228
subst 48180 48181 48138 48185 48229
* 22207 2001
* 4619 46419
= 48232 48224
refl 48231
law 48234
subst 48233 2001 48006 48040 48235
* 1 46419
= 47543 48237
refl 48135
law 48239
subst 48238 1997 22207 47646 48240
subst 48177 48231 48178 48236 48241
subst 48177 48178 48138 48230 48242
refl 48136
law 48244
subst 48176 48135 48138 48243 48245
subst 48137 48170 48139 48175 48246
subst 48137 48139 48060 48169 48247
+ 48136 46683
refl 48249
law 48250
subst 48134 48136 48060 48248 48251
subst 47546 48128 48061 48133 48252
subst 47546 48061 47554 48127 48253
subst 47546 47554 47560 48059 48254
subst 47538 2001 491 47542 48255
subst 47528 1997 1996 47529 48256
subst 46691 46697 2010 47521 48257
+ 46708 47570
+ 46708 48259
+ 47548 48260
= 1 46690
+ 48260 47548
+ 46723 47606
+ 46723 48264
+ 48265 47570
= 48266 1
+ 47548 48259
+ 46708 48268
spec 47741 48259 47742
+ 48259 47548
+ 46708 48271
+ 48264 47570
+ 46723 48273
= 48274 46756
= 48273 1
+ 47548 47570
+ 46708 48277
spec 47741 47570 47742
+ 47570 47548
+ 46708 48280
+ 47606 47570
+ 46723 48282
= 48283 46756
+ 1 47606
= 47608 48285
spec 15 47570 4245
spec 48286 47548 48287
refl 48281
law 48289
subst 48284 48280 48277 48288 48290
+ 48264 1
+ 46723 47608
= 48292 48293
spec 46797 47570 46798
spec 48294 47548 48295
subst 48276 48281 48278 48291 48296
subst 48276 48278 48268 48279 48297
refl 48272
law 48299
subst 48275 48271 48268 48298 48300
+ 48265 1
+ 46723 48292
= 48302 48303
spec 46797 48259 46798
spec 48304 47548 48305
subst 48267 48272 48269 48301 48306
subst 48267 48269 48261 48270 48307
+ 48260 46683
+ 48265 46678
= 48310 48302
refl 48309
law 48312
subst 48311 46683 47548 47908 48313
= 46690 47912
= 46689 1
+ 47570 47352
+ 47606 47354
= 48318 1
+ 47570 46708
+ 46708 48320
+ 47606 46723
+ 46723 48322
= 48323 46756
spec 48286 46708 48287
refl 48321
law 48326
subst 48324 48320 48259 48325 48327
+ 47606 46756
= 48329 48293
* 117 42752
* 117 48331
+ 48332 8
+ 48332 1
+ 5 48334
= 48333 48335
all 48336
spec 34 47570 4245
spec 48337 46708 48338
spec 48330 46708 48339
subst 48319 48321 48260 48328 48340
+ 47570 46681
+ 47606 46688
= 48343 47608
refl 48342
law 48345
subst 48344 46681 47352 47501 48346
= 46689 47505
= 46685 1
* 132 47584
= 48350 1
* 132 41485
* 17 48352
= 48353 70
= 48352 1
* 2003 117
* 41485 1
* 17 1775
= 48357 48358
spec 46890 117 46891
spec 48359 117 48360
* 151 132
= 48362 5193
refl 47848
law 48364
subst 48363 153 2003 47136 48365
= 1 48362
* 151 1
* 132 70
= 48368 48369
spec 41366 5 41367
spec 48370 117 48371
subst 48367 47848 47841 48372 48365
subst 48355 47848 48356 48366 48373
subst 48355 48356 47569 48361 48374
refl 47842
law 48376
subst 48354 47841 47569 48375 48377
* 2003 2003
spec 48359 2003 48360
* 151 41485
= 48381 46946
refl 47864
law 48383
subst 48382 153 2003 47136 48384
= 1 48381
spec 48370 2003 48371
subst 48386 47864 47837 48387 48384
subst 48351 47864 48379 48385 48388
subst 48351 48379 47842 48380 48389
subst 48351 47842 47570 48378 48390
* 132 41590
* 132 48392
= 48393 1775
= 48392 1
* 17 151
= 48396 70
refl 47880
law 48398
subst 48397 153 2003 47136 48399
* 2003 5
spec 48359 5 48360
* 151 17
= 48403 32965
refl 47888
law 48405
subst 48404 153 2003 47136 48406
= 1 48403
spec 48370 5 48371
subst 48408 47888 46418 48409 48406
subst 48395 47888 48401 48407 48410
subst 48395 48401 47880 48402 48411
subst 48395 47880 47568 48400 48412
refl 47876
law 48414
subst 48394 46418 47568 48413 48415
spec 47331 491 47332
subst 48349 47876 47837 48416 48417
subst 48349 47837 47570 48391 48418
refl 46682
law 48420
subst 48348 46678 47570 48419 48421
subst 48316 48342 48317 48347 48422
subst 48316 48317 48260 48341 48423
refl 46684
law 48425
subst 48315 46682 48260 48424 48426
subst 46691 48309 48263 48314 48427
subst 46691 48263 48261 48308 48428
subst 48262 46684 48261 48429 48426
+ 32965 2003
* 48431 48431
+ 2003 41485
* 48433 48433
= 48434 1
+ 47548 46708
+ 48436 48259
+ 47570 46723
+ 48438 1
= 48439 47740
spec 47676 46708 47677
spec 48440 48259 48441
* 32965 48431
* 2003 48431
+ 48443 48444
* 2003 48433
* 41485 48433
+ 48446 48447
= 48448 1
+ 48436 48444
+ 48438 48447
= 48451 48439
= 48447 1
* 2003 32965
+ 48454 48379
* 41485 2003
* 41485 41485
+ 48456 48457
= 48458 1
+ 46708 48379
+ 46723 48457
= 48461 46756
= 48457 1
subst 48463 47842 47570 48378 48380
refl 48460
law 48465
subst 48462 48379 47570 48464 48466
+ 1 48457
= 48458 48468
= 48456 1
* 117 32965
* 5 48471
* 132 2003
* 17 48473
= 48474 70
= 48473 1
* 1 500
* 5 1906
= 48478 59
refl 48477
law 48480
subst 48479 500 41856 41869 48481
* 2006 17
spec 47142 17 47143
* 391 17
* 1442 117
= 48486 2006
refl 48485
law 48488
subst 48487 391 2006 47163 48489
= 1 48486
spec 41442 17 47168
subst 48491 48485 48471 48492 48489
subst 48476 48485 48483 48490 48493
subst 48476 48483 48477 48484 48494
subst 48476 48477 47411 48482 48495
refl 48472
law 48497
subst 48475 48471 47411 48496 48498
spec 48359 32965 48360
subst 48470 48472 47412 48499 48500
subst 48470 47412 46708 47429 48501
refl 48455
law 48503
subst 48469 48454 46708 48502 48504
subst 48459 48460 48259 48467 48505
+ 2003 1
* 41485 48507
+ 48456 48357
= 48508 48509
* 41323 8
* 41323 5
+ 48512 41487
= 48511 48513
all 48514
spec 74 2003 4245
spec 48515 32965 48516
spec 48510 2003 48517
subst 48453 48455 48259 48506 48518
refl 48450
law 48520
subst 48452 48444 48259 48519 48521
+ 1 48447
= 48448 48523
= 48446 1
+ 47861 46938
* 2003 41485
+ 48379 48527
= 48528 1
+ 47548 46938
+ 47570 48527
= 48531 47602
= 48527 1
subst 48533 46917 46708 46937 46943
refl 48530
law 48535
subst 48532 46938 46708 48534 48536
+ 1 48527
= 48528 48538
= 48379 1
subst 48540 47840 47548 47860 47862
refl 48526
law 48542
subst 48539 47861 47548 48541 48543
subst 48529 48530 48436 48537 48544
* 2003 48507
+ 48379 46939
= 48546 48547
* 41485 8
* 41485 5
+ 48550 48357
= 48549 48551
all 48552
spec 74 32965 4245
spec 48553 32965 48554
spec 48548 2003 48555
subst 48525 48526 48436 48545 48556
refl 48445
law 48558
subst 48524 48443 48436 48557 48559
subst 48449 48450 48437 48522 48560
* 48433 1
+ 46939 48357
= 48562 48563
+ 41485 5
* 48565 1
+ 48357 59
= 48566 48567
all 48568
spec 80 32965 4245
spec 48569 2003 48570
spec 48564 48431 48571
subst 48435 48445 48437 48561 48572
subst 48435 48437 48261 48442 48573
* 48431 2004
* 48433 46675
= 48576 48562
= 46675 1
+ 2003 32965
+ 41485 1
+ 1 41485
= 48580 48581
spec 15 2003 4245
spec 48582 32965 48583
= 46675 48580
refl 2004
law 48586
subst 48585 70 32965 46948 48587
subst 48578 48579 48431 48584 48588
refl 48575
law 48590
subst 48577 2004 48431 48589 48591
* 1 46675
= 46676 48593
refl 2005
law 48595
subst 48594 2004 48431 48589 48596
subst 46677 48575 48432 48592 48597
subst 46677 48432 48261 48574 48598
subst 46677 48261 46684 48430 48599
subst 46677 46684 2010 48258 48600
intro 48601
intro 48602
gen 48603
gen 48604
gen 48605
gen 48606
mp 2017 46674 48607
intro 48608
+ 283 2163
= 48610 3520
imp 48611 89
all 48612
imp 48613 89
spec 26044 5 4245
spec 48612 1 4245
+ 17 1760
+ 17 1761
= 48617 48618
+ 1 48610
+ 1 25230
= 48620 48621
= 48610 25230
imp 48622 48623
+ 260 21769
+ 1 48625
= 48626 13
= 48625 5
imp 48627 48628
all 48629
spec 46 1760 4245
spec 48630 1761 48631
spec 48624 17 48632
+ 117 48610
= 48634 1
+ 12997 2163
= 48636 1
+ 22699 3517
= 48638 1
+ 12314 1751
+ 117 25230
= 1 48641
= 48641 1
+ 12314 117
+ 17 48644
+ 1303 1
+ 117 48646
+ 1303 118
= 48647 48648
spec 47797 12314 47798
spec 48649 117 48650
= 48641 118
= 25230 1
+ 117 12314
spec 4867 12314 4868
= 25230 133
spec 41354 1 41355
refl 1761
law 48658
subst 48656 1304 12314 48657 48659
subst 48653 48654 48644 48655 48660
refl 48618
law 48662
subst 48652 1761 48644 48661 48663
subst 48643 48645 48640 48651 48664
subst 48642 48618 48640 48665 48663
+ 1751 12314
+ 117 132
+ 48668 1303
= 48669 1
+ 17 48654
+ 117 39850
= 48672 118
refl 48671
law 48674
subst 48673 48654 48644 48655 48675
+ 48668 1
+ 117 133
= 48677 48678
spec 9201 117 9202
spec 48679 12314 48680
subst 48670 48671 48645 48676 48681
subst 48670 48645 48640 48651 48682
+ 48668 3517
= 48684 48677
refl 1752
law 48686
subst 48685 1304 12314 48657 48687
+ 1 3517
= 48638 48689
spec 4867 17 4868
refl 1983
law 48692
subst 48690 1805 1751 48691 48693
subst 48639 1752 48667 48688 48694
subst 48639 48667 48640 48683 48695
subst 48639 48640 48618 48666 48696
subst 48637 1983 48618 48697 4245
+ 1448 1748
= 1 48636
+ 1748 1448
+ 2631 3107
= 48702 1
+ 1448 132
+ 17 48704
+ 117 22111
+ 3107 118
= 48706 48707
spec 47797 1448 47798
spec 48708 132 48709
+ 132 1448
+ 17 48711
+ 283 3107
+ 117 48713
= 48714 118
spec 12650 1448 12651
refl 48712
law 48717
subst 48715 48711 48704 48716 48718
+ 2631 1
+ 117 5600
= 48720 48721
spec 9201 132 9202
spec 48722 1448 48723
subst 48703 48712 48705 48719 48724
subst 48703 48705 48699 48710 48725
+ 2631 2163
= 48727 48720
spec 41354 5 41355
refl 1750
law 48730
subst 48728 1749 1448 48729 48731
+ 1 2163
= 48636 48733
spec 12650 17 12651
refl 1982
law 48736
subst 48734 138 1748 48735 48737
subst 48637 1750 48701 48732 48738
subst 48637 48701 48699 48726 48739
subst 48700 1982 48699 48740 48737
= 48634 118
= 48610 1
= 48610 5600
refl 1760
law 48745
subst 48744 1749 1448 48729 48746
subst 48743 48711 48704 48716 48747
refl 48617
law 48749
subst 48742 1760 48704 48748 48750
subst 48635 48705 48699 48710 48751
subst 48635 48699 1982 48741 48752
subst 48635 1982 48618 48698 48753
mp 48619 48633 48754
mp 1762 48616 48755
intro 48756
mp 48614 48615 48757
intro 48758
mp 26046 4245 48759
intro 48760
gen 48761
mp 1986 4245 48762
intro 48763
dne 48764
mp 3527 4245 48765
intro 48766
gen 48767
mp 1989 4245 48768
intro 48769
dne 48770
intro 48771
gen 48772
gen 48773
gen 48774
gen 48775
mp 1995 48609 48776
intro 48777
spec 25175 1 25176
spec 1844 17 48779
= 3990 1942
imp 48781 89
all 48782
imp 48783 89
imp 48784 89
all 48785
imp 48786 89
= 1736 3555
imp 48788 89
all 48789
imp 48790 89
imp 48791 89
all 48792
imp 48793 89
= 1774 23081
imp 48795 89
all 48796
imp 48797 89
imp 48798 89
all 48799
imp 48800 89
= 18175 1776
imp 48802 89
all 48803
imp 48804 89
imp 48805 89
all 48806
imp 48807 89
imp 48808 1783
imp 48801 48809
spec 25258 1 25259
spec 1866 117 48811
spec 48810 17 48812
imp 1098 2890
= 1101 283
imp 48815 89
all 48816
imp 48817 89
imp 48818 89
imp 574 48819
imp 48820 89
imp 641 48821
imp 48822 89
imp 48814 48823
imp 48824 89
= 1784 23081
imp 48826 89
all 48827
imp 48828 89
imp 48829 89
all 48830
imp 48831 89
imp 48825 48832
spec 26034 5 26035
spec 48833 1 48834
mp 1974 48835 4245
mp 48794 48813 48836
mp 48787 48837 4245
mp 1949 48780 48838
mp 1971 4245 4245
intro 48840
intro 48841
mp 1973 4245 48842
intro 48843
dne 48844
= 238 254
imp 48846 89
all 48847
imp 48848 89
= 238 707
imp 48850 89
all 48851
imp 48852 89
imp 7398 382
imp 48853 48854
spec 4306 173 4307
spec 48855 5 48856
= 2 117
imp 48858 89
all 48859
imp 48860 89
imp 102 373
spec 180 0 4245
spec 48862 17 48863
spec 102 17 4245
mp 48861 48864 48865
mp 48849 48857 48866
mp 1147 48867 4245
mp 378 48845 48868
mp 530 4245 4245
intro 48870
intro 48871
mp 1969 48869 48872
intro 48873
dne 48874
mp 530 48839 48875
mp 1147 48876 4245
intro 48877
gen 48878
intro 48879
intro 48880
gen 48881
gen 48882
gen 48883
mp 1981 48778 48884
intro 48885
imp 1098 196
+ 153 1
= 48888 132
imp 48889 89
imp 1874 48890
imp 48891 89
imp 48892 89
all 48893
imp 48894 89
imp 641 48895
imp 48896 89
imp 48887 48897
imp 48898 89
imp 48899 89
all 48900
= 1084 283
imp 48902 89
imp 574 48903
imp 48904 89
imp 48905 89
all 48906
imp 48907 89
imp 378 48908
imp 48909 89
imp 1892 48910
imp 48911 89
imp 48912 89
all 48913
imp 48914 89
spec 1900 17 4245
spec 48915 5 48916
+ 283 1775
= 1774 48918
imp 48919 89
all 48920
imp 48921 89
imp 48922 89
all 48923
imp 48924 89
spec 48923 1 4245
+ 117 38522
= 38524 48927
spec 1944 0 4245
= 1736 1
+ 153 17
= 48931 1
* 117 0
+ 132 48933
= 1 48934
= 48934 1
= 48934 133
refl 48927
law 48938
subst 48937 38522 0 46569 48939
subst 48936 4873 117 4879 48940
subst 48935 48927 117 48941 48939
imp 1098 3486
+ 391 17
= 48944 132
imp 48945 89
all 48946
imp 48947 89
imp 48948 89
imp 871 48949
imp 48950 89
imp 641 48951
imp 48952 89
imp 48943 48953
imp 48954 89
imp 3367 1118
= 152 283
imp 48957 89
imp 1915 48958
imp 48959 89
imp 48960 89
all 48961
imp 48962 89
imp 511 48963
imp 48964 89
imp 48956 48965
imp 48966 89
imp 3367 2890
= 3388 283
imp 48969 89
all 48970
imp 48971 89
imp 48972 89
imp 1874 48973
imp 48974 89
imp 511 48975
imp 48976 89
imp 48968 48977
imp 48978 89
imp 48979 48889
imp 48967 48980
imp 3136 1118
+ 3104 1
= 48983 260
imp 48984 89
imp 23759 48985
imp 48986 89
imp 48987 89
all 48988
imp 48989 89
imp 3491 48990
imp 48991 89
imp 48982 48992
imp 48993 89
imp 3136 3386
= 3505 260
imp 48996 89
all 48997
imp 48998 89
imp 48999 89
imp 1915 49000
imp 49001 89
imp 3491 49002
imp 49003 89
imp 48995 49004
imp 49005 89
imp 49006 1917
imp 48994 49007
all 49008
= 1875 267
imp 49010 89
imp 1874 49011
imp 49012 89
imp 49013 89
all 49014
imp 49015 89
imp 641 49016
imp 49017 89
imp 1870 49018
imp 49019 89
= 1084 260
imp 23587 49021
imp 49020 49022
all 49023
all 49024
spec 1940 117 4245
spec 49025 17 49026
spec 49009 1 49027
spec 48981 5 49028
mp 48899 49029 4245
mp 48955 49030 4245
subst 48932 117 48927 48942 49031
+ 32965 5
= 1 48931
= 48931 42
refl 1121
law 49036
subst 49035 70 32965 46948 49037
subst 49034 1121 49033 49038 49037
+ 5 32965
spec 22229 32965 22230
= 1736 25
refl 38524
law 49043
subst 49042 70 32965 46948 49044
subst 48930 49040 49033 49041 49045
subst 48930 49033 1121 49039 49046
subst 48930 1121 48927 49032 49047
mp 48928 48929 49048
intro 49049
mp 1946 48926 49050
intro 49051
mp 48925 4245 49052
intro 49053
gen 49054
mp 48901 48917 49055
intro 49056
dne 49057
intro 49058
gen 49059
gen 49060
gen 49061
mp 1953 48886 49062
intro 49063
imp 3367 1098
+ 1906 1
= 49066 283
imp 49067 89
imp 1915 49068
imp 49069 89
imp 49070 89
all 49071
imp 49072 89
imp 511 49073
imp 49074 89
imp 49065 49075
imp 49076 89
imp 48979 1879
imp 49077 49078
imp 511 49079
imp 49006 1920
imp 48994 49081
imp 3491 49082
all 49083
imp 49021 89
imp 574 49085
imp 49086 89
imp 23587 49087
imp 49020 49088
imp 641 49089
all 49090
all 49091
spec 1934 117 4245
spec 49092 17 49093
spec 49084 5 49094
spec 49080 1 49095
= 0 17
imp 49097 89
spec 24918 17 24919
mp 48861 49099 48865
subst 196 0 17 4245 14697
mp 1098 4245 49101
intro 49102
mp 49098 49100 49103
mp 641 49096 49104
mp 1886 49105 4245
mp 1112 49106 4245
mp 1085 4245 4245
intro 49108
intro 49109
mp 1087 49107 49110
intro 49111
dne 49112
mp 1085 4245 49113
intro 49114
= 594 1
mp 1100 4245 4245
intro 49117
intro 49118
mp 1111 4245 49119
intro 49120
dne 49121
mp 1098 49122 4245
= 594 13
= 500 1
= 500 32965
refl 69
law 49127
subst 49126 17 0 4245 49128
subst 49125 3469 0 26350 49129
refl 1084
law 49131
subst 49124 69 0 49130 49132
subst 49116 2 1 39302 49133
subst 49116 1 117 49123 49134
mp 1085 4245 49135
intro 49136
mp 33812 49115 49137
intro 49138
dne 49139
intro 49140
intro 49141
gen 49142
gen 49143
gen 49144
gen 49145
mp 1941 49064 49146
intro 49147
mp 1883 4245 4245
intro 49149
intro 49150
mp 1885 4245 49151
intro 49152
dne 49153
mp 641 49154 4245
= 594 132
imp 49156 89
imp 3373 49157
imp 49158 89
= 3374 283
imp 49160 89
all 49161
imp 49162 89
imp 49163 89
imp 3373 49164
imp 49165 89
imp 1905 49161
imp 49167 89
+ 40576 1
= 49169 260
imp 49170 89
imp 23759 49171
imp 49172 89
= 5 17
imp 49174 89
imp 25320 49175
+ 1906 5
= 49177 283
imp 49178 89
imp 659 49179
imp 49180 89
+ 40576 17
= 49182 260
imp 49183 89
imp 25909 49184
imp 49185 89
+ 1749 1
= 49187 260
imp 49188 89
imp 23759 49189
imp 49190 89
imp 49191 9643
imp 49186 49192
+ 40653 117
= 49194 267
imp 49195 89
imp 31046 49196
imp 49197 89
+ 3517 1
= 49199 267
imp 49200 89
imp 2899 49201
imp 49202 89
imp 25346 25321
imp 49204 89
imp 49203 49205
imp 49198 49206
all 49207
+ 40754 17
= 49209 295
imp 49210 89
imp 8823 49211
imp 49212 89
+ 2632 1
= 49214 295
imp 49215 89
imp 25045 49216
imp 49217 89
imp 49218 25379
imp 49213 49219
all 49220
all 49221
= 255 293
imp 49223 89
all 49224
imp 49225 89
+ 40833 17
= 49227 293
imp 49228 89
imp 49226 49229
imp 49230 89
+ 296 1
= 49232 293
imp 49233 89
imp 31227 49234
imp 49235 89
imp 49236 1519
imp 49231 49237
all 49238
all 49239
all 49240
= 1907 889
imp 49242 89
imp 1905 49243
imp 49244 89
= 1916 889
imp 49246 89
imp 1915 49247
imp 49248 89
imp 49249 1519
imp 49245 49250
all 49251
all 49252
all 49253
all 49254
spec 1927 283 4245
spec 49255 132 49256
spec 49241 117 49257
spec 49222 5 49258
spec 49208 1 49259
spec 49193 17 49260
mp 49181 49261 4245
mp 49168 49262 4245
mp 49174 4245 4245
intro 49264
intro 49265
mp 49176 49263 49266
intro 49267
dne 49268
subst 49173 5 17 49269 4245
intro 49270
mp 1905 4245 4245
mp 49160 49272 4245
intro 49273
mp 49168 49271 49274
mp 1911 4245 49275
intro 49276
gen 49277
mp 49162 4245 49278
intro 49279
dne 49280
intro 49281
mp 49163 4245 4245
intro 49283
intro 49284
mp 49165 4245 49285
intro 49286
dne 49287
mp 49163 49282 49288
intro 49289
mp 3373 4245 4245
intro 49291
intro 49292
mp 49165 4245 49293
intro 49294
dne 49295
mp 3373 49290 49296
intro 49297
= 5 132
imp 3367 49299
imp 511 49166
imp 49301 89
imp 49300 49302
mp 49301 4245 4245
intro 49304
intro 49305
mp 49303 4245 49306
intro 49307
dne 49308
mp 511 49309 4245
mp 49166 49298 49310
intro 49311
mp 1876 4245 4245
intro 49313
intro 49314
mp 1878 4245 49315
intro 49316
dne 49317
mp 1876 49312 49318
intro 49319
mp 1874 4245 4245
intro 49321
intro 49322
mp 1878 4245 49323
intro 49324
dne 49325
mp 1874 49320 49326
intro 49327
mp 1879 49328 4245
mp 49159 4245 49329
intro 49330
gen 49331
mp 1881 49155 49332
intro 49333
dne 49334
intro 49335
intro 49336
intro 49337
gen 49338
gen 49339
gen 49340
gen 49341
mp 1935 49148 49342
intro 49343
= 283 198
imp 49345 89
all 49346
spec 489 132 4245
spec 48855 132 48856
mp 48849 49349 48866
intro 49272
intro 49351
mp 1910 4245 49352
intro 49353
dne 49354
mp 1905 49350 49355
mp 3491 49348 49356
imp 1515 89
imp 25319 49358
imp 49359 89
= 708 6
imp 49361 89
all 49362
imp 49363 89
* 198 132
+ 49365 117
= 49366 260
imp 49367 89
imp 49364 49368
imp 49369 89
* 198 17
+ 49371 5
= 49372 260
imp 49373 89
imp 178 49374
imp 49375 89
= 118 283
imp 49377 89
all 49378
imp 49379 89
= 8 260
imp 49381 89
all 49382
imp 49383 89
= 283 1
imp 49384 49385
imp 32529 49386
spec 219 132 4245
spec 49387 17 49388
= 255 173
imp 49390 89
all 49391
imp 49392 89
* 6 117
+ 49394 17
= 49395 267
+ 58 132
= 49397 267
imp 49398 515
imp 49396 49399
imp 49393 49400
= 708 254
imp 49402 89
all 49403
imp 49404 89
* 173 5
+ 49406 117
= 49407 295
* 173 1
+ 49409 283
= 49410 295
imp 49411 209
imp 49408 49412
imp 49405 49413
all 49414
= 956 707
imp 49416 89
all 49417
imp 49418 89
* 254 5
+ 49420 132
= 49421 293
= 733 293
imp 49423 209
imp 49422 49424
imp 49419 49425
all 49426
all 49427
= 715 889
= 718 889
imp 49430 209
imp 49429 49431
imp 713 49432
all 49433
all 49434
all 49435
= 715 896
= 718 896
imp 49438 209
imp 49437 49439
imp 713 49440
all 49441
all 49442
all 49443
all 49444
spec 727 260 4245
spec 49445 1 49446
spec 49436 5 49447
spec 49428 117 49448
spec 49415 17 49449
spec 49401 132 49450
mp 178 49451 4245
mp 49373 49452 4245
mp 49367 49453 4245
mp 36498 49389 49454
= 956 173
imp 49456 89
all 49457
imp 49458 89
* 6 283
+ 49460 132
= 49461 267
+ 58 17
= 49463 267
imp 49464 49384
imp 49462 49465
imp 49459 49466
+ 49406 283
= 49468 295
+ 49409 117
= 49470 295
imp 49471 209
imp 49469 49472
imp 32906 49473
all 49474
= 1478 707
imp 49476 89
all 49477
imp 49478 89
+ 49420 260
= 49480 293
imp 49481 49424
imp 49479 49482
all 49483
all 49484
spec 49436 117 49447
spec 49485 5 49486
spec 49475 132 49487
spec 49467 17 49488
mp 49364 49489 4245
mp 49367 49490 4245
mp 49373 49491 4245
mp 49380 49455 49492
mp 25319 4245 49493
+ 49365 5
= 49366 49495
= 4866 42
imp 49497 25319
= 12649 13
imp 49499 25346
all 49500
spec 46 117 4245
spec 49501 5 49502
spec 49498 49365 49503
= 49461 1
= 49395 49463
subst 3386 132 17 49493 30733
refl 49372
law 49508
subst 49506 17 132 49507 49509
= 1 49395
subst 49511 49372 260 4245 49509
subst 31037 49372 49495 49510 49512
subst 49505 260 49495 49513 4245
mp 49496 49504 49514
mp 1515 49494 49515
intro 49516
intro 49517
mp 49373 4245 4245
intro 49519
intro 49520
mp 49375 4245 49521
intro 49522
dne 49523
mp 49373 49518 49524
intro 49525
mp 178 4245 4245
intro 49527
intro 49528
mp 49375 4245 49529
intro 49530
dne 49531
mp 178 49526 49532
intro 49533
+ 2006 17
= 49535 267
imp 49536 89
imp 1665 49537
imp 49538 89
subst 49539 283 198 4245 4245
mp 49376 49534 49540
intro 49541
mp 49367 4245 4245
intro 49543
intro 49544
mp 49369 4245 49545
intro 49546
dne 49547
mp 49367 49542 49548
intro 49549
mp 49364 4245 4245
intro 49551
intro 49552
mp 49369 4245 49553
intro 49554
dne 49555
mp 49364 49550 49556
intro 49557
+ 12314 132
= 49559 267
imp 49560 89
imp 25553 49561
imp 49562 89
subst 49563 283 198 4245 4245
mp 49370 49558 49564
mp 49360 4245 49565
intro 49566
gen 49567
mp 49347 49357 49568
intro 49569
dne 49570
intro 49571
intro 49572
gen 49573
gen 49574
gen 49575
gen 49576
gen 49577
gen 49578
mp 1928 49344 49579
intro 49580
= 1084 132
imp 49582 89
imp 574 49583
imp 49584 89
imp 49585 89
all 49586
imp 49587 89
imp 49588 89
all 49589
imp 49590 89
imp 382 49591
spec 1096 5 4245
spec 49592 1 49593
spec 24918 1 24919
mp 102 49595 36936
subst 196 0 1 4245 14697
mp 196 4245 49597
intro 49598
mp 24916 49596 49599
mp 382 49594 49600
imp 48901 89
imp 3367 196
imp 1920 89
all 49604
imp 49605 89
imp 511 49606
imp 49607 89
imp 49603 49608
imp 49609 89
imp 49610 89
all 49611
imp 49612 89
spec 49611 5 4245
imp 1879 49077
imp 1920 48994
all 49616
imp 49087 49020
all 49618
all 49619
spec 1890 117 4245
spec 49620 17 49621
spec 49617 5 49622
spec 49615 1 49623
mp 1088 49624 4245
mp 1886 49614 49625
intro 49626
mp 49613 4245 49627
intro 49628
gen 49629
mp 1090 4245 49630
intro 49631
dne 49632
mp 49602 4245 49633
intro 49634
gen 49635
mp 1093 49601 49636
intro 49637
dne 49638
mp 1899 4245 49639
intro 49640
= 0 0
imp 196 49642
+ 38530 1
= 49644 17
imp 49645 89
imp 530 49646
imp 49647 89
imp 49648 89
all 49649
imp 49650 89
imp 382 49651
imp 49652 89
imp 49643 49653
imp 49654 89
spec 1897 0 4245
intro 14697
mp 49643 4245 49657
spec 25108 1 25109
mp 382 49659 4245
subst 26207 1 0 4245 26216
mp 24915 49660 49661
intro 49662
dne 49663
intro 49664
mp 49652 49658 49665
intro 49666
mp 49655 49656 49667
intro 49668
mp 1899 4245 49669
intro 49670
mp 197 49641 49671
intro 49672
dne 49673
gen 49674
gen 49675
mp 1901 49581 49676
intro 49677
spec 25108 17 25109
= 238 173
imp 49680 89
all 49681
imp 49682 89
imp 191 382
imp 49683 49684
spec 4306 198 4307
spec 49685 17 49686
spec 48862 1 48863
mp 102 49688 36936
mp 373 49687 49689
mp 574 4245 4245
intro 49691
intro 49692
mp 1087 4245 49693
intro 49694
dne 49695
mp 574 49690 49696
mp 641 49679 49697
subst 1099 17 0 4245 9090
mp 49097 49698 49699
intro 49700
dne 49701
intro 49702
mp 1870 4245 49703
spec 1880 1 4245
mp 1088 49705 4245
intro 49706
intro 49707
mp 1883 49704 49708
intro 49709
intro 49710
gen 49711
gen 49712
gen 49713
gen 49714
mp 1891 49678 49715
intro 49716
= 26047 16863
imp 49718 89
all 49719
imp 49720 89
imp 49721 89
all 49722
= 26057 16941
imp 49724 89
all 49725
imp 49726 89
imp 49727 89
all 49728
imp 49729 89
+ 295 7461
= 49731 17011
imp 49732 89
all 49733
imp 49734 89
imp 49735 89
all 49736
imp 49737 89
* 295 138
+ 267 49739
= 49740 16941
imp 49741 89
all 49742
imp 49743 89
spec 49736 140 4245
* 267 140
+ 260 49746
* 267 25
+ 132 49748
= 49747 49749
spec 49742 25 4245
= 49740 1
+ 48625 2632
+ 267 44334
+ 49754 35696
= 49755 1
+ 283 21774
+ 49757 2632
+ 260 40833
+ 49759 35696
= 49760 1
+ 26047 21774
+ 260 35696
+ 49763 40833
= 49764 1
+ 16863 21774
+ 15773 40833
= 49767 1
+ 21502 132
+ 36076 49769
* 295 140
+ 283 49771
= 1 49772
= 49772 1
+ 36076 21502
+ 132 49775
+ 37035 21516
+ 283 49777
= 49778 1
+ 132 21502
+ 36076 49780
+ 283 21516
+ 37035 49782
+ 37035 1
= 49783 49784
spec 12650 21502 12651
refl 49781
law 49787
subst 49785 49780 49769 49786 49788
+ 283 49784
+ 37035 5600
= 49790 49791
spec 42472 36076 42473
spec 49792 21502 49793
subst 49779 49781 49770 49789 49794
= 49772 5600
= 49771 1
* 267 42
* 295 1832
= 49799 1
+ 2634 21774
+ 296 40833
= 49802 1
+ 36076 21774
+ 37035 40833
= 49805 49784
spec 43981 17 43982
refl 49804
law 49808
subst 49806 21774 21502 49807 49809
+ 1 40833
= 49802 49811
spec 43981 1 43982
refl 49801
law 49814
subst 49812 2634 36076 49813 49815
subst 49803 49804 49775 49810 49816
* 295 8
+ 296 4178
= 49818 49819
* 293 8
+ 7461 2507
= 49821 49822
all 49823
spec 74 267 4245
spec 49824 1 49825
spec 49820 17 49826
subst 49800 49801 49775 49817 49827
= 49771 4178
spec 47644 1 47645
refl 49748
law 49831
subst 49829 25 42 49830 49832
subst 49797 49798 49775 49828 49833
refl 49749
law 49835
subst 49796 49748 49775 49834 49836
subst 49774 49776 49770 49795 49837
subst 49773 49749 49770 49838 49836
+ 36076 132
+ 49840 21502
+ 37035 283
+ 49842 21516
= 49843 1
+ 49842 1
= 49845 49791
+ 294 5
+ 49847 1
+ 294 8
= 49848 49849
all 49850
spec 23 36076 4245
spec 49851 132 49852
spec 49846 21502 49853
subst 49844 49781 49770 49789 49854
+ 49840 21774
+ 49842 40833
= 49857 49845
refl 49856
law 49859
subst 49858 21774 21502 49807 49860
= 49767 49811
= 15773 1
+ 132 36076
spec 12650 36076 12651
= 15773 5600
refl 16863
law 49867
subst 49866 2634 36076 49813 49868
subst 49863 49864 49840 49865 49869
refl 49766
law 49871
subst 49862 16863 49840 49870 49872
subst 49768 49856 49841 49861 49873
subst 49768 49841 49770 49855 49874
subst 49768 49770 49749 49839 49875
= 49764 49811
refl 49762
law 49878
subst 49877 26047 16863 4245 49879
subst 49765 49766 49749 49876 49880
+ 21502 283
+ 37017 49882
= 1 49764
+ 37017 283
+ 49885 21502
* 17 295
+ 49887 260
+ 49888 21516
= 49889 1
+ 283 21502
+ 37017 49891
+ 260 21516
+ 49887 49893
+ 49887 1
= 49894 49895
spec 14708 21502 14709
refl 49892
law 49898
subst 49896 49891 49882 49897 49899
+ 49888 1
+ 49887 2951
= 49901 49902
+ 41383 5
+ 49904 1
+ 41383 8
= 49905 49906
all 49907
spec 23 37017 4245
spec 49908 283 49909
spec 49903 21502 49910
subst 49890 49892 49883 49900 49911
+ 49885 21774
+ 49888 40833
= 49914 49901
refl 49913
law 49916
subst 49915 21774 21502 49807 49917
= 49763 1
+ 283 37017
spec 14708 37017 14709
= 49763 2951
spec 43981 5 43982
refl 26047
law 49924
subst 49922 2632 37017 49923 49925
subst 49919 49920 49885 49921 49926
subst 49877 26047 49885 49927 49879
subst 49765 49913 49886 49918 49928
subst 49765 49886 49883 49912 49929
subst 49884 49762 49883 49930 49879
+ 49882 37017
+ 21516 260
+ 49933 49887
= 49934 1
+ 21502 49885
+ 21516 49895
+ 21516 1
+ 49887 49938
= 49937 49939
+ 41320 8
+ 41320 1
+ 5 49942
= 49941 49943
all 49944
spec 34 21502 4245
spec 49945 37017 49946
spec 49940 283 49947
+ 21502 49920
+ 260 49887
+ 21516 49950
= 49951 49938
refl 49949
law 49953
subst 49952 49920 49885 49921 49954
+ 49933 1
+ 21516 2951
= 49956 49957
+ 41320 5
+ 49959 1
= 49960 49941
all 49961
spec 23 21502 4245
spec 49962 283 49963
spec 49958 37017 49964
subst 49935 49949 49936 49955 49965
subst 49935 49936 49883 49948 49966
+ 49882 2632
+ 49933 35696
= 49969 49956
refl 49968
law 49971
subst 49970 2632 37017 49923 49972
+ 1 35696
= 49760 49974
= 49759 1
= 49759 2951
refl 49757
law 49978
subst 49977 21774 21502 49807 49979
subst 49976 49891 49882 49897 49980
refl 49758
law 49982
subst 49975 49757 49882 49981 49983
subst 49761 49968 49932 49973 49984
subst 49761 49932 49883 49967 49985
subst 49761 49883 49762 49931 49986
subst 49761 49762 49749 49881 49987
= 49755 49974
refl 49753
law 49990
subst 49989 48625 49757 4245 49991
subst 49756 49758 49749 49988 49992
+ 21497 260
+ 37017 49994
= 1 49755
+ 49994 37017
+ 21511 267
+ 49998 49887
= 49999 1
+ 37017 260
+ 21497 50001
+ 21511 49895
+ 21511 1
+ 49887 50004
= 50003 50005
+ 1026 8
+ 1026 1
+ 5 50008
= 50007 50009
all 50010
spec 34 21497 4245
spec 50011 37017 50012
spec 50006 260 50013
+ 260 37017
+ 21497 50015
+ 267 49887
+ 21511 50017
= 50018 50004
spec 44970 37017 44971
refl 50016
law 50021
subst 50019 50015 50001 50020 50022
+ 49998 1
+ 21511 3549
= 50024 50025
+ 1026 5
+ 50027 1
= 50028 50007
all 50029
spec 23 21497 4245
spec 50030 260 50031
spec 50026 37017 50032
subst 50000 50016 50002 50023 50033
subst 50000 50002 49995 50014 50034
+ 49994 2632
+ 49998 35696
= 50037 50024
refl 50036
law 50039
subst 50038 2632 37017 49923 50040
= 49754 1
+ 260 21497
spec 44970 21497 44971
= 49754 3549
spec 43981 117 43982
refl 48625
law 50047
subst 50045 21769 21497 50046 50048
subst 50042 50043 49994 50044 50049
subst 49989 48625 49994 50050 49991
subst 49756 50036 49997 50041 50051
subst 49756 49997 49995 50035 50052
subst 49996 49753 49995 50053 49991
+ 37017 21497
+ 260 50055
+ 49887 21511
+ 267 50057
= 50058 1
+ 37017 50043
+ 267 21511
+ 49887 50061
= 50062 49895
refl 50060
law 50064
subst 50063 50043 49994 50044 50065
+ 267 49895
+ 49887 3549
= 50067 50068
spec 44903 37017 44904
spec 50069 21497 50070
subst 50059 50060 49995 50066 50071
= 49740 3549
= 49739 1
* 267 1832
* 295 1748
= 50076 1
+ 2632 21769
+ 35696 44334
= 50079 1
+ 37017 21769
+ 49887 44334
= 50082 49895
refl 50081
law 50084
subst 50083 21769 21497 50046 50085
+ 1 44334
= 50079 50087
refl 50078
law 50089
subst 50088 2632 37017 49923 50090
subst 50080 50081 50055 50086 50091
* 295 25
+ 35696 4178
= 50093 50094
spec 49824 5 49825
spec 50095 117 50096
subst 50077 50078 50055 50092 50097
= 49739 4178
spec 4867 5 4868
refl 49746
law 50101
subst 50099 140 1832 50100 50102
subst 50074 50075 50055 50098 50103
refl 49747
law 50105
subst 50073 49746 50055 50104 50106
subst 49752 50056 49995 50072 50107
subst 49752 49995 49753 50054 50108
subst 49752 49753 49749 49993 50109
mp 49750 49751 50110
intro 50111
mp 49744 49745 50112
intro 50113
mp 49738 4245 50114
intro 50115
gen 50116
mp 49720 4245 50117
intro 50118
dne 50119
mp 49730 4245 50120
intro 50121
gen 50122
mp 49723 4245 50123
intro 50124
dne 50125
mp 26300 4245 50126
intro 50127
gen 50128
mp 1764 4245 50129
intro 50130
dne 50131
mp 26293 4245 50132
intro 50133
gen 50134
mp 1767 4245 50135
intro 50136
dne 50137
intro 50138
intro 50139
gen 50140
gen 50141
gen 50142
gen 50143
mp 1869 49717 50144
intro 50145
imp 417 1516
imp 126 50147
spec 219 5 4245
spec 50148 1 50149
= 255 16899
imp 50151 89
all 50152
imp 50153 89
imp 50154 126
imp 1863 50155
= 174 14705
imp 50157 89
all 50158
imp 50159 89
imp 50160 113
imp 25247 50161
all 50162
spec 1840 17 4245
spec 50163 5 50164
spec 50156 1 50165
mp 1783 50166 4245
= 118 1832
imp 50168 89
all 50169
imp 50170 89
= 255 132
imp 50172 89
all 50173
imp 50174 89
imp 769 1665
imp 50175 50176
spec 30757 17 30758
spec 50177 42 50178
mp 871 50179 4245
spec 50169 1 4245
mp 22229 50181 49830
intro 50182
mp 50171 50180 50183
mp 1836 50167 50184
mp 113 50150 50185
= 7 1751
imp 50187 89
all 50188
imp 50189 89
= 174 16899
imp 50191 89
all 50192
imp 50193 89
imp 50194 113
imp 1856 50195
spec 50163 1 50164
spec 50196 5 50197
+ 132 1304
= 22993 50199
imp 50200 89
all 50201
imp 50202 89
imp 50203 89
all 50204
imp 50205 89
imp 1863 50206
= 26079 25231
imp 50208 89
all 50209
imp 50210 89
imp 50211 89
all 50212
imp 50213 89
imp 25247 50214
all 50215
spec 1795 17 4245
spec 50216 5 50217
spec 50207 1 50218
mp 1783 50219 4245
mp 1792 50198 50220
= 118 1751
imp 50222 89
all 50223
imp 50224 89
imp 769 191
imp 3373 50226
+ 5 17
imp 113 1665
imp 1147 50229
all 50230
spec 130 198 4245
spec 50231 17 50232
spec 50227 50228 50233
mp 574 50234 4245
= 18 50228
spec 50223 5 4245
spec 47644 5 47645
mp 50236 50237 50238
intro 50239
mp 50225 50235 50240
mp 50190 50221 50241
mp 209 50186 50242
intro 50243
intro 50244
intro 50245
gen 50246
gen 50247
gen 50248
mp 1847 50146 50249
intro 50250
+ 1832 1
= 50252 17
imp 50253 89
all 50254
imp 50255 89
= 255 1748
imp 50257 89
all 50258
imp 50259 89
+ 1748 1
= 50261 5
imp 50262 89
all 50263
imp 50264 89
imp 50265 1665
imp 50260 50266
spec 30757 42 30758
spec 50267 5 50268
mp 1836 50269 4245
imp 191 50265
imp 1856 50271
+ 16957 1
= 50273 5
imp 50274 89
all 50275
imp 50276 89
imp 191 50277
imp 25247 50278
all 50279
spec 1830 17 4245
spec 50280 1 50281
spec 50272 5 50282
mp 1792 50283 50220
imp 425 574
spec 705 5 4245
spec 50285 1 50286
mp 205 50287 4245
mp 530 50284 50288
mp 50256 50270 50289
mp 30747 30748 50290
intro 50291
dne 50292
intro 50293
intro 50294
gen 50295
gen 50296
gen 50297
mp 1841 50251 50298
intro 50299
= 25 173
imp 50301 89
all 50302
imp 50303 89
imp 1665 126
imp 7390 50305
imp 113 769
imp 3027 50307
all 50308
spec 130 5 4245
spec 50309 6 50310
spec 50306 1 50311
spec 107 5 4245
mp 50304 50312 50313
mp 191 50314 4245
= 48677 17
imp 50316 89
all 50317
imp 50318 89
= 164 17
imp 50320 89
all 50321
imp 50322 89
= 48677 140
imp 50324 89
all 50325
imp 50326 89
+ 132 283
+ 50328 1
= 50329 138
imp 50330 89
all 50331
imp 50332 89
= 139 5
imp 50334 89
all 50335
imp 50336 89
= 50329 5
imp 50338 89
all 50339
imp 50340 89
imp 50337 50341
imp 50333 50342
+ 283 260
+ 50344 1
= 50345 17
imp 50346 89
all 50347
imp 50348 89
= 50345 5
imp 50350 89
all 50351
imp 50352 89
imp 113 50353
imp 50349 50354
all 50355
spec 130 1751 4245
spec 50356 25 50357
spec 50343 5 50358
= 118 117
imp 50360 89
all 50361
imp 50362 89
= 50329 9197
imp 50364 89
all 50365
imp 50366 89
imp 7408 50367
imp 36046 50368
= 5600 283
imp 50370 89
all 50371
imp 50372 89
+ 283 17
+ 50374 1
= 50375 623
imp 50376 89
all 50377
imp 50378 89
imp 113 50379
imp 50373 50380
all 50381
+ 13008 1
= 50383 140
imp 50384 89
all 50385
imp 50386 89
imp 113 50387
imp 32823 50388
all 50389
all 50390
spec 149 17 4245
spec 50391 17 50392
spec 50382 117 50393
spec 50369 1 50394
spec 97 17 4245
mp 50363 50395 50396
= 1304 5
imp 50398 89
all 50399
imp 50400 89
imp 197 7408
imp 50401 50402
spec 1710 117 4245
spec 50403 1 50404
+ 138 1304
= 1760 50406
imp 50407 89
all 50408
imp 50409 89
imp 50410 89
all 50411
imp 50412 89
imp 50413 2258
imp 2258 50413
imp 50415 89
imp 50414 50416
+ 50374 3519
= 3518 50418
imp 50419 89
all 50420
imp 50421 89
imp 50422 89
all 50423
imp 50424 89
imp 50425 50401
imp 50401 50425
imp 50427 89
imp 50426 50428
imp 50429 89
+ 1805 2634
= 3951 50431
imp 50432 89
all 50433
imp 50434 89
imp 50435 89
all 50436
imp 50437 89
= 3519 5
imp 50439 89
all 50440
imp 50441 89
imp 50438 50442
imp 50442 50438
imp 50444 89
imp 50443 50445
imp 50446 89
all 50447
spec 1820 117 4245
spec 50448 17 50449
spec 50430 1 50450
mp 50414 4245 4245
intro 50452
intro 50453
mp 50417 50451 50454
intro 50455
dne 50456
= 1 140
refl 25
law 50459
subst 50458 25 5 4245 50460
subst 25933 5 25 50461 4245
mp 50413 50457 50462
mp 2258 50405 50463
mp 197 50464 4245
mp 769 50397 50465
mp 50327 50359 50466
= 140 1
imp 50468 50337
spec 115 25 4245
spec 50469 5 50470
mp 110 50471 4245
mp 50323 50467 50472
intro 50473
imp 7398 25321
spec 194 17 4245
spec 50475 5 50476
mp 1147 50477 4245
= 4873 1
= 4873 118
refl 26338
law 50481
subst 50480 0 1 49661 50482
subst 50479 25 5 4245 50483
= 1 4873
subst 50485 26338 17 26340 50482
subst 25320 26338 5 50484 50486
mp 37 50478 50487
intro 50488
mp 197 50474 50489
mp 50319 4245 50490
intro 50491
gen 50492
mp 112 50315 50493
intro 50494
dne 50495
intro 50496
intro 50497
gen 50498
gen 50499
gen 50500
mp 1831 50300 50501
intro 50502
+ 0 1775
= 1784 50504
imp 50505 89
all 50506
imp 50507 89
imp 50508 89
all 50509
imp 50510 89
+ 0 1304
= 22993 50512
imp 50513 89
all 50514
imp 50515 89
imp 50516 89
all 50517
imp 50518 89
imp 50519 2258
spec 1746 17 4245
spec 50520 1 50521
+ 1805 1442
+ 4873 1775
= 50523 50524
imp 50525 89
all 50526
imp 50527 89
imp 50528 89
all 50529
imp 50530 89
+ 1751 1749
+ 26338 1304
= 50532 50533
imp 50534 89
all 50535
imp 50536 89
imp 50537 89
all 50538
imp 50539 89
= 1848 50512
imp 50541 89
all 50542
imp 50543 89
imp 50544 89
all 50545
imp 50546 89
imp 50540 50547
+ 1748 3517
+ 1751 3519
= 50549 50550
imp 50551 89
all 50552
imp 50553 89
imp 50554 89
all 50555
imp 50556 89
imp 50557 25238
all 50558
+ 1748 2632
+ 1751 2634
= 50560 50561
imp 50562 89
all 50563
imp 50564 89
imp 50565 89
all 50566
imp 50567 89
= 15753 7524
imp 50569 89
all 50570
imp 50571 89
imp 50572 89
all 50573
imp 50574 89
imp 50568 50575
all 50576
all 50577
spec 1772 17 4245
spec 50578 1 50579
spec 50559 0 50580
spec 50548 5 50581
+ 22699 1749
= 50583 1849
imp 50584 89
all 50585
imp 50586 89
imp 50587 89
all 50588
imp 50589 89
+ 5 0
= 1 26338
add0 5
law 50593
refl 50591
law 50595
subst 50592 50591 5 50594 50596
refl 8
law 50598
spec 50207 8 50218
mp 1813 50600 4245
subst 50206 8 8 50599 50601
subst 50590 5 50591 50597 50602
mp 50531 50582 50603
mp 50511 50522 50604
intro 50605
mp 1814 4245 50606
= 50523 1785
imp 50608 89
all 50609
imp 50610 89
imp 50611 89
all 50612
imp 50613 89
+ 22699 1304
= 22993 50615
imp 50616 89
all 50617
imp 50618 89
imp 50619 89
all 50620
imp 50621 89
imp 50590 50622
spec 50216 8 50217
spec 50623 5 50624
+ 4875 1304
= 22993 50626
imp 50627 89
all 50628
imp 50629 89
imp 50630 89
all 50631
imp 50632 89
imp 50547 50540
imp 25238 50557
all 50635
imp 50575 50568
all 50637
all 50638
spec 1800 17 4245
spec 50639 1 50640
spec 50636 0 50641
spec 50634 5 50642
imp 2258 50519
spec 1803 17 4245
spec 50644 1 50645
mp 1725 50646 4245
mp 50511 50643 50647
subst 50633 8 8 50599 50648
subst 50590 50591 5 50594 50649
mp 50614 50625 50650
intro 50651
mp 1815 50607 50652
intro 50653
gen 50654
gen 50655
gen 50656
mp 1821 50503 50657
intro 50658
= 1774 50504
imp 50660 89
all 50661
imp 50662 89
imp 50663 89
all 50664
imp 50665 89
+ 17 48933
= 50667 1737
imp 50668 89
all 50669
imp 50670 89
spec 50664 0 4245
= 38523 2660
spec 50669 1 4245
= 50667 1
= 153 1
+ 0 153
= 1 50677
= 50677 1
+ 0 32965
spec 3 32965 4245
= 50677 2
refl 2660
law 50683
subst 50682 70 32965 46948 50684
subst 50679 50680 32965 50681 50685
subst 50678 2660 32965 50686 50684
subst 50676 32965 2660 50687 46948
= 1 153
refl 70
law 50690
subst 50689 70 5 4245 50691
subst 1516 70 2660 50688 50692
= 50667 25
refl 38523
law 50695
subst 50694 38522 0 46569 50696
subst 50675 50591 5 50594 50697
subst 50675 5 2660 50693 50698
mp 50673 50674 50699
intro 50700
mp 50671 50672 50701
intro 50702
mp 50666 4245 50703
intro 50704
gen 50705
mp 1706 4245 50706
intro 50707
dne 50708
intro 50709
gen 50710
gen 50711
mp 1804 50659 50712
intro 50713
+ 2631 3517
+ 48668 3519
= 50715 50716
imp 50717 89
all 50718
imp 50719 89
imp 50720 89
all 50721
imp 50722 89
+ 21355 2632
+ 50328 2634
= 50724 50725
imp 50726 89
all 50727
imp 50728 89
imp 50729 89
all 50730
imp 50731 89
= 48727 50716
imp 50733 89
all 50734
imp 50735 89
spec 50730 5 4245
spec 50734 1 4245
= 48727 1
= 1 48684
= 48684 1
subst 50741 48667 48640 48683 48688
subst 50740 1752 48640 50742 48687
subst 48643 48640 1752 50743 48665
subst 48742 1760 1761 4245 48750
subst 48635 48618 1752 50744 50745
= 1 48634
subst 50747 48617 48699 48752 48750
subst 50739 48701 48699 48726 48732
subst 50739 48699 48617 50748 50749
subst 50739 48617 1752 50746 50750
mp 1753 50738 50751
intro 50752
mp 50736 50737 50753
intro 50754
mp 50732 4245 50755
intro 50756
gen 50757
mp 1764 4245 50758
intro 50759
dne 50760
mp 50723 4245 50761
intro 50762
gen 50763
mp 1767 4245 50764
intro 50765
dne 50766
intro 50767
gen 50768
gen 50769
gen 50770
gen 50771
mp 1801 50714 50772
intro 50773
= 1848 50199
imp 50775 89
all 50776
imp 50777 89
imp 50778 89
all 50779
imp 50780 89
= 25230 25934
imp 50782 89
all 50783
imp 50784 89
imp 50785 89
all 50786
imp 50787 89
spec 50786 1 4245
= 1776 1774
spec 50776 5 4245
+ 132 3104
= 1 50792
refl 1774
law 50794
subst 50793 1774 1776 4245 50795
mp 50790 50791 50796
intro 50797
mp 50778 50789 50798
intro 50799
mp 50788 4245 50800
intro 50801
gen 50802
mp 1779 4245 50803
intro 50804
dne 50805
mp 50781 4245 50806
intro 50807
gen 50808
mp 1782 4245 50809
intro 50810
dne 50811
intro 50812
gen 50813
gen 50814
gen 50815
mp 1796 50774 50816
intro 50817
subst 50741 48640 48618 48666 50742
subst 50739 1752 48618 50819 4245
= 1 48727
subst 50821 1750 48699 50749 48731
subst 48635 48699 1750 50822 48752
subst 48635 1750 48618 50820 50823
mp 48619 48633 50824
mp 1762 48616 50825
intro 50826
mp 48614 48615 50827
intro 50828
mp 26046 4245 50829
intro 50830
gen 50831
mp 1755 4245 50832
intro 50833
dne 50834
mp 3527 4245 50835
intro 50836
gen 50837
mp 1758 4245 50838
intro 50839
dne 50840
intro 50841
gen 50842
gen 50843
gen 50844
gen 50845
mp 1773 50818 50846
intro 50847
= 1775 117
imp 50849 89
all 50850
imp 50851 89
+ 117 151
= 1775 50853
imp 50854 89
all 50855
imp 50856 89
= 1775 151
imp 50858 89
all 50859
imp 50860 89
= 1304 9197
imp 50862 89
all 50863
imp 50864 89
= 1304 132
imp 50866 89
all 50867
imp 50868 89
imp 50865 50869
imp 50401 50870
= 3519 18
imp 50872 89
all 50873
imp 50874 89
= 3519 17
imp 50876 89
all 50877
imp 50878 89
imp 50875 50879
imp 50442 50880
all 50881
spec 1734 117 4245
spec 50882 17 50883
spec 50871 153 50884
= 153 153
spec 50859 5 4245
refl 153
law 50888
mp 50886 50887 50889
intro 50890
mp 50861 50885 50891
= 391 1736
spec 50855 1 4245
= 1442 1
= 1 50853
refl 1736
law 50897
subst 50896 1736 1737 4245 50898
+ 0 1442
= 1 50900
= 50900 1
+ 0 2006
spec 3 2006 4245
= 50900 2
refl 1737
law 50906
subst 50905 391 2006 47163 50907
subst 50902 50903 2006 50904 50908
subst 50901 1737 2006 50909 50907
subst 50895 2006 1737 50910 47163
subst 50895 1737 1736 50899 50911
mp 50893 50894 50912
intro 50913
mp 50857 50892 50914
mp 50852 4245 50915
intro 50916
gen 50917
mp 1740 4245 50918
intro 50919
dne 50920
mp 395 4245 50921
intro 50922
gen 50923
mp 1743 4245 50924
intro 50925
dne 50926
intro 50927
gen 50928
gen 50929
mp 1747 50848 50930
intro 50931
= 391 50228
imp 50933 89
all 50934
imp 50935 89
imp 22698 89
= 1775 18
imp 50938 89
all 50939
imp 50940 89
imp 50941 2258
imp 50937 50942
= 1304 17
imp 50944 89
all 50945
imp 50946 89
= 1304 18
imp 50948 89
all 50949
imp 50950 89
imp 50951 50401
imp 50947 50952
all 50953
spec 1729 17 4245
spec 50954 1 50955
spec 50943 5 50956
mp 1725 50957 4245
spec 22229 1 22230
subst 2258 8 13 50959 4245
mp 50936 50958 50960
intro 50961
intro 50962
gen 50963
gen 50964
gen 50965
mp 1735 50932 50966
intro 50967
= 1304 117
imp 50969 89
all 50970
imp 50971 89
+ 22699 1
= 50973 132
imp 50974 89
all 50975
imp 50976 89
spec 92 132 4245
subst 50442 0 17 49699 50978
intro 50979
= 118 0
imp 50981 89
all 50982
imp 50983 89
spec 1716 17 4245
= 48677 44041
imp 50986 89
all 50987
imp 50988 89
= 9198 32039
imp 50990 89
all 50991
imp 50992 89
= 133 0
imp 50994 89
all 50995
imp 50996 89
imp 50993 50997
spec 15435 0 15437
spec 50998 117 50999
= 50973 44041
imp 51001 89
all 51002
imp 51003 89
= 48677 22699
imp 51005 89
all 51006
imp 51007 89
+ 283 132
= 50329 51009
imp 51010 89
all 51011
imp 51012 89
+ 51009 1
= 51014 5
imp 51015 89
all 51016
imp 51017 89
imp 51018 50341
imp 51013 51019
+ 0 117
spec 50356 1805 50357
spec 51020 51021 51022
= 1751 1805
= 48668 1
imp 51025 50341
spec 115 1751 4245
spec 51026 1805 51027
= 1 22699
refl 1805
law 51030
subst 51029 1805 1751 48691 51031
mp 51024 51028 51032
mp 51008 51023 51033
= 133 44041
imp 51035 89
all 51036
imp 51037 89
= 51014 283
imp 51039 89
all 51040
imp 51041 89
imp 7408 51018
imp 51042 51043
+ 260 283
+ 51045 1
= 51046 17
imp 51047 89
all 51048
imp 51049 89
= 51046 5
imp 51051 89
all 51052
imp 51053 89
imp 113 51054
imp 51050 51055
all 51056
spec 130 1805 4245
spec 51057 117 51058
spec 51044 51021 51059
mp 50977 51060 4245
= 117 51021
spec 38295 51021 38296
= 1 44041
spec 3 117 4245
refl 51021
law 51066
subst 51064 51021 117 51065 51067
mp 51062 51063 51068
mp 51038 51061 51069
mp 51004 51034 51070
mp 50989 51000 51071
mp 50984 50985 51072
mp 1098 50980 51073
intro 51074
= 49187 132
imp 51076 89
all 51077
imp 51078 89
= 50973 1749
imp 51080 89
all 51081
imp 51082 89
= 51014 2163
imp 51084 89
all 51085
imp 51086 89
+ 2163 1
= 51088 5
imp 51089 89
all 51090
imp 51091 89
imp 51092 51018
imp 51087 51093
spec 51057 1775 51058
spec 51094 117 51095
= 1805 1775
= 22699 1
imp 51098 51018
spec 115 1805 4245
spec 51099 1775 51100
= 1 1749
refl 1775
law 51103
subst 51102 1775 1805 4245 51104
mp 51097 51101 51105
mp 51083 51096 51106
= 48983 132
imp 51108 89
all 51109
imp 51110 89
= 49187 3104
imp 51112 89
all 51113
imp 51114 89
= 51088 2159
imp 51116 89
all 51117
imp 51118 89
+ 2159 1
= 51120 5
imp 51121 89
all 51122
imp 51123 89
imp 51124 51092
imp 51119 51125
+ 21769 1
= 51127 17
imp 51128 89
all 51129
imp 51130 89
= 51127 5
imp 51132 89
all 51133
imp 51134 89
imp 113 51135
imp 51131 51136
all 51137
spec 130 1775 4245
spec 51138 1442 51139
spec 51126 117 51140
= 51088 3517
imp 51142 89
all 51143
imp 51144 89
imp 113 51145
imp 30049 51146
= 3549 267
imp 51148 89
all 51149
imp 51150 89
+ 21774 1
= 51152 2632
imp 51153 89
all 51154
imp 51155 89
imp 113 51156
imp 51151 51157
all 51158
= 3544 117
imp 51160 89
all 51161
imp 51162 89
+ 35696 1
= 51164 153
imp 51165 89
all 51166
imp 51167 89
imp 113 51168
imp 51163 51169
all 51170
all 51171
spec 162 132 4245
spec 51172 132 51173
spec 51159 1 51174
spec 51147 5 51175
spec 97 132 4245
mp 50373 51176 51177
imp 425 417
spec 211 5 4245
spec 51179 1 51180
mp 205 51181 4245
mp 209 51178 51182
mp 51115 51141 51183
= 1442 117
= 3104 1
imp 51186 51124
spec 115 1442 4245
spec 51187 117 51188
mp 51185 51189 4245
mp 51111 51184 51190
mp 51079 51107 51191
mp 50977 51075 51192
mp 50972 4245 51193
intro 51194
= 3519 132
imp 51196 89
all 51197
imp 51198 89
spec 51197 1 4245
= 50199 22699
= 48689 4866
= 3517 132
imp 51202 51203
+ 1 21774
= 51205 13
= 21774 5
imp 51206 51207
all 51208
spec 46 1304 4245
spec 51209 117 51210
spec 51204 132 51211
= 3518 1
+ 2159 3517
= 51214 1
* 260 140
= 51216 1
= 51216 3519
refl 22722
law 51219
subst 51218 25 5 4245 51220
subst 51217 1749 22699 4245 51221
= 1 51216
* 260 118
+ 2159 3519
= 51224 51225
spec 41783 17 41784
spec 51226 1 51227
subst 51223 22722 22723 51228 51220
subst 51215 22722 22699 51222 51229
= 3518 48689
= 1 2159
refl 3104
law 51233
subst 51232 3104 132 4245 51234
refl 50199
law 51236
subst 51231 132 3104 51235 51237
subst 51213 22723 22699 51230 51238
mp 51201 51212 51239
mp 50969 51200 51240
intro 51241
mp 51199 4245 51242
intro 51243
gen 51244
mp 112 4245 51245
intro 51246
dne 51247
mp 50972 4245 51248
intro 51249
mp 205 51195 51250
intro 51251
dne 51252
mp 50972 4245 51253
intro 51254
gen 51255
mp 22694 4245 51256
intro 51257
dne 51258
mp 50937 4245 51259
intro 51260
gen 51261
mp 394 4245 51262
intro 51263
dne 51264
intro 51265
intro 51266
gen 51267
gen 51268
gen 51269
mp 1730 50968 51270
intro 51271
spec 219 1 4245
spec 218 0 51273
mp 1715 51274 4245
mp 102 51275 36936
intro 51276
gen 51277
mp 1717 51272 51278
intro 51279
= 48888 17
imp 51281 89
all 51282
imp 51283 89
= 118 153
imp 51285 89
all 51286
imp 51287 89
= 133 151
imp 51289 89
all 51290
imp 51291 89
= 152 5
imp 51293 89
all 51294
imp 51295 89
imp 51296 769
imp 51292 51297
spec 7411 70 7412
spec 51298 5 51299
= 133 1442
imp 51301 89
all 51302
imp 51303 89
imp 382 51304
spec 412 17 4245
spec 51305 1 51306
mp 382 51307 49600
mp 51288 51300 51308
imp 50676 51296
spec 115 70 4245
spec 51310 5 51311
mp 1704 51312 4245
mp 51284 51309 51313
intro 51314
= 153 391
subst 51316 1 0 4245 50691
subst 50676 38522 0 46569 51317
subst 1516 70 0 51318 50692
mp 1118 4245 51319
intro 51320
mp 197 51315 51321
mp 122 4245 51322
intro 51323
gen 51324
mp 1706 4245 51325
intro 51326
dne 51327
intro 51328
intro 51329
gen 51330
gen 51331
mp 1711 51280 51332
intro 51333
s 50228
+ 51335 1
= 51336 1805
imp 51337 89
all 51338
imp 51339 89
s 18
+ 51341 1
= 51342 9197
imp 51343 89
all 51344
imp 51345 89
imp 51346 3373
spec 1150 1 4245
spec 1149 17 51348
spec 51347 5 51349
= 7 22699
imp 51351 89
all 51352
imp 51353 89
= 32507 1
= 1 50228
refl 13
law 51357
subst 51356 13 1697 4245 51358
= 1 3133
subst 51360 1697 32497 43604 43602
subst 51355 1697 13 51359 51361
s 43267
+ 51363 1
= 51364 5
imp 51365 89
all 51366
imp 51367 89
= 1 1805
refl 18
law 51370
subst 51369 18 50228 50238 51371
= 51364 140
imp 51373 89
all 51374
imp 51375 89
imp 769 51376
imp 1684 51377
s 50374
+ 51379 1
= 51380 9197
imp 51381 89
all 51382
imp 51383 89
imp 113 51384
imp 26484 51385
all 51386
s 13008
+ 51388 1
= 51389 140
imp 51390 89
all 51391
imp 51392 89
imp 113 51393
imp 29635 51394
all 51395
all 51396
spec 1695 17 4245
spec 51397 5 51398
spec 51387 17 51399
spec 51378 17 51400
mp 1147 51401 4245
mp 50363 51402 50396
subst 51368 50228 18 51372 51403
subst 51354 32497 13 51362 51404
mp 51340 51350 51405
intro 51406
intro 51407
gen 51408
gen 51409
gen 51410
mp 1703 51334 51411
intro 51412
+ 707 17
+ 51414 1
= 51415 140
imp 51416 89
all 51417
imp 51418 89
= 1686 51414
imp 51420 89
all 51421
imp 51422 89
s 12997
+ 51424 1
+ 709 117
= 51425 51426
imp 51427 89
all 51428
imp 51429 89
+ 51426 1
= 51431 5
imp 51432 89
all 51433
imp 51434 89
= 51425 5
imp 51436 89
all 51437
imp 51438 89
imp 51435 51439
imp 51430 51440
s 13089
+ 51442 1
= 51443 17
imp 51444 89
all 51445
imp 51446 89
= 51443 5
imp 51448 89
all 51449
imp 51450 89
imp 113 51451
imp 51447 51452
all 51453
+ 254 5
spec 130 1138 4245
spec 51454 51455 51456
spec 51441 25 51457
= 1138 51455
= 1685 1
imp 51460 51439
spec 115 1138 4245
spec 51461 51455 51462
= 1 51414
s 133
= 708 51465
spec 11 117 4245
spec 51466 5 51467
refl 51455
law 51469
subst 51464 51455 1138 51468 51470
mp 51459 51463 51471
mp 51423 51458 51472
= 51431 9197
imp 51474 89
all 51475
imp 51476 89
imp 126 51477
imp 26484 51478
+ 938 17
+ 51480 1
= 51481 623
imp 51482 89
all 51483
imp 51484 89
imp 113 51485
imp 26543 51486
all 51487
+ 940 17
+ 51489 1
= 51490 140
imp 51491 89
all 51492
imp 51493 89
imp 113 51494
imp 25167 51495
all 51496
all 51497
spec 149 254 4245
spec 51498 17 51499
spec 51488 5 51500
spec 51479 1 51501
mp 1684 51502 4245
mp 113 51503 4245
mp 51419 51473 51504
intro 51505
intro 51506
gen 51507
gen 51508
gen 51509
gen 51510
mp 1696 51413 51511
intro 51512
= 956 938
imp 51514 89
all 51515
imp 51516 89
imp 35467 33222
imp 51518 89
imp 51519 89
imp 253 51520
imp 51521 89
imp 51522 89
imp 237 51523
imp 51524 89
imp 51525 89
all 51526
imp 51527 89
imp 51528 89
all 51529
imp 51530 89
imp 51531 89
all 51532
imp 51533 89
imp 51534 89
all 51535
imp 51536 89
imp 51537 1668
imp 1595 51538
imp 51517 51539
all 51540
all 51541
all 51542
all 51543
all 51544
imp 1676 51545
all 51546
= 956 0
imp 51548 89
all 51549
imp 51550 89
imp 36667 1397
imp 51552 89
imp 51553 89
imp 253 51554
imp 51555 89
imp 51556 89
imp 237 51557
imp 51558 89
imp 51559 89
all 51560
imp 51561 89
imp 51562 89
all 51563
imp 51564 89
imp 51565 89
all 51566
imp 51567 89
imp 51568 89
all 51569
imp 51570 89
imp 51571 1668
imp 1514 51572
imp 51551 51573
all 51574
all 51575
all 51576
all 51577
all 51578
ind 1676
= 956 283
imp 51581 89
all 51582
imp 51583 89
spec 186 132 4245
= 939 0
imp 51586 89
all 51587
imp 51588 89
imp 102 25567
imp 51589 51590
spec 37249 0 37250
spec 51591 132 51592
mp 51551 51593 4245
mp 26175 51594 26177
mp 51584 51585 51595
intro 51596
dne 51597
intro 51598
intro 51599
intro 51600
gen 51601
gen 51602
gen 51603
gen 51604
gen 51605
mp 51579 51580 51606
imp 37454 37106
imp 51608 89
imp 51609 89
all 51610
imp 51611 89
imp 51612 89
all 51613
= 1478 33266
imp 51615 89
all 51616
imp 51617 89
+ 33271 267
= 132 51619
imp 51620 89
all 51621
imp 51622 89
imp 51623 89
imp 51618 51624
imp 51625 89
imp 51626 33295
imp 51627 89
imp 51628 89
imp 35577 51629
imp 51630 89
imp 51631 89
imp 253 51632
imp 51633 89
imp 51634 89
imp 237 51635
imp 51636 89
imp 51637 89
all 51638
imp 51639 89
imp 51640 89
all 51641
imp 51642 89
imp 51643 89
all 51644
imp 51645 89
imp 51646 89
all 51647
imp 51648 89
= 132 37468
imp 51650 37209
imp 51651 89
imp 51652 89
imp 2506 51653
imp 51654 89
imp 51655 89
all 51656
imp 51657 89
imp 51658 89
all 51659
imp 51660 89
imp 51649 51661
imp 37720 37534
imp 51663 89
imp 51664 89
all 51665
imp 51666 89
imp 51667 89
all 51668
imp 51669 89
imp 35695 51670
all 51671
imp 1000 2319
all 51673
all 51674
all 51675
imp 51676 1179
imp 51677 89
imp 51678 89
imp 253 51679
imp 51680 89
imp 51681 89
imp 237 51682
imp 51683 89
imp 51684 89
all 51685
imp 51686 89
imp 51687 89
all 51688
imp 51689 89
imp 51690 89
all 51691
imp 51692 89
imp 51693 89
all 51694
imp 51695 89
= 117 44172
imp 51697 37594
imp 51698 89
imp 51699 89
imp 38388 51700
imp 51701 89
imp 51702 89
all 51703
imp 51704 89
imp 51705 89
all 51706
imp 51707 89
imp 51696 51708
all 51709
all 51710
+ 2687 897
s 51712
+ 51713 1
= 51714 302
imp 51715 89
all 51716
imp 51717 89
+ 307 51712
= 267 51719
imp 51720 89
all 51721
imp 51722 89
imp 51723 89
imp 51718 51724
imp 51725 89
imp 51726 2720
imp 51727 89
imp 292 51728
imp 276 51729
imp 1000 51730
all 51731
all 51732
all 51733
imp 51734 1179
imp 51735 89
imp 51736 89
imp 253 51737
imp 51738 89
imp 51739 89
imp 237 51740
imp 51741 89
imp 51742 89
all 51743
imp 51744 89
imp 51745 89
all 51746
imp 51747 89
imp 51748 89
all 51749
imp 51750 89
imp 51751 89
all 51752
imp 51753 89
+ 36957 1304
= 117 51755
imp 51756 44214
imp 51757 89
imp 51758 89
imp 38457 51759
imp 51760 89
imp 51761 89
all 51762
imp 51763 89
imp 51764 89
all 51765
imp 51766 89
imp 51754 51767
all 51768
all 51769
all 51770
spec 1326 267 4245
spec 51771 260 51772
spec 51711 283 51773
spec 51672 5 51774
spec 51662 1 51775
mp 51537 51776 4245
imp 1661 89
imp 35185 51778
imp 51779 89
imp 35187 89
subst 2890 117 37098 4245 18126
= 25 37329
imp 51783 89
all 51784
imp 51785 89
imp 126 25585
imp 25167 51787
imp 113 34891
imp 25581 51789
all 51790
spec 130 709 4245
spec 51791 5 51792
spec 51788 37098 51793
= 1478 295
imp 51795 89
all 51796
imp 51797 89
imp 2388 16054
imp 51799 89
imp 51800 89
imp 253 51801
imp 51802 89
imp 51803 89
imp 237 51804
imp 51805 89
imp 51806 89
all 51807
imp 51808 89
imp 51809 89
all 51810
imp 51811 89
imp 51812 89
all 51813
imp 51814 89
imp 51815 89
all 51816
imp 51817 89
imp 27219 2483
imp 51819 89
imp 51820 89
imp 2451 51821
imp 51822 89
imp 51823 89
imp 253 51824
imp 51825 89
imp 51826 89
imp 237 51827
imp 51828 89
imp 51829 89
all 51830
imp 51831 89
imp 51832 89
all 51833
imp 51834 89
imp 51835 89
all 51836
imp 51837 89
imp 51838 89
all 51839
imp 51840 89
imp 51841 25570
imp 51818 51842
imp 25559 51843
= 2729 2469
imp 51845 89
all 51846
imp 51847 89
+ 2474 896
= 17 51849
imp 51850 89
all 51851
imp 51852 89
imp 51853 89
imp 51848 51854
imp 51855 89
imp 51856 89
imp 16168 51857
imp 51858 89
imp 51859 89
imp 2788 51860
imp 51861 89
imp 51862 89
imp 253 51863
imp 51864 89
imp 51865 89
imp 237 51866
imp 51867 89
imp 51868 89
all 51869
imp 51870 89
imp 51871 89
all 51872
imp 51873 89
imp 51874 89
all 51875
imp 51876 89
imp 51877 89
all 51878
imp 51879 89
imp 37720 25588
imp 51880 51881
imp 25563 51882
all 51883
= 5298 2732
imp 51885 89
all 51886
imp 51887 89
+ 2737 1206
= 132 51889
imp 51890 89
all 51891
imp 51892 89
imp 51893 89
imp 51888 51894
imp 51895 89
imp 51896 9569
imp 51897 89
imp 51898 89
imp 3266 51899
imp 51900 89
imp 51901 89
imp 253 51902
imp 51903 89
imp 51904 89
imp 237 51905
imp 51906 89
imp 51907 89
all 51908
imp 51909 89
imp 51910 89
all 51911
imp 51912 89
imp 51913 89
all 51914
imp 51915 89
imp 51916 89
all 51917
imp 51918 89
imp 18407 25602
imp 51919 51920
imp 25577 51921
all 51922
all 51923
imp 18526 1668
imp 9737 51925
imp 25596 51926
all 51927
all 51928
all 51929
= 956 1206
imp 51931 89
all 51932
imp 51933 89
imp 9814 25612
imp 51934 51935
all 51936
all 51937
all 51938
all 51939
spec 51940 260 4245
spec 51930 283 51941
spec 51924 132 51942
spec 51884 5 51943
spec 51844 1 51944
imp 31037 89
imp 51946 34891
imp 25834 51947
spec 215 260 4245
spec 51948 267 51949
= 1478 1464
imp 51951 89
all 51952
imp 51953 89
= 1465 6
imp 51955 89
all 51956
imp 51957 89
imp 51958 25834
spec 405 260 4245
spec 51959 267 51960
mp 51954 51961 4245
mp 22767 51950 51962
mp 4000 51963 4245
mp 51798 51945 51964
mp 38339 51965 4245
mp 37454 51966 4245
mp 25555 51967 25760
intro 51968
dne 51969
mp 25156 51794 51970
spec 50306 37098 50311
mp 50304 51972 50313
+ 35834 1329
= 255 51974
imp 51975 89
all 51976
imp 51977 89
+ 117 1345
= 7 51979
imp 51980 89
all 51981
imp 51982 89
imp 51983 89
imp 51978 51984
imp 51985 89
imp 51841 51986
imp 3543 51987
= 174 898
imp 51989 89
all 51990
imp 51991 89
= 7 914
imp 51993 89
all 51994
imp 51995 89
imp 51996 89
imp 51992 51997
imp 51998 89
imp 37720 51999
imp 2672 52000
all 52001
= 174 36942
imp 52003 89
all 52004
imp 52005 89
= 7 36958
imp 52007 89
all 52008
imp 52009 89
imp 52010 89
imp 52006 52011
imp 52012 89
imp 12921 52013
imp 3155 52014
all 52015
all 52016
+ 1205 1442
= 174 52018
imp 52019 89
all 52020
imp 52021 89
= 7 1224
imp 52023 89
all 52024
imp 52025 89
imp 52026 89
imp 52022 52027
imp 52028 89
imp 12972 52029
imp 18422 52030
all 52031
all 52032
all 52033
spec 1462 293 4245
spec 52034 295 52035
spec 52017 267 52036
spec 52002 5 52037
spec 51988 1 52038
mp 37328 52039 4245
mp 37454 52040 4245
mp 37333 4245 4245
intro 52042
intro 52043
mp 37340 52041 52044
intro 52045
dne 52046
mp 37333 51973 52047
mp 51786 51971 52048
subst 25585 37098 117 51782 52049
mp 35163 4245 52050
subst 1099 17 37101 4245 9090
= 8 37334
imp 52053 89
all 52054
imp 52055 89
imp 113 25567
imp 25156 52057
spec 37249 1 37250
spec 52058 37101 52059
mp 25553 4245 4245
intro 52061
intro 52062
mp 25555 51967 52063
intro 52064
dne 52065
mp 25553 52060 52066
imp 191 113
imp 50304 52068
spec 130 1 4245
spec 129 198 52070
spec 52069 37101 52071
spec 107 1 4245
mp 107 52072 52073
mp 37338 4245 4245
intro 52075
intro 52076
mp 37340 52041 52077
intro 52078
dne 52079
mp 37338 52074 52080
mp 52056 52067 52081
subst 25567 37101 17 52052 52082
mp 35185 52051 52083
intro 52084
mp 51781 4245 52085
intro 52086
imp 2451 18257
imp 52088 89
imp 52089 89
imp 253 52090
imp 52091 89
imp 52092 89
imp 237 52093
imp 52094 89
imp 52095 89
all 52096
imp 52097 89
imp 52098 89
all 52099
imp 52100 89
imp 52101 89
all 52102
imp 52103 89
imp 52104 89
all 52105
imp 52106 89
= 260 17
imp 49385 89
imp 52108 52109
imp 52110 89
imp 51841 52111
imp 52107 52112
= 267 5
imp 52114 38276
imp 52115 89
imp 37720 52116
imp 13269 52117
all 52118
imp 3206 18471
imp 52120 89
imp 52121 89
imp 253 52122
imp 52123 89
imp 52124 89
imp 237 52125
imp 52126 89
imp 52127 89
all 52128
imp 52129 89
imp 52130 89
all 52131
imp 52132 89
imp 52133 89
all 52134
imp 52135 89
imp 52136 89
all 52137
imp 52138 89
= 295 5
imp 52140 1517
imp 52141 89
imp 18407 52142
imp 52139 52143
all 52144
all 52145
imp 10483 17621
imp 52147 89
imp 52148 89
imp 253 52149
imp 52150 89
imp 52151 89
imp 237 52152
imp 52153 89
imp 52154 89
all 52155
imp 52156 89
imp 52157 89
all 52158
imp 52159 89
imp 52160 89
all 52161
imp 52162 89
imp 52163 89
all 52164
imp 52165 89
imp 18526 1519
imp 52166 52167
all 52168
all 52169
all 52170
spec 9840 267 9912
spec 52171 283 52172
spec 52146 132 52173
spec 52119 5 52174
spec 52113 1 52175
= 2729 8829
imp 52177 89
all 52178
imp 52179 89
+ 8834 896
= 132 52181
imp 52182 89
all 52183
imp 52184 89
imp 52185 89
imp 52180 52186
imp 52187 89
= 2324 8844
imp 52189 89
all 52190
imp 52191 89
+ 8849 889
= 17 52193
imp 52194 89
all 52195
imp 52196 89
imp 52197 89
imp 52192 52198
imp 52199 89
imp 52200 89
imp 52188 52201
imp 52202 89
imp 52203 89
imp 9921 52204
imp 52205 89
imp 52206 89
imp 253 52207
imp 52208 89
imp 52209 89
imp 237 52210
imp 52211 89
imp 52212 89
all 52213
imp 52214 89
imp 52215 89
all 52216
imp 52217 89
imp 52218 89
all 52219
imp 52220 89
imp 52221 89
all 52222
imp 52223 89
subst 52224 260 267 4245 4245
mp 3752 52176 52225
mp 37454 52226 4245
mp 25346 4245 4245
intro 52228
intro 52229
mp 25349 52227 52230
intro 52231
dne 52232
subst 23575 283 5 52233 25774
subst 1665 37098 117 51782 52047
subst 1915 5 283 52234 52235
mp 35163 4245 52236
mp 25347 4245 4245
intro 52238
intro 52239
mp 25349 52227 52240
intro 52241
dne 52242
subst 3386 132 1 52243 30733
subst 191 37101 17 52052 52080
subst 1874 1 132 52244 52245
mp 35185 52237 52246
intro 52247
mp 51781 4245 52248
intro 52249
mp 4000 52087 52250
intro 52251
dne 52252
intro 52253
mp 37102 4245 4245
intro 52255
intro 52256
mp 37104 4245 52257
intro 52258
dne 52259
mp 37102 52254 52260
intro 52261
mp 37099 4245 4245
intro 52263
intro 52264
mp 37104 4245 52265
intro 52266
dne 52267
mp 37099 52262 52268
intro 52269
mp 37105 4245 4245
intro 52271
intro 52272
mp 51608 4245 52273
intro 52274
dne 52275
mp 37105 52270 52276
intro 52277
mp 37454 4245 4245
intro 52279
intro 52280
mp 51608 4245 52281
intro 52282
dne 52283
mp 37454 52278 52284
intro 52285
mp 51609 52286 4245
mp 51781 4245 52287
intro 52288
gen 52289
mp 51611 4245 52290
intro 52291
dne 52292
mp 51780 4245 52293
intro 52294
gen 52295
mp 51614 51777 52296
intro 52297
dne 52298
intro 52299
intro 52300
intro 52301
gen 52302
gen 52303
gen 52304
gen 52305
gen 52306
intro 52307
gen 52308
mp 51547 51607 52309
intro 52310
gen 52311
gen 52312
mp 1680 51513 52313
intro 52314
imp 3047 43658
imp 52316 89
imp 52317 89
imp 253 52318
imp 52319 89
imp 52320 89
imp 237 52321
imp 52322 89
imp 52323 89
all 52324
imp 52325 89
imp 52326 89
all 52327
imp 52328 89
imp 52329 89
all 52330
imp 52331 89
imp 52332 89
all 52333
imp 52334 89
imp 3102 1519
imp 52335 52336
all 52337
all 52338
all 52339
all 52340
imp 1525 52341
all 52342
imp 46467 36695
imp 52344 89
imp 52345 89
imp 253 52346
imp 52347 89
imp 52348 89
imp 237 52349
imp 52350 89
imp 52351 89
all 52352
imp 52353 89
imp 52354 89
all 52355
imp 52356 89
imp 52357 89
all 52358
imp 52359 89
imp 52360 89
all 52361
imp 52362 89
imp 46487 1519
imp 52363 52364
all 52365
all 52366
all 52367
all 52368
ind 1525
imp 36667 46439
imp 52371 89
imp 52372 89
imp 253 52373
imp 52374 89
imp 52375 89
imp 237 52376
imp 52377 89
imp 52378 89
all 52379
imp 52380 89
imp 52381 89
all 52382
imp 52383 89
imp 52384 89
all 52385
imp 52386 89
imp 52387 89
all 52388
imp 52389 89
imp 52390 46462
imp 36719 1397
imp 52392 89
imp 52393 89
imp 253 52394
imp 52395 89
imp 52396 89
imp 237 52397
imp 52398 89
imp 52399 89
all 52400
imp 52401 89
imp 52402 89
all 52403
imp 52404 89
imp 52405 89
all 52406
imp 52407 89
imp 52408 89
all 52409
imp 52410 89
imp 52411 1420
all 52412
+ 35513 1329
s 52414
+ 52415 1
= 52416 302
imp 52417 89
all 52418
imp 52419 89
+ 307 52414
= 267 52421
imp 52422 89
all 52423
imp 52424 89
imp 52425 89
imp 52420 52426
imp 52427 89
imp 52428 35545
imp 52429 89
imp 292 52430
imp 276 52431
imp 259 52432
all 52433
all 52434
all 52435
imp 52436 1397
imp 52437 89
imp 52438 89
imp 253 52439
imp 52440 89
imp 52441 89
imp 237 52442
imp 52443 89
imp 52444 89
all 52445
imp 52446 89
imp 52447 89
all 52448
imp 52449 89
imp 52450 89
all 52451
imp 52452 89
imp 52453 89
all 52454
imp 52455 89
imp 52456 1420
all 52457
all 52458
spec 1424 283 4245
spec 52459 132 52460
spec 52413 5 52461
spec 52391 1 52462
mp 46487 52463 4245
mp 1419 52464 46543
intro 52465
dne 52466
subst 1119 5 51 52467 26318
imp 36667 36734
imp 52469 89
imp 52470 89
imp 253 52471
imp 52472 89
imp 52473 89
imp 237 52474
imp 52475 89
imp 52476 89
all 52477
imp 52478 89
imp 52479 89
all 52480
imp 52481 89
imp 52482 89
all 52483
imp 52484 89
imp 52485 89
all 52486
imp 52487 89
imp 52488 36757
spec 52413 117 52461
spec 52489 17 52490
mp 52363 52491 4245
mp 36663 52492 36863
intro 52493
dne 52494
subst 25347 51 5 52468 52495
mp 1515 4245 52496
mp 1419 52464 46551
intro 52498
dne 52499
subst 26207 1 0 52500 26216
mp 36663 52492 33898
intro 52502
dne 52503
subst 25320 0 1 52501 52504
mp 1516 52497 52505
intro 52506
intro 52507
intro 52508
gen 52509
gen 52510
gen 52511
gen 52512
mp 52369 52370 52513
= 283 37036
= 132 37038
imp 52516 89
imp 52515 52517
imp 52518 89
imp 52519 89
imp 36547 52520
imp 52521 89
imp 52522 89
all 52523
imp 52524 89
imp 52525 89
all 52526
imp 35467 44127
imp 52528 89
imp 52529 89
imp 253 52530
imp 52531 89
imp 52532 89
imp 237 52533
imp 52534 89
imp 52535 89
all 52536
imp 52537 89
imp 52538 89
all 52539
imp 52540 89
imp 52541 89
all 52542
imp 52543 89
imp 52544 89
all 52545
imp 52546 89
= 260 37098
imp 52548 37103
imp 52549 89
imp 52550 89
imp 37454 52551
imp 52552 89
imp 52553 89
all 52554
imp 52555 89
imp 52556 89
all 52557
imp 52558 89
imp 52547 52559
spec 37482 117 37612
spec 52560 17 52561
mp 52335 52562 4245
= 283 117
imp 25319 89
imp 52564 52565
imp 52566 89
= 283 37468
= 132 37207
imp 52569 89
imp 52568 52570
imp 52571 89
imp 52572 89
imp 2506 52573
imp 52574 89
imp 52575 89
all 52576
imp 52577 89
imp 52578 89
all 52579
= 1465 33266
imp 52581 89
all 52582
imp 52583 89
+ 33271 295
= 132 52585
imp 52586 89
all 52587
imp 52588 89
imp 52589 89
imp 52584 52590
imp 52591 89
= 1478 33281
imp 52593 89
all 52594
imp 52595 89
+ 33286 267
= 17 52597
imp 52598 89
all 52599
imp 52600 89
imp 52601 89
imp 52596 52602
imp 52603 89
imp 52604 89
imp 52592 52605
imp 52606 89
imp 52607 89
imp 35577 52608
imp 52609 89
imp 52610 89
imp 253 52611
imp 52612 89
imp 52613 89
imp 237 52614
imp 52615 89
imp 52616 89
all 52617
imp 52618 89
imp 52619 89
all 52620
imp 52621 89
imp 52622 89
all 52623
imp 52624 89
imp 52625 89
all 52626
imp 52627 89
= 2341 35643
imp 52629 89
all 52630
imp 52631 89
+ 35648 293
= 132 52633
imp 52634 89
all 52635
imp 52636 89
imp 52637 89
imp 52632 52638
imp 52639 89
imp 52640 35672
imp 52641 89
imp 52642 89
imp 35640 52643
imp 52644 89
imp 52645 89
imp 253 52646
imp 52647 89
imp 52648 89
imp 237 52649
imp 52650 89
imp 52651 89
all 52652
imp 52653 89
imp 52654 89
all 52655
imp 52656 89
imp 52657 89
all 52658
imp 52659 89
imp 52660 89
all 52661
imp 52662 89
= 260 37527
imp 52664 37531
imp 52665 89
imp 52666 89
imp 37720 52667
imp 52668 89
imp 52669 89
all 52670
imp 52671 89
imp 52672 89
all 52673
imp 52674 89
imp 52663 52675
imp 18407 51700
imp 52677 89
imp 52678 89
all 52679
imp 52680 89
imp 52681 89
all 52682
imp 52683 89
imp 35770 52684
all 52685
imp 1000 2724
all 52687
all 52688
all 52689
imp 52690 1179
imp 52691 89
imp 52692 89
imp 253 52693
imp 52694 89
imp 52695 89
imp 237 52696
imp 52697 89
imp 52698 89
all 52699
imp 52700 89
imp 52701 89
all 52702
imp 52703 89
imp 52704 89
all 52705
imp 52706 89
imp 52707 89
all 52708
imp 52709 89
imp 37773 44217
imp 52711 89
imp 52712 89
all 52713
imp 52714 89
imp 52715 89
all 52716
imp 52717 89
imp 52710 52718
all 52719
all 52720
+ 3165 897
s 52722
+ 52723 1
= 52724 302
imp 52725 89
all 52726
imp 52727 89
+ 307 52722
= 267 52729
imp 52730 89
all 52731
imp 52732 89
imp 52733 89
imp 52728 52734
imp 52735 89
imp 52736 3198
imp 52737 89
imp 292 52738
imp 276 52739
imp 1000 52740
all 52741
all 52742
all 52743
imp 52744 1179
imp 52745 89
imp 52746 89
imp 253 52747
imp 52748 89
imp 52749 89
imp 237 52750
imp 52751 89
imp 52752 89
all 52753
imp 52754 89
imp 52755 89
all 52756
imp 52757 89
imp 52758 89
all 52759
imp 52760 89
imp 52761 89
all 52762
imp 52763 89
+ 1223 1304
= 117 52765
imp 52766 44257
imp 52767 89
imp 52768 89
imp 37842 52769
imp 52770 89
imp 52771 89
all 52772
imp 52773 89
imp 52774 89
all 52775
imp 52776 89
imp 52764 52777
all 52778
all 52779
all 52780
spec 1326 295 4245
spec 52781 267 52782
spec 52721 260 52783
spec 52686 117 52784
spec 52676 17 52785
mp 52628 52786 4245
= 260 132
imp 52564 89
imp 52788 52789
imp 52790 89
= 267 283
imp 52788 89
imp 52792 52793
imp 52794 89
+ 39508 40908
= 52796 1
subst 23575 283 37468 4245 25774
+ 12260 40908
= 52799 1330
spec 25408 117 4245
spec 25383 17 52801
spec 25353 5 52802
spec 25325 1 52803
mp 25282 52804 4245
mp 2506 52805 4245
mp 1518 52806 25541
intro 52807
dne 52808
subst 2890 117 5 52809 18126
+ 1328 7491
= 52811 1330
mp 1516 4245 4245
intro 52813
intro 52814
mp 1518 52806 52815
intro 52816
dne 52817
subst 1099 17 1 52818 9090
refl 37468
law 52820
subst 52812 1 17 52819 52821
subst 52800 5 117 52810 52822
subst 52797 37468 283 52798 52823
subst 19178 35773 283 52824 4245
mp 52792 4245 52825
+ 132 35834
= 52827 1
subst 3386 132 37207 4245 30733
+ 1 35834
= 52830 1346
+ 17 12260
= 52832 1346
refl 37207
law 52834
subst 52833 1 17 52819 52835
subst 52831 5 117 52810 52836
subst 52828 37207 132 52829 52837
subst 31037 35776 132 52838 4245
mp 52788 52826 52839
intro 52840
intro 52841
mp 52569 4245 4245
intro 52843
intro 52844
mp 52571 4245 52845
intro 52846
dne 52847
mp 52569 52842 52848
intro 52849
mp 52568 4245 4245
intro 52851
intro 52852
mp 52571 4245 52853
intro 52854
dne 52855
mp 52568 52850 52856
intro 52857
mp 52572 4245 4245
intro 52859
intro 52860
mp 52574 4245 52861
intro 52862
dne 52863
mp 52572 52858 52864
intro 52865
mp 2506 4245 4245
intro 52867
intro 52868
mp 52574 4245 52869
intro 52870
dne 52871
mp 2506 52866 52872
intro 52873
mp 52575 52874 4245
mp 52795 4245 52875
intro 52876
gen 52877
mp 52577 4245 52878
intro 52879
dne 52880
mp 52791 4245 52881
intro 52882
gen 52883
mp 52580 52787 52884
intro 52885
dne 52886
intro 52887
mp 52516 4245 4245
intro 52889
intro 52890
mp 52518 4245 52891
intro 52892
dne 52893
mp 52516 52888 52894
intro 52895
mp 52515 4245 4245
intro 52897
intro 52898
mp 52518 4245 52899
intro 52900
dne 52901
mp 52515 52896 52902
intro 52903
mp 52519 4245 4245
intro 52905
intro 52906
mp 52521 4245 52907
intro 52908
dne 52909
mp 52519 52904 52910
intro 52911
mp 52521 4245 37919
intro 52913
dne 52914
mp 36547 52912 52915
intro 52916
mp 52522 52917 4245
mp 52567 4245 52918
intro 52919
gen 52920
mp 52524 4245 52921
intro 52922
dne 52923
mp 49360 4245 52924
intro 52925
gen 52926
mp 52527 52563 52927
intro 52928
dne 52929
intro 52930
intro 52931
gen 52932
gen 52933
gen 52934
gen 52935
intro 52936
gen 52937
mp 52343 52514 52938
gen 52939
gen 52940
mp 1528 52315 52941
intro 52942
= 32498 1443
imp 52944 89
all 52945
imp 52946 89
= 174 32497
imp 52948 89
all 52949
imp 52950 89
= 255 32507
imp 52952 89
all 52953
imp 52954 89
imp 32516 1665
imp 52955 52956
+ 21401 391
spec 30757 32519 30758
spec 52957 52958 52959
+ 1997 1
= 52961 32497
imp 52962 89
all 52963
imp 52964 89
= 174 1997
imp 52966 89
all 52967
imp 52968 89
= 255 4865
imp 52970 89
all 52971
imp 52972 89
+ 4865 1
= 52974 5
imp 52975 89
all 52976
imp 52977 89
imp 52978 1665
imp 52973 52979
spec 30757 21385 30758
spec 52980 32519 52981
= 6 21385
= 173 1
imp 52984 1665
spec 115 6 4245
spec 52985 21385 52986
= 1 1997
subst 52988 21385 4941 22231 43309
= 1997 1
s 50591
s 26338
= 52992 198
refl 52991
law 52994
subst 52993 50591 5 50594 52995
addS 5 0
law 52997
subst 52990 52991 6 52996 52998
subst 52988 21385 6 52999 43309
subst 52984 21385 4941 22231 53000
subst 52984 4941 21385 52989 53001
mp 52983 52987 53002
mp 52969 52982 53003
= 32498 32497
imp 53005 89
all 53006
imp 53007 89
= 52974 32507
imp 53009 89
all 53010
imp 53011 89
imp 32516 52978
imp 53012 53013
+ 4870 1
= 53015 17
imp 53016 89
all 53017
imp 53018 89
= 53015 5
imp 53020 89
all 53021
imp 53022 89
imp 113 53023
imp 53019 53024
all 53025
spec 130 21385 4245
spec 53026 32519 53027
spec 53014 32519 53028
= 52974 140
imp 53030 89
all 53031
imp 53032 89
imp 382 53033
imp 50363 53034
= 139 9197
imp 53036 89
all 53037
imp 53038 89
imp 113 53039
imp 36046 53040
all 53041
= 50375 140
imp 53043 89
all 53044
imp 53045 89
imp 113 53046
imp 36498 53047
all 53048
all 53049
spec 149 5 4245
spec 53050 5 53051
spec 53042 51 53052
spec 53035 5 53053
mp 33605 53054 33636
imp 5450 36977
all 53056
all 53057
all 53058
imp 53059 7905
imp 53060 89
imp 53061 89
imp 253 53062
imp 53063 89
imp 53064 89
imp 237 53065
imp 53066 89
imp 53067 89
all 53068
imp 53069 89
imp 53070 89
all 53071
imp 53072 89
imp 53073 89
all 53074
imp 53075 89
imp 53076 89
all 53077
imp 53078 89
imp 53079 641
imp 1302 378
all 53081
imp 893 1571
all 53083
all 53084
all 53085
imp 53086 975
imp 53087 89
imp 53088 89
imp 253 53089
imp 53090 89
imp 53091 89
imp 237 53092
imp 53093 89
imp 53094 89
all 53095
imp 53096 89
imp 53097 89
all 53098
imp 53099 89
imp 53100 89
all 53101
imp 53102 89
imp 53103 89
all 53104
imp 53105 89
imp 53106 378
all 53107
all 53108
= 222 260
imp 53110 89
all 53111
imp 53112 89
imp 893 37136
all 53114
all 53115
all 53116
imp 53117 975
imp 53118 89
imp 53119 89
imp 253 53120
imp 53121 89
imp 53122 89
imp 237 53123
imp 53124 89
imp 53125 89
all 53126
imp 53127 89
imp 53128 89
all 53129
imp 53130 89
imp 53131 89
all 53132
imp 53133 89
imp 53134 89
all 53135
imp 53136 89
imp 53137 378
all 53138
all 53139
all 53140
imp 53113 53141
spec 1435 132 4245
spec 53142 117 53143
mp 1440 53144 4245
spec 53109 17 53145
spec 53082 5 53146
spec 53080 1 53147
mp 995 53148 4245
mp 378 53055 53149
mp 52965 53029 53150
= 32519 32519
spec 32939 32519 32940
refl 32519
law 53154
mp 53152 53153 53155
mp 53008 53151 53156
mp 52965 53004 53157
mp 52951 52960 53158
+ 1441 1
= 53160 1443
imp 53161 89
all 53162
imp 53163 89
= 32498 1441
imp 53165 89
all 53166
imp 53167 89
= 32512 3103
imp 53169 89
all 53170
imp 53171 89
= 42100 5
imp 53173 89
all 53174
imp 53175 89
imp 53176 32516
imp 53172 53177
+ 43267 1
= 53179 17
imp 53180 89
all 53181
imp 53182 89
= 53179 5
imp 53184 89
all 53185
imp 53186 89
imp 113 53187
imp 53183 53188
all 53189
spec 130 32519 4245
spec 53190 21401 53191
spec 53178 52958 53192
* 17 221
+ 53194 1
= 53195 1441
imp 53196 89
all 53197
imp 53198 89
= 32498 53194
imp 53200 89
all 53201
imp 53202 89
* 117 221
= 32512 53204
imp 53205 89
all 53206
imp 53207 89
+ 53204 1
= 53209 5
imp 53210 89
all 53211
imp 53212 89
imp 53213 32516
imp 53208 53214
* 5 221
spec 53190 53216 53191
spec 53215 21401 53217
= 32519 53216
spec 32939 53216 32940
= 1 53194
= 53194 1
* 5 4896
* 17 4896
= 53224 1
+ 39403 39403
+ 47935 47935
= 53227 1
+ 5 39403
+ 17 47935
= 53230 25
spec 53 5 4245
refl 53229
law 53233
subst 53231 39403 5 53232 53234
+ 1 47935
= 53227 53236
refl 53226
law 53238
subst 53237 39403 5 53232 53239
subst 53228 53229 32519 53235 53240
* 17 238
+ 47935 70
= 53242 53243
spec 47111 51 47112
spec 53244 51 53245
subst 53225 53226 32519 53241 53246
= 53194 70
refl 53216
law 53249
subst 53248 221 4896 5057 53250
subst 53222 53223 32519 53247 53251
subst 53221 53216 32519 53252 53250
mp 53219 53220 53253
mp 53203 53218 53254
= 53160 1441
imp 53256 89
all 53257
imp 53258 89
= 53209 3103
imp 53260 89
all 53261
imp 53262 89
imp 53176 53213
imp 53263 53264
* 132 221
+ 53266 1
= 53267 17
imp 53268 89
all 53269
imp 53270 89
= 53267 5
imp 53272 89
all 53273
imp 53274 89
imp 113 53275
imp 53271 53276
all 53277
spec 130 53216 4245
spec 53278 21401 53279
spec 53265 21401 53280
= 53209 153
imp 53282 89
all 53283
imp 53284 89
imp 18072 53285
imp 50363 53286
= 152 1442
imp 53288 89
all 53289
imp 53290 89
imp 113 53291
imp 36046 53292
all 53293
= 48983 153
imp 53295 89
all 53296
imp 53297 89
imp 113 53298
imp 36498 53299
all 53300
all 53301
spec 162 5 4245
spec 53302 5 53303
spec 53294 221 53304
spec 53287 132 53305
mp 33605 53306 33636
mp 1440 53307 4245
mp 53199 53281 53308
= 21401 21401
= 1441 1
imp 53311 53176
spec 115 21401 4245
spec 53312 21401 53313
refl 21401
law 53315
mp 53310 53314 53316
mp 53259 53309 53317
mp 53199 53255 53318
mp 53168 53193 53319
+ 1441 0
+ 53321 1
= 53322 1443
imp 53323 89
all 53324
imp 53325 89
= 53160 53321
imp 53327 89
all 53328
imp 53329 89
= 42100 36140
imp 53331 89
all 53332
imp 53333 89
+ 36140 1
= 53335 5
imp 53336 89
all 53337
imp 53338 89
imp 53339 53176
imp 53334 53340
= 36131 17
imp 53342 89
all 53343
imp 53344 89
= 36131 5
imp 53346 89
all 53347
imp 53348 89
imp 113 53349
imp 53345 53350
all 53351
+ 21401 0
spec 130 21401 4245
spec 53352 53353 53354
spec 53341 52958 53355
= 21401 53353
spec 53312 53353 53313
= 1 53321
add0 21401
law 53360
refl 53353
law 53362
subst 53359 53353 21401 53361 53363
mp 53357 53358 53364
mp 53330 53356 53365
+ 1443 1
= 53367 1443
imp 53368 89
all 53369
imp 53370 89
= 53335 3105
imp 53372 89
all 53373
imp 53374 89
+ 3105 1
= 53376 5
imp 53377 89
all 53378
imp 53379 89
imp 53380 53339
imp 53375 53381
+ 36142 1
= 53383 17
imp 53384 89
all 53385
imp 53386 89
= 53383 5
imp 53388 89
all 53389
imp 53390 89
imp 113 53391
imp 53387 53392
all 53393
spec 130 53353 4245
spec 53394 52958 53395
spec 53382 52958 53396
= 2 1442
imp 53398 89
all 53399
imp 53400 89
= 42100 3103
imp 53402 89
all 53403
imp 53404 89
+ 3103 5
= 53335 53406
imp 53407 89
all 53408
imp 53409 89
imp 102 53410
imp 53405 53411
+ 35503 17
+ 53413 1
+ 35503 5
= 53414 53415
imp 53416 89
all 53417
imp 53418 89
imp 113 53419
imp 36197 53420
all 53421
= 36198 117
imp 53423 89
all 53424
imp 53425 89
+ 35598 17
+ 53427 1
= 53428 140
imp 53429 89
all 53430
imp 53431 89
imp 113 53432
imp 53426 53433
all 53434
all 53435
spec 149 21401 4245
spec 53436 21401 53437
spec 53422 0 53438
spec 53412 391 53439
spec 97 21401 4245
mp 53259 53440 53441
spec 102 391 4245
mp 53401 53442 53443
mp 53326 53397 53444
= 52958 52958
= 1443 1
imp 53447 53380
spec 115 52958 4245
spec 53448 52958 53449
refl 52958
law 53451
mp 53446 53450 53452
mp 53371 53445 53453
mp 53326 53366 53454
mp 53164 53320 53455
mp 52947 53159 53456
mp 1447 4245 53457
= 4990 1449
imp 53459 89
all 53460
imp 53461 89
= 7 4941
imp 53463 89
all 53464
imp 53465 89
= 174 22207
imp 53467 89
all 53468
imp 53469 89
+ 22207 1
= 53471 5
imp 53472 89
all 53473
imp 53474 89
imp 53475 191
imp 53470 53476
+ 5 5193
spec 50231 238 50232
spec 53477 53478 53479
= 198 238
= 6 1
imp 53482 191
spec 115 198 4245
spec 53483 238 53484
spec 15 1 4245
spec 14 51 53486
= 1 21385
= 21385 1
s 39414
= 52991 198
refl 53490
law 53492
subst 53491 39414 1 39416 53493
addS 1 0
law 53495
subst 53489 53490 198 53494 53496
refl 2018
law 53498
subst 53488 2018 198 53497 53499
subst 53482 2018 238 53487 53500
mp 53481 53485 53501
mp 53466 53480 53502
+ 1449 1
= 53504 1449
imp 53505 89
all 53506
imp 53507 89
= 53471 3108
imp 53509 89
all 53510
imp 53511 89
+ 3108 1
= 53513 5
imp 53514 89
all 53515
imp 53516 89
imp 53517 53475
imp 53512 53518
+ 4619 1
= 53520 17
imp 53521 89
all 53522
imp 53523 89
= 53520 5
imp 53525 89
all 53526
imp 53527 89
imp 113 53528
imp 53524 53529
all 53530
spec 130 238 4245
spec 53531 53478 53532
spec 53519 53478 53533
= 8 1448
imp 53535 89
all 53536
imp 53537 89
= 53471 140
imp 53539 89
all 53540
imp 53541 89
imp 113 53542
imp 641 53543
= 53471 9197
imp 53545 89
all 53546
imp 53547 89
imp 113 53548
imp 511 53549
all 53550
all 53544
all 53552
spec 149 51 4245
spec 53553 5 53554
spec 53551 1 53555
spec 53544 5193 53556
mp 378 53557 53149
+ 39403 1
= 53559 1448
imp 53560 89
all 53561
imp 53562 89
= 8 39403
imp 53564 89
all 53565
imp 53566 89
= 25 47935
imp 53568 89
all 53569
imp 53570 89
+ 47935 1
= 53572 5
imp 53573 89
all 53574
imp 53575 89
imp 53576 113
imp 53571 53577
spec 129 52 52070
spec 53578 5193 53579
= 1 52
spec 115 1 4245
spec 114 52 53582
= 1 39403
refl 52
law 53585
subst 53584 52 1 39408 53586
mp 53581 53583 53587
mp 53567 53580 53588
+ 1448 1
= 53590 1448
imp 53591 89
all 53592
imp 53593 89
= 53572 3107
imp 53595 89
all 53596
imp 53597 89
= 22111 5
imp 53599 89
all 53600
imp 53601 89
imp 53602 53576
imp 53598 53603
+ 47937 1
= 53605 17
imp 53606 89
all 53607
imp 53608 89
= 53605 5
imp 53610 89
all 53611
imp 53612 89
imp 113 53613
imp 53609 53614
all 53615
spec 130 52 4245
spec 53616 5193 53617
spec 53604 5193 53618
= 53572 69
imp 53620 89
all 53621
imp 53622 89
imp 382 53623
imp 33605 53624
= 1875 153
imp 53626 89
all 53627
imp 53628 89
imp 113 53629
imp 50363 53630
all 53631
spec 162 1 4245
spec 161 1 53633
spec 53632 51 53634
spec 53625 132 53635
mp 97 53636 39353
imp 18072 382
imp 16776 53638
spec 4306 221 4307
spec 53639 132 53640
mp 16776 53641 16805
mp 1440 53642 4245
mp 3491 53637 53643
mp 53563 53619 53644
= 5193 5193
= 1448 1
imp 53647 53602
spec 115 5193 4245
spec 53648 5193 53649
refl 5193
law 53651
mp 53646 53650 53652
mp 53594 53645 53653
mp 53563 53589 53654
mp 53538 53558 53655
mp 53462 53534 53656
= 53478 53478
= 1449 1
imp 53659 53517
spec 115 53478 4245
spec 53660 53478 53661
refl 53478
law 53663
mp 53658 53662 53664
mp 53508 53657 53665
mp 53462 53503 53666
mp 1453 53458 53667
intro 53668
intro 53669
intro 53670
gen 53671
gen 53672
gen 53673
gen 53674
gen 53675
mp 1463 52943 53676
intro 53677
imp 1199 378
all 53679
all 53680
imp 1432 53681
all 53682
imp 1417 378
all 53684
all 53685
ind 1432
spec 373 0 4245
subst 382 51 5 46547 53688
intro 53689
gen 53690
gen 53691
mp 53686 53687 53692
+ 21502 1
= 53694 37289
imp 53695 89
all 53696
imp 53697 89
= 238 21502
imp 53699 89
all 53700
imp 53701 89
= 238 21516
imp 53703 89
all 53704
imp 53705 89
= 49938 5
imp 53707 89
all 53708
imp 53709 89
imp 53710 382
imp 53706 53711
spec 4306 1303 4307
spec 53712 1305 53713
= 238 153
imp 53715 89
all 53716
imp 53717 89
imp 382 53718
imp 641 53719
spec 389 5 4245
spec 53720 260 53721
imp 37282 641
imp 36547 378
all 53724
spec 53725 5 4245
spec 53723 1 53726
mp 1302 53727 4245
mp 378 53722 53728
= 238 51
imp 53730 89
all 53731
imp 53732 89
imp 382 382
imp 53733 53734
spec 4306 51 4307
spec 53735 260 53736
mp 53733 53737 53688
spec 53639 260 53640
mp 16776 53739 16805
mp 3132 53740 4245
mp 2895 53738 53741
mp 2895 53729 53742
mp 53702 53714 53743
+ 21502 0
+ 53745 1
= 53746 37289
imp 53747 89
all 53748
imp 53749 89
= 53694 53745
imp 53751 89
all 53752
imp 53753 89
+ 21516 0
= 49938 53755
imp 53756 89
all 53757
imp 53758 89
+ 53755 1
= 53760 5
imp 53761 89
all 53762
imp 53763 89
imp 53764 53710
imp 53759 53765
= 49942 17
imp 53767 89
all 53768
imp 53769 89
= 49942 5
imp 53771 89
all 53772
imp 53773 89
imp 113 53774
imp 53770 53775
all 53776
+ 1303 0
spec 130 1303 4245
spec 53777 53778 53779
spec 53766 1305 53780
= 1303 53778
= 21502 1
imp 53783 53710
spec 115 1303 4245
spec 53784 53778 53785
= 1 53745
add0 1303
law 53788
refl 53778
law 53790
subst 53787 53778 1303 53789 53791
mp 53782 53786 53792
mp 53754 53781 53793
+ 37289 1
= 53795 37289
imp 53796 89
all 53797
imp 53798 89
+ 21516 21774
= 53760 53800
imp 53801 89
all 53802
imp 53803 89
+ 53800 1
= 53805 5
imp 53806 89
all 53807
imp 53808 89
imp 53809 53764
imp 53804 53810
+ 41320 0
+ 53812 1
= 53813 17
imp 53814 89
all 53815
imp 53816 89
= 53813 5
imp 53818 89
all 53819
imp 53820 89
imp 113 53821
imp 53817 53822
all 53823
spec 130 53778 4245
spec 53824 1305 53825
spec 53811 1305 53826
= 2 3517
imp 53828 89
all 53829
imp 53830 89
= 53694 21502
imp 53832 89
all 53833
imp 53834 89
= 49938 21516
imp 53836 89
all 53837
imp 53838 89
+ 21516 5
= 53760 53840
imp 53841 89
all 53842
imp 53843 89
imp 102 53844
imp 53839 53845
= 49942 41320
imp 53847 89
all 53848
imp 53849 89
+ 41320 17
+ 53851 1
= 53852 49959
imp 53853 89
all 53854
imp 53855 89
imp 113 53856
imp 53850 53857
all 53858
+ 41331 1
= 53860 117
imp 53861 89
all 53862
imp 53863 89
+ 41331 17
+ 53865 1
= 53866 140
imp 53867 89
all 53868
imp 53869 89
imp 113 53870
imp 53864 53871
all 53872
all 53873
spec 149 1303 4245
spec 53874 1303 53875
spec 53859 0 53876
spec 53846 1304 53877
spec 97 1303 4245
mp 53835 53878 53879
spec 102 1304 4245
mp 53831 53880 53881
mp 53750 53827 53882
= 1305 1305
= 37289 1
imp 53885 53809
spec 115 1305 4245
spec 53886 1305 53887
refl 1305
law 53889
mp 53884 53888 53890
mp 53799 53883 53891
mp 53750 53794 53892
mp 53698 53744 53893
subst 382 1305 117 46594 53894
intro 53895
mp 1309 53896 37384
intro 53897
mp 1306 53898 37392
intro 53899
mp 1312 53900 37400
intro 53901
mp 1302 53902 37408
intro 53903
mp 1315 53904 4245
mp 511 4245 53905
intro 53906
gen 53907
mp 1317 4245 53908
intro 53909
dne 53910
mp 641 4245 53911
intro 53912
gen 53913
mp 1320 37230 53914
intro 53915
dne 53916
intro 53917
gen 53918
gen 53919
intro 53920
gen 53921
mp 53683 53693 53922
intro 53923
gen 53924
gen 53925
mp 1436 53678 53926
intro 53927
imp 1118 89
imp 46460 53929
imp 53930 89
imp 36663 89
imp 36755 33815
imp 53933 89
= 283 51
imp 53935 3137
imp 53936 89
s 43272
= 1478 53938
imp 53939 89
all 53940
imp 53941 89
* 1 53938
+ 53943 267
= 283 53944
imp 53945 89
all 53946
imp 53947 89
imp 53948 89
imp 53942 53949
imp 53950 89
= 7 53938
imp 53952 89
all 53953
imp 53954 89
+ 53943 5
= 283 53956
imp 53957 89
all 53958
imp 53959 89
imp 53960 89
imp 53955 53961
imp 53962 89
imp 53963 25168
imp 53951 53964
s 22212
= 174 53966
imp 53967 89
all 53968
imp 53969 89
* 1 53966
+ 53971 17
= 260 53972
imp 53973 89
all 53974
imp 53975 89
imp 53976 89
imp 53970 53977
imp 53978 89
= 7 53966
imp 53980 89
all 53981
imp 53982 89
+ 53971 5
= 260 53984
imp 53985 89
all 53986
imp 53987 89
imp 53988 89
imp 53983 53989
imp 53990 89
imp 53991 109
imp 53979 53992
all 53993
= 7 262
imp 53995 89
all 53996
imp 53997 89
+ 268 5
= 267 53999
imp 54000 89
all 54001
imp 54002 89
imp 54003 89
imp 53998 54004
imp 54005 89
imp 54006 109
imp 276 54007
all 54008
all 54009
= 295 610
imp 54011 89
all 54012
imp 54013 89
imp 54014 89
imp 609 54015
imp 54016 89
= 295 285
imp 54018 89
all 54019
imp 54020 89
imp 54021 89
imp 282 54022
imp 54023 89
imp 54024 109
imp 54017 54025
all 54026
all 54027
all 54028
spec 764 117 4245
spec 54029 17 54030
spec 54010 0 54031
spec 53994 283 54032
spec 53965 51 54033
mp 1381 54034 4245
mp 237 54035 4245
mp 53935 4245 54036
s 16784
= 939 54038
imp 54039 89
all 54040
imp 54041 89
* 1 54038
+ 54043 260
= 117 54044
imp 54045 89
all 54046
imp 54047 89
imp 54048 89
imp 54042 54049
imp 54050 89
= 7 54038
imp 54052 89
all 54053
imp 54054 89
+ 54043 5
= 117 54056
imp 54057 89
all 54058
imp 54059 89
imp 54060 89
imp 54055 54061
imp 54062 89
imp 54063 49385
imp 54051 54064
= 174 224
imp 54066 89
all 54067
imp 54068 89
+ 229 17
= 132 54070
imp 54071 89
all 54072
imp 54073 89
imp 54074 89
imp 54069 54075
imp 54076 89
= 7 224
imp 54078 89
all 54079
imp 54080 89
+ 229 5
= 132 54082
imp 54083 89
all 54084
imp 54085 89
imp 54086 89
imp 54081 54087
imp 54088 89
imp 54089 109
imp 54077 54090
all 54091
= 260 610
imp 54093 89
all 54094
imp 54095 89
imp 54096 89
imp 609 54097
imp 54098 89
= 260 285
imp 54100 89
all 54101
imp 54102 89
imp 54103 89
imp 282 54104
imp 54105 89
imp 54106 109
imp 54099 54107
all 54108
all 54109
all 54110
spec 764 5 4245
spec 54111 1 54112
spec 762 0 54113
spec 54092 132 54114
spec 54065 0 54115
mp 1393 54116 4245
mp 253 54117 4245
mp 3136 54037 54118
intro 54119
intro 54120
mp 1393 4245 4245
intro 54122
intro 54123
mp 1395 4245 54124
intro 54125
dne 54126
mp 1393 54121 54127
intro 54128
mp 1381 4245 4245
intro 54130
intro 54131
mp 1395 4245 54132
intro 54133
dne 54134
mp 1381 54129 54135
intro 54136
mp 1396 4245 4245
intro 54138
intro 54139
mp 1398 4245 54140
intro 54141
dne 54142
mp 1396 54137 54143
intro 54144
mp 1369 4245 4245
intro 54146
intro 54147
mp 1398 4245 54148
intro 54149
dne 54150
mp 1369 54145 54151
intro 54152
mp 1399 4245 4245
intro 54154
intro 54155
mp 1401 4245 54156
intro 54157
dne 54158
mp 1399 54153 54159
intro 54160
mp 253 4245 4245
intro 54162
intro 54163
mp 1401 4245 54164
intro 54165
dne 54166
mp 253 54161 54167
intro 54168
mp 1402 4245 4245
intro 54170
intro 54171
mp 1404 4245 54172
intro 54173
dne 54174
mp 1402 54169 54175
intro 54176
mp 237 4245 4245
intro 54178
intro 54179
mp 1404 4245 54180
intro 54181
dne 54182
mp 237 54177 54183
intro 54184
mp 1405 54185 4245
mp 53937 4245 54186
intro 54187
gen 54188
mp 1407 4245 54189
intro 54190
dne 54191
mp 53934 4245 54192
intro 54193
gen 54194
mp 1410 4245 54195
intro 54196
dne 54197
mp 53932 4245 54198
intro 54199
gen 54200
mp 1413 4245 54201
intro 54202
dne 54203
mp 53931 4245 54204
intro 54205
gen 54206
mp 1416 4245 54207
intro 54208
dne 54209
intro 54210
gen 54211
gen 54212
gen 54213
gen 54214
mp 1425 53928 54215
intro 54216
= 117 37020
imp 54218 89
imp 37019 54219
imp 54220 89
imp 54221 89
imp 1657 54222
imp 54223 89
imp 54224 89
all 54225
imp 54226 89
imp 54227 89
all 54228
imp 54229 89
imp 52527 89
= 283 37101
imp 54232 89
imp 52548 54233
imp 54234 89
imp 54235 89
imp 37454 54236
imp 54237 89
imp 54238 89
all 54239
imp 54240 89
imp 54241 89
all 54242
imp 54243 89
= 267 37468
= 260 37207
imp 54246 89
imp 54245 54247
imp 54248 89
imp 54249 89
imp 2506 54250
imp 54251 89
imp 54252 89
all 54253
imp 54254 89
imp 54255 89
all 54256
imp 54257 89
* 1464 132
s 54259
= 7 54260
imp 54261 89
all 54262
imp 54263 89
* 1 54260
+ 54265 5
= 283 54266
imp 54267 89
all 54268
imp 54269 89
imp 54270 89
imp 54264 54271
imp 54272 89
imp 54273 89
all 54274
= 7 532
imp 54276 89
all 54277
imp 54278 89
* 1 532
+ 54280 5
= 260 54281
imp 54282 89
all 54283
imp 54284 89
imp 54285 89
imp 54279 54286
imp 54287 89
imp 54288 89
all 54289
imp 54290 89
= 267 470
imp 54292 89
all 54293
imp 54294 89
imp 54295 89
imp 459 54296
imp 54297 89
imp 54298 89
all 54299
imp 54300 89
all 54301
spec 487 117 4245
spec 54302 17 54303
spec 54291 260 54304
= 295 37527
= 267 37529
imp 54307 89
imp 54306 54308
imp 54309 89
imp 54310 89
imp 37720 54311
imp 54312 89
imp 54313 89
all 54314
imp 54315 89
imp 54316 89
all 54317
imp 54318 89
= 7 1250
imp 54320 89
all 54321
imp 54322 89
+ 1255 5
= 132 54324
imp 54325 89
all 54326
imp 54327 89
imp 54328 89
imp 54323 54329
imp 54330 89
imp 54331 89
all 54332
imp 878 89
all 54334
imp 54335 89
= 260 470
imp 54337 89
all 54338
imp 54339 89
imp 54340 89
imp 459 54341
imp 54342 89
imp 54343 89
all 54344
imp 54345 89
all 54346
spec 487 17 4245
spec 54347 5 54348
spec 54336 267 54349
= 293 44172
= 295 37592
imp 54352 89
imp 54351 54353
imp 54354 89
imp 54355 89
imp 18407 54356
imp 54357 89
imp 54358 89
all 54359
imp 54360 89
imp 54361 89
all 54362
imp 54363 89
= 295 52811
= 267 52832
imp 54366 89
imp 54365 54367
imp 54368 89
imp 54369 89
imp 18312 54370
imp 54371 89
imp 54372 89
all 54373
imp 54374 89
spec 54362 5 4245
spec 54373 1 4245
= 293 230
imp 54378 89
all 54379
imp 54380 89
imp 54381 89
imp 228 54382
imp 54383 89
= 894 269
imp 54385 89
all 54386
imp 54387 89
imp 54388 89
imp 266 54389
imp 54390 89
= 894 2041
imp 54392 89
all 54393
imp 54394 89
imp 54395 89
imp 2040 54396
imp 54397 89
imp 54398 2065
imp 54399 89
imp 292 54400
imp 54391 54401
imp 2384 54402
all 54403
all 54404
all 54405
= 956 2391
imp 54407 89
all 54408
imp 54409 89
+ 2396 283
= 293 54411
imp 54412 89
all 54413
imp 54414 89
imp 54415 89
imp 54410 54416
imp 54417 89
= 708 2406
imp 54419 89
all 54420
imp 54421 89
+ 2411 132
= 17 54423
imp 54424 89
all 54425
imp 54426 89
imp 54427 89
imp 54422 54428
imp 54429 89
imp 54430 89
imp 54418 54431
imp 54432 89
imp 54433 89
imp 54406 54434
imp 54435 89
imp 54436 89
imp 253 54437
imp 54438 89
imp 54439 89
imp 54384 54440
imp 54441 89
imp 54442 89
all 54443
imp 54444 89
imp 54445 89
all 54446
imp 54447 89
imp 54448 89
all 54449
imp 54450 89
spec 2504 283 4245
s 9992
= 222 54453
imp 54454 89
all 54455
imp 54456 89
* 1 54453
+ 54458 51
= 295 54459
imp 54460 89
all 54461
imp 54462 89
imp 54463 89
imp 54457 54464
imp 54465 89
* 254 889
s 54467
= 174 54468
imp 54469 89
all 54470
imp 54471 89
* 1 54468
+ 54473 17
= 896 54474
imp 54475 89
all 54476
imp 54477 89
imp 54478 89
imp 54472 54479
imp 54480 89
* 300 889
s 54482
= 35516 54483
imp 54484 89
all 54485
imp 54486 89
* 1 54483
+ 54488 35514
= 896 54489
imp 54490 89
all 54491
imp 54492 89
imp 54493 89
imp 54487 54494
imp 54495 89
imp 54496 35545
imp 54497 89
imp 292 54498
imp 54481 54499
imp 2280 54500
all 54501
all 54502
all 54503
* 2325 267
s 54505
= 708 54506
imp 54507 89
all 54508
imp 54509 89
* 1 54506
+ 54511 132
= 295 54512
imp 54513 89
all 54514
imp 54515 89
imp 54516 89
imp 54510 54517
imp 54518 89
= 255 2343
imp 54520 89
all 54521
imp 54522 89
+ 2348 117
= 17 54524
imp 54525 89
all 54526
imp 54527 89
imp 54528 89
imp 54523 54529
imp 54530 89
imp 54531 89
imp 54519 54532
imp 54533 89
imp 54534 89
imp 54504 54535
imp 54536 89
imp 54537 89
imp 253 54538
imp 54539 89
imp 54540 89
imp 54466 54541
imp 54542 89
imp 54543 89
all 54544
imp 54545 89
imp 54546 89
all 54547
imp 54548 89
spec 54449 132 4245
s 22214
= 222 54551
imp 54552 89
all 54553
imp 54554 89
* 1 54551
+ 54556 51
= 267 54557
imp 54558 89
all 54559
imp 54560 89
imp 54561 89
imp 54555 54562
imp 54563 89
= 283 246
imp 54565 89
all 54566
imp 54567 89
imp 54568 89
imp 244 54569
imp 54570 89
* 254 293
s 54572
= 174 54573
imp 54574 89
all 54575
imp 54576 89
* 1 54573
+ 54578 17
= 889 54579
imp 54580 89
all 54581
imp 54582 89
imp 54583 89
imp 54577 54584
imp 54585 89
* 300 293
s 54587
= 1538 54588
imp 54589 89
all 54590
imp 54591 89
* 1 54588
+ 54593 1536
= 889 54594
imp 54595 89
all 54596
imp 54597 89
imp 54598 89
imp 54592 54599
imp 54600 89
= 295 1559
imp 54602 89
all 54603
imp 54604 89
imp 54605 89
imp 1558 54606
imp 54607 89
imp 54608 89
imp 54601 54609
imp 54610 89
imp 54024 54611
imp 54586 54612
imp 1599 54613
all 54614
all 54615
all 54616
* 996 260
s 54618
= 255 54619
imp 54620 89
all 54621
imp 54622 89
* 1 54619
+ 54624 117
= 267 54625
imp 54626 89
all 54627
imp 54628 89
imp 54629 89
imp 54623 54630
imp 54631 89
= 174 1620
imp 54633 89
all 54634
imp 54635 89
+ 1625 17
= 283 54637
imp 54638 89
all 54639
imp 54640 89
imp 54641 89
imp 54636 54642
imp 54643 89
imp 54644 89
imp 54632 54645
imp 54646 89
imp 54647 89
imp 54617 54648
imp 54649 89
imp 54650 89
imp 54571 54651
imp 54652 89
imp 54653 89
imp 54564 54654
imp 54655 89
imp 54656 89
all 54657
imp 54658 89
spec 54547 117 4245
= 222 53966
imp 54661 89
all 54662
imp 54663 89
+ 53971 51
= 260 54665
imp 54666 89
all 54667
imp 54668 89
imp 54669 89
imp 54664 54670
imp 54671 89
= 238 224
imp 54673 89
all 54674
imp 54675 89
+ 229 0
= 132 54677
imp 54678 89
all 54679
imp 54680 89
imp 54681 89
imp 54676 54682
imp 54683 89
* 254 295
s 54685
= 174 54686
imp 54687 89
all 54688
imp 54689 89
* 1 54686
+ 54691 17
= 293 54692
imp 54693 89
all 54694
imp 54695 89
imp 54696 89
imp 54690 54697
imp 54698 89
* 300 295
s 54700
= 1210 54701
imp 54702 89
all 54703
imp 54704 89
* 1 54701
+ 54706 1208
= 293 54707
imp 54708 89
all 54709
imp 54710 89
imp 54711 89
imp 54705 54712
imp 54713 89
= 1226 302
imp 54715 89
all 54716
imp 54717 89
+ 307 1224
= 267 54719
imp 54720 89
all 54721
imp 54722 89
imp 54723 89
imp 54718 54724
imp 54725 89
imp 54726 89
imp 54714 54727
imp 54728 89
imp 54006 54729
imp 54699 54730
imp 1203 54731
all 54732
all 54733
all 54734
* 1248 283
s 54736
= 174 54737
imp 54738 89
all 54739
imp 54740 89
* 1 54737
+ 54742 17
= 260 54743
imp 54744 89
all 54745
imp 54746 89
imp 54747 89
imp 54741 54748
imp 54749 89
imp 54750 54332
imp 54751 89
imp 54752 89
imp 54735 54753
imp 54754 89
imp 54755 89
imp 54684 54756
imp 54757 89
imp 54758 89
imp 54672 54759
imp 54760 89
spec 54657 17 4245
mp 54672 4245 4245
mp 54684 4245 4245
= 708 2452
imp 54765 89
all 54766
imp 54767 89
* 707 293
s 54769
= 255 54770
imp 54771 89
all 54772
imp 54773 89
* 1 54770
+ 54775 117
= 889 54776
imp 54777 89
all 54778
imp 54779 89
imp 54780 89
imp 54774 54781
imp 54782 89
* 707 267
s 54784
= 7 54785
imp 54786 89
all 54787
imp 54788 89
* 1 54785
+ 54790 5
= 295 54791
imp 54792 89
all 54793
imp 54794 89
imp 54795 89
imp 54789 54796
imp 54797 89
* 117 1533
+ 54799 1535
s 54800
+ 54801 1
s 707
* 54803 293
s 54804
= 54802 54805
imp 54806 89
all 54807
imp 54808 89
* 1 54805
+ 54810 54800
= 889 54811
imp 54812 89
all 54813
imp 54814 89
imp 54815 89
imp 54809 54816
imp 54817 89
+ 117 1551
s 54819
+ 54820 1
* 54803 267
s 54822
= 54821 54823
imp 54824 89
all 54825
imp 54826 89
* 1 54823
+ 54828 54819
= 295 54829
imp 54830 89
all 54831
imp 54832 89
imp 54833 89
imp 54827 54834
imp 54835 89
imp 54836 89
imp 54818 54837
imp 54838 89
imp 54798 54839
imp 54783 54840
imp 54768 54841
= 956 2730
imp 54843 89
all 54844
imp 54845 89
* 709 889
s 54847
= 174 54848
imp 54849 89
all 54850
imp 54851 89
* 1 54848
+ 54853 17
= 896 54854
imp 54855 89
all 54856
imp 54857 89
imp 54858 89
imp 54852 54859
imp 54860 89
* 709 295
s 54862
= 7 54863
imp 54864 89
all 54865
imp 54866 89
* 1 54863
+ 54868 5
= 293 54869
imp 54870 89
all 54871
imp 54872 89
imp 54873 89
imp 54867 54874
imp 54875 89
s 709
* 54877 889
s 54878
= 35516 54879
imp 54880 89
all 54881
imp 54882 89
* 1 54879
+ 54884 35514
= 896 54885
imp 54886 89
all 54887
imp 54888 89
imp 54889 89
imp 54883 54890
imp 54891 89
* 54877 295
s 54893
= 35532 54894
imp 54895 89
all 54896
imp 54897 89
* 1 54894
+ 54899 35530
= 293 54900
imp 54901 89
all 54902
imp 54903 89
imp 54904 89
imp 54898 54905
imp 54906 89
imp 54907 89
imp 54892 54908
imp 54909 89
imp 54876 54910
imp 54861 54911
imp 54846 54912
all 54913
* 254 896
s 54915
= 174 54916
imp 54917 89
all 54918
imp 54919 89
* 1 54916
+ 54921 17
= 894 54922
imp 54923 89
all 54924
imp 54925 89
imp 54926 89
imp 54920 54927
imp 54928 89
= 7 54573
imp 54930 89
all 54931
imp 54932 89
+ 54578 5
= 889 54934
imp 54935 89
all 54936
imp 54937 89
imp 54938 89
imp 54933 54939
imp 54940 89
* 300 896
s 54942
= 2036 54943
imp 54944 89
all 54945
imp 54946 89
* 1 54943
+ 54948 2034
= 894 54949
imp 54950 89
all 54951
imp 54952 89
imp 54953 89
imp 54947 54954
imp 54955 89
= 2052 54588
imp 54957 89
all 54958
imp 54959 89
+ 54593 2050
= 889 54961
imp 54962 89
all 54963
imp 54964 89
imp 54965 89
imp 54960 54966
imp 54967 89
imp 54968 89
imp 54956 54969
imp 54970 89
imp 54941 54971
imp 54929 54972
imp 35636 54973
all 54974
all 54975
spec 54976 17 4245
spec 54914 5 54977
spec 54842 1 54978
= 5350 2389
imp 54980 89
all 54981
imp 54982 89
imp 16687 7398
imp 30766 54984
imp 113 25553
imp 29631 54986
all 54987
spec 130 173 4245
spec 54988 896 54989
spec 54985 2325 54990
mp 1203 54991 4245
spec 107 896 4245
mp 54983 54992 54993
mp 3043 54979 54994
mp 54699 54995 4245
mp 54006 54996 4245
intro 54997
intro 54998
intro 54999
gen 55000
gen 55001
gen 55002
mp 54735 4245 55003
mp 54750 4245 4245
mp 54331 55005 4245
intro 55006
mp 54752 55004 55007
intro 55008
mp 54755 54764 55009
intro 55010
mp 54758 54763 55011
intro 55012
mp 54761 54762 55013
intro 55014
mp 54659 54660 55015
intro 55016
mp 54549 54550 55017
intro 55018
mp 54451 54452 55019
intro 55020
mp 2506 4245 55021
* 3048 283
s 55023
= 1332 55024
imp 55025 89
all 55026
imp 55027 89
* 1 55024
+ 55029 1330
= 260 55030
imp 55031 89
all 55032
imp 55033 89
imp 55034 89
imp 55028 55035
imp 55036 89
= 1465 55024
imp 55038 89
all 55039
imp 55040 89
+ 55029 295
= 260 55042
imp 55043 89
all 55044
imp 55045 89
imp 55046 89
imp 55041 55047
imp 55048 89
* 33188 260
s 55050
= 2341 55051
imp 55052 89
all 55053
imp 55054 89
* 1 55051
+ 55056 293
= 267 55057
imp 55058 89
all 55059
imp 55060 89
imp 55061 89
imp 55055 55062
imp 55063 89
= 7 55051
imp 55065 89
all 55066
imp 55067 89
+ 55056 5
= 267 55069
imp 55070 89
all 55071
imp 55072 89
imp 55073 89
imp 55068 55074
imp 55075 89
imp 55076 19178
imp 55064 55077
* 33264 267
s 55079
= 174 55080
imp 55081 89
all 55082
imp 55083 89
* 1 55080
+ 55085 17
= 295 55086
imp 55087 89
all 55088
imp 55089 89
imp 55090 89
imp 55084 55091
imp 55092 89
= 7 55080
imp 55094 89
all 55095
imp 55096 89
+ 55085 5
= 295 55098
imp 55099 89
all 55100
imp 55101 89
imp 55102 89
imp 55097 55103
imp 55104 89
imp 55105 109
imp 55093 55106
all 55107
= 7 54686
imp 55109 89
all 55110
imp 55111 89
+ 54691 5
= 293 55113
imp 55114 89
all 55115
imp 55116 89
imp 55117 89
imp 55112 55118
imp 55119 89
imp 55120 109
imp 54699 55121
all 55122
all 55123
= 889 610
imp 55125 89
all 55126
imp 55127 89
imp 55128 89
imp 609 55129
imp 55130 89
= 889 285
imp 55132 89
all 55133
imp 55134 89
imp 55135 89
imp 282 55136
imp 55137 89
imp 55138 109
imp 55131 55139
all 55140
all 55141
all 55142
spec 764 283 4245
spec 55143 132 55144
spec 55124 1464 55145
spec 55108 267 55146
spec 55078 37468 55147
mp 55049 55148 4245
= 1348 3050
imp 55150 89
all 55151
imp 55152 89
+ 3055 1346
= 132 55154
imp 55155 89
all 55156
imp 55157 89
imp 55158 89
imp 55153 55159
imp 55160 89
imp 55161 89
imp 55037 55162
= 2341 1248
imp 55164 89
all 55165
imp 55166 89
= 2324 996
imp 55168 89
all 55169
imp 55170 89
* 996 132
s 55172
= 7 55173
imp 55174 89
all 55175
imp 55176 89
* 1 55173
+ 55178 5
= 283 55179
imp 55180 89
all 55181
imp 55182 89
imp 55183 89
imp 55177 55184
imp 55185 89
+ 4603 897
s 55187
+ 55188 1
= 55189 55051
imp 55190 89
all 55191
imp 55192 89
+ 55056 55187
= 267 55194
imp 55195 89
all 55196
imp 55197 89
imp 55198 89
imp 55193 55199
imp 55200 89
+ 117 913
s 55202
+ 55203 1
* 33188 132
s 55205
= 55204 55206
imp 55207 89
all 55208
imp 55209 89
* 1 55206
+ 55211 55202
= 283 55212
imp 55213 89
all 55214
imp 55215 89
imp 55216 89
imp 55210 55217
imp 55218 89
imp 55219 89
imp 55201 55220
imp 55221 89
imp 55186 55222
imp 54632 55223
imp 55171 55224
= 2729 2325
imp 55226 89
all 55227
imp 55228 89
= 174 54506
imp 55230 89
all 55231
imp 55232 89
+ 54511 17
= 295 55234
imp 55235 89
all 55236
imp 55237 89
imp 55238 89
imp 55233 55239
imp 55240 89
* 2325 283
s 55242
= 7 55243
imp 55244 89
all 55245
imp 55246 89
* 1 55243
+ 55248 5
= 260 55249
imp 55250 89
all 55251
imp 55252 89
imp 55253 89
imp 55247 55254
imp 55255 89
= 36944 55080
imp 55257 89
all 55258
imp 55259 89
+ 55085 36942
= 295 55261
imp 55262 89
all 55263
imp 55264 89
imp 55265 89
imp 55260 55266
imp 55267 89
* 33264 283
s 55269
= 36960 55270
imp 55271 89
all 55272
imp 55273 89
* 1 55270
+ 55275 36958
= 260 55276
imp 55277 89
all 55278
imp 55279 89
imp 55280 89
imp 55274 55281
imp 55282 89
imp 55283 89
imp 55268 55284
imp 55285 89
imp 55256 55286
imp 55241 55287
imp 55229 55288
all 55289
imp 3043 54731
all 55291
all 55292
spec 55293 295 4245
spec 55290 5 55294
spec 55225 1 55295
spec 97 1464 4245
mp 55167 55296 55297
mp 54750 55298 4245
mp 54331 55299 4245
mp 55037 4245 4245
intro 55301
intro 55302
mp 55163 55300 55303
intro 55304
dne 55305
mp 55037 55149 55306
mp 54245 4245 55307
= 1478 3050
imp 55309 89
all 55310
imp 55311 89
+ 3055 267
= 132 55313
imp 55314 89
all 55315
imp 55316 89
imp 55317 89
imp 55312 55318
imp 55319 89
= 1465 55206
imp 55321 89
all 55322
imp 55323 89
+ 55211 295
= 283 55325
imp 55326 89
all 55327
imp 55328 89
imp 55329 89
imp 55324 55330
imp 55331 89
= 7 55206
imp 55333 89
all 55334
imp 55335 89
+ 55211 5
= 283 55337
imp 55338 89
all 55339
imp 55340 89
imp 55341 89
imp 55336 55342
imp 55343 89
imp 55344 31037
imp 55332 55345
= 174 55270
imp 55347 89
all 55348
imp 55349 89
+ 55275 17
= 260 55351
imp 55352 89
all 55353
imp 55354 89
imp 55355 89
imp 55350 55356
imp 55357 89
= 7 55270
imp 55359 89
all 55360
imp 55361 89
+ 55275 5
= 260 55363
imp 55364 89
all 55365
imp 55366 89
imp 55367 89
imp 55362 55368
imp 55369 89
imp 55370 109
imp 55358 55371
all 55372
spec 54010 1464 54031
spec 55373 260 55374
spec 55346 37207 55375
mp 55320 55376 4245
mp 55161 4245 4245
intro 55378
intro 55379
mp 55163 55300 55380
intro 55381
dne 55382
mp 55161 55377 55383
mp 54246 55308 55384
intro 55385
mp 54249 55022 55386
intro 55387
mp 54252 54377 55388
intro 55389
mp 54375 54376 55390
intro 55391
mp 54364 4245 55392
intro 55393
gen 55394
mp 54333 54350 55395
intro 55396
dne 55397
mp 54319 4245 55398
intro 55399
gen 55400
mp 54275 54305 55401
intro 55402
dne 55403
intro 55404
mp 1175 4245 4245
intro 55406
intro 55407
mp 1177 4245 55408
intro 55409
dne 55410
mp 1175 55405 55411
intro 55412
mp 1163 4245 4245
intro 55414
intro 55415
mp 1177 4245 55416
intro 55417
dne 55418
mp 1163 55413 55419
intro 55420
mp 1178 4245 4245
intro 55422
intro 55423
mp 1180 4245 55424
intro 55425
dne 55426
mp 1178 55421 55427
intro 55428
mp 1004 4245 4245
intro 55430
intro 55431
mp 1180 4245 55432
intro 55433
dne 55434
mp 1004 55429 55435
intro 55436
mp 1181 4245 4245
intro 55438
intro 55439
mp 1183 4245 55440
intro 55441
dne 55442
mp 1181 55437 55443
intro 55444
mp 1183 4245 54164
intro 55446
dne 55447
mp 253 55445 55448
intro 55449
mp 1184 4245 4245
intro 55451
intro 55452
mp 1186 4245 55453
intro 55454
dne 55455
mp 1184 55450 55456
intro 55457
mp 1186 4245 54180
intro 55459
dne 55460
mp 237 55458 55461
intro 55462
mp 1187 55463 4245
mp 54258 4245 55464
intro 55465
gen 55466
mp 1189 4245 55467
intro 55468
dne 55469
mp 54244 4245 55470
intro 55471
gen 55472
mp 1192 4245 55473
intro 55474
dne 55475
mp 54231 4245 55476
intro 55477
gen 55478
mp 1195 4245 55479
intro 55480
dne 55481
mp 54230 4245 55482
intro 55483
gen 55484
mp 1198 4245 55485
intro 55486
dne 55487
intro 55488
gen 55489
gen 55490
gen 55491
gen 55492
gen 55493
mp 1327 54217 55494
intro 55495
+ 51455 1
= 55497 18
imp 55498 89
all 55499
imp 55500 89
+ 707 5
+ 55502 1
= 55503 140
imp 55504 89
all 55505
imp 55506 89
imp 55507 1684
+ 709 5
+ 55509 1
= 55510 18
imp 55511 89
all 55512
imp 55513 89
imp 55514 29631
all 55515
spec 171 173 4245
spec 55516 5 55517
spec 55508 1 55518
= 55497 1138
imp 55520 89
all 55521
imp 55522 89
= 51415 1685
imp 55524 89
all 55525
imp 55526 89
= 1686 5
imp 55528 89
all 55529
imp 55530 89
= 51415 5
imp 55532 89
all 55533
imp 55534 89
imp 55531 55535
imp 55527 55536
= 51431 17
imp 55538 89
all 55539
imp 55540 89
imp 113 51435
imp 55541 55542
all 55543
s 25
spec 130 174 4245
spec 55544 55545 55546
spec 55537 8 55547
= 174 55545
= 51455 1
imp 55550 55535
spec 115 174 4245
spec 55551 55545 55552
s 118
= 255 55554
spec 11 17 4245
spec 55555 1 55556
mp 55549 55553 55557
mp 55523 55548 55558
mp 1143 55559 4245
mp 55501 55519 55560
intro 55561
gen 55562
gen 55563
gen 55564
mp 1151 55496 55565
intro 55566
imp 1112 89
all 55568
imp 55569 89
imp 48979 89
all 55571
imp 55572 89
spec 55571 1 4245
imp 1879 48979
imp 1920 49006
all 55576
imp 49087 23587
all 55578
all 55579
spec 1116 117 4245
spec 55580 17 55581
spec 55577 5 55582
spec 55575 1 55583
mp 1088 55584 4245
mp 1112 55574 55585
intro 55586
mp 55573 4245 55587
intro 55588
gen 55589
mp 1090 4245 55590
intro 55591
dne 55592
mp 55570 4245 55593
intro 55594
gen 55595
mp 1093 49601 55596
intro 55597
dne 55598
mp 1135 4245 55599
intro 55600
= 5 5
imp 196 55602
+ 59 17
= 55604 17
imp 55605 89
all 55606
imp 55607 89
imp 55608 89
imp 191 55609
imp 55610 89
imp 382 55611
imp 55612 89
imp 55603 55613
imp 55614 89
spec 1133 5 4245
intro 26318
mp 55603 4245 55617
mp 55612 55618 49665
intro 55619
mp 55615 55616 55620
intro 55621
mp 1135 4245 55622
intro 55623
mp 197 55601 55624
intro 55625
dne 55626
gen 55627
gen 55628
mp 1137 55567 55629
intro 55630
mp 1100 4245 49703
mp 574 4245 49696
spec 1103 5 4245
mp 1087 4245 49110
intro 55635
dne 55636
mp 1085 55634 55637
intro 55638
mp 1105 55633 55639
intro 55640
intro 55641
mp 1109 55632 55642
intro 55643
intro 55644
gen 55645
gen 55646
gen 55647
gen 55648
mp 1117 55631 55649
intro 55650
spec 489 1 4245
mp 382 55652 4245
imp 48895 89
all 55654
imp 55655 89
imp 48908 89
all 55657
imp 55658 89
subst 1119 5 198 4245 26318
= 7 173
imp 55661 89
all 55662
imp 55663 89
+ 49409 5
= 55665 132
imp 55666 89
all 55667
imp 55668 89
imp 55669 89
imp 55664 55670
imp 55671 89
imp 55672 89
all 55673
spec 452 1 4245
spec 451 17 55675
= 7 707
imp 55677 89
all 55678
imp 55679 89
+ 49420 1
= 55681 283
imp 55682 89
imp 55680 55683
imp 55684 89
imp 55685 89
all 55686
imp 55687 89
imp 55688 89
all 55689
imp 55690 89
= 7 709
imp 55692 89
all 55693
imp 55694 89
+ 714 1
= 55696 260
imp 55697 89
imp 55695 55698
imp 55699 89
imp 55700 89
all 55701
imp 55702 89
imp 55703 89
all 55704
imp 55705 89
spec 55704 1 4245
imp 732 55667
imp 55708 89
spec 55686 5 4245
mp 732 4245 4245
mp 55666 55711 4245
intro 55712
mp 55709 55710 55713
intro 55714
mp 55688 55707 55715
intro 55716
mp 55706 4245 55717
intro 55718
gen 55719
mp 55668 4245 55720
intro 55721
dne 55722
intro 55723
mp 55669 4245 4245
intro 55725
intro 55726
mp 55671 4245 55727
intro 55728
dne 55729
mp 55669 55724 55730
intro 55731
mp 55664 4245 4245
intro 55733
intro 55734
mp 55671 4245 55735
intro 55736
dne 55737
mp 55664 55732 55738
intro 55739
mp 55672 55740 4245
mp 55691 4245 55741
intro 55742
gen 55743
mp 55674 55676 55744
intro 55745
dne 55746
subst 55659 198 5 55660 55747
mp 55656 4245 55748
intro 55749
gen 55750
mp 201 55653 55751
intro 55752
dne 55753
intro 55754
gen 55755
gen 55756
mp 1097 55651 55757
intro 55758
imp 1199 89
all 55760
imp 55761 89
imp 55762 89
all 55763
imp 55764 89
imp 1080 55765
all 55766
imp 1417 89
all 55768
imp 55769 89
imp 55770 89
all 55771
imp 55772 89
ind 1080
s 37329
+ 55775 1
= 55776 302
imp 55777 89
all 55778
imp 55779 89
+ 307 37329
= 267 55781
imp 55782 89
all 55783
imp 55784 89
imp 55785 89
imp 55780 55786
imp 55787 89
s 37334
+ 55789 1
= 55790 321
imp 55791 89
all 55792
imp 55793 89
+ 326 37334
= 283 55795
imp 55796 89
all 55797
imp 55798 89
imp 55799 89
imp 55794 55800
imp 55801 89
imp 55802 89
imp 55788 55803
imp 55804 89
imp 292 55805
imp 276 55806
imp 259 55807
all 55808
all 55809
all 55810
imp 237 1394
imp 55812 89
imp 55813 89
imp 55811 55814
imp 55815 89
imp 55816 89
imp 253 55817
imp 55818 89
imp 55819 89
imp 237 55820
imp 55821 89
imp 55822 89
all 55823
imp 55824 89
imp 55825 89
all 55826
imp 55827 89
imp 55828 89
all 55829
imp 55830 89
imp 55831 89
all 55832
imp 55833 89
imp 55834 89
all 55835
imp 55836 89
spec 55771 51 4245
spec 55835 0 4245
+ 35775 296
s 55840
+ 55841 1
= 55842 302
imp 55843 89
all 55844
imp 55845 89
+ 307 55840
= 267 55847
imp 55848 89
all 55849
imp 55850 89
imp 55851 89
imp 55846 55852
imp 55853 89
imp 55854 55803
imp 55855 89
imp 292 55856
imp 276 55857
imp 259 55858
all 55859
all 55860
all 55861
imp 55862 347
imp 55863 89
imp 55864 89
imp 253 55865
imp 55866 89
imp 55867 89
imp 237 55868
imp 55869 89
imp 55870 89
all 55871
imp 55872 89
imp 55873 89
all 55874
imp 55875 89
imp 55876 89
all 55877
imp 55878 89
imp 55879 89
all 55880
imp 55881 89
spec 368 5 4245
spec 55882 1 55883
mp 367 55839 55884
intro 55885
mp 55837 55838 55886
intro 55887
mp 55773 55774 55888
= 939 33064
imp 55890 89
all 55891
imp 55892 89
+ 33069 260
= 132 55894
imp 55895 89
all 55896
imp 55897 89
imp 55898 89
imp 55893 55899
imp 55900 89
imp 55901 33093
imp 55902 89
imp 55903 89
imp 36981 55904
imp 55905 89
imp 55906 89
imp 253 55907
imp 55908 89
imp 55909 89
imp 237 55910
imp 55911 89
imp 55912 89
all 55913
imp 55914 89
imp 55915 89
all 55916
imp 55917 89
imp 55918 89
all 55919
imp 55920 89
imp 55921 89
all 55922
imp 55923 89
imp 55924 89
all 55925
imp 55926 89
imp 55927 89
all 55928
imp 55929 89
imp 3102 89
all 55931
imp 55932 89
imp 55933 89
all 55934
imp 55935 89
+ 36225 42904
s 55937
+ 55938 1
= 55939 33064
imp 55940 89
all 55941
imp 55942 89
+ 33069 55937
= 132 55944
imp 55945 89
all 55946
imp 55947 89
imp 55948 89
imp 55943 55949
imp 55950 89
imp 55951 33093
imp 55952 89
imp 55953 89
imp 36981 55954
imp 55955 89
imp 55956 89
imp 253 55957
imp 55958 89
imp 55959 89
imp 237 55960
imp 55961 89
imp 55962 89
all 55963
imp 55964 89
imp 55965 89
all 55966
imp 55967 89
imp 55968 89
all 55969
imp 55970 89
imp 55971 89
all 55972
imp 55973 89
imp 55974 89
all 55975
imp 55976 89
spec 55934 52958 4245
spec 55975 53478 4245
+ 36225 41296
s 55980
+ 55981 1
= 55982 33064
imp 55983 89
all 55984
imp 55985 89
+ 33069 55980
= 132 55987
imp 55988 89
all 55989
imp 55990 89
imp 55991 89
imp 55986 55992
imp 55993 89
+ 267 41331
s 55995
+ 55996 1
= 55997 33079
imp 55998 89
all 55999
imp 56000 89
+ 33084 55995
= 17 56002
imp 56003 89
all 56004
imp 56005 89
imp 56006 89
imp 56001 56007
imp 56008 89
imp 56009 89
imp 55994 56010
imp 56011 89
imp 56012 89
imp 36981 56013
imp 56014 89
imp 56015 89
imp 253 56016
imp 56017 89
imp 56018 89
imp 237 56019
imp 56020 89
imp 56021 89
all 56022
imp 56023 89
imp 56024 89
all 56025
imp 56026 89
imp 56027 89
all 56028
imp 56029 89
imp 56030 89
all 56031
imp 56032 89
imp 53079 56033
+ 41455 40572
s 56035
+ 56036 1
= 56037 3050
imp 56038 89
all 56039
imp 56040 89
+ 3055 56035
= 132 56042
imp 56043 89
all 56044
imp 56045 89
imp 56046 89
imp 56041 56047
imp 56048 89
+ 260 11881
s 56050
+ 56051 1
= 56052 3065
imp 56053 89
all 56054
imp 56055 89
+ 3070 56050
= 17 56057
imp 56058 89
all 56059
imp 56060 89
imp 56061 89
imp 56056 56062
imp 56063 89
imp 56064 89
imp 56049 56065
imp 56066 89
imp 56067 89
imp 3047 56068
imp 56069 89
imp 56070 89
imp 253 56071
imp 56072 89
imp 56073 89
imp 237 56074
imp 56075 89
imp 56076 89
all 56077
imp 56078 89
imp 56079 89
all 56080
imp 56081 89
imp 56082 89
all 56083
imp 56084 89
imp 56085 89
all 56086
imp 56087 89
imp 1302 56088
all 56089
+ 12498 12237
s 56091
+ 56092 1
= 56093 1012
imp 56094 89
all 56095
imp 56096 89
+ 1017 56091
= 132 56098
imp 56099 89
all 56100
imp 56101 89
imp 56102 89
imp 56097 56103
imp 56104 89
+ 260 39793
s 56106
+ 56107 1
= 56108 1031
imp 56109 89
all 56110
imp 56111 89
+ 1036 56106
= 17 56113
imp 56114 89
all 56115
imp 56116 89
imp 56117 89
imp 56112 56118
imp 56119 89
imp 56120 89
imp 56105 56121
imp 56122 89
imp 56123 89
imp 37057 56124
imp 56125 89
imp 56126 89
imp 253 56127
imp 56128 89
imp 56129 89
imp 237 56130
imp 56131 89
imp 56132 89
all 56133
imp 56134 89
imp 56135 89
all 56136
imp 56137 89
imp 56138 89
all 56139
imp 56140 89
imp 56141 89
all 56142
imp 56143 89
imp 53106 56144
all 56145
all 56146
+ 39799 1006
s 56148
+ 56149 1
= 56150 1012
imp 56151 89
all 56152
imp 56153 89
+ 1017 56148
= 132 56155
imp 56156 89
all 56157
imp 56158 89
imp 56159 89
imp 56154 56160
imp 56161 89
* 283 1206
+ 260 56163
s 56164
+ 56165 1
= 56166 1031
imp 56167 89
all 56168
imp 56169 89
+ 1036 56164
= 17 56171
imp 56172 89
all 56173
imp 56174 89
imp 56175 89
imp 56170 56176
imp 56177 89
imp 56178 89
imp 56162 56179
imp 56180 89
imp 56181 89
imp 37140 56182
imp 56183 89
imp 56184 89
imp 253 56185
imp 56186 89
imp 56187 89
imp 237 56188
imp 56189 89
imp 56190 89
all 56191
imp 56192 89
imp 56193 89
all 56194
imp 56195 89
imp 56196 89
all 56197
imp 56198 89
imp 56199 89
all 56200
imp 56201 89
imp 53137 56202
all 56203
all 56204
all 56205
spec 1073 132 4245
spec 56206 117 56207
spec 56147 17 56208
spec 56090 5 56209
spec 56034 1 56210
mp 995 56211 4245
mp 1068 55979 56212
intro 56213
mp 55977 55978 56214
intro 56215
mp 55936 4245 56216
intro 56217
gen 56218
mp 1076 4245 56219
intro 56220
dne 56221
mp 55930 4245 56222
intro 56223
gen 56224
mp 1079 4245 56225
intro 56226
dne 56227
intro 56228
gen 56229
mp 55767 55889 56230
gen 56231
gen 56232
mp 1083 55759 56233
intro 56234
+ 267 41662
s 56236
+ 56237 1
= 56238 33079
imp 56239 89
all 56240
imp 56241 89
+ 33084 56236
= 17 56243
imp 56244 89
all 56245
imp 56246 89
imp 56247 89
imp 56242 56248
imp 56249 89
imp 56250 89
imp 55951 56251
imp 56252 89
imp 56253 89
imp 36981 56254
imp 56255 89
imp 56256 89
imp 253 56257
imp 56258 89
imp 56259 89
imp 237 56260
imp 56261 89
imp 56262 89
all 56263
imp 56264 89
imp 56265 89
all 56266
imp 56267 89
imp 56268 89
all 56269
imp 56270 89
imp 56271 89
all 56272
imp 56273 89
* 295 896
+ 56275 42983
s 56276
+ 56277 1
= 56278 3050
imp 56279 89
all 56280
imp 56281 89
+ 3055 56276
= 132 56283
imp 56284 89
all 56285
imp 56286 89
imp 56287 89
imp 56282 56288
imp 56289 89
+ 295 41681
s 56291
+ 56292 1
= 56293 3065
imp 56294 89
all 56295
imp 56296 89
+ 3070 56291
= 17 56298
imp 56299 89
all 56300
imp 56301 89
imp 56302 89
imp 56297 56303
imp 56304 89
imp 56305 89
imp 56290 56306
imp 56307 89
imp 56308 89
imp 3047 56309
imp 56310 89
imp 56311 89
imp 253 56312
imp 56313 89
imp 56314 89
imp 237 56315
imp 56316 89
imp 56317 89
all 56318
imp 56319 89
imp 56320 89
all 56321
imp 56322 89
imp 56323 89
all 56324
imp 56325 89
imp 56326 89
all 56327
imp 56328 89
+ 45367 44997
s 56330
+ 56331 1
= 56332 33190
imp 56333 89
all 56334
imp 56335 89
+ 33195 56330
= 132 56337
imp 56338 89
all 56339
imp 56340 89
imp 56341 89
imp 56336 56342
imp 56343 89
* 295 894
+ 293 56345
s 56346
+ 56347 1
= 56348 33205
imp 56349 89
all 56350
imp 56351 89
+ 33210 56346
= 17 56353
imp 56354 89
all 56355
imp 56356 89
imp 56357 89
imp 56352 56358
imp 56359 89
imp 56360 89
imp 56344 56361
imp 56362 89
imp 56363 89
imp 35467 56364
imp 56365 89
imp 56366 89
imp 253 56367
imp 56368 89
imp 56369 89
imp 237 56370
imp 56371 89
imp 56372 89
all 56373
imp 56374 89
imp 56375 89
all 56376
imp 56377 89
imp 56378 89
all 56379
imp 56380 89
imp 56381 89
all 56382
imp 56383 89
+ 45369 45006
s 56385
+ 56386 1
= 56387 33266
imp 56388 89
all 56389
imp 56390 89
+ 33271 56385
= 132 56392
imp 56393 89
all 56394
imp 56395 89
imp 56396 89
imp 56391 56397
imp 56398 89
+ 889 46016
s 56400
+ 56401 1
= 56402 33281
imp 56403 89
all 56404
imp 56405 89
+ 33286 56400
= 17 56407
imp 56408 89
all 56409
imp 56410 89
imp 56411 89
imp 56406 56412
imp 56413 89
imp 56414 89
imp 56399 56415
imp 56416 89
imp 56417 89
imp 35577 56418
imp 56419 89
imp 56420 89
imp 253 56421
imp 56422 89
imp 56423 89
imp 237 56424
imp 56425 89
imp 56426 89
all 56427
imp 56428 89
imp 56429 89
all 56430
imp 56431 89
imp 56432 89
all 56433
imp 56434 89
imp 56435 89
all 56436
imp 56437 89
= 56278 3065
imp 56439 89
all 56440
imp 56441 89
+ 3070 56276
= 17 56443
imp 56444 89
all 56445
imp 56446 89
imp 56447 89
imp 56442 56448
imp 56449 89
= 174 2325
imp 56451 89
all 56452
imp 56453 89
imp 56454 832
all 56455
all 56456
imp 56457 89
imp 56450 56458
imp 56459 89
imp 56460 89
all 56461
imp 56462 89
imp 56463 89
all 56464
= 255 33205
imp 56466 89
all 56467
imp 56468 89
+ 33210 117
= 17 56470
imp 56471 89
all 56472
imp 56473 89
imp 56474 89
imp 56469 56475
imp 56476 89
= 174 2389
imp 56478 89
all 56479
imp 56480 89
imp 863 477
imp 56481 56482
all 56483
all 56484
imp 56485 89
imp 56477 56486
imp 56487 89
imp 56488 89
all 56489
imp 56490 89
imp 56491 89
all 56492
imp 56493 89
* 173 293
s 56495
= 7 56496
imp 56497 89
all 56498
imp 56499 89
* 1 56496
+ 56501 5
= 889 56502
imp 56503 89
all 56504
imp 56505 89
imp 56506 89
imp 56500 56507
imp 56508 89
imp 56509 477
imp 816 56510
all 56511
all 56512
imp 56513 89
imp 812 56514
imp 56515 89
imp 56516 89
all 56517
imp 56518 89
imp 56519 89
all 56520
imp 56521 89
all 56522
= 896 824
imp 56524 89
all 56525
imp 56526 89
imp 56527 89
imp 822 56528
imp 56529 89
imp 56530 477
imp 816 56531
all 56532
all 56533
imp 56534 89
imp 812 56535
imp 56536 89
imp 56537 89
all 56538
imp 56539 89
imp 56540 89
all 56541
imp 56542 89
all 56543
all 56544
spec 847 117 4245
spec 56545 17 56546
spec 56523 938 56547
spec 56494 35600 56548
+ 45388 45016
s 56550
+ 56551 1
= 56552 35643
imp 56553 89
all 56554
imp 56555 89
+ 35648 56550
= 132 56557
imp 56558 89
all 56559
imp 56560 89
imp 56561 89
imp 56556 56562
imp 56563 89
+ 896 46033
s 56565
+ 56566 1
= 56567 35658
imp 56568 89
all 56569
imp 56570 89
+ 35663 56565
= 17 56572
imp 56573 89
all 56574
imp 56575 89
imp 56576 89
imp 56571 56577
imp 56578 89
imp 56579 89
imp 56564 56580
imp 56581 89
imp 56582 89
imp 35640 56583
imp 56584 89
imp 56585 89
imp 253 56586
imp 56587 89
imp 56588 89
imp 237 56589
imp 56590 89
imp 56591 89
all 56592
imp 56593 89
imp 56594 89
all 56595
imp 56596 89
imp 56597 89
all 56598
imp 56599 89
imp 56600 89
all 56601
imp 56602 89
+ 45437 45132
s 56604
+ 56605 1
= 56606 35718
imp 56607 89
all 56608
imp 56609 89
+ 35723 56604
= 132 56611
imp 56612 89
all 56613
imp 56614 89
imp 56615 89
imp 56610 56616
imp 56617 89
* 896 1533
+ 894 56619
s 56620
+ 56621 1
= 56622 35733
imp 56623 89
all 56624
imp 56625 89
+ 35738 56620
= 17 56627
imp 56628 89
all 56629
imp 56630 89
imp 56631 89
imp 56626 56632
imp 56633 89
imp 56634 89
imp 56618 56635
imp 56636 89
imp 56637 89
imp 35715 56638
imp 56639 89
imp 56640 89
imp 253 56641
imp 56642 89
imp 56643 89
imp 237 56644
imp 56645 89
imp 56646 89
all 56647
imp 56648 89
imp 56649 89
all 56650
imp 56651 89
imp 56652 89
all 56653
imp 56654 89
imp 56655 89
all 56656
imp 56657 89
= 174 2452
imp 56659 89
all 56660
imp 56661 89
imp 56662 832
all 56663
all 56664
imp 56665 89
imp 56414 56666
imp 56667 89
imp 56668 89
all 56669
imp 56670 89
imp 56671 89
all 56672
= 255 35658
imp 56674 89
all 56675
imp 56676 89
+ 35663 117
= 17 56678
imp 56679 89
all 56680
imp 56681 89
imp 56682 89
imp 56677 56683
imp 56684 89
= 174 2730
imp 56686 89
all 56687
imp 56688 89
imp 56689 56482
all 56690
all 56691
imp 56692 89
imp 56685 56693
imp 56694 89
imp 56695 89
all 56696
imp 56697 89
imp 56698 89
all 56699
imp 56700 89
spec 56523 1464 56547
spec 56701 56236 56702
= 255 5218
imp 56704 89
all 56705
imp 56706 89
imp 56707 2724
all 56708
all 56709
all 56710
* 1206 2032
+ 56712 45229
s 56713
+ 56714 1
s 2730
* 56716 117
s 56717
= 56715 56718
imp 56719 89
all 56720
imp 56721 89
* 1 56718
+ 56723 56713
= 132 56724
imp 56725 89
all 56726
imp 56727 89
imp 56728 89
imp 56722 56729
imp 56730 89
* 894 2032
+ 1206 56732
s 56733
+ 56734 1
* 56716 5
s 56736
= 56735 56737
imp 56738 89
all 56739
imp 56740 89
* 1 56737
+ 56742 56733
= 17 56743
imp 56744 89
all 56745
imp 56746 89
imp 56747 89
imp 56741 56748
imp 56749 89
imp 56750 89
imp 56731 56751
imp 56752 89
imp 56753 89
imp 56711 56754
imp 56755 89
imp 56756 89
imp 253 56757
imp 56758 89
imp 56759 89
imp 237 56760
imp 56761 89
imp 56762 89
all 56763
imp 56764 89
imp 56765 89
all 56766
imp 56767 89
imp 56768 89
all 56769
imp 56770 89
imp 56771 89
all 56772
imp 56773 89
= 255 5517
imp 56775 89
all 56776
imp 56777 89
imp 56778 3202
all 56779
all 56780
all 56781
* 1204 2030
+ 56783 45308
s 56784
+ 56785 1
s 3208
* 56787 117
s 56788
= 56786 56789
imp 56790 89
all 56791
imp 56792 89
* 1 56789
+ 56794 56784
= 132 56795
imp 56796 89
all 56797
imp 56798 89
imp 56799 89
imp 56793 56800
imp 56801 89
* 1206 2030
+ 1204 56803
s 56804
+ 56805 1
* 56787 5
s 56807
= 56806 56808
imp 56809 89
all 56810
imp 56811 89
* 1 56808
+ 56813 56804
= 17 56814
imp 56815 89
all 56816
imp 56817 89
imp 56818 89
imp 56812 56819
imp 56820 89
imp 56821 89
imp 56802 56822
imp 56823 89
imp 56824 89
imp 56782 56825
imp 56826 89
imp 56827 89
imp 253 56828
imp 56829 89
imp 56830 89
imp 237 56831
imp 56832 89
imp 56833 89
all 56834
imp 56835 89
imp 56836 89
all 56837
imp 56838 89
imp 56839 89
all 56840
imp 56841 89
imp 56842 89
all 56843
imp 56844 89
= 267 230
imp 56846 89
all 56847
imp 56848 89
imp 56849 89
imp 228 56850
imp 56851 89
= 889 269
imp 56853 89
all 56854
imp 56855 89
imp 56856 89
imp 266 56857
imp 56858 89
= 889 2696
imp 56860 89
all 56861
imp 56862 89
imp 56863 89
imp 2695 56864
imp 56865 89
imp 56866 2720
imp 56867 89
imp 292 56868
imp 56859 56869
imp 56707 56870
all 56871
all 56872
all 56873
= 267 56724
imp 56875 89
all 56876
imp 56877 89
imp 56878 89
imp 56722 56879
imp 56880 89
imp 56881 56751
imp 56882 89
imp 56883 89
imp 56874 56884
imp 56885 89
imp 56886 89
imp 253 56887
imp 56888 89
imp 56889 89
imp 56852 56890
imp 56891 89
imp 56892 89
all 56893
imp 56894 89
imp 56895 89
all 56896
imp 56897 89
imp 56898 89
all 56899
imp 56900 89
spec 56843 117 4245
= 2286 54701
imp 56903 89
all 56904
imp 56905 89
+ 54706 2284
= 293 56907
imp 56908 89
all 56909
imp 56910 89
imp 56911 89
imp 56906 56912
imp 56913 89
imp 56914 2315
imp 56915 89
imp 292 56916
imp 54699 56917
imp 35711 56918
all 56919
all 56920
all 56921
* 35716 283
s 56923
= 56606 56924
imp 56925 89
all 56926
imp 56927 89
* 1 56924
+ 56929 56604
= 260 56930
imp 56931 89
all 56932
imp 56933 89
imp 56934 89
imp 56928 56935
imp 56936 89
imp 56937 56635
imp 56938 89
imp 56939 89
imp 56922 56940
imp 56941 89
imp 56942 89
imp 253 56943
imp 56944 89
imp 56945 89
imp 54672 56946
imp 56947 89
imp 56948 89
all 56949
imp 56950 89
imp 56951 89
all 56952
imp 56953 89
spec 56899 17 4245
= 222 53938
imp 56956 89
all 56957
imp 56958 89
+ 53943 51
= 283 56960
imp 56961 89
all 56962
imp 56963 89
imp 56964 89
imp 56959 56965
imp 56966 89
= 117 246
imp 56968 89
all 56969
imp 56970 89
imp 56971 89
imp 244 56972
imp 56973 89
* 254 267
s 56975
= 174 56976
imp 56977 89
all 56978
imp 56979 89
* 1 56976
+ 56981 17
= 295 56982
imp 56983 89
all 56984
imp 56985 89
imp 56986 89
imp 56980 56987
imp 56988 89
* 300 267
s 56990
= 2036 56991
imp 56992 89
all 56993
imp 56994 89
* 1 56991
+ 56996 2034
= 295 56997
imp 56998 89
all 56999
imp 57000 89
imp 57001 89
imp 56995 57002
imp 57003 89
= 260 2057
imp 57005 89
all 57006
imp 57007 89
imp 57008 89
imp 2056 57009
imp 57010 89
imp 57011 89
imp 57004 57012
imp 57013 89
imp 54106 57014
imp 56989 57015
imp 35636 57016
all 57017
all 57018
all 57019
* 35641 132
s 57021
= 56552 57022
imp 57023 89
all 57024
imp 57025 89
* 1 57022
+ 57027 56550
= 283 57028
imp 57029 89
all 57030
imp 57031 89
imp 57032 89
imp 57026 57033
imp 57034 89
= 117 56572
imp 57036 89
all 57037
imp 57038 89
imp 57039 89
imp 56571 57040
imp 57041 89
imp 57042 89
imp 57035 57043
imp 57044 89
imp 57045 89
imp 57020 57046
imp 57047 89
imp 57048 89
imp 56974 57049
imp 57050 89
imp 57051 89
imp 56967 57052
imp 57053 89
imp 57054 89
all 57055
imp 57056 89
spec 56952 5 4245
spec 57055 1 4245
= 238 2325
imp 57060 89
all 57061
imp 57062 89
= 238 2389
imp 57064 89
all 57065
imp 57066 89
s 9995
= 7 57068
imp 57069 89
all 57070
imp 57071 89
* 1 57068
+ 57073 5
= 293 57074
imp 57075 89
all 57076
imp 57077 89
imp 57078 89
imp 57072 57079
imp 57080 89
imp 57081 53963
imp 57067 57082
imp 56509 54288
imp 56662 57084
all 57085
spec 57086 0 4245
spec 57083 51 57087
spec 373 889 4245
mp 57063 57088 57089
mp 54466 57090 4245
mp 237 4245 57091
= 238 53966
imp 57093 89
all 57094
imp 57095 89
+ 53971 0
= 260 57097
imp 57098 89
all 57099
imp 57100 89
imp 57101 89
imp 57096 57102
imp 57103 89
= 7 54551
imp 57105 89
all 57106
imp 57107 89
+ 54556 5
= 267 57109
imp 57110 89
all 57111
imp 57112 89
imp 57113 89
imp 57108 57114
imp 57115 89
imp 57116 54063
imp 57067 57117
spec 56664 0 4245
spec 57118 0 57119
mp 57063 57120 57089
mp 57104 57121 4245
mp 253 4245 57122
= 17 1206
imp 57124 89
+ 300 1
= 57126 2730
imp 57127 89
all 57128
imp 57129 89
+ 54803 1
= 57131 3208
imp 57132 89
all 57133
imp 57134 89
* 54803 896
s 57136
= 7 57137
imp 57138 89
all 57139
imp 57140 89
* 1 57137
+ 57142 5
= 894 57143
imp 57144 89
all 57145
imp 57146 89
imp 57147 89
imp 57141 57148
imp 57149 89
= 7 54823
imp 57151 89
all 57152
imp 57153 89
+ 54828 5
= 295 57155
imp 57156 89
all 57157
imp 57158 89
imp 57159 89
imp 57154 57160
imp 57161 89
imp 57150 57162
imp 57135 57163
= 174 5282
imp 57165 89
all 57166
imp 57167 89
* 173 894
s 57169
= 7 57170
imp 57171 89
all 57172
imp 57173 89
* 1 57170
+ 57175 5
= 1206 57176
imp 57177 89
all 57178
imp 57179 89
imp 57180 89
imp 57174 57181
imp 57182 89
imp 57183 863
imp 57168 57184
all 57185
spec 57186 173 4245
spec 57164 44754 57187
= 57131 6
imp 57189 89
all 57190
imp 57191 89
imp 7398 57192
spec 180 173 4245
spec 57193 1206 57194
mp 2280 57195 4245
mp 57130 57188 57196
= 35532 54701
imp 57198 89
all 57199
imp 57200 89
+ 54706 35530
= 293 57202
imp 57203 89
all 57204
imp 57205 89
imp 57206 89
imp 57201 57207
imp 57208 89
imp 57209 89
imp 54496 57210
= 708 1533
imp 57212 89
all 57213
imp 57214 89
* 707 896
s 57216
= 255 57217
imp 57218 89
all 57219
imp 57220 89
* 1 57217
+ 57222 117
= 894 57223
imp 57224 89
all 57225
imp 57226 89
imp 57227 89
imp 57221 57228
imp 57229 89
= 7 54770
imp 57231 89
all 57232
imp 57233 89
+ 54775 5
= 889 57235
imp 57236 89
all 57237
imp 57238 89
imp 57239 89
imp 57234 57240
imp 57241 89
* 117 2030
+ 57243 2033
s 57244
+ 57245 1
= 57246 57137
imp 57247 89
all 57248
imp 57249 89
+ 57142 57244
= 894 57251
imp 57252 89
all 57253
imp 57254 89
imp 57255 89
imp 57250 57256
imp 57257 89
+ 117 2049
s 57259
+ 57260 1
= 57261 54805
imp 57262 89
all 57263
imp 57264 89
+ 54810 57259
= 889 57266
imp 57267 89
all 57268
imp 57269 89
imp 57270 89
imp 57265 57271
imp 57272 89
imp 57273 89
imp 57258 57274
imp 57275 89
imp 57242 57276
imp 57230 57277
imp 57215 57278
= 956 2032
imp 57280 89
all 57281
imp 57282 89
* 709 894
s 57284
= 174 57285
imp 57286 89
all 57287
imp 57288 89
* 1 57285
+ 57290 17
= 1206 57291
imp 57292 89
all 57293
imp 57294 89
imp 57295 89
imp 57289 57296
imp 57297 89
= 7 54848
imp 57299 89
all 57300
imp 57301 89
+ 54853 5
= 896 57303
imp 57304 89
all 57305
imp 57306 89
imp 57307 89
imp 57302 57308
imp 57309 89
* 54877 894
s 57311
= 2286 57312
imp 57313 89
all 57314
imp 57315 89
* 1 57312
+ 57317 2284
= 1206 57318
imp 57319 89
all 57320
imp 57321 89
imp 57322 89
imp 57316 57323
imp 57324 89
= 2302 54879
imp 57326 89
all 57327
imp 57328 89
+ 54884 2300
= 896 57330
imp 57331 89
all 57332
imp 57333 89
imp 57334 89
imp 57329 57335
imp 57336 89
imp 57337 89
imp 57325 57338
imp 57339 89
imp 57310 57340
imp 57298 57341
imp 57283 57342
all 57343
* 254 1206
s 57345
= 174 57346
imp 57347 89
all 57348
imp 57349 89
* 1 57346
+ 57351 17
= 1204 57352
imp 57353 89
all 57354
imp 57355 89
imp 57356 89
imp 57350 57357
imp 57358 89
= 7 54916
imp 57360 89
all 57361
imp 57362 89
+ 54921 5
= 894 57364
imp 57365 89
all 57366
imp 57367 89
imp 57368 89
imp 57363 57369
imp 57370 89
* 300 1206
s 57372
= 2691 57373
imp 57374 89
all 57375
imp 57376 89
* 1 57373
+ 57378 2689
= 1204 57379
imp 57380 89
all 57381
imp 57382 89
imp 57383 89
imp 57377 57384
imp 57385 89
= 2707 54943
imp 57387 89
all 57388
imp 57389 89
+ 54948 2705
= 894 57391
imp 57392 89
all 57393
imp 57394 89
imp 57395 89
imp 57390 57396
imp 57397 89
imp 57398 89
imp 57386 57399
imp 57400 89
imp 57371 57401
imp 57359 57402
imp 2685 57403
all 57404
all 57405
spec 57406 17 4245
spec 57344 5 57407
spec 57279 1 57408
mp 2280 57409 4245
all 57186
= 174 5218
imp 57412 89
all 57413
imp 57414 89
* 173 1206
s 57416
= 7 57417
imp 57418 89
all 57419
imp 57420 89
* 1 57417
+ 57422 5
= 1204 57423
imp 57424 89
all 57425
imp 57426 89
imp 57427 89
imp 57421 57428
imp 57429 89
imp 57430 56509
imp 57415 57431
all 57432
all 57433
= 708 3208
imp 57435 89
all 57436
imp 57437 89
= 7 57217
imp 57439 89
all 57440
imp 57441 89
+ 57222 5
= 894 57443
imp 57444 89
all 57445
imp 57446 89
imp 57447 89
imp 57442 57448
imp 57449 89
imp 54798 57450
imp 57438 57451
imp 57434 57452
= 174 5517
imp 57454 89
all 57455
imp 57456 89
* 173 1204
s 57458
= 7 57459
imp 57460 89
all 57461
imp 57462 89
* 1 57459
+ 57464 5
= 1533 57465
imp 57466 89
all 57467
imp 57468 89
imp 57469 89
imp 57463 57470
imp 57471 89
* 173 889
s 57473
= 7 57474
imp 57475 89
all 57476
imp 57477 89
* 1 57474
+ 57479 5
= 896 57480
imp 57481 89
all 57482
imp 57483 89
imp 57484 89
imp 57478 57485
imp 57486 89
imp 57472 57487
imp 57457 57488
all 57489
all 57490
imp 863 57183
imp 57168 57492
imp 57491 57493
all 57494
* 173 1533
s 57496
= 7 57497
imp 57498 89
all 57499
imp 57500 89
* 1 57497
+ 57502 5
= 2032 57503
imp 57504 89
all 57505
imp 57506 89
imp 57507 89
imp 57501 57508
imp 57509 89
* 173 896
s 57511
= 7 57512
imp 57513 89
all 57514
imp 57515 89
* 1 57512
+ 57517 5
= 894 57518
imp 57519 89
all 57520
imp 57521 89
imp 57522 89
imp 57516 57523
imp 57524 89
imp 57510 57525
imp 659 57526
all 57527
all 57528
imp 56509 57430
imp 871 57530
imp 57529 57531
all 57532
all 57533
* 173 2032
s 57535
= 7 57536
imp 57537 89
all 57538
imp 57539 89
* 1 57536
+ 57541 5
= 2030 57542
imp 57543 89
all 57544
imp 57545 89
imp 57546 89
imp 57540 57547
imp 57548 89
= 1206 667
imp 57550 89
all 57551
imp 57552 89
imp 57553 89
imp 665 57554
imp 57555 89
imp 57549 57556
imp 659 57557
all 57558
all 57559
= 896 777
imp 57561 89
all 57562
imp 57563 89
imp 57564 89
imp 775 57565
imp 57566 89
imp 57567 57472
imp 871 57568
imp 57560 57569
all 57570
all 57571
all 57572
* 173 2030
s 57574
= 7 57575
imp 57576 89
all 57577
imp 57578 89
* 1 57575
+ 57580 5
= 2281 57581
imp 57582 89
all 57583
imp 57584 89
imp 57585 89
imp 57579 57586
imp 57587 89
imp 57588 674
imp 659 57589
all 57590
all 57591
imp 878 57510
imp 871 57593
imp 57592 57594
all 57595
all 57596
all 57597
all 57598
= 2686 856
imp 57600 89
all 57601
imp 57602 89
imp 57603 89
imp 854 57604
imp 57605 89
imp 57606 674
imp 659 57607
all 57608
all 57609
= 2030 667
imp 57611 89
all 57612
imp 57613 89
imp 57614 89
imp 665 57615
imp 57616 89
imp 878 57617
imp 871 57618
imp 57610 57619
all 57620
all 57621
all 57622
all 57623
all 57624
spec 887 889 4245
spec 57625 293 57626
spec 57599 260 57627
spec 57573 283 57628
spec 57534 2452 57629
spec 57495 17 57630
spec 57453 5 57631
mp 57411 57632 4245
mp 33259 57633 4245
mp 276 57634 4245
mp 54481 57410 57635
imp 57487 674
imp 57168 57637
all 57638
all 57639
imp 57525 831
imp 57415 57641
all 57642
all 57643
* 707 283
s 57645
= 7 57646
imp 57647 89
all 57648
imp 57649 89
* 1 57646
+ 57651 5
= 260 57652
imp 57653 89
all 57654
imp 57655 89
imp 57656 89
imp 57650 57657
imp 57658 89
imp 57659 57242
imp 57438 57660
imp 57644 57661
imp 57457 57184
all 57663
all 57664
imp 674 57487
imp 57168 57666
imp 57665 57667
all 57668
imp 659 57431
all 57670
all 57671
imp 831 57525
imp 871 57673
imp 57672 57674
all 57675
all 57676
= 896 667
imp 57678 89
all 57679
imp 57680 89
imp 57681 89
imp 665 57682
imp 57683 89
imp 57472 57684
imp 659 57685
all 57686
all 57687
= 293 777
imp 57689 89
all 57690
imp 57691 89
imp 57692 89
imp 775 57693
imp 57694 89
imp 57695 57183
imp 871 57696
imp 57688 57697
all 57698
all 57699
all 57700
imp 57510 674
imp 659 57702
all 57703
all 57704
imp 878 57430
imp 871 57706
imp 57705 57707
all 57708
all 57709
all 57710
all 57711
= 2030 856
imp 57713 89
all 57714
imp 57715 89
imp 57716 89
imp 854 57717
imp 57718 89
imp 57719 674
imp 659 57720
all 57721
all 57722
= 1533 667
imp 57724 89
all 57725
imp 57726 89
imp 57727 89
imp 665 57728
imp 57729 89
imp 878 57730
imp 871 57731
imp 57723 57732
all 57733
all 57734
all 57735
all 57736
all 57737
spec 887 295 4245
spec 57738 267 57739
spec 57712 132 57740
spec 57701 117 57741
spec 57677 2452 57742
spec 57669 17 57743
spec 57662 1 57744
mp 57640 57745 4245
mp 33259 57746 4245
mp 292 57747 4245
mp 55120 57636 57748
mp 54496 4245 4245
intro 57750
intro 57751
mp 57211 57749 57752
intro 57753
dne 57754
mp 54496 57197 57755
mp 35528 4245 57756
= 7 54805
imp 57758 89
all 57759
imp 57760 89
+ 54810 5
= 889 57762
imp 57763 89
all 57764
imp 57765 89
imp 57766 89
imp 57761 57767
imp 57768 89
* 54803 283
s 57770
= 7 57771
imp 57772 89
all 57773
imp 57774 89
* 1 57771
+ 57776 5
= 260 57777
imp 57778 89
all 57779
imp 57780 89
imp 57781 89
imp 57775 57782
imp 57783 89
imp 57769 57784
imp 57135 57785
spec 57639 173 4245
spec 57786 44299 57787
mp 57130 57788 57196
mp 57209 4245 4245
intro 57790
intro 57791
mp 57211 57749 57792
intro 57793
dne 57794
mp 57209 57789 57795
mp 35544 57757 57796
intro 57797
intro 57798
= 118 1204
imp 57800 89
all 57801
imp 57802 89
imp 25321 7398
imp 769 57804
spec 215 17 4245
spec 57805 1206 57806
imp 49364 769
spec 405 17 4245
spec 57808 1206 57809
mp 33259 57810 4245
mp 57803 57807 57811
mp 57125 57812 4245
mp 2280 57799 57813
mp 35547 4245 57814
intro 57815
* 2032 17
+ 57243 57817
s 57818
+ 57819 1
s 6
* 57821 267
s 57822
= 57820 57823
imp 57824 89
all 57825
imp 57826 89
* 1 57823
+ 57828 57818
= 295 57829
imp 57830 89
all 57831
imp 57832 89
imp 57833 89
imp 57827 57834
imp 57835 89
+ 117 2031
s 57837
+ 57838 1
* 57821 283
s 57840
= 57839 57841
imp 57842 89
all 57843
imp 57844 89
* 1 57841
+ 57846 57837
= 260 57847
imp 57848 89
all 57849
imp 57850 89
imp 57851 89
imp 57845 57852
imp 57853 89
imp 57854 89
imp 57836 57855
imp 57856 89
subst 1099 17 1206 4245 9090
+ 2049 57817
s 57859
+ 57860 1
* 56787 267
s 57862
= 57861 57863
imp 57864 89
all 57865
imp 57866 89
* 1 57863
+ 57868 57859
= 295 57869
imp 57870 89
all 57871
imp 57872 89
imp 57873 89
imp 57867 57874
imp 57875 89
+ 5 2031
s 57877
+ 57878 1
* 56787 283
s 57880
= 57879 57881
imp 57882 89
all 57883
imp 57884 89
* 1 57881
+ 57886 57877
= 260 57887
imp 57888 89
all 57889
imp 57890 89
imp 57891 89
imp 57885 57892
imp 57893 89
imp 57894 89
imp 57876 57895
imp 57896 89
* 2730 260
s 57898
= 174 57899
imp 57900 89
all 57901
imp 57902 89
* 1 57899
+ 57904 17
= 267 57905
imp 57906 89
all 57907
imp 57908 89
imp 57909 89
imp 57903 57910
imp 57911 89
= 5298 57899
imp 57913 89
all 57914
imp 57915 89
+ 57904 1206
= 267 57917
imp 57918 89
all 57919
imp 57920 89
imp 57921 89
imp 57916 57922
imp 57923 89
* 3208 267
s 57925
= 5281 57926
imp 57927 89
all 57928
imp 57929 89
* 1 57926
+ 57931 1204
= 295 57932
imp 57933 89
all 57934
imp 57935 89
imp 57936 89
imp 57930 57937
imp 57938 89
= 7 57926
imp 57940 89
all 57941
imp 57942 89
+ 57931 5
= 295 57944
imp 57945 89
all 57946
imp 57947 89
imp 57948 89
imp 57943 57949
imp 57950 89
imp 57951 16737
imp 57939 57952
* 5282 295
s 57954
= 174 57955
imp 57956 89
all 57957
imp 57958 89
* 1 57955
+ 57960 17
= 293 57961
imp 57962 89
all 57963
imp 57964 89
imp 57965 89
imp 57959 57966
imp 57967 89
= 7 57955
imp 57969 89
all 57970
imp 57971 89
+ 57960 5
= 293 57973
imp 57974 89
all 57975
imp 57976 89
imp 57977 89
imp 57972 57978
imp 57979 89
imp 57980 109
imp 57968 57981
all 57982
imp 54941 109
imp 54586 57984
all 57985
all 57986
= 896 610
imp 57988 89
all 57989
imp 57990 89
imp 57991 89
imp 609 57992
imp 57993 89
= 896 285
imp 57995 89
all 57996
imp 57997 89
imp 57998 89
imp 282 57999
imp 58000 89
imp 58001 109
imp 57994 58002
all 58003
all 58004
all 58005
spec 764 260 4245
spec 58006 283 58007
spec 57987 1206 58008
spec 57983 894 58009
spec 57953 5 58010
* 2730 889
s 58012
= 5298 58013
imp 58014 89
all 58015
imp 58016 89
* 1 58013
+ 58018 1206
= 896 58019
imp 58020 89
all 58021
imp 58022 89
imp 58023 89
imp 58017 58024
imp 58025 89
= 5281 2730
imp 58027 89
all 58028
imp 58029 89
= 5398 3208
imp 58031 89
all 58032
imp 58033 89
* 3208 896
s 58035
= 7 58036
imp 58037 89
all 58038
imp 58039 89
* 1 58036
+ 58041 5
= 894 58042
imp 58043 89
all 58044
imp 58045 89
imp 58046 89
imp 58040 58047
imp 58048 89
imp 58049 57951
imp 58034 58050
spec 57186 1206 4245
spec 58051 894 58052
spec 97 2452 4245
mp 58030 58053 58054
mp 58026 58055 4245
mp 57924 58011 58056
* 6 267
s 58058
= 255 58059
imp 58060 89
all 58061
imp 58062 89
* 1 58059
+ 58064 117
= 295 58065
imp 58066 89
all 58067
imp 58068 89
imp 58069 89
imp 58063 58070
imp 58071 89
subst 58072 17 1206 4245 4245
mp 57912 58057 58073
+ 56783 2033
s 58075
+ 58076 1
= 58077 57863
imp 58078 89
all 58079
imp 58080 89
+ 57868 58075
= 295 58082
imp 58083 89
all 58084
imp 58085 89
imp 58086 89
imp 58081 58087
imp 58088 89
+ 1204 2049
s 58090
+ 58091 1
= 58092 57881
imp 58093 89
all 58094
imp 58095 89
+ 57886 58090
= 260 58097
imp 58098 89
all 58099
imp 58100 89
imp 58101 89
imp 58096 58102
imp 58103 89
imp 58104 89
imp 58089 58105
imp 58106 89
* 2730 132
s 58108
= 7 58109
imp 58110 89
all 58111
imp 58112 89
* 1 58109
+ 58114 5
= 283 58115
imp 58116 89
all 58117
imp 58118 89
imp 58119 89
imp 58113 58120
imp 58121 89
= 3207 58109
imp 58123 89
all 58124
imp 58125 89
+ 58114 894
= 283 58127
imp 58128 89
all 58129
imp 58130 89
imp 58131 89
imp 58126 58132
imp 58133 89
* 3208 283
s 58135
= 5298 58136
imp 58137 89
all 58138
imp 58139 89
* 1 58136
+ 58141 1206
= 260 58142
imp 58143 89
all 58144
imp 58145 89
imp 58146 89
imp 58140 58147
imp 58148 89
= 7 58136
imp 58150 89
all 58151
imp 58152 89
+ 58141 5
= 260 58154
imp 58155 89
all 58156
imp 58157 89
imp 58158 89
imp 58153 58159
imp 58160 89
imp 58161 18108
imp 58149 58162
* 5282 260
s 58164
= 174 58165
imp 58166 89
all 58167
imp 58168 89
* 1 58165
+ 58170 17
= 267 58171
imp 58172 89
all 58173
imp 58174 89
imp 58175 89
imp 58169 58176
imp 58177 89
= 7 58165
imp 58179 89
all 58180
imp 58181 89
+ 58170 5
= 267 58183
imp 58184 89
all 58185
imp 58186 89
imp 58187 89
imp 58182 58188
imp 58189 89
imp 58190 109
imp 58178 58191
all 58192
= 7 56976
imp 58194 89
all 58195
imp 58196 89
+ 56981 5
= 295 58198
imp 58199 89
all 58200
imp 58201 89
imp 58202 89
imp 58197 58203
imp 58204 89
imp 58205 109
imp 56989 58206
all 58207
all 58208
= 293 610
imp 58210 89
all 58211
imp 58212 89
imp 58213 89
imp 609 58214
imp 58215 89
= 293 285
imp 58217 89
all 58218
imp 58219 89
imp 58220 89
imp 282 58221
imp 58222 89
imp 58223 109
imp 58216 58224
all 58225
all 58226
all 58227
spec 764 132 4245
spec 58228 117 58229
spec 58209 1206 58230
spec 58193 896 58231
spec 58163 1 58232
* 2730 295
s 58234
= 3207 58235
imp 58236 89
all 58237
imp 58238 89
* 1 58235
+ 58240 894
= 293 58241
imp 58242 89
all 58243
imp 58244 89
imp 58245 89
imp 58239 58246
imp 58247 89
* 3208 293
s 58249
= 7 58250
imp 58251 89
all 58252
imp 58253 89
* 1 58250
+ 58255 5
= 889 58256
imp 58257 89
all 58258
imp 58259 89
imp 58260 89
imp 58254 58261
imp 58262 89
imp 58263 58161
imp 58034 58264
spec 57639 1206 4245
spec 58265 896 58266
mp 58030 58267 58054
mp 58248 58268 4245
mp 58134 58233 58269
s 49460
= 174 58271
imp 58272 89
all 58273
imp 58274 89
* 1 58271
+ 58276 17
= 260 58277
imp 58278 89
all 58279
imp 58280 89
imp 58281 89
imp 58275 58282
imp 58283 89
subst 58284 17 1206 4245 4245
mp 58122 58270 58285
* 56716 132
s 58287
= 56735 58288
imp 58289 89
all 58290
imp 58291 89
* 1 58288
+ 58293 56733
= 283 58294
imp 58295 89
all 58296
imp 58297 89
imp 58298 89
imp 58292 58299
imp 58300 89
* 56716 260
s 58302
= 56715 58303
imp 58304 89
all 58305
imp 58306 89
* 1 58303
+ 58308 56713
= 267 58309
imp 58310 89
all 58311
imp 58312 89
imp 58313 89
imp 58307 58314
imp 58315 89
mp 58316 4245 4245
mp 58301 58317 4245
intro 58318
subst 58107 896 1 58286 58319
subst 57897 894 5 58074 58320
subst 57857 1206 17 57858 58321
mp 35547 4245 58322
intro 58323
mp 57125 57816 58324
intro 58325
dne 58326
intro 58327
intro 58328
intro 58329
gen 58330
gen 58331
gen 58332
mp 35577 4245 58333
mp 56399 4245 4245
mp 56414 58335 4245
intro 58336
mp 56417 58334 58337
intro 58338
mp 56420 57123 58339
intro 58340
mp 56423 57092 58341
intro 58342
mp 56426 57059 58343
intro 58344
mp 57057 57058 58345
intro 58346
mp 56954 56955 58347
intro 58348
mp 56901 56902 58349
intro 58350
intro 58351
mp 56665 4245 4245
intro 58353
intro 58354
mp 56667 4245 58355
intro 58356
dne 58357
mp 56665 58352 58358
intro 58359
mp 56414 4245 4245
intro 58361
intro 58362
mp 56667 4245 58363
intro 58364
dne 58365
mp 56414 58360 58366
intro 58367
mp 56668 58368 4245
mp 56845 4245 58369
intro 58370
gen 58371
mp 56670 4245 58372
intro 58373
dne 58374
mp 56774 4245 58375
intro 58376
gen 58377
mp 56673 56703 58378
intro 58379
dne 58380
intro 58381
mp 56457 4245 4245
intro 58383
intro 58384
mp 56459 4245 58385
intro 58386
dne 58387
mp 56457 58382 58388
intro 58389
mp 56450 4245 4245
intro 58391
intro 58392
mp 56459 4245 58393
intro 58394
dne 58395
mp 56450 58390 58396
intro 58397
mp 56460 58398 4245
mp 56658 4245 58399
intro 58400
gen 58401
mp 56462 4245 58402
intro 58403
dne 58404
mp 56603 4245 58405
intro 58406
gen 58407
mp 56465 56549 58408
intro 58409
dne 58410
intro 58411
mp 971 4245 4245
intro 58413
intro 58414
mp 973 4245 58415
intro 58416
dne 58417
mp 971 58412 58418
intro 58419
mp 955 4245 4245
intro 58421
intro 58422
mp 973 4245 58423
intro 58424
dne 58425
mp 955 58420 58426
intro 58427
mp 974 4245 4245
intro 58429
intro 58430
mp 976 4245 58431
intro 58432
dne 58433
mp 974 58428 58434
intro 58435
mp 937 4245 4245
intro 58437
intro 58438
mp 976 4245 58439
intro 58440
dne 58441
mp 937 58436 58442
intro 58443
mp 977 4245 4245
intro 58445
intro 58446
mp 979 4245 58447
intro 58448
dne 58449
mp 977 58444 58450
intro 58451
mp 979 4245 54164
intro 58453
dne 58454
mp 253 58452 58455
intro 58456
mp 980 4245 4245
intro 58458
intro 58459
mp 982 4245 58460
intro 58461
dne 58462
mp 980 58457 58463
intro 58464
mp 982 4245 54180
intro 58466
dne 58467
mp 237 58465 58468
intro 58469
mp 983 58470 4245
mp 56438 4245 58471
intro 58472
gen 58473
mp 985 4245 58474
intro 58475
dne 58476
mp 56384 4245 58477
intro 58478
gen 58479
mp 988 4245 58480
intro 58481
dne 58482
mp 56329 4245 58483
intro 58484
gen 58485
mp 991 4245 58486
intro 58487
dne 58488
mp 56274 4245 58489
intro 58490
gen 58491
mp 994 4245 58492
intro 58493
dne 58494
intro 58495
gen 58496
gen 58497
gen 58498
gen 58499
gen 58500
mp 1074 56235 58501
intro 58502
imp 58205 89
all 58504
imp 863 89
all 58506
imp 58507 89
= 889 470
imp 58509 89
all 58510
imp 58511 89
imp 58512 89
imp 459 58513
imp 58514 89
imp 58515 89
all 58516
imp 58517 89
all 58518
spec 487 260 4245
spec 58519 283 58520
spec 58508 5 58521
* 707 295
s 58523
= 7 58524
imp 58525 89
all 58526
imp 58527 89
* 1 58524
+ 58529 5
= 293 58530
imp 58531 89
all 58532
imp 58533 89
imp 58534 89
imp 58528 58535
imp 58536 89
= 174 535
imp 58538 89
all 58539
imp 58540 89
* 1 535
+ 58542 17
= 260 58543
imp 58544 89
all 58545
imp 58546 89
imp 58547 89
imp 58541 58548
imp 58549 89
= 7 535
imp 58551 89
all 58552
imp 58553 89
+ 58542 5
= 260 58555
imp 58556 89
all 58557
imp 58558 89
imp 58559 89
imp 58554 58560
imp 58561 89
* 707 260
s 58563
= 174 58564
imp 58565 89
all 58566
imp 58567 89
* 1 58564
+ 58569 17
= 267 58570
imp 58571 89
all 58572
imp 58573 89
imp 58574 89
imp 58568 58575
imp 58576 89
= 7 58564
imp 58578 89
all 58579
imp 58580 89
+ 58569 5
= 267 58582
imp 58583 89
all 58584
imp 58585 89
imp 58586 89
imp 58581 58587
imp 58588 89
imp 58589 109
imp 58577 58590
* 709 267
s 58592
= 174 58593
imp 58594 89
all 58595
imp 58596 89
* 1 58593
+ 58598 17
= 295 58599
imp 58600 89
all 58601
imp 58602 89
imp 58603 89
imp 58597 58604
imp 58605 89
= 7 58593
imp 58607 89
all 58608
imp 58609 89
+ 58598 5
= 295 58611
imp 58612 89
all 58613
imp 58614 89
imp 58615 89
imp 58610 58616
imp 58617 89
imp 58618 109
imp 58606 58619
all 58620
spec 55124 17 55145
spec 58621 1 58622
spec 58591 5 58623
= 708 283
imp 58625 89
all 58626
imp 58627 89
imp 58537 58589
imp 58628 58629
imp 56509 831
imp 816 58631
all 58632
spec 58633 17 4245
spec 58630 1 58634
mp 50175 58635 4245
mp 58205 58636 4245
mp 58562 58624 58637
mp 58550 58638 4245
subst 58537 1 5 58639 4245
mp 56989 4245 58640
intro 58641
gen 58642
mp 58505 58522 58643
intro 58644
dne 58645
intro 58646
intro 58647
intro 58648
gen 58649
gen 58650
gen 58651
gen 58652
gen 58653
gen 58654
gen 58655
mp 888 58503 58656
intro 58657
imp 515 421
imp 382 58659
all 58660
= 50375 5
imp 58662 89
all 58663
imp 58664 89
imp 58665 89
imp 58661 58666
imp 58667 89
imp 58668 89
imp 382 58669
imp 58670 89
imp 58671 89
all 58672
+ 260 117
+ 58674 1
= 58675 5
imp 58676 89
all 58677
imp 58678 89
imp 58679 89
imp 424 58680
imp 58681 89
imp 58682 89
imp 382 58683
imp 58684 89
imp 58685 89
all 58686
imp 58687 89
spec 434 118 4245
spec 58688 5 58689
= 708 8844
imp 58691 89
all 58692
imp 58693 89
+ 8849 132
= 17 58695
imp 58696 89
all 58697
imp 58698 89
imp 58699 89
imp 58694 58700
imp 58701 89
imp 23855 56482
all 58703
all 58704
imp 58705 89
imp 58702 58706
imp 58707 89
imp 58708 89
all 58709
imp 58710 89
imp 58711 89
all 58712
imp 58713 89
imp 831 784
imp 816 58715
all 58716
all 58717
imp 58718 89
all 58719
= 8 283
imp 58721 89
all 58722
imp 58723 89
imp 58724 421
imp 382 58725
all 58726
imp 863 784
imp 23855 58728
all 58729
all 58730
imp 58731 89
all 58732
imp 58733 89
imp 32529 58734
imp 58727 58735
imp 382 58736
imp 56509 784
imp 659 58738
all 58739
all 58740
imp 58741 89
all 58742
imp 58743 89
imp 30053 58744
imp 424 58745
imp 382 58746
all 58747
imp 57684 784
imp 659 58749
all 58750
all 58751
imp 58752 89
all 58753
imp 58754 89
imp 25834 58755
imp 424 58756
imp 382 58757
all 58758
all 58759
spec 797 132 4245
spec 58760 117 58761
spec 58748 17 58762
spec 58737 1 58763
mp 382 58764 4245
mp 58661 58765 4245
= 5600 50374
imp 58767 89
all 58768
imp 58769 89
= 2951 58674
imp 58771 89
all 58772
imp 58773 89
imp 58679 32529
imp 58774 58775
imp 113 30053
imp 30752 58777
all 58778
spec 130 132 4245
spec 58779 9197 58780
spec 58776 1 58781
= 9197 9197
spec 58768 5 4245
refl 9197
law 58785
mp 58783 58784 58786
intro 58787
mp 58770 58782 58788
mp 58665 58789 4245
mp 7408 58766 58790
* 938 5
s 58792
= 956 58793
imp 58794 89
all 58795
imp 58796 89
* 1 58793
+ 58798 283
= 17 58799
imp 58800 89
all 58801
imp 58802 89
imp 58803 89
imp 58797 58804
imp 58805 89
imp 25028 56510
all 58807
all 58808
imp 58809 89
imp 58806 58810
imp 58811 89
imp 58812 89
all 58813
imp 58814 89
imp 58815 89
all 58816
imp 58817 89
= 708 8829
imp 58819 89
all 58820
imp 58821 89
+ 8834 132
= 5 58823
imp 58824 89
all 58825
imp 58826 89
imp 58827 89
imp 58822 58828
imp 58829 89
= 132 54281
imp 58831 89
all 58832
imp 58833 89
imp 58834 89
imp 54279 58835
imp 58836 89
= 117 54281
imp 58838 89
all 58839
imp 58840 89
imp 58841 89
imp 54279 58842
imp 58843 89
imp 58837 58844
imp 23855 58845
all 58846
all 58847
imp 58848 89
imp 58830 58849
imp 58850 89
imp 58851 89
all 58852
imp 58724 567
imp 382 58854
all 58855
imp 49384 645
imp 382 58857
all 58858
* 938 132
s 58860
= 174 58861
imp 58862 89
all 58863
imp 58864 89
* 1 58861
+ 58866 17
= 5 58867
imp 58868 89
all 58869
imp 58870 89
imp 58871 89
imp 58865 58872
imp 58873 89
= 283 667
imp 58875 89
all 58876
imp 58877 89
imp 58878 89
imp 665 58879
imp 58880 89
imp 58881 681
imp 25028 58882
all 58883
all 58884
imp 58885 89
imp 58874 58886
imp 58887 89
imp 58888 89
all 58889
imp 58890 89
imp 417 58891
imp 58859 58892
imp 641 58893
imp 417 519
imp 382 58895
all 58896
= 5 58543
imp 58898 89
all 58899
imp 58900 89
imp 58901 89
imp 58541 58902
imp 58903 89
= 260 824
imp 58905 89
all 58906
imp 58907 89
imp 58908 89
imp 822 58909
imp 58910 89
= 117 824
imp 58912 89
all 58913
imp 58914 89
imp 58915 89
imp 822 58916
imp 58917 89
imp 58911 58918
imp 659 58919
all 58920
all 58921
imp 58922 89
imp 58904 58923
imp 58924 89
imp 58925 89
all 58926
imp 58927 89
imp 515 58928
imp 58897 58929
imp 511 58930
all 58931
spec 697 1 4245
spec 696 5 58933
spec 58932 117 58934
spec 58894 17 58935
mp 378 58936 4245
mp 58856 58937 4245
= 58675 17
imp 58939 89
all 58940
imp 58941 89
= 118 58674
imp 58943 89
all 58944
imp 58945 89
= 133 29603
imp 58947 89
all 58948
imp 58949 89
+ 29603 1
= 58951 5
imp 58952 89
all 58953
imp 58954 89
imp 58955 769
imp 58950 58956
spec 7411 50374 7412
spec 58957 5 58958
= 16957 50374
spec 58944 283 4245
spec 47644 283 47645
mp 58960 58961 58962
intro 58963
mp 58946 58959 58964
mp 58942 58965 4245
mp 122 58938 58966
= 939 958
imp 58968 89
all 58969
imp 58970 89
+ 963 260
= 17 58972
imp 58973 89
all 58974
imp 58975 89
imp 58976 89
imp 58971 58977
imp 58978 89
= 174 293
imp 58980 89
all 58981
imp 58982 89
imp 57487 477
imp 58983 58984
all 58985
all 58986
imp 58987 89
imp 58979 58988
imp 58989 89
imp 58990 89
all 58991
imp 58992 89
imp 58993 89
all 58994
imp 58995 89
spec 58994 1 4245
imp 863 58844
imp 23855 58998
all 58999
all 59000
imp 59001 89
imp 58830 59002
imp 59003 89
spec 58813 17 4245
mp 58830 4245 4245
= 283 53999
imp 59007 89
all 59008
imp 59009 89
imp 59010 89
imp 53998 59011
imp 59012 89
= 132 53999
imp 59014 89
all 59015
imp 59016 89
imp 59017 89
imp 53998 59018
imp 59019 89
imp 59013 59020
imp 8823 59021
= 283 824
imp 59023 89
all 59024
imp 59025 89
imp 59026 89
imp 822 59027
imp 59028 89
imp 58911 59029
imp 58983 59030
all 59031
spec 59032 5 4245
spec 59022 1 59033
mp 23855 59034 4245
imp 54941 59013
imp 8823 59036
imp 57487 58911
imp 58983 59038
all 59039
spec 59040 5 4245
spec 59037 1 59041
mp 23855 59042 4245
mp 863 59043 4245
mp 58837 59035 59044
intro 59045
intro 59046
gen 59047
gen 59048
mp 59001 59006 59049
intro 59050
mp 59004 59005 59051
intro 59052
mp 58815 58997 59053
intro 59054
intro 59055
mp 58848 4245 4245
intro 59057
intro 59058
mp 58850 4245 59059
intro 59060
dne 59061
mp 58848 59056 59062
intro 59063
intro 59006
intro 59065
mp 58850 4245 59066
intro 59067
dne 59068
mp 58830 59064 59069
intro 59070
mp 58851 59071 4245
mp 58996 4245 59072
intro 59073
gen 59074
mp 58853 58967 59075
intro 59076
dne 59077
mp 58818 4245 59078
intro 59079
gen 59080
mp 58720 58791 59081
intro 59082
dne 59083
intro 59084
mp 58665 4245 4245
intro 59086
intro 59087
mp 58667 4245 59088
intro 59089
dne 59090
mp 58665 59085 59091
intro 59092
mp 58661 4245 4245
intro 59094
intro 59095
mp 58667 4245 59096
intro 59097
dne 59098
mp 58661 59093 59099
intro 59100
mp 58668 4245 4245
intro 59102
intro 59103
mp 58670 4245 59104
intro 59105
dne 59106
mp 58668 59101 59107
intro 59108
mp 382 4245 4245
intro 59110
intro 59111
mp 58670 4245 59112
intro 59113
dne 59114
mp 382 59109 59115
intro 59116
mp 58671 59117 4245
mp 58714 4245 59118
intro 59119
gen 59120
mp 58673 58690 59121
intro 59122
dne 59123
gen 59124
gen 59125
gen 59126
gen 59127
mp 848 58658 59128
intro 59129
imp 831 58844
imp 3373 59131
all 59132
all 59133
imp 59134 89
all 59135
imp 59136 89
imp 417 59137
all 59138
spec 59138 5 4245
mp 33605 59140 33636
intro 59141
= 174 707
imp 59143 89
all 59144
imp 59145 89
imp 59146 59131
all 59147
all 59148
imp 59149 89
all 59150
imp 59151 89
imp 574 59152
imp 59138 59153
all 59154
= 2 17
imp 59156 89
all 59157
imp 59158 89
= 174 0
imp 59160 89
all 59161
imp 59162 89
imp 59163 785
all 59164
all 59165
imp 59166 89
all 59167
imp 59168 89
imp 59159 59169
ind 59138
= 0 470
imp 59172 89
all 59173
imp 59174 89
imp 59175 89
imp 459 59176
imp 59177 89
imp 54288 59178
imp 59163 59179
all 59180
all 59181
spec 59167 0 4245
imp 102 1665
imp 259 59184
spec 30757 0 30758
spec 59185 5 59186
mp 59163 59187 4245
spec 102 5 4245
mp 59159 59188 59189
mp 30747 30748 59190
intro 59191
dne 59192
intro 59193
intro 59194
gen 59195
gen 59196
mp 59182 59183 59197
intro 59198
intro 59199
mp 59170 59171 59200
mp 417 4245 4245
= 174 709
imp 59203 89
all 59204
imp 59205 89
imp 863 681
imp 59206 59207
all 59208
all 59209
imp 59210 89
all 59211
imp 59212 89
imp 54006 89
all 59214
imp 831 89
all 59216
imp 59217 89
= 293 470
imp 59219 89
all 59220
imp 59221 89
imp 59222 89
imp 459 59223
imp 59224 89
imp 59225 89
all 59226
imp 59227 89
all 59228
spec 487 283 4245
spec 59229 132 59230
spec 59218 5 59231
= 174 938
imp 59233 89
all 59234
imp 59235 89
imp 56509 58918
imp 59236 59237
all 59238
all 59239
imp 59240 89
all 59241
imp 59242 89
= 174 57646
imp 59244 89
all 59245
imp 59246 89
+ 57651 17
= 5 59248
imp 59249 89
all 59250
imp 59251 89
imp 59252 89
imp 59247 59253
imp 59254 89
imp 59029 58918
imp 816 59256
all 59257
all 59258
imp 59259 89
imp 59255 59260
imp 59261 89
imp 59262 89
all 59263
= 59 260
imp 59265 89
all 59266
imp 59267 89
imp 58724 59268
imp 382 59269
all 59270
* 709 260
s 59272
= 174 59273
imp 59274 89
all 59275
imp 59276 89
* 1 59273
+ 59278 17
= 5 59279
imp 59280 89
all 59281
imp 59282 89
imp 59283 89
imp 59277 59284
imp 59285 89
= 260 856
imp 59287 89
all 59288
imp 59289 89
imp 59290 89
imp 854 59291
imp 59292 89
= 117 856
imp 59294 89
all 59295
imp 59296 89
imp 59297 89
imp 854 59298
imp 59299 89
imp 59293 59300
imp 23855 59301
all 59302
all 59303
imp 59304 89
imp 59286 59305
imp 59306 89
imp 59307 89
all 59308
imp 59309 89
imp 58724 59310
imp 59271 59311
imp 3491 59312
= 59 267
imp 59314 89
all 59315
imp 59316 89
imp 417 59317
imp 382 59318
all 59319
= 5 56982
imp 59321 89
all 59322
imp 59323 89
imp 59324 89
imp 56980 59325
imp 59326 89
= 267 56502
imp 59328 89
all 59329
imp 59330 89
imp 59331 89
imp 56500 59332
imp 59333 89
= 117 56502
imp 59335 89
all 59336
imp 59337 89
imp 59338 89
imp 56500 59339
imp 59340 89
imp 59334 59341
imp 659 59342
all 59343
all 59344
imp 59345 89
imp 59327 59346
imp 59347 89
imp 59348 89
all 59349
imp 59350 89
imp 49384 59351
imp 59320 59352
imp 23742 59353
all 59354
= 295 667
imp 59356 89
all 59357
imp 59358 89
imp 59359 89
imp 665 59360
imp 59361 89
imp 59362 681
imp 659 59363
all 59364
all 59365
imp 59366 89
imp 655 59367
imp 59368 89
imp 59369 89
all 59370
imp 59371 89
imp 417 59372
imp 648 59373
imp 641 59374
all 59375
all 59376
spec 697 5 4245
spec 59377 117 59378
spec 59355 17 59379
spec 59313 1 59380
mp 511 59381 4245
= 8 267
imp 59383 89
all 59384
imp 59385 89
imp 59386 59268
imp 382 59387
spec 59388 1 4245
mp 382 59389 4245
= 133 260
imp 59391 89
all 59392
imp 59393 89
= 25 283
imp 59395 89
all 59396
imp 59397 89
imp 7408 113
imp 59398 59399
spec 129 117 52070
spec 59400 283 59401
mp 515 59402 4245
mp 59394 59403 4245
mp 49384 59390 59404
intro 59405
intro 59406
gen 59407
mp 522 59382 59408
= 25 295
imp 59410 89
all 59411
imp 59412 89
imp 25834 113
imp 59413 59414
spec 129 260 52070
spec 59415 117 59416
= 8 295
imp 59418 89
all 59419
imp 59420 89
imp 54798 59421
imp 863 22970
all 59423
imp 58515 19164
all 59425
all 59426
spec 702 260 4245
spec 59427 283 59428
spec 59424 17 59429
spec 59422 1 59430
mp 54006 59431 4245
mp 59386 59417 59432
mp 32827 59433 4245
mp 515 59409 59434
= 174 940
imp 59436 89
all 59437
imp 59438 89
imp 57487 59300
imp 59439 59440
all 59441
all 59442
imp 59443 89
all 59444
imp 59445 89
spec 59444 1 4245
imp 37627 89
= 260 55113
imp 59449 89
all 59450
imp 59451 89
imp 59452 89
imp 55112 59453
imp 59454 89
= 132 55113
imp 59456 89
all 59457
imp 59458 89
imp 59459 89
imp 55112 59460
imp 59461 89
imp 59455 59462
imp 38562 59463
= 283 56502
imp 59465 89
all 59466
imp 59467 89
imp 59468 89
imp 56500 59469
imp 59470 89
imp 59334 59471
imp 25028 59472
all 59473
spec 59474 5 4245
spec 59464 1 59475
mp 816 59476 4245
= 7 54468
imp 59478 89
all 59479
imp 59480 89
+ 54473 5
= 896 59482
imp 59483 89
all 59484
imp 59485 89
imp 59486 89
imp 59481 59487
imp 59488 89
imp 59489 59455
imp 38562 59490
imp 57525 59334
imp 25028 59492
all 59493
spec 59494 5 4245
spec 59491 1 59495
mp 816 59496 4245
mp 56509 59497 4245
mp 59029 59477 59498
intro 59499
= 25 260
imp 59501 89
all 59502
imp 59503 89
imp 1517 1665
imp 126 59505
spec 215 5 4245
spec 59506 283 59507
= 255 6
imp 59509 89
all 59510
imp 59511 89
imp 59512 126
spec 405 5 4245
spec 59513 283 59514
mp 59236 59515 4245
mp 59504 59508 59516
mp 59448 59517 4245
mp 816 59500 59518
mp 58918 4245 59519
intro 59520
* 6 295
s 59522
= 174 59523
imp 59524 89
all 59525
imp 59526 89
* 1 59523
+ 59528 17
= 132 59529
imp 59530 89
all 59531
imp 59532 89
imp 59533 89
imp 59527 59534
imp 59535 89
subst 1119 5 283 4245 26318
* 938 293
s 59538
= 7 59539
imp 59540 89
all 59541
imp 59542 89
* 1 59539
+ 59544 5
= 889 59545
imp 59546 89
all 59547
imp 59548 89
imp 59549 89
imp 59543 59550
imp 59551 89
* 940 295
s 59553
= 7 59554
imp 59555 89
all 59556
imp 59557 89
* 1 59554
+ 59559 5
= 132 59560
imp 59561 89
all 59562
imp 59563 89
imp 59564 89
imp 59558 59565
imp 59566 89
= 708 59539
imp 59568 89
all 59569
imp 59570 89
+ 59544 132
= 889 59572
imp 59573 89
all 59574
imp 59575 89
imp 59576 89
imp 59571 59577
imp 59578 89
* 940 889
s 59580
= 956 59581
imp 59582 89
all 59583
imp 59584 89
* 1 59581
+ 59586 283
= 896 59587
imp 59588 89
all 59589
imp 59590 89
imp 59591 89
imp 59585 59592
imp 59593 89
= 7 59581
imp 59595 89
all 59596
imp 59597 89
+ 59586 5
= 896 59599
imp 59600 89
all 59601
imp 59602 89
imp 59603 89
imp 59598 59604
imp 59605 89
imp 59606 25347
imp 59594 59607
* 1464 896
s 59609
= 174 59610
imp 59611 89
all 59612
imp 59613 89
* 1 59610
+ 59615 17
= 894 59616
imp 59617 89
all 59618
imp 59619 89
imp 59620 89
imp 59614 59621
imp 59622 89
= 7 59610
imp 59624 89
all 59625
imp 59626 89
+ 59615 5
= 894 59628
imp 59629 89
all 59630
imp 59631 89
imp 59632 89
imp 59627 59633
imp 59634 89
imp 59635 109
imp 59623 59636
all 59637
* 254 894
s 59639
= 174 59640
imp 59641 89
all 59642
imp 59643 89
* 1 59640
+ 59645 17
= 1206 59646
imp 59647 89
all 59648
imp 59649 89
imp 59650 89
imp 59644 59651
imp 59652 89
= 7 59640
imp 59654 89
all 59655
imp 59656 89
+ 59645 5
= 1206 59658
imp 59659 89
all 59660
imp 59661 89
imp 59662 89
imp 59657 59663
imp 59664 89
imp 59665 109
imp 59653 59666
all 59667
all 59668
= 1204 610
imp 59670 89
all 59671
imp 59672 89
imp 59673 89
imp 609 59674
imp 59675 89
= 1204 285
imp 59677 89
all 59678
imp 59679 89
imp 59680 89
imp 282 59681
imp 59682 89
imp 59683 109
imp 59676 59684
all 59685
all 59686
all 59687
spec 764 293 4245
spec 59688 295 59689
spec 59669 283 59690
spec 59638 117 59691
spec 59608 1 59692
mp 59579 59693 4245
mp 59552 59694 4245
subst 59567 117 1 59695 4245
intro 59696
* 6 889
s 59698
= 174 59699
imp 59700 89
all 59701
imp 59702 89
* 1 59699
+ 59704 17
= 896 59705
imp 59706 89
all 59707
imp 59708 89
imp 59709 89
imp 59703 59710
imp 59711 89
subst 23575 283 5 59537 25774
subst 59712 5 283 59713 4245
mp 59552 59697 59714
subst 59536 283 5 59537 59715
mp 58918 4245 59716
intro 59717
mp 59448 59521 59718
intro 59719
dne 59720
intro 59721
intro 59722
gen 59723
gen 59724
mp 59240 59447 59725
intro 59726
intro 59727
mp 59259 4245 4245
intro 59729
intro 59730
mp 59261 4245 59731
intro 59732
dne 59733
mp 59259 59728 59734
intro 59735
mp 59255 4245 4245
intro 59737
intro 59738
mp 59261 4245 59739
intro 59740
dne 59741
mp 59255 59736 59742
intro 59743
mp 59262 59744 4245
mp 59446 4245 59745
intro 59746
gen 59747
mp 59264 59435 59748
intro 59749
dne 59750
mp 59243 4245 59751
intro 59752
gen 59753
mp 59215 59232 59754
intro 59755
dne 59756
mp 59213 4245 59757
intro 59758
gen 59759
mp 59136 59202 59760
intro 59761
dne 59762
intro 59763
spec 52069 17 52071
mp 107 59765 52073
mp 574 59766 4245
mp 417 59764 59767
intro 59768
intro 59769
gen 59770
mp 59155 59201 59771
mp 59139 59142 59772
intro 59773
intro 59774
intro 59775
gen 59776
gen 59777
gen 59778
gen 59779
mp 798 59130 59780
intro 59781
+ 618 5
= 59783 283
imp 59784 89
all 59785
imp 59786 89
imp 59787 89
imp 282 59788
imp 59789 89
+ 618 17
= 59791 283
imp 59792 89
all 59793
imp 59794 89
imp 59795 89
imp 609 59796
imp 59797 89
= 255 57646
imp 59799 89
all 59800
imp 59801 89
* 57646 1
+ 59803 117
= 59804 260
imp 59805 89
all 59806
imp 59807 89
imp 59808 89
imp 59802 59809
imp 59810 89
+ 59803 5
= 59812 260
imp 59813 89
all 59814
imp 59815 89
imp 59816 89
imp 57650 59817
imp 59818 89
imp 59819 1516
imp 59811 59820
* 59273 1
+ 59822 17
= 59823 267
imp 59824 89
all 59825
imp 59826 89
imp 59827 89
imp 59277 59828
imp 59829 89
= 7 59273
imp 59831 89
all 59832
imp 59833 89
+ 59822 5
= 59835 267
imp 59836 89
all 59837
imp 59838 89
imp 59839 89
imp 59834 59840
imp 59841 89
imp 59842 109
imp 59830 59843
all 59844
= 733 295
imp 59846 89
all 59847
imp 59848 89
imp 59849 89
imp 732 59850
imp 59851 89
= 441 295
imp 59853 89
all 59854
imp 59855 89
imp 59856 89
imp 439 59857
imp 59858 89
imp 59859 109
imp 59852 59860
all 59861
all 59862
spec 752 132 4245
spec 59863 454 59864
spec 59845 5 59865
spec 59821 1 59866
imp 57659 59819
* 661 1
+ 59869 5
= 59870 267
imp 59871 89
all 59872
imp 59873 89
imp 59874 89
imp 665 59875
imp 59876 89
imp 674 59877
all 59878
= 295 470
imp 59880 89
all 59881
imp 59882 89
imp 59883 89
imp 459 59884
imp 59885 89
= 461 295
imp 59887 89
all 59888
imp 59889 89
imp 59890 89
imp 459 59891
imp 59892 89
imp 59886 59893
all 59894
all 59895
spec 757 132 4245
spec 59896 117 59897
spec 59879 17 59898
spec 59868 5 59899
mp 617 59900 4245
mp 59798 59867 59901
spec 59868 1 59899
mp 292 59903 4245
mp 59790 59902 59904
intro 59905
intro 59906
gen 59907
gen 59908
gen 59909
gen 59910
gen 59911
mp 765 59782 59912
intro 59913
mp 459 4245 4245
intro 59915
intro 59916
mp 476 4245 59917
intro 59918
dne 59919
mp 459 4245 59920
mp 474 4245 4245
intro 59922
intro 59923
mp 476 4245 59924
intro 59925
dne 59926
spec 59793 1 4245
* 278 5
+ 59929 17
= 59930 1
subst 3386 132 470 4245 30733
= 59930 42
= 618 284
spec 66 455 4245
spec 59934 1 59935
refl 461
law 59937
subst 59933 460 469 59936 59938
subst 59931 470 132 59932 59939
mp 462 59928 59940
intro 59941
mp 59795 4245 59942
intro 59943
gen 59944
mp 473 59927 59945
intro 59946
dne 59947
mp 465 59921 59948
intro 59949
intro 59950
gen 59951
gen 59952
gen 59953
gen 59954
mp 758 59914 59955
intro 59956
imp 719 89
all 59958
+ 714 17
= 715 59960
= 4866 8953
= 132 117
imp 59962 59963
spec 49501 17 49502
spec 59964 714 59965
* 709 17
+ 59967 132
= 59968 1
* 709 1
+ 59970 117
+ 59967 117
= 59971 59972
= 255 709
imp 59974 89
all 59975
imp 59976 89
= 708 938
imp 59978 89
all 59979
imp 59980 89
+ 8843 117
= 59982 260
+ 59970 132
= 59984 260
imp 59985 209
imp 59983 59986
imp 59981 59987
= 956 940
imp 59989 89
all 59990
imp 59991 89
+ 58792 132
= 59993 267
* 938 1
+ 59995 283
= 59996 267
imp 59997 209
imp 59994 59998
imp 59992 59999
all 60000
= 939 1464
imp 60002 89
all 60003
imp 60004 89
+ 957 283
= 60006 295
* 940 1
+ 60008 17
= 60009 295
imp 60010 209
imp 60007 60011
imp 60005 60012
all 60013
all 60014
= 708 1248
imp 60016 89
all 60017
imp 60018 89
+ 5470 117
= 60020 293
* 1464 1
+ 60022 17
= 60023 293
imp 60024 209
imp 60021 60025
imp 60019 60026
all 60027
all 60028
all 60029
all 49436
spec 727 283 4245
spec 60031 132 60032
spec 60030 17 60033
spec 60015 117 60034
spec 60001 1 60035
spec 59988 5 60036
mp 59977 60037 4245
mp 719 60038 4245
mp 716 60039 4245
mp 113 50150 60040
= 59968 260
= 59971 260
imp 60043 417
imp 60042 60044
imp 51517 60045
= 939 940
imp 60047 89
all 60048
imp 60049 89
+ 58792 283
= 60051 267
+ 59995 132
= 60053 267
imp 60054 209
imp 60052 60055
imp 60050 60056
all 60057
+ 957 260
= 60059 295
imp 60060 60011
imp 51954 60061
all 60062
all 60063
spec 60030 117 60033
spec 60064 17 60065
spec 60058 5 60066
spec 60046 1 60067
mp 713 60068 4245
mp 716 60069 4245
mp 719 60070 4245
mp 209 60041 60071
subst 1119 5 1 60072 26318
subst 26207 1 5 60073 26216
refl 59960
law 60075
subst 59973 5 1 60074 60076
= 1 59982
refl 718
law 60079
subst 60078 718 283 4245 60080
subst 25168 718 59960 60077 60081
subst 59969 283 59960 60082 4245
mp 59961 59966 60083
mp 26227 4245 60084
intro 60085
gen 60086
mp 59959 4245 60087
intro 60088
dne 60089
mp 37 4245 60090
intro 60091
gen 60092
mp 736 4245 60093
intro 60094
dne 60095
intro 60096
mp 744 4245 4245
intro 60098
intro 60099
mp 746 4245 60100
intro 60101
dne 60102
mp 744 60097 60103
intro 60104
mp 439 4245 4245
intro 60106
intro 60107
mp 746 4245 60108
intro 60109
dne 60110
mp 439 60105 60111
intro 60112
mp 747 60113 4245
intro 60114
mp 737 4245 4245
intro 60116
intro 60117
mp 739 4245 60118
intro 60119
dne 60120
mp 737 60115 60121
intro 60122
intro 55711
intro 60124
mp 739 4245 60125
intro 60126
dne 60127
mp 732 60123 60128
intro 60129
mp 740 60130 4245
intro 60131
intro 60132
gen 60133
gen 60134
gen 60135
gen 60136
mp 753 59957 60137
intro 60138
s 59968
+ 60140 1
= 60141 59968
imp 60142 89
all 60143
imp 60144 89
spec 186 715 4245
+ 59982 1
= 60147 59968
imp 60148 89
all 60149
imp 60150 89
= 60141 59982
imp 60152 89
all 60153
imp 60154 89
* 938 117
+ 60156 283
s 60157
+ 60158 1
* 938 17
+ 60160 132
= 60159 60161
imp 60162 89
all 60163
imp 60164 89
+ 60161 1
= 60166 5
imp 60167 89
all 60168
imp 60169 89
= 60159 5
imp 60171 89
all 60172
imp 60173 89
imp 60170 60174
imp 60165 60175
* 940 132
+ 60177 260
s 60178
+ 60179 1
= 60180 17
imp 60181 89
all 60182
imp 60183 89
= 60180 5
imp 60185 89
all 60186
imp 60187 89
imp 113 60188
imp 60184 60189
all 60190
s 715
spec 130 60192 4245
spec 60191 718 60193
spec 60176 715 60194
+ 59967 709
+ 60196 1
= 60197 59982
imp 60198 89
all 60199
imp 60200 89
= 60141 60196
imp 60202 89
all 60203
imp 60204 89
+ 60156 938
= 60159 60206
imp 60207 89
all 60208
imp 60209 89
+ 60206 1
= 60211 5
imp 60212 89
all 60213
imp 60214 89
imp 60215 60174
imp 60210 60216
+ 714 707
spec 60191 60218 60193
spec 60217 718 60219
+ 59967 707
+ 60221 1
= 60222 60196
imp 60223 89
all 60224
imp 60225 89
= 60141 60221
imp 60227 89
all 60228
imp 60229 89
+ 60156 709
= 60159 60231
imp 60232 89
all 60233
imp 60234 89
+ 60231 1
= 60236 5
imp 60237 89
all 60238
imp 60239 89
imp 60240 60174
imp 60235 60241
+ 714 254
spec 60191 60243 60193
spec 60242 60218 60244
= 60192 60243
= 60140 1
imp 60247 60174
spec 115 60192 4245
spec 60248 60243 60249
= 1 60221
addS 714 117
law 60252
refl 60243
law 60254
subst 60251 60243 60192 60253 60255
mp 60246 60250 60256
mp 60230 60245 60257
+ 59967 1
= 60259 59967
imp 60260 89
all 60261
imp 60262 89
+ 60156 1
= 60264 60156
imp 60265 89
all 60266
imp 60267 89
+ 60156 5
= 60236 60269
imp 60270 89
all 60271
imp 60272 89
imp 25553 60273
imp 60268 60274
+ 60177 1
= 60276 60177
imp 60277 89
all 60278
imp 60279 89
+ 60177 17
+ 60281 1
+ 60177 5
= 60282 60283
imp 60284 89
all 60285
imp 60286 89
imp 113 60287
imp 60280 60288
all 60289
* 1464 283
+ 60291 1
= 60292 117
imp 60293 89
all 60294
imp 60295 89
+ 60291 17
+ 60297 1
= 60298 140
imp 60299 89
all 60300
imp 60301 89
imp 113 60302
imp 60296 60303
all 60304
all 60305
spec 149 714 4245
spec 60306 714 60307
spec 60290 254 60308
spec 60275 707 60309
spec 97 714 4245
mp 60263 60310 60311
mp 713 60312 4245
mp 60226 60258 60313
mp 60205 60220 60314
+ 8843 1
= 60316 59982
imp 60317 89
all 60318
imp 60319 89
= 60197 8843
imp 60321 89
all 60322
imp 60323 89
= 60211 60160
imp 60325 89
all 60326
imp 60327 89
+ 60160 1
= 60329 5
imp 60330 89
all 60331
imp 60332 89
imp 60333 60215
imp 60328 60334
+ 60177 940
+ 60336 1
= 60337 17
imp 60338 89
all 60339
imp 60340 89
= 60337 5
imp 60342 89
all 60343
imp 60344 89
imp 113 60345
imp 60341 60346
all 60347
spec 130 60218 4245
spec 60348 717 60349
spec 60335 718 60350
* 709 173
+ 60352 1
= 60353 8843
imp 60354 89
all 60355
imp 60356 89
= 60197 60352
imp 60358 89
all 60359
imp 60360 89
* 938 254
= 60211 60362
imp 60363 89
all 60364
imp 60365 89
+ 60362 1
= 60367 5
imp 60368 89
all 60369
imp 60370 89
imp 60371 60215
imp 60366 60372
* 707 6
spec 60348 60374 60349
spec 60373 717 60375
= 60218 60374
= 60196 1
imp 60378 60215
spec 115 60218 4245
spec 60379 60374 60380
= 1 60352
mulS 707 5
law 60383
refl 60374
law 60385
subst 60382 60374 60218 60384 60386
mp 60377 60381 60387
mp 60361 60376 60388
= 956 709
imp 60390 89
all 60391
imp 60392 89
= 939 938
imp 60394 89
all 60395
imp 60396 89
= 60367 58792
imp 60398 89
all 60399
imp 60400 89
imp 1665 60401
imp 60397 60402
= 1478 940
imp 60404 89
all 60405
imp 60406 89
* 940 17
+ 60408 1
= 60409 957
imp 60410 89
all 60411
imp 60412 89
imp 113 60413
imp 60407 60414
all 60415
* 1464 17
+ 60417 1
= 60418 153
imp 60419 89
all 60420
imp 60421 89
imp 113 60422
imp 29658 60423
all 60424
all 60425
spec 162 707 4245
spec 60426 707 60427
spec 60416 6 60428
spec 60403 1 60429
spec 97 707 4245
mp 60393 60430 60431
mp 191 60432 4245
mp 60357 60389 60433
mp 60324 60351 60434
= 718 718
spec 60318 17 4245
mp 60436 60437 60080
intro 60438
mp 60320 60435 60439
mp 60201 60315 60440
mp 60155 60195 60441
= 718 715
= 59982 1
imp 60444 60170
spec 115 718 4245
spec 60445 715 60446
= 1 59968
refl 715
law 60449
subst 60448 715 283 4245 60450
subst 60444 283 715 60451 4245
mp 60443 60447 60452
mp 60151 60442 60453
mp 60145 60146 60454
intro 60455
mp 191 60456 38547
intro 60457
dne 60458
intro 60459
intro 60460
intro 60461
gen 60462
gen 60463
gen 60464
gen 60465
gen 60466
gen 60467
mp 728 60139 60468
intro 60469
imp 26207 89
spec 215 1 4245
spec 214 5 60472
mp 209 60473 51182
spec 36650 1 36651
subst 26207 1 5 4245 26216
mp 109 60475 60476
mp 113 4245 60477
intro 60478
mp 60471 60474 60479
intro 60480
gen 60481
gen 60482
mp 706 60470 60483
intro 60484
+ 5 469
= 60486 132
spec 59396 469 4245
* 5 278
+ 17 60489
= 60490 1
spec 22229 469 22230
subst 60491 470 132 59932 60492
mp 60487 60488 60493
intro 60494
mp 59398 4245 60495
intro 60496
gen 60497
mp 473 59927 60498
intro 60499
dne 60500
intro 60501
gen 60502
gen 60503
gen 60504
gen 60505
mp 703 60485 60506
intro 60507
* 58271 1
* 57646 17
s 60510
= 60509 60511
imp 60512 89
all 60513
imp 60514 89
imp 1874 60515
all 60516
imp 60517 89
all 60518
imp 209 519
imp 382 60520
all 60521
* 6 260
s 60523
* 60524 1
* 262 17
s 60526
= 60525 60527
imp 60528 89
all 60529
imp 60530 89
imp 574 60531
all 60532
imp 60533 89
all 60534
imp 60535 89
imp 60522 60536
imp 511 60537
spec 591 17 4245
spec 60538 5 60539
mp 641 60540 4245
mp 648 60541 4245
+ 57651 117
= 5 60543
imp 60544 89
all 60545
imp 60546 89
imp 60547 89
imp 59802 60548
imp 60549 89
imp 831 58918
imp 816 60551
all 60552
all 60553
imp 60554 89
imp 60550 60555
imp 60556 89
imp 60557 89
all 60558
imp 60559 89
s 59929
* 277 283
+ 60562 17
* 60561 60563
+ 283 60564
= 60565 610
imp 60566 89
all 60567
imp 60568 89
imp 60569 89
imp 609 60570
imp 60571 89
* 59273 117
s 60573
* 59272 267
+ 60575 132
* 60574 60576
+ 267 60577
= 60578 667
imp 60579 89
all 60580
imp 60581 89
imp 60582 89
imp 665 60583
imp 60584 89
imp 674 60585
imp 659 60586
all 60587
all 60588
imp 60589 89
imp 60572 60590
imp 60591 89
s 460
* 454 132
+ 60594 5
* 60593 60595
+ 132 60596
spec 60558 60597 4245
= 25 277
imp 60599 89
all 60600
imp 60601 89
imp 126 59512
spec 180 5 4245
spec 60603 454 60604
= 133 277
imp 60606 89
all 60607
imp 60608 89
= 25 132
imp 60610 89
all 60611
imp 60612 89
imp 7408 126
imp 49380 60614
spec 50309 117 50310
spec 60615 454 60616
mp 60613 60617 4245
+ 43272 1
= 60619 277
imp 60620 89
all 60621
imp 60622 89
= 133 43272
imp 60624 89
all 60625
imp 60626 89
= 5600 22212
imp 60628 89
all 60629
imp 60630 89
+ 22212 1
= 60632 5
imp 60633 89
all 60634
imp 60635 89
imp 60636 7408
imp 60631 60637
spec 37959 223 37960
spec 60638 454 60639
= 117 223
spec 38295 223 38296
= 1 43272
refl 223
law 60644
subst 60643 223 117 43516 60645
mp 60641 60642 60646
mp 60627 60640 60647
= 60632 714
imp 60649 89
all 60650
imp 60651 89
imp 7408 60652
imp 48853 60653
= 238 709
imp 60655 89
all 60656
imp 60657 89
= 16785 8843
imp 60659 89
all 60660
imp 60661 89
imp 113 60662
imp 60658 60663
all 60664
spec 16800 173 16801
spec 60665 117 60666
spec 60654 117 60667
spec 373 17 4245
mp 48849 60668 60669
mp 36046 60670 36068
mp 60623 60648 60671
mp 60609 60618 60672
mp 60602 60605 60673
mp 609 4245 60674
* 1 60595
+ 60676 132
* 60677 455
+ 60678 5
= 60597 60679
spec 60567 60677 4245
s 618
* 60682 60563
+ 283 60683
* 1 60563
+ 60685 283
* 60686 278
+ 60687 17
= 60684 60688
s 59803
* 57645 260
+ 60691 5
* 60690 60692
+ 260 60693
* 1 60692
+ 60695 260
* 60696 57646
+ 60697 5
= 60694 60698
all 60699
s 59822
* 59272 17
+ 60702 5
* 60701 60703
+ 17 60704
* 1 60703
+ 60706 17
* 60707 59273
+ 60708 5
= 60705 60709
all 60710
all 60711
spec 604 454 4245
spec 60712 132 60713
spec 60700 5 60714
spec 60689 1 60715
mp 60680 60681 60716
intro 60717
mp 60569 60675 60718
intro 60719
mp 60572 4245 60720
= 59869 60577
imp 60722 89
all 60723
imp 60724 89
* 56976 1
= 60726 5
imp 60727 89
all 60728
imp 60729 89
= 26670 56982
imp 60731 89
all 60732
imp 60733 89
imp 60734 89
imp 56980 60735
imp 60736 89
imp 60730 60737
imp 56989 60738
+ 60691 117
* 60511 60740
= 174 58524
imp 60742 89
all 60743
imp 60744 89
+ 58529 17
= 293 60746
imp 60747 89
all 60748
imp 60749 89
imp 60750 89
imp 60745 60751
imp 60752 89
* 58524 1
= 60754 5
imp 60755 89
all 60756
imp 60757 89
= 26667 60746
imp 60759 89
all 60760
imp 60761 89
imp 60762 89
imp 60745 60763
imp 60764 89
imp 60758 60765
imp 60753 60766
all 60767
* 54573 1
= 60769 5
imp 60770 89
all 60771
imp 60772 89
= 20531 54579
imp 60774 89
all 60775
imp 60776 89
imp 60777 89
imp 54577 60778
imp 60779 89
imp 60773 60780
imp 54586 60781
all 60782
all 60783
= 14503 610
imp 60785 89
all 60786
imp 60787 89
imp 60788 89
imp 609 60789
imp 60790 89
imp 622 60791
imp 57994 60792
all 60793
all 60794
all 60795
spec 636 260 4245
spec 60796 283 60797
spec 60784 5 60798
spec 60768 1 60799
spec 60739 60741 60800
mp 674 60801 4245
= 59869 60574
imp 60803 89
all 60804
imp 60805 89
* 938 267
s 60807
* 60808 132
s 60809
= 60726 60810
imp 60811 89
all 60812
imp 60813 89
* 60810 5
= 60726 60815
imp 60816 89
all 60817
imp 60818 89
imp 60814 60819
= 60754 17
imp 60821 89
all 60822
imp 60823 89
= 60754 69
imp 60825 89
all 60826
imp 60827 89
imp 60824 60828
all 60829
spec 402 58271 4245
spec 60830 60511 60831
spec 60820 60740 60832
* 58059 1
= 60834 60810
imp 60835 89
all 60836
imp 60837 89
imp 23759 60838
spec 60839 5 4245
mp 659 60840 4245
mp 60806 60833 60841
mp 60725 60802 60842
intro 60843
intro 60844
gen 60845
gen 60846
mp 60589 60721 60847
intro 60848
mp 60592 60598 60849
intro 60850
mp 60560 4245 60851
intro 60852
gen 60853
mp 60519 60542 60854
intro 60855
dne 60856
intro 60857
intro 60858
intro 60859
gen 60860
gen 60861
gen 60862
gen 60863
mp 698 60508 60864
intro 60865
mp 609 4245 4245
intro 60867
intro 60868
mp 616 4245 60869
intro 60870
dne 60871
mp 609 4245 60872
mp 614 4245 4245
intro 60874
intro 60875
mp 616 4245 60876
intro 60877
dne 60878
= 13008 60543
imp 60880 89
all 60881
imp 60882 89
= 59803 17
imp 60884 89
all 60885
+ 59278 132
= 12999 60887
imp 60888 89
all 60889
imp 60890 89
* 8 57646
+ 60892 117
= 13008 60893
spec 60889 8 4245
* 18 59273
+ 60896 132
= 8953 60897
* 5 57646
+ 60899 117
subst 22755 260 60900 4245 23073
* 17 59273
+ 60902 132
+ 60903 1
= 60904 60897
* 59273 5
= 1 60906
refl 59803
law 60908
subst 60907 59803 17 4245 60909
subst 1099 17 59803 60910 9090
+ 60903 60906
= 60912 1
* 1 41389
* 5 41389
+ 1448 117
+ 60915 60916
+ 5 60917
+ 12314 60918
+ 60914 60919
+ 1 60920
= 1 60897
= 60897 1
+ 60915 1448
+ 5 60924
+ 12314 60925
+ 60914 60926
+ 1 60927
+ 60928 117
* 5 42830
* 17 42830
+ 60931 3107
+ 17 60932
+ 1303 60933
+ 60930 60934
+ 5 60935
+ 60936 132
= 60937 1
+ 60927 117
+ 1 60939
+ 60935 132
+ 5 60941
= 60942 8
= 60941 1
+ 60926 117
+ 60914 60945
+ 60934 132
+ 60930 60947
+ 60930 1
= 60948 60949
= 60947 1
+ 60925 117
+ 12314 60952
+ 60933 132
+ 1303 60954
= 60955 48646
= 60954 1
+ 60924 117
+ 5 60958
+ 60932 132
+ 17 60960
= 60961 25
+ 60932 1
+ 60931 22111
= 60963 60964
* 260 267
* 117 60966
+ 60967 5
+ 60968 1
+ 60967 8
= 60969 60970
all 60971
spec 23 60915 4245
spec 60972 1448 60973
spec 60965 117 60974
refl 60959
law 60976
subst 60962 60958 60917 60975 60977
+ 60933 1
+ 17 60963
= 60979 60980
+ 117 8
= 164 60982
all 60983
spec 23 5 4245
spec 60984 60924 60985
spec 60981 117 60986
subst 60957 60959 60918 60978 60987
refl 60953
law 60989
subst 60956 60952 60918 60988 60990
+ 60934 1
+ 1303 60979
= 60992 60993
+ 21502 5
+ 60995 1
+ 21502 8
= 60996 60997
all 60998
spec 23 12314 4245
spec 60999 60925 61000
spec 60994 117 61001
subst 60951 60953 60919 60991 61002
refl 60946
law 61004
subst 60950 60945 60919 61003 61005
+ 60935 1
+ 60930 60992
= 61007 61008
* 17 60966
+ 61010 5
+ 61011 1
+ 61010 8
= 61012 61013
all 61014
spec 23 60914 4245
spec 61015 60926 61016
spec 61009 117 61017
subst 60944 60946 60920 61006 61018
refl 60940
law 61020
subst 60943 60939 60920 61019 61021
+ 60936 1
+ 5 61007
= 61023 61024
spec 23 1 4245
spec 22 60927 61026
spec 61025 117 61027
subst 60938 60940 60921 61022 61028
= 60897 4866
= 60896 1
+ 41389 283
+ 51 61032
* 13 61033
+ 42830 260
+ 51 61035
* 50228 61036
= 61037 1
+ 60914 12314
+ 1 61039
+ 61040 60925
+ 60930 1303
+ 5 61042
+ 61043 60933
= 61044 1
+ 61039 60925
+ 1 61046
+ 61042 60933
+ 5 61048
= 61049 8
+ 61042 1
+ 60930 48646
= 61051 61052
spec 61015 12314 61016
spec 61053 60925 61054
refl 61047
law 61056
subst 61050 61046 60927 61055 61057
+ 61043 1
+ 5 61051
= 61059 61060
spec 22 61039 61026
spec 61061 60925 61062
subst 61045 61047 60928 61058 61063
* 1 61033
* 5 61033
+ 61065 61066
* 5 61036
* 17 61036
+ 61068 61069
= 61070 1
+ 61040 61066
+ 61043 61069
= 61073 61059
= 61069 1
* 5 61032
+ 39403 61076
* 17 61035
+ 47935 61078
= 61079 1
+ 5 61076
+ 17 61078
= 61082 25
+ 42830 1
* 17 61084
+ 60931 70
= 61085 61086
spec 47111 41389 47112
spec 61087 283 61088
refl 61081
law 61090
subst 61083 61076 60924 61089 61091
+ 1 61078
= 61079 61093
refl 61077
law 61095
subst 61094 39403 5 53232 61096
subst 61080 61081 60925 61092 61097
spec 53244 61032 53245
subst 61075 61077 60925 61098 61099
refl 61072
law 61101
subst 61074 61066 60925 61100 61102
+ 1 61069
= 61070 61104
= 61068 1
* 1 61032
+ 52 61107
* 5 61035
+ 39403 61109
= 61110 1
+ 1 61107
+ 5 61109
= 61113 8
* 5 61084
+ 60930 59
= 61115 61116
spec 74 1 4245
spec 73 41389 61118
spec 61117 283 61119
refl 61112
law 61121
subst 61114 61107 61039 61120 61122
+ 1 61109
= 61110 61124
refl 61108
law 61126
subst 61125 52 1 39408 61127
subst 61111 61112 61040 61123 61128
* 5 238
+ 39403 59
= 61130 61131
spec 73 51 61118
spec 61132 61032 61133
subst 61106 61108 61040 61129 61134
refl 61067
law 61136
subst 61105 61065 61040 61135 61137
subst 61071 61072 61041 61103 61138
* 50228 1
+ 59 70
= 61140 61141
spec 80 1 4245
spec 79 5 61143
spec 61142 61033 61144
subst 61038 61067 61041 61139 61145
subst 61038 61041 60928 61064 61146
* 13 57646
* 50228 59273
= 61149 61140
= 59273 1
+ 61032 51
+ 61035 51
= 61153 1
+ 41389 12451
+ 42830 238
+ 51 61084
= 61156 61157
+ 60966 8
+ 60966 1
+ 5 61160
= 61159 61161
all 61162
spec 34 41389 4245
spec 61163 51 61164
spec 61158 283 61165
+ 41389 2184
+ 42830 4106
= 61168 61084
spec 14708 51 14709
refl 61167
law 61171
subst 61169 2184 12451 61170 61172
+ 61035 1
+ 42830 2951
= 61174 61175
+ 60966 5
+ 61177 1
= 61178 61159
all 61179
spec 23 41389 4245
spec 61180 283 61181
spec 61176 51 61182
subst 61154 61167 61155 61173 61183
subst 61154 61155 61033 61166 61184
s 61032
= 1 61153
+ 61032 0
s 61188
+ 61035 0
s 61190
= 61191 198
add0 61032
law 61193
refl 61189
law 61195
subst 61192 61188 61032 61194 61196
addS 61032 0
law 61198
subst 61154 61189 61186 61197 61199
refl 61152
law 61201
subst 61187 61152 61186 61200 61202
= 59273 198
= 59272 1
* 4624 283
* 12451 260
= 61207 1
+ 283 41389
spec 14708 41389 14709
+ 22212 41389
+ 22214 42830
+ 1 42830
= 61212 61213
refl 61211
law 61215
subst 61214 22212 283 22217 61216
* 12451 1
+ 55 1304
= 61218 61219
spec 4945 132 4946
spec 61220 283 61221
subst 61208 61211 61209 61217 61222
subst 61208 61209 61032 61210 61223
= 59272 1307
refl 57645
law 61226
subst 61225 707 4624 12669 61227
subst 61205 61206 61032 61224 61228
refl 57646
law 61230
subst 61204 57645 61032 61229 61231
subst 61151 61186 61152 61203 61232
subst 61151 61152 61033 61185 61233
refl 61148
law 61235
subst 61150 57646 61033 61234 61236
= 60896 59278
refl 60892
law 61239
subst 61238 8 13 50959 61240
subst 61031 61148 61034 61237 61241
subst 61031 61034 60928 61147 61242
refl 60893
law 61244
subst 61030 60892 60928 61243 61245
subst 60923 60929 60921 61029 61246
subst 60922 60893 60921 61247 61245
+ 60918 61040
+ 3107 132
+ 60931 61250
+ 17 61251
+ 61252 61043
= 61253 1
+ 12314 60917
+ 60914 61255
+ 1 61256
+ 5 61257
+ 1303 61251
+ 60930 61259
+ 5 61260
+ 17 61261
= 61262 1
+ 5 61256
+ 1 61264
+ 17 61260
+ 5 61266
= 61267 8
= 61266 1
+ 5 61255
+ 60914 61270
+ 17 61259
+ 60930 61272
= 61273 60949
+ 17 48646
+ 1303 25
= 61275 61276
+ 5 118
= 60982 61278
all 61279
spec 34 5 4245
spec 61280 12314 61281
spec 61277 60917 61282
refl 61271
law 61284
subst 61274 61270 60919 61283 61285
+ 17 60949
+ 60930 25
= 61287 61288
spec 61280 60914 61281
spec 61289 61255 61290
subst 61269 61271 60920 61286 61291
refl 61265
law 61293
subst 61268 61264 60920 61292 61294
spec 61280 1 61281
spec 32 61256 61296
subst 61263 61265 60921 61295 61297
+ 60917 61040
+ 5 61299
+ 61251 61043
+ 17 61301
= 61302 25
= 61301 1
+ 12314 60916
+ 60914 61305
+ 1 61306
+ 60915 61307
+ 1303 61250
+ 60930 61309
+ 5 61310
+ 60931 61311
= 61312 1
+ 60915 61306
+ 1 61314
+ 60931 61310
+ 5 61316
= 61317 8
= 61316 1
+ 60915 61305
+ 60914 61320
+ 60931 61309
+ 60930 61322
= 61323 60949
+ 60931 48646
+ 60931 1
+ 1303 61326
= 61325 61327
+ 60967 1
+ 5 61329
= 60970 61330
all 61331
spec 34 60915 4245
spec 61332 12314 61333
spec 61328 60916 61334
refl 61321
law 61336
subst 61324 61320 61255 61335 61337
+ 60931 60949
+ 60930 61326
= 61339 61340
spec 61332 60914 61333
spec 61341 61305 61342
subst 61319 61321 61256 61338 61343
refl 61315
law 61345
subst 61318 61314 61256 61344 61346
+ 60931 8
+ 5 61326
= 61348 61349
spec 61332 1 61333
spec 61350 61306 61351
subst 61313 61315 61257 61347 61352
+ 60916 61040
+ 60915 61354
+ 61250 61043
+ 60931 61356
= 61357 61326
= 61356 1
+ 60914 48644
+ 1 61360
+ 1448 61361
+ 1303 132
+ 60930 61363
+ 5 61364
+ 3107 61365
= 61366 1
+ 1448 61360
+ 1 61368
+ 3107 61364
+ 5 61370
= 61371 8
= 61370 1
+ 1448 48644
+ 60914 61374
+ 3107 61363
+ 60930 61376
= 61377 60949
+ 3107 48646
+ 1303 22111
= 61379 61380
spec 22172 12314 22173
spec 61381 117 61382
refl 61375
law 61384
subst 61378 61374 61305 61383 61385
+ 3107 60949
+ 60930 22111
= 61387 61388
spec 22172 60914 22173
spec 61389 48644 61390
subst 61373 61375 61306 61386 61391
refl 61369
law 61393
subst 61372 61368 61306 61392 61394
+ 3107 8
+ 5 22111
= 61396 61397
spec 22172 1 22173
spec 61398 61360 61399
subst 61367 61369 61307 61395 61400
+ 117 61040
+ 1448 61402
+ 132 61043
+ 3107 61404
= 61405 22111
= 61404 1
+ 117 61039
+ 1 61408
+ 132 61042
+ 5 61410
= 61411 8
= 61410 1
+ 60914 48654
+ 60930 39850
= 61415 60949
refl 61414
law 61417
subst 61416 48654 48644 48655 61418
+ 132 60949
+ 60930 133
= 61420 61421
+ 283 8
+ 5 5600
= 61423 61424
all 61425
spec 34 117 4245
spec 61426 60914 61427
spec 61422 12314 61428
subst 61413 61414 61360 61419 61429
refl 61409
law 61431
subst 61412 61408 61360 61430 61432
spec 61426 1 61427
spec 47796 61039 61434
subst 61407 61409 61361 61433 61435
refl 61403
law 61437
subst 61406 61402 61361 61436 61438
+ 61250 1
+ 3107 133
= 61440 61441
spec 22191 117 22192
spec 61442 61040 61443
subst 61359 61403 61362 61439 61444
subst 61359 61362 61307 61401 61445
refl 61355
law 61447
subst 61358 61354 61307 61446 61448
+ 61251 1
+ 60931 61440
= 61450 61451
spec 60972 60916 60973
spec 61452 61040 61453
subst 61304 61355 61308 61449 61454
subst 61304 61308 61257 61353 61455
refl 61300
law 61457
subst 61303 61299 61257 61456 61458
+ 61252 1
+ 17 61450
= 61460 61461
spec 60984 60917 60985
spec 61462 61040 61463
subst 61254 61300 61258 61459 61464
subst 61254 61258 60921 61298 61465
+ 60918 59803
+ 61252 60906
= 61468 61460
= 60906 1
* 61033 1
* 61036 5
= 61472 1
* 61032 1
+ 55 61474
* 61035 5
+ 239 61476
= 61477 1
+ 1 61474
+ 5 61476
= 61480 8
= 61476 1
+ 41390 1304
* 42830 5
+ 61484 3517
= 61485 1
+ 60914 1304
+ 60930 3517
= 61488 60949
refl 61487
law 61490
subst 61489 1304 12314 48657 61491
= 61485 48689
= 61484 1
* 132 12314
* 283 1303
= 61496 1
* 5193 283
* 1448 1
* 5 1304
= 61499 61500
spec 85 132 22142
spec 61501 283 61502
* 1775 283
* 1749 260
= 61505 1307
spec 41398 1 41399
refl 61504
law 61508
subst 61506 1775 5193 61507 61509
= 1 61505
spec 41411 1 41412
spec 41365 283 61512
subst 61511 61504 61495 61513 61509
subst 61497 61504 61498 61510 61514
subst 61497 61498 60914 61503 61515
* 283 3517
= 61517 1304
refl 41391
law 61519
subst 61518 1304 12314 48657 61520
* 42830 1
* 283 3519
= 61522 61523
spec 41411 283 41412
spec 61524 1 61525
subst 61494 41391 61495 61521 61526
subst 61494 61495 60914 61516 61527
refl 61483
law 61529
subst 61493 41390 60914 61528 61530
subst 61486 61487 61039 61492 61531
* 61035 1
+ 61522 3519
= 61533 61534
* 61177 1
* 60966 1
+ 61537 59
= 61536 61538
all 61539
spec 80 41389 4245
spec 61540 283 61541
spec 61535 1 61542
subst 61482 61483 61039 61532 61543
refl 61479
law 61545
subst 61481 61474 61039 61544 61546
+ 1 61476
= 61477 61548
spec 56 1 4245
refl 61475
law 61551
subst 61549 55 1 61550 61552
subst 61478 61479 61040 61547 61553
* 61036 1
+ 55 61533
= 61555 61556
spec 4945 61032 4946
spec 61557 1 61558
subst 61473 61475 61040 61554 61559
= 60906 64
subst 61561 57646 61033 61234 60909
subst 61470 61471 61040 61560 61562
refl 61467
law 61564
subst 61469 59803 61040 61563 61565
+ 1 60906
= 60912 61567
= 60903 1
= 60903 4866
= 60902 1
= 60902 70
refl 60899
law 61573
subst 61572 57646 61033 61234 61574
subst 61571 61066 60925 61100 61575
refl 60900
law 61577
subst 61570 60899 60925 61576 61578
subst 61569 60952 60918 60988 61579
+ 60900 59803
refl 61581
law 61582
subst 61568 60900 60918 61580 61583
subst 60913 61467 61249 61566 61584
subst 60913 61249 60921 61466 61585
subst 60913 60921 60893 61248 61586
subst 60905 59803 17 60911 61587
subst 60898 60900 260 60901 61588
mp 60894 60895 61589
intro 61590
mp 60891 4245 61591
intro 61592
gen 61593
mp 60886 4245 61594
intro 61595
dne 61596
mp 60883 4245 61597
intro 61598
gen 61599
mp 613 60879 61600
intro 61601
dne 61602
mp 627 60873 61603
intro 61604
intro 61605
intro 61606
gen 61607
gen 61608
gen 61609
gen 61610
gen 61611
mp 637 60866 61612
intro 61613
* 799 1907
+ 117 61615
= 61616 1
+ 17 41856
+ 5 61618
+ 46705 61619
+ 47411 61620
+ 46832 61621
+ 64 61622
* 5 1907
+ 61624 117
* 61625 707
+ 61626 17
= 1 61627
= 61627 1
+ 46705 61618
+ 47411 61630
+ 46832 61631
+ 64 61632
+ 61633 5
+ 117 41387
+ 46720 61635
+ 47413 61636
+ 46839 61637
+ 2511 61638
+ 61639 17
= 61640 1
+ 61632 5
+ 64 61642
+ 61638 17
+ 2511 61644
+ 2511 1
= 61645 61646
= 61644 1
+ 61631 5
+ 46832 61649
+ 61637 17
+ 46839 61651
= 61652 46963
= 61651 1
+ 61630 5
+ 47411 61655
+ 61636 17
+ 47413 61657
+ 47413 1
= 61658 61659
= 61657 1
+ 61618 5
+ 46705 61662
+ 61635 17
+ 46720 61664
+ 46720 1
= 61665 61666
= 61664 1
+ 5 41856
+ 17 61669
+ 117 25
+ 17 118
= 61671 61672
spec 47797 5 47798
spec 61673 41856 61674
+ 41856 5
+ 17 61676
+ 41387 17
+ 117 61678
= 61679 118
= 43566 43552
spec 15 41856 4245
spec 61681 5 61682
refl 61677
law 61684
subst 61680 61676 61669 61683 61685
+ 61635 1
+ 117 43566
= 61687 61688
spec 9201 41856 9202
spec 61689 5 61690
subst 61668 61677 61670 61686 61691
subst 61668 61670 61619 61675 61692
refl 61663
law 61694
subst 61667 61662 61619 61693 61695
+ 61636 1
+ 46720 61687
= 61697 61698
+ 46737 5
+ 61700 1
+ 46737 8
= 61701 61702
all 61703
spec 23 46705 4245
spec 61704 61618 61705
spec 61699 5 61706
subst 61661 61663 61620 61696 61707
refl 61656
law 61709
subst 61660 61655 61620 61708 61710
+ 61637 1
+ 47413 61697
= 61712 61713
* 17 41389
+ 61715 5
+ 61716 1
+ 61715 8
= 61717 61718
all 61719
spec 23 47411 4245
spec 61720 61630 61721
spec 61714 5 61722
subst 61654 61656 61621 61711 61723
refl 61650
law 61725
subst 61653 61649 61621 61724 61726
+ 61638 1
+ 46839 61712
= 61728 61729
+ 42167 5
+ 61731 1
+ 42167 8
= 61732 61733
all 61734
spec 23 46832 4245
spec 61735 61631 61736
spec 61730 5 61737
subst 61648 61650 61622 61727 61738
refl 61643
law 61740
subst 61647 61642 61622 61739 61741
+ 61639 1
+ 2511 61728
= 61743 61744
+ 61676 1
+ 41856 8
= 61746 61747
all 61748
spec 23 64 4245
spec 61749 61632 61750
spec 61745 5 61751
subst 61641 61643 61623 61742 61752
= 61627 42
= 61626 1
+ 47411 17
+ 64 61756
* 61757 4619
+ 47413 117
+ 2511 61759
* 61760 4624
= 61761 1
+ 64 46832
+ 61763 61631
+ 2511 46839
+ 61765 1
+ 2511 46963
= 61766 61767
spec 61749 46832 61750
spec 61768 61631 61769
* 64 4619
* 61756 4619
+ 61771 61772
* 2511 4624
* 61759 4624
+ 61774 61775
= 61776 1
+ 61763 61772
+ 61765 61775
= 61779 61766
= 61775 1
+ 47411 46705
+ 61782 61618
+ 47413 46720
+ 61784 1
+ 47413 61666
= 61785 61786
spec 61720 46705 61721
spec 61787 61618 61788
* 47411 4619
* 17 4619
+ 61790 61791
* 47413 4624
* 117 4624
+ 61793 61794
= 61795 1
+ 61782 61791
+ 61784 61794
= 61798 61785
= 61794 1
+ 47935 41856
+ 47937 41387
= 61802 43552
refl 61801
law 61804
subst 61803 47935 17 47941 61805
spec 47947 117 47948
subst 61800 61801 61618 61806 61807
refl 61797
law 61809
subst 61799 61791 61618 61808 61810
+ 1 61794
= 61795 61812
= 61793 1
* 47411 51
* 47411 117
+ 61815 61816
* 47413 51
* 47413 132
+ 61818 61819
= 61820 1
+ 47411 61816
+ 47413 61819
= 61823 61659
= 61819 1
* 41856 117
* 1 61826
* 41387 132
* 5 61828
= 61829 59
spec 41860 117 41861
refl 61827
law 61832
subst 61830 61826 46694 61831 61833
* 47413 1
* 5 41858
= 61835 61836
spec 85 41856 22142
spec 61837 117 61838
subst 61825 61827 46705 61834 61839
refl 61822
law 61841
subst 61824 61816 46705 61840 61842
+ 1 61819
= 61820 61844
spec 53 47411 4245
refl 61817
law 61847
subst 61845 61815 47411 61846 61848
subst 61821 61822 61782 61843 61849
* 47413 238
+ 61818 61835
= 61851 61852
* 61715 8
* 61715 5
* 61715 1
+ 61855 61856
= 61854 61857
all 61858
spec 74 47411 4245
spec 61859 51 61860
spec 61853 117 61861
subst 61814 61817 61782 61850 61862
refl 61792
law 61864
subst 61813 61790 61782 61863 61865
subst 61796 61797 61783 61811 61866
* 61759 1
+ 61835 391
= 61868 61869
* 61716 1
+ 61856 59
= 61871 61872
all 61873
spec 80 47411 4245
spec 61874 17 61875
spec 61870 4619 61876
subst 61781 61792 61783 61867 61877
subst 61781 61783 61631 61789 61878
refl 61778
law 61880
subst 61780 61772 61631 61879 61881
+ 1 61775
= 61776 61883
= 61774 1
* 64 51
+ 61886 47080
* 2511 51
* 2511 132
+ 61888 61889
= 61890 1
+ 64 47080
+ 2511 61889
= 61893 61646
refl 61892
law 61895
subst 61894 47080 46832 47085 61896
+ 1 61889
= 61890 61898
spec 53 64 4245
refl 61887
law 61901
subst 61899 61886 64 61900 61902
subst 61891 61892 61763 61897 61903
* 2511 238
+ 61888 47081
= 61905 61906
* 41856 8
+ 47471 46884
= 61908 61909
all 61910
spec 74 64 4245
spec 61911 51 61912
spec 61907 117 61913
subst 61885 61887 61763 61904 61914
refl 61773
law 61916
subst 61884 61771 61763 61915 61917
subst 61777 61778 61764 61882 61918
* 61760 1
+ 47081 61868
= 61920 61921
* 61676 1
+ 46884 59
= 61923 61924
all 61925
spec 80 64 4245
spec 61926 61756 61927
spec 61922 4619 61928
subst 61762 61773 61764 61919 61929
subst 61762 61764 61633 61770 61930
* 61757 254
* 61760 707
= 61933 61920
refl 61932
law 61935
subst 61934 254 4619 4889 61936
= 61626 4893
= 61625 1
+ 64 47411
+ 61940 17
+ 2511 47413
+ 61942 1
+ 2511 61659
= 61943 61944
spec 61749 47411 61750
spec 61945 17 61946
= 61625 8953
= 61624 1
* 1 61669
* 5 25
+ 2511 59
= 61951 61952
spec 73 5 61118
spec 61953 41856 61954
= 61624 59
= 1907 1
= 1907 42
refl 594
law 61959
subst 61958 500 41856 41869 61960
subst 61957 61676 61669 61683 61961
refl 597
law 61963
subst 61956 594 61669 61962 61964
subst 61949 61950 61940 61955 61965
refl 598
law 61967
subst 61948 597 61940 61966 61968
subst 61939 61941 61757 61947 61969
refl 599
law 61971
subst 61938 598 61757 61970 61972
subst 61755 61932 61758 61937 61973
subst 61755 61758 61633 61931 61974
refl 600
law 61976
subst 61754 599 61633 61975 61977
subst 61629 61634 61623 61753 61978
subst 61628 600 61623 61979 61977
+ 46705 61669
+ 47411 61981
+ 46832 61982
+ 64 61983
+ 17 61984
+ 17 41387
+ 46720 61986
+ 47413 61987
+ 46839 61988
+ 2511 61989
+ 117 61990
= 61991 1
+ 17 61983
+ 64 61993
+ 117 61989
+ 2511 61995
= 61996 61646
= 61995 1
+ 17 61982
+ 46832 61999
+ 117 61988
+ 46839 62001
= 62002 46963
= 62001 1
+ 17 61981
+ 47411 62005
+ 117 61987
+ 47413 62007
= 62008 61659
= 62007 1
+ 46705 61670
+ 117 61986
+ 46720 62012
= 62013 61666
refl 62011
law 62015
subst 62014 61670 61619 61675 62016
+ 117 61666
+ 46720 118
= 62018 62019
spec 47797 46705 47798
spec 62020 61669 62021
subst 62010 62011 61620 62017 62022
refl 62006
law 62024
subst 62009 62005 61620 62023 62025
+ 117 61659
+ 47413 118
= 62027 62028
spec 47797 47411 47798
spec 62029 61981 62030
subst 62004 62006 61621 62026 62031
refl 62000
law 62033
subst 62003 61999 61621 62032 62034
+ 117 46963
+ 46839 118
= 62036 62037
spec 47797 46832 47798
spec 62038 61982 62039
subst 61998 62000 61622 62035 62040
refl 61994
law 62042
subst 61997 61993 61622 62041 62043
+ 117 61646
+ 2511 118
= 62045 62046
spec 47797 64 47798
spec 62047 61983 62048
subst 61992 61994 61623 62044 62049
= 61616 118
= 61615 1
+ 1 2006
+ 51 62053
* 62054 61669
+ 5 21401
+ 51 62056
* 62057 61986
= 62058 1
+ 46832 61782
+ 64 62060
+ 61669 62061
+ 46839 61784
+ 2511 62063
+ 61986 62064
= 62065 1
+ 46705 41856
+ 47411 62067
+ 46832 62068
+ 64 62069
+ 5 62070
+ 46720 41387
+ 47413 62072
+ 46839 62073
+ 2511 62074
+ 17 62075
= 62076 1
+ 5 62069
+ 64 62078
+ 17 62074
+ 2511 62080
= 62081 61646
= 62080 1
+ 5 62068
+ 46832 62084
+ 17 62073
+ 46839 62086
= 62087 46963
= 62086 1
+ 5 62067
+ 47411 62090
+ 17 62072
+ 47413 62092
= 62093 61659
+ 17 61666
+ 46720 25
= 62095 62096
spec 61280 46705 61281
spec 62097 41856 62098
refl 62091
law 62100
subst 62094 62090 61981 62099 62101
+ 17 61659
+ 47413 25
= 62103 62104
spec 61280 47411 61281
spec 62105 62067 62106
subst 62089 62091 61982 62102 62107
refl 62085
law 62109
subst 62088 62084 61982 62108 62110
+ 17 46963
+ 46839 25
= 62112 62113
spec 61280 46832 61281
spec 62114 62068 62115
subst 62083 62085 61983 62111 62116
refl 62079
law 62118
subst 62082 62078 61983 62117 62119
+ 17 61646
+ 2511 25
= 62121 62122
spec 61280 64 61281
spec 62123 62069 62124
subst 62077 62079 61984 62120 62125
+ 41856 62061
+ 5 62127
+ 41387 62064
+ 17 62129
= 62130 25
= 62129 1
+ 41856 62060
+ 64 62133
+ 41387 62063
+ 2511 62135
= 62136 61646
= 62135 1
+ 41856 61782
+ 46832 62139
+ 41387 61784
+ 46839 62141
= 62142 46963
= 62141 1
+ 41856 46705
+ 47411 62145
+ 41387 46720
+ 47413 62147
= 62148 61659
spec 61681 46705 61682
refl 62146
law 62151
subst 62149 62145 62067 62150 62152
+ 41387 61659
+ 47413 43566
= 62154 62155
+ 41389 8
+ 41389 1
+ 5 62158
= 62157 62159
all 62160
spec 34 41856 4245
spec 62161 47411 62162
spec 62156 46705 62163
subst 62144 62146 62068 62153 62164
refl 62140
law 62166
subst 62143 62139 62068 62165 62167
+ 41387 46963
+ 46839 43566
= 62169 62170
spec 62161 46832 62162
spec 62171 61782 62172
subst 62138 62140 62069 62168 62173
refl 62134
law 62175
subst 62137 62133 62069 62174 62176
+ 41387 61646
+ 2511 43566
= 62178 62179
spec 62161 64 62162
spec 62180 62060 62181
subst 62132 62134 62070 62177 62182
refl 62128
law 62184
subst 62131 62127 62070 62183 62185
+ 61986 1
+ 17 43566
= 62187 62188
spec 60984 41856 60985
spec 62189 62061 62190
subst 62066 62128 62071 62186 62191
subst 62066 62071 61984 62126 62192
* 51 61669
* 62053 61669
+ 62194 62195
* 51 61986
* 62056 61986
+ 62197 62198
= 62199 1
+ 61669 62195
+ 61986 62198
= 62202 62187
= 62198 1
+ 46832 46705
+ 61940 62205
+ 46839 46720
+ 61942 62207
= 62208 1
+ 47411 62205
+ 64 62210
+ 47413 62207
+ 2511 62212
= 62213 61646
+ 47413 46963
+ 46839 61659
= 62215 62216
+ 61715 1
+ 5 62218
= 61718 62219
all 62220
spec 34 47411 4245
spec 62221 46832 62222
spec 62217 46705 62223
refl 62211
law 62225
subst 62214 62210 62060 62224 62226
spec 61945 62205 61946
subst 62209 62211 62061 62227 62228
* 2006 61669
+ 61950 62230
* 5 61986
* 21401 61986
+ 62232 62233
= 62234 1
+ 61940 62230
+ 61942 62233
= 62237 61943
= 62233 1
* 2006 41856
+ 47123 62240
* 21401 41387
+ 47126 62242
= 62243 1
+ 46832 62240
+ 46839 62242
= 62246 46963
= 62242 1
* 117 41856
* 1 62249
* 132 41387
* 5 62251
= 62252 59
= 62251 1
* 500 117
* 1906 132
= 62256 5193
refl 62255
law 62258
subst 62257 500 41856 41869 62259
= 1 62256
spec 41876 117 41877
subst 62261 62255 62249 62262 62259
subst 62254 62255 61826 62260 62263
subst 62254 61826 46694 61831 62264
refl 62250
law 62266
subst 62253 62249 46694 62265 62267
spec 47142 41856 47143
subst 62248 62250 46705 62268 62269
refl 62245
law 62271
subst 62247 62240 46705 62270 62272
+ 1 62242
= 62243 62274
refl 62241
law 62276
subst 62275 47123 46832 47145 62277
subst 62244 62245 62205 62273 62278
* 21401 25
+ 47126 47140
= 62280 62281
spec 47190 5 47191
spec 62282 41856 62283
subst 62239 62241 62205 62279 62284
refl 62236
law 62286
subst 62238 62230 62205 62285 62287
+ 1 62233
= 62234 62289
refl 62231
law 62291
subst 62290 61950 61940 61955 62292
subst 62235 62236 62206 62288 62293
* 62056 1
+ 59 47140
= 62295 62296
spec 79 2006 61143
spec 62297 61669 62298
subst 62204 62231 62206 62294 62299
subst 62204 62206 62061 62229 62300
refl 62201
law 62302
subst 62203 62195 62061 62301 62303
+ 1 62198
= 62199 62305
= 62197 1
* 51 41856
+ 239 62308
* 51 41387
+ 16784 62310
= 62311 1
+ 5 62308
+ 17 62310
= 62314 25
spec 56 41856 4245
refl 62313
law 62317
subst 62315 62308 41856 62316 62318
+ 1 62310
= 62311 62320
refl 62309
law 62322
subst 62321 239 5 32953 62323
subst 62312 62313 61669 62319 62324
* 51 25
+ 16784 55
= 62326 62327
spec 36413 5 36414
spec 62328 41856 62329
subst 62307 62309 61669 62325 62330
refl 62196
law 62332
subst 62306 62194 61669 62331 62333
subst 62200 62201 62062 62304 62334
* 62057 1
+ 55 62295
= 62336 62337
spec 4945 62053 4946
spec 62338 61669 62339
subst 62059 62196 62062 62335 62340
subst 62059 62062 61984 62193 62341
* 62054 594
* 62057 1907
= 62344 62336
refl 62343
law 62346
subst 62345 594 61669 61962 62347
* 1 1907
= 61615 62349
= 799 1
+ 62053 51
+ 62056 51
= 62353 1
+ 51 2006
+ 1 62355
+ 5 238
= 62357 4991
spec 34 1 4245
spec 33 51 62359
spec 62358 2006 62360
+ 2006 51
+ 1 62362
+ 21401 51
+ 5 62364
= 62365 8
+ 1 21401
= 47104 62367
spec 15 2006 4245
spec 62368 51 62369
refl 62363
law 62371
subst 62366 62362 62355 62370 62372
+ 62056 1
+ 5 47104
= 62374 62375
spec 22 2006 61026
spec 62376 51 62377
subst 62354 62363 62356 62373 62378
subst 62354 62356 62054 62361 62379
s 62053
= 1 62353
+ 62053 0
s 62383
+ 62056 0
s 62385
= 62386 198
add0 62053
law 62388
refl 62384
law 62390
subst 62387 62383 62053 62389 62391
addS 62053 0
law 62393
subst 62354 62384 62381 62392 62394
refl 62352
law 62396
subst 62382 62352 62381 62395 62397
= 799 198
= 714 1
* 4624 5
= 62401 1
+ 239 1442
= 62403 1
+ 1 391
+ 5 1442
= 62406 8
refl 62405
law 62408
subst 62407 391 2006 47163 62409
+ 1 1442
= 62403 62411
refl 48225
law 62413
subst 62412 55 1 61550 62414
subst 62404 62405 62053 62410 62415
* 4624 1
+ 55 1775
= 62417 62418
spec 4945 117 4946
spec 62419 1 62420
subst 62402 48225 62053 62416 62421
= 714 64
refl 440
law 62424
subst 62423 254 4619 4889 62425
subst 62400 48224 62053 62422 62426
refl 593
law 62428
subst 62399 440 62053 62427 62429
subst 62351 62381 62352 62398 62430
subst 62351 62352 62054 62380 62431
refl 595
law 62433
subst 62350 593 62054 62432 62434
subst 62052 62343 62055 62348 62435
subst 62052 62055 61984 62342 62436
refl 596
law 62438
subst 62051 595 61984 62437 62439
subst 61617 61985 61623 62050 62440
subst 61617 61623 600 61980 62441
gen 62442
gen 62443
gen 62444
gen 62445
mp 605 61614 62446
intro 62447
imp 574 60515
all 62449
imp 62450 89
all 62451
imp 62452 89
imp 209 62453
all 62454
spec 62454 1 4245
mp 97 62456 39353
intro 62457
imp 439 60515
all 62459
imp 62460 89
all 62461
imp 62462 89
imp 530 62463
imp 62454 62464
all 62465
= 7 0
imp 62467 89
all 62468
imp 62469 89
imp 62470 583
all 62471
imp 62472 89
all 62473
imp 62474 89
imp 102 62475
ind 62454
s 49394
* 62478 1
* 455 0
s 62480
= 62479 62481
imp 62482 89
all 62483
imp 62484 89
imp 62470 62485
all 62486
spec 62473 0 4245
spec 186 1 4245
imp 102 191
imp 59163 62490
spec 50231 0 50232
spec 62491 1 62492
mp 62470 62493 4245
mp 102 62494 36936
mp 185 62489 62495
intro 62496
dne 62497
intro 62498
gen 62499
mp 62487 62488 62500
intro 62501
intro 62502
mp 62476 62477 62503
spec 52069 5 52071
mp 107 62505 52073
mp 530 62506 4245
mp 209 4245 62507
* 59273 17
s 62509
= 60525 62510
imp 62511 89
all 62512
imp 62513 89
imp 55680 62514
all 62515
imp 62516 89
all 62517
imp 62518 89
* 535 5
= 62520 60690
imp 62521 89
all 62522
imp 62523 89
imp 62524 89
all 62525
* 661 5
= 62527 60701
imp 62528 89
all 62529
imp 62530 89
imp 62531 89
all 62532
imp 62533 89
imp 1874 62534
imp 36046 62535
imp 59271 62536
imp 3491 62537
imp 49384 59317
imp 382 62539
all 62540
* 818 5
s 60726
= 62542 62543
imp 62544 89
all 62545
imp 62546 89
imp 62547 89
all 62548
imp 62549 89
imp 530 62550
imp 59398 62551
imp 62541 62552
imp 23742 62553
all 62554
= 59 295
imp 62556 89
all 62557
imp 62558 89
imp 515 62559
imp 382 62560
all 62561
* 850 5
* 54686 1
s 62564
= 62563 62565
imp 62566 89
all 62567
imp 62568 89
imp 62569 89
all 62570
imp 62571 89
imp 530 62572
imp 526 62573
imp 62562 62574
imp 2895 62575
all 62576
all 62577
spec 551 117 4245
spec 62578 17 62579
spec 62555 17 62580
spec 62538 5 62581
mp 511 62582 4245
mp 522 62583 4245
mp 50363 62584 50396
mp 871 62585 4245
* 60808 17
s 62587
= 60834 62588
imp 62589 89
all 62590
imp 62591 89
imp 55695 62592
all 62593
imp 62594 89
all 62595
imp 62596 89
= 7 938
imp 62598 89
all 62599
imp 62600 89
* 59523 1
* 59554 17
s 62603
= 62602 62604
imp 62605 89
all 62606
imp 62607 89
imp 62601 62608
all 62609
imp 62610 89
all 62611
imp 62612 89
* 132 62588
+ 62614 17
* 60808 62615
s 62616
= 60834 62617
imp 62618 89
all 62619
imp 62620 89
imp 55695 62621
all 62622
* 17 60690
+ 62624 1
spec 62611 62625 4245
* 850 1
= 62627 5
imp 62628 89
all 62629
imp 62630 89
s 60906
* 60574 62632
* 117 62632
+ 62634 5
* 59273 62635
s 62636
= 1 62617
* 60808 1
s 62639
* 132 62640
+ 62641 1
* 60808 62642
s 62643
* 60810 62640
= 62644 62645
* 59554 1
s 62647
* 5 62648
+ 62649 1
* 59554 62650
s 62651
* 59554 5
s 62653
* 62654 62648
= 62652 62655
all 62656
spec 562 59273 4245
spec 62657 117 62658
spec 62646 5 62659
refl 62637
law 62661
subst 62638 62637 62633 62660 62662
* 60810 62588
= 60834 62664
imp 62665 89
all 62666
imp 62667 89
* 59554 283
s 62669
= 62627 62670
imp 62671 89
all 62672
imp 62673 89
* 62670 5
= 62627 62675
imp 62676 89
all 62677
imp 62678 89
imp 62674 62679
= 60769 17
imp 62681 89
all 62682
imp 62683 89
= 60769 69
imp 62685 89
all 62686
imp 62687 89
imp 62684 62688
all 62689
* 198 260
s 62691
spec 402 62692 4245
spec 62690 60574 62693
spec 62680 62632 62694
= 62602 62670
imp 62696 89
all 62697
imp 62698 89
imp 23759 62699
spec 62700 1 4245
spec 214 132 60472
spec 405 1 4245
spec 404 132 62703
mp 55695 62704 4245
mp 58724 62702 62705
mp 37628 62706 4245
mp 1915 62701 62707
mp 60838 62695 62708
mp 62668 4245 62709
intro 62710
* 59554 117
s 62712
* 62670 62713
= 62602 62714
imp 62715 89
all 62716
imp 62717 89
subst 26207 1 132 4245 26216
* 938 295
s 62720
* 62721 1
= 62722 5
imp 62723 89
all 62724
imp 62725 89
* 62632 60574
= 1 62664
* 60810 1
* 1 60810
= 62729 62730
spec 66 60574 4245
spec 62731 62632 62732
refl 62633
law 62734
subst 62728 62633 62727 62733 62735
* 58593 1
= 62737 62588
imp 62738 89
all 62739
imp 62740 89
= 62722 62713
imp 62742 89
all 62743
imp 62744 89
* 62713 5
= 62722 62746
imp 62747 89
all 62748
imp 62749 89
imp 62745 62750
* 940 293
s 62752
* 62753 1
= 62754 17
imp 62755 89
all 62756
imp 62757 89
= 62754 69
imp 62759 89
all 62760
imp 62761 89
imp 62758 62762
all 62763
spec 402 58564 4245
spec 62764 62632 62765
spec 62751 60574 62766
* 58564 17
= 62768 62632
spec 62739 17 4245
mp 62769 62770 4245
intro 62771
mp 62741 62767 62772
subst 62726 62727 62633 62736 62773
subst 62718 132 1 62719 62774
mp 62668 4245 62775
intro 62776
mp 37628 62711 62777
intro 62778
dne 62779
subst 62631 62633 62637 62663 62780
intro 62781
gen 62782
mp 62623 62626 62783
intro 62784
mp 62613 4245 62785
intro 62786
gen 62787
mp 62523 4245 62788
intro 62789
dne 62790
mp 62597 4245 62791
intro 62792
gen 62793
mp 62526 62586 62794
intro 62795
dne 62796
mp 62519 4245 62797
intro 62798
gen 62799
mp 62452 62508 62800
intro 62801
dne 62802
intro 62803
intro 62804
gen 62805
mp 62466 62504 62806
mp 62455 62458 62807
intro 62808
intro 62809
gen 62810
gen 62811
mp 592 62448 62812
intro 62813
s 153
* 17 62815
+ 62816 5
* 117 62817
s 62818
= 62819 1
* 5 41590
* 1 62821
+ 32965 2511
+ 62822 62823
+ 51 62824
s 500
* 62826 62815
= 1 62827
= 62827 1
+ 51 2511
+ 51 32965
* 62830 62831
+ 51 41856
+ 51 2003
* 62833 62834
= 62835 1
+ 62822 2511
+ 62831 62837
* 5 46694
+ 62839 41856
+ 62834 62840
= 62841 1
+ 32965 62837
+ 51 62843
+ 2003 62840
+ 51 62845
= 62846 238
+ 62839 1
+ 2003 62848
+ 62839 48507
= 62849 62850
+ 41485 8
+ 5 48580
= 62852 62853
all 62854
spec 34 32965 4245
spec 62855 62822 62856
spec 62851 2511 62857
refl 62844
law 62859
subst 62847 62843 62824 62858 62860
+ 62834 1
+ 51 48507
= 62862 62863
spec 4993 32965 4994
spec 62864 62837 62865
subst 62842 62844 62825 62861 62866
* 51 62831
* 2511 62831
+ 62868 62869
* 51 62834
* 41856 62834
+ 62871 62872
= 62873 1
+ 62831 62869
+ 62834 62872
= 62876 62862
= 62872 1
+ 2511 62822
+ 41856 1
+ 1 41856
= 62880 62881
spec 15 2511 4245
spec 62882 62822 62883
* 2511 32965
+ 61888 62885
* 41856 51
* 41856 2003
+ 62887 62888
= 62889 1
+ 2511 62885
+ 41856 62888
= 62892 62880
= 62888 1
* 5 47522
* 17 47569
= 62896 1
* 64 41590
spec 47083 41590 47084
* 59 41590
* 69 1996
= 62901 46830
refl 62900
law 62903
subst 62902 59 64 47091 62904
= 1 62901
spec 84 41590 47096
subst 62906 62900 62895 62907 62904
subst 62897 62900 62898 62905 62908
subst 62897 62898 62822 62899 62909
* 5 47839
* 17 47841
= 62912 70
refl 62911
law 62914
subst 62913 47839 47522 47857 62915
spec 46886 32965 46892
subst 62894 62911 62895 62916 62917
subst 62894 62895 62822 62910 62918
refl 62891
law 62920
subst 62893 62885 62822 62919 62921
+ 1 62888
= 62889 62923
spec 53 2511 4245
refl 62886
law 62926
subst 62924 61888 2511 62925 62927
subst 62890 62891 62879 62922 62928
* 41856 238
+ 62887 46884
= 62930 62931
* 41387 8
+ 47431 41858
= 62933 62934
all 62935
spec 74 2511 4245
spec 62936 51 62937
spec 62932 32965 62938
subst 62878 62886 62879 62929 62939
subst 62878 62879 62837 62884 62940
refl 62875
law 62942
subst 62877 62869 62837 62941 62943
+ 1 62872
= 62873 62945
= 62871 1
* 51 32965
+ 33927 62948
* 51 2003
+ 33927 62950
= 62951 1
+ 51 62948
+ 51 62950
= 62954 238
spec 56 32965 4245
refl 62953
law 62957
subst 62955 62948 32965 62956 62958
+ 1 62950
= 62951 62960
refl 62949
law 62962
subst 62961 33927 51 33932 62963
subst 62952 62953 62831 62959 62964
spec 36409 32965 36415
subst 62947 62949 62831 62965 62966
refl 62870
law 62968
subst 62946 62868 62831 62967 62969
subst 62874 62875 62838 62944 62970
* 62833 1
+ 55 46884
= 62972 62973
spec 4945 2511 4946
spec 62974 62831 62975
subst 62836 62870 62838 62971 62976
subst 62836 62838 62825 62867 62977
* 62830 553
* 62833 62815
= 62980 62972
= 62815 1
+ 32965 51
+ 1 2003
= 48507 62984
spec 15 32965 4245
spec 62985 51 62986
s 32965
+ 2003 51
= 1 62989
= 62989 1
+ 32965 0
s 62992
+ 2003 0
s 62994
= 62995 198
add0 32965
law 62997
refl 62993
law 62999
subst 62996 62992 32965 62998 63000
addS 32965 0
law 63002
subst 62991 62993 62988 63001 63003
refl 62983
law 63005
subst 62990 62983 62988 63004 63006
= 62815 198
refl 553
law 63009
subst 63008 70 32965 46948 63010
subst 62982 62988 62983 63007 63011
subst 62982 62983 62831 62987 63012
refl 62979
law 63014
subst 62981 553 62831 63013 63015
* 1 62815
= 62827 63017
= 62826 1
+ 2511 51
spec 62882 51 62883
s 2511
+ 41856 51
= 1 63023
= 63023 1
+ 2511 0
s 63026
+ 41856 0
s 63028
= 63029 198
add0 2511
law 63031
refl 63027
law 63033
subst 63030 63026 2511 63032 63034
addS 2511 0
law 63036
subst 63025 63027 63022 63035 63037
refl 63020
law 63039
subst 63024 63020 63022 63038 63040
= 62826 198
refl 558
law 63043
subst 63042 69 2511 46879 63044
subst 63019 63022 63020 63041 63045
subst 63019 63020 62830 63021 63046
refl 559
law 63048
subst 63018 558 62830 63047 63049
subst 62829 62979 62832 63016 63050
subst 62829 62832 62825 62978 63051
subst 62828 559 62825 63052 63049
+ 62824 51
+ 2003 41856
+ 62839 63055
+ 63056 51
= 63057 1
+ 51 62823
+ 62822 63059
+ 62839 238
+ 51 62848
= 63061 63062
* 17 46700
+ 63064 8
+ 63064 1
+ 5 63066
= 63065 63067
all 63068
spec 34 62822 4245
spec 63069 51 63070
spec 63063 62823 63071
+ 62823 51
+ 62822 63073
+ 63055 51
+ 62839 63075
= 63076 62848
= 63075 1
+ 32965 62830
+ 2003 238
= 63080 62863
spec 62855 51 62856
spec 63081 2511 63082
+ 32965 63020
+ 2003 63023
= 63085 48507
refl 63084
law 63087
subst 63086 63020 62830 63021 63088
+ 63055 1
+ 2003 62880
= 63090 63091
+ 48565 1
= 63093 62852
all 63094
spec 23 32965 4245
spec 63095 2511 63096
spec 63092 51 63097
subst 63078 63084 63079 63089 63098
subst 63078 63079 63059 63083 63099
refl 63074
law 63101
subst 63077 63073 63059 63100 63102
+ 63056 1
+ 62839 63090
= 63104 63105
+ 63064 5
+ 63107 1
= 63108 63065
all 63109
spec 23 62822 4245
spec 63110 62823 63111
spec 63106 51 63112
subst 63058 63074 63060 63103 63113
subst 63058 63060 62825 63072 63114
s 62824
= 1 63057
+ 62824 0
s 63118
+ 63056 0
s 63120
= 63121 198
add0 62824
law 63123
refl 63119
law 63125
subst 63122 63118 62824 63124 63126
addS 62824 0
law 63128
subst 63058 63119 63116 63127 63129
refl 63054
law 63131
subst 63117 63054 63116 63130 63132
= 62819 198
= 62818 1
* 1 2511
+ 63136 5
+ 1 63137
* 17 63138
+ 46707 17
+ 5 63140
* 117 63141
= 63142 1
* 17 63137
+ 70 63144
* 117 63140
+ 153 63146
= 63147 1
+ 32965 63144
+ 2003 63146
= 63150 48507
= 63146 1
* 17 63136
+ 63153 69
* 117 46707
+ 63155 500
= 63156 1
+ 62822 69
+ 62839 500
= 63159 62848
refl 63158
law 63161
subst 63160 69 2511 46879 63162
+ 1 500
= 63156 63164
= 63155 1
* 17 2511
* 1 63167
* 5 62249
= 63169 59
= 62249 1
* 2511 17
spec 46886 17 46892
* 69 17
= 62255 2006
refl 63174
law 63176
subst 63175 69 2511 46879 63177
= 1 62255
spec 46903 17 46904
subst 63179 63174 63167 63180 63177
subst 63171 63174 63172 63178 63181
subst 63171 63172 62821 63173 63182
refl 63168
law 63184
subst 63170 63167 62821 63183 63185
* 32965 2511
spec 46941 2511 46942
* 70 2511
* 153 41856
= 63190 47411
refl 63189
law 63192
subst 63191 70 32965 46948 63193
= 1 63190
spec 46889 2511 46953
subst 63195 63189 63153 63196 63193
subst 63166 63189 63187 63194 63197
subst 63166 63187 63168 63188 63198
subst 63166 63168 62822 63186 63199
refl 63154
law 63201
subst 63165 63153 62822 63200 63202
subst 63157 63158 62837 63163 63203
+ 46707 1
* 117 63205
+ 63155 391
= 63206 63207
spec 46968 63136 46969
spec 63208 5 63209
subst 63152 63154 62837 63204 63210
refl 63149
law 63212
subst 63151 63144 62837 63211 63213
+ 1 63146
= 63147 63215
refl 63145
law 63217
subst 63216 70 32965 46948 63218
subst 63148 63149 62843 63214 63219
spec 46968 1 46969
spec 47110 63137 63221
subst 63143 63145 62843 63220 63222
subst 63143 62843 62824 62858 63223
= 62818 391
= 62817 1
+ 63137 1
+ 63140 5
= 63228 1
+ 63136 13
+ 46707 8
+ 5 63205
= 63231 63232
+ 46722 8
+ 46722 1
+ 5 63235
= 63234 63236
all 63237
spec 34 63136 4245
spec 63238 1 63239
spec 63233 5 63240
+ 63136 8
+ 46707 18
= 63243 63205
refl 63242
law 63245
subst 63244 8 13 50959 63246
+ 63140 1
+ 46707 25
= 63248 63249
+ 46722 5
+ 63251 1
= 63252 63234
all 63253
spec 23 63136 4245
spec 63254 5 63255
spec 63250 1 63256
subst 63229 63242 63230 63247 63257
subst 63229 63230 63138 63241 63258
= 62817 13
= 62816 1
* 5 62831
* 17 62834
= 63263 1
+ 5 63136
spec 22229 63136 22230
* 5 32965
+ 39403 63267
+ 47935 46916
= 63269 1
+ 5 63267
+ 17 46916
= 63272 25
= 46916 1
* 64 17
spec 47083 17 47084
* 59 17
= 46924 2006
refl 63277
law 63279
subst 63278 59 64 47091 63280
= 1 46924
spec 84 17 47096
subst 63282 63277 63267 63283 63280
subst 63274 63277 63275 63281 63284
subst 63274 63275 63136 63276 63285
refl 63271
law 63287
subst 63273 63267 63136 63286 63288
+ 1 46916
= 63269 63290
refl 63268
law 63292
subst 63291 39403 5 53232 63293
subst 63270 63271 63265 63289 63294
spec 53244 32965 53245
subst 63264 63268 63265 63295 63296
subst 63264 63265 63137 63266 63297
= 62816 70
refl 554
law 63300
subst 63299 553 62831 63013 63301
subst 63261 63262 63137 63298 63302
refl 555
law 63304
subst 63260 554 63137 63303 63305
subst 63226 63227 63138 63259 63306
refl 556
law 63308
subst 63225 555 63138 63307 63309
subst 63135 63139 62824 63224 63310
refl 557
law 63312
subst 63134 556 62824 63311 63313
subst 62820 63116 63054 63133 63314
subst 62820 63054 62825 63115 63315
subst 62820 62825 559 63053 63316
gen 63317
gen 63318
gen 63319
mp 563 62814 63320
intro 63321
* 262 5
* 58564 1
s 63324
= 63323 63325
imp 63326 89
all 63327
imp 63328 89
imp 63329 89
all 63330
imp 63331 89
= 58 283
imp 63333 89
all 63334
spec 59270 198 4245
spec 373 1 4245
mp 373 63336 63337
= 118 132
imp 63339 89
all 63340
imp 63341 89
spec 50227 117 50233
+ 198 5
= 63344 17
spec 572 5 4245
+ 6 17
= 63347 1
+ 51 13
+ 173 5
= 1 63350
= 63350 1
+ 22207 5
= 63353 1
+ 51 18
= 63355 238
refl 4991
law 63357
subst 63356 8 13 50959 63358
+ 51 25
= 53471 63360
spec 4993 5 4994
spec 63361 1 63362
subst 63354 4991 63349 63359 63363
= 63350 13
refl 7
law 63366
subst 63365 6 4941 53001 63367
subst 63352 4990 63349 63364 63368
subst 63351 7 63349 63369 63367
+ 238 5
spec 4993 1 4994
spec 4992 5 63372
= 63347 42
refl 63344
law 63375
subst 63374 198 238 53501 63376
subst 63348 63371 63349 63373 63377
subst 63348 63349 7 63370 63378
subst 63348 7 17 4245 63379
mp 63345 63346 63380
intro 63381
mp 574 63343 63382
mp 63342 63383 4245
mp 1874 63338 63384
* 54785 5
s 62737
= 63386 63387
imp 63388 89
all 63389
imp 63390 89
imp 63391 89
all 63392
imp 63393 89
* 262 1
* 261 261
* 261 63396
s 63397
= 63395 63398
imp 63399 89
all 63400
= 238 261
imp 63402 89
all 63403
imp 63404 89
spec 498 531 4245
= 238 714
imp 63407 89
all 63408
imp 63409 89
imp 382 63410
imp 48853 63411
spec 389 173 4245
spec 63412 283 63413
mp 48849 63414 60669
mp 23742 63415 4245
mp 63405 63406 63416
* 54863 5
s 62722
= 63418 63419
imp 63420 89
all 63421
imp 63422 89
imp 63423 89
all 63424
imp 63425 89
* 707 17
* 707 54784
* 63427 63428
+ 63429 5
* 54785 63430
= 63431 63387
imp 63432 89
all 63433
imp 63434 89
* 254 261
* 49420 63436
+ 63437 1
spec 63424 63438 4245
* 262 63438
* 58564 63437
s 63441
= 63440 63442
spec 63433 63437 4245
= 63431 1
* 262 63437
+ 63446 63395
* 54785 63429
+ 63448 63386
= 63449 1
+ 63446 63398
* 54784 54784
* 54784 63452
s 63453
+ 63448 63454
= 63455 1
* 660 63437
s 63457
+ 63446 63458
* 56975 63429
s 63460
+ 63448 63461
= 63462 1
+ 262 660
* 63464 63437
s 63465
+ 54785 56975
* 63467 63429
s 63468
* 1 63429
s 63470
= 63469 63471
= 1 58593
= 58593 1
+ 254 173
* 63475 260
s 63476
+ 707 254
* 63478 267
s 63479
= 63480 1
+ 261 660
s 63482
= 1 63467
+ 54785 1
+ 54784 1
s 63486
= 63485 63487
spec 11 261 4245
spec 63488 660 63489
refl 63464
law 63491
subst 63484 63464 63483 63490 63492
= 63480 198
* 63478 1
+ 717 440
= 63495 63496
* 55509 1
+ 59970 59
= 63498 63499
all 63500
spec 80 254 4245
spec 63501 173 63502
spec 63497 260 63503
refl 63477
law 63505
subst 63494 63476 63482 63504 63506
subst 63481 63483 63464 63493 63507
s 36076
= 58593 63509
+ 254 17
s 63511
= 1 63478
addS 254 17
law 63514
refl 63475
law 63516
subst 63513 63475 63512 63515 63517
= 709 198
+ 707 117
= 1 63520
refl 63511
law 63522
subst 63521 63511 132 4245 63523
refl 707
law 63525
subst 63519 132 63511 63524 63526
subst 12648 63512 63475 63518 63527
refl 58564
law 63529
subst 63510 707 63475 63528 63530
subst 63474 63477 63464 63508 63531
subst 63473 58564 63464 63532 63530
refl 63466
law 63534
subst 63472 63464 58564 63533 63535
+ 63446 63457
s 63537
+ 63448 63460
s 63539
= 63540 198
= 1 63468
* 63467 1
* 54785 1
* 56975 1
+ 63544 63545
= 63543 63546
+ 54863 5
* 63548 1
* 54863 1
+ 63550 59
= 63549 63551
all 63552
spec 80 262 4245
spec 63553 660 63554
spec 63547 63437 63555
refl 63465
law 63557
subst 63542 63465 63537 63556 63558
refl 63538
law 63560
subst 63541 63537 63465 63559 63561
addS 63446 63457
law 63563
subst 63463 63538 63466 63562 63564
subst 63463 63466 63442 63536 63565
+ 63448 198
= 63455 63567
= 1 63460
= 63460 1
* 173 49420
* 260 63436
* 63571 63572
* 267 63428
* 1 63574
= 63575 63453
* 254 63427
= 1 63577
= 63577 1
* 254 49406
* 254 17
* 707 63581
= 63582 717
refl 63580
law 63584
subst 63583 49406 260 4245 63585
+ 46707 2003
+ 2511 63587
+ 5 63588
= 1 63582
= 63582 1
+ 5 2511
* 4619 63592
* 4624 61618
= 63594 1
+ 63592 63587
+ 61618 1
+ 17 62880
= 63597 63598
spec 60984 2511 60985
spec 63599 63587 63600
* 51 63592
* 117 63592
+ 63602 63603
* 51 61618
* 132 61618
+ 63605 63606
= 63607 1
+ 63592 63603
+ 61618 63606
= 63610 63597
= 63606 1
+ 2003 46707
spec 48582 46707 48583
* 117 2511
+ 153 63615
* 132 41856
+ 151 63617
= 63618 1
+ 2003 63615
+ 41485 63617
= 63621 48580
= 63617 1
* 5 500
* 17 1906
= 63625 70
refl 63624
law 63627
subst 63626 500 41856 41869 63628
* 2003 17
spec 48359 17 48360
* 153 17
* 151 117
= 63633 2006
refl 63632
law 63635
subst 63634 153 2003 47136 63636
= 1 63633
spec 48370 17 48371
subst 63638 63632 63615 63639 63636
subst 63623 63632 63630 63637 63640
subst 63623 63630 63624 63631 63641
subst 63623 63624 46707 63629 63642
refl 63620
law 63644
subst 63622 63615 46707 63643 63645
+ 1 63617
= 63618 63647
refl 63616
law 63649
subst 63648 153 2003 47136 63650
subst 63619 63620 63613 63646 63651
* 132 25
+ 151 1775
= 63653 63654
spec 42206 5 42207
spec 63655 2511 63656
subst 63612 63616 63613 63652 63657
subst 63612 63613 63587 63614 63658
refl 63609
law 63660
subst 63611 63603 63587 63659 63661
+ 1 63606
= 63607 63663
= 63605 1
* 51 2511
+ 239 63666
+ 16784 62308
= 63668 1
+ 5 63666
+ 17 62308
= 63671 25
spec 56 2511 4245
refl 63670
law 63674
subst 63672 63666 2511 63673 63675
+ 1 62308
= 63668 63677
refl 63667
law 63679
subst 63678 239 5 32953 63680
subst 63669 63670 63592 63676 63681
spec 62328 2511 62329
subst 63665 63667 63592 63682 63683
refl 63604
law 63685
subst 63664 63602 63592 63684 63686
subst 63608 63609 63596 63662 63687
spec 62419 63592 62420
subst 63595 63604 63596 63688 63689
subst 63595 63596 63589 63601 63690
* 4619 49406
* 4624 63581
= 63693 62417
= 63581 1
* 22207 5
* 4619 17
= 63697 1
+ 239 69
+ 16784 500
= 63700 1
+ 5 69
+ 17 500
= 63703 25
refl 63702
law 63705
subst 63704 69 2511 46879 63706
= 63700 63164
refl 63699
law 63709
subst 63708 239 5 32953 63710
subst 63701 63702 63592 63707 63711
spec 48226 5 48227
subst 63698 63699 63592 63712 63713
= 63581 32965
= 254 1
= 1 4865
= 4865 1
= 4874 198
refl 52992
law 63720
subst 63719 26338 17 26340 63721
addS 17 0
law 63723
subst 63718 52992 173 63722 63724
refl 1997
law 63726
subst 63717 1997 173 63725 63727
subst 63716 1997 22207 47646 63728
refl 49406
law 63730
subst 63715 173 22207 63729 63731
subst 63695 63696 63592 63714 63732
refl 63692
law 63734
subst 63694 49406 63592 63733 63735
* 1 63581
= 63582 63737
subst 63738 254 4619 4889 63585
subst 63591 63692 63593 63736 63739
subst 63591 63593 63589 63691 63740
subst 63590 63580 63589 63741 63585
+ 5 2003
* 22207 63743
+ 17 41485
* 4619 63745
= 63746 1
+ 2511 46707
+ 63743 63748
+ 41856 46722
+ 63745 63750
= 63751 1
+ 2003 63748
+ 5 63753
+ 41485 63750
+ 17 63755
= 63756 25
= 63755 1
+ 2511 63613
+ 41485 46722
+ 41856 63760
= 63761 62880
refl 63759
law 63763
subst 63762 63613 63587 63614 63764
+ 41485 62880
+ 41856 48580
= 63766 63767
+ 41323 8
+ 41323 1
+ 5 63770
= 63769 63771
all 63772
spec 34 2003 4245
spec 63773 2511 63774
spec 63768 46707 63775
subst 63758 63759 63588 63765 63776
refl 63754
law 63778
subst 63757 63753 63588 63777 63779
+ 63745 1
+ 17 48580
= 63781 63782
spec 60984 2003 60985
spec 63783 63748 63784
subst 63752 63754 63589 63780 63785
* 51 63743
* 17 63743
+ 63787 63788
* 51 63745
* 117 63745
+ 63790 63791
= 63792 1
+ 63743 63788
+ 63745 63791
= 63795 63781
= 63791 1
+ 69 46916
+ 500 46918
= 63799 1
+ 2511 46916
+ 41856 46918
= 63802 62880
refl 63801
law 63804
subst 63803 46916 46707 46934 63805
+ 1 46918
= 63799 63807
refl 63798
law 63809
subst 63808 69 2511 46879 63810
subst 63800 63801 63748 63806 63811
* 117 25
+ 500 391
= 63813 63814
spec 46968 5 46969
spec 63815 2003 63816
subst 63797 63798 63748 63812 63817
refl 63794
law 63819
subst 63796 63788 63748 63818 63820
+ 1 63791
= 63792 63822
= 63790 1
+ 239 62950
* 51 41485
+ 16784 63826
= 63827 1
+ 5 62950
+ 17 63826
= 63830 25
spec 56 2003 4245
refl 63829
law 63833
subst 63831 62950 2003 63832 63834
+ 1 63826
= 63827 63836
refl 63825
law 63838
subst 63837 239 5 32953 63839
subst 63828 63829 63743 63835 63840
spec 62328 2003 62329
subst 63824 63825 63743 63841 63842
refl 63789
law 63844
subst 63823 63787 63743 63843 63845
subst 63793 63794 63749 63821 63846
spec 48226 63743 48227
subst 63747 63789 63749 63847 63848
subst 63747 63749 63589 63786 63849
* 22207 49420
* 4619 63427
= 63852 48224
= 63427 1
* 4619 5
* 4624 17
= 63856 1
+ 239 153
+ 16784 151
= 63859 1
+ 5 153
+ 17 151
= 63862 25
refl 63861
law 63864
subst 63863 153 2003 47136 63865
+ 1 151
= 63859 63867
refl 63858
law 63869
subst 63868 239 5 32953 63870
subst 63860 63861 63743 63866 63871
spec 62419 5 62420
subst 63857 63858 63743 63872 63873
= 63427 32965
refl 49420
law 63876
subst 63875 254 4619 4889 63877
subst 63854 63855 63743 63874 63878
refl 63851
law 63880
subst 63853 49420 63743 63879 63881
* 1 63427
= 63577 63883
refl 63571
law 63885
subst 63884 173 22207 63729 63886
subst 63579 63851 63744 63882 63887
subst 63579 63744 63589 63850 63888
subst 63579 63589 63580 63742 63889
subst 63579 63580 261 63586 63890
subst 63578 63571 261 63891 63886
* 54784 1
= 63893 63453
= 1 63574
= 63574 1
* 260 254
* 63897 261
* 267 707
* 63899 54784
* 1 54784
= 63900 63901
spec 36077 254 36078
refl 63898
law 63904
subst 63902 63897 261 63903 63905
= 1 63900
* 63899 1
* 267 717
= 63908 63909
* 296 1
* 295 59
= 63911 63912
all 63913
spec 86 260 4245
spec 63914 254 63915
spec 63910 261 63916
subst 63907 63898 63572 63917 63905
subst 63896 63898 63396 63906 63918
refl 63572
law 63920
subst 63895 63572 63396 63919 63921
refl 63397
law 63923
subst 63894 63396 63572 63922 63924
subst 63576 261 63571 63892 63925
* 63427 1
* 56975 63927
* 63577 2634
= 63928 63929
* 58523 59
* 714 4178
= 63931 63932
all 63933
* 59967 59
* 8843 70
= 63935 63936
all 63937
all 63938
spec 506 173 4245
spec 63939 260 63940
spec 63934 49420 63941
spec 63930 63436 63942
subst 63570 63573 63397 63926 63943
refl 63457
law 63945
subst 63569 63457 63397 63944 63946
refl 63451
law 63948
subst 63568 63397 63457 63947 63949
subst 63456 63459 63442 63566 63950
+ 63448 1
= 63449 63952
refl 63447
law 63954
subst 63953 63395 63398 4245 63955
subst 63450 63451 63442 63951 63956
+ 63429 1
* 54785 63958
+ 63448 63544
= 63959 63960
* 54863 8
+ 63418 63550
= 63962 63963
all 63964
spec 74 262 4245
spec 63965 63437 63966
spec 63961 1 63967
subst 63445 63447 63442 63957 63968
mp 63443 63444 63969
intro 63970
mp 63435 63439 63971
intro 63972
mp 63426 4245 63973
intro 63974
gen 63975
mp 63401 63417 63976
intro 63977
dne 63978
mp 63394 4245 63979
intro 63980
gen 63981
mp 63335 63385 63982
intro 63983
dne 63984
mp 63332 4245 63985
intro 63986
gen 63987
mp 529 4245 63988
intro 63989
dne 63990
intro 63991
intro 63992
intro 63993
intro 63994
gen 63995
gen 63996
gen 63997
gen 63998
mp 552 63322 63999
intro 64000
* 1906 69
= 64002 1
* 117 83
* 117 69
* 132 64005
= 64006 1
* 117 47082
* 151 153
= 1 64009
spec 48370 70 48371
refl 502
law 64012
subst 64010 502 64008 64011 64013
= 64006 1775
= 64005 1
= 1 47474
= 47474 1
= 47474 70
refl 47082
law 64020
subst 64019 70 32965 46948 64021
subst 64018 63267 63136 63286 64022
subst 64017 47082 63136 64023 64021
* 17 64
= 63615 1
* 1 69
= 63624 59
refl 64027
law 64029
subst 64028 69 2511 46879 64030
* 32965 5
spec 46941 5 46942
* 70 5
= 63632 32965
refl 64034
law 64036
subst 64035 70 32965 46948 64037
= 1 63632
spec 46889 5 46953
subst 64039 64034 64025 64040 64037
subst 64026 64034 64032 64038 64041
subst 64026 64032 64027 64033 64042
subst 64026 64027 63136 64031 64043
= 64005 391
refl 83
law 64046
subst 64045 59 64 47091 64047
subst 64016 64025 63136 64044 64048
subst 64016 63136 47082 64024 64049
refl 64004
law 64051
subst 64015 83 47082 64050 64052
subst 64007 64008 502 64014 64053
spec 41876 59 41877
subst 64003 64004 502 64054 64055
gen 64056
gen 64057
gen 64058
gen 64059
mp 507 64001 64060
intro 64061
* 17 41590
s 64063
= 49409 64064
imp 64065 89
all 64066
imp 64067 89
s 59
* 6 64069
= 64070 493
spec 64066 64069 4245
s 64
* 198 64073
* 1 1999
s 64075
= 64074 64076
* 6 5
s 64078
* 57821 64079
= 64080 1
+ 1999 64075
+ 1999 64082
+ 1999 64083
+ 1 64084
+ 1 64085
+ 1 64086
+ 51 64087
+ 51 64088
* 198 198
* 198 64090
s 64091
* 6 6
* 6 64093
s 64094
= 1 64095
= 64095 1
+ 64088 51
+ 491 492
+ 491 64099
+ 491 64100
+ 5 64101
+ 5 64102
+ 5 64103
+ 51 64104
+ 64105 51
= 64106 1
+ 64087 51
+ 51 64108
+ 64104 51
+ 51 64110
= 64111 238
= 64110 1
+ 51 64086
+ 1 64114
spec 62358 64086 62360
+ 64086 51
+ 1 64117
+ 64103 51
+ 5 64119
= 64120 8
= 64119 1
+ 51 64085
+ 1 64123
spec 62358 64085 62360
+ 64085 51
+ 1 64126
+ 64102 51
+ 5 64128
= 64129 8
= 64128 1
+ 51 64084
+ 1 64132
spec 62358 64084 62360
+ 64084 51
+ 1 64135
+ 64101 51
+ 5 64137
= 64138 8
= 64137 1
+ 51 64083
+ 1999 64141
+ 491 238
+ 491 1
+ 51 64144
= 64143 64145
+ 41590 8
+ 41590 1
+ 5 64148
= 64147 64149
all 64150
spec 34 1999 4245
spec 64151 51 64152
spec 64146 64083 64153
+ 64083 51
+ 1999 64155
+ 64100 51
+ 491 64157
= 64158 64144
= 64157 1
+ 51 64082
+ 1999 64161
spec 64146 64082 64153
+ 64082 51
+ 1999 64164
+ 64099 51
+ 491 64166
= 64167 64144
= 64166 1
+ 51 64075
+ 1999 64170
spec 64146 64075 64153
+ 64075 51
+ 1999 64173
+ 492 51
+ 491 64175
= 64176 64144
+ 492 1
+ 1 492
= 64178 64179
spec 15 64075 4245
spec 64180 51 64181
refl 64174
law 64183
subst 64177 64173 64170 64182 64184
+ 64099 1
+ 491 64178
= 64186 64187
+ 41590 5
+ 64189 1
= 64190 64147
all 64191
spec 23 1999 4245
spec 64192 64075 64193
spec 64188 51 64194
subst 64169 64174 64171 64185 64195
subst 64169 64171 64161 64172 64196
refl 64165
law 64198
subst 64168 64164 64161 64197 64199
+ 64100 1
+ 491 64186
= 64201 64202
spec 64192 64082 64193
spec 64203 51 64204
subst 64160 64165 64162 64200 64205
subst 64160 64162 64141 64163 64206
refl 64156
law 64208
subst 64159 64155 64141 64207 64209
+ 64101 1
+ 491 64201
= 64211 64212
spec 64192 64083 64193
spec 64213 51 64214
subst 64140 64156 64142 64210 64215
subst 64140 64142 64132 64154 64216
refl 64136
law 64218
subst 64139 64135 64132 64217 64219
+ 64102 1
+ 5 64211
= 64221 64222
spec 22 64084 61026
spec 64223 51 64224
subst 64131 64136 64133 64220 64225
subst 64131 64133 64123 64134 64226
refl 64127
law 64228
subst 64130 64126 64123 64227 64229
+ 64103 1
+ 5 64221
= 64231 64232
spec 22 64085 61026
spec 64233 51 64234
subst 64122 64127 64124 64230 64235
subst 64122 64124 64114 64125 64236
refl 64118
law 64238
subst 64121 64117 64114 64237 64239
+ 64104 1
+ 5 64231
= 64241 64242
spec 22 64086 61026
spec 64243 51 64244
subst 64113 64118 64115 64240 64245
subst 64113 64115 64088 64116 64246
refl 64109
law 64248
subst 64112 64108 64088 64247 64249
+ 64105 1
+ 51 64241
= 64251 64252
spec 4993 64087 4994
spec 64253 51 64254
subst 64107 64109 64089 64250 64255
s 64088
= 1 64106
+ 64088 0
s 64259
+ 64105 0
s 64261
= 64262 198
add0 64088
law 64264
refl 64260
law 64266
subst 64263 64259 64088 64265 64267
addS 64088 0
law 64269
subst 64107 64260 64257 64268 64270
refl 64098
law 64272
subst 64258 64098 64257 64271 64273
= 64095 198
= 64094 1
+ 1 1999
+ 1 64277
+ 51 64278
* 238 64279
+ 5 491
+ 5 64281
+ 51 64282
* 4941 64283
= 64284 1
+ 1 64083
+ 64279 64286
+ 5 64100
+ 64283 64288
= 64289 1
+ 64278 64286
+ 51 64291
+ 64282 64288
+ 51 64293
= 64294 238
= 64293 1
+ 64277 64286
+ 1 64297
+ 64281 64288
+ 5 64299
= 64300 8
= 64299 1
+ 1999 64286
+ 1 64303
+ 491 64288
+ 5 64305
= 64306 8
+ 491 8
+ 5 64144
= 64308 64309
spec 64151 1 64152
spec 64310 64083 64311
refl 64304
law 64313
subst 64307 64303 64085 64312 64314
+ 64281 1
= 64316 64309
spec 22 1999 61026
spec 64317 64286 64318
subst 64302 64304 64086 64315 64319
refl 64298
law 64321
subst 64301 64297 64086 64320 64322
+ 64282 1
+ 5 64316
= 64324 64325
spec 22 64277 61026
spec 64326 64286 64327
subst 64296 64298 64087 64323 64328
refl 64292
law 64330
subst 64295 64291 64087 64329 64331
+ 64283 1
+ 51 64324
= 64333 64334
spec 4993 64278 4994
spec 64335 64286 64336
subst 64290 64292 64088 64332 64337
* 51 64279
* 1 64279
+ 64339 64340
* 51 64283
* 5 64283
+ 64342 64343
= 64344 1
+ 64279 64340
+ 64283 64343
= 64347 64333
= 64343 1
* 1 64278
+ 52 64350
* 5 64282
+ 39403 64352
= 64353 1
+ 1 64350
+ 5 64352
= 64356 8
= 64352 1
* 1 64277
+ 1999 64359
* 5 64281
+ 491 64361
= 64362 64144
* 5 8
+ 491 59
= 64364 64365
spec 73 1 61118
spec 64366 1999 64367
refl 64360
law 64369
subst 64363 64359 64082 64368 64370
spec 64366 64277 64367
subst 64358 64360 64083 64371 64372
refl 64355
law 64374
subst 64357 64350 64083 64373 64375
+ 1 64352
= 64353 64377
refl 64351
law 64379
subst 64378 52 1 39408 64380
subst 64354 64355 64286 64376 64381
spec 61132 64278 61133
subst 64349 64351 64286 64382 64383
refl 64346
law 64385
subst 64348 64340 64286 64384 64386
+ 1 64343
= 64344 64388
= 64342 1
* 51 64278
+ 33927 64391
* 51 64282
+ 33927 64393
= 64394 1
+ 51 64391
+ 51 64393
= 64397 238
= 64393 1
* 51 64277
+ 55 64400
* 51 64281
+ 239 64402
= 64403 1
+ 1 64400
+ 5 64402
= 64406 8
= 64402 1
* 51 1999
+ 55 64409
* 51 491
+ 239 64411
= 64412 1
+ 1 64409
+ 5 64411
= 64415 8
spec 56 1999 4245
refl 64414
law 64418
subst 64416 64409 1999 64417 64419
+ 1 64411
= 64412 64421
refl 64410
law 64423
subst 64422 55 1 61550 64424
subst 64413 64414 64277 64420 64425
spec 36413 1 36414
spec 36412 1999 64427
subst 64408 64410 64277 64426 64428
refl 64405
law 64430
subst 64407 64400 64277 64429 64431
+ 1 64402
= 64403 64433
refl 64401
law 64435
subst 64434 55 1 61550 64436
subst 64404 64405 64278 64432 64437
spec 36412 64277 64427
subst 64399 64401 64278 64438 64439
refl 64396
law 64441
subst 64398 64391 64278 64440 64442
+ 1 64393
= 64394 64444
refl 64392
law 64446
subst 64445 33927 51 33932 64447
subst 64395 64396 64279 64443 64448
spec 36409 64278 36415
subst 64390 64392 64279 64449 64450
refl 64341
law 64452
subst 64389 64339 64279 64451 64453
subst 64345 64346 64287 64387 64454
spec 4945 1 4946
spec 4944 64279 64456
subst 64285 64341 64287 64455 64457
subst 64285 64287 64088 64338 64458
* 238 64090
* 4941 64093
= 64461 4942
= 64093 1
* 238 238
* 4941 4941
= 64465 1
+ 238 64277
spec 4992 64277 63372
* 1 238
+ 36407 64469
* 51 4941
* 5 4941
+ 64471 64472
= 64473 1
+ 238 64469
+ 4941 64472
= 64476 4990
= 64472 1
+ 52 1999
+ 39403 491
+ 1 491
= 64480 64481
refl 64479
law 64483
subst 64482 52 1 39408 64484
spec 61132 1 61133
subst 64478 64479 64277 64485 64486
refl 64475
law 64488
subst 64477 64469 64277 64487 64489
+ 1 64472
= 64473 64491
= 64471 1
+ 33927 239
= 64494 1
+ 51 55
+ 51 239
= 64497 238
refl 64496
law 64499
subst 64498 55 1 61550 64500
+ 1 239
= 64494 64502
refl 36408
law 64504
subst 64503 33927 51 33932 64505
subst 64495 64496 238 64501 64506
spec 36409 1 36415
subst 64493 36408 238 64507 64508
refl 64470
law 64510
subst 64492 36407 238 64509 64511
subst 64474 64475 64467 64490 64512
spec 4944 238 64456
subst 64466 64470 64467 64513 64514
subst 64466 64467 64279 64468 64515
* 238 198
* 4941 6
= 64518 4942
refl 64517
law 64520
subst 64519 198 238 53501 64521
* 1 6
= 64093 64523
refl 64090
law 64525
subst 64524 198 238 53501 64526
subst 64463 64517 64464 64522 64527
subst 64463 64464 64279 64516 64528
refl 64460
law 64530
subst 64462 64090 64279 64529 64531
* 1 64093
= 64094 64533
refl 64091
law 64535
subst 64534 198 238 53501 64536
subst 64276 64460 64280 64532 64537
subst 64276 64280 64088 64459 64538
refl 64092
law 64540
subst 64275 64091 64088 64539 64541
subst 64097 64257 64098 64274 64542
subst 64097 64098 64089 64256 64543
subst 64096 64092 64089 64544 64541
+ 51 64277
* 4988 64546
+ 51 4941
+ 51 64281
* 64548 64549
= 64550 1
+ 1 64286
+ 51 64552
+ 64546 64553
+ 5 64288
+ 51 64555
+ 64549 64556
= 64557 1
+ 64277 64553
+ 51 64559
+ 64281 64556
+ 51 64561
= 64562 238
= 64561 1
+ 1999 64553
+ 1 64565
+ 491 64556
+ 5 64567
= 64568 8
= 64567 1
+ 1999 64552
+ 51 64571
+ 491 64555
+ 51 64573
= 64574 238
= 64573 1
spec 64310 64286 64311
subst 64576 64304 64086 64315 64577
refl 64572
law 64579
subst 64575 64571 64086 64578 64580
spec 64146 64552 64153
subst 64570 64572 64114 64581 64582
refl 64566
law 64584
subst 64569 64565 64114 64583 64585
spec 64317 64553 64318
subst 64564 64566 64115 64586 64587
subst 64564 64115 64088 64116 64588
refl 64560
law 64590
subst 64563 64559 64088 64589 64591
+ 64549 1
+ 51 64316
= 64593 64594
spec 4993 64277 4994
spec 64595 64553 64596
subst 64558 64560 64089 64592 64597
* 51 64546
* 238 64546
+ 64599 64600
* 51 64549
* 4941 64549
+ 64602 64603
= 64604 1
+ 64546 64600
+ 64549 64603
= 64607 64593
= 64603 1
+ 1 64082
+ 64546 64610
+ 5 64099
+ 64549 64612
= 64613 1
+ 64277 64610
+ 51 64615
+ 64281 64612
+ 51 64617
= 64618 238
= 64617 1
+ 1999 64610
+ 1 64621
+ 491 64612
+ 5 64623
= 64624 8
spec 64310 64082 64311
refl 64622
law 64627
subst 64625 64621 64286 64626 64628
spec 64317 64610 64318
subst 64620 64622 64552 64629 64630
refl 64616
law 64632
subst 64619 64615 64552 64631 64633
spec 64595 64610 64596
subst 64614 64616 64553 64634 64635
* 1 64546
+ 64599 64637
* 5 64549
+ 64602 64639
= 64640 1
+ 64546 64637
+ 64549 64639
= 64643 64593
= 64639 1
+ 52 64359
+ 39403 64361
= 64647 1
+ 1 64359
+ 5 64361
= 64650 8
refl 64649
law 64652
subst 64651 64359 64082 64368 64653
+ 1 64361
= 64647 64655
refl 64646
law 64657
subst 64656 52 1 39408 64658
subst 64648 64649 64610 64654 64659
spec 61132 64277 61133
subst 64645 64646 64610 64660 64661
refl 64642
law 64663
subst 64644 64637 64610 64662 64664
+ 1 64639
= 64640 64666
= 64602 1
+ 33927 64400
+ 33927 64402
= 64670 1
+ 51 64400
+ 51 64402
= 64673 238
refl 64672
law 64675
subst 64674 64400 64277 64429 64676
= 64670 64433
refl 64669
law 64679
subst 64678 33927 51 33932 64680
subst 64671 64672 64546 64677 64681
spec 36409 64277 36415
subst 64668 64669 64546 64682 64683
refl 64638
law 64685
subst 64667 64599 64546 64684 64686
subst 64641 64642 64611 64665 64687
spec 4944 64546 64456
subst 64609 64638 64611 64688 64689
subst 64609 64611 64553 64636 64690
refl 64606
law 64692
subst 64608 64600 64553 64691 64693
+ 1 64603
= 64604 64695
refl 64601
law 64697
subst 64696 64599 64546 64684 64698
subst 64605 64606 64554 64694 64699
* 64548 1
+ 55 4942
= 64701 64702
spec 4945 238 4946
spec 64703 64546 64704
subst 64551 64601 64554 64700 64705
subst 64551 64554 64089 64598 64706
* 198 1
s 64708
* 4988 64709
* 64548 64079
= 64711 64701
= 64079 1
+ 64277 51
+ 64281 51
= 64715 1
+ 51 1999
+ 1 64717
spec 62358 1999 62360
+ 1999 51
+ 1 64720
+ 491 51
+ 5 64722
= 64723 8
= 64144 64481
spec 15 1999 4245
spec 64725 51 64726
refl 64721
law 64728
subst 64724 64720 64717 64727 64729
spec 64317 51 64318
subst 64716 64721 64718 64730 64731
subst 64716 64718 64546 64719 64732
s 64277
= 1 64715
+ 64277 0
s 64736
+ 64281 0
s 64738
= 64739 198
add0 64277
law 64741
refl 64737
law 64743
subst 64740 64736 64277 64742 64744
addS 64277 0
law 64746
subst 64716 64737 64734 64745 64747
refl 64714
law 64749
subst 64735 64714 64734 64748 64750
= 64079 198
= 64078 1
* 238 1
* 4941 5
= 64755 1
+ 55 1999
+ 239 491
= 64758 64481
refl 64757
law 64760
subst 64759 55 1 61550 64761
spec 4944 1 64456
subst 64756 64757 64277 64762 64763
= 64078 64
refl 64708
law 64766
subst 64765 198 238 53501 64767
subst 64753 64754 64277 64764 64768
refl 64709
law 64770
subst 64752 64708 64277 64769 64771
subst 64713 64734 64714 64751 64772
subst 64713 64714 64546 64733 64773
refl 64710
law 64775
subst 64712 64709 64546 64774 64776
* 1 64079
= 64080 64778
s 198
= 57821 1
+ 238 51
+ 4941 51
= 64783 1
+ 51 2018
+ 51 21385
= 64786 238
refl 64785
law 64788
subst 64787 2018 238 53487 64789
spec 4992 51 63372
subst 64784 64785 4988 64790 64791
s 238
= 1 64783
+ 238 0
s 64795
+ 4941 0
s 64797
= 64798 198
add0 238
law 64800
refl 64796
law 64802
subst 64799 64795 238 64801 64803
addS 238 0
law 64805
subst 64784 64796 64793 64804 64806
refl 64782
law 64808
subst 64794 64782 64793 64807 64809
= 57821 198
refl 64780
law 64812
subst 64811 198 238 53501 64813
subst 64781 64793 64782 64810 64814
subst 64781 64782 4988 64792 64815
* 64780 64709
refl 64817
law 64818
subst 64779 64780 4988 64816 64819
subst 64081 64710 64547 64777 64820
subst 64081 64547 64089 64707 64821
subst 64081 64089 64092 64545 64822
subst 64077 198 5 55660 64823
mp 64071 64072 64824
intro 64825
mp 64068 4245 64826
intro 64827
gen 64828
mp 201 55653 64829
intro 64830
dne 64831
intro 64832
gen 64833
mp 499 64062 64834
intro 64835
spec 203 1 4245
mp 197 64837 49663
intro 64838
gen 64839
mp 490 64836 64840
intro 64841
imp 468 89
all 64843
= 59783 17
imp 64845 89
all 64846
imp 64847 89
imp 64848 89
imp 282 64849
imp 64850 89
imp 64851 89
all 64852
imp 64853 89
* 198 5
spec 452 64855 4245
spec 64854 17 64856
imp 292 89
all 64858
imp 64859 89
spec 64858 1 4245
imp 59790 292
* 532 1
+ 64863 5
= 64864 260
imp 64865 89
all 64866
imp 64867 89
imp 64868 89
imp 54279 64869
imp 64870 89
imp 64871 54288
all 64872
= 461 267
imp 64874 89
all 64875
imp 64876 89
imp 64877 89
imp 459 64878
imp 64879 89
imp 64880 54298
all 64881
all 64882
spec 481 117 4245
spec 64883 17 64884
spec 64873 5 64885
spec 64862 1 64886
mp 468 64887 4245
mp 477 64861 64888
intro 64889
mp 64860 4245 64890
intro 64891
gen 64892
mp 64844 64857 64893
intro 64894
dne 64895
gen 64896
gen 64897
gen 64898
mp 488 64842 64899
intro 64900
mp 467 4245 59917
intro 64902
dne 64903
mp 459 4245 64904
mp 465 4245 4245
intro 64906
intro 64907
mp 467 4245 64908
intro 64909
dne 64910
spec 612 1 4245
= 1 59930
subst 64913 461 132 4245 59938
subst 49385 461 470 59939 64914
mp 471 64912 64915
intro 64916
mp 614 4245 64917
intro 64918
gen 64919
mp 464 64911 64920
intro 64921
dne 64922
mp 474 64905 64923
intro 64924
intro 64925
gen 64926
gen 64927
gen 64928
gen 64929
mp 482 64901 64930
intro 64931
= 441 173
imp 64933 89
all 64934
imp 64935 89
imp 64936 89
imp 439 64937
imp 64938 89
imp 64939 89
all 64940
imp 64941 89
imp 451 64942
all 64943
= 55665 0
imp 64945 89
all 64946
imp 64947 89
imp 64948 89
imp 55664 64949
imp 64950 89
imp 64951 89
all 64952
imp 64953 89
ind 451
+ 58 0
= 64956 0
imp 64957 89
all 64958
imp 64959 89
imp 64960 89
imp 373 64961
imp 64962 89
spec 64952 0 4245
mp 373 4245 63337
* 198 0
+ 64966 0
= 64967 0
spec 64958 0 4245
* 6 0
+ 64970 0
= 64971 1
mul0 198
law 64973
add0 64966
law 64975
subst 64972 64966 0 64974 64976
mp 64968 64969 64977
intro 64978
mp 64960 64965 64979
intro 64980
mp 64963 64964 64981
intro 64982
mp 64954 64955 64983
+ 717 5
= 64985 254
imp 64986 89
all 64987
imp 64988 89
imp 64989 89
imp 55680 64990
imp 64991 89
imp 64992 89
all 64993
imp 64994 89
mp 445 4245 4245
intro 64996
intro 64997
mp 447 4245 64998
intro 64999
dne 65000
+ 59970 5
= 65002 707
imp 65003 89
all 65004
imp 65005 89
imp 65006 89
imp 55695 65007
imp 65008 89
imp 65009 89
all 65010
imp 65011 89
= 6 254
imp 65013 89
s 173
+ 65015 1
= 65016 707
imp 65017 89
all 65018
imp 65019 89
+ 717 173
= 65021 254
imp 65022 89
all 65023
imp 65024 89
imp 65025 89
imp 65020 65026
imp 65027 89
spec 65010 6 4245
imp 52984 89
= 57126 5
imp 65031 89
all 65032
imp 65033 89
imp 65030 65034
imp 1665 65035
spec 215 6 4245
spec 65036 254 65037
mp 59146 65038 4245
mp 65014 65039 4245
mp 65020 4245 65040
+ 440 6
= 65042 173
spec 65023 1 4245
+ 714 173
= 65045 1
s 441
s 59960
= 65048 198
refl 65047
law 65050
subst 65049 441 17 4245 65051
addS 440 5
law 65053
subst 65046 65047 173 65052 65054
mp 65043 65044 65055
intro 65056
mp 65025 65041 65057
intro 65058
mp 65028 65029 65059
intro 65060
mp 65012 4245 65061
intro 65062
+ 717 0
= 65064 254
imp 65065 89
all 65066
imp 65067 89
imp 65068 89
imp 48853 65069
imp 65070 89
spec 65010 0 4245
spec 373 117 4245
mp 48853 4245 65073
* 254 198
+ 65075 0
= 65076 173
spec 65066 198 4245
+ 60374 0
= 65079 1
+ 440 254
= 60218 1
+ 64 1
+ 64 173
= 65083 65084
= 1 707
= 1 173
refl 6
law 65088
subst 65087 6 254 4245 65089
refl 254
law 65091
subst 65086 254 6 65090 65092
+ 58 6
refl 65094
law 65095
subst 65085 6 254 65093 65096
subst 65082 65042 173 65055 65097
mulS 254 1
law 65099
add0 65075
law 65101
subst 65080 65075 65081 65100 65102
subst 65080 65081 173 65098 65103
mp 65077 65078 65104
intro 65105
mp 65068 65074 65106
intro 65107
mp 65071 65072 65108
intro 65109
mp 65012 4245 65110
intro 65111
mp 65014 65063 65112
intro 65113
dne 65114
mp 65012 4245 65115
intro 65116
gen 65117
mp 444 65001 65118
intro 65119
dne 65120
intro 65121
mp 447 4245 60108
intro 65123
dne 65124
mp 439 65122 65125
mp 64995 4245 65126
intro 65127
gen 65128
mp 450 4245 65129
intro 65130
dne 65131
intro 65132
gen 65133
mp 64944 64984 65134
gen 65135
mp 453 64932 65136
intro 65137
= 8 254
imp 65139 89
all 65140
imp 65141 89
imp 65142 421
imp 382 65143
all 65144
imp 65145 425
imp 65146 89
imp 65147 89
imp 382 65148
imp 65149 89
imp 65150 89
all 65151
imp 65152 89
imp 433 65153
all 65154
imp 1715 421
imp 382 65156
all 65157
imp 65158 205
imp 65159 89
imp 65160 89
imp 382 65161
imp 65162 89
imp 65163 89
all 65164
imp 65165 89
ind 433
= 59 173
imp 65168 89
all 65169
imp 65170 89
imp 1715 65171
imp 382 65172
all 65173
imp 107 89
imp 65174 65175
imp 65176 89
imp 65177 89
imp 373 65178
imp 65179 89
spec 65164 198 4245
spec 4306 1 4307
spec 4305 0 65182
mp 382 65183 4245
mp 1715 65184 4245
mp 18097 18098 65185
intro 65186
dne 65187
intro 65188
intro 65189
gen 65190
mp 65174 4245 65191
mp 107 65192 52073
intro 65193
mp 65177 64965 65194
intro 65195
mp 65180 65181 65196
intro 65197
mp 65166 65167 65198
= 8 707
imp 65200 89
all 65201
imp 65202 89
imp 65203 421
imp 382 65204
all 65205
imp 769 89
imp 65206 65207
imp 65208 89
imp 65209 89
imp 382 65210
imp 65211 89
imp 65212 89
all 65213
imp 65214 89
* 5 173
= 238 65216
imp 65217 89
all 65218
imp 65219 89
* 17 254
= 59 65221
imp 65222 89
all 65223
imp 65224 89
imp 65142 65225
imp 382 65226
all 65227
= 118 65216
imp 65229 89
all 65230
imp 65231 89
imp 65232 89
imp 65228 65233
imp 65234 89
imp 65235 89
imp 65220 65236
imp 65237 89
spec 65213 64523 4245
spec 389 1 4245
spec 388 6 65240
mp 382 65241 4245
spec 373 5 4245
mp 49683 65242 65243
mp 65220 4245 65244
imp 65087 89
= 70 117
imp 65247 89
all 65248
imp 65249 89
= 70 153
imp 65251 89
all 65252
imp 65253 89
imp 65250 65254
spec 402 1 4245
spec 401 5 65256
spec 65255 173 65257
imp 515 567
imp 382 65259
spec 65260 1 4245
mp 382 65261 4245
spec 404 17 62703
spec 214 173 60472
mp 65142 65264 4245
mp 65246 65265 4245
mp 439 65263 65266
mp 417 65262 65267
mp 421 65258 65268
mp 65225 4245 65269
intro 65270
= 64 65216
spec 65223 5 4245
= 32965 65221
subst 26207 1 173 4245 26216
* 1 254
= 440 65276
spec 66 173 4245
spec 65277 5 65278
subst 65274 173 1 65275 65279
mp 65272 65273 65280
intro 65281
mp 65225 4245 65282
intro 65283
mp 65246 65271 65284
intro 65285
dne 65286
intro 65287
intro 65288
gen 65289
mp 65228 4245 65290
= 8 65216
imp 65292 89
all 65293
imp 65294 89
spec 7411 1 7412
spec 50308 64523 65296
mp 126 65297 4245
spec 412 1 4245
spec 411 6 65299
mp 49683 65300 65243
mp 65295 65298 65301
mp 65232 65291 65302
intro 65303
mp 65235 65245 65304
intro 65305
mp 65238 65239 65306
intro 65307
intro 65308
mp 126 4245 4245
intro 65310
intro 65311
mp 426 4245 65312
intro 65313
dne 65314
mp 126 65309 65315
intro 65316
mp 424 4245 4245
intro 65318
intro 65319
mp 426 4245 65320
intro 65321
dne 65322
mp 424 65317 65323
intro 65324
mp 427 4245 4245
intro 65326
intro 65327
mp 429 4245 65328
intro 65329
dne 65330
mp 427 65325 65331
intro 65332
mp 429 4245 59112
intro 65334
dne 65335
mp 382 65333 65336
intro 65337
mp 430 65338 4245
mp 65215 4245 65339
intro 65340
gen 65341
mp 432 4245 65342
intro 65343
dne 65344
intro 65345
gen 65346
mp 65155 65199 65347
gen 65348
mp 435 65138 65349
intro 65350
= 118 47937
imp 65352 89
all 65353
imp 65354 89
imp 53613 126
imp 65355 65356
spec 50309 39403 50310
spec 65357 59 65358
= 5 39403
spec 36650 39403 36651
= 1 47935
refl 39403
law 65363
subst 65362 39403 5 53232 65364
mp 65360 65361 65365
mp 53571 65359 65366
= 53605 153
imp 65368 89
all 65369
imp 65370 89
imp 382 65371
imp 50363 65372
spec 53294 51 53304
spec 65373 1 65374
mp 33605 65375 33636
mp 382 65376 4245
mp 53623 65367 65377
intro 65378
gen 65379
gen 65380
mp 413 65351 65381
intro 65382
= 52961 21385
imp 65384 89
all 65385
imp 65386 89
= 9198 18
imp 65388 89
all 65389
imp 65390 89
imp 65391 3027
all 65392
spec 171 5 4245
spec 65393 1 65394
spec 169 51 65395
= 174 21385
imp 65397 89
all 65398
imp 65399 89
= 52961 173
imp 65401 89
all 65402
imp 65403 89
= 52974 254
imp 65405 89
all 65406
imp 65407 89
imp 1665 52978
imp 65408 65409
spec 53026 6 53027
spec 65410 2018 65411
= 21385 6
imp 52990 52978
spec 115 21385 4245
spec 65414 6 65415
subst 65087 6 4941 53001 65089
subst 52990 4941 6 65417 22231
mp 65413 65416 65418
mp 65404 65412 65419
= 7 21385
imp 65421 89
all 65422
imp 65423 89
imp 191 1665
imp 49393 65425
spec 30757 198 30758
spec 65426 2018 65427
mp 178 65428 4245
= 198 2018
spec 53483 2018 53484
subst 53488 2018 238 53487 53499
subst 53482 238 2018 65432 53501
mp 65430 65431 65433
mp 65424 65429 65434
mp 65400 65420 65435
mp 65387 65396 65436
intro 65437
gen 65438
gen 65439
mp 406 65383 65440
intro 65441
= 1775 500
imp 65443 89
all 65444
imp 65445 89
* 117 64
= 65447 69
spec 65444 64 4245
* 132 2511
= 65450 1
* 391 5
* 1442 17
= 65453 32965
refl 65452
law 65455
subst 65454 391 17 4245 65456
= 1 65453
spec 41442 5 47168
subst 65458 65452 65447 65459 65456
subst 65451 65452 69 65457 65460
mp 65448 65449 65461
intro 65462
mp 65446 4245 65463
intro 65464
gen 65465
mp 394 4245 65466
intro 65467
dne 65468
intro 65469
gen 65470
gen 65471
gen 65472
mp 403 65442 65473
intro 65474
+ 33927 1
= 65476 69
imp 65477 89
all 65478
imp 65479 89
= 238 33927
imp 65481 89
all 65482
imp 65483 89
= 65476 5
imp 65485 89
all 65486
imp 65487 89
imp 65488 382
imp 65484 65489
spec 4306 33927 4307
spec 65490 59 65491
= 51 33927
= 51 1
imp 65494 382
spec 115 51 4245
spec 65495 33927 65496
= 1 33927
refl 33927
law 65499
subst 65498 33927 51 33932 65500
mp 65493 65497 65501
mp 65484 65492 65502
= 65476 153
imp 65504 89
all 65505
imp 65506 89
imp 382 65507
imp 641 65508
= 16785 1442
imp 65510 89
all 65511
imp 65512 89
imp 113 65513
imp 511 65514
all 65515
spec 16800 5 16801
spec 65516 51 65517
spec 65509 1 65518
mp 378 65519 4245
mp 382 65520 4245
mp 65480 65503 65521
intro 65522
intro 65523
gen 65524
gen 65525
mp 390 65475 65526
intro 65527
gen 49689
mp 374 65528 65529
intro 65530
= 51 230
imp 65532 89
all 65533
imp 65534 89
imp 65535 89
imp 228 65536
imp 65537 89
= 51 269
imp 65539 89
all 65540
imp 65541 89
imp 65542 89
imp 266 65543
imp 65544 89
+ 49887 2632
s 65546
+ 65547 1
= 65548 302
imp 65549 89
all 65550
imp 65551 89
+ 307 65546
= 51 65553
imp 65554 89
all 65555
imp 65556 89
imp 65557 89
imp 65552 65558
imp 65559 89
+ 17 37035
s 65561
+ 65562 1
= 65563 321
imp 65564 89
all 65565
imp 65566 89
+ 326 65561
= 283 65568
imp 65569 89
all 65570
imp 65571 89
imp 65572 89
imp 65567 65573
imp 65574 89
imp 65575 89
imp 65560 65576
imp 65577 89
imp 292 65578
imp 65545 65579
imp 259 65580
all 65581
all 65582
all 65583
imp 65538 344
imp 65585 89
imp 65586 89
imp 65584 65587
imp 65588 89
imp 65589 89
imp 253 65590
imp 65591 89
imp 65592 89
imp 65538 65593
imp 65594 89
imp 65595 89
all 65596
imp 65597 89
imp 65598 89
all 65599
imp 65600 89
imp 65601 89
all 65602
imp 65603 89
spec 365 51 4245
s 33927
= 222 65606
imp 65607 89
all 65608
imp 65609 89
* 1 65606
+ 65611 51
= 51 65612
imp 65613 89
all 65614
imp 65615 89
imp 65616 89
imp 65610 65617
imp 65618 89
* 254 51
s 65620
= 174 65621
imp 65622 89
all 65623
imp 65624 89
* 1 65621
+ 65626 17
= 51 65627
imp 65628 89
all 65629
imp 65630 89
imp 65631 89
imp 65625 65632
imp 65633 89
s 37289
+ 65635 1
* 300 51
s 65637
= 65636 65638
imp 65639 89
all 65640
imp 65641 89
* 1 65638
+ 65643 37289
= 51 65644
imp 65645 89
all 65646
imp 65647 89
imp 65648 89
imp 65642 65649
imp 65650 89
s 37232
+ 65652 1
= 65653 321
imp 65654 89
all 65655
imp 65656 89
+ 326 37232
= 283 65658
imp 65659 89
all 65660
imp 65661 89
imp 65662 89
imp 65657 65663
imp 65664 89
imp 65665 89
imp 65651 65666
imp 65667 89
imp 292 65668
imp 65634 65669
imp 259 65670
all 65671
all 65672
all 65673
imp 65619 344
imp 65675 89
imp 65676 89
imp 65674 65677
imp 65678 89
imp 65679 89
imp 253 65680
imp 65681 89
imp 65682 89
imp 65619 65683
imp 65684 89
imp 65685 89
all 65686
imp 65687 89
imp 65688 89
all 65689
imp 65690 89
spec 65602 51 4245
= 0 246
imp 65693 89
all 65694
imp 65695 89
imp 65696 89
imp 244 65697
imp 65698 89
= 0 285
imp 65700 89
all 65701
imp 65702 89
imp 65703 89
imp 282 65704
imp 65705 89
+ 3107 1749
s 65707
+ 65708 1
= 65709 65638
imp 65710 89
all 65711
imp 65712 89
+ 65643 65707
= 51 65714
imp 65715 89
all 65716
imp 65717 89
imp 65718 89
imp 65713 65719
imp 65720 89
+ 17 1303
s 65722
+ 65723 1
= 65724 321
imp 65725 89
all 65726
imp 65727 89
+ 326 65722
= 0 65729
imp 65730 89
all 65731
imp 65732 89
imp 65733 89
imp 65728 65734
imp 65735 89
imp 65736 89
imp 65721 65737
imp 65738 89
imp 65706 65739
imp 65634 65740
imp 259 65741
all 65742
all 65743
all 65744
imp 65699 89
imp 65619 65746
imp 65747 89
imp 65748 89
imp 65745 65749
imp 65750 89
imp 65751 89
imp 65699 65752
imp 65753 89
imp 65754 89
imp 65619 65755
imp 65756 89
imp 65757 89
all 65758
imp 65759 89
spec 65689 0 4245
= 238 65606
imp 65762 89
all 65763
imp 65764 89
+ 65611 0
= 0 65766
imp 65767 89
all 65768
imp 65769 89
imp 65770 89
imp 65765 65771
imp 65772 89
= 7 65621
imp 65774 89
all 65775
imp 65776 89
+ 65626 5
= 0 65778
imp 65779 89
all 65780
imp 65781 89
imp 65782 89
imp 65777 65783
imp 65784 89
s 1443
+ 65786 1
= 65787 65638
imp 65788 89
all 65789
imp 65790 89
+ 65643 1443
= 51 65792
imp 65793 89
all 65794
imp 65795 89
imp 65796 89
imp 65791 65797
imp 65798 89
s 1449
+ 65800 1
= 65801 65638
imp 65802 89
all 65803
imp 65804 89
+ 65643 1449
= 0 65806
imp 65807 89
all 65808
imp 65809 89
imp 65810 89
imp 65805 65811
imp 65812 89
imp 65813 89
imp 65799 65814
imp 65815 89
imp 65785 65816
imp 65634 65817
imp 259 65818
all 65819
all 65820
all 65821
imp 65773 89
imp 65619 65823
imp 65824 89
imp 65825 89
imp 65822 65826
imp 65827 89
imp 65828 89
imp 65773 65829
imp 65830 89
imp 65831 89
imp 65619 65832
imp 65833 89
spec 65758 51 4245
+ 221 0
= 65836 65606
spec 65608 0 4245
= 65836 1
= 1 65606
= 65606 1
= 65606 198
refl 65606
law 65843
subst 65842 33927 51 33932 65844
subst 65841 221 4896 5057 65845
subst 65840 65606 4896 65846 65844
= 65836 39414
refl 65836
law 65849
subst 65848 221 4896 5057 65850
subst 65839 5027 4896 5031 65851
subst 65839 4896 65606 65847 65852
mp 65837 65838 65853
intro 65854
mp 65610 4245 65855
* 0 65606
+ 65857 51
= 51 65858
spec 65614 0 4245
= 1 65858
= 65858 1
= 65858 2018
= 65857 1
* 0 4896
spec 49 4896 4245
= 65857 48
refl 65857
law 65868
subst 65867 65606 4896 65846 65869
subst 65864 65865 0 65866 65870
refl 65858
law 65872
subst 65863 65857 0 65871 65873
subst 65862 46564 51 46565 65874
subst 65861 65858 51 65875 65873
mp 65859 65860 65876
intro 65877
mp 65616 65856 65878
intro 65879
mp 65619 4245 65880
= 4896 65606
spec 65763 51 4245
mp 65882 65883 65847
intro 65884
mp 65765 4245 65885
+ 65857 0
= 0 65887
spec 65768 0 4245
= 1 65887
= 65887 1
+ 0 0
add0 0
law 65893
= 65887 39414
refl 65887
law 65896
subst 65895 65857 0 65871 65897
subst 65891 65892 0 65894 65898
subst 65890 65887 0 65899 65897
mp 65888 65889 65900
intro 65901
mp 65770 65886 65902
intro 65903
mp 65773 4245 65904
= 255 117
imp 65906 89
all 65907
imp 65908 89
spec 186 17 4245
= 708 0
imp 65911 89
all 65912
imp 65913 89
imp 102 7398
imp 65914 65915
spec 54988 0 54989
spec 65916 17 65917
mp 259 65918 4245
mp 48861 65919 48865
mp 65909 65910 65920
intro 65921
dne 65922
intro 65923
intro 65924
intro 65925
gen 65926
gen 65927
gen 65928
mp 65822 4245 65929
mp 65773 65881 65904
intro 65931
mp 65825 65930 65932
intro 65933
mp 65828 65905 65934
intro 65935
mp 65831 65881 65936
intro 65937
mp 65834 65835 65938
intro 65939
mp 65760 65761 65940
intro 65941
mp 65691 65692 65942
intro 65943
mp 65604 65605 65944
intro 65945
gen 65946
gen 65947
mp 369 65531 65948
intro 65949
spec 30757 1 30758
spec 50230 5 65951
spec 59506 1 59507
mp 113 65953 4245
mp 192 65954 4245
mp 191 65952 65955
mp 209 65956 4245
mp 30747 30748 65957
intro 65958
dne 65959
intro 65960
intro 65961
gen 65962
gen 65963
mp 220 65950 65964
intro 65965
mp 197 64837 4245
spec 1682 1 4245
= 55502 1
= 1 138
refl 140
law 65971
subst 65970 140 17 4245 65972
subst 1099 17 140 65973 9090
= 55502 133
+ 51 8953
+ 117 198
+ 132 6
= 1 65978
= 65978 1
+ 117 238
+ 132 4941
= 65982 1
+ 51 118
+ 51 9197
= 65985 238
refl 65984
law 65987
subst 65986 118 8953 18047 65988
+ 132 238
+ 51 133
= 65990 65991
spec 61426 51 61427
spec 65992 1 65993
subst 65983 65984 65976 65989 65994
= 65978 133
refl 65977
law 65997
subst 65996 198 238 53501 65998
subst 65980 65981 65976 65995 65999
subst 65979 65977 65976 66000 65998
+ 4624 5
= 66002 1
+ 4624 1
= 66004 65991
spec 4993 117 4994
spec 66005 1 66006
subst 66003 65984 65976 65989 66007
= 55502 13
refl 255
law 66010
subst 66009 254 4619 4889 66011
subst 65969 53520 65976 66008 66012
subst 65969 65976 65977 66001 66013
subst 65975 198 5 55660 66014
subst 65969 140 17 65974 66015
mp 1144 65968 66016
intro 66017
mp 1684 4245 66018
intro 66019
gen 66020
mp 201 65967 66021
intro 66022
dne 66023
mp 1147 4245 66024
intro 66025
= 117 118
subst 66027 0 1 49661 50486
subst 25320 25 5 4245 66028
mp 37 4245 66029
intro 66030
dne 66031
mp 1147 4245 66032
intro 66033
mp 197 66026 66034
intro 66035
dne 66036
mp 1147 4245 66037
intro 66038
gen 66039
mp 112 4245 66040
intro 66041
dne 66042
intro 66043
intro 66044
gen 66045
gen 66046
mp 216 65966 66047
intro 66048
= 8 173
imp 66050 89
all 66051
imp 66052 89
imp 2933 66053
all 66054
imp 211 66055
all 66056
imp 102 89
imp 66058 1715
all 66059
ind 211
mp 102 4245 36936
intro 66062
dne 66063
intro 66064
gen 66065
mp 66060 66061 66066
= 25 254
imp 66068 89
all 66069
imp 66070 89
spec 180 1 4245
spec 179 17 66072
imp 65207 515
spec 66074 1 4245
imp 769 49364
spec 180 17 4245
spec 66076 1 66077
mp 126 66078 4245
subst 7398 198 5 55660 66079
mp 1147 4245 66080
intro 66081
mp 425 66075 66082
mp 417 66073 66083
subst 65203 198 5 55660 66084
mp 66071 4245 66085
intro 66086
gen 66087
mp 201 65967 66088
intro 66089
dne 66090
mp 66053 4245 66091
intro 66092
spec 102 6 4245
subst 65142 0 1 49661 66094
mp 66053 4245 66095
intro 66096
mp 197 66093 66097
intro 66098
dne 66099
intro 66100
gen 66101
intro 66102
gen 66103
mp 66057 66067 66104
mp 212 66049 66105
intro 66106
= 198 0
imp 66108 89
= 6 198
imp 66110 89
all 66111
imp 66112 89
imp 66109 66113
imp 203 66114
all 66115
imp 49642 89
= 0 198
imp 66118 89
all 66119
imp 66120 89
imp 66117 66121
ind 203
mp 49642 4245 14697
intro 66124
dne 66125
intro 66126
mp 66122 66123 66127
= 198 198
spec 66111 1 4245
refl 198
law 66131
mp 66129 66130 66132
intro 66133
intro 66134
intro 66135
gen 66136
mp 66116 66128 66137
mp 204 66107 66138
intro 66139
mp 191 65952 4245
spec 114 5 53582
mp 26207 66142 26319
mp 209 66141 66143
mp 30747 30748 66144
intro 66145
intro 66146
gen 66147
gen 66148
mp 195 66140 66149
intro 66150
nz 1
law 66152
+ 5 198
= 66154 50591
+ 1 6
= 66156 39414
= 6 0
imp 66157 66158
+ 1 173
= 66160 13
= 173 5
imp 66161 66162
all 66163
spec 46 198 4245
spec 66164 0 66165
spec 66159 5 66166
+ 17 6
= 66168 1
subst 63352 5 50591 50597 4245
+ 17 4941
= 66171 1
+ 17 238
= 66173 63360
spec 61280 51 61281
spec 66174 1 66175
subst 66172 4991 63349 63359 66176
= 66168 25
refl 66154
law 66179
subst 66178 198 238 53501 66180
subst 66169 62357 63349 66177 66181
subst 66169 63349 7 63370 66182
subst 66169 7 50591 66170 66183
mp 66155 66167 66184
mp 66108 66153 66185
mp 89 4245 66186
intro 66187
gen 66188
mp 184 4245 66189
intro 66190
dne 66191
intro 66192
gen 66193
mp 187 66151 66194
intro 66195
spec 49391 1 4245
= 51455 198
subst 1119 5 25 50461 26318
+ 51 42
= 1 1138
= 1138 1
+ 42 51
+ 1832 51
= 66204 1
+ 1 22207
spec 62358 17 62360
+ 1 1997
+ 5 4865
= 66209 8
refl 66208
law 66211
subst 66210 1997 22207 47646 66212
= 50252 61278
spec 22 17 61026
spec 66214 51 66215
subst 66205 66208 66206 66213 66216
subst 66205 66206 66200 66207 66217
s 42
= 1 66204
+ 42 0
s 66221
+ 1832 0
s 66223
= 66224 198
add0 42
law 66226
refl 66222
law 66228
subst 66225 66221 42 66227 66229
addS 42 0
law 66231
subst 66205 66222 66219 66230 66232
refl 66203
law 66234
subst 66220 66203 66219 66233 66235
= 1138 198
refl 55545
law 66238
subst 66237 25 42 49830 66239
subst 66202 66219 66203 66236 66240
subst 66202 66203 66200 66218 66241
subst 66201 55545 66200 66242 66239
+ 4619 5
= 66244 1
+ 51 140
= 66246 238
refl 63360
law 66248
subst 66247 25 42 49830 66249
= 53520 65984
spec 4993 17 4994
spec 66251 1 66252
subst 66245 63360 66200 66250 66253
= 51455 13
refl 174
law 66256
subst 66255 173 22207 63729 66257
subst 55550 53471 66200 66254 66258
subst 55550 66200 55545 66243 66259
subst 66198 25 5 66199 66260
mp 175 66197 66261
intro 66262
mp 49393 4245 66263
intro 66264
gen 66265
mp 112 4245 66266
intro 66267
dne 66268
intro 66269
gen 66270
gen 66271
mp 181 66196 66272
intro 66273
spec 135 1 4245
+ 118 5
= 66276 18
= 9198 118
= 9197 117
imp 66278 66279
= 50375 8
= 50374 5
imp 66281 66282
all 66283
spec 40 118 4245
spec 66284 17 66285
spec 66280 5 66286
+ 9197 17
= 66288 1
+ 1 1832
+ 138 5
= 1 66291
= 66291 1
+ 1748 5
= 66294 1
+ 5 8953
spec 32 117 61296
+ 17 9197
= 66298 25
refl 61278
law 66300
subst 66299 118 8953 18047 66301
+ 17 133
= 50261 66303
spec 60984 117 60985
spec 66304 1 66305
subst 66295 61278 66296 66302 66306
subst 66295 66296 66290 66297 66307
= 66291 13
refl 164
law 66310
subst 66309 140 1832 50100 66311
subst 66293 50252 66290 66308 66312
subst 66292 164 66290 66313 66311
+ 8953 5
+ 16899 17
= 66316 1
+ 1 140
+ 5 138
= 66319 8
refl 66318
law 66321
subst 66320 140 1832 50100 66322
+ 16899 1
= 66324 47795
spec 22 117 61026
spec 66325 5 66326
subst 66317 66318 66290 66323 66327
= 66288 42
refl 66276
law 66330
subst 66329 118 8953 18047 66331
subst 66289 66315 66290 66328 66332
subst 66289 66290 164 66314 66333
subst 66289 164 18 4245 66334
mp 66277 66287 66335
mp 119 66275 66336
intro 66337
mp 137 4245 66338
intro 66339
gen 66340
mp 167 4245 66341
intro 66342
dne 66343
intro 66344
gen 66345
gen 66346
gen 66347
mp 172 66274 66348
intro 66349
+ 2164 1
= 66351 151
imp 66352 89
all 66353
imp 66354 89
+ 40571 1
= 66356 2164
imp 66357 89
all 66358
imp 66359 89
+ 2003 1775
+ 2164 66361
= 66362 151
spec 66358 66361 4245
+ 41485 64
+ 40571 66365
= 66366 2006
subst 14706 623 132 4245 14712
subst 3386 132 623 66368 30733
* 13008 5
+ 41485 66370
+ 40571 66371
* 13008 1
= 66372 66373
subst 18046 118 17 4245 18049
subst 1099 17 118 66375 9090
= 66372 1
+ 2003 41323
+ 12314 66378
+ 64 66379
* 623 118
* 13008 9197
= 1 66382
= 66382 1
* 14705 8953
+ 17 260
* 66386 16899
= 66387 1
+ 64 2003
+ 12314 41323
+ 66389 66390
+ 2511 41485
+ 1303 41333
+ 66392 66393
= 66394 1
+ 2003 66390
+ 64 66396
+ 41485 66393
+ 2511 66398
= 66399 61646
+ 41485 48646
+ 1303 48580
= 66401 66402
spec 63773 12314 63774
spec 66403 41323 66404
refl 66397
law 66406
subst 66400 66396 66379 66405 66407
+ 66392 1
+ 2511 48580
= 66409 66410
spec 61749 2003 61750
spec 66411 66390 66412
subst 66395 66397 66380 66408 66413
* 5 8953
* 283 8953
+ 66415 66416
* 17 16899
* 260 16899
+ 66418 66419
= 66420 1
+ 66389 66416
+ 66392 66419
= 66423 66409
= 66419 1
+ 1304 2164
+ 3517 40571
= 66427 1
+ 12314 2164
+ 1303 40571
= 66430 48646
refl 66429
law 66432
subst 66431 2164 41323 41356 66433
+ 1 40571
= 66427 66435
refl 66426
law 66437
subst 66436 1304 12314 48657 66438
subst 66428 66429 66390 66434 66439
spec 41783 1 41784
spec 22727 117 66441
subst 66425 66426 66390 66440 66442
refl 66422
law 66444
subst 66424 66416 66390 66443 66445
+ 1 66419
= 66420 66447
= 66418 1
+ 59 2003
+ 69 41485
= 66451 48581
refl 66450
law 66453
subst 66452 59 64 47091 66454
spec 47111 1 47112
spec 72 117 66456
subst 66449 66450 66389 66455 66457
refl 66417
law 66459
subst 66448 66415 66389 66458 66460
subst 66421 66422 66391 66446 66461
* 66386 1
+ 70 3519
= 66463 66464
* 140 1
+ 391 59
= 66466 66467
all 66468
spec 80 5 4245
spec 66469 283 66470
spec 66465 8953 66471
subst 66388 66417 66391 66462 66472
subst 66388 66391 66380 66414 66473
* 14705 118
* 66386 9197
= 66476 66463
refl 66475
law 66478
subst 66477 118 8953 18047 66479
* 1 9197
= 66382 66481
refl 66381
law 66483
subst 66482 623 14705 14710 66484
subst 66384 66475 66385 66480 66485
subst 66384 66385 66380 66474 66486
subst 66383 66381 66380 66487 66484
+ 12314 2003
+ 64 66489
+ 41323 66490
+ 1303 41485
+ 2511 66492
+ 41333 66493
= 66494 1
+ 41323 66489
+ 64 66496
+ 41333 66492
+ 2511 66498
= 66499 61646
= 66498 1
+ 41323 2003
+ 12314 66502
+ 41333 41485
+ 1303 66504
= 66505 48646
spec 41472 2003 41473
refl 66503
law 66508
subst 66506 66502 66378 66507 66509
+ 41333 48646
+ 1303 41470
= 66511 66512
+ 42288 8
+ 42288 1
+ 5 66515
= 66514 66516
all 66517
spec 34 41323 4245
spec 66518 12314 66519
spec 66513 2003 66520
subst 66501 66503 66379 66510 66521
refl 66497
law 66523
subst 66500 66496 66379 66522 66524
+ 41333 61646
+ 2511 41470
= 66526 66527
spec 66518 64 66519
spec 66528 66489 66529
subst 66495 66497 66380 66525 66530
* 623 1
+ 2003 66532
+ 41323 66533
+ 41333 66371
= 66535 41470
= 66371 1
+ 64 12314
+ 2003 66538
+ 2511 1303
+ 41485 66540
= 66541 1
+ 2003 12314
+ 64 66543
+ 41485 1303
+ 2511 66545
= 66546 61646
spec 48582 12314 48583
refl 66544
law 66549
subst 66547 66543 66489 66548 66550
+ 41485 61646
= 66552 66410
spec 63773 64 63774
spec 66553 12314 66554
subst 66542 66544 66490 66551 66555
= 66371 48580
= 66370 1
* 14705 1
* 66386 5
= 66560 1
+ 59 1304
+ 69 3517
= 66563 1
+ 64 1304
+ 2511 3517
= 66566 61646
refl 66565
law 66568
subst 66567 1304 12314 48657 66569
= 66563 48689
refl 66562
law 66572
subst 66571 59 64 47091 66573
subst 66564 66565 66538 66570 66574
spec 66465 1 66471
subst 66561 66562 66538 66575 66576
= 66370 64
refl 66532
law 66579
subst 66578 623 14705 14710 66580
subst 66558 66559 66538 66577 66581
refl 66533
law 66583
subst 66557 66532 66538 66582 66584
subst 66537 66539 66490 66556 66585
refl 66534
law 66587
subst 66536 66533 66490 66586 66588
+ 1 66371
= 66372 66590
+ 2164 66533
refl 66592
law 66593
subst 66591 2164 41323 41356 66594
subst 66377 66534 66491 66589 66595
subst 66377 66491 66380 66531 66596
subst 66377 66380 66381 66488 66597
subst 66374 118 17 66376 66598
subst 66367 623 132 66369 66599
mp 66363 66364 66600
intro 66601
mp 66360 4245 66602
intro 66603
gen 66604
mp 121 4245 66605
intro 66606
dne 66607
mp 66355 4245 66608
intro 66609
gen 66610
mp 136 4245 66611
intro 66612
dne 66613
intro 66614
intro 66615
gen 66616
gen 66617
gen 66618
gen 66619
mp 163 66350 66620
intro 66621
+ 12997 1
= 66623 138
imp 66624 89
all 66625
imp 66626 89
+ 13089 1
= 66628 12997
imp 66629 89
all 66630
imp 66631 89
+ 12997 8
= 66633 138
spec 66630 8 4245
+ 13089 18
= 66636 8953
= 66636 50383
= 66636 1
+ 5 2631
+ 1 66640
+ 623 118
+ 13008 9197
= 1 66643
= 66643 1
+ 14705 8953
+ 66386 16899
= 66647 1
+ 1 2631
+ 5 66649
spec 32 2631 61296
+ 283 8953
+ 5 66652
+ 260 16899
+ 17 66654
= 66655 25
= 66654 1
+ 1 12997
+ 5 13089
= 66659 8
spec 14708 117 14709
refl 66658
law 66662
subst 66660 12997 2631 66661 66663
spec 41981 1 41982
spec 42471 117 66665
subst 66657 66658 66649 66664 66666
refl 66653
law 66668
subst 66656 66652 66649 66667 66669
+ 66386 1
+ 17 2951
= 66671 66672
spec 60984 283 60985
spec 66673 8953 66674
subst 66648 66653 66650 66670 66675
subst 66648 66650 66641 66651 66676
+ 14705 118
+ 66386 9197
= 66679 66671
refl 66678
law 66681
subst 66680 118 8953 18047 66682
+ 1 9197
= 66643 66684
refl 66642
law 66686
subst 66685 623 14705 14710 66687
subst 66645 66678 66646 66683 66688
subst 66645 66646 66641 66677 66689
subst 66644 66642 66641 66690 66687
+ 2631 13
+ 21355 50228
= 66693 1
+ 1 14705
+ 117 66695
+ 5 66386
+ 132 66697
= 66698 1
+ 117 14705
+ 1 66700
+ 132 66386
+ 5 66702
= 66703 8
+ 132 25
= 66705 66303
spec 61426 5 61427
spec 66706 283 66707
refl 66701
law 66709
subst 66704 66700 66640 66708 66710
spec 47796 14705 61434
subst 66699 66701 66641 66711 66712
+ 283 13
+ 117 66714
+ 260 50228
+ 132 66716
= 66717 133
= 66716 1
+ 1 623
+ 5 13008
= 66721 8
refl 66720
law 66723
subst 66722 623 14705 14710 66724
spec 42471 5 66665
subst 66719 66720 66695 66725 66726
refl 66715
law 66728
subst 66718 66714 66695 66727 66729
+ 21355 1
+ 132 2951
= 66731 66732
= 15429 61423
all 66734
spec 23 117 4245
spec 66735 283 66736
spec 66733 13 66737
subst 66694 66715 66696 66730 66738
subst 66694 66696 66641 66713 66739
+ 2631 8
+ 21355 18
= 66742 66731
refl 66741
law 66744
subst 66743 8 13 50959 66745
+ 1 18
= 66636 66747
refl 66633
law 66749
subst 66748 12997 2631 66661 66750
subst 66639 66741 66692 66746 66751
subst 66639 66692 66641 66740 66752
subst 66639 66641 66642 66691 66753
subst 66638 118 17 66376 66754
subst 66637 623 132 66369 66755
mp 66634 66635 66756
intro 66757
mp 66632 4245 66758
intro 66759
gen 66760
mp 121 4245 66761
intro 66762
dne 66763
mp 66627 4245 66764
intro 66765
gen 66766
mp 136 4245 66767
intro 66768
dne 66769
intro 66770
intro 66771
gen 66772
gen 66773
gen 66774
gen 66775
mp 150 66622 66776
intro 66777
= 9199 17
spec 36496 8 4245
+ 283 18
= 66781 1
= 66781 13
= 1 50374
subst 66784 9197 117 4245 58786
subst 2890 117 9197 66785 18126
+ 1 16899
+ 50374 5
= 1 66788
= 66788 1
+ 16957 5
= 66791 1
+ 5 4866
spec 32 132 61296
+ 17 623
= 66795 25
spec 12650 1 12651
refl 47795
law 66798
subst 66796 133 4866 66797 66799
+ 17 5600
= 50273 66801
spec 60984 132 60985
spec 66802 1 66803
subst 66792 47795 66793 66800 66804
subst 66792 66793 66787 66794 66805
= 66788 13
spec 12650 5 12651
refl 9198
law 66809
subst 66807 9197 16899 66808 66810
subst 66790 66324 66787 66806 66811
subst 66789 9198 66787 66812 66810
+ 132 13
+ 283 50228
= 66815 1
+ 5 50374
= 66817 8
refl 66684
law 66819
subst 66818 9197 16899 66808 66820
spec 42472 1 42473
spec 61425 5 66822
subst 66816 66684 66787 66821 66823
= 66781 5600
refl 9199
law 66826
subst 66825 8 13 50959 66827
subst 66782 66814 66787 66824 66828
subst 66782 66787 9198 66813 66829
subst 66783 9197 117 66786 66830
subst 66782 118 17 66376 66831
mp 66779 66780 66832
intro 66833
mp 36498 4245 66834
intro 66835
gen 66836
mp 121 4245 66837
intro 66838
dne 66839
mp 3027 4245 66840
intro 66841
gen 66842
mp 121 4245 66843
intro 66844
dne 66845
intro 66846
intro 66847
gen 66848
gen 66849
gen 66850
mp 131 66778 66851
intro 66852
= 50591 1
spec 111 0 4245
= 26338 1
subst 66856 5 1 4245 50594
mp 66854 66855 66857
intro 66858
intro 66859
gen 66860
gen 66861
mp 116 66853 66862
intro 66863
= 2018 198
spec 105 51 4245
= 1 6
subst 66867 198 238 53501 66132
subst 53489 238 198 66868 53487
mp 66865 66866 66869
intro 66870
gen 66871
mp 108 66864 66872
intro 66873
spec 100 1 4245
mp 3 66875 39302
intro 66876
gen 66877
mp 103 66874 66878
intro 66879
= 39414 1
spec 95 0 4245
mp 66881 66882 39416
intro 66883
gen 66884
mp 98 66880 66885
intro 66886
= 9104 0
spec 90 0 4245
mp 66888 66889 39419
intro 66890
gen 66891
mp 93 66887 66892
intro 66893
* 69 198
* 5 198
* 17 66896
= 66895 66897
imp 84 66898
all 66899
* 59 0
* 5 9104
= 66901 66902
ind 84
* 69 0
= 66905 1
= 38522 70
= 1 38530
refl 9104
law 66909
subst 66908 9104 0 39419 66910
refl 38530
law 66912
subst 66907 0 9104 66911 66913
= 1 38522
mul0 5
law 66916
subst 66915 38530 0 66917 66913
subst 24915 38530 66902 66914 66918
mul0 59
law 66920
subst 66906 0 66902 66919 66921
mp 66903 66904 66922
* 500 6
= 66924 1
+ 82 69
+ 46679 500
= 66927 1
+ 83 69
+ 64005 500
= 66930 1
+ 59 5
* 17 66932
+ 69 17
* 117 66934
= 66935 391
* 17 6
= 1 66937
mulS 5 1
law 66939
refl 66896
law 66941
subst 66938 66896 66932 66940 66942
refl 66933
law 66944
subst 66936 66932 66896 66943 66945
= 1 66935
* 117 1084
+ 64005 391
= 66948 66949
spec 46968 59 46969
spec 66950 5 66951
subst 66947 66933 66929 66952 66945
subst 66931 66933 66897 66946 66953
= 66927 63164
refl 66926
law 66956
subst 66955 82 83 4245 66957
subst 66928 66929 66897 66954 66958
mulS 69 1
law 66960
subst 66925 66926 66897 66959 66961
intro 66962
gen 66963
mp 66900 66923 66964
gen 66965
gen 66966
mp 87 66894 66967
intro 66968
* 1805 5
= 66970 1
* 1 18
* 5 1805
= 66973 1
+ 32965 64
+ 2003 2511
= 66976 1
+ 70 64
+ 153 2511
= 66979 48888
spec 66 1 4245
spec 65 5 66981
refl 66978
law 66983
subst 66980 64 59 66982 66984
+ 1 2511
= 66976 66986
spec 65 17 66981
refl 66975
law 66989
subst 66987 32965 70 66988 66990
subst 66977 66978 77 66985 66991
* 5 118
+ 2003 59
= 66993 66994
spec 73 17 61118
spec 66995 5 66996
subst 66974 66975 77 66992 66997
* 1805 1
* 1 1805
= 66999 67000
spec 66 18 4245
spec 67001 1 67002
subst 66971 66972 77 66998 67003
gen 67004
gen 67005
gen 67006
mp 81 66969 67007
intro 67008
* 17 66154
* 17 198
+ 69 67011
= 67010 67012
imp 72 67013
all 67014
* 5 39414
+ 59 38530
= 67016 67017
ind 72
* 17 50591
= 67020 1
= 69 1
+ 59 0
+ 69 0
= 67024 1084
refl 67023
law 67026
subst 67025 0 38530 66918 67027
= 1 67024
add0 59
law 67030
subst 67029 67023 59 67031 67027
subst 67022 67023 67017 67028 67032
= 67020 70
refl 67016
law 67035
subst 67034 39414 1 39416 67036
subst 67021 59 67017 67033 67037
mp 67018 67019 67038
* 117 66168
= 67040 1
* 17 9
* 117 51341
= 67043 1
+ 68 17
* 117 18
+ 67046 117
= 67047 1
+ 71 17
+ 500 153
+ 67050 117
= 67051 1
+ 70 17
+ 69 67053
+ 153 117
+ 500 67055
= 67056 1875
* 117 6
= 1 67058
mulS 17 1
law 67060
refl 67011
law 67062
subst 67059 67011 67053 67061 67063
refl 67054
law 67065
subst 67057 67053 67011 67064 67066
+ 67050 1
+ 500 48888
= 67068 67069
+ 49177 1
+ 1906 8
= 67071 67072
all 67073
spec 23 69 4245
spec 67074 70 67075
spec 67070 17 67076
subst 67052 67054 67012 67067 67077
= 67047 8953
refl 67045
law 67080
subst 67079 68 71 4245 67081
subst 67048 67049 67012 67078 67082
mulS 17 8
law 67084
subst 67044 67045 67012 67083 67085
= 67040 391
addS 5 1
law 67088
refl 67010
law 67090
subst 67087 66154 9 67089 67091
subst 67041 67042 67012 67086 67092
intro 67093
gen 67094
mp 67015 67039 67095
gen 67096
gen 67097
mp 75 67009 67098
intro 67099
= 66896 64855
imp 65 67101
all 67102
= 9104 48
ind 65
= 38530 1
= 1 3469
refl 48
law 67108
subst 67107 48 0 26342 67109
subst 67106 0 48 67110 39419
mp 67104 67105 67111
= 66937 1
= 66934 1
+ 64 5
* 6 17
= 1 67116
spec 62 1 4245
spec 61 5 67118
refl 64855
law 67120
subst 67117 64855 67115 67119 67121
= 66934 42
refl 66932
law 67124
subst 67123 59 64 4245 67125
subst 67114 67115 64855 67122 67126
subst 67113 66932 64855 67127 66940
intro 67128
gen 67129
mp 67103 67112 67130
gen 67131
mp 67 67100 67132
intro 67133
* 6 198
+ 66896 198
= 67135 67136
imp 61 67137
all 67138
+ 9104 0
= 64966 67140
ind 61
= 64970 1
+ 38530 0
= 1 67144
add0 9104
law 67146
refl 67140
law 67148
subst 67145 67140 9104 67147 67149
subst 24915 9104 67140 67150 66911
subst 67143 0 67140 67151 64974
mp 67141 67142 67152
* 173 6
= 67154 1
+ 49406 173
= 67156 1
+ 60 6
+ 69 5
+ 67159 173
= 67160 1
+ 60 5
s 67162
+ 67159 17
s 67164
= 67165 1
+ 66932 1
s 67167
+ 66934 5
s 67169
= 67170 1
+ 66932 198
+ 66934 6
= 67173 66156
refl 67172
law 67175
subst 67174 66932 66896 66943 67176
= 1 67173
addS 66932 1
law 67179
subst 67178 67172 67168 67180 67176
subst 67171 67172 67136 67177 67181
= 67165 198
+ 67159 1
+ 1084 5
= 67184 67185
+ 594 1
+ 1875 5
= 67187 67188
all 67189
spec 29 59 4245
spec 67190 1 67191
spec 67186 5 67192
refl 67163
law 67194
subst 67183 67162 67167 67193 67195
subst 67166 67168 67136 67182 67196
addS 60 5
law 67198
subst 67161 67163 67136 67197 67199
= 67156 66160
subst 67201 58 60 4245 65096
subst 67157 67158 67136 67200 67202
mulS 6 1
law 67204
subst 67155 65094 67136 67203 67205
intro 67206
gen 67207
mp 67139 67153 67208
gen 67209
mp 63 67134 67210
intro 67211
* 51 198
= 67213 198
imp 56 67214
all 67215
* 51 0
= 67217 0
ind 56
mul0 51
law 67220
mp 67218 67219 67221
* 51 6
= 67223 1
+ 55 51
+ 239 51
= 67226 1
+ 55 0
s 67228
+ 239 0
s 67230
= 67231 1
s 55
= 240 198
refl 67233
law 67235
subst 67234 55 1 4245 67236
= 67231 198
add0 55
law 67239
refl 67229
law 67241
subst 67238 67228 55 67240 67242
subst 67232 67233 198 67237 67243
addS 55 0
law 67245
subst 67227 67229 198 67244 67246
mulS 51 1
law 67248
subst 67224 67225 198 67247 67249
intro 67250
gen 67251
mp 67216 67222 67252
mp 57 67212 67253
intro 67254
= 39403 1
+ 9104 1
+ 38530 5
= 67258 1
= 67258 13
refl 67257
law 67261
subst 67260 9104 0 39419 67262
subst 67259 2 1 39302 67263
mulS 1 0
law 67265
subst 67256 67257 1 67264 67266
gen 67267
mp 54 67255 67268
intro 67269
* 0 198
= 67271 0
imp 49 67272
all 67273
= 46557 0
ind 49
mp 67275 67276 46572
* 0 6
= 67278 1
+ 48 0
+ 3469 0
= 67281 1
add0 48
law 67283
subst 67282 48 0 4245 67284
mulS 0 1
law 67286
subst 67279 67280 0 67285 67287
intro 67288
gen 67289
mp 67274 67277 67290
mp 50 67270 67291
intro 67292
= 118 25
imp 67294 26227
= 133 8
imp 67296 9641
all 67297
spec 40 17 4245
spec 67298 5 67299
spec 67295 1 67300
= 1832 1
spec 14 5 53486
subst 67302 13 8 67303 4245
subst 50468 42 8 67304 49830
mp 36 67301 67305
intro 67306
gen 67307
gen 67308
gen 67309
mp 47 67293 67310
intro 67311
+ 17 198
= 67313 66154
imp 67314 37
imp 38 67315
all 67316
= 50591 39414
imp 67318 109
ind 38
subst 66856 39414 1 39416 4245
subst 1516 50591 1 67321 50597
intro 67322
mp 67319 67320 67323
= 55545 9
inj 25 8
law 67326
+ 117 6
= 67328 1
subst 67329 66154 9 67089 4245
= 1 67328
addS 17 1
law 67332
refl 67313
law 67334
subst 67331 67313 55545 67333 67335
subst 66202 67313 9 67330 67336
mp 67325 67327 67337
mp 36 4245 67338
intro 67339
intro 67340
gen 67341
mp 67317 67324 67342
gen 67343
gen 67344
mp 41 67312 67345
intro 67346
+ 117 18
= 67348 1
+ 1805 5
= 67350 1
+ 50228 1
= 1822 61672
spec 60984 17 60985
spec 67353 1 67354
= 67350 13
refl 19
law 67357
subst 67356 18 50228 50238 67358
subst 67351 67352 31 67355 67359
= 1 67350
+ 1805 1
= 67362 61671
spec 9201 5 9202
spec 67363 1 67364
subst 67361 19 20 67365 67358
subst 67349 19 31 67360 67366
gen 67367
gen 67368
gen 67369
mp 35 67347 67370
intro 67371
+ 17 13
+ 140 17
= 1 67374
spec 9201 1 9202
spec 60983 5 67376
refl 26
law 67378
subst 67375 26 67373 67377 67379
= 67348 118
refl 20
law 67382
subst 67381 8 13 50959 67383
subst 67349 67373 26 67380 67384
subst 67351 20 26 67385 67365
gen 67386
gen 67387
gen 67388
mp 30 67372 67389
intro 67390
+ 18 198
+ 17 66154
= 67392 67393
imp 21 67394
all 67395
+ 8 0
+ 5 39414
= 67397 67398
ind 21
+ 18 0
= 67401 1
= 18 25
= 1 50591
refl 39414
law 67405
subst 67404 39414 1 39416 67406
subst 67403 1 39414 67407 50599
add0 8
law 67409
subst 67402 8 67398 67408 67410
mp 67399 67400 67411
+ 1805 6
= 67413 1
s 19
s 67350
= 67416 1
s 20
s 67348
= 67419 1
+ 17 9
+ 117 51341
= 67422 118
= 1 66168
subst 67424 66154 9 67089 66180
refl 67421
law 67426
subst 67423 9 66154 67425 67427
= 1 67422
addS 17 8
law 67430
subst 67429 67421 67418 67431 67427
subst 67420 67421 67393 67428 67432
= 67416 198
refl 67415
law 67435
subst 67434 19 20 4245 67436
subst 67417 67418 67393 67433 67437
addS 18 1
law 67439
subst 67414 67415 67393 67438 67440
intro 67441
gen 67442
mp 67396 67412 67443
gen 67444
gen 67445
mp 24 67391 67446
intro 67447
= 66154 63344
imp 14 67449
all 67450
= 39414 2
ind 14
= 1 32039
refl 2
law 67455
subst 67454 2 1 39302 67456
subst 66854 1 2 67457 39416
mp 67452 67453 67458
= 51341 1
s 13
= 1 63347
spec 11 1 4245
spec 10 5 67463
subst 67462 63344 67461 67464 63376
= 51341 198
refl 9
law 67467
subst 67466 8 13 4245 67468
subst 67460 67461 63344 67465 67469
subst 66169 9 63344 67470 67089
intro 67471
gen 67472
mp 67451 67459 67473
gen 67474
mp 16 67448 67475
intro 67476
+ 6 198
s 66154
= 67478 67479
imp 10 67480
all 67481
+ 198 0
= 67483 53490
ind 10
+ 6 0
= 67486 1
subst 66110 1 39414 67407 66132
add0 198
law 67489
subst 67487 198 53490 67488 67490
mp 67484 67485 67491
+ 173 6
= 67493 1
s 7
s 63350
= 67496 1
s 9
s 51341
= 67499 198
refl 67498
law 67501
subst 67500 9 66154 67425 67502
= 67496 198
refl 67495
law 67505
subst 67504 7 9 4245 67506
subst 67497 67498 67479 67503 67507
addS 6 1
law 67509
subst 67494 67495 67479 67508 67510
intro 67511
gen 67512
mp 67482 67492 67513
gen 67514
mp 12 67477 67515
intro 67516
+ 0 198
= 67518 198
imp 3 67519
all 67520
= 65892 0
ind 3
mp 67522 67523 65894
+ 0 6
= 67525 1
s 2
s 32039
= 67528 198
refl 67527
law 67530
subst 67529 2 1 4245 67531
addS 0 1
law 67533
subst 67526 67527 198 67532 67534
intro 67535
gen 67536
mp 67521 67524 67537
mp 4 67517 67538"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n3) → False)) → False) → (((∀ n11 : Nat, (((n3 + n11) = n2) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + (n9 * n11)) = (n5 + (n9 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n4 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n11)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n12))) → False)) → False) → False)) → False) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((n4 + n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n11)) = (0 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n12))) → False)) → False) → False)) → False))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n3)) → ((∃ n11 : Nat, ((n3 + n11) = n2)) → ((∃ n11 : Nat, (∃ n12 : Nat, ((n7 + (n9 * n11)) = (n5 + (n9 * n12))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))))))) → (((∃ n11 : Nat, (∃ n12 : Nat, ((n4 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n11)) = (n3 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n12))))) → False) → (∃ n11 : Nat, (∃ n12 : Nat, (((n4 + n3) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n11)) = (0 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2) * n12)))))))))))))))))))))))))) :=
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
