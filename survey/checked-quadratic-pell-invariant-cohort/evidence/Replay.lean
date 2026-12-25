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
* 3 3
* 5 207
+ 208 1
= 204 209
imp 194 210
all 211
all 212
all 213
imp 206 214
all 215
all 216
imp 217 9
imp 203 218
imp 219 9"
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
s 51
+ 216 1
* 51 112
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 127 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
+ 51 1
* 51 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 0
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
+ 249 1
= 250 0
imp 251 89
all 252
imp 253 89
v n6
* 249 255
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n7
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 249 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
v n5
* 1 273
+ 279 5
= 278 280
imp 281 89
all 282
imp 283 89
imp 284 89
imp 277 285
imp 286 89
v n9
* 17 288
v n8
* 290 5
+ 289 291
s 292
+ 293 1
s 249
* 295 255
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 292
= 262 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
* 5 288
+ 17 311
s 312
+ 313 1
* 295 127
s 315
= 314 316
imp 317 89
all 318
imp 319 89
* 1 316
+ 321 312
= 278 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 320 327
imp 328 89
imp 329 89
imp 310 330
imp 331 89
imp 287 332
imp 271 333
imp 254 334
all 335
all 336
all 337
imp 248 89
imp 232 339
imp 340 89
imp 341 89
imp 338 342
imp 343 89
imp 344 89
imp 248 345
imp 346 89
imp 347 89
imp 232 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
all 363
= 233 6
imp 365 89
all 366
imp 367 89
all 368
= 233 17
imp 370 89
all 371
imp 372 89
= 233 5
imp 374 89
all 375
imp 376 89
= 233 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 112 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 173 108
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 112
imp 409 89
all 410
imp 411 89
= 59 17
imp 413 89
all 414
imp 415 89
imp 412 416
imp 377 417
all 418
imp 121 89
imp 419 420
imp 421 89
imp 422 89
imp 377 423
imp 424 89
imp 425 89
all 426
imp 427 89
all 428
all 429
= 7 249
imp 431 89
all 432
imp 433 89
* 249 1
+ 435 5
= 436 17
imp 437 89
all 438
imp 439 89
imp 440 89
imp 434 441
imp 442 89
imp 443 89
all 444
imp 445 89
all 446
all 447
* 168 112
s 449
= 7 450
imp 451 89
all 452
imp 453 89
* 450 1
+ 455 5
= 456 127
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
* 1 450
+ 464 5
= 127 465
imp 466 89
all 467
imp 468 89
imp 469 89
imp 454 470
imp 471 89
imp 463 472
all 473
all 474
all 475
all 476
imp 472 89
all 478
imp 479 89
all 480
all 481
all 482
imp 377 197
all 484
* 5 5
* 5 486
s 487
= 58 488
imp 489 89
all 490
imp 491 89
imp 377 492
all 493
* 112 17
* 495 59
* 148 70
= 496 497
all 498
all 499
all 500
all 501
= 233 127
imp 503 89
all 504
imp 505 89
= 8 127
imp 507 89
all 508
imp 509 89
= 59 278
imp 511 89
all 512
imp 513 89
imp 510 514
imp 377 515
all 516
= 25 112
imp 518 89
all 519
imp 520 89
= 7 17
imp 522 89
all 523
imp 524 89
* 168 278
s 526
* 527 5
* 249 278
s 529
* 530 1
s 531
= 528 532
imp 533 89
all 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 525 539
imp 521 540
imp 517 541
imp 506 542
all 543
all 544
all 545
all 546
s 70
* 5 548
+ 549 1
* 17 550
s 551
s 69
* 553 548
= 552 554
all 555
all 556
all 557
= 59 112
imp 559 89
all 560
imp 561 89
imp 204 562
imp 377 563
all 564
= 7 112
imp 566 89
all 567
imp 568 89
* 6 127
s 570
* 571 1
* 273 17
s 573
= 572 574
imp 575 89
all 576
imp 577 89
imp 569 578
all 579
imp 580 89
all 581
imp 582 89
imp 565 583
imp 373 584
all 585
all 586
s 435
+ 495 5
* 588 589
+ 17 590
* 1 589
+ 592 17
* 593 249
+ 594 5
= 591 595
all 596
all 597
all 598
all 599
= 169 273
imp 601 89
all 602
imp 603 89
+ 279 17
= 278 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
* 273 1
= 613 5
imp 614 89
all 615
imp 616 89
+ 278 5
= 618 605
imp 619 89
all 620
imp 621 89
imp 622 89
imp 604 623
imp 624 89
imp 617 625
imp 612 626
all 627
all 628
all 629
all 630
all 631
= 233 112
imp 633 89
all 634
imp 635 89
= 59 127
imp 637 89
all 638
imp 639 89
imp 412 640
imp 377 641
all 642
= 5 605
imp 644 89
all 645
imp 646 89
imp 647 89
imp 604 648
imp 649 89
= 169 278
imp 651 89
all 652
imp 653 89
* 168 255
s 655
= 7 656
imp 657 89
all 658
imp 659 89
* 1 656
+ 661 5
= 262 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 660 667
imp 668 89
= 112 662
imp 670 89
all 671
imp 672 89
imp 673 89
imp 660 674
imp 675 89
imp 669 676
imp 654 677
all 678
all 679
imp 680 89
imp 650 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 412 686
imp 643 687
imp 636 688
all 689
all 690
all 691
all 692
imp 472 510
all 694
all 695
all 696
all 697
imp 200 525
all 699
all 700
s 127
+ 702 1
s 278
= 703 704
imp 705 89
all 706
imp 707 89
* 702 5
+ 709 112
= 710 278
* 702 1
+ 712 17
= 713 278
imp 714 204
imp 711 715
imp 708 716
all 717
all 718
all 719
all 720
all 721
all 722
= 169 249
imp 724 89
all 725
imp 726 89
+ 435 17
= 728 127
imp 729 89
all 730
imp 731 89
imp 732 89
imp 727 733
imp 734 89
= 436 127
imp 736 89
all 737
imp 738 89
imp 739 89
imp 434 740
imp 741 89
imp 742 104
imp 735 743
all 744
all 745
all 746
all 747
imp 472 463
all 749
all 750
all 751
all 752
imp 287 104
imp 612 754
all 755
all 756
all 757
all 758
all 759
= 128 5
imp 761 89
all 762
imp 763 89
* 168 127
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 112 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 669 779
imp 654 780
all 781
all 782
imp 783 89
all 784
imp 785 89
imp 764 786
imp 419 787
imp 377 788
all 789
all 790
all 791
all 792
s 709
= 250 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 112
= 17 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
= 169 255
imp 808 89
all 809
imp 810 89
* 168 262
s 812
= 7 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 5
= 290 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 826 472
imp 811 827
all 828
all 829
imp 830 89
imp 807 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
all 839
all 840
all 841
all 842
* 168 290
s 844
= 7 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 5
= 288 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
imp 858 669
imp 654 859
all 860
all 861
= 169 112
imp 863 89
all 864
imp 865 89
= 278 772
imp 867 89
all 868
imp 869 89
imp 870 89
imp 770 871
imp 872 89
imp 873 669
imp 866 874
imp 862 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
v n10
= 250 884
imp 885 89
all 886
imp 887 89
v n12
* 17 889
v n11
* 891 5
+ 890 892
s 893
+ 894 1
= 895 297
imp 896 89
all 897
imp 898 89
+ 302 893
= 262 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 899 905
imp 906 89
* 5 889
+ 17 908
s 909
+ 910 1
= 911 316
imp 912 89
all 913
imp 914 89
+ 321 909
= 278 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 907 924
imp 925 89
imp 287 926
imp 271 927
imp 888 928
all 929
all 930
all 931
s 255
+ 933 1
s 262
* 935 112
s 936
= 934 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 255
= 127 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
+ 704 1
* 935 5
s 952
= 951 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 278
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 950 967
imp 968 89
imp 969 89
imp 932 970
imp 971 89
imp 972 89
imp 248 973
imp 974 89
imp 975 89
imp 232 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
s 884
= 250 991
imp 992 89
all 993
imp 994 89
imp 995 928
all 996
all 997
all 998
* 255 288
* 290 278
+ 1000 1001
s 1002
+ 1003 1
s 935
* 1005 112
s 1006
= 1004 1007
imp 1008 89
all 1009
imp 1010 89
* 1 1007
+ 1012 1002
= 127 1013
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 1011 1018
imp 1019 89
* 278 288
+ 255 1021
s 1022
+ 1023 1
* 1005 5
s 1025
= 1024 1026
imp 1027 89
all 1028
imp 1029 89
* 1 1026
+ 1031 1022
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1030 1037
imp 1038 89
imp 1039 89
imp 1020 1040
imp 1041 89
imp 1042 89
imp 999 1043
imp 1044 89
imp 1045 89
imp 248 1046
imp 1047 89
imp 1048 89
imp 232 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 990 1063
all 1064
all 1065
all 1066
all 1067
all 1068
imp 990 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
all 1075
all 1076
all 1077
* 17 891
* 884 5
+ 1079 1080
s 1081
+ 1082 1
= 1083 297
imp 1084 89
all 1085
imp 1086 89
+ 302 1081
= 262 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
* 5 891
+ 17 1096
s 1097
+ 1098 1
= 1099 316
imp 1100 89
all 1101
imp 1102 89
+ 321 1097
= 278 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1103 1109
imp 1110 89
imp 1111 89
imp 1095 1112
imp 1113 89
imp 287 1114
imp 271 1115
imp 254 1116
all 1117
all 1118
all 1119
= 934 219
imp 1121 89
all 1122
imp 1123 89
+ 224 255
= 127 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
= 951 235
imp 1133 89
all 1134
imp 1135 89
+ 240 278
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 89
imp 1132 1145
imp 1146 89
imp 1147 89
imp 1120 1148
imp 1149 89
imp 1150 89
imp 248 1151
imp 1152 89
imp 1153 89
imp 232 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
= 5 51
imp 1169 192
imp 1170 89
imp 1168 1171
all 1172
all 1173
all 1174
all 1175
= 934 1007
imp 1177 89
all 1178
imp 1179 89
+ 1012 255
= 127 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
= 951 1026
imp 1189 89
all 1190
imp 1191 89
+ 1031 278
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 1200 89
imp 1188 1201
imp 1202 89
imp 1203 89
imp 999 1204
imp 1205 89
imp 1206 89
imp 248 1207
imp 1208 89
imp 1209 89
imp 232 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
= 250 889
imp 1225 89
all 1226
imp 1227 89
v n14
* 17 1229
v n13
* 1231 5
+ 1230 1232
s 1233
+ 1234 1
= 1235 297
imp 1236 89
all 1237
imp 1238 89
+ 302 1233
= 262 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
* 5 1229
+ 17 1248
s 1249
+ 1250 1
= 1251 316
imp 1252 89
all 1253
imp 1254 89
+ 321 1249
= 278 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 1247 1264
imp 1265 89
imp 287 1266
imp 271 1267
imp 1228 1268
all 1269
all 1270
all 1271
s 288
* 1273 112
s 1274
= 934 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 255
= 127 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
* 1273 5
s 1289
= 951 1290
imp 1291 89
all 1292
imp 1293 89
* 1 1290
+ 1295 278
= 17 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1294 1301
imp 1302 89
imp 1303 89
imp 1288 1304
imp 1305 89
imp 1306 89
imp 1272 1307
imp 1308 89
imp 1309 89
imp 248 1310
imp 1311 89
imp 1312 89
imp 232 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
* 5 255
* 278 1
+ 1328 1329
= 112 1330
* 1 255
+ 5 1332
= 17 1333
imp 1334 89
imp 1331 1335
imp 1336 89
imp 1337 89
imp 1327 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1224 1346
all 1347
all 1348
all 1349
all 1350
all 1351
* 112 112
+ 17 51
= 1353 1354
* 1 1
* 17 1356
+ 1357 51
= 486 1358
* 5 112
+ 1360 70
* 1361 1361
* 1 112
+ 5 1363
* 1364 1364
* 17 1365
+ 1366 51
= 1362 1367
imp 1359 1368
imp 1355 1369
all 1370
all 1371
all 1372
all 1373
+ 1 51
= 486 1375
* 112 1356
+ 1377 51
= 486 1378
imp 990 1379
all 1380
all 1381
all 1382
imp 1376 1383
all 1384
all 1385
hyp
mp 1078 1387 1387
mp 1386 1388 1387
intro 1389
intro 1390
imp 1224 1379
all 1392
all 1393
imp 1382 1394
all 1395
imp 1168 1359
all 1397
all 1398
ind 1382
* 112 486
+ 1401 51
= 1356 1402
= 1 17
imp 254 928
all 1405
all 1406
all 1407
+ 935 1
= 1409 219
imp 1410 89
all 1411
imp 1412 89
+ 224 262
= 127 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 1413 1419
imp 1420 89
imp 1421 1145
imp 1422 89
imp 1423 89
imp 1408 1424
imp 1425 89
imp 1426 89
imp 248 1427
imp 1428 89
imp 1429 89
imp 232 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 17 51
imp 1445 192
imp 1446 89
imp 1444 1447
* 17 1231
* 889 5
+ 1449 1450
s 1451
+ 1452 1
= 1453 297
imp 1454 89
all 1455
imp 1456 89
+ 302 1451
= 262 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1457 1463
imp 1464 89
* 5 1231
+ 17 1466
s 1467
+ 1468 1
= 1469 316
imp 1470 89
all 1471
imp 1472 89
+ 321 1467
= 278 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1473 1479
imp 1480 89
imp 1481 89
imp 1465 1482
imp 1483 89
imp 287 1484
imp 271 1485
imp 254 1486
all 1487
all 1488
all 1489
imp 1490 1148
imp 1491 89
imp 1492 89
imp 248 1493
imp 1494 89
imp 1495 89
imp 232 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 1171
all 1511
+ 1230 1080
s 1513
+ 1514 1
= 1515 297
imp 1516 89
all 1517
imp 1518 89
+ 302 1513
= 262 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 1519 1525
imp 1526 89
imp 1527 1264
imp 1528 89
imp 287 1529
imp 271 1530
imp 254 1531
all 1532
all 1533
all 1534
imp 1535 1148
imp 1536 89
imp 1537 89
imp 248 1538
imp 1539 89
imp 1540 89
imp 232 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 1171
all 1556
all 1557
spec 1175 112 1387
spec 1558 17 1559
spec 1512 5 1560
spec 1448 1 1561
mp 1168 1562 1387
mp 1169 1387 1387
intro 1564
intro 1565
mp 1170 1563 1566
intro 1567
dne 1568
refl 5
law 1570
subst 1404 5 51 1569 1571
* 51 51
= 1573 1378
= 1 5
mp 191 1387 1387
intro 1576
intro 1577
mp 1170 1563 1578
intro 1579
dne 1580
refl 1
law 1582
subst 1575 1 0 1581 1583
= 1573 1
* 0 0
* 17 1586
+ 1587 51
* 112 1586
+ 1589 51
= 1 1590
= 1590 1
+ 0 51
spec 3 51 1387
= 1590 1375
= 1589 1
* 17 0
mul0 17
law 1598
= 1589 386
mul0 0
law 1601
refl 1587
law 1603
subst 1600 1586 0 1602 1604
subst 1596 1597 0 1599 1605
refl 1588
law 1607
subst 1595 1587 0 1606 1608
subst 1592 1593 51 1594 1609
subst 1591 1588 51 1610 1608
spec 56 51 1387
subst 1585 51 1588 1611 1612
subst 1574 0 1 1584 1613
subst 1403 51 5 1572 1614
intro 1615
gen 1616
gen 1617
mp 1399 1400 1618
s 891
= 250 1620
imp 1621 89
all 1622
imp 1623 89
imp 1624 1486
all 1625
all 1626
all 1627
s 290
s 1629
* 1630 112
s 1631
= 1409 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 262
= 127 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
* 1630 5
s 1646
= 951 1647
imp 1648 89
all 1649
imp 1650 89
* 1 1647
+ 1652 278
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1651 1658
imp 1659 89
imp 1660 89
imp 1645 1661
imp 1662 89
imp 1663 89
imp 1628 1664
imp 1665 89
imp 1666 89
imp 248 1667
imp 1668 89
imp 1669 89
imp 232 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
= 250 1231
imp 1685 89
all 1686
imp 1687 89
v n15
* 17 1689
* 1229 5
+ 1690 1691
s 1692
+ 1693 1
= 1694 297
imp 1695 89
all 1696
imp 1697 89
+ 302 1692
= 262 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1698 1704
imp 1705 89
* 5 1689
+ 17 1707
s 1708
+ 1709 1
= 1710 316
imp 1711 89
all 1712
imp 1713 89
+ 321 1708
= 278 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
imp 1722 89
imp 1706 1723
imp 1724 89
imp 287 1725
imp 271 1726
imp 1688 1727
all 1728
all 1729
all 1730
* 991 112
s 1732
= 934 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 255
= 127 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
* 991 5
s 1747
= 951 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 278
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
imp 1761 89
imp 1746 1762
imp 1763 89
imp 1764 89
imp 1731 1765
imp 1766 89
imp 1767 89
imp 248 1768
imp 1769 89
imp 1770 89
imp 232 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
* 5 262
* 255 1
+ 1786 1787
= 127 1788
* 1 262
+ 5 1790
= 17 1791
imp 1792 89
imp 1789 1793
imp 1794 89
imp 1795 89
imp 1785 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1684 1804
s 889
= 250 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 1268
all 1811
all 1812
all 1813
s 1273
* 1815 112
s 1816
= 934 1817
imp 1818 89
all 1819
imp 1820 89
* 1 1817
+ 1822 255
= 127 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1821 1828
imp 1829 89
* 1815 5
s 1831
= 951 1832
imp 1833 89
all 1834
imp 1835 89
* 1 1832
+ 1837 278
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1836 1843
imp 1844 89
imp 1845 89
imp 1830 1846
imp 1847 89
imp 1848 89
imp 1814 1849
imp 1850 89
imp 1851 89
imp 248 1852
imp 1853 89
imp 1854 89
imp 232 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
= 250 1229
imp 1870 89
all 1871
imp 1872 89
v n16
* 17 1874
* 1689 5
+ 1875 1876
s 1877
+ 1878 1
= 1879 297
imp 1880 89
all 1881
imp 1882 89
+ 302 1877
= 262 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1883 1889
imp 1890 89
* 5 1874
+ 17 1892
s 1893
+ 1894 1
= 1895 316
imp 1896 89
all 1897
imp 1898 89
+ 321 1893
= 278 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1899 1905
imp 1906 89
imp 1907 89
imp 1891 1908
imp 1909 89
imp 287 1910
imp 271 1911
imp 1873 1912
all 1913
all 1914
all 1915
* 1620 112
s 1917
= 934 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 255
= 127 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
* 1620 5
s 1932
= 951 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 278
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1931 1947
imp 1948 89
imp 1949 89
imp 1916 1950
imp 1951 89
imp 1952 89
imp 248 1953
imp 1954 89
imp 1955 89
imp 232 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
* 5 290
* 262 1
+ 1971 1972
= 112 1973
* 1 290
+ 5 1975
= 17 1976
imp 1977 89
imp 1974 1978
imp 1979 89
imp 1980 89
imp 1970 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1869 1989
all 1990
imp 995 1727
all 1992
all 1993
all 1994
imp 1995 1204
imp 1996 89
imp 1997 89
imp 248 1998
imp 1999 89
imp 2000 89
imp 232 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
v n17
* 17 2016
* 1874 5
+ 2017 2018
s 2019
+ 2020 1
= 2021 297
imp 2022 89
all 2023
imp 2024 89
+ 302 2019
= 262 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
* 5 2016
+ 17 2034
s 2035
+ 2036 1
= 2037 316
imp 2038 89
all 2039
imp 2040 89
+ 321 2035
= 278 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2041 2047
imp 2048 89
imp 2049 89
imp 2033 2050
imp 2051 89
imp 287 2052
imp 271 2053
imp 1228 2054
all 2055
all 2056
all 2057
imp 2058 1307
imp 2059 89
imp 2060 89
imp 248 2061
imp 2062 89
imp 2063 89
imp 232 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
* 290 1
+ 311 2079
= 112 2080
* 1 288
+ 5 2082
= 17 2083
imp 2084 89
imp 2081 2085
imp 2086 89
imp 2087 89
imp 2078 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2015 2096
all 2097
all 2098
+ 1875 892
s 2100
+ 2101 1
= 2102 297
imp 2103 89
all 2104
imp 2105 89
+ 302 2100
= 262 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2106 2112
imp 2113 89
imp 2114 1908
imp 2115 89
imp 287 2116
imp 271 2117
imp 995 2118
all 2119
all 2120
all 2121
imp 2122 1204
imp 2123 89
imp 2124 89
imp 248 2125
imp 2126 89
imp 2127 89
imp 232 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
v n18
* 17 2143
+ 2144 1232
s 2145
+ 2146 1
= 2147 297
imp 2148 89
all 2149
imp 2150 89
+ 302 2145
= 262 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
* 5 2143
+ 17 2160
s 2161
+ 2162 1
= 2163 316
imp 2164 89
all 2165
imp 2166 89
+ 321 2161
= 278 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 2159 2176
imp 2177 89
imp 287 2178
imp 271 2179
imp 1228 2180
all 2181
all 2182
all 2183
imp 2184 1307
imp 2185 89
imp 2186 89
imp 248 2187
imp 2188 89
imp 2189 89
imp 232 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
* 5 884
+ 2205 1329
= 112 2206
* 1 884
+ 5 2208
= 17 2209
imp 2210 89
imp 2207 2211
imp 2212 89
imp 2213 89
imp 2204 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2142 2222
all 2223
all 2224
all 2225
spec 1351 127 1387
spec 2226 112 2227
spec 2099 17 2228
spec 1991 5 2229
spec 1805 1 2230
mp 1224 2231 1387
* 17 17
* 127 486
+ 2234 51
= 2233 2235
* 278 2233
+ 2237 51
= 1353 2238
* 255 1353
+ 2240 51
= 1356 2241
= 1 127
refl 112
law 2244
subst 2243 112 1330 1387 2245
* 17 262
* 255 5
+ 2247 2248
* 2249 2249
* 255 1356
+ 2251 51
= 2250 2252
= 1 112
refl 17
law 2255
subst 2254 17 1333 1387 2256
* 278 1356
+ 2258 51
= 486 2259
* 255 255
+ 278 51
= 2261 2262
* 262 262
+ 255 51
= 2264 2265
= 2233 2252
+ 2247 1787
* 2268 2268
+ 17 1790
* 2270 2270
* 255 2271
+ 2272 51
= 2269 2273
imp 2267 2274
imp 2266 2275
* 290 290
+ 262 51
= 2277 2278
* 262 1356
+ 2280 51
= 486 2281
* 1973 1973
* 1976 1976
* 262 2284
+ 2285 51
= 2283 2286
imp 2282 2287
imp 2279 2288
all 2289
* 288 288
= 2291 1354
+ 311 70
* 2293 2293
* 2083 2083
* 17 2295
+ 2296 51
= 2294 2297
imp 1359 2298
imp 2292 2299
all 2300
all 2301
spec 1373 255 1387
spec 2302 278 2303
spec 2290 5 2304
spec 2276 1 2305
mp 2263 2306 1387
= 1409 1733
imp 2308 89
all 2309
imp 2310 89
+ 1738 262
= 127 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2311 2317
imp 2318 89
imp 2319 1762
imp 2320 89
imp 2321 89
imp 1731 2322
imp 2323 89
imp 2324 89
imp 248 2325
imp 2326 89
imp 2327 89
imp 232 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 2267
imp 1970 2282
all 2344
spec 2345 5 1387
spec 2343 1 2346
mp 1327 2347 1387
mp 2260 2307 2348
subst 2253 1333 17 2257 2349
subst 2242 1330 112 2246 2350
intro 2351
mp 1334 1387 1387
intro 2353
intro 2354
mp 1336 1387 2355
intro 2356
dne 2357
mp 1334 2352 2358
intro 2359
mp 1331 1387 1387
intro 2361
intro 2362
mp 1336 1387 2363
intro 2364
dne 2365
mp 1331 2360 2366
intro 2367
mp 1337 1387 1387
intro 2369
intro 2370
mp 1339 1387 2371
intro 2372
dne 2373
mp 1337 2368 2374
intro 2375
mp 1327 1387 1387
intro 2377
intro 2378
mp 1339 1387 2379
intro 2380
dne 2381
mp 1327 2376 2382
intro 2383
mp 1340 2384 1387
mp 2239 1387 2385
intro 2386
gen 2387
mp 1342 1387 2388
intro 2389
dne 2390
mp 2236 1387 2391
intro 2392
gen 2393
mp 1345 2232 2394
intro 2395
dne 2396
intro 2397
gen 2398
gen 2399
intro 2400
gen 2401
mp 1396 1619 2402
intro 2403
gen 2404
gen 2405
mp 1386 1391 2406
intro 2407
* 17 127
+ 2409 148
* 2410 2410
= 2411 1
* 1353 486
* 495 5
* 2414 1
* 216 2415
+ 2413 2416
* 2233 1356
+ 2417 2418
* 127 127
* 2420 2233
* 127 112
* 2422 17
* 2423 5
* 216 2424
+ 2421 2425
+ 2426 2413
= 2427 1
* 17 486
+ 2429 2416
* 17 1353
* 2431 1356
+ 2430 2432
+ 2433 51
* 112 2233
+ 2435 2425
* 112 2420
* 2437 486
+ 2436 2438
+ 2439 51
= 2440 1
* 1 2431
* 1 2442
* 17 112
* 5 2444
* 1 2445
* 5 17
* 5 2447
+ 2446 2448
+ 2446 2449
+ 2443 2450
+ 51 2451
* 5 127
+ 17 2453
* 2454 2454
* 112 2455
+ 2456 51
= 1 2457
= 2457 1
+ 2451 51
* 5 2437
* 5 2461
* 112 127
* 17 2463
* 5 2464
* 17 2444
+ 2465 2466
+ 2465 2467
+ 2462 2468
+ 2469 51
= 2470 1
+ 51 2450
+ 2443 2472
+ 2462 233
+ 2462 1
+ 51 2475
= 2474 2476
* 278 278
* 127 2478
* 17 2479
* 17 2480
+ 2481 8
+ 2481 1
+ 5 2483
= 2482 2484
all 2485
spec 34 2443 1387
spec 2486 51 2487
spec 2477 2450 2488
+ 2450 51
+ 2443 2490
+ 2468 51
+ 2462 2492
= 2493 2475
= 2492 1
+ 51 2449
+ 2446 2496
+ 2465 233
+ 2465 1
+ 51 2499
= 2498 2500
* 127 278
* 112 2502
* 17 2503
+ 2504 8
+ 2504 1
+ 5 2506
= 2505 2507
all 2508
spec 34 2446 1387
spec 2509 51 2510
spec 2501 2449 2511
+ 2449 51
+ 2446 2513
+ 2467 51
+ 2465 2515
= 2516 2499
= 2515 1
+ 51 2448
+ 2446 2519
spec 2501 2448 2511
+ 2448 51
+ 2446 2522
+ 2466 51
+ 2465 2524
= 2525 2499
+ 2466 1
+ 1 2466
= 2527 2528
spec 15 2448 1387
spec 2529 51 2530
refl 2523
law 2532
subst 2526 2522 2519 2531 2533
+ 2467 1
+ 2465 2527
= 2535 2536
+ 2504 5
+ 2538 1
= 2539 2505
all 2540
spec 23 2446 1387
spec 2541 2448 2542
spec 2537 51 2543
subst 2518 2523 2520 2534 2544
subst 2518 2520 2496 2521 2545
refl 2514
law 2547
subst 2517 2513 2496 2546 2548
+ 2468 1
+ 2465 2535
= 2550 2551
spec 2541 2449 2542
spec 2552 51 2553
subst 2495 2514 2497 2549 2554
subst 2495 2497 2472 2512 2555
refl 2491
law 2557
subst 2494 2490 2472 2556 2558
+ 2469 1
+ 2462 2550
= 2560 2561
+ 2481 5
+ 2563 1
= 2564 2482
all 2565
spec 23 2443 1387
spec 2566 2450 2567
spec 2562 51 2568
subst 2471 2491 2473 2559 2569
subst 2471 2473 2452 2489 2570
= 2457 1375
= 2456 1
* 1 1353
* 1 2574
* 1 1360
+ 2576 486
+ 2576 2577
+ 2575 2578
* 17 2579
* 5 2420
* 5 2581
* 5 2409
+ 2583 2233
+ 2583 2584
+ 2582 2585
* 112 2586
= 2587 1
* 17 2575
* 17 2578
+ 2589 2590
* 112 2582
* 112 2585
+ 2592 2593
= 2594 1
+ 2443 2590
+ 2462 2593
= 2597 2475
= 2593 1
* 17 2576
* 17 2577
+ 2600 2601
* 112 2583
* 112 2584
+ 2603 2604
= 2605 1
+ 2446 2601
+ 2465 2604
= 2608 2499
= 2604 1
+ 2600 2429
+ 2603 2435
= 2612 1
+ 2446 2429
+ 2465 2435
= 2615 2499
= 2435 1
* 5 69
* 17 495
= 2619 70
= 386 1363
spec 66 17 1387
spec 2621 5 2622
refl 2618
law 2624
subst 2620 69 2447 2623 2625
* 2447 5
* 2444 1
* 17 386
= 2628 2629
* 148 1
* 112 59
= 2631 2632
all 2633
spec 86 5 1387
spec 2634 17 2635
spec 2630 5 2636
* 69 5
* 495 17
* 1 17
= 2639 2640
refl 2638
law 2642
subst 2641 69 2447 2623 2643
= 1 2639
* 495 1
* 112 70
= 2646 2647
* 127 5
* 2649 1
* 127 59
= 2650 2651
all 2652
spec 86 17 1387
spec 2653 5 2654
spec 2648 5 2655
subst 2645 2638 2429 2656 2643
subst 2617 2638 2627 2644 2657
subst 2617 2627 2618 2637 2658
subst 2617 2618 2448 2626 2659
refl 2614
law 2661
subst 2616 2429 2448 2660 2662
+ 1 2435
= 2612 2664
= 2603 1
* 17 1360
* 1 2667
* 112 2409
* 5 2669
= 2670 59
= 2669 1
* 2447 112
spec 2630 112 2636
* 69 112
* 495 127
* 1 127
= 2676 2677
refl 2675
law 2679
subst 2678 69 2447 2623 2680
= 1 2676
spec 2648 112 2655
subst 2682 2675 2667 2683 2680
subst 2672 2675 2673 2681 2684
subst 2672 2673 2445 2674 2685
refl 2668
law 2687
subst 2671 2667 2445 2686 2688
* 2640 1360
* 1360 1
* 5 386
= 2691 2692
spec 86 1 1387
spec 85 17 2694
spec 2693 1360 2695
* 70 1360
* 148 2409
* 1 2409
= 2698 2699
spec 2621 1 2622
refl 2697
law 2702
subst 2700 70 2640 2701 2703
= 1 2698
spec 2653 1 2654
spec 2633 1360 2706
subst 2705 2697 2600 2707 2703
subst 2666 2697 2690 2704 2708
subst 2666 2690 2668 2696 2709
subst 2666 2668 2446 2689 2710
refl 2611
law 2712
subst 2665 2600 2446 2711 2713
subst 2613 2614 2449 2663 2714
+ 2583 1
* 112 2716
+ 2603 386
= 2717 2718
* 127 8
* 127 1
+ 2649 2721
= 2720 2722
all 2723
spec 74 17 1387
spec 2724 2576 2725
spec 2719 486 2726
subst 2610 2611 2449 2715 2727
refl 2607
law 2729
subst 2609 2601 2449 2728 2730
+ 1 2604
= 2605 2732
refl 2602
law 2734
subst 2733 2600 2446 2711 2735
subst 2606 2607 2450 2731 2736
spec 2719 2577 2726
subst 2599 2602 2450 2737 2738
refl 2596
law 2740
subst 2598 2590 2450 2739 2741
+ 1 2593
= 2594 2743
= 2592 1
* 17 2574
* 1 2746
* 112 2581
* 5 2748
= 2749 59
= 2748 1
* 2640 1353
spec 2693 1353 2695
* 70 1353
* 148 2420
* 1 2420
= 2755 2756
refl 2754
law 2758
subst 2757 70 2640 2701 2759
= 1 2755
spec 2633 1353 2706
subst 2761 2754 2746 2762 2759
subst 2751 2754 2752 2760 2763
subst 2751 2752 2442 2753 2764
refl 2747
law 2766
subst 2750 2746 2442 2765 2767
* 2640 2574
spec 2693 2574 2695
* 70 2574
* 148 2581
* 1 2581
= 2772 2773
refl 2771
law 2775
subst 2774 70 2640 2701 2776
= 1 2772
spec 2633 2574 2706
subst 2778 2771 2589 2779 2776
subst 2745 2771 2769 2777 2780
subst 2745 2769 2747 2770 2781
subst 2745 2747 2443 2768 2782
refl 2591
law 2784
subst 2744 2589 2443 2783 2785
subst 2595 2596 2451 2742 2786
+ 2582 1
* 112 2788
+ 2592 386
= 2789 2790
spec 2724 2575 2725
spec 2791 2578 2792
subst 2588 2591 2451 2787 2793
= 2456 386
= 2455 1
+ 1363 5
* 2797 2797
+ 2453 17
* 2799 2799
= 2800 1
+ 2575 2576
+ 2802 2577
+ 2582 2583
+ 2804 1
+ 2582 2716
= 2805 2806
* 17 2478
* 17 2808
+ 2809 5
+ 2810 1
+ 2809 8
= 2811 2812
all 2813
spec 23 2575 1387
spec 2814 2576 2815
spec 2807 2577 2816
* 1363 2797
* 5 2797
+ 2818 2819
* 2453 2799
* 17 2799
+ 2821 2822
= 2823 1
+ 2802 2819
+ 2804 2822
= 2826 2805
= 2822 1
* 5 1363
+ 2829 486
* 17 2453
+ 2831 2233
+ 1 2233
= 2832 2833
= 2831 1
* 64 112
* 2447 1
* 5 70
= 2837 2838
spec 85 5 2694
spec 2839 112 2840
* 59 112
* 69 127
= 2843 2677
= 70 2640
spec 66 5 1387
spec 2845 1 2846
refl 2842
law 2848
subst 2844 59 64 2847 2849
= 1 2843
spec 2634 1 2635
spec 84 112 2852
subst 2851 2842 2829 2853 2849
subst 2835 2842 2836 2850 2854
subst 2835 2836 2576 2841 2855
refl 2830
law 2857
subst 2834 2829 2576 2856 2858
+ 2453 1
* 17 2860
+ 2831 70
= 2861 2862
* 112 8
+ 148 386
= 2864 2865
all 2866
spec 74 5 1387
spec 2867 1363 2868
spec 2863 5 2869
subst 2828 2830 2577 2859 2870
refl 2825
law 2872
subst 2827 2819 2577 2871 2873
+ 1 2822
= 2823 2875
= 2821 1
* 1363 1363
* 1363 5
+ 2878 2879
* 2453 2453
* 2453 17
+ 2881 2882
= 2883 1
+ 2575 2879
+ 2582 2882
= 2886 2788
= 2882 1
* 1 148
* 5 146
= 2890 59
= 2721 2677
spec 66 112 1387
spec 2892 5 2893
refl 2889
law 2895
subst 2891 148 1360 2894 2896
* 2453 1
* 5 2721
= 2898 2899
spec 85 112 2694
spec 2900 5 2901
subst 2888 2889 2576 2897 2902
refl 2885
law 2904
subst 2887 2879 2576 2903 2905
+ 1 2882
= 2883 2907
= 2881 1
* 112 1363
* 1 2910
* 127 2453
* 5 2912
= 2913 59
= 2912 1
* 1363 112
spec 2900 112 2901
* 386 112
* 2649 127
= 2919 2677
spec 2892 1 2893
refl 2918
law 2922
subst 2920 386 1363 2921 2923
= 1 2919
* 278 5
* 2926 1
* 278 59
= 2927 2928
all 2929
spec 86 112 1387
spec 2930 1 2931
spec 2652 112 2932
subst 2925 2918 2910 2933 2923
subst 2915 2918 2916 2924 2934
subst 2915 2916 2574 2917 2935
refl 2911
law 2937
subst 2914 2910 2574 2936 2938
spec 2900 1363 2901
subst 2909 2911 2575 2939 2940
refl 2880
law 2942
subst 2908 2878 2575 2941 2943
subst 2884 2885 2802 2906 2944
* 2453 2860
+ 2881 2898
= 2946 2947
* 17 278
* 2949 8
* 2949 5
* 2949 1
+ 2951 2952
= 2950 2953
all 2954
spec 74 1363 1387
spec 2955 1363 2956
spec 2948 5 2957
subst 2877 2880 2802 2945 2958
refl 2820
law 2960
subst 2876 2818 2802 2959 2961
subst 2824 2825 2803 2874 2962
* 2799 1
+ 2898 70
= 2964 2965
+ 2949 5
* 2967 1
+ 2952 59
= 2968 2969
all 2970
spec 80 1363 1387
spec 2971 5 2972
spec 2966 2797 2973
subst 2801 2820 2803 2963 2974
subst 2801 2803 2579 2817 2975
* 2797 1364
* 2799 2454
= 2978 2964
= 25 42
spec 15 5 1387
spec 2980 1363 2981
refl 2977
law 2983
subst 2979 1364 2797 2982 2984
* 1 2454
= 2455 2986
refl 1365
law 2988
subst 2987 1364 2797 2982 2989
subst 2796 2977 2798 2985 2990
subst 2796 2798 2579 2976 2991
refl 1366
law 2993
subst 2795 1365 2579 2992 2994
subst 2573 2580 2451 2794 2995
refl 1367
law 2997
subst 2572 1366 2451 2996 2998
subst 2459 2460 2452 2571 2999
subst 2458 1367 2452 3000 2998
= 2440 1375
= 2439 1
+ 2450 2443
+ 2468 2462
= 3005 1
+ 2443 2449
+ 2446 3007
+ 2465 2475
+ 2462 2499
= 3009 3010
spec 2509 2443 2510
spec 3011 2449 3012
+ 2449 2443
+ 2446 3014
+ 2467 2462
+ 2465 3016
= 3017 2499
= 3016 1
+ 2443 2448
+ 2446 3020
spec 3011 2448 3012
+ 2448 2443
+ 2446 3023
+ 2466 2462
+ 2465 3025
= 3026 2499
spec 2529 2443 2530
refl 3024
law 3029
subst 3027 3023 3020 3028 3030
spec 2537 2443 2543
subst 3019 3024 3021 3031 3032
subst 3019 3021 3007 3022 3033
refl 3015
law 3035
subst 3018 3014 3007 3034 3036
spec 2552 2443 2553
subst 3006 3015 3008 3037 3038
subst 3006 3008 2451 3013 3039
+ 2450 2432
+ 2468 2438
= 3042 2550
= 2438 1
* 1353 1356
* 17 3045
* 2420 486
* 112 3047
= 3048 386
= 3047 1
* 1 1363
* 112 3051
* 5 2453
* 127 3053
= 3054 1
* 386 1363
* 2649 2453
* 1 2453
= 3057 3058
refl 3056
law 3060
subst 3059 386 1363 2921 3061
= 1 3057
spec 2652 1363 2932
subst 3063 3056 3052 3064 3061
subst 3055 3056 2878 3062 3065
subst 3055 2878 2911 2940 3066
subst 3055 2911 2575 2939 3067
* 112 1377
* 127 2234
= 3070 2721
= 2234 1
* 1 386
* 5 2649
= 3074 59
refl 3073
law 3076
subst 3075 386 1363 2921 3077
* 1363 1
spec 2900 1 2901
* 386 1
* 2649 5
= 3082 64
refl 3081
law 3084
subst 3083 386 1363 2921 3085
= 1 3082
spec 2652 1 2932
subst 3087 3081 1377 3088 3085
subst 3072 3081 3079 3086 3089
subst 3072 3079 3073 3080 3090
subst 3072 3073 3051 3078 3091
refl 3069
law 3093
subst 3071 1377 3051 3092 3094
* 2420 1
* 127 2721
= 3096 3097
spec 2930 112 2931
spec 3098 1356 3099
subst 3050 3069 3052 3095 3100
subst 3050 3052 2575 3068 3101
refl 3046
law 3103
subst 3049 3045 2575 3102 3104
* 2437 1
* 112 3096
= 3106 3107
spec 2653 1353 2654
spec 3108 1356 3109
subst 3044 3046 2589 3105 3110
subst 3044 2589 2443 2783 3111
refl 3041
law 3113
subst 3043 2432 2443 3112 3114
+ 1 2438
= 2439 3116
= 2436 1
+ 2446 2446
+ 2448 3119
+ 2465 2465
+ 2466 3121
= 3122 1
+ 2448 2446
+ 2446 3124
+ 2466 2465
+ 2465 3126
= 3127 2499
spec 2529 2446 2530
refl 3125
law 3130
subst 3128 3124 2449 3129 3131
+ 2466 2499
= 3133 2536
* 112 2463
+ 3135 8
+ 3135 1
+ 5 3137
= 3136 3138
all 3139
spec 34 2448 1387
spec 3140 2446 3141
spec 3134 2446 3142
subst 3123 3125 2450 3132 3143
+ 2448 2416
+ 2466 2425
= 3146 2527
= 2425 1
+ 51 51
* 3149 2446
* 3149 2465
= 3151 1
* 51 2446
+ 3153 3153
* 51 2465
+ 3155 3155
= 3156 1
+ 2446 3153
+ 2465 3155
= 3159 2499
spec 56 2446 1387
refl 3158
law 3162
subst 3160 3153 2446 3161 3163
+ 1 3155
= 3156 3165
refl 3154
law 3167
subst 3166 3153 2446 3161 3168
subst 3157 3158 3119 3164 3169
* 3149 1
+ 55 55
= 3171 3172
+ 51 5
* 3174 1
+ 55 59
= 3175 3176
all 3177
spec 80 51 1387
spec 3178 51 3179
spec 3173 2446 3180
subst 3152 3154 3119 3170 3181
* 3149 2415
* 3149 2424
= 3184 3171
= 2424 1
* 2445 1
* 2464 5
= 3188 1
* 1 2444
* 5 3190
* 5 2463
* 17 3192
= 3193 1
* 64 2444
spec 2839 2444 2840
* 59 2444
* 69 2463
* 1 2463
= 3198 3199
refl 3197
law 3201
subst 3200 59 64 2847 3202
= 1 3198
spec 84 2444 2852
subst 3204 3197 3191 3205 3202
subst 3194 3197 3195 3203 3206
subst 3194 3195 2446 3196 3207
* 5 2628
* 2463 5
* 17 3210
= 3211 70
= 3210 1
* 17 1363
* 112 2453
= 3215 1
* 2640 112
spec 2693 112 2695
* 70 112
* 148 127
= 3220 2677
refl 3219
law 3222
subst 3221 70 2640 2701 3223
= 1 3220
spec 2633 112 2706
subst 3225 3219 3214 3226 3223
subst 3216 3219 3217 3224 3227
subst 3216 3217 3190 3218 3228
* 112 2649
= 3230 386
refl 2629
law 3232
subst 3231 386 1363 2921 3233
* 2463 1
* 112 2721
= 3235 3236
spec 2653 112 2654
spec 3237 1 3238
subst 3213 2629 3214 3234 3239
subst 3213 3214 3190 3229 3240
refl 3209
law 3242
subst 3212 2628 3190 3241 3243
* 2464 1
* 17 3235
= 3245 3246
spec 2634 2444 2635
spec 3247 1 3248
subst 3189 3209 3191 3244 3249
subst 3189 3191 2446 3208 3250
= 2424 64
= 2423 1
* 2444 5
* 2463 17
= 3255 1
* 17 148
* 112 146
= 3258 386
refl 3257
law 3260
subst 3259 148 1360 2894 3261
spec 3237 5 3238
subst 3256 3257 2667 3262 3263
subst 3256 2667 2445 2686 3264
= 2423 2640
spec 2892 17 2893
refl 2414
law 3268
subst 3266 495 2444 3267 3269
subst 3253 3254 2445 3265 3270
refl 2415
law 3272
subst 3252 2414 2445 3271 3273
subst 3186 3187 2446 3251 3274
refl 3183
law 3276
subst 3185 2415 2446 3275 3277
* 1 2424
= 2425 3279
= 1 3149
= 3149 1
+ 51 0
s 3283
= 3284 193
add0 51
law 3286
refl 3284
law 3288
subst 3285 3283 51 3287 3289
addS 51 0
law 3291
subst 3282 3284 216 3290 3292
refl 3149
law 3294
subst 3281 3149 216 3293 3295
refl 2416
law 3297
subst 3280 216 3149 3296 3298
subst 3148 3183 3150 3278 3299
subst 3148 3150 3119 3182 3300
refl 3145
law 3302
subst 3147 2416 3119 3301 3303
+ 1 2425
= 2436 3305
refl 2430
law 3307
subst 3306 2429 2448 2660 3308
subst 3118 3145 3120 3304 3309
subst 3118 3120 2450 3144 3310
refl 2433
law 3312
subst 3117 2430 2450 3311 3313
subst 3003 3041 3004 3115 3314
subst 3003 3004 2451 3040 3315
refl 2434
law 3317
subst 3002 2433 2451 3316 3318
subst 2441 2460 2452 2571 3319
subst 2441 2452 1367 3001 3320
* 1 2233
+ 3322 2425
+ 3323 2413
* 386 486
+ 2436 3325
+ 3326 51
= 3324 3327
= 1 2420
refl 1353
law 3330
subst 3329 1353 1354 1387 3331
+ 112 51
* 3333 1
+ 3334 2425
+ 3335 2413
+ 386 2425
* 112 3333
* 3338 486
+ 3337 3339
+ 3340 51
= 3336 3341
= 1 2233
refl 486
law 3344
subst 3343 486 1358 1387 3345
* 3333 1402
+ 3347 2425
+ 3348 2413
= 3349 1
* 1 2640
* 1 3322
+ 2446 17
+ 2446 3353
+ 3352 3354
+ 3352 3355
+ 3351 3356
+ 51 3357
* 17 1358
+ 3359 2416
* 17 1354
* 3361 1356
+ 3360 3362
+ 3363 51
* 112 1402
+ 3365 2425
+ 3366 3339
+ 3367 51
= 1 3368
= 3368 1
+ 3357 51
* 5 1360
* 5 1353
* 5 3373
+ 2465 112
+ 2465 3375
+ 3374 3376
+ 3374 3377
+ 3372 3378
+ 3379 51
= 3380 1
+ 51 3356
+ 3351 3382
+ 3372 233
+ 3372 1
+ 51 3385
= 3384 3386
* 17 2409
+ 3388 8
+ 3388 1
+ 5 3390
= 3389 3391
all 3392
spec 34 3351 1387
spec 3393 51 3394
spec 3387 3356 3395
+ 3356 51
+ 3351 3397
+ 3378 51
+ 3372 3399
= 3400 3385
= 3399 1
+ 51 3355
+ 3352 3403
+ 3374 233
+ 3374 1
+ 51 3406
= 3405 3407
* 17 2420
* 17 3409
+ 3410 8
+ 3410 1
+ 5 3412
= 3411 3413
all 3414
spec 34 3352 1387
spec 3415 51 3416
spec 3408 3355 3417
+ 3355 51
+ 3352 3419
+ 3377 51
+ 3374 3421
= 3422 3406
= 3421 1
+ 51 3354
+ 3352 3425
spec 3408 3354 3417
+ 3354 51
+ 3352 3428
+ 3376 51
+ 3374 3430
= 3431 3406
= 3430 1
+ 51 3353
+ 2446 3434
spec 2501 3353 2511
+ 3353 51
+ 2446 3437
+ 3375 51
+ 2465 3439
= 3440 2499
= 3439 1
+ 51 17
+ 2446 3443
spec 2501 17 2511
+ 2446 1354
+ 2465 3333
= 3447 2499
+ 1 112
= 113 3449
spec 15 17 1387
spec 3450 51 3451
refl 3446
law 3453
subst 3448 1354 3443 3452 3454
+ 3375 1
+ 2465 113
= 3456 3457
spec 2541 17 2542
spec 3458 51 3459
subst 3442 3446 3444 3455 3460
subst 3442 3444 3434 3445 3461
refl 3438
law 3463
subst 3441 3437 3434 3462 3464
+ 3376 1
+ 2465 3456
= 3466 3467
spec 2541 3353 2542
spec 3468 51 3469
subst 3433 3438 3435 3465 3470
subst 3433 3435 3425 3436 3471
refl 3429
law 3473
subst 3432 3428 3425 3472 3474
+ 3377 1
+ 3374 3466
= 3476 3477
+ 3410 5
+ 3479 1
= 3480 3411
all 3481
spec 23 3352 1387
spec 3482 3354 3483
spec 3478 51 3484
subst 3424 3429 3426 3475 3485
subst 3424 3426 3403 3427 3486
refl 3420
law 3488
subst 3423 3419 3403 3487 3489
+ 3378 1
+ 3374 3476
= 3491 3492
spec 3482 3355 3483
spec 3493 51 3494
subst 3402 3420 3404 3490 3495
subst 3402 3404 3382 3418 3496
refl 3398
law 3498
subst 3401 3397 3382 3497 3499
+ 3379 1
+ 3372 3491
= 3501 3502
+ 3388 5
+ 3504 1
= 3505 3389
all 3506
spec 23 3351 1387
spec 3507 3356 3508
spec 3503 51 3509
subst 3381 3398 3383 3500 3510
subst 3381 3383 3358 3396 3511
= 3368 1375
= 3367 1
+ 3351 3352
+ 3355 3515
+ 3372 3374
+ 3377 3517
= 3518 1
+ 3351 3355
+ 3352 3520
+ 3374 3385
+ 3372 3406
= 3522 3523
spec 3415 3351 3416
spec 3524 3355 3525
+ 3354 3515
+ 3352 3527
+ 3376 3517
+ 3374 3529
= 3530 3406
= 3529 1
+ 3352 3353
+ 3351 3533
+ 2446 3534
+ 3374 3375
+ 3372 3536
+ 2465 3537
= 3538 1
+ 2446 3533
+ 3351 3540
+ 2465 3536
+ 3372 3542
= 3543 3385
+ 2465 3406
+ 3374 2499
= 3545 3546
spec 2509 3352 2510
spec 3547 3353 3548
refl 3541
law 3550
subst 3544 3540 3355 3549 3551
+ 2465 3385
+ 3372 2499
= 3553 3554
spec 2509 3351 2510
spec 3555 3533 3556
subst 3539 3541 3520 3552 3557
+ 3353 3515
+ 2446 3559
+ 3375 3517
+ 2465 3561
= 3562 2499
= 3561 1
+ 3352 17
+ 3351 3565
+ 2446 3566
+ 3374 112
+ 3372 3568
+ 2465 3569
= 3570 1
+ 2446 3565
+ 3351 3572
+ 2465 3568
+ 3372 3574
= 3575 3385
spec 3547 17 3548
refl 3573
law 3578
subst 3576 3572 3533 3577 3579
spec 3555 3565 3556
subst 3571 3573 3534 3580 3581
+ 17 3515
+ 2446 3583
+ 112 3517
+ 2465 3585
= 3586 2499
= 3585 1
+ 17 3352
+ 3351 3589
+ 112 3374
+ 3372 3591
= 3592 3385
spec 3450 3352 3451
refl 3590
law 3595
subst 3593 3589 3565 3594 3596
+ 112 3385
+ 3372 113
= 3598 3599
+ 127 8
+ 5 128
= 3601 3602
all 3603
spec 34 17 1387
spec 3604 3351 3605
spec 3600 3352 3606
subst 3588 3590 3566 3597 3607
refl 3584
law 3609
subst 3587 3583 3566 3608 3610
spec 3458 3515 3459
subst 3564 3584 3567 3611 3612
subst 3564 3567 3534 3582 3613
refl 3560
law 3615
subst 3563 3559 3534 3614 3616
spec 3468 3515 3469
subst 3532 3560 3535 3617 3618
subst 3532 3535 3520 3558 3619
refl 3528
law 3621
subst 3531 3527 3520 3620 3622
spec 3478 3515 3484
subst 3519 3528 3521 3623 3624
subst 3519 3521 3357 3526 3625
+ 3355 3362
+ 3377 3339
= 3628 3476
= 3339 1
+ 17 2233
* 3631 1356
+ 112 1353
* 3633 486
= 3634 1
+ 1357 2418
+ 1401 2413
= 3637 1
+ 3351 2418
+ 3372 2413
= 3640 3385
= 2413 1
* 17 3351
* 112 3372
= 3644 1
* 17 2640
* 1 3646
* 112 1360
* 5 3648
= 3649 59
= 3648 1
* 2640 17
spec 2693 17 2695
* 70 17
* 148 112
= 3655 1363
refl 3654
law 3657
subst 3656 70 2640 2701 3658
= 1 3655
spec 2633 17 2706
subst 3660 3654 3646 3661 3658
subst 3651 3654 3652 3659 3662
subst 3651 3652 3322 3653 3663
refl 3647
law 3665
subst 3650 3646 3322 3664 3666
* 2640 2640
spec 2693 2640 2695
* 70 2640
* 148 1360
= 3671 2576
refl 3670
law 3673
subst 3672 70 2640 2701 3674
= 1 3671
spec 2633 2640 2706
subst 3676 3670 3643 3677 3674
subst 3645 3670 3668 3675 3678
subst 3645 3668 3647 3669 3679
subst 3645 3647 3352 3667 3680
* 17 1357
* 112 1401
= 3683 386
= 1401 1
* 1 70
* 5 148
= 3687 59
refl 3686
law 3689
subst 3688 70 2640 2701 3690
* 2640 1
spec 2693 1 2695
* 70 1
* 148 5
= 3695 64
refl 3694
law 3697
subst 3696 70 2640 2701 3698
= 1 3695
spec 2633 1 2706
subst 3700 3694 1357 3701 3698
subst 3685 3694 3692 3699 3702
subst 3685 3692 3686 3693 3703
subst 3685 3686 3351 3691 3704
refl 3682
law 3706
subst 3684 1357 3351 3705 3707
* 1353 1
* 112 386
= 3709 3710
spec 2653 17 2654
spec 3711 1356 3712
subst 3642 3682 3643 3708 3713
subst 3642 3643 3352 3681 3714
refl 3639
law 3716
subst 3641 2418 3352 3715 3717
+ 1 2413
= 3637 3719
refl 3636
law 3721
subst 3720 1357 3351 3705 3722
subst 3638 3639 3515 3718 3723
* 3633 1
+ 386 3709
= 3725 3726
+ 127 5
* 3728 1
+ 2721 59
= 3729 3730
all 3731
spec 80 17 1387
spec 3732 2233 3733
spec 3727 1356 3734
subst 3635 3636 3515 3724 3735
* 1 486
= 3339 3737
= 3338 1
* 17 3443
+ 51 112
* 112 3741
= 3742 1
* 17 51
+ 3744 2233
* 112 51
+ 3746 1353
+ 1 1353
= 3747 3748
spec 53 17 1387
refl 3745
law 3751
subst 3749 3744 17 3750 3752
* 112 233
+ 3746 386
= 3754 3755
spec 2724 51 2725
spec 3756 17 3757
subst 3743 3745 3631 3753 3758
= 3338 386
refl 3361
law 3761
subst 3760 1354 3443 3452 3762
subst 3739 3740 3631 3759 3763
refl 3362
law 3765
subst 3738 3361 3631 3764 3766
subst 3630 3632 3515 3736 3767
refl 3627
law 3769
subst 3629 3362 3515 3768 3770
+ 1 3339
= 3367 3772
= 3366 1
+ 3565 3119
+ 3568 3121
= 3776 1
+ 17 3119
+ 3352 3778
+ 112 3121
+ 3374 3780
= 3781 3406
= 3780 1
+ 17 2446
+ 2446 3784
+ 112 2465
+ 2465 3786
= 3787 2499
spec 3450 2446 3451
refl 3785
law 3790
subst 3788 3784 3353 3789 3791
+ 112 2499
= 3793 3457
spec 3604 2446 3605
spec 3794 2446 3795
subst 3783 3785 3354 3792 3796
refl 3779
law 3798
subst 3782 3778 3354 3797 3799
+ 3568 1
+ 3374 113
= 3801 3802
spec 3482 17 3483
spec 3803 3119 3804
subst 3777 3779 3355 3800 3805
+ 3565 2416
+ 3568 2425
= 3808 3801
refl 3807
law 3810
subst 3809 2416 3119 3301 3811
= 3366 3305
= 3365 1
+ 51 3351
* 17 3815
+ 51 3372
* 112 3817
= 3818 1
+ 3744 3643
+ 3746 3644
= 3821 1
+ 17 3643
+ 112 3644
= 3824 113
refl 3823
law 3826
subst 3825 3643 3352 3681 3827
+ 1 3644
= 3821 3829
refl 3820
law 3831
subst 3830 3744 17 3750 3832
subst 3822 3823 3589 3828 3833
spec 3756 3351 3757
subst 3819 3820 3589 3834 3835
subst 3819 3589 3565 3594 3836
= 3365 386
= 1402 1
+ 3351 51
+ 1 3372
= 3385 3841
spec 15 3351 1387
spec 3842 51 3843
= 1402 1375
refl 1358
law 3846
subst 3845 1357 3351 3705 3847
subst 3839 3840 3815 3844 3848
refl 3359
law 3850
subst 3838 1358 3815 3849 3851
subst 3814 3816 3565 3837 3852
refl 3360
law 3854
subst 3813 3359 3565 3853 3855
subst 3774 3807 3775 3812 3856
subst 3774 3775 3355 3806 3857
refl 3363
law 3859
subst 3773 3360 3355 3858 3860
subst 3514 3627 3516 3771 3861
subst 3514 3516 3357 3626 3862
refl 3364
law 3864
subst 3513 3363 3357 3863 3865
subst 3370 3371 3358 3512 3866
subst 3369 3364 3358 3867 3865
+ 51 3520
+ 3869 3352
+ 3372 3377
+ 51 3871
+ 3872 3374
= 3873 1
+ 3520 3352
+ 51 3875
+ 3871 3374
+ 51 3877
= 3878 233
= 3877 1
+ 3355 3352
+ 3351 3881
+ 3377 3374
+ 3372 3883
= 3884 3385
= 3883 1
+ 3354 3352
+ 3352 3887
+ 3376 3374
+ 3374 3889
= 3890 3406
= 3889 1
+ 3353 3352
+ 2446 3893
+ 3375 3374
+ 2465 3895
= 3896 2499
= 3895 1
+ 2446 3589
+ 2465 3591
= 3900 2499
refl 3899
law 3902
subst 3901 3589 3565 3594 3903
spec 3458 3352 3459
subst 3898 3899 3572 3904 3905
subst 3898 3572 3533 3577 3906
refl 3894
law 3908
subst 3897 3893 3533 3907 3909
spec 3468 3352 3469
subst 3892 3894 3540 3910 3911
subst 3892 3540 3355 3549 3912
refl 3888
law 3914
subst 3891 3887 3355 3913 3915
spec 3478 3352 3484
subst 3886 3888 3356 3916 3917
refl 3882
law 3919
subst 3885 3881 3356 3918 3920
+ 3871 1
+ 3372 3476
= 3922 3923
spec 3507 3355 3508
spec 3924 3352 3925
subst 3880 3882 3357 3921 3926
refl 3876
law 3928
subst 3879 3875 3357 3927 3929
+ 3872 1
+ 51 3922
= 3931 3932
+ 3174 1
+ 51 8
= 3934 3935
all 3936
spec 23 51 1387
spec 3937 3520 3938
spec 3933 3352 3939
subst 3874 3876 3358 3930 3940
+ 3869 2418
+ 3872 2413
= 3943 3931
refl 3942
law 3945
subst 3944 2418 3352 3715 3946
= 3349 3719
* 1354 1358
+ 3949 2416
= 3348 1
+ 51 3566
+ 3952 3119
+ 51 3569
+ 3954 3121
= 3955 1
+ 3566 3119
+ 51 3957
+ 3569 3121
+ 51 3959
= 3960 233
= 3959 1
+ 3351 3775
+ 3372 3776
= 3964 3385
refl 3963
law 3966
subst 3965 3775 3355 3806 3967
+ 3569 1
+ 3372 3801
= 3969 3970
spec 3507 3565 3508
spec 3971 3119 3972
subst 3962 3963 3520 3968 3973
refl 3958
law 3975
subst 3961 3957 3520 3974 3976
+ 3954 1
+ 51 3969
= 3978 3979
spec 3937 3566 3938
spec 3980 3119 3981
subst 3956 3958 3869 3977 3982
+ 3952 2416
+ 3954 2425
= 3985 3978
refl 3984
law 3987
subst 3986 2416 3119 3301 3988
= 3348 3305
= 3347 1
* 3443 3815
* 3741 3817
= 3993 1
+ 3815 3565
+ 3817 1
= 3996 3386
spec 3937 3351 3938
spec 3997 3565 3998
* 51 3815
+ 4000 3816
* 51 3817
+ 4002 3818
= 4003 1
+ 3815 3816
+ 3817 3818
= 4006 3996
refl 4005
law 4008
subst 4007 3816 3565 3837 4009
+ 1 3818
= 4003 4011
= 4002 1
* 51 3351
+ 1573 4014
* 51 3372
+ 1573 4016
= 4017 1
+ 51 4014
+ 51 4016
= 4020 233
spec 56 3351 1387
refl 4019
law 4023
subst 4021 4014 3351 4022 4024
+ 1 4016
= 4017 4026
refl 4015
law 4028
subst 4027 1573 51 1612 4029
subst 4018 4019 3815 4025 4030
* 51 233
+ 1573 55
= 4032 4033
* 51 8
+ 234 55
= 4035 4036
all 4037
spec 74 51 1387
spec 4038 51 4039
spec 4034 3351 4040
subst 4013 4015 3815 4031 4041
refl 4001
law 4043
subst 4012 4000 3815 4042 4044
subst 4004 4005 3995 4010 4045
* 3741 1
+ 55 386
= 4047 4048
spec 3178 17 3179
spec 4049 3815 4050
subst 3994 4001 3995 4046 4051
subst 3994 3995 3952 3999 4052
* 3443 1358
* 3741 1402
= 4055 4047
refl 4054
law 4057
subst 4056 1358 3815 3849 4058
* 1 1402
= 3347 4060
refl 3949
law 4062
subst 4061 1354 3443 3452 4063
subst 3991 4054 3992 4059 4064
subst 3991 3992 3952 4053 4065
refl 3950
law 4067
subst 3990 3949 3952 4066 4068
subst 3951 3984 3953 3989 4069
subst 3951 3953 3869 3983 4070
+ 3950 2418
refl 4072
law 4073
subst 3948 3950 3869 4071 4074
subst 3350 3942 3870 3947 4075
subst 3350 3870 3358 3941 4076
subst 3350 3358 3364 3868 4077
subst 3342 1358 486 3346 4078
subst 3328 1354 1353 3332 4079
subst 2428 2434 1367 3321 4080
+ 2446 3374
+ 2446 4082
+ 3352 4083
= 1 2427
+ 4083 3352
+ 2465 3410
+ 2465 4087
+ 4088 3374
= 4089 1
+ 3352 4082
+ 2446 4091
spec 3547 4082 3548
+ 4082 3352
+ 2446 4094
+ 4087 3374
+ 2465 4096
= 4097 2499
= 4096 1
+ 3352 3374
+ 2446 4100
spec 3547 3374 3548
+ 3374 3352
+ 2446 4103
+ 3410 3374
+ 2465 4105
= 4106 2499
+ 1 3410
= 3412 4108
spec 15 3374 1387
spec 4109 3352 4110
refl 4104
law 4112
subst 4107 4103 4100 4111 4113
+ 4087 1
+ 2465 3412
= 4115 4116
spec 2541 3374 2542
spec 4117 3352 4118
subst 4099 4104 4101 4114 4119
subst 4099 4101 4091 4102 4120
refl 4095
law 4122
subst 4098 4094 4091 4121 4123
+ 4088 1
+ 2465 4115
= 4125 4126
spec 2541 4082 2542
spec 4127 3352 4128
subst 4090 4095 4092 4124 4129
subst 4090 4092 4084 4093 4130
+ 4083 2418
+ 4088 2413
= 4133 4125
refl 4132
law 4135
subst 4134 2418 3352 3715 4136
= 2427 3719
= 2426 1
+ 3374 3119
+ 3410 3121
= 4141 1
+ 3374 2446
+ 2446 4143
+ 3410 2465
+ 2465 4145
= 4146 2499
spec 4109 2446 4110
refl 4144
law 4149
subst 4147 4143 4082 4148 4150
+ 3410 2499
= 4152 4116
* 112 2478
* 112 4154
+ 4155 8
+ 4155 1
+ 5 4157
= 4156 4158
all 4159
spec 34 3374 1387
spec 4160 2446 4161
spec 4153 2446 4162
subst 4142 4144 4083 4151 4163
+ 3374 2416
+ 3410 2425
= 4166 3412
refl 4165
law 4168
subst 4167 2416 3119 3301 4169
= 2426 3305
= 2421 1
* 127 3388
= 4173 1
* 127 2409
* 17 4175
= 4176 70
= 4175 1
* 1360 112
* 2409 1
* 17 2721
= 4180 4181
spec 2634 112 2635
spec 4182 112 4183
* 146 127
= 4185 2677
refl 3655
law 4187
subst 4186 148 1360 2894 4188
= 1 4185
* 146 1
* 127 70
= 4191 4192
spec 2930 5 2931
spec 4193 112 4194
subst 4190 3655 3648 4195 4188
subst 4178 3655 4179 4189 4196
subst 4178 4179 3373 4184 4197
refl 3649
law 4199
subst 4177 3648 3373 4198 4200
* 1360 1360
spec 4182 1360 4183
* 146 2409
= 4204 2699
refl 3671
law 4206
subst 4205 148 1360 2894 4207
= 1 4204
spec 4193 1360 4194
subst 4209 3671 3644 4210 4207
subst 4174 3671 4202 4208 4211
subst 4174 4202 3649 4203 4212
subst 4174 3649 3374 4201 4213
* 127 2233
* 127 4215
= 4216 2721
= 4215 1
* 17 146
= 4219 70
refl 3687
law 4221
subst 4220 148 1360 2894 4222
* 1360 5
spec 4182 5 4183
* 146 17
= 4226 2640
refl 3695
law 4228
subst 4227 148 1360 2894 4229
= 1 4226
spec 4193 5 4194
subst 4231 3695 1401 4232 4229
subst 4218 3695 4224 4230 4233
subst 4218 4224 3687 4225 4234
subst 4218 3687 3372 4223 4235
refl 3683
law 4237
subst 4217 1401 3372 4236 4238
spec 3098 486 3099
subst 4172 3683 3644 4239 4240
subst 4172 3644 3374 4214 4241
refl 2417
law 4243
subst 4171 2413 3374 4242 4244
subst 4139 4165 4140 4170 4245
subst 4139 4140 4083 4164 4246
refl 2419
law 4248
subst 4138 2417 4083 4247 4249
subst 2428 4132 4086 4137 4250
subst 2428 4086 4084 4131 4251
subst 4085 2419 4084 4252 4249
+ 2640 1360
* 4254 4254
+ 1360 2409
* 4256 4256
= 4257 1
+ 3352 2446
+ 4259 4082
+ 3374 2465
+ 4261 1
= 4262 3546
spec 3482 2446 3483
spec 4263 4082 4264
* 2640 4254
* 1360 4254
+ 4266 4267
* 1360 4256
* 2409 4256
+ 4269 4270
= 4271 1
+ 4259 4267
+ 4261 4270
= 4274 4262
= 4270 1
* 1360 2640
+ 4277 4202
* 2409 1360
* 2409 2409
+ 4279 4280
= 4281 1
+ 2446 4202
+ 2465 4280
= 4284 2499
= 4280 1
subst 4286 3649 3374 4201 4203
refl 4283
law 4288
subst 4285 4202 3374 4287 4289
+ 1 4280
= 4281 4291
= 4279 1
* 112 2640
* 5 4294
* 127 1360
* 17 4296
= 4297 70
= 4296 1
* 1 495
* 5 2422
= 4301 59
refl 4300
law 4303
subst 4302 495 2444 3267 4304
* 1363 17
spec 2900 17 2901
* 386 17
* 2649 112
= 4309 1363
refl 4308
law 4311
subst 4310 386 1363 2921 4312
= 1 4309
spec 2652 17 2932
subst 4314 4308 4294 4315 4312
subst 4299 4308 4306 4313 4316
subst 4299 4306 4300 4307 4317
subst 4299 4300 3190 4305 4318
refl 4295
law 4320
subst 4298 4294 3190 4319 4321
spec 4182 2640 4183
subst 4293 4295 3191 4322 4323
subst 4293 3191 2446 3208 4324
refl 4278
law 4326
subst 4292 4277 2446 4325 4327
subst 4282 4283 4082 4290 4328
+ 1360 1
* 2409 4330
+ 4279 4180
= 4331 4332
* 112 278
* 4334 8
* 4334 5
* 4334 1
+ 4336 4337
= 4335 4338
all 4339
spec 74 1360 1387
spec 4340 2640 4341
spec 4333 1360 4342
subst 4276 4278 4082 4329 4343
refl 4273
law 4345
subst 4275 4267 4082 4344 4346
+ 1 4270
= 4271 4348
= 4269 1
+ 3668 2690
* 1360 2409
+ 4202 4352
= 4353 1
+ 3352 2690
+ 3374 4352
= 4356 3406
= 4352 1
subst 4358 2668 2446 2689 2696
refl 4355
law 4360
subst 4357 2690 2446 4359 4361
+ 1 4352
= 4353 4363
= 4202 1
subst 4365 3647 3352 3667 3669
refl 4351
law 4367
subst 4364 3668 3352 4366 4368
subst 4354 4355 4259 4362 4369
* 1360 4330
+ 4202 2691
= 4371 4372
* 2409 8
* 2409 5
+ 4375 4180
= 4374 4376
all 4377
spec 74 2640 1387
spec 4378 2640 4379
spec 4373 1360 4380
subst 4350 4351 4259 4370 4381
refl 4268
law 4383
subst 4349 4266 4259 4382 4384
subst 4272 4273 4260 4347 4385
* 4256 1
+ 2691 4180
= 4387 4388
+ 2409 5
* 4390 1
+ 4180 59
= 4391 4392
all 4393
spec 80 2640 1387
spec 4394 1360 4395
spec 4389 4254 4396
subst 4258 4268 4260 4386 4397
subst 4258 4260 4084 4265 4398
* 4254 1361
* 4256 2410
= 4401 4387
= 2410 1
+ 1360 2640
+ 2409 1
+ 1 2409
= 4405 4406
spec 15 1360 1387
spec 4407 2640 4408
= 2410 4405
refl 1361
law 4411
subst 4410 70 2640 2701 4412
subst 4403 4404 4254 4409 4413
refl 4400
law 4415
subst 4402 1361 4254 4414 4416
* 1 2410
= 2411 4418
refl 1362
law 4420
subst 4419 1361 4254 4414 4421
subst 2412 4400 4255 4417 4422
subst 2412 4255 4084 4399 4423
subst 2412 4084 2419 4253 4424
subst 2412 2419 1367 4081 4425
intro 4426
intro 4427
gen 4428
gen 4429
gen 4430
gen 4431
mp 1374 2408 4432
intro 4433
= 112 1791
imp 4435 89
imp 1789 4436
imp 4437 89
imp 4438 89
imp 1785 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
= 278 1973
= 127 1976
imp 4449 89
imp 4448 4450
imp 4451 89
imp 4452 89
imp 1970 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
= 250 1689
imp 4462 89
all 4463
imp 4464 89
imp 4465 2054
all 4466
all 4467
all 4468
* 1806 112
s 4470
= 934 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 255
= 127 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
* 1806 5
s 4485
= 951 4486
imp 4487 89
all 4488
imp 4489 89
* 1 4486
+ 4491 278
= 17 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
imp 4499 89
imp 4484 4500
imp 4501 89
imp 4502 89
imp 4469 4503
imp 4504 89
imp 4505 89
imp 248 4506
imp 4507 89
imp 4508 89
imp 232 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
= 255 2080
= 278 2083
imp 4525 89
imp 4524 4526
imp 4527 89
imp 4528 89
imp 4523 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
= 250 1874
imp 4538 89
all 4539
imp 4540 89
* 2016 5
+ 2144 4542
s 4543
+ 4544 1
= 4545 297
imp 4546 89
all 4547
imp 4548 89
+ 302 4543
= 262 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 2176
imp 4558 89
imp 287 4559
imp 271 4560
imp 4541 4561
all 4562
all 4563
all 4564
s 1231
* 4566 112
s 4567
= 934 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 255
= 127 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
* 4566 5
s 4582
= 951 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 278
= 17 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
imp 4596 89
imp 4581 4597
imp 4598 89
imp 4599 89
imp 4565 4600
imp 4601 89
imp 4602 89
imp 248 4603
imp 4604 89
imp 4605 89
imp 232 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
* 288 1
+ 2205 4621
= 262 4622
= 255 2209
imp 4624 89
imp 4623 4625
imp 4626 89
imp 4627 89
imp 4620 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
* 1629 127
s 4637
= 7 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 5
= 278 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
all 4652
= 7 527
imp 4654 89
all 4655
imp 4656 89
* 1 527
+ 4658 5
= 255 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4657 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
= 262 465
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 454 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
all 4679
spec 482 112 1387
spec 4680 17 4681
spec 4669 255 4682
= 250 2016
imp 4684 89
all 4685
imp 4686 89
v n19
* 17 4688
* 2143 5
+ 4689 4690
s 4691
+ 4692 1
= 4693 297
imp 4694 89
all 4695
imp 4696 89
+ 302 4691
= 262 4698
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
imp 4697 4703
imp 4704 89
* 5 4688
+ 17 4706
s 4707
+ 4708 1
= 4709 316
imp 4710 89
all 4711
imp 4712 89
+ 321 4707
= 278 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4713 4719
imp 4720 89
imp 4721 89
imp 4705 4722
imp 4723 89
imp 287 4724
imp 271 4725
imp 4687 4726
all 4727
all 4728
all 4729
s 1229
* 4731 112
s 4732
= 934 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 255
= 127 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
* 4731 5
s 4747
= 951 4748
imp 4749 89
all 4750
imp 4751 89
* 1 4748
+ 4753 278
= 17 4754
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
imp 4752 4759
imp 4760 89
imp 4761 89
imp 4746 4762
imp 4763 89
imp 4764 89
imp 4730 4765
imp 4766 89
imp 4767 89
imp 248 4768
imp 4769 89
imp 4770 89
imp 232 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
* 884 1
+ 1096 4786
= 290 4787
* 1 891
+ 5 4789
= 262 4790
imp 4791 89
imp 4788 4792
imp 4793 89
imp 4794 89
imp 4785 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
= 7 1275
imp 4804 89
all 4805
imp 4806 89
+ 1280 5
= 127 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
imp 4815 89
all 4816
imp 873 89
all 4818
imp 4819 89
= 255 465
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 454 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
all 4830
spec 482 17 1387
spec 4831 5 4832
spec 4820 262 4833
= 250 2143
imp 4835 89
all 4836
imp 4837 89
v n20
* 17 4839
* 4688 5
+ 4840 4841
s 4842
+ 4843 1
= 4844 297
imp 4845 89
all 4846
imp 4847 89
+ 302 4842
= 262 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
imp 4848 4854
imp 4855 89
* 5 4839
+ 17 4857
s 4858
+ 4859 1
= 4860 316
imp 4861 89
all 4862
imp 4863 89
+ 321 4858
= 278 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
imp 4872 89
imp 4856 4873
imp 4874 89
imp 287 4875
imp 271 4876
imp 4838 4877
all 4878
all 4879
all 4880
s 1689
* 4882 112
s 4883
= 934 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 255
= 127 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
* 4882 5
s 4898
= 951 4899
imp 4900 89
all 4901
imp 4902 89
* 1 4899
+ 4904 278
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4903 4910
imp 4911 89
imp 4912 89
imp 4897 4913
imp 4914 89
imp 4915 89
imp 4881 4916
imp 4917 89
imp 4918 89
imp 248 4919
imp 4920 89
imp 4921 89
imp 232 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
* 891 1
+ 908 4937
= 288 4938
* 1 889
+ 5 4940
= 290 4941
imp 4942 89
imp 4939 4943
imp 4944 89
imp 4945 89
imp 4936 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
= 1409 4733
imp 4955 89
all 4956
imp 4957 89
+ 4738 262
= 127 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
imp 4966 4762
imp 4967 89
imp 4968 89
imp 4730 4969
imp 4970 89
imp 4971 89
imp 248 4972
imp 4973 89
imp 4974 89
imp 232 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
+ 1079 4786
= 290 4990
+ 17 4789
= 262 4992
imp 4993 89
imp 4991 4994
imp 4995 89
imp 4996 89
imp 4989 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
spec 4952 5 1387
spec 5000 1 1387
= 288 225
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 223 5009
imp 5010 89
= 889 264
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 261 5016
imp 5017 89
= 889 2026
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 2025 5023
imp 5024 89
imp 5025 2050
imp 5026 89
imp 287 5027
imp 5018 5028
imp 4465 5029
all 5030
all 5031
all 5032
= 951 4471
imp 5034 89
all 5035
imp 5036 89
+ 4476 278
= 288 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5037 5043
imp 5044 89
= 703 4486
imp 5046 89
all 5047
imp 5048 89
+ 4491 127
= 17 5050
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5049 5055
imp 5056 89
imp 5057 89
imp 5045 5058
imp 5059 89
imp 5060 89
imp 5033 5061
imp 5062 89
imp 5063 89
imp 248 5064
imp 5065 89
imp 5066 89
imp 5011 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
spec 4618 278 1387
* 51 262
s 5080
= 217 5081
imp 5082 89
all 5083
imp 5084 89
* 1 5081
+ 5086 51
= 290 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5085 5092
imp 5093 89
* 249 884
s 5095
= 169 5096
imp 5097 89
all 5098
imp 5099 89
* 1 5096
+ 5101 17
= 891 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5100 5107
imp 5108 89
* 295 884
s 5110
= 1879 5111
imp 5112 89
all 5113
imp 5114 89
* 1 5111
+ 5116 1877
= 891 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5115 5122
imp 5123 89
imp 5124 1908
imp 5125 89
imp 287 5126
imp 5109 5127
imp 1873 5128
all 5129
all 5130
all 5131
* 1620 262
s 5133
= 703 5134
imp 5135 89
all 5136
imp 5137 89
* 1 5134
+ 5139 127
= 290 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5138 5145
imp 5146 89
= 250 1933
imp 5148 89
all 5149
imp 5150 89
+ 1938 112
= 17 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5151 5157
imp 5158 89
imp 5159 89
imp 5147 5160
imp 5161 89
imp 5162 89
imp 5132 5163
imp 5164 89
imp 5165 89
imp 248 5166
imp 5167 89
imp 5168 89
imp 5094 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
spec 5076 127 1387
* 51 255
s 5179
= 217 5180
imp 5181 89
all 5182
imp 5183 89
* 1 5180
+ 5185 51
= 262 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5184 5191
imp 5192 89
= 278 241
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
imp 239 5198
imp 5199 89
* 249 288
s 5201
= 169 5202
imp 5203 89
all 5204
imp 5205 89
* 1 5202
+ 5207 17
= 884 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5206 5213
imp 5214 89
= 290 280
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 277 5220
imp 5221 89
* 295 288
s 5223
= 1694 5224
imp 5225 89
all 5226
imp 5227 89
* 1 5224
+ 5229 1692
= 884 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5228 5235
imp 5236 89
= 290 1715
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 1714 5242
imp 5243 89
imp 5244 89
imp 5237 5245
imp 5246 89
imp 5222 5247
imp 5215 5248
imp 1688 5249
all 5250
all 5251
all 5252
* 991 255
s 5254
= 250 5255
imp 5256 89
all 5257
imp 5258 89
* 1 5255
+ 5260 112
= 262 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
= 169 1748
imp 5269 89
all 5270
imp 5271 89
+ 1753 17
= 278 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 89
imp 5268 5281
imp 5282 89
imp 5283 89
imp 5253 5284
imp 5285 89
imp 5286 89
imp 5200 5287
imp 5288 89
imp 5289 89
imp 5193 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
spec 5175 112 1387
* 51 278
s 5297
= 217 5298
imp 5299 89
all 5300
imp 5301 89
* 1 5298
+ 5303 51
= 255 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5302 5309
imp 5310 89
= 233 219
imp 5312 89
all 5313
imp 5314 89
+ 224 0
= 127 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
* 249 290
s 5324
= 169 5325
imp 5326 89
all 5327
imp 5328 89
* 1 5325
+ 5330 17
= 288 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5329 5336
imp 5337 89
= 7 257
imp 5339 89
all 5340
imp 5341 89
+ 263 5
= 262 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5342 5348
imp 5349 89
* 295 290
s 5351
= 1235 5352
imp 5353 89
all 5354
imp 5355 89
* 1 5352
+ 5357 1233
= 288 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5356 5363
imp 5364 89
= 1251 297
imp 5366 89
all 5367
imp 5368 89
+ 302 1249
= 262 5370
imp 5371 89
all 5372
imp 5373 89
imp 5374 89
imp 5369 5375
imp 5376 89
imp 5377 89
imp 5365 5378
imp 5379 89
imp 5350 5380
imp 5338 5381
imp 1228 5382
all 5383
all 5384
all 5385
* 1273 278
s 5387
= 169 5388
imp 5389 89
all 5390
imp 5391 89
* 1 5388
+ 5393 17
= 255 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5392 5399
imp 5400 89
imp 5401 4816
imp 5402 89
imp 5403 89
imp 5386 5404
imp 5405 89
imp 5406 89
imp 5323 5407
imp 5408 89
imp 5409 89
imp 5311 5410
imp 5411 89
spec 5293 17 1387
mp 5311 1387 1387
mp 5323 1387 1387
= 703 4566
imp 5416 89
all 5417
imp 5418 89
* 702 288
s 5420
= 250 5421
imp 5422 89
all 5423
imp 5424 89
* 1 5421
+ 5426 112
= 884 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 5425 5432
imp 5433 89
* 702 262
s 5435
= 7 5436
imp 5437 89
all 5438
imp 5439 89
* 1 5436
+ 5441 5
= 290 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5440 5447
imp 5448 89
* 112 1689
+ 5450 1691
s 5451
+ 5452 1
s 702
* 5454 288
s 5455
= 5453 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 5451
= 884 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
+ 112 1707
s 5470
+ 5471 1
* 5454 262
s 5473
= 5472 5474
imp 5475 89
all 5476
imp 5477 89
* 1 5474
+ 5479 5470
= 290 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5478 5485
imp 5486 89
imp 5487 89
imp 5469 5488
imp 5489 89
imp 5449 5490
imp 5434 5491
imp 5419 5492
= 951 4731
imp 5494 89
all 5495
imp 5496 89
* 704 884
s 5498
= 169 5499
imp 5500 89
all 5501
imp 5502 89
* 1 5499
+ 5504 17
= 891 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5503 5510
imp 5511 89
* 704 290
s 5513
= 7 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 5
= 288 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
s 704
* 5528 884
s 5529
= 1879 5530
imp 5531 89
all 5532
imp 5533 89
* 1 5530
+ 5535 1877
= 891 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5534 5541
imp 5542 89
* 5528 290
s 5544
= 1895 5545
imp 5546 89
all 5547
imp 5548 89
* 1 5545
+ 5550 1893
= 288 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5549 5556
imp 5557 89
imp 5558 89
imp 5543 5559
imp 5560 89
imp 5527 5561
imp 5512 5562
imp 5497 5563
all 5564
= 250 4882
imp 5566 89
all 5567
imp 5568 89
* 249 891
s 5570
= 169 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 17
= 889 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
= 7 5202
imp 5585 89
all 5586
imp 5587 89
+ 5207 5
= 884 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
* 295 891
s 5597
= 2021 5598
imp 5599 89
all 5600
imp 5601 89
* 1 5598
+ 5603 2019
= 889 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
= 2037 5224
imp 5612 89
all 5613
imp 5614 89
+ 5229 2035
= 884 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5615 5621
imp 5622 89
imp 5623 89
imp 5611 5624
imp 5625 89
imp 5596 5626
imp 5584 5627
imp 5569 5628
all 5629
all 5630
spec 5631 17 1387
spec 5565 5 5632
spec 5493 1 5633
+ 889 1
= 5635 1806
imp 5636 89
all 5637
imp 5638 89
= 703 1231
imp 5640 89
all 5641
imp 5642 89
+ 1231 1
= 5644 5
imp 5645 89
all 5646
imp 5647 89
= 703 5
imp 5649 89
all 5650
imp 5651 89
imp 5648 5652
imp 5643 5653
= 951 17
imp 5655 89
all 5656
imp 5657 89
= 951 5
imp 5659 89
all 5660
imp 5661 89
imp 108 5662
imp 5658 5663
all 5664
spec 125 168 1387
spec 5665 891 5666
spec 5654 1620 5667
mp 1228 5668 1387
spec 102 891 1387
mp 5639 5669 5670
mp 1810 5634 5671
mp 5338 5672 1387
mp 5350 5673 1387
intro 5674
intro 5675
intro 5676
gen 5677
gen 5678
gen 5679
mp 5386 1387 5680
mp 5401 1387 1387
mp 4815 5682 1387
intro 5683
mp 5403 5681 5684
intro 5685
mp 5406 5415 5686
intro 5687
mp 5409 5414 5688
intro 5689
mp 5412 5413 5690
intro 5691
mp 5295 5296 5692
intro 5693
mp 5177 5178 5694
intro 5695
mp 5078 5079 5696
intro 5697
mp 4620 1387 5698
* 1815 278
s 5700
= 1083 5701
imp 5702 89
all 5703
imp 5704 89
* 1 5701
+ 5706 1081
= 255 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 5705 5712
imp 5713 89
+ 1629 1
= 5715 5701
imp 5716 89
all 5717
imp 5718 89
+ 5706 290
= 255 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5719 5725
imp 5726 89
+ 1273 1
s 991
* 5729 255
s 5730
= 5728 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 288
= 262 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
= 7 5731
imp 5745 89
all 5746
imp 5747 89
+ 5736 5
= 262 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
= 290 1
imp 5756 5757
imp 5744 5758
s 1620
* 5760 262
s 5761
= 169 5762
imp 5763 89
all 5764
imp 5765 89
* 1 5762
+ 5767 17
= 290 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5766 5773
imp 5774 89
= 7 5762
imp 5776 89
all 5777
imp 5778 89
+ 5767 5
= 290 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
imp 5787 104
imp 5775 5788
all 5789
= 7 5325
imp 5791 89
all 5792
imp 5793 89
+ 5330 5
= 288 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
imp 5802 104
imp 5338 5803
all 5804
all 5805
= 884 605
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 604 5811
imp 5812 89
= 884 280
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 277 5818
imp 5819 89
imp 5820 104
imp 5813 5821
all 5822
all 5823
all 5824
spec 759 278 1387
spec 5825 127 5826
spec 5806 1629 5827
spec 5790 262 5828
spec 5759 4622 5829
mp 5727 5830 1387
= 1099 1817
imp 5832 89
all 5833
imp 5834 89
+ 1822 1097
= 127 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 89
imp 5714 5844
= 5728 1273
imp 5846 89
all 5847
imp 5848 89
+ 991 1
= 5850 991
imp 5851 89
all 5852
imp 5853 89
* 991 127
s 5855
= 7 5856
imp 5857 89
all 5858
imp 5859 89
* 1 5856
+ 5861 5
= 278 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
* 112 889
+ 5870 892
s 5871
+ 5872 1
= 5873 5731
imp 5874 89
all 5875
imp 5876 89
+ 5736 5871
= 262 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
+ 112 908
s 5886
+ 5887 1
* 5729 127
s 5889
= 5888 5890
imp 5891 89
all 5892
imp 5893 89
* 1 5890
+ 5895 5886
= 278 5896
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 5894 5901
imp 5902 89
imp 5903 89
imp 5885 5904
imp 5905 89
imp 5869 5906
imp 5268 5907
imp 5854 5908
+ 1620 1
= 5910 1620
imp 5911 89
all 5912
imp 5913 89
= 169 5134
imp 5915 89
all 5916
imp 5917 89
+ 5139 17
= 290 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5918 5924
imp 5925 89
* 1620 278
s 5927
= 7 5928
imp 5929 89
all 5930
imp 5931 89
* 1 5928
+ 5933 5
= 255 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5932 5939
imp 5940 89
= 1453 5762
imp 5942 89
all 5943
imp 5944 89
+ 5767 1451
= 290 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5945 5951
imp 5952 89
* 5760 278
s 5954
= 1469 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 1467
= 255 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 5968 89
imp 5953 5969
imp 5970 89
imp 5941 5971
imp 5926 5972
imp 5914 5973
all 5974
imp 1810 5382
all 5976
all 5977
spec 5978 290 1387
spec 5975 5 5979
spec 5909 1 5980
spec 92 1629 1387
mp 5849 5981 5982
mp 5401 5983 1387
mp 4815 5984 1387
mp 5714 1387 1387
intro 5986
intro 5987
mp 5845 5985 5988
intro 5989
dne 5990
mp 5714 5831 5991
mp 4623 1387 5992
= 1409 1817
imp 5994 89
all 5995
imp 5996 89
+ 1822 262
= 127 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
imp 5997 6003
imp 6004 89
= 5715 5890
imp 6006 89
all 6007
imp 6008 89
+ 5895 290
= 278 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6009 6015
imp 6016 89
= 7 5890
imp 6018 89
all 6019
imp 6020 89
+ 5895 5
= 278 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
= 262 1
imp 6029 6030
imp 6017 6031
= 169 5955
imp 6033 89
all 6034
imp 6035 89
+ 5960 17
= 255 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6036 6042
imp 6043 89
= 7 5955
imp 6045 89
all 6046
imp 6047 89
+ 5960 5
= 255 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
imp 6056 104
imp 6044 6057
all 6058
imp 5350 104
imp 271 6060
all 6061
all 6062
= 290 605
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 604 6068
imp 6069 89
imp 5222 104
imp 6070 6071
all 6072
all 6073
all 6074
spec 759 112 1387
spec 6075 17 6076
spec 6063 1629 6077
spec 6059 255 6078
spec 6032 2209 6079
mp 6005 6080 1387
mp 5843 1387 1387
intro 6082
intro 6083
mp 5845 5985 6084
intro 6085
dne 6086
mp 5843 6081 6087
mp 4624 5993 6088
intro 6089
mp 4627 5699 6090
intro 6091
mp 4630 5004 6092
intro 6093
mp 5002 5003 6094
intro 6095
mp 4954 1387 6096
intro 6097
gen 6098
mp 4817 4834 6099
intro 6100
dne 6101
mp 4803 1387 6102
intro 6103
gen 6104
mp 4653 4683 6105
intro 6106
dne 6107
intro 6108
mp 1200 1387 1387
intro 6110
intro 6111
mp 1202 1387 6112
intro 6113
dne 6114
mp 1200 6109 6115
intro 6116
mp 1188 1387 1387
intro 6118
intro 6119
mp 1202 1387 6120
intro 6121
dne 6122
mp 1188 6117 6123
intro 6124
mp 1203 1387 1387
intro 6126
intro 6127
mp 1205 1387 6128
intro 6129
dne 6130
mp 1203 6125 6131
intro 6132
mp 999 1387 1387
intro 6134
intro 6135
mp 1205 1387 6136
intro 6137
dne 6138
mp 999 6133 6139
intro 6140
mp 1206 1387 1387
intro 6142
intro 6143
mp 1208 1387 6144
intro 6145
dne 6146
mp 1206 6141 6147
intro 6148
mp 248 1387 1387
intro 6150
intro 6151
mp 1208 1387 6152
intro 6153
dne 6154
mp 248 6149 6155
intro 6156
mp 1209 1387 1387
intro 6158
intro 6159
mp 1211 1387 6160
intro 6161
dne 6162
mp 1209 6157 6163
intro 6164
mp 232 1387 1387
intro 6166
intro 6167
mp 1211 1387 6168
intro 6169
dne 6170
mp 232 6165 6171
intro 6172
mp 1212 6173 1387
mp 4636 1387 6174
intro 6175
gen 6176
mp 1214 1387 6177
intro 6178
dne 6179
mp 4537 1387 6180
intro 6181
gen 6182
mp 1217 1387 6183
intro 6184
dne 6185
mp 4461 1387 6186
intro 6187
gen 6188
mp 1220 1387 6189
intro 6190
dne 6191
mp 4447 1387 6192
intro 6193
gen 6194
mp 1223 1387 6195
intro 6196
dne 6197
intro 6198
gen 6199
gen 6200
gen 6201
gen 6202
gen 6203
mp 1352 4434 6204
intro 6205
= 5 0
imp 6207 89
imp 1445 6208
imp 6209 89
= 112 51
= 17 0
imp 6212 89
imp 6211 6213
imp 6214 89
= 127 51
= 112 0
imp 6217 89
imp 6216 6218
imp 6219 89
= 278 51
= 127 0
imp 6222 89
imp 6221 6223
imp 6224 89
* 51 127
s 6226
= 1409 6227
imp 6228 89
all 6229
imp 6230 89
* 1 6227
+ 6232 262
= 278 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6231 6238
imp 6239 89
= 7 6227
imp 6241 89
all 6242
imp 6243 89
+ 6232 5
= 278 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6244 6250
imp 6251 89
= 255 1
imp 6252 6253
imp 6240 6254
= 169 5298
imp 6256 89
all 6257
imp 6258 89
+ 5303 17
= 255 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6259 6265
imp 6266 89
= 7 5298
imp 6268 89
all 6269
imp 6270 89
+ 5303 5
= 255 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 6279 104
imp 6267 6280
all 6281
spec 6063 0 6077
spec 6282 278 6283
spec 6255 51 6284
mp 1132 6285 1387
mp 232 6286 1387
mp 6221 1387 6287
* 51 17
s 6289
= 934 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 255
= 112 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
= 7 6290
imp 6304 89
all 6305
imp 6306 89
+ 6295 5
= 112 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6307 6313
imp 6314 89
= 278 1
imp 6315 6316
imp 6303 6317
= 169 219
imp 6319 89
all 6320
imp 6321 89
+ 224 17
= 127 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6322 6328
imp 6329 89
= 7 219
imp 6331 89
all 6332
imp 6333 89
+ 224 5
= 127 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6334 6340
imp 6341 89
imp 6342 104
imp 6330 6343
all 6344
= 255 605
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 604 6350
imp 6351 89
= 255 280
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 277 6357
imp 6358 89
imp 6359 104
imp 6352 6360
all 6361
all 6362
all 6363
spec 759 5 1387
spec 6364 1 6365
spec 757 0 6366
spec 6345 127 6367
spec 6318 0 6368
mp 1144 6369 1387
mp 248 6370 1387
mp 6222 6288 6371
intro 6372
intro 6373
mp 1144 1387 1387
intro 6375
intro 6376
mp 1146 1387 6377
intro 6378
dne 6379
mp 1144 6374 6380
intro 6381
mp 1132 1387 1387
intro 6383
intro 6384
mp 1146 1387 6385
intro 6386
dne 6387
mp 1132 6382 6388
intro 6389
mp 1147 1387 1387
intro 6391
intro 6392
mp 1149 1387 6393
intro 6394
dne 6395
mp 1147 6390 6396
intro 6397
mp 1120 1387 1387
intro 6399
intro 6400
mp 1149 1387 6401
intro 6402
dne 6403
mp 1120 6398 6404
intro 6405
mp 1150 1387 1387
intro 6407
intro 6408
mp 1152 1387 6409
intro 6410
dne 6411
mp 1150 6406 6412
intro 6413
mp 1152 1387 6152
intro 6415
dne 6416
mp 248 6414 6417
intro 6418
mp 1153 1387 1387
intro 6420
intro 6421
mp 1155 1387 6422
intro 6423
dne 6424
mp 1153 6419 6425
intro 6426
mp 1155 1387 6168
intro 6428
dne 6429
mp 232 6427 6430
intro 6431
mp 1156 6432 1387
mp 6225 1387 6433
intro 6434
gen 6435
mp 1158 1387 6436
intro 6437
dne 6438
mp 6220 1387 6439
intro 6440
gen 6441
mp 1161 1387 6442
intro 6443
dne 6444
mp 6215 1387 6445
intro 6446
gen 6447
mp 1164 1387 6448
intro 6449
dne 6450
mp 6210 1387 6451
intro 6452
gen 6453
mp 1167 1387 6454
intro 6455
dne 6456
intro 6457
gen 6458
gen 6459
gen 6460
gen 6461
mp 1176 6206 6462
intro 6463
imp 1224 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 1075 6470
all 6471
imp 1168 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
ind 1075
* 17 884
* 288 5
+ 6480 6481
s 6482
+ 6483 1
= 6484 297
imp 6485 89
all 6486
imp 6487 89
+ 302 6482
= 262 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
+ 17 2205
s 6497
+ 6498 1
= 6499 316
imp 6500 89
all 6501
imp 6502 89
+ 321 6497
= 278 6504
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 6503 6509
imp 6510 89
imp 6511 89
imp 6496 6512
imp 6513 89
imp 287 6514
imp 271 6515
imp 254 6516
all 6517
all 6518
all 6519
imp 232 1145
imp 6521 89
imp 6522 89
imp 6520 6523
imp 6524 89
imp 6525 89
imp 248 6526
imp 6527 89
imp 6528 89
imp 232 6529
imp 6530 89
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
spec 6476 51 1387
spec 6544 0 1387
+ 6480 291
s 6549
+ 6550 1
= 6551 297
imp 6552 89
all 6553
imp 6554 89
+ 302 6549
= 262 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6555 6561
imp 6562 89
imp 6563 6512
imp 6564 89
imp 287 6565
imp 271 6566
imp 254 6567
all 6568
all 6569
all 6570
imp 6571 342
imp 6572 89
imp 6573 89
imp 248 6574
imp 6575 89
imp 6576 89
imp 232 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
spec 363 5 1387
spec 6591 1 6592
mp 362 6548 6593
intro 6594
mp 6546 6547 6595
intro 6596
mp 6478 6479 6597
= 934 1632
imp 6599 89
all 6600
imp 6601 89
+ 1637 255
= 127 6603
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
imp 6602 6608
imp 6609 89
imp 6610 1661
imp 6611 89
imp 6612 89
imp 1628 6613
imp 6614 89
imp 6615 89
imp 248 6616
imp 6617 89
imp 6618 89
imp 232 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 1869 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
* 262 884
* 288 255
+ 6646 6647
s 6648
+ 6649 1
= 6650 1632
imp 6651 89
all 6652
imp 6653 89
+ 1637 6648
= 127 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
imp 6662 1661
imp 6663 89
imp 6664 89
imp 1628 6665
imp 6666 89
imp 6667 89
imp 248 6668
imp 6669 89
imp 6670 89
imp 232 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
+ 2453 386
spec 6643 6689 1387
+ 5 2677
spec 6686 6691 1387
= 250 891
imp 6693 89
all 6694
imp 6695 89
imp 6696 1486
all 6697
all 6698
all 6699
* 1629 112
s 6701
= 1409 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 262
= 127 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
* 1629 5
s 6716
= 951 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 278
= 17 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
imp 6730 89
imp 6715 6731
imp 6732 89
imp 6733 89
imp 6700 6734
imp 6735 89
imp 6736 89
imp 248 6737
imp 6738 89
imp 6739 89
imp 232 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
* 288 278
+ 6646 6755
s 6756
+ 6757 1
= 6758 1632
imp 6759 89
all 6760
imp 6761 89
+ 1637 6756
= 127 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
* 278 884
+ 262 6771
s 6772
+ 6773 1
= 6774 1647
imp 6775 89
all 6776
imp 6777 89
+ 1652 6772
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6778 6784
imp 6785 89
imp 6786 89
imp 6770 6787
imp 6788 89
imp 6789 89
imp 1628 6790
imp 6791 89
imp 6792 89
imp 248 6793
imp 6794 89
imp 6795 89
imp 232 6796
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
imp 6807 89
all 6808
imp 6809 89
imp 6754 6810
* 255 891
* 884 278
+ 6812 6813
s 6814
+ 6815 1
= 6816 1817
imp 6817 89
all 6818
imp 6819 89
+ 1822 6814
= 127 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
* 278 891
+ 255 6829
s 6830
+ 6831 1
= 6832 1832
imp 6833 89
all 6834
imp 6835 89
+ 1837 6830
= 17 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6836 6842
imp 6843 89
imp 6844 89
imp 6828 6845
imp 6846 89
imp 6847 89
imp 1814 6848
imp 6849 89
imp 6850 89
imp 248 6851
imp 6852 89
imp 6853 89
imp 232 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 1327 6868
all 6869
imp 888 1727
all 6871
all 6872
all 6873
imp 6874 970
imp 6875 89
imp 6876 89
imp 248 6877
imp 6878 89
imp 6879 89
imp 232 6880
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
* 255 889
* 891 278
+ 6895 6896
s 6897
+ 6898 1
= 6899 1007
imp 6900 89
all 6901
imp 6902 89
+ 1012 6897
= 127 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
* 278 889
+ 255 6912
s 6913
+ 6914 1
= 6915 1026
imp 6916 89
all 6917
imp 6918 89
+ 1031 6913
= 17 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6919 6925
imp 6926 89
imp 6927 89
imp 6911 6928
imp 6929 89
imp 6930 89
imp 1995 6931
imp 6932 89
imp 6933 89
imp 248 6934
imp 6935 89
imp 6936 89
imp 232 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6894 6951
all 6952
all 6953
imp 888 2118
all 6955
all 6956
all 6957
imp 6958 970
imp 6959 89
imp 6960 89
imp 248 6961
imp 6962 89
imp 6963 89
imp 232 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
* 255 1231
+ 6979 1001
s 6980
+ 6981 1
= 6982 1007
imp 6983 89
all 6984
imp 6985 89
+ 1012 6980
= 127 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6986 6992
imp 6993 89
* 278 1231
+ 255 6995
s 6996
+ 6997 1
= 6998 1026
imp 6999 89
all 7000
imp 7001 89
+ 1031 6996
= 17 7003
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 7002 7008
imp 7009 89
imp 7010 89
imp 6994 7011
imp 7012 89
imp 7013 89
imp 2122 7014
imp 7015 89
imp 7016 89
imp 248 7017
imp 7018 89
imp 7019 89
imp 232 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 6978 7034
all 7035
all 7036
all 7037
spec 1068 127 1387
spec 7038 112 7039
spec 6954 17 7040
spec 6870 5 7041
spec 6811 1 7042
mp 990 7043 1387
mp 1063 6692 7044
intro 7045
mp 6688 6690 7046
intro 7047
mp 6645 1387 7048
intro 7049
gen 7050
mp 1071 1387 7051
intro 7052
dne 7053
mp 6639 1387 7054
intro 7055
gen 7056
mp 1074 1387 7057
intro 7058
dne 7059
intro 7060
gen 7061
mp 6472 6598 7062
gen 7063
gen 7064
mp 1078 6464 7065
intro 7066
* 255 884
+ 262 7068
s 7069
+ 7070 1
= 7071 1647
imp 7072 89
all 7073
imp 7074 89
+ 1652 7069
= 17 7076
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 7075 7081
imp 7082 89
imp 7083 89
imp 6662 7084
imp 7085 89
imp 7086 89
imp 1628 7087
imp 7088 89
imp 7089 89
imp 248 7090
imp 7091 89
imp 7092 89
imp 232 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
* 290 891
* 884 262
+ 7108 7109
s 7110
+ 7111 1
= 7112 1817
imp 7113 89
all 7114
imp 7115 89
+ 1822 7110
= 127 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7116 7122
imp 7123 89
* 262 891
+ 290 7125
s 7126
+ 7127 1
= 7128 1832
imp 7129 89
all 7130
imp 7131 89
+ 1837 7126
= 17 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7140 89
imp 7124 7141
imp 7142 89
imp 7143 89
imp 1814 7144
imp 7145 89
imp 7146 89
imp 248 7147
imp 7148 89
imp 7149 89
imp 232 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
= 250 4566
imp 7165 89
all 7166
imp 7167 89
imp 7168 1727
all 7169
all 7170
all 7171
* 288 889
* 891 290
+ 7173 7174
s 7175
+ 7176 1
* 5729 112
s 7178
= 7177 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 7175
= 127 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
* 290 889
+ 288 7193
s 7194
+ 7195 1
* 5729 5
s 7197
= 7196 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 7194
= 17 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
imp 7211 89
imp 7192 7212
imp 7213 89
imp 7214 89
imp 7172 7215
imp 7216 89
imp 7217 89
imp 248 7218
imp 7219 89
imp 7220 89
imp 232 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
= 250 4731
imp 7236 89
all 7237
imp 7238 89
imp 7239 1912
all 7240
all 7241
all 7242
* 884 1231
* 889 288
+ 7244 7245
s 7246
+ 7247 1
* 5760 112
s 7249
= 7248 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 7246
= 127 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
* 288 1231
+ 884 7264
s 7265
+ 7266 1
* 5760 5
s 7268
= 7267 7269
imp 7270 89
all 7271
imp 7272 89
* 1 7269
+ 7274 7265
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7273 7280
imp 7281 89
imp 7282 89
imp 7263 7283
imp 7284 89
imp 7285 89
imp 7243 7286
imp 7287 89
imp 7288 89
imp 248 7289
imp 7290 89
imp 7291 89
imp 232 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
= 7112 1832
imp 7307 89
all 7308
imp 7309 89
+ 1837 7110
= 17 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7310 7316
imp 7317 89
= 169 1620
imp 7319 89
all 7320
imp 7321 89
imp 7322 827
all 7323
all 7324
imp 7325 89
imp 7318 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
= 250 7198
imp 7334 89
all 7335
imp 7336 89
+ 7203 112
= 17 7338
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
= 169 1806
imp 7346 89
all 7347
imp 7348 89
imp 858 472
imp 7349 7350
all 7351
all 7352
imp 7353 89
imp 7345 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
* 278 290
* 262 127
+ 7363 7364
* 168 288
s 7366
= 7 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 5
= 884 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
imp 7380 472
imp 811 7381
all 7382
all 7383
imp 7384 89
imp 807 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
all 7393
= 891 819
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 817 7399
imp 7400 89
imp 7401 472
imp 811 7402
all 7403
all 7404
imp 7405 89
imp 807 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
all 7414
all 7415
spec 842 112 1387
spec 7416 17 7417
spec 7394 933 7418
spec 7362 7365 7419
imp 5569 2054
all 7421
all 7422
all 7423
* 891 1229
* 1231 884
+ 7425 7426
s 7427
+ 7428 1
s 1806
* 7430 112
s 7431
= 7429 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 7427
= 127 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
* 884 1229
+ 891 7446
s 7447
+ 7448 1
* 7430 5
s 7450
= 7449 7451
imp 7452 89
all 7453
imp 7454 89
* 1 7451
+ 7456 7447
= 17 7457
imp 7458 89
all 7459
imp 7460 89
imp 7461 89
imp 7455 7462
imp 7463 89
imp 7464 89
imp 7445 7465
imp 7466 89
imp 7467 89
imp 7424 7468
imp 7469 89
imp 7470 89
imp 248 7471
imp 7472 89
imp 7473 89
imp 232 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
s 1874
= 250 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 4561
all 7494
all 7495
all 7496
* 889 1689
* 1229 891
+ 7498 7499
s 7500
+ 7501 1
s 4566
* 7503 112
s 7504
= 7502 7505
imp 7506 89
all 7507
imp 7508 89
* 1 7505
+ 7510 7500
= 127 7511
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 7509 7516
imp 7517 89
* 891 1689
+ 889 7519
s 7520
+ 7521 1
* 7503 5
s 7523
= 7522 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 7520
= 17 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
imp 7537 89
imp 7518 7538
imp 7539 89
imp 7540 89
imp 7497 7541
imp 7542 89
imp 7543 89
imp 248 7544
imp 7545 89
imp 7546 89
imp 232 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
= 169 4566
imp 7562 89
all 7563
imp 7564 89
imp 7565 827
all 7566
all 7567
imp 7568 89
imp 7282 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
= 250 7451
imp 7577 89
all 7578
imp 7579 89
+ 7456 112
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
= 169 4731
imp 7589 89
all 7590
imp 7591 89
imp 7592 7350
all 7593
all 7594
imp 7595 89
imp 7588 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
spec 7394 1629 7418
spec 7604 7069 7605
s 2016
= 250 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 4726
all 7612
all 7613
all 7614
* 1231 1874
* 1689 889
+ 7616 7617
s 7618
+ 7619 1
s 4731
* 7621 112
s 7622
= 7620 7623
imp 7624 89
all 7625
imp 7626 89
* 1 7623
+ 7628 7618
= 127 7629
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
* 889 1874
+ 1231 7637
s 7638
+ 7639 1
* 7621 5
s 7641
= 7640 7642
imp 7643 89
all 7644
imp 7645 89
* 1 7642
+ 7647 7638
= 17 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7646 7653
imp 7654 89
imp 7655 89
imp 7636 7656
imp 7657 89
imp 7658 89
imp 7615 7659
imp 7660 89
imp 7661 89
imp 248 7662
imp 7663 89
imp 7664 89
imp 232 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
s 2143
= 250 7680
imp 7681 89
all 7682
imp 7683 89
imp 7684 4877
all 7685
all 7686
all 7687
* 1229 2016
* 1874 1231
+ 7689 7690
s 7691
+ 7692 1
s 4882
* 7694 112
s 7695
= 7693 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 7691
= 127 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
* 1231 2016
+ 1229 7710
s 7711
+ 7712 1
* 7694 5
s 7714
= 7713 7715
imp 7716 89
all 7717
imp 7718 89
* 1 7715
+ 7720 7711
= 17 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
imp 7728 89
imp 7709 7729
imp 7730 89
imp 7731 89
imp 7688 7732
imp 7733 89
imp 7734 89
imp 248 7735
imp 7736 89
imp 7737 89
imp 232 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
= 262 225
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 223 7757
imp 7758 89
= 884 264
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 261 7764
imp 7765 89
= 884 4698
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 4697 7771
imp 7772 89
imp 7773 4722
imp 7774 89
imp 287 7775
imp 7766 7776
imp 7611 7777
all 7778
all 7779
all 7780
= 262 7629
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7627 7786
imp 7787 89
imp 7788 7656
imp 7789 89
imp 7790 89
imp 7781 7791
imp 7792 89
imp 7793 89
imp 248 7794
imp 7795 89
imp 7796 89
imp 7759 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
spec 7750 112 1387
= 4545 5352
imp 7810 89
all 7811
imp 7812 89
+ 5357 4543
= 288 7814
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
imp 7813 7819
imp 7820 89
imp 7821 2176
imp 7822 89
imp 287 7823
imp 5338 7824
imp 7493 7825
all 7826
all 7827
all 7828
* 7503 278
s 7830
= 7502 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 7500
= 255 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
imp 7844 7538
imp 7845 89
imp 7846 89
imp 7829 7847
imp 7848 89
imp 7849 89
imp 248 7850
imp 7851 89
imp 7852 89
imp 5311 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
spec 7806 17 1387
= 217 6227
imp 7863 89
all 7864
imp 7865 89
+ 6232 51
= 278 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
= 112 241
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 239 7879
imp 7880 89
* 249 262
s 7882
= 169 7883
imp 7884 89
all 7885
imp 7886 89
* 1 7883
+ 7888 17
= 290 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7887 7894
imp 7895 89
* 295 262
s 7897
= 2021 7898
imp 7899 89
all 7900
imp 7901 89
* 1 7898
+ 7903 2019
= 290 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7902 7909
imp 7910 89
= 255 2042
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 2041 7916
imp 7917 89
imp 7918 89
imp 7911 7919
imp 7920 89
imp 6359 7921
imp 7896 7922
imp 5569 7923
all 7924
all 7925
all 7926
* 7430 127
s 7928
= 7429 7929
imp 7930 89
all 7931
imp 7932 89
* 1 7929
+ 7934 7427
= 278 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7933 7940
imp 7941 89
= 112 7457
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7455 7947
imp 7948 89
imp 7949 89
imp 7942 7950
imp 7951 89
imp 7952 89
imp 7927 7953
imp 7954 89
imp 7955 89
imp 7881 7956
imp 7957 89
imp 7958 89
imp 7874 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
spec 7859 5 1387
spec 7962 1 1387
= 233 1620
imp 7967 89
all 7968
imp 7969 89
= 233 1806
imp 7971 89
all 7972
imp 7973 89
* 51 290
s 7975
= 7 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 5
= 288 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
imp 7989 6252
imp 7974 7990
imp 7380 4666
imp 7565 7992
all 7993
spec 7994 0 1387
spec 7991 51 7995
spec 368 884 1387
mp 7970 7996 7997
mp 5094 7998 1387
mp 232 1387 7999
= 233 5298
imp 8001 89
all 8002
imp 8003 89
+ 5303 0
= 255 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
= 7 5180
imp 8013 89
all 8014
imp 8015 89
+ 5185 5
= 262 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8016 8022
imp 8023 89
imp 8024 6315
imp 7974 8025
spec 7567 0 1387
spec 8026 0 8027
mp 7970 8028 7997
mp 8012 8029 1387
mp 248 1387 8030
= 17 1231
imp 8032 89
+ 295 1
= 8034 4731
imp 8035 89
all 8036
imp 8037 89
+ 5454 1
= 8039 4882
imp 8040 89
all 8041
imp 8042 89
* 5454 891
s 8044
= 7 8045
imp 8046 89
all 8047
imp 8048 89
* 1 8045
+ 8050 5
= 889 8051
imp 8052 89
all 8053
imp 8054 89
imp 8055 89
imp 8049 8056
imp 8057 89
= 7 5474
imp 8059 89
all 8060
imp 8061 89
+ 5479 5
= 290 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 8062 8068
imp 8069 89
imp 8058 8070
imp 8043 8071
* 1229 1
+ 1707 8073
= 169 7489
imp 8075 89
all 8076
imp 8077 89
* 168 889
s 8079
= 7 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 5
= 1231 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
imp 8093 858
imp 8078 8094
all 8095
spec 8096 168 1387
spec 8072 8074 8097
= 8039 6
imp 8099 89
all 8100
imp 8101 89
imp 5652 8102
spec 175 168 1387
spec 8103 1231 8104
mp 1873 8105 1387
mp 8038 8098 8106
= 1895 5352
imp 8108 89
all 8109
imp 8110 89
+ 5357 1893
= 288 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8111 8117
imp 8118 89
imp 8119 89
imp 5124 8120
= 703 1689
imp 8122 89
all 8123
imp 8124 89
* 702 891
s 8126
= 250 8127
imp 8128 89
all 8129
imp 8130 89
* 1 8127
+ 8132 112
= 889 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8131 8138
imp 8139 89
= 7 5421
imp 8141 89
all 8142
imp 8143 89
+ 5426 5
= 884 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8144 8150
imp 8151 89
* 112 2016
+ 8153 2018
s 8154
+ 8155 1
= 8156 8045
imp 8157 89
all 8158
imp 8159 89
+ 8050 8154
= 889 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8160 8166
imp 8167 89
+ 112 2034
s 8169
+ 8170 1
= 8171 5456
imp 8172 89
all 8173
imp 8174 89
+ 5461 8169
= 884 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8175 8181
imp 8182 89
imp 8183 89
imp 8168 8184
imp 8185 89
imp 8152 8186
imp 8140 8187
imp 8125 8188
= 951 1874
imp 8190 89
all 8191
imp 8192 89
* 704 889
s 8194
= 169 8195
imp 8196 89
all 8197
imp 8198 89
* 1 8195
+ 8200 17
= 1231 8201
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 8199 8206
imp 8207 89
= 7 5499
imp 8209 89
all 8210
imp 8211 89
+ 5504 5
= 891 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8212 8218
imp 8219 89
* 5528 889
s 8221
= 4545 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 4543
= 1231 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
= 2163 5530
imp 8236 89
all 8237
imp 8238 89
+ 5535 2161
= 891 8240
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 8239 8245
imp 8246 89
imp 8247 89
imp 8235 8248
imp 8249 89
imp 8220 8250
imp 8208 8251
imp 8193 8252
all 8253
* 249 1231
s 8255
= 169 8256
imp 8257 89
all 8258
imp 8259 89
* 1 8256
+ 8261 17
= 1229 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 8260 8267
imp 8268 89
= 7 5571
imp 8270 89
all 8271
imp 8272 89
+ 5576 5
= 889 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
imp 8273 8279
imp 8280 89
* 295 1231
s 8282
= 4693 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 4691
= 1229 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
= 4709 5598
imp 8297 89
all 8298
imp 8299 89
+ 5603 4707
= 889 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
imp 8296 8309
imp 8310 89
imp 8281 8311
imp 8269 8312
imp 4687 8313
all 8314
all 8315
spec 8316 17 1387
spec 8254 5 8317
spec 8189 1 8318
mp 1873 8319 1387
all 8096
= 169 7607
imp 8322 89
all 8323
imp 8324 89
* 168 1231
s 8326
= 7 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 5
= 1229 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
imp 8340 7380
imp 8325 8341
all 8342
all 8343
= 703 4882
imp 8345 89
all 8346
imp 8347 89
= 7 8127
imp 8349 89
all 8350
imp 8351 89
+ 8132 5
= 889 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8352 8358
imp 8359 89
imp 5449 8360
imp 8348 8361
imp 8344 8362
= 169 7680
imp 8364 89
all 8365
imp 8366 89
* 168 1229
s 8368
= 7 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 5
= 1689 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
* 168 884
s 8383
= 7 8384
imp 8385 89
all 8386
imp 8387 89
* 1 8384
+ 8389 5
= 891 8390
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 8388 8395
imp 8396 89
imp 8382 8397
imp 8367 8398
all 8399
all 8400
imp 858 8093
imp 8078 8402
imp 8401 8403
all 8404
* 168 1689
s 8406
= 7 8407
imp 8408 89
all 8409
imp 8410 89
* 1 8407
+ 8412 5
= 1874 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8411 8418
imp 8419 89
* 168 891
s 8421
= 7 8422
imp 8423 89
all 8424
imp 8425 89
* 1 8422
+ 8427 5
= 889 8428
imp 8429 89
all 8430
imp 8431 89
imp 8432 89
imp 8426 8433
imp 8434 89
imp 8420 8435
imp 654 8436
all 8437
all 8438
imp 7380 8340
imp 866 8440
imp 8439 8441
all 8442
all 8443
* 168 1874
s 8445
= 7 8446
imp 8447 89
all 8448
imp 8449 89
* 1 8446
+ 8451 5
= 2016 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
= 1231 662
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 660 8464
imp 8465 89
imp 8459 8466
imp 654 8467
all 8468
all 8469
= 891 772
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 770 8475
imp 8476 89
imp 8477 8382
imp 866 8478
imp 8470 8479
all 8480
all 8481
all 8482
* 168 2016
s 8484
= 7 8485
imp 8486 89
all 8487
imp 8488 89
* 1 8485
+ 8490 5
= 2143 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8489 8496
imp 8497 89
imp 8498 669
imp 654 8499
all 8500
all 8501
imp 873 8420
imp 866 8503
imp 8502 8504
all 8505
all 8506
all 8507
all 8508
= 4688 851
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 849 8514
imp 8515 89
imp 8516 669
imp 654 8517
all 8518
all 8519
= 2016 662
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 660 8525
imp 8526 89
imp 873 8527
imp 866 8528
imp 8520 8529
all 8530
all 8531
all 8532
all 8533
all 8534
spec 882 884 1387
spec 8535 288 8536
spec 8509 255 8537
spec 8483 278 8538
spec 8444 4566 8539
spec 8405 17 8540
spec 8363 5 8541
mp 8321 8542 1387
mp 7239 8543 1387
mp 271 8544 1387
mp 5109 8320 8545
imp 8397 669
imp 8078 8547
all 8548
all 8549
imp 8435 826
imp 8325 8551
all 8552
all 8553
* 702 278
s 8555
= 7 8556
imp 8557 89
all 8558
imp 8559 89
* 1 8556
+ 8561 5
= 255 8562
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
imp 8560 8567
imp 8568 89
imp 8569 8152
imp 8348 8570
imp 8554 8571
imp 8367 8094
all 8573
all 8574
imp 669 8397
imp 8078 8576
imp 8575 8577
all 8578
imp 654 8341
all 8580
all 8581
imp 826 8435
imp 866 8583
imp 8582 8584
all 8585
all 8586
= 891 662
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 660 8592
imp 8593 89
imp 8382 8594
imp 654 8595
all 8596
all 8597
= 288 772
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 770 8603
imp 8604 89
imp 8605 8093
imp 866 8606
imp 8598 8607
all 8608
all 8609
all 8610
imp 8420 669
imp 654 8612
all 8613
all 8614
imp 873 8340
imp 866 8616
imp 8615 8617
all 8618
all 8619
all 8620
all 8621
= 2016 851
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 849 8627
imp 8628 89
imp 8629 669
imp 654 8630
all 8631
all 8632
= 1689 662
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 660 8638
imp 8639 89
imp 873 8640
imp 866 8641
imp 8633 8642
all 8643
all 8644
all 8645
all 8646
all 8647
spec 882 290 1387
spec 8648 262 8649
spec 8622 127 8650
spec 8611 112 8651
spec 8587 4566 8652
spec 8579 17 8653
spec 8572 1 8654
mp 8550 8655 1387
mp 7239 8656 1387
mp 287 8657 1387
mp 5802 8546 8658
mp 5124 1387 1387
intro 8660
intro 8661
mp 8121 8659 8662
intro 8663
dne 8664
mp 5124 8107 8665
mp 1891 1387 8666
= 7 5456
imp 8668 89
all 8669
imp 8670 89
+ 5461 5
= 884 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8671 8677
imp 8678 89
* 5454 278
s 8680
= 7 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 5
= 255 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
imp 8679 8694
imp 8043 8695
* 1 1689
+ 5 8697
spec 8549 168 1387
spec 8696 8698 8699
mp 8038 8700 8106
mp 8119 1387 1387
intro 8702
intro 8703
mp 8121 8659 8704
intro 8705
dne 8706
mp 8119 8701 8707
mp 1907 8667 8708
intro 8709
intro 8710
= 113 1229
imp 8712 89
all 8713
imp 8714 89
= 112 1
imp 8716 89
imp 8717 5652
imp 764 8718
spec 210 17 1387
spec 8719 1231 8720
= 703 6
imp 8722 89
all 8723
imp 8724 89
imp 8725 764
spec 400 17 1387
spec 8726 1231 8727
mp 7239 8728 1387
mp 8715 8721 8729
mp 8033 8730 1387
mp 1873 8711 8731
mp 1910 1387 8732
intro 8733
* 1874 17
+ 8153 8735
s 8736
+ 8737 1
s 6
* 8739 262
s 8740
= 8738 8741
imp 8742 89
all 8743
imp 8744 89
* 1 8741
+ 8746 8736
= 290 8747
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8745 8752
imp 8753 89
+ 112 2017
s 8755
+ 8756 1
* 8739 278
s 8758
= 8757 8759
imp 8760 89
all 8761
imp 8762 89
* 1 8759
+ 8764 8755
= 255 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
imp 8763 8770
imp 8771 89
imp 8772 89
imp 8754 8773
imp 8774 89
subst 2254 17 1231 1387 2256
+ 2034 8735
s 8777
+ 8778 1
* 7694 262
s 8780
= 8779 8781
imp 8782 89
all 8783
imp 8784 89
* 1 8781
+ 8786 8777
= 290 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
imp 8785 8792
imp 8793 89
+ 5 2017
s 8795
+ 8796 1
* 7694 278
s 8798
= 8797 8799
imp 8800 89
all 8801
imp 8802 89
* 1 8799
+ 8804 8795
= 255 8805
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 8803 8810
imp 8811 89
imp 8812 89
imp 8794 8813
imp 8814 89
* 4731 255
s 8816
= 169 8817
imp 8818 89
all 8819
imp 8820 89
* 1 8817
+ 8822 17
= 262 8823
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
imp 8821 8828
imp 8829 89
+ 4566 1
= 8831 8817
imp 8832 89
all 8833
imp 8834 89
+ 8822 1231
= 262 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
+ 4731 1
* 4882 262
s 8845
= 8844 8846
imp 8847 89
all 8848
imp 8849 89
* 1 8846
+ 8851 1229
= 290 8852
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 8850 8857
imp 8858 89
= 7 8846
imp 8860 89
all 8861
imp 8862 89
+ 8851 5
= 290 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8863 8869
imp 8870 89
= 1231 1
imp 8871 8872
imp 8859 8873
* 7489 290
s 8875
= 169 8876
imp 8877 89
all 8878
imp 8879 89
* 1 8876
+ 8881 17
= 288 8882
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
imp 8880 8887
imp 8888 89
= 7 8876
imp 8890 89
all 8891
imp 8892 89
+ 8881 5
= 288 8894
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 8893 8899
imp 8900 89
imp 8901 104
imp 8889 8902
all 8903
imp 5596 104
imp 5215 8905
all 8906
all 8907
= 891 605
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 604 8913
imp 8914 89
= 891 280
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 277 8920
imp 8921 89
imp 8922 104
imp 8915 8923
all 8924
all 8925
all 8926
spec 759 255 1387
spec 8927 278 8928
spec 8908 1231 8929
spec 8904 889 8930
spec 8874 5 8931
* 4731 884
s 8933
= 8831 8934
imp 8935 89
all 8936
imp 8937 89
* 1 8934
+ 8939 1231
= 891 8940
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
imp 8938 8945
imp 8946 89
= 8844 4731
imp 8948 89
all 8949
imp 8950 89
+ 4882 1
= 8952 4882
imp 8953 89
all 8954
imp 8955 89
* 4882 891
s 8957
= 7 8958
imp 8959 89
all 8960
imp 8961 89
* 1 8958
+ 8963 5
= 889 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8962 8969
imp 8970 89
imp 8971 8871
imp 8956 8972
spec 8096 1231 1387
spec 8973 889 8974
spec 92 4566 1387
mp 8951 8975 8976
mp 8947 8977 1387
mp 8843 8932 8978
* 6 262
s 8980
= 250 8981
imp 8982 89
all 8983
imp 8984 89
* 1 8981
+ 8986 112
= 290 8987
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 8985 8992
imp 8993 89
subst 8994 17 1231 1387 1387
mp 8830 8979 8995
+ 7689 2018
s 8997
+ 8998 1
= 8999 8781
imp 9000 89
all 9001
imp 9002 89
+ 8786 8997
= 290 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
+ 1229 2034
s 9012
+ 9013 1
= 9014 8799
imp 9015 89
all 9016
imp 9017 89
+ 8804 9012
= 255 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9018 9024
imp 9025 89
imp 9026 89
imp 9011 9027
imp 9028 89
* 4731 127
s 9030
= 7 9031
imp 9032 89
all 9033
imp 9034 89
* 1 9031
+ 9036 5
= 278 9037
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
imp 9035 9042
imp 9043 89
+ 1806 1
= 9045 9031
imp 9046 89
all 9047
imp 9048 89
+ 9036 889
= 278 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9049 9055
imp 9056 89
* 4882 278
s 9058
= 8831 9059
imp 9060 89
all 9061
imp 9062 89
* 1 9059
+ 9064 1231
= 255 9065
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 9063 9070
imp 9071 89
= 7 9059
imp 9073 89
all 9074
imp 9075 89
+ 9064 5
= 255 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 9076 9082
imp 9083 89
= 889 1
imp 9084 9085
imp 9072 9086
* 7489 255
s 9088
= 169 9089
imp 9090 89
all 9091
imp 9092 89
* 1 9089
+ 9094 17
= 262 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
= 7 9089
imp 9103 89
all 9104
imp 9105 89
+ 9094 5
= 262 9107
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
imp 9106 9112
imp 9113 89
imp 9114 104
imp 9102 9115
all 9116
= 7 7883
imp 9118 89
all 9119
imp 9120 89
+ 7888 5
= 290 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9121 9127
imp 9128 89
imp 9129 104
imp 7896 9130
all 9131
all 9132
= 288 605
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 604 9138
imp 9139 89
= 288 280
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 277 9145
imp 9146 89
imp 9147 104
imp 9140 9148
all 9149
all 9150
all 9151
spec 759 127 1387
spec 9152 112 9153
spec 9133 1231 9154
spec 9117 891 9155
spec 9087 1 9156
* 4731 290
s 9158
= 9045 9159
imp 9160 89
all 9161
imp 9162 89
* 1 9159
+ 9164 889
= 288 9165
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 9163 9170
imp 9171 89
* 4882 288
s 9173
= 7 9174
imp 9175 89
all 9176
imp 9177 89
* 1 9174
+ 9179 5
= 884 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9178 9185
imp 9186 89
imp 9187 9084
imp 8956 9188
spec 8549 1231 1387
spec 9189 891 9190
mp 8951 9191 8976
mp 9172 9192 1387
mp 9057 9157 9193
* 6 278
s 9195
= 169 9196
imp 9197 89
all 9198
imp 9199 89
* 1 9196
+ 9201 17
= 255 9202
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9200 9207
imp 9208 89
subst 9209 17 1231 1387 1387
mp 9044 9194 9210
* 7621 127
s 9212
= 7640 9213
imp 9214 89
all 9215
imp 9216 89
* 1 9213
+ 9218 7638
= 278 9219
imp 9220 89
all 9221
imp 9222 89
imp 9223 89
imp 9217 9224
imp 9225 89
* 7621 255
s 9227
= 7620 9228
imp 9229 89
all 9230
imp 9231 89
* 1 9228
+ 9233 7618
= 262 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9232 9239
imp 9240 89
mp 9241 1387 1387
mp 9226 9242 1387
intro 9243
subst 9029 891 1 9211 9244
subst 8815 889 5 8996 9245
subst 8775 1231 17 8776 9246
mp 1910 1387 9247
intro 9248
mp 8033 8734 9249
intro 9250
dne 9251
intro 9252
intro 9253
intro 9254
gen 9255
gen 9256
gen 9257
mp 7243 1387 9258
mp 7263 1387 1387
mp 7282 9260 1387
intro 9261
mp 7285 9259 9262
intro 9263
mp 7288 8031 9264
intro 9265
mp 7291 8000 9266
intro 9267
mp 7294 7966 9268
intro 9269
mp 7964 7965 9270
intro 9271
mp 7861 7862 9272
intro 9273
mp 7808 7809 9274
intro 9275
intro 9276
mp 7568 1387 1387
intro 9278
intro 9279
mp 7570 1387 9280
intro 9281
dne 9282
mp 7568 9277 9283
intro 9284
mp 7282 1387 1387
intro 9286
intro 9287
mp 7570 1387 9288
intro 9289
dne 9290
mp 7282 9285 9291
intro 9292
mp 7571 9293 1387
mp 7752 1387 9294
intro 9295
gen 9296
mp 7573 1387 9297
intro 9298
dne 9299
mp 7679 1387 9300
intro 9301
gen 9302
mp 7576 7606 9303
intro 9304
dne 9305
intro 9306
mp 7325 1387 1387
intro 9308
intro 9309
mp 7327 1387 9310
intro 9311
dne 9312
mp 7325 9307 9313
intro 9314
mp 7318 1387 1387
intro 9316
intro 9317
mp 7327 1387 9318
intro 9319
dne 9320
mp 7318 9315 9321
intro 9322
mp 7328 9323 1387
mp 7561 1387 9324
intro 9325
gen 9326
mp 7330 1387 9327
intro 9328
dne 9329
mp 7488 1387 9330
intro 9331
gen 9332
mp 7333 7420 9333
intro 9334
dne 9335
intro 9336
mp 966 1387 1387
intro 9338
intro 9339
mp 968 1387 9340
intro 9341
dne 9342
mp 966 9337 9343
intro 9344
mp 950 1387 1387
intro 9346
intro 9347
mp 968 1387 9348
intro 9349
dne 9350
mp 950 9345 9351
intro 9352
mp 969 1387 1387
intro 9354
intro 9355
mp 971 1387 9356
intro 9357
dne 9358
mp 969 9353 9359
intro 9360
mp 932 1387 1387
intro 9362
intro 9363
mp 971 1387 9364
intro 9365
dne 9366
mp 932 9361 9367
intro 9368
mp 972 1387 1387
intro 9370
intro 9371
mp 974 1387 9372
intro 9373
dne 9374
mp 972 9369 9375
intro 9376
mp 974 1387 6152
intro 9378
dne 9379
mp 248 9377 9380
intro 9381
mp 975 1387 1387
intro 9383
intro 9384
mp 977 1387 9385
intro 9386
dne 9387
mp 975 9382 9388
intro 9389
mp 977 1387 6168
intro 9391
dne 9392
mp 232 9390 9393
intro 9394
mp 978 9395 1387
mp 7306 1387 9396
intro 9397
gen 9398
mp 980 1387 9399
intro 9400
dne 9401
mp 7235 1387 9402
intro 9403
gen 9404
mp 983 1387 9405
intro 9406
dne 9407
mp 7164 1387 9408
intro 9409
gen 9410
mp 986 1387 9411
intro 9412
dne 9413
mp 7107 1387 9414
intro 9415
gen 9416
mp 989 1387 9417
intro 9418
dne 9419
intro 9420
gen 9421
gen 9422
gen 9423
gen 9424
gen 9425
mp 1069 7067 9426
intro 9427
imp 9129 89
all 9429
imp 858 89
all 9431
imp 9432 89
= 884 465
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 454 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
all 9443
spec 482 255 1387
spec 9444 278 9445
spec 9433 5 9446
* 702 290
s 9448
= 7 9449
imp 9450 89
all 9451
imp 9452 89
* 1 9449
+ 9454 5
= 288 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9453 9460
imp 9461 89
= 169 530
imp 9463 89
all 9464
imp 9465 89
* 1 530
+ 9467 17
= 255 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9466 9473
imp 9474 89
= 7 530
imp 9476 89
all 9477
imp 9478 89
+ 9467 5
= 255 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9479 9485
imp 9486 89
* 702 255
s 9488
= 169 9489
imp 9490 89
all 9491
imp 9492 89
* 1 9489
+ 9494 17
= 262 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9493 9500
imp 9501 89
= 7 9489
imp 9503 89
all 9504
imp 9505 89
+ 9494 5
= 262 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9506 9512
imp 9513 89
imp 9514 104
imp 9502 9515
* 704 262
s 9517
= 169 9518
imp 9519 89
all 9520
imp 9521 89
* 1 9518
+ 9523 17
= 290 9524
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
imp 9522 9529
imp 9530 89
= 7 9518
imp 9532 89
all 9533
imp 9534 89
+ 9523 5
= 290 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9535 9541
imp 9542 89
imp 9543 104
imp 9531 9544
all 9545
spec 5806 17 5827
spec 9546 1 9547
spec 9516 5 9548
= 250 127
imp 9550 89
all 9551
imp 9552 89
= 703 278
imp 9554 89
all 9555
imp 9556 89
imp 9462 9514
imp 9557 9558
imp 7380 826
imp 811 9560
all 9561
spec 9562 17 1387
spec 9559 1 9563
mp 9553 9564 1387
mp 9129 9565 1387
mp 9487 9549 9566
mp 9475 9567 1387
subst 9462 1 5 9568 1387
mp 7896 1387 9569
intro 9570
gen 9571
mp 9430 9447 9572
intro 9573
dne 9574
intro 9575
intro 9576
intro 9577
gen 9578
gen 9579
gen 9580
gen 9581
gen 9582
gen 9583
gen 9584
mp 883 9428 9585
intro 9586
imp 510 416
imp 377 9588
all 9589
+ 278 17
+ 9591 1
= 9592 5
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 9590 9597
imp 9598 89
imp 9599 89
imp 377 9600
imp 9601 89
imp 9602 89
all 9603
+ 255 112
+ 9605 1
= 9606 5
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
imp 419 9611
imp 9612 89
imp 9613 89
imp 377 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
spec 429 113 1387
spec 9619 5 9620
* 704 5
s 9622
= 703 9623
imp 9624 89
all 9625
imp 9626 89
* 1 9623
+ 9628 127
= 17 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9627 9634
imp 9635 89
= 169 262
imp 9637 89
all 9638
imp 9639 89
imp 9640 7350
all 9641
all 9642
imp 9643 89
imp 9636 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 826 779
imp 811 9653
all 9654
all 9655
imp 9656 89
all 9657
+ 278 1
= 9659 5
imp 9660 89
all 9661
imp 9662 89
= 8 278
imp 9664 89
all 9665
imp 9666 89
imp 9667 416
imp 377 9668
all 9669
+ 255 1
= 9671 5
imp 9672 89
all 9673
imp 9674 89
imp 858 779
imp 9640 9676
all 9677
all 9678
imp 9679 89
all 9680
imp 9681 89
imp 9675 9682
imp 9670 9683
imp 377 9684
+ 262 1
= 9686 5
imp 9687 89
all 9688
imp 9689 89
imp 7380 779
imp 654 9691
all 9692
all 9693
imp 9694 89
all 9695
imp 9696 89
imp 9690 9697
imp 419 9698
imp 377 9699
all 9700
+ 290 1
= 9702 5
imp 9703 89
all 9704
imp 9705 89
imp 8594 779
imp 654 9707
all 9708
all 9709
imp 9710 89
all 9711
imp 9712 89
imp 9706 9713
imp 419 9714
imp 377 9715
all 9716
all 9717
spec 792 127 1387
spec 9718 112 9719
spec 9701 17 9720
spec 9685 1 9721
mp 377 9722 1387
mp 9590 9723 1387
= 9659 9591
imp 9725 89
all 9726
imp 9727 89
= 9671 9605
imp 9729 89
all 9730
imp 9731 89
imp 9610 9675
imp 9732 9733
= 9686 17
imp 9735 89
all 9736
imp 9737 89
imp 108 9690
imp 9738 9739
all 9740
spec 125 127 1387
spec 9741 3728 9742
spec 9734 1 9743
= 3728 3728
spec 9726 5 1387
refl 3728
law 9747
mp 9745 9746 9748
intro 9749
mp 9728 9744 9750
mp 9596 9751 1387
mp 9663 9724 9752
* 933 5
s 9754
= 951 9755
imp 9756 89
all 9757
imp 9758 89
* 1 9755
+ 9760 278
= 17 9761
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
imp 9759 9766
imp 9767 89
= 169 290
imp 9769 89
all 9770
imp 9771 89
imp 9772 7381
all 9773
all 9774
imp 9775 89
imp 9768 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
all 9782
imp 9783 89
* 704 112
s 9785
= 703 9786
imp 9787 89
all 9788
imp 9789 89
* 1 9786
+ 9791 127
= 5 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9790 9797
imp 9798 89
= 127 4659
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 4657 9804
imp 9805 89
= 112 4659
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 4657 9811
imp 9812 89
imp 9806 9813
imp 9640 9814
all 9815
all 9816
imp 9817 89
imp 9799 9818
imp 9819 89
imp 9820 89
all 9821
imp 9667 562
imp 377 9823
all 9824
= 8 255
imp 9826 89
all 9827
imp 9828 89
imp 9829 640
imp 377 9830
all 9831
* 933 127
s 9833
= 169 9834
imp 9835 89
all 9836
imp 9837 89
* 1 9834
+ 9839 17
= 5 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9838 9845
imp 9846 89
= 278 662
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 660 9852
imp 9853 89
imp 9854 676
imp 9772 9855
all 9856
all 9857
imp 9858 89
imp 9847 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 412 9864
imp 9832 9865
imp 636 9866
imp 412 514
imp 377 9868
all 9869
= 5 9468
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 9466 9875
imp 9876 89
= 255 819
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 817 9882
imp 9883 89
= 112 819
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 817 9889
imp 9890 89
imp 9884 9891
imp 654 9892
all 9893
all 9894
imp 9895 89
imp 9877 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 510 9901
imp 9870 9902
imp 506 9903
all 9904
spec 692 1 1387
spec 691 5 9906
spec 9905 112 9907
spec 9867 17 9908
mp 373 9909 1387
mp 9825 9910 1387
= 9606 17
imp 9912 89
all 9913
imp 9914 89
= 113 9605
imp 9916 89
all 9917
imp 9918 89
+ 262 127
= 128 9920
imp 9921 89
all 9922
imp 9923 89
+ 9920 1
= 9925 5
imp 9926 89
all 9927
imp 9928 89
imp 9929 764
imp 9924 9930
= 9659 17
imp 9932 89
all 9933
imp 9934 89
imp 108 9663
imp 9935 9936
all 9937
spec 125 17 1387
spec 9938 9591 9939
spec 9931 5 9940
+ 17 278
= 9942 9591
spec 9917 278 1387
spec 3450 278 3451
mp 9943 9944 9945
intro 9946
mp 9919 9941 9947
mp 9915 9948 1387
mp 117 9911 9949
= 934 953
imp 9951 89
all 9952
imp 9953 89
+ 958 255
= 17 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
= 169 288
imp 9963 89
all 9964
imp 9965 89
imp 8397 472
imp 9966 9967
all 9968
all 9969
imp 9970 89
imp 9962 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
spec 9977 1 1387
imp 858 9813
imp 9640 9981
all 9982
all 9983
imp 9984 89
imp 9799 9985
imp 9986 89
spec 9779 17 1387
mp 9799 1387 1387
= 250 290
imp 9990 89
all 9991
imp 9992 89
= 278 5343
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 5342 9998
imp 9999 89
= 127 5343
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 5342 10005
imp 10006 89
imp 10000 10007
imp 9993 10008
= 278 819
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 817 10014
imp 10015 89
imp 9884 10016
imp 9966 10017
all 10018
spec 10019 5 1387
spec 10009 1 10020
mp 9640 10021 1387
imp 5596 10000
imp 9993 10023
imp 8397 9884
imp 9966 10025
all 10026
spec 10027 5 1387
spec 10024 1 10028
mp 9640 10029 1387
mp 858 10030 1387
mp 9806 10022 10031
intro 10032
intro 10033
gen 10034
gen 10035
mp 9984 9989 10036
intro 10037
mp 9987 9988 10038
intro 10039
mp 9781 9980 10040
intro 10041
intro 10042
mp 9817 1387 1387
intro 10044
intro 10045
mp 9819 1387 10046
intro 10047
dne 10048
mp 9817 10043 10049
intro 10050
intro 9989
intro 10052
mp 9819 1387 10053
intro 10054
dne 10055
mp 9799 10051 10056
intro 10057
mp 9820 10058 1387
mp 9979 1387 10059
intro 10060
gen 10061
mp 9822 9950 10062
intro 10063
dne 10064
mp 9784 1387 10065
intro 10066
gen 10067
mp 9658 9753 10068
intro 10069
dne 10070
intro 10071
mp 9596 1387 1387
intro 10073
intro 10074
mp 9598 1387 10075
intro 10076
dne 10077
mp 9596 10072 10078
intro 10079
mp 9590 1387 1387
intro 10081
intro 10082
mp 9598 1387 10083
intro 10084
dne 10085
mp 9590 10080 10086
intro 10087
mp 9599 1387 1387
intro 10089
intro 10090
mp 9601 1387 10091
intro 10092
dne 10093
mp 9599 10088 10094
intro 10095
mp 377 1387 1387
intro 10097
intro 10098
mp 9601 1387 10099
intro 10100
dne 10101
mp 377 10096 10102
intro 10103
mp 9602 10104 1387
mp 9652 1387 10105
intro 10106
gen 10107
mp 9604 9621 10108
intro 10109
dne 10110
gen 10111
gen 10112
gen 10113
gen 10114
mp 843 9587 10115
intro 10116
= 169 127
imp 10118 89
all 10119
imp 10120 89
imp 826 9813
imp 10121 10122
all 10123
all 10124
imp 10125 89
all 10126
imp 10127 89
imp 412 10128
all 10129
= 25 17
imp 10131 89
all 10132
imp 10133 89
spec 10129 5 1387
spec 92 5 1387
mp 10134 10135 10136
intro 10137
= 169 702
imp 10139 89
all 10140
imp 10141 89
imp 10142 10122
all 10143
all 10144
imp 10145 89
all 10146
imp 10147 89
imp 569 10148
imp 10129 10149
all 10150
= 2 17
imp 10152 89
all 10153
imp 10154 89
= 169 0
imp 10156 89
all 10157
imp 10158 89
imp 10159 780
all 10160
all 10161
imp 10162 89
all 10163
imp 10164 89
imp 10155 10165
ind 10129
= 0 465
imp 10168 89
all 10169
imp 10170 89
imp 10171 89
imp 454 10172
imp 10173 89
imp 4666 10174
imp 10159 10175
all 10176
all 10177
spec 10163 0 1387
= 169 17
imp 10180 89
all 10181
imp 10182 89
spec 181 5 1387
= 250 5
imp 10185 89
all 10186
imp 10187 89
imp 97 10188
imp 254 10189
= 703 17
imp 10191 89
all 10192
imp 10193 89
imp 108 5652
imp 10194 10195
all 10196
spec 125 6 1387
spec 10197 0 10198
spec 10190 5 10199
mp 10159 10200 1387
spec 97 5 1387
mp 10155 10201 10202
mp 10183 10184 10203
intro 10204
dne 10205
intro 10206
intro 10207
gen 10208
gen 10209
mp 10178 10179 10210
intro 10211
intro 10212
mp 10166 10167 10213
mp 412 1387 1387
= 169 704
imp 10216 89
all 10217
imp 10218 89
imp 858 676
imp 10219 10220
all 10221
all 10222
imp 10223 89
all 10224
imp 10225 89
imp 5350 89
all 10227
imp 826 89
all 10229
imp 10230 89
= 288 465
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
imp 454 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
all 10241
spec 482 278 1387
spec 10242 127 10243
spec 10231 5 10244
= 169 933
imp 10246 89
all 10247
imp 10248 89
imp 7380 9891
imp 10249 10250
all 10251
all 10252
imp 10253 89
all 10254
imp 10255 89
= 169 8556
imp 10257 89
all 10258
imp 10259 89
+ 8561 17
= 5 10261
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
imp 10260 10266
imp 10267 89
imp 10016 9891
imp 811 10269
all 10270
all 10271
imp 10272 89
imp 10268 10273
imp 10274 89
imp 10275 89
all 10276
= 233 278
imp 10278 89
all 10279
imp 10280 89
= 59 255
imp 10282 89
all 10283
imp 10284 89
imp 9667 10285
imp 377 10286
all 10287
* 704 255
s 10289
= 169 10290
imp 10291 89
all 10292
imp 10293 89
* 1 10290
+ 10295 17
= 5 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10294 10301
imp 10302 89
= 255 851
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 849 10308
imp 10309 89
= 112 851
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 849 10315
imp 10316 89
imp 10310 10317
imp 9640 10318
all 10319
all 10320
imp 10321 89
imp 10303 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 9667 10327
imp 10288 10328
imp 10281 10329
= 233 255
imp 10331 89
all 10332
imp 10333 89
= 59 262
imp 10335 89
all 10336
imp 10337 89
imp 412 10338
imp 377 10339
all 10340
= 5 7889
imp 10342 89
all 10343
imp 10344 89
imp 10345 89
imp 7887 10346
imp 10347 89
= 262 7373
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
imp 7371 10353
imp 10354 89
= 112 7373
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 7371 10360
imp 10361 89
imp 10355 10362
imp 654 10363
all 10364
all 10365
imp 10366 89
imp 10348 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 9829 10372
imp 10341 10373
imp 10334 10374
all 10375
= 290 662
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 660 10381
imp 10382 89
imp 10383 676
imp 654 10384
all 10385
all 10386
imp 10387 89
imp 650 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 412 10393
imp 643 10394
imp 636 10395
all 10396
all 10397
spec 692 5 1387
spec 10398 112 10399
spec 10376 17 10400
spec 10330 1 10401
mp 506 10402 1387
= 8 262
imp 10404 89
all 10405
imp 10406 89
imp 10407 10285
imp 377 10408
spec 10409 1 1387
mp 377 10410 1387
= 128 255
imp 10412 89
all 10413
imp 10414 89
= 25 278
imp 10416 89
all 10417
imp 10418 89
imp 9663 108
imp 10419 10420
spec 125 1 1387
spec 124 112 10422
spec 10421 278 10423
mp 510 10424 1387
mp 10415 10425 1387
mp 9829 10411 10426
intro 10427
intro 10428
gen 10429
mp 517 10403 10430
= 9686 127
imp 10432 89
all 10433
imp 10434 89
= 25 290
imp 10436 89
all 10437
imp 10438 89
imp 9706 108
imp 10439 10440
spec 124 255 10422
spec 10441 112 10442
= 8 290
imp 10444 89
all 10445
imp 10446 89
imp 5449 10447
= 8 288
imp 10449 89
all 10450
imp 10451 89
imp 858 10452
all 10453
= 8 884
imp 10455 89
all 10456
imp 10457 89
imp 9440 10458
all 10459
all 10460
spec 697 255 1387
spec 10461 278 10462
spec 10454 17 10463
spec 10448 1 10464
mp 5350 10465 1387
mp 10407 10443 10466
mp 10435 10467 1387
mp 510 10431 10468
= 169 935
imp 10470 89
all 10471
imp 10472 89
imp 8397 10317
imp 10473 10474
all 10475
all 10476
imp 10477 89
all 10478
imp 10479 89
spec 10478 1 1387
= 5 278
imp 10482 89
= 250 262
imp 10484 89
all 10485
imp 10486 89
= 255 5795
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 5794 10492
imp 10493 89
= 127 5795
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
imp 5794 10499
imp 10500 89
imp 10494 10501
imp 10487 10502
= 278 7373
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 7371 10508
imp 10509 89
imp 10355 10510
imp 9772 10511
all 10512
spec 10513 5 1387
spec 10503 1 10514
mp 811 10515 1387
= 7 5096
imp 10517 89
all 10518
imp 10519 89
+ 5101 5
= 891 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10520 10526
imp 10527 89
imp 10528 10494
imp 10487 10529
imp 8435 10355
imp 9772 10531
all 10532
spec 10533 5 1387
spec 10530 1 10534
mp 811 10535 1387
mp 7380 10536 1387
mp 10016 10516 10537
intro 10538
= 25 255
imp 10540 89
all 10541
imp 10542 89
= 17 1
imp 10544 89
imp 10545 10188
imp 121 10546
spec 210 5 1387
spec 10547 278 10548
= 250 6
imp 10550 89
all 10551
imp 10552 89
imp 10553 121
spec 400 5 1387
spec 10554 278 10555
mp 10249 10556 1387
mp 10543 10549 10557
mp 10483 10558 1387
mp 811 10539 10559
mp 9891 1387 10560
intro 10561
* 6 290
s 10563
= 169 10564
imp 10565 89
all 10566
imp 10567 89
* 1 10564
+ 10569 17
= 127 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10568 10575
imp 10576 89
subst 1404 5 278 1387 1571
* 933 288
s 10579
= 7 10580
imp 10581 89
all 10582
imp 10583 89
* 1 10580
+ 10585 5
= 884 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 10584 10591
imp 10592 89
* 935 290
s 10594
= 7 10595
imp 10596 89
all 10597
imp 10598 89
* 1 10595
+ 10600 5
= 127 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10599 10606
imp 10607 89
= 703 10580
imp 10609 89
all 10610
imp 10611 89
+ 10585 127
= 884 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10612 10618
imp 10619 89
* 935 884
s 10621
= 951 10622
imp 10623 89
all 10624
imp 10625 89
* 1 10622
+ 10627 278
= 891 10628
imp 10629 89
all 10630
imp 10631 89
imp 10632 89
imp 10626 10633
imp 10634 89
= 7 10622
imp 10636 89
all 10637
imp 10638 89
+ 10627 5
= 891 10640
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
imp 10639 10645
imp 10646 89
= 127 1
imp 10647 10648
imp 10635 10649
* 1629 891
s 10651
= 169 10652
imp 10653 89
all 10654
imp 10655 89
* 1 10652
+ 10657 17
= 889 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 89
imp 10656 10663
imp 10664 89
= 7 10652
imp 10666 89
all 10667
imp 10668 89
+ 10657 5
= 889 10670
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
imp 10669 10675
imp 10676 89
imp 10677 104
imp 10665 10678
all 10679
* 249 889
s 10681
= 169 10682
imp 10683 89
all 10684
imp 10685 89
* 1 10682
+ 10687 17
= 1231 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10686 10693
imp 10694 89
= 7 10682
imp 10696 89
all 10697
imp 10698 89
+ 10687 5
= 1231 10700
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 10699 10705
imp 10706 89
imp 10707 104
imp 10695 10708
all 10709
all 10710
= 1229 605
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 604 10716
imp 10717 89
= 1229 280
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 277 10723
imp 10724 89
imp 10725 104
imp 10718 10726
all 10727
all 10728
all 10729
spec 759 288 1387
spec 10730 290 10731
spec 10711 278 10732
spec 10680 112 10733
spec 10650 1 10734
mp 10620 10735 1387
mp 10593 10736 1387
subst 10608 112 1 10737 1387
intro 10738
* 6 884
s 10740
= 169 10741
imp 10742 89
all 10743
imp 10744 89
* 1 10741
+ 10746 17
= 891 10747
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 10745 10752
imp 10753 89
= 1 255
refl 278
law 10756
subst 10755 278 5 10578 10757
subst 10754 5 278 10758 1387
mp 10593 10739 10759
subst 10577 278 5 10578 10760
mp 9891 1387 10761
intro 10762
mp 10483 10562 10763
intro 10764
dne 10765
intro 10766
intro 10767
gen 10768
gen 10769
mp 10253 10481 10770
intro 10771
intro 10772
mp 10272 1387 1387
intro 10774
intro 10775
mp 10274 1387 10776
intro 10777
dne 10778
mp 10272 10773 10779
intro 10780
mp 10268 1387 1387
intro 10782
intro 10783
mp 10274 1387 10784
intro 10785
dne 10786
mp 10268 10781 10787
intro 10788
mp 10275 10789 1387
mp 10480 1387 10790
intro 10791
gen 10792
mp 10277 10469 10793
intro 10794
dne 10795
mp 10256 1387 10796
intro 10797
gen 10798
mp 10228 10245 10799
intro 10800
dne 10801
mp 10226 1387 10802
intro 10803
gen 10804
mp 10127 10215 10805
intro 10806
dne 10807
intro 10808
= 25 168
imp 10810 89
all 10811
imp 10812 89
imp 186 108
imp 10813 10814
spec 124 193 10422
spec 10815 17 10816
spec 102 1 1387
mp 102 10817 10818
mp 569 10819 1387
mp 412 10809 10820
intro 10821
intro 10822
gen 10823
mp 10151 10214 10824
mp 10130 10138 10825
intro 10826
intro 10827
intro 10828
gen 10829
gen 10830
gen 10831
gen 10832
mp 793 10117 10833
intro 10834
+ 613 5
= 10836 278
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 277 10841
imp 10842 89
+ 613 17
= 10844 278
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
imp 604 10849
imp 10850 89
= 250 8556
imp 10852 89
all 10853
imp 10854 89
* 8556 1
+ 10856 112
= 10857 255
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10855 10862
imp 10863 89
+ 10856 5
= 10865 255
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 8560 10870
imp 10871 89
imp 10872 10544
imp 10864 10873
* 10290 1
+ 10875 17
= 10876 262
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10294 10881
imp 10882 89
= 7 10290
imp 10884 89
all 10885
imp 10886 89
+ 10875 5
= 10888 262
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 104
imp 10883 10896
all 10897
= 728 290
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 727 10903
imp 10904 89
= 436 290
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 434 10910
imp 10911 89
imp 10912 104
imp 10905 10913
all 10914
all 10915
spec 747 127 1387
spec 10916 449 10917
spec 10898 5 10918
spec 10874 1 10919
imp 8569 10872
* 656 1
+ 10922 5
= 10923 262
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
imp 660 10928
imp 10929 89
imp 669 10930
all 10931
= 290 465
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 454 10937
imp 10938 89
= 456 290
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 454 10944
imp 10945 89
imp 10939 10946
all 10947
all 10948
spec 752 127 1387
spec 10949 112 10950
spec 10932 17 10951
spec 10921 5 10952
mp 612 10953 1387
mp 10851 10920 10954
spec 10921 1 10952
mp 287 10956 1387
mp 10843 10955 10957
intro 10958
intro 10959
gen 10960
gen 10961
gen 10962
gen 10963
gen 10964
mp 760 10835 10965
intro 10966
mp 454 1387 1387
intro 10968
intro 10969
mp 471 1387 10970
intro 10971
dne 10972
mp 454 1387 10973
mp 469 1387 1387
intro 10975
intro 10976
mp 471 1387 10977
intro 10978
dne 10979
spec 10846 1 1387
* 273 5
+ 10982 17
= 10983 1
= 1 278
refl 127
law 10986
subst 10985 127 465 1387 10987
= 10983 42
= 613 279
spec 66 450 1387
spec 10990 1 10991
refl 456
law 10993
subst 10989 455 464 10992 10994
subst 10984 465 127 10988 10995
mp 457 10981 10996
intro 10997
mp 10848 1387 10998
intro 10999
gen 11000
mp 468 10980 11001
intro 11002
dne 11003
mp 460 10974 11004
intro 11005
intro 11006
gen 11007
gen 11008
gen 11009
gen 11010
mp 753 10967 11011
intro 11012
imp 714 89
all 11014
= 112 17
+ 709 17
= 710 11017
+ 1 127
= 11019 3449
= 127 112
imp 11020 11021
+ 1 278
= 11023 13
= 278 5
imp 11024 11025
all 11026
spec 46 112 1387
spec 11027 17 11028
spec 11022 709 11029
* 704 17
+ 11031 127
= 11032 1
* 704 1
+ 11034 112
+ 11031 112
= 11035 11036
imp 412 10544
imp 121 11038
spec 214 5 1387
spec 11039 1 11040
= 250 704
imp 11042 89
all 11043
imp 11044 89
= 703 933
imp 11046 89
all 11047
imp 11048 89
+ 9622 112
= 11050 255
+ 11034 127
= 11052 255
imp 11053 204
imp 11051 11054
imp 11049 11055
= 951 935
imp 11057 89
all 11058
imp 11059 89
+ 9754 127
= 11061 262
* 933 1
+ 11063 278
= 11064 262
imp 11065 204
imp 11062 11066
imp 11060 11067
all 11068
= 934 1629
imp 11070 89
all 11071
imp 11072 89
+ 952 278
= 11074 290
* 935 1
+ 11076 17
= 11077 290
imp 11078 204
imp 11075 11079
imp 11073 11080
all 11081
all 11082
= 703 1273
imp 11084 89
all 11085
imp 11086 89
+ 6716 112
= 11088 288
* 1629 1
+ 11090 17
= 11091 288
imp 11092 204
imp 11089 11093
imp 11087 11094
all 11095
all 11096
all 11097
= 710 884
= 713 884
imp 11100 204
imp 11099 11101
imp 708 11102
all 11103
all 11104
all 11105
all 11106
spec 722 278 1387
spec 11107 127 11108
spec 11098 17 11109
spec 11083 112 11110
spec 11069 1 11111
spec 11056 5 11112
mp 11045 11113 1387
mp 714 11114 1387
mp 711 11115 1387
mp 108 11041 11116
= 951 933
imp 11118 89
all 11119
imp 11120 89
= 11032 255
= 11035 255
imp 11123 412
imp 11122 11124
imp 11121 11125
= 934 935
imp 11127 89
all 11128
imp 11129 89
+ 9754 278
= 11131 262
+ 11063 127
= 11133 262
imp 11134 204
imp 11132 11135
imp 11130 11136
all 11137
= 1409 1629
imp 11139 89
all 11140
imp 11141 89
+ 952 255
= 11143 290
imp 11144 11079
imp 11142 11145
all 11146
all 11147
spec 11098 112 11109
spec 11148 17 11149
spec 11138 5 11150
spec 11126 1 11151
mp 708 11152 1387
mp 711 11153 1387
mp 714 11154 1387
mp 204 11117 11155
subst 1404 5 1 11156 1571
subst 1575 1 5 11157 1583
refl 11017
law 11159
subst 11037 5 1 11158 11160
= 1 11050
refl 713
law 11163
subst 11162 713 278 1387 11164
subst 6253 713 11017 11161 11165
subst 11033 278 11017 11166 1387
mp 11018 11030 11167
mp 11016 1387 11168
intro 11169
gen 11170
mp 11015 1387 11171
intro 11172
dne 11173
mp 37 1387 11174
intro 11175
gen 11176
mp 731 1387 11177
intro 11178
dne 11179
intro 11180
mp 739 1387 1387
intro 11182
intro 11183
mp 741 1387 11184
intro 11185
dne 11186
mp 739 11181 11187
intro 11188
mp 434 1387 1387
intro 11190
intro 11191
mp 741 1387 11192
intro 11193
dne 11194
mp 434 11189 11195
intro 11196
mp 742 11197 1387
intro 11198
mp 732 1387 1387
intro 11200
intro 11201
mp 734 1387 11202
intro 11203
dne 11204
mp 732 11199 11205
intro 11206
mp 727 1387 1387
intro 11208
intro 11209
mp 734 1387 11210
intro 11211
dne 11212
mp 727 11207 11213
intro 11214
mp 735 11215 1387
intro 11216
intro 11217
gen 11218
gen 11219
gen 11220
gen 11221
mp 748 11013 11222
intro 11223
s 11032
+ 11225 1
= 11226 11032
imp 11227 89
all 11228
imp 11229 89
spec 181 710 1387
+ 11050 1
= 11232 11032
imp 11233 89
all 11234
imp 11235 89
= 11226 11050
imp 11237 89
all 11238
imp 11239 89
* 933 112
+ 11241 278
s 11242
+ 11243 1
* 933 17
+ 11245 127
= 11244 11246
imp 11247 89
all 11248
imp 11249 89
+ 11246 1
= 11251 5
imp 11252 89
all 11253
imp 11254 89
= 11244 5
imp 11256 89
all 11257
imp 11258 89
imp 11255 11259
imp 11250 11260
* 935 127
+ 11262 255
s 11263
+ 11264 1
= 11265 17
imp 11266 89
all 11267
imp 11268 89
= 11265 5
imp 11270 89
all 11271
imp 11272 89
imp 108 11273
imp 11269 11274
all 11275
s 710
spec 125 11277 1387
spec 11276 713 11278
spec 11261 710 11279
+ 11031 704
+ 11281 1
= 11282 11050
imp 11283 89
all 11284
imp 11285 89
= 11226 11281
imp 11287 89
all 11288
imp 11289 89
+ 11241 933
= 11244 11291
imp 11292 89
all 11293
imp 11294 89
+ 11291 1
= 11296 5
imp 11297 89
all 11298
imp 11299 89
imp 11300 11259
imp 11295 11301
+ 709 702
spec 11276 11303 11278
spec 11302 713 11304
+ 11031 702
+ 11306 1
= 11307 11281
imp 11308 89
all 11309
imp 11310 89
= 11226 11306
imp 11312 89
all 11313
imp 11314 89
+ 11241 704
= 11244 11316
imp 11317 89
all 11318
imp 11319 89
+ 11316 1
= 11321 5
imp 11322 89
all 11323
imp 11324 89
imp 11325 11259
imp 11320 11326
+ 709 249
spec 11276 11328 11278
spec 11327 11303 11329
= 11277 11328
= 11225 1
imp 11332 11259
spec 110 11277 1387
spec 11333 11328 11334
= 1 11306
addS 709 112
law 11337
refl 11328
law 11339
subst 11336 11328 11277 11338 11340
mp 11331 11335 11341
mp 11315 11330 11342
+ 11031 1
= 11344 11031
imp 11345 89
all 11346
imp 11347 89
+ 11241 1
= 11349 11241
imp 11350 89
all 11351
imp 11352 89
+ 11241 5
= 11321 11354
imp 11355 89
all 11356
imp 11357 89
imp 5662 11358
imp 11353 11359
+ 11262 1
= 11361 11262
imp 11362 89
all 11363
imp 11364 89
+ 11262 17
+ 11366 1
+ 11262 5
= 11367 11368
imp 11369 89
all 11370
imp 11371 89
imp 108 11372
imp 11365 11373
all 11374
* 1629 278
+ 11376 1
= 11377 112
imp 11378 89
all 11379
imp 11380 89
+ 11376 17
+ 11382 1
= 11383 135
imp 11384 89
all 11385
imp 11386 89
imp 108 11387
imp 11381 11388
all 11389
all 11390
spec 144 709 1387
spec 11391 709 11392
spec 11375 249 11393
spec 11360 702 11394
spec 92 709 1387
mp 11348 11395 11396
mp 708 11397 1387
mp 11311 11343 11398
mp 11290 11305 11399
+ 9622 1
= 11401 11050
imp 11402 89
all 11403
imp 11404 89
= 11282 9622
imp 11406 89
all 11407
imp 11408 89
= 11296 11245
imp 11410 89
all 11411
imp 11412 89
+ 11245 1
= 11414 5
imp 11415 89
all 11416
imp 11417 89
imp 11418 11300
imp 11413 11419
+ 11262 935
+ 11421 1
= 11422 17
imp 11423 89
all 11424
imp 11425 89
= 11422 5
imp 11427 89
all 11428
imp 11429 89
imp 108 11430
imp 11426 11431
all 11432
spec 125 11303 1387
spec 11433 712 11434
spec 11420 713 11435
* 704 168
+ 11437 1
= 11438 9622
imp 11439 89
all 11440
imp 11441 89
= 11282 11437
imp 11443 89
all 11444
imp 11445 89
* 933 249
= 11296 11447
imp 11448 89
all 11449
imp 11450 89
+ 11447 1
= 11452 5
imp 11453 89
all 11454
imp 11455 89
imp 11456 11300
imp 11451 11457
* 702 6
spec 11433 11459 11434
spec 11458 712 11460
= 11303 11459
= 11281 1
imp 11463 11300
spec 110 11303 1387
spec 11464 11459 11465
= 1 11437
mulS 702 5
law 11468
refl 11459
law 11470
subst 11467 11459 11303 11469 11471
mp 11462 11466 11472
mp 11446 11461 11473
= 951 704
imp 11475 89
all 11476
imp 11477 89
= 934 933
imp 11479 89
all 11480
imp 11481 89
= 11452 9754
imp 11483 89
all 11484
imp 11485 89
imp 10188 11486
imp 11482 11487
= 1409 935
imp 11489 89
all 11490
imp 11491 89
* 935 17
+ 11493 1
= 11494 952
imp 11495 89
all 11496
imp 11497 89
imp 108 11498
imp 11492 11499
all 11500
= 5715 112
imp 11502 89
all 11503
imp 11504 89
* 1629 17
+ 11506 1
= 11507 148
imp 11508 89
all 11509
imp 11510 89
imp 108 11511
imp 11505 11512
all 11513
all 11514
spec 157 702 1387
spec 11515 702 11516
spec 11501 6 11517
spec 11488 1 11518
spec 92 702 1387
mp 11478 11519 11520
mp 186 11521 1387
mp 11442 11474 11522
mp 11409 11436 11523
= 713 713
spec 11403 17 1387
mp 11525 11526 11164
intro 11527
mp 11405 11524 11528
mp 11286 11400 11529
mp 11240 11280 11530
= 713 710
= 11050 1
imp 11533 11255
spec 110 713 1387
spec 11534 710 11535
= 1 11032
refl 710
law 11538
subst 11537 710 278 1387 11539
subst 11533 278 710 11540 1387
mp 11532 11536 11541
mp 11236 11531 11542
mp 11230 11231 11543
intro 11544
imp 204 89
spec 700 1 1387
spec 699 5 11547
mp 11546 11548 1387
mp 186 11545 11549
intro 11550
dne 11551
intro 11552
intro 11553
intro 11554
gen 11555
gen 11556
gen 11557
gen 11558
gen 11559
gen 11560
mp 723 11224 11561
intro 11562
imp 1575 89
spec 210 1 1387
spec 209 5 11565
imp 420 412
spec 206 5 1387
spec 11567 1 11568
mp 200 11569 1387
mp 204 11566 11570
imp 10544 121
spec 110 5 1387
spec 11572 1 11573
subst 1575 1 5 1387 1583
mp 104 11574 11575
mp 108 1387 11576
intro 11577
mp 11564 11571 11578
intro 11579
gen 11580
gen 11581
mp 701 11563 11582
intro 11583
+ 5 464
= 11585 127
spec 10417 464 1387
* 5 273
+ 17 11588
= 11589 1
spec 2980 464 2981
subst 11590 465 127 10988 11591
mp 11586 11587 11592
intro 11593
mp 10419 1387 11594
intro 11595
gen 11596
mp 468 10980 11597
intro 11598
dne 11599
intro 11600
gen 11601
gen 11602
gen 11603
gen 11604
mp 698 11584 11605
intro 11606
= 7 127
imp 11608 89
all 11609
imp 11610 89
* 9196 1
* 8556 17
s 11613
= 11612 11614
imp 11615 89
all 11616
imp 11617 89
imp 11611 11618
all 11619
imp 11620 89
all 11621
imp 204 514
imp 377 11623
all 11624
* 6 255
s 11626
* 11627 1
* 257 17
s 11629
= 11628 11630
imp 11631 89
all 11632
imp 11633 89
imp 569 11634
all 11635
imp 11636 89
all 11637
imp 11638 89
imp 11625 11639
imp 506 11640
spec 586 17 1387
spec 11641 5 11642
mp 636 11643 1387
mp 643 11644 1387
+ 8561 112
= 5 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 10855 11651
imp 11652 89
imp 826 9891
imp 811 11654
all 11655
all 11656
imp 11657 89
imp 11653 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
s 10982
* 272 278
+ 11665 17
* 11664 11666
+ 278 11667
= 11668 605
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 604 11673
imp 11674 89
* 10290 112
s 11676
* 10289 262
+ 11678 127
* 11677 11679
+ 262 11680
= 11681 662
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
imp 660 11686
imp 11687 89
imp 669 11688
imp 654 11689
all 11690
all 11691
imp 11692 89
imp 11675 11693
imp 11694 89
s 455
* 449 127
+ 11697 5
* 11696 11698
+ 127 11699
spec 11661 11700 1387
= 25 272
imp 11702 89
all 11703
imp 11704 89
imp 121 10553
spec 175 5 1387
spec 11706 449 11707
= 128 272
imp 11709 89
all 11710
imp 11711 89
= 25 127
imp 11713 89
all 11714
imp 11715 89
= 113 278
imp 11717 89
all 11718
imp 11719 89
imp 9663 121
imp 11720 11721
= 128 17
imp 11723 89
all 11724
imp 11725 89
imp 108 764
imp 11726 11727
all 11728
spec 125 5 1387
spec 11729 112 11730
spec 11722 449 11731
mp 11716 11732 1387
+ 6226 1
= 11734 272
imp 11735 89
all 11736
imp 11737 89
= 128 6226
imp 11739 89
all 11740
imp 11741 89
= 9659 5297
imp 11743 89
all 11744
imp 11745 89
+ 5297 1
= 11747 5
imp 11748 89
all 11749
imp 11750 89
imp 11751 9663
imp 11746 11752
= 9671 17
imp 11754 89
all 11755
imp 11756 89
imp 108 9675
imp 11757 11758
all 11759
spec 125 112 1387
spec 11760 218 11761
spec 11753 449 11762
= 112 218
imp 10648 9663
spec 110 112 1387
spec 11765 218 11766
= 1 6226
spec 56 112 1387
refl 218
law 11770
subst 11768 218 112 11769 11771
mp 11764 11767 11772
mp 11742 11763 11773
= 128 127
imp 11775 89
all 11776
imp 11777 89
= 233 249
imp 11779 89
all 11780
imp 11781 89
= 233 702
imp 11783 89
all 11784
imp 11785 89
= 11747 709
imp 11787 89
all 11788
imp 11789 89
imp 9663 11790
imp 11786 11791
= 233 704
imp 11793 89
all 11794
imp 11795 89
+ 6289 1
= 11797 9622
imp 11798 89
all 11799
imp 11800 89
imp 108 11801
imp 11796 11802
all 11803
= 11797 148
imp 11805 89
all 11806
imp 11807 89
imp 108 11808
imp 636 11809
all 11810
all 11811
spec 157 51 1387
spec 11812 168 11813
spec 11804 112 11814
spec 11792 112 11815
spec 368 17 1387
mp 11782 11816 11817
spec 92 112 1387
mp 11778 11818 11819
mp 11738 11774 11820
mp 11712 11733 11821
mp 11705 11708 11822
mp 604 1387 11823
* 1 11698
+ 11825 127
* 11826 450
+ 11827 5
= 11700 11828
spec 11670 11826 1387
s 613
* 11831 11666
+ 278 11832
* 1 11666
+ 11834 278
* 11835 273
+ 11836 17
= 11833 11837
s 10856
* 8555 255
+ 11840 5
* 11839 11841
+ 255 11842
* 1 11841
+ 11844 255
* 11845 8556
+ 11846 5
= 11843 11847
all 11848
s 10875
* 10289 17
+ 11851 5
* 11850 11852
+ 17 11853
* 1 11852
+ 11855 17
* 11856 10290
+ 11857 5
= 11854 11858
all 11859
all 11860
spec 599 449 1387
spec 11861 127 11862
spec 11849 5 11863
spec 11838 1 11864
mp 11829 11830 11865
intro 11866
mp 11672 11824 11867
intro 11868
mp 11675 1387 11869
= 10922 11680
imp 11871 89
all 11872
imp 11873 89
* 7883 1
= 11875 5
imp 11876 89
all 11877
imp 11878 89
+ 290 5
= 11880 7889
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 7887 11885
imp 11886 89
imp 11879 11887
imp 7896 11888
+ 11840 112
* 11614 11890
= 169 9449
imp 11892 89
all 11893
imp 11894 89
+ 9454 17
= 288 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
* 9449 1
= 11904 5
imp 11905 89
all 11906
imp 11907 89
+ 288 5
= 11909 11896
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11895 11914
imp 11915 89
imp 11908 11916
imp 11903 11917
all 11918
* 5202 1
= 11920 5
imp 11921 89
all 11922
imp 11923 89
+ 884 5
= 11925 5208
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 5206 11930
imp 11931 89
imp 11924 11932
imp 5215 11933
all 11934
all 11935
+ 891 5
= 11937 605
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 604 11942
imp 11943 89
imp 617 11944
imp 8915 11945
all 11946
all 11947
all 11948
spec 631 255 1387
spec 11949 278 11950
spec 11936 5 11951
spec 11919 1 11952
spec 11889 11891 11953
mp 669 11954 1387
= 10922 11677
imp 11956 89
all 11957
imp 11958 89
* 933 262
s 11960
* 11961 127
s 11962
= 11875 11963
imp 11964 89
all 11965
imp 11966 89
* 11963 5
= 11875 11968
imp 11969 89
all 11970
imp 11971 89
imp 11967 11972
= 11904 17
imp 11974 89
all 11975
imp 11976 89
= 11904 69
imp 11978 89
all 11979
imp 11980 89
imp 11977 11981
all 11982
spec 397 9196 1387
spec 11983 11614 11984
spec 11973 11890 11985
= 7 255
imp 11987 89
all 11988
imp 11989 89
* 8981 1
= 11991 11963
imp 11992 89
all 11993
imp 11994 89
imp 11990 11995
spec 11996 5 1387
mp 654 11997 1387
mp 11959 11986 11998
mp 11874 11955 11999
intro 12000
intro 12001
gen 12002
gen 12003
mp 11692 11870 12004
intro 12005
mp 11695 11701 12006
intro 12007
mp 11663 1387 12008
intro 12009
gen 12010
mp 11622 11645 12011
intro 12012
dne 12013
intro 12014
intro 12015
intro 12016
gen 12017
gen 12018
gen 12019
gen 12020
mp 693 11607 12021
intro 12022
mp 604 1387 1387
intro 12024
intro 12025
mp 611 1387 12026
intro 12027
dne 12028
mp 604 1387 12029
mp 609 1387 1387
intro 12031
intro 12032
mp 611 1387 12033
intro 12034
dne 12035
+ 255 17
= 12037 11646
imp 12038 89
all 12039
imp 12040 89
= 10856 17
imp 12042 89
all 12043
+ 262 112
+ 10295 127
= 12045 12046
imp 12047 89
all 12048
imp 12049 89
* 8 8556
+ 12051 112
= 12037 12052
spec 12048 8 1387
* 18 10290
+ 12055 127
= 3449 12056
* 5 8556
+ 12058 112
= 1 262
refl 255
law 12061
subst 12060 255 12059 1387 12062
* 17 10290
+ 12064 127
+ 12065 1
= 12066 12056
* 10290 5
= 1 12068
refl 10856
law 12070
subst 12069 10856 17 1387 12071
subst 2254 17 10856 12072 2256
+ 12065 12068
= 12074 1
* 1 2502
* 1 278
* 5 2502
* 5 278
+ 12079 112
+ 12078 12080
+ 5 12081
+ 12077 12082
+ 12076 12083
+ 1 12084
= 1 12056
= 12056 1
+ 12078 12079
+ 5 12088
+ 12077 12089
+ 12076 12090
+ 1 12091
+ 12092 112
* 278 255
* 5 12094
* 17 12094
* 17 255
+ 12096 12097
+ 17 12098
+ 1328 12099
+ 12095 12100
+ 5 12101
+ 12102 127
= 12103 1
+ 12091 112
+ 1 12105
+ 12101 127
+ 5 12107
= 12108 8
= 12107 1
+ 12090 112
+ 12076 12111
+ 12100 127
+ 12095 12113
+ 12095 1
= 12114 12115
= 12113 1
+ 12089 112
+ 12077 12118
+ 12099 127
+ 1328 12120
+ 1328 1
= 12121 12122
= 12120 1
+ 12088 112
+ 5 12125
+ 12098 127
+ 17 12127
= 12128 25
+ 12098 1
+ 12097 1
+ 12096 12131
= 12130 12132
* 255 262
* 112 12134
+ 12135 5
+ 12136 1
+ 12135 8
= 12137 12138
all 12139
spec 23 12078 1387
spec 12140 12079 12141
spec 12133 112 12142
refl 12126
law 12144
subst 12129 12125 12081 12143 12145
+ 12099 1
+ 17 12130
= 12147 12148
+ 112 8
= 159 12150
all 12151
spec 23 5 1387
spec 12152 12088 12153
spec 12149 112 12154
subst 12124 12126 12082 12146 12155
refl 12119
law 12157
subst 12123 12118 12082 12156 12158
+ 12100 1
+ 1328 12147
= 12160 12161
+ 2247 5
+ 12163 1
+ 2247 8
= 12164 12165
all 12166
spec 23 12077 1387
spec 12167 12089 12168
spec 12162 112 12169
subst 12117 12119 12083 12159 12170
refl 12112
law 12172
subst 12116 12111 12083 12171 12173
+ 12101 1
+ 12095 12160
= 12175 12176
* 17 12134
+ 12178 5
+ 12179 1
+ 12178 8
= 12180 12181
all 12182
spec 23 12076 1387
spec 12183 12090 12184
spec 12177 112 12185
subst 12110 12112 12084 12174 12186
refl 12106
law 12188
subst 12109 12105 12084 12187 12189
+ 12102 1
+ 5 12175
= 12191 12192
spec 23 1 1387
spec 22 12091 12194
spec 12193 112 12195
subst 12104 12106 12085 12190 12196
= 12056 11019
= 12055 1
+ 2502 278
+ 51 12200
* 13 12201
+ 5 17
+ 12094 255
+ 51 12204
* 12203 12205
= 12206 1
+ 12076 12077
+ 1 12208
+ 12209 12089
+ 12095 1328
+ 5 12211
+ 12212 12099
= 12213 1
+ 12208 12089
+ 1 12215
+ 12211 12099
+ 5 12217
= 12218 8
+ 12211 1
+ 12095 12122
= 12220 12221
spec 12183 12077 12184
spec 12222 12089 12223
refl 12216
law 12225
subst 12219 12215 12091 12224 12226
+ 12212 1
+ 5 12220
= 12228 12229
spec 22 12208 12194
spec 12230 12089 12231
subst 12214 12216 12092 12227 12232
* 1 12201
* 5 12201
+ 12234 12235
* 5 12205
* 17 12205
+ 12237 12238
= 12239 1
+ 12209 12235
+ 12212 12238
= 12242 12228
= 12238 1
* 5 51
* 5 12200
+ 12245 12246
* 17 12204
+ 3744 12248
= 12249 1
+ 5 12246
+ 17 12248
= 12252 25
+ 12094 1
* 17 12254
+ 12096 70
= 12255 12256
spec 2867 2502 2868
spec 12257 278 12258
refl 12251
law 12260
subst 12253 12246 12088 12259 12261
+ 1 12248
= 12249 12263
spec 53 5 1387
refl 12247
law 12266
subst 12264 12245 5 12265 12267
subst 12250 12251 12089 12262 12268
* 17 233
+ 3744 70
= 12270 12271
spec 2867 51 2868
spec 12272 12200 12273
subst 12244 12247 12089 12269 12274
refl 12241
law 12276
subst 12243 12235 12089 12275 12277
+ 1 12238
= 12239 12279
= 12237 1
* 1 12200
+ 52 12282
* 5 12204
+ 12245 12284
= 12285 1
+ 1 12282
+ 5 12284
= 12288 8
* 5 12254
+ 12095 59
= 12290 12291
spec 74 1 1387
spec 73 2502 12293
spec 12292 278 12294
refl 12287
law 12296
subst 12289 12282 12208 12295 12297
+ 1 12284
= 12285 12299
spec 53 1 1387
refl 12283
law 12302
subst 12300 52 1 12301 12303
subst 12286 12287 12209 12298 12304
* 5 233
+ 12245 59
= 12306 12307
spec 73 51 12293
spec 12308 12200 12309
subst 12281 12283 12209 12305 12310
refl 12236
law 12312
subst 12280 12234 12209 12311 12313
subst 12240 12241 12210 12278 12314
* 12203 1
+ 59 70
= 12316 12317
spec 80 1 1387
spec 79 5 12319
spec 12318 12201 12320
subst 12207 12236 12210 12315 12321
subst 12207 12210 12092 12233 12322
* 13 8556
* 12203 10290
= 12325 12316
= 10290 1
+ 12200 51
+ 12204 51
= 12329 1
+ 51 278
+ 2502 12331
+ 12094 233
+ 51 12254
= 12333 12334
+ 12134 8
+ 12134 1
+ 5 12337
= 12336 12338
all 12339
spec 34 2502 1387
spec 12340 51 12341
spec 12335 278 12342
+ 2502 2262
+ 12094 2265
= 12345 12254
+ 1 255
= 9671 12347
spec 15 278 1387
spec 12348 51 12349
refl 12344
law 12351
subst 12346 2262 12331 12350 12352
+ 12204 1
+ 12094 9671
= 12354 12355
+ 12134 5
+ 12357 1
= 12358 12336
all 12359
spec 23 2502 1387
spec 12360 278 12361
spec 12356 51 12362
subst 12330 12344 12332 12353 12363
subst 12330 12332 12201 12343 12364
s 12200
= 1 12329
+ 12200 0
s 12368
+ 12204 0
s 12370
= 12371 193
add0 12200
law 12373
refl 12369
law 12375
subst 12372 12368 12200 12374 12376
addS 12200 0
law 12378
subst 12330 12369 12366 12377 12379
refl 12328
law 12381
subst 12367 12328 12366 12380 12382
= 10290 193
= 10289 1
+ 51 127
* 12386 278
* 12331 255
= 12388 1
+ 278 2502
spec 12348 2502 12349
+ 5297 2502
+ 5179 12094
+ 1 12094
= 12393 12394
spec 56 278 1387
refl 12392
law 12397
subst 12395 5297 278 12396 12398
* 12331 1
+ 55 1329
= 12400 12401
spec 3178 127 3179
spec 12402 278 12403
subst 12389 12392 12390 12399 12404
subst 12389 12390 12200 12391 12405
= 10289 1332
= 704 1
+ 127 51
= 9659 11023
spec 15 127 1387
spec 12410 51 12411
= 1 2262
= 2262 1
+ 127 0
s 12415
+ 278 0
s 12417
= 12418 193
add0 127
law 12420
refl 12416
law 12422
subst 12419 12415 127 12421 12423
addS 127 0
law 12425
subst 12414 12416 702 12424 12426
refl 12409
law 12428
subst 12413 12409 702 12427 12429
subst 12408 12409 12386 12412 12430
refl 8555
law 12432
subst 12407 702 12386 12431 12433
subst 12385 12387 12200 12406 12434
refl 8556
law 12436
subst 12384 8555 12200 12435 12437
subst 12327 12366 12328 12383 12438
subst 12327 12328 12201 12365 12439
refl 12324
law 12441
subst 12326 8556 12201 12440 12442
= 12055 10295
spec 2980 1 2981
refl 12051
law 12446
subst 12444 8 13 12445 12447
subst 12199 12324 12202 12443 12448
subst 12199 12202 12092 12323 12449
refl 12052
law 12451
subst 12198 12051 12092 12450 12452
subst 12087 12093 12085 12197 12453
subst 12086 12052 12085 12454 12452
+ 12082 12209
+ 12097 127
+ 12096 12457
+ 17 12458
+ 12459 12212
= 12460 1
+ 12077 12081
+ 12076 12462
+ 1 12463
+ 5 12464
+ 1328 12458
+ 12095 12466
+ 5 12467
+ 17 12468
= 12469 1
+ 5 12463
+ 1 12471
+ 17 12467
+ 5 12473
= 12474 8
= 12473 1
+ 5 12462
+ 12076 12477
+ 17 12466
+ 12095 12479
= 12480 12115
+ 17 12122
+ 1328 25
= 12482 12483
+ 5 113
= 12150 12485
all 12486
spec 34 5 1387
spec 12487 12077 12488
spec 12484 12081 12489
refl 12478
law 12491
subst 12481 12477 12083 12490 12492
+ 17 12115
+ 12095 25
= 12494 12495
spec 12487 12076 12488
spec 12496 12462 12497
subst 12476 12478 12084 12493 12498
refl 12472
law 12500
subst 12475 12471 12084 12499 12501
spec 12487 1 12488
spec 32 12463 12503
subst 12470 12472 12085 12502 12504
+ 12081 12209
+ 5 12506
+ 12458 12212
+ 17 12508
= 12509 25
= 12508 1
+ 12077 12080
+ 12076 12512
+ 1 12513
+ 12078 12514
+ 1328 12457
+ 12095 12516
+ 5 12517
+ 12096 12518
= 12519 1
+ 12078 12513
+ 1 12521
+ 12096 12517
+ 5 12523
= 12524 8
= 12523 1
+ 12078 12512
+ 12076 12527
+ 12096 12516
+ 12095 12529
= 12530 12115
+ 12096 12122
+ 12096 1
+ 1328 12533
= 12532 12534
+ 12135 1
+ 5 12536
= 12138 12537
all 12538
spec 34 12078 1387
spec 12539 12077 12540
spec 12535 12080 12541
refl 12528
law 12543
subst 12531 12527 12462 12542 12544
+ 12096 12115
+ 12095 12533
= 12546 12547
spec 12539 12076 12540
spec 12548 12512 12549
subst 12526 12528 12463 12545 12550
refl 12522
law 12552
subst 12525 12521 12463 12551 12553
+ 12096 8
+ 5 12533
= 12555 12556
spec 12539 1 12540
spec 12557 12513 12558
subst 12520 12522 12464 12554 12559
+ 12080 12209
+ 12078 12561
+ 12457 12212
+ 12096 12563
= 12564 12533
= 12563 1
+ 12077 112
+ 12076 12567
+ 1 12568
+ 12079 12569
+ 1328 127
+ 12095 12571
+ 5 12572
+ 12097 12573
= 12574 1
+ 12079 12568
+ 1 12576
+ 12097 12572
+ 5 12578
= 12579 8
= 12578 1
+ 12079 12567
+ 12076 12582
+ 12097 12571
+ 12095 12584
= 12585 12115
+ 12097 12122
+ 1328 12131
= 12587 12588
* 112 262
+ 12590 8
+ 12590 1
+ 5 12592
= 12591 12593
all 12594
spec 34 12079 1387
spec 12595 12077 12596
spec 12589 112 12597
refl 12583
law 12599
subst 12586 12582 12512 12598 12600
+ 12097 12115
+ 12095 12131
= 12602 12603
spec 12595 12076 12596
spec 12604 12567 12605
subst 12581 12583 12513 12601 12606
refl 12577
law 12608
subst 12580 12576 12513 12607 12609
+ 12097 8
+ 5 12131
= 12611 12612
spec 12595 1 12596
spec 12613 12568 12614
subst 12575 12577 12514 12610 12615
+ 112 12209
+ 12079 12617
+ 127 12212
+ 12097 12619
= 12620 12131
= 12619 1
+ 112 12208
+ 1 12623
+ 127 12211
+ 5 12625
= 12626 8
= 12625 1
+ 112 12077
+ 12076 12629
+ 127 1328
+ 12095 12631
= 12632 12115
= 128 11019
spec 15 112 1387
spec 12634 12077 12635
refl 12630
law 12637
subst 12633 12629 12567 12636 12638
+ 127 12115
+ 12095 128
= 12640 12641
+ 278 8
+ 5 9659
= 12643 12644
all 12645
spec 34 112 1387
spec 12646 12076 12647
spec 12642 12077 12648
subst 12628 12630 12568 12639 12649
refl 12624
law 12651
subst 12627 12623 12568 12650 12652
spec 12646 1 12647
spec 3603 12208 12654
subst 12622 12624 12569 12653 12655
refl 12618
law 12657
subst 12621 12617 12569 12656 12658
+ 12457 1
+ 12097 128
= 12660 12661
+ 12590 5
+ 12663 1
= 12664 12591
all 12665
spec 23 12079 1387
spec 12666 112 12667
spec 12662 12209 12668
subst 12566 12618 12570 12659 12669
subst 12566 12570 12514 12616 12670
refl 12562
law 12672
subst 12565 12561 12514 12671 12673
+ 12458 1
+ 12096 12660
= 12675 12676
spec 12140 12080 12141
spec 12677 12209 12678
subst 12511 12562 12515 12674 12679
subst 12511 12515 12464 12560 12680
refl 12507
law 12682
subst 12510 12506 12464 12681 12683
+ 12459 1
+ 17 12675
= 12685 12686
spec 12152 12081 12153
spec 12687 12209 12688
subst 12461 12507 12465 12684 12689
subst 12461 12465 12085 12505 12690
+ 12082 10856
+ 12459 12068
= 12693 12685
= 12068 1
* 12201 1
* 12205 5
= 12697 1
* 12200 1
+ 55 12699
* 12204 5
+ 234 12701
= 12702 1
+ 1 12699
+ 5 12701
= 12705 8
= 12701 1
* 2502 1
+ 12708 1329
* 12094 5
+ 12710 2248
= 12711 1
+ 12076 1329
+ 12095 2248
= 12714 12115
= 1787 1332
spec 66 278 1387
spec 12716 1 12717
refl 12713
law 12719
subst 12715 1329 12077 12718 12720
+ 1 2248
= 12711 12722
= 12710 1
* 127 12077
* 278 1328
= 12726 1
* 2677 278
* 12079 1
* 5 1329
= 12729 12730
spec 85 127 2694
spec 12731 278 12732
* 2721 278
* 2926 255
= 12735 1332
= 1329 12077
spec 66 127 1387
spec 12737 1 12738
refl 12734
law 12740
subst 12736 2721 2677 12739 12741
= 1 12735
* 2248 1
* 255 59
= 12744 12745
all 12746
spec 86 127 1387
spec 12747 1 12748
spec 2929 278 12749
subst 12743 12734 12725 12750 12741
subst 12727 12734 12728 12742 12751
subst 12727 12728 12076 12733 12752
* 127 1329
* 278 2248
= 12755 1329
refl 12754
law 12757
subst 12756 1329 12077 12718 12758
* 12094 1
* 278 1787
= 12760 12761
spec 12747 278 12748
spec 12762 1 12763
subst 12724 12754 12725 12759 12764
subst 12724 12725 12076 12753 12765
refl 12709
law 12767
subst 12723 12708 12076 12766 12768
subst 12712 12713 12208 12721 12769
* 12204 1
+ 12760 1787
= 12771 12772
* 12357 1
* 12134 1
+ 12775 59
= 12774 12776
all 12777
spec 80 2502 1387
spec 12778 278 12779
spec 12773 1 12780
subst 12707 12709 12208 12770 12781
refl 12704
law 12783
subst 12706 12699 12208 12782 12784
+ 1 12701
= 12702 12786
spec 56 1 1387
refl 12700
law 12789
subst 12787 55 1 12788 12790
subst 12703 12704 12209 12785 12791
* 12205 1
+ 55 12771
= 12793 12794
spec 3178 12200 3179
spec 12795 1 12796
subst 12698 12700 12209 12792 12797
= 12068 64
subst 12799 8556 12201 12440 12071
subst 12695 12696 12209 12798 12800
refl 12692
law 12802
subst 12694 10856 12209 12801 12803
+ 1 12068
= 12074 12805
= 12065 1
= 12065 11019
= 12064 1
= 12064 70
refl 12058
law 12811
subst 12810 8556 12201 12440 12812
subst 12809 12235 12089 12275 12813
refl 12059
law 12815
subst 12808 12058 12089 12814 12816
subst 12807 12118 12082 12156 12817
+ 12059 10856
refl 12819
law 12820
subst 12806 12059 12082 12818 12821
subst 12075 12692 12456 12804 12822
subst 12075 12456 12085 12691 12823
subst 12075 12085 12052 12455 12824
subst 12067 10856 17 12073 12825
subst 12057 12059 255 12063 12826
mp 12053 12054 12827
intro 12828
mp 12050 1387 12829
intro 12830
gen 12831
mp 12044 1387 12832
intro 12833
dne 12834
mp 12041 1387 12835
intro 12836
gen 12837
mp 608 12036 12838
intro 12839
dne 12840
mp 622 12030 12841
intro 12842
intro 12843
intro 12844
gen 12845
gen 12846
gen 12847
gen 12848
gen 12849
mp 632 12023 12850
intro 12851
+ 2422 17
* 794 12853
+ 112 12854
= 12855 1
+ 17 2444
+ 5 12857
+ 2442 12858
+ 3190 12859
+ 2576 12860
+ 64 12861
* 5 12853
+ 12863 112
* 12864 702
+ 12865 17
= 1 12866
= 12866 1
+ 2442 12857
+ 3190 12869
+ 2576 12870
+ 64 12871
+ 12872 5
+ 112 2463
+ 2461 12874
+ 3192 12875
+ 2583 12876
+ 2447 12877
+ 12878 17
= 12879 1
+ 12871 5
+ 64 12881
+ 12877 17
+ 2447 12883
+ 2447 1
= 12884 12885
= 12883 1
+ 12870 5
+ 2576 12888
+ 12876 17
+ 2583 12890
= 12891 2716
= 12890 1
+ 12869 5
+ 3190 12894
+ 12875 17
+ 3192 12896
+ 3192 1
= 12897 12898
= 12896 1
+ 12857 5
+ 2442 12901
+ 12874 17
+ 2461 12903
+ 2461 1
= 12904 12905
= 12903 1
+ 5 2444
+ 17 12908
+ 112 25
+ 17 113
= 12910 12911
spec 3604 5 3605
spec 12912 2444 12913
+ 2444 5
+ 17 12915
+ 2463 17
+ 112 12917
= 12918 113
+ 2463 1
+ 1 2463
= 12920 12921
spec 15 2444 1387
spec 12922 5 12923
refl 12916
law 12925
subst 12919 12915 12908 12924 12926
+ 12874 1
+ 112 12920
= 12928 12929
+ 3728 1
= 12931 3601
all 12932
spec 23 17 1387
spec 12933 2444 12934
spec 12930 5 12935
subst 12907 12916 12909 12927 12936
subst 12907 12909 12858 12914 12937
refl 12902
law 12939
subst 12906 12901 12858 12938 12940
+ 12875 1
+ 2461 12928
= 12942 12943
+ 2480 5
+ 12945 1
+ 2480 8
= 12946 12947
all 12948
spec 23 2442 1387
spec 12949 12857 12950
spec 12944 5 12951
subst 12900 12902 12859 12941 12952
refl 12895
law 12954
subst 12899 12894 12859 12953 12955
+ 12876 1
+ 3192 12942
= 12957 12958
* 17 2502
+ 12960 5
+ 12961 1
+ 12960 8
= 12962 12963
all 12964
spec 23 3190 1387
spec 12965 12869 12966
spec 12959 5 12967
subst 12893 12895 12860 12956 12968
refl 12889
law 12970
subst 12892 12888 12860 12969 12971
+ 12877 1
+ 2583 12957
= 12973 12974
* 17 4334
+ 12976 5
+ 12977 1
+ 12976 8
= 12978 12979
all 12980
spec 23 2576 1387
spec 12981 12870 12982
spec 12975 5 12983
subst 12887 12889 12861 12972 12984
refl 12882
law 12986
subst 12886 12881 12861 12985 12987
+ 12878 1
+ 2447 12973
= 12989 12990
+ 12915 1
+ 2444 8
= 12992 12993
all 12994
spec 23 64 1387
spec 12995 12871 12996
spec 12991 5 12997
subst 12880 12882 12862 12988 12998
= 12866 42
= 12865 1
+ 3190 17
+ 64 13002
* 13003 3741
+ 3192 112
+ 2447 13005
* 13006 12386
= 13007 1
+ 64 2576
+ 13009 12870
+ 2447 2583
+ 13011 1
+ 2447 2716
= 13012 13013
spec 12995 2576 12996
spec 13014 12870 13015
* 64 3741
* 13002 3741
+ 13017 13018
* 2447 12386
* 13005 12386
+ 13020 13021
= 13022 1
+ 13009 13018
+ 13011 13021
= 13025 13012
= 13021 1
+ 3190 2442
+ 13028 12857
+ 3192 2461
+ 13030 1
+ 3192 12905
= 13031 13032
spec 12965 2442 12966
spec 13033 12857 13034
* 3190 3741
* 17 3741
+ 13036 13037
* 3192 12386
* 112 12386
+ 13039 13040
= 13041 1
+ 13028 13037
+ 13030 13040
= 13044 13031
= 13040 1
+ 3744 2444
+ 3746 2463
= 13048 12921
refl 13047
law 13050
subst 13049 3744 17 3750 13051
spec 3756 112 3757
subst 13046 13047 12857 13052 13053
refl 13043
law 13055
subst 13045 13037 12857 13054 13056
+ 1 13040
= 13041 13058
= 13039 1
* 3190 51
* 3190 112
+ 13061 13062
* 3192 51
* 3192 127
+ 13064 13065
= 13066 1
+ 3190 13062
+ 3192 13065
= 13069 12898
= 13065 1
* 2444 112
* 1 13072
* 2463 127
* 5 13074
= 13075 59
spec 3237 112 3238
refl 13073
law 13078
subst 13076 13072 2431 13077 13079
* 3192 1
* 5 3235
= 13081 13082
spec 85 2444 2694
spec 13083 112 13084
subst 13071 13073 2442 13080 13085
refl 13068
law 13087
subst 13070 13062 2442 13086 13088
+ 1 13065
= 13066 13090
spec 53 3190 1387
refl 13063
law 13093
subst 13091 13061 3190 13092 13094
subst 13067 13068 13028 13089 13095
* 3192 233
+ 13064 13081
= 13097 13098
* 12960 8
* 12960 5
* 12960 1
+ 13101 13102
= 13100 13103
all 13104
spec 74 3190 1387
spec 13105 51 13106
spec 13099 112 13107
subst 13060 13063 13028 13096 13108
refl 13038
law 13110
subst 13059 13036 13028 13109 13111
subst 13042 13043 13029 13057 13112
* 13005 1
+ 13081 386
= 13114 13115
* 12961 1
+ 13102 59
= 13117 13118
all 13119
spec 80 3190 1387
spec 13120 17 13121
spec 13116 3741 13122
subst 13027 13038 13029 13113 13123
subst 13027 13029 12870 13035 13124
refl 13024
law 13126
subst 13026 13018 12870 13125 13127
+ 1 13021
= 13022 13129
= 13020 1
* 64 51
+ 13132 2836
* 2447 51
* 2447 127
+ 13134 13135
= 13136 1
+ 64 2836
+ 2447 13135
= 13139 12885
refl 13138
law 13141
subst 13140 2836 2576 2841 13142
+ 1 13135
= 13136 13144
spec 53 64 1387
refl 13133
law 13147
subst 13145 13132 64 13146 13148
subst 13137 13138 13009 13143 13149
* 2447 233
+ 13134 2837
= 13151 13152
* 2444 8
+ 3254 2628
= 13154 13155
all 13156
spec 74 64 1387
spec 13157 51 13158
spec 13153 112 13159
subst 13131 13133 13009 13150 13160
refl 13019
law 13162
subst 13130 13017 13009 13161 13163
subst 13023 13024 13010 13128 13164
* 13006 1
+ 2837 13114
= 13166 13167
* 12915 1
+ 2628 59
= 13169 13170
all 13171
spec 80 64 1387
spec 13172 13002 13173
spec 13168 3741 13174
subst 13008 13019 13010 13165 13175
subst 13008 13010 12872 13016 13176
* 13003 249
* 13006 702
= 13179 13166
= 702 1
spec 12634 51 12635
= 1 12409
= 12409 1
+ 112 0
s 13185
= 12416 193
add0 112
law 13188
refl 13186
law 13190
subst 13187 13185 112 13189 13191
addS 112 0
law 13193
subst 13184 13186 249 13192 13194
refl 3333
law 13196
subst 13183 3333 249 13195 13197
subst 13181 3333 3741 13182 13198
refl 13178
law 13200
subst 13180 249 3741 13199 13201
* 1 702
= 12865 13203
= 12864 1
+ 64 3190
+ 13206 17
+ 2447 3192
+ 13208 1
+ 2447 12898
= 13209 13210
spec 12995 3190 12996
spec 13211 17 13212
= 12864 3449
= 12863 1
* 1 12908
* 5 25
+ 2447 59
= 13217 13218
spec 73 5 12293
spec 13219 2444 13220
= 12863 59
= 12853 1
= 12853 42
refl 589
law 13225
subst 13224 495 2444 3267 13226
subst 13223 12915 12908 12924 13227
refl 592
law 13229
subst 13222 589 12908 13228 13230
subst 13215 13216 13206 13221 13231
refl 593
law 13233
subst 13214 592 13206 13232 13234
subst 13205 13207 13003 13213 13235
refl 594
law 13237
subst 13204 593 13003 13236 13238
subst 13001 13178 13004 13202 13239
subst 13001 13004 12872 13177 13240
refl 595
law 13242
subst 13000 594 12872 13241 13243
subst 12868 12873 12862 12999 13244
subst 12867 595 12862 13245 13243
+ 2442 12908
+ 3190 13247
+ 2576 13248
+ 64 13249
+ 17 13250
+ 17 2463
+ 2461 13252
+ 3192 13253
+ 2583 13254
+ 2447 13255
+ 112 13256
= 13257 1
+ 17 13249
+ 64 13259
+ 112 13255
+ 2447 13261
= 13262 12885
= 13261 1
+ 17 13248
+ 2576 13265
+ 112 13254
+ 2583 13267
= 13268 2716
= 13267 1
+ 17 13247
+ 3190 13271
+ 112 13253
+ 3192 13273
= 13274 12898
= 13273 1
+ 2442 12909
+ 112 13252
+ 2461 13278
= 13279 12905
refl 13277
law 13281
subst 13280 12909 12858 12914 13282
+ 112 12905
+ 2461 113
= 13284 13285
spec 3604 2442 3605
spec 13286 12908 13287
subst 13276 13277 12859 13283 13288
refl 13272
law 13290
subst 13275 13271 12859 13289 13291
+ 112 12898
+ 3192 113
= 13293 13294
spec 3604 3190 3605
spec 13295 13247 13296
subst 13270 13272 12860 13292 13297
refl 13266
law 13299
subst 13269 13265 12860 13298 13300
+ 112 2716
+ 2583 113
= 13302 13303
spec 3604 2576 3605
spec 13304 13248 13305
subst 13264 13266 12861 13301 13306
refl 13260
law 13308
subst 13263 13259 12861 13307 13309
+ 112 12885
+ 2447 113
= 13311 13312
spec 3604 64 3605
spec 13313 13249 13314
subst 13258 13260 12862 13310 13315
= 12855 113
= 12854 1
+ 1 1363
+ 51 13319
* 13320 12908
+ 5 2453
+ 51 13322
* 13323 13252
= 13324 1
+ 2576 13028
+ 64 13326
+ 12908 13327
+ 2583 13030
+ 2447 13329
+ 13252 13330
= 13331 1
+ 2442 2444
+ 3190 13333
+ 2576 13334
+ 64 13335
+ 5 13336
+ 2461 2463
+ 3192 13338
+ 2583 13339
+ 2447 13340
+ 17 13341
= 13342 1
+ 5 13335
+ 64 13344
+ 17 13340
+ 2447 13346
= 13347 12885
= 13346 1
+ 5 13334
+ 2576 13350
+ 17 13339
+ 2583 13352
= 13353 2716
= 13352 1
+ 5 13333
+ 3190 13356
+ 17 13338
+ 3192 13358
= 13359 12898
+ 17 12905
+ 2461 25
= 13361 13362
spec 12487 2442 12488
spec 13363 2444 13364
refl 13357
law 13366
subst 13360 13356 13247 13365 13367
+ 17 12898
+ 3192 25
= 13369 13370
spec 12487 3190 12488
spec 13371 13333 13372
subst 13355 13357 13248 13368 13373
refl 13351
law 13375
subst 13354 13350 13248 13374 13376
+ 17 2716
+ 2583 25
= 13378 13379
spec 12487 2576 12488
spec 13380 13334 13381
subst 13349 13351 13249 13377 13382
refl 13345
law 13384
subst 13348 13344 13249 13383 13385
+ 17 12885
+ 2447 25
= 13387 13388
spec 12487 64 12488
spec 13389 13335 13390
subst 13343 13345 13250 13386 13391
+ 2444 13327
+ 5 13393
+ 2463 13330
+ 17 13395
= 13396 25
= 13395 1
+ 2444 13326
+ 64 13399
+ 2463 13329
+ 2447 13401
= 13402 12885
= 13401 1
+ 2444 13028
+ 2576 13405
+ 2463 13030
+ 2583 13407
= 13408 2716
= 13407 1
+ 2444 2442
+ 3190 13411
+ 2463 2461
+ 3192 13413
= 13414 12898
spec 12922 2442 12923
refl 13412
law 13417
subst 13415 13411 13333 13416 13418
+ 2463 12898
+ 3192 12920
= 13420 13421
+ 2502 8
+ 2502 1
+ 5 13424
= 13423 13425
all 13426
spec 34 2444 1387
spec 13427 3190 13428
spec 13422 2442 13429
subst 13410 13412 13334 13419 13430
refl 13406
law 13432
subst 13409 13405 13334 13431 13433
+ 2463 2716
+ 2583 12920
= 13435 13436
spec 13427 2576 13428
spec 13437 13028 13438
subst 13404 13406 13335 13434 13439
refl 13400
law 13441
subst 13403 13399 13335 13440 13442
+ 2463 12885
+ 2447 12920
= 13444 13445
spec 13427 64 13428
spec 13446 13326 13447
subst 13398 13400 13336 13443 13448
refl 13394
law 13450
subst 13397 13393 13336 13449 13451
+ 13252 1
+ 17 12920
= 13453 13454
spec 12152 2444 12153
spec 13455 13327 13456
subst 13332 13394 13337 13452 13457
subst 13332 13337 13250 13392 13458
* 51 12908
* 13319 12908
+ 13460 13461
* 51 13252
* 13322 13252
+ 13463 13464
= 13465 1
+ 12908 13461
+ 13252 13464
= 13468 13453
= 13464 1
+ 2576 2442
+ 13206 13471
+ 2583 2461
+ 13208 13473
= 13474 1
+ 3190 13471
+ 64 13476
+ 3192 13473
+ 2447 13478
= 13479 12885
+ 3192 2716
+ 2583 12898
= 13481 13482
+ 12960 1
+ 5 13484
= 12963 13485
all 13486
spec 34 3190 1387
spec 13487 2576 13488
spec 13483 2442 13489
refl 13477
law 13491
subst 13480 13476 13326 13490 13492
spec 13211 13471 13212
subst 13475 13477 13327 13493 13494
* 1363 12908
+ 13216 13496
* 5 13252
* 2453 13252
+ 13498 13499
= 13500 1
+ 13206 13496
+ 13208 13499
= 13503 13209
= 13499 1
* 1363 2444
+ 2879 13506
* 2453 2463
+ 2882 13508
= 13509 1
+ 2576 13506
+ 2583 13508
= 13512 2716
= 13508 1
* 112 2444
* 1 13515
* 127 2463
* 5 13517
= 13518 59
= 13517 1
* 495 112
* 2422 127
= 13522 2677
refl 13521
law 13524
subst 13523 495 2444 3267 13525
= 1 13522
* 2422 1
* 127 386
= 13528 13529
spec 2930 17 2931
spec 13530 112 13531
subst 13527 13521 13515 13532 13525
subst 13520 13521 13072 13526 13533
subst 13520 13072 2431 13077 13534
refl 13516
law 13536
subst 13519 13515 2431 13535 13537
spec 2900 2444 2901
subst 13514 13516 2442 13538 13539
refl 13511
law 13541
subst 13513 13506 2442 13540 13542
+ 1 13508
= 13509 13544
refl 13507
law 13546
subst 13545 2879 2576 2903 13547
subst 13510 13511 13471 13543 13548
* 2453 25
+ 2882 2898
= 13550 13551
spec 2955 5 2956
spec 13552 2444 13553
subst 13505 13507 13471 13549 13554
refl 13502
law 13556
subst 13504 13496 13471 13555 13557
+ 1 13499
= 13500 13559
refl 13497
law 13561
subst 13560 13216 13206 13221 13562
subst 13501 13502 13472 13558 13563
* 13322 1
+ 59 2898
= 13565 13566
spec 79 1363 12319
spec 13567 12908 13568
subst 13470 13497 13472 13564 13569
subst 13470 13472 13327 13495 13570
refl 13467
law 13572
subst 13469 13461 13327 13571 13573
+ 1 13464
= 13465 13575
= 13463 1
* 51 2444
+ 234 13578
* 51 2463
+ 6289 13580
= 13581 1
+ 5 13578
+ 17 13580
= 13584 25
spec 56 2444 1387
refl 13583
law 13587
subst 13585 13578 2444 13586 13588
+ 1 13580
= 13581 13590
spec 56 5 1387
refl 13579
law 13593
subst 13591 234 5 13592 13594
subst 13582 13583 12908 13589 13595
* 51 25
+ 6289 55
= 13597 13598
spec 4038 5 4039
spec 13599 2444 13600
subst 13577 13579 12908 13596 13601
refl 13462
law 13603
subst 13576 13460 12908 13602 13604
subst 13466 13467 13328 13574 13605
* 13323 1
+ 55 13565
= 13607 13608
spec 3178 13319 3179
spec 13609 12908 13610
subst 13325 13462 13328 13606 13611
subst 13325 13328 13250 13459 13612
* 13320 589
* 13323 12853
= 13615 13607
refl 13614
law 13617
subst 13616 589 12908 13228 13618
* 1 12853
= 12854 13620
= 794 1
+ 13319 51
+ 13322 51
= 13624 1
+ 51 1363
+ 1 13626
+ 5 233
= 13628 3935
spec 34 1 1387
spec 33 51 13630
spec 13629 1363 13631
+ 1363 51
+ 1 13633
+ 2453 51
+ 5 13635
= 13636 8
+ 1 2453
= 2860 13638
spec 15 1363 1387
spec 13639 51 13640
refl 13634
law 13642
subst 13637 13633 13626 13641 13643
+ 13322 1
+ 5 2860
= 13645 13646
spec 22 1363 12194
spec 13647 51 13648
subst 13625 13634 13627 13644 13649
subst 13625 13627 13320 13632 13650
s 13319
= 1 13624
+ 13319 0
s 13654
+ 13322 0
s 13656
= 13657 193
add0 13319
law 13659
refl 13655
law 13661
subst 13658 13654 13319 13660 13662
addS 13319 0
law 13664
subst 13625 13655 13652 13663 13665
refl 13623
law 13667
subst 13653 13623 13652 13666 13668
= 794 193
= 709 1
* 12386 5
= 13672 1
+ 234 2649
= 13674 1
+ 1 386
+ 5 2649
= 13677 8
refl 13676
law 13679
subst 13678 386 1363 2921 13680
+ 1 2649
= 13674 13682
refl 4048
law 13684
subst 13683 55 1 12788 13685
subst 13675 13676 13319 13681 13686
* 12386 1
+ 55 2721
= 13688 13689
spec 3178 112 3179
spec 13690 1 13691
subst 13673 4048 13319 13687 13692
= 709 64
refl 435
law 13695
subst 13694 249 3741 13199 13696
subst 13671 4047 13319 13693 13697
refl 588
law 13699
subst 13670 435 13319 13698 13700
subst 13622 13652 13623 13669 13701
subst 13622 13623 13320 13651 13702
refl 590
law 13704
subst 13621 588 13320 13703 13705
subst 13318 13614 13321 13619 13706
subst 13318 13321 13250 13613 13707
refl 591
law 13709
subst 13317 590 13250 13708 13710
subst 12856 13251 12862 13316 13711
subst 12856 12862 595 13246 13712
gen 13713
gen 13714
gen 13715
gen 13716
mp 600 12852 13717
intro 13718
imp 569 11618
all 13720
imp 13721 89
all 13722
imp 13723 89
imp 204 13724
all 13725
spec 13725 1 1387
spec 92 1 1387
mp 92 13727 13728
intro 13729
imp 434 11618
all 13731
imp 13732 89
all 13733
imp 13734 89
imp 525 13735
imp 13725 13736
all 13737
= 7 0
imp 13739 89
all 13740
imp 13741 89
imp 13742 578
all 13743
imp 13744 89
all 13745
imp 13746 89
imp 97 13747
ind 13725
* 6 112
s 13750
* 13751 1
* 450 0
s 13753
= 13752 13754
imp 13755 89
all 13756
imp 13757 89
imp 13742 13758
all 13759
spec 13745 0 1387
spec 181 1 1387
imp 97 186
imp 10159 13763
= 250 17
imp 13765 89
all 13766
imp 13767 89
imp 108 10188
imp 13768 13769
all 13770
spec 125 193 1387
spec 13771 0 13772
spec 13764 1 13773
mp 13742 13774 1387
spec 97 1 1387
mp 97 13775 13776
mp 180 13762 13777
intro 13778
dne 13779
intro 13780
gen 13781
mp 13760 13761 13782
intro 13783
intro 13784
mp 13748 13749 13785
spec 10815 5 10816
mp 102 13787 10818
mp 525 13788 1387
mp 204 1387 13789
= 7 702
imp 13791 89
all 13792
imp 13793 89
* 10290 17
s 13795
= 11628 13796
imp 13797 89
all 13798
imp 13799 89
imp 13794 13800
all 13801
imp 13802 89
all 13803
imp 13804 89
* 530 5
= 13806 11839
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
= 113 112
imp 13813 89
all 13814
imp 13815 89
* 656 5
= 13817 11850
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 11611 13824
imp 11778 13825
imp 10288 13826
imp 10281 13827
imp 9829 10338
imp 377 13829
all 13830
* 813 5
s 11875
= 13832 13833
imp 13834 89
all 13835
imp 13836 89
imp 13837 89
all 13838
imp 13839 89
imp 525 13840
imp 10419 13841
imp 13831 13842
imp 10334 13843
all 13844
= 233 262
imp 13846 89
all 13847
imp 13848 89
= 59 290
imp 13850 89
all 13851
imp 13852 89
imp 510 13853
imp 377 13854
all 13855
* 845 5
* 5325 1
s 13858
= 13857 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
imp 525 13866
imp 521 13867
imp 13856 13868
imp 13849 13869
all 13870
all 13871
spec 546 112 1387
spec 13872 17 13873
spec 13845 17 13874
spec 13828 5 13875
mp 506 13876 1387
mp 517 13877 1387
spec 92 17 1387
mp 13816 13878 13879
mp 866 13880 1387
= 7 704
imp 13882 89
all 13883
imp 13884 89
* 11961 17
s 13886
= 11991 13887
imp 13888 89
all 13889
imp 13890 89
imp 13885 13891
all 13892
imp 13893 89
all 13894
imp 13895 89
= 7 933
imp 13897 89
all 13898
imp 13899 89
* 10564 1
* 10595 17
s 13902
= 13901 13903
imp 13904 89
all 13905
imp 13906 89
imp 13900 13907
all 13908
imp 13909 89
all 13910
imp 13911 89
* 127 13887
+ 13913 17
* 11961 13914
s 13915
= 11991 13916
imp 13917 89
all 13918
imp 13919 89
imp 13885 13920
all 13921
* 17 11839
+ 13923 1
spec 13910 13924 1387
* 845 1
= 13926 5
imp 13927 89
all 13928
imp 13929 89
s 12068
* 11677 13931
* 112 13931
+ 13933 5
* 10290 13934
s 13935
= 1 13916
* 11961 1
s 13938
* 127 13939
+ 13940 1
* 11961 13941
s 13942
* 11963 13939
= 13943 13944
* 10595 1
s 13946
* 5 13947
+ 13948 1
* 10595 13949
s 13950
* 10595 5
s 13952
* 13953 13947
= 13951 13954
all 13955
spec 557 10290 1387
spec 13956 112 13957
spec 13945 5 13958
refl 13936
law 13960
subst 13937 13936 13932 13959 13961
imp 2243 89
* 11963 13887
= 11991 13964
imp 13965 89
all 13966
imp 13967 89
* 10595 278
s 13969
= 13926 13970
imp 13971 89
all 13972
imp 13973 89
* 13970 5
= 13926 13975
imp 13976 89
all 13977
imp 13978 89
imp 13974 13979
= 11920 17
imp 13981 89
all 13982
imp 13983 89
= 11920 69
imp 13985 89
all 13986
imp 13987 89
imp 13984 13988
all 13989
* 193 255
s 13991
spec 397 13992 1387
spec 13990 11677 13993
spec 13980 13931 13994
= 7 278
imp 13996 89
all 13997
imp 13998 89
= 13901 13970
imp 14000 89
all 14001
imp 14002 89
imp 11990 14003
spec 14004 1 1387
spec 209 127 11565
spec 400 1 1387
spec 399 127 14007
mp 13885 14008 1387
mp 9667 14006 14009
mp 13963 14010 1387
mp 13999 14005 14011
mp 11995 13995 14012
mp 13968 1387 14013
intro 14014
* 10595 112
s 14016
* 13970 14017
= 13901 14018
imp 14019 89
all 14020
imp 14021 89
subst 1575 1 127 1387 1583
* 933 290
s 14024
* 14025 1
= 14026 5
imp 14027 89
all 14028
imp 14029 89
* 13931 11677
= 1 13964
* 11963 1
* 1 11963
= 14033 14034
spec 66 11677 1387
spec 14035 13931 14036
refl 13932
law 14038
subst 14032 13932 14031 14037 14039
* 9518 1
= 14041 13887
imp 14042 89
all 14043
imp 14044 89
= 14026 14017
imp 14046 89
all 14047
imp 14048 89
* 14017 5
= 14026 14050
imp 14051 89
all 14052
imp 14053 89
imp 14049 14054
* 935 288
s 14056
* 14057 1
= 14058 17
imp 14059 89
all 14060
imp 14061 89
= 14058 69
imp 14063 89
all 14064
imp 14065 89
imp 14062 14066
all 14067
spec 397 9489 1387
spec 14068 13931 14069
spec 14055 11677 14070
* 9489 17
= 14072 13931
spec 14043 17 1387
mp 14073 14074 1387
intro 14075
mp 14045 14071 14076
subst 14030 14031 13932 14040 14077
subst 14022 127 1 14023 14078
mp 13968 1387 14079
intro 14080
mp 13963 14015 14081
intro 14082
dne 14083
subst 13930 13932 13936 13962 14084
intro 14085
gen 14086
mp 13922 13925 14087
intro 14088
mp 13912 1387 14089
intro 14090
gen 14091
mp 13809 1387 14092
intro 14093
dne 14094
mp 13896 1387 14095
intro 14096
gen 14097
mp 13812 13881 14098
intro 14099
dne 14100
mp 13805 1387 14101
intro 14102
gen 14103
mp 13723 13790 14104
intro 14105
dne 14106
intro 14107
intro 14108
gen 14109
mp 13738 13786 14110
mp 13726 13730 14111
intro 14112
intro 14113
gen 14114
gen 14115
mp 587 13719 14116
intro 14117
s 148
* 17 14119
+ 14120 5
* 112 14121
s 14122
= 14123 1
* 5 2233
* 1 14125
+ 2640 2447
+ 14126 14127
+ 51 14128
s 495
* 14130 14119
= 1 14131
= 14131 1
+ 51 2447
+ 51 2640
* 14134 14135
+ 51 2444
+ 51 1360
* 14137 14138
= 14139 1
+ 14126 2447
+ 14135 14141
* 5 2431
+ 14143 2444
+ 14138 14144
= 14145 1
+ 2640 14141
+ 51 14147
+ 1360 14144
+ 51 14149
= 14150 233
+ 14143 1
+ 1360 14152
+ 14143 4330
= 14153 14154
+ 2409 8
+ 5 4405
= 14156 14157
all 14158
spec 34 2640 1387
spec 14159 14126 14160
spec 14155 2447 14161
refl 14148
law 14163
subst 14151 14147 14128 14162 14164
+ 14138 1
+ 51 4330
= 14166 14167
spec 3937 2640 3938
spec 14168 14141 14169
subst 14146 14148 14129 14165 14170
* 51 14135
* 2447 14135
+ 14172 14173
* 51 14138
* 2444 14138
+ 14175 14176
= 14177 1
+ 14135 14173
+ 14138 14176
= 14180 14166
= 14176 1
+ 2447 14126
+ 2444 1
+ 1 2444
= 14184 14185
spec 15 2447 1387
spec 14186 14126 14187
* 2447 2640
+ 13134 14189
* 2444 51
* 2444 1360
+ 14191 14192
= 14193 1
+ 2447 14189
+ 2444 14192
= 14196 14184
= 14192 1
* 5 3322
* 17 3373
= 14200 1
* 64 2233
spec 2839 2233 2840
* 59 2233
* 69 1353
= 14205 2574
refl 14204
law 14207
subst 14206 59 64 2847 14208
= 1 14205
spec 84 2233 2852
subst 14210 14204 14199 14211 14208
subst 14201 14204 14202 14209 14212
subst 14201 14202 14126 14203 14213
* 5 3646
* 17 3648
= 14216 70
refl 14215
law 14218
subst 14217 3646 3322 3664 14219
spec 2630 2640 2636
subst 14198 14215 14199 14220 14221
subst 14198 14199 14126 14214 14222
refl 14195
law 14224
subst 14197 14189 14126 14223 14225
+ 1 14192
= 14193 14227
spec 53 2447 1387
refl 14190
law 14230
subst 14228 13134 2447 14229 14231
subst 14194 14195 14183 14226 14232
* 2444 233
+ 14191 2628
= 14234 14235
* 2463 8
+ 3210 3235
= 14237 14238
all 14239
spec 74 2447 1387
spec 14240 51 14241
spec 14236 2640 14242
subst 14182 14190 14183 14233 14243
subst 14182 14183 14141 14188 14244
refl 14179
law 14246
subst 14181 14173 14141 14245 14247
+ 1 14176
= 14177 14249
= 14175 1
* 51 2640
+ 1573 14252
* 51 1360
+ 1573 14254
= 14255 1
+ 51 14252
+ 51 14254
= 14258 233
spec 56 2640 1387
refl 14257
law 14261
subst 14259 14252 2640 14260 14262
+ 1 14254
= 14255 14264
refl 14253
law 14266
subst 14265 1573 51 1612 14267
subst 14256 14257 14135 14263 14268
spec 4034 2640 4040
subst 14251 14253 14135 14269 14270
refl 14174
law 14272
subst 14250 14172 14135 14271 14273
subst 14178 14179 14142 14248 14274
* 14137 1
+ 55 2628
= 14276 14277
spec 3178 2447 3179
spec 14278 14135 14279
subst 14140 14174 14142 14275 14280
subst 14140 14142 14129 14171 14281
* 14134 548
* 14137 14119
= 14284 14276
= 14119 1
+ 2640 51
+ 1 1360
= 4330 14288
spec 15 2640 1387
spec 14289 51 14290
s 2640
+ 1360 51
= 1 14293
= 14293 1
+ 2640 0
s 14296
+ 1360 0
s 14298
= 14299 193
add0 2640
law 14301
refl 14297
law 14303
subst 14300 14296 2640 14302 14304
addS 2640 0
law 14306
subst 14295 14297 14292 14305 14307
refl 14287
law 14309
subst 14294 14287 14292 14308 14310
= 14119 193
refl 548
law 14313
subst 14312 70 2640 2701 14314
subst 14286 14292 14287 14311 14315
subst 14286 14287 14135 14291 14316
refl 14283
law 14318
subst 14285 548 14135 14317 14319
* 1 14119
= 14131 14321
= 14130 1
+ 2447 51
spec 14186 51 14187
s 2447
+ 2444 51
= 1 14327
= 14327 1
+ 2447 0
s 14330
+ 2444 0
s 14332
= 14333 193
add0 2447
law 14335
refl 14331
law 14337
subst 14334 14330 2447 14336 14338
addS 2447 0
law 14340
subst 14329 14331 14326 14339 14341
refl 14324
law 14343
subst 14328 14324 14326 14342 14344
= 14130 193
refl 553
law 14347
subst 14346 69 2447 2623 14348
subst 14323 14326 14324 14345 14349
subst 14323 14324 14134 14325 14350
refl 554
law 14352
subst 14322 553 14134 14351 14353
subst 14133 14283 14136 14320 14354
subst 14133 14136 14129 14282 14355
subst 14132 554 14129 14356 14353
+ 14128 51
+ 1360 2444
+ 14143 14359
+ 14360 51
= 14361 1
+ 51 14127
+ 14126 14363
+ 14143 233
+ 51 14152
= 14365 14366
* 17 2437
+ 14368 8
+ 14368 1
+ 5 14370
= 14369 14371
all 14372
spec 34 14126 1387
spec 14373 51 14374
spec 14367 14127 14375
+ 14127 51
+ 14126 14377
+ 14359 51
+ 14143 14379
= 14380 14152
= 14379 1
+ 2640 14134
+ 1360 233
= 14384 14167
spec 14159 51 14160
spec 14385 2447 14386
+ 2640 14324
+ 1360 14327
= 14389 4330
refl 14388
law 14391
subst 14390 14324 14134 14325 14392
+ 14359 1
+ 1360 14184
= 14394 14395
+ 4390 1
= 14397 14156
all 14398
spec 23 2640 1387
spec 14399 2447 14400
spec 14396 51 14401
subst 14382 14388 14383 14393 14402
subst 14382 14383 14363 14387 14403
refl 14378
law 14405
subst 14381 14377 14363 14404 14406
+ 14360 1
+ 14143 14394
= 14408 14409
+ 14368 5
+ 14411 1
= 14412 14369
all 14413
spec 23 14126 1387
spec 14414 14127 14415
spec 14410 51 14416
subst 14362 14378 14364 14407 14417
subst 14362 14364 14129 14376 14418
s 14128
= 1 14361
+ 14128 0
s 14422
+ 14360 0
s 14424
= 14425 193
add0 14128
law 14427
refl 14423
law 14429
subst 14426 14422 14128 14428 14430
addS 14128 0
law 14432
subst 14362 14423 14420 14431 14433
refl 14358
law 14435
subst 14421 14358 14420 14434 14436
= 14123 193
= 14122 1
* 1 2447
+ 14440 5
+ 1 14441
* 17 14442
+ 2445 17
+ 5 14444
* 112 14445
= 14446 1
* 17 14441
+ 70 14448
* 112 14444
+ 148 14450
= 14451 1
+ 2640 14448
+ 1360 14450
= 14454 4330
= 14450 1
* 17 14440
+ 14457 69
* 112 2445
+ 14459 495
= 14460 1
+ 14126 69
+ 14143 495
= 14463 14152
refl 14462
law 14465
subst 14464 69 2447 2623 14466
+ 1 495
= 14460 14468
= 14459 1
* 17 2447
* 1 14471
* 5 13515
= 14473 59
= 13515 1
* 2447 17
spec 2630 17 2636
* 69 17
= 13521 1363
refl 14478
law 14480
subst 14479 69 2447 2623 14481
= 1 13521
spec 2648 17 2655
subst 14483 14478 14471 14484 14481
subst 14475 14478 14476 14482 14485
subst 14475 14476 14125 14477 14486
refl 14472
law 14488
subst 14474 14471 14125 14487 14489
* 2640 2447
spec 2693 2447 2695
* 70 2447
* 148 2444
= 14494 3190
refl 14493
law 14496
subst 14495 70 2640 2701 14497
= 1 14494
spec 2633 2447 2706
subst 14499 14493 14457 14500 14497
subst 14470 14493 14491 14498 14501
subst 14470 14491 14472 14492 14502
subst 14470 14472 14126 14490 14503
refl 14458
law 14505
subst 14469 14457 14126 14504 14506
subst 14461 14462 14141 14467 14507
+ 2445 1
* 112 14509
+ 14459 386
= 14510 14511
spec 2724 14440 2725
spec 14512 5 14513
subst 14456 14458 14141 14508 14514
refl 14453
law 14516
subst 14455 14448 14141 14515 14517
+ 1 14450
= 14451 14519
refl 14449
law 14521
subst 14520 70 2640 2701 14522
subst 14452 14453 14147 14518 14523
spec 2724 1 2725
spec 2866 14441 14525
subst 14447 14449 14147 14524 14526
subst 14447 14147 14128 14162 14527
= 14122 386
= 14121 1
+ 14441 1
+ 14444 5
= 14532 1
+ 14440 13
+ 2445 8
+ 5 14509
= 14535 14536
+ 2464 8
+ 2464 1
+ 5 14539
= 14538 14540
all 14541
spec 34 14440 1387
spec 14542 1 14543
spec 14537 5 14544
+ 14440 8
+ 2445 18
= 14547 14509
refl 14546
law 14549
subst 14548 8 13 12445 14550
+ 14444 1
+ 2445 25
= 14552 14553
+ 2464 5
+ 14555 1
= 14556 14538
all 14557
spec 23 14440 1387
spec 14558 5 14559
spec 14554 1 14560
subst 14533 14546 14534 14551 14561
subst 14533 14534 14442 14545 14562
= 14121 13
= 14120 1
* 5 14135
* 17 14138
= 14567 1
+ 5 14440
spec 2980 14440 2981
* 5 2640
+ 12245 14571
+ 3744 2667
= 14573 1
+ 5 14571
+ 17 2667
= 14576 25
= 2667 1
* 64 17
spec 2839 17 2840
* 59 17
= 2675 1363
refl 14581
law 14583
subst 14582 59 64 2847 14584
= 1 2675
spec 84 17 2852
subst 14586 14581 14571 14587 14584
subst 14578 14581 14579 14585 14588
subst 14578 14579 14440 14580 14589
refl 14575
law 14591
subst 14577 14571 14440 14590 14592
+ 1 2667
= 14573 14594
refl 14572
law 14596
subst 14595 12245 5 12265 14597
subst 14574 14575 14569 14593 14598
spec 12272 2640 12273
subst 14568 14572 14569 14599 14600
subst 14568 14569 14441 14570 14601
= 14120 70
refl 549
law 14604
subst 14603 548 14135 14317 14605
subst 14565 14566 14441 14602 14606
refl 550
law 14608
subst 14564 549 14441 14607 14609
subst 14530 14531 14442 14563 14610
refl 551
law 14612
subst 14529 550 14442 14611 14613
subst 14439 14443 14128 14528 14614
refl 552
law 14616
subst 14438 551 14128 14615 14617
subst 14124 14420 14358 14437 14618
subst 14124 14358 14129 14419 14619
subst 14124 14129 554 14357 14620
gen 14621
gen 14622
gen 14623
mp 558 14118 14624
intro 14625
* 257 5
* 9489 1
s 14628
= 14627 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
= 58 278
imp 14637 89
all 14638
spec 10287 193 1387
spec 368 1 1387
mp 368 14640 14641
= 113 127
imp 14643 89
all 14644
imp 14645 89
imp 764 186
imp 10121 14647
spec 13771 17 13772
spec 14648 112 14649
+ 193 5
= 14651 17
spec 567 5 1387
+ 6 17
= 14654 1
+ 51 13
+ 168 5
= 1 14657
= 14657 1
+ 3443 5
= 14660 1
+ 51 18
= 14662 233
refl 3935
law 14664
subst 14663 8 13 12445 14665
+ 3443 1
+ 51 25
= 14667 14668
spec 3937 5 3938
spec 14669 1 14670
subst 14661 3935 14656 14666 14671
= 14657 13
= 168 1
+ 5 51
spec 2980 51 2981
= 1 1354
= 1354 1
+ 5 0
s 14679
+ 17 0
s 14681
= 14682 193
add0 5
law 14684
refl 14680
law 14686
subst 14683 14679 5 14685 14687
addS 5 0
law 14689
subst 14678 14680 6 14688 14690
refl 14675
law 14692
subst 14677 14675 6 14691 14693
subst 14674 14675 3174 14676 14694
refl 7
law 14696
subst 14673 6 3174 14695 14697
subst 14659 3934 14656 14672 14698
subst 14658 7 14656 14699 14697
+ 233 5
spec 3937 1 3938
spec 3936 5 14702
= 14654 42
= 6 1
spec 15 1 1387
spec 14 51 14706
= 1 14675
= 14675 1
+ 1 0
s 14710
= 14680 193
add0 1
law 14713
refl 14711
law 14715
subst 14712 14710 1 14714 14716
addS 1 0
law 14718
subst 14709 14711 193 14717 14719
refl 1375
law 14721
subst 14708 1375 193 14720 14722
subst 14705 1375 233 14707 14723
refl 14651
law 14725
subst 14704 193 233 14724 14726
subst 14655 14701 14656 14703 14727
subst 14655 14656 7 14700 14728
subst 14655 7 17 1387 14729
mp 14652 14653 14730
intro 14731
mp 569 14650 14732
mp 14646 14733 1387
mp 11611 14642 14734
* 5436 5
s 14041
= 14736 14737
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
* 257 1
* 256 256
* 256 14746
s 14747
= 14745 14748
imp 14749 89
all 14750
= 233 256
imp 14752 89
all 14753
imp 14754 89
spec 493 526 1387
= 233 709
imp 14757 89
all 14758
imp 14759 89
imp 377 14760
imp 11786 14761
spec 384 168 1387
spec 14762 278 14763
mp 11782 14764 11817
mp 10334 14765 1387
mp 14755 14756 14766
* 5514 5
s 14026
= 14768 14769
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
* 702 17
* 702 5435
* 14777 14778
+ 14779 5
* 5436 14780
= 14781 14737
imp 14782 89
all 14783
imp 14784 89
* 249 5
* 249 256
* 14786 14787
+ 14788 1
spec 14774 14789 1387
* 257 14789
* 9489 14788
s 14792
= 14791 14793
spec 14783 14788 1387
= 14781 1
* 257 14788
+ 14797 14745
* 5436 14779
+ 14799 14736
= 14800 1
+ 14797 14748
* 5435 5435
* 5435 14803
s 14804
+ 14799 14805
= 14806 1
* 655 14788
s 14808
+ 14797 14809
* 7882 14779
s 14811
+ 14799 14812
= 14813 1
+ 257 655
* 14815 14788
s 14816
+ 5436 7882
* 14818 14779
s 14819
* 1 14779
s 14821
= 14820 14822
= 1 9518
= 9518 1
+ 249 168
* 14826 255
s 14827
+ 702 249
* 14829 262
s 14830
= 14831 1
+ 256 655
s 14833
= 1 14818
+ 5436 1
+ 5435 1
s 14837
= 14836 14838
spec 11 256 1387
spec 14839 655 14840
refl 14815
law 14842
subst 14835 14815 14834 14841 14843
= 14831 193
* 14829 1
+ 712 435
= 14846 14847
+ 704 5
* 14849 1
+ 11034 59
= 14850 14851
all 14852
spec 80 249 1387
spec 14853 168 14854
spec 14848 255 14855
refl 14828
law 14857
subst 14845 14827 14833 14856 14858
subst 14832 14834 14815 14844 14859
s 1790
= 9518 14861
+ 249 17
s 14863
= 1 14829
addS 249 17
law 14866
refl 14826
law 14868
subst 14865 14826 14864 14867 14869
= 704 193
+ 702 112
= 1 14872
refl 14863
law 14874
subst 14873 14863 127 1387 14875
refl 702
law 14877
subst 14871 127 14863 14876 14878
subst 12408 14864 14826 14870 14879
refl 9489
law 14881
subst 14862 702 14826 14880 14882
subst 14825 14828 14815 14860 14883
subst 14824 9489 14815 14884 14882
refl 14817
law 14886
subst 14823 14815 9489 14885 14887
+ 14797 14808
s 14889
+ 14799 14811
s 14891
= 14892 193
= 1 14819
* 14818 1
* 5436 1
* 7882 1
+ 14896 14897
= 14895 14898
+ 5514 5
* 14900 1
* 5514 1
+ 14902 59
= 14901 14903
all 14904
spec 80 257 1387
spec 14905 655 14906
spec 14899 14788 14907
refl 14816
law 14909
subst 14894 14816 14889 14908 14910
refl 14890
law 14912
subst 14893 14889 14816 14911 14913
addS 14797 14808
law 14915
subst 14814 14890 14817 14914 14916
subst 14814 14817 14793 14888 14917
+ 14799 193
= 14806 14919
= 1 14811
= 14811 1
* 168 14786
* 255 14787
* 14923 14924
* 262 14778
* 1 14926
= 14927 14804
* 249 14777
= 1 14929
= 14929 1
* 168 5
* 249 14932
* 249 17
* 702 14934
= 14935 712
refl 14933
law 14937
subst 14936 14932 255 1387 14938
+ 2445 1360
+ 2447 14940
+ 5 14941
= 1 14935
= 14935 1
+ 5 2447
* 3741 14945
* 12386 12857
= 14947 1
+ 14945 14940
+ 12857 1
+ 17 14184
= 14950 14951
spec 12152 2447 12153
spec 14952 14940 14953
* 51 14945
* 112 14945
+ 14955 14956
* 51 12857
* 127 12857
+ 14958 14959
= 14960 1
+ 14945 14956
+ 12857 14959
= 14963 14950
= 14959 1
+ 1360 2445
spec 4407 2445 4408
* 112 2447
+ 148 14968
* 127 2444
+ 146 14970
= 14971 1
+ 1360 14968
+ 2409 14970
= 14974 4405
= 14970 1
* 5 495
* 17 2422
= 14978 70
refl 14977
law 14980
subst 14979 495 2444 3267 14981
* 1360 17
spec 4182 17 4183
* 148 17
* 146 112
= 14986 1363
refl 14985
law 14988
subst 14987 148 1360 2894 14989
= 1 14986
spec 4193 17 4194
subst 14991 14985 14968 14992 14989
subst 14976 14985 14983 14990 14993
subst 14976 14983 14977 14984 14994
subst 14976 14977 2445 14982 14995
refl 14973
law 14997
subst 14975 14968 2445 14996 14998
+ 1 14970
= 14971 15000
refl 14969
law 15002
subst 15001 148 1360 2894 15003
subst 14972 14973 14966 14999 15004
* 127 25
+ 146 2721
= 15006 15007
* 278 8
+ 2926 1329
= 15009 15010
all 15011
spec 74 112 1387
spec 15012 5 15013
spec 15008 2447 15014
subst 14965 14969 14966 15005 15015
subst 14965 14966 14940 14967 15016
refl 14962
law 15018
subst 14964 14956 14940 15017 15019
+ 1 14959
= 14960 15021
= 14958 1
* 51 2447
+ 234 15024
+ 6289 13578
= 15026 1
+ 5 15024
+ 17 13578
= 15029 25
spec 56 2447 1387
refl 15028
law 15032
subst 15030 15024 2447 15031 15033
+ 1 13578
= 15026 15035
refl 15025
law 15037
subst 15036 234 5 13592 15038
subst 15027 15028 14945 15034 15039
spec 13599 2447 13600
subst 15023 15025 14945 15040 15041
refl 14957
law 15043
subst 15022 14955 14945 15042 15044
subst 14961 14962 14949 15020 15045
spec 13690 14945 13691
subst 14948 14957 14949 15046 15047
subst 14948 14949 14942 14954 15048
* 3741 14932
* 12386 14934
= 15051 13688
= 14934 1
* 3443 5
* 3741 17
= 15055 1
+ 234 69
+ 6289 495
= 15058 1
+ 5 69
+ 17 495
= 15061 25
refl 15060
law 15063
subst 15062 69 2447 2623 15064
= 15058 14468
refl 15057
law 15067
subst 15066 234 5 13592 15068
subst 15059 15060 14945 15065 15069
spec 4049 5 4050
subst 15056 15057 14945 15070 15071
= 14934 2640
= 249 1
= 1 3333
= 3333 1
= 13186 193
add0 17
law 15078
refl 14682
law 15080
subst 15077 14681 17 15079 15081
addS 17 0
law 15083
subst 15076 14682 168 15082 15084
refl 1354
law 15086
subst 15075 1354 168 15085 15087
subst 15074 1354 3443 3452 15088
refl 14932
law 15090
subst 15073 168 3443 15089 15091
subst 15053 15054 14945 15072 15092
refl 15050
law 15094
subst 15052 14932 14945 15093 15095
* 1 14934
= 14935 15097
subst 15098 249 3741 13199 14938
subst 14944 15050 14946 15096 15099
subst 14944 14946 14942 15049 15100
subst 14943 14933 14942 15101 14938
+ 5 1360
* 3443 15103
+ 17 2409
* 3741 15105
= 15106 1
+ 2447 2445
+ 15103 15108
+ 2444 2464
+ 15105 15110
= 15111 1
+ 1360 15108
+ 5 15113
+ 2409 15110
+ 17 15115
= 15116 25
= 15115 1
+ 2447 14966
+ 2409 2464
+ 2444 15120
= 15121 14184
refl 15119
law 15123
subst 15122 14966 14940 14967 15124
+ 2409 14184
+ 2444 4405
= 15126 15127
+ 4334 8
+ 4334 1
+ 5 15130
= 15129 15131
all 15132
spec 34 1360 1387
spec 15133 2447 15134
spec 15128 2445 15135
subst 15118 15119 14941 15125 15136
refl 15114
law 15138
subst 15117 15113 14941 15137 15139
+ 15105 1
+ 17 4405
= 15141 15142
spec 12152 1360 12153
spec 15143 15108 15144
subst 15112 15114 14942 15140 15145
* 51 15103
* 17 15103
+ 15147 15148
* 51 15105
* 112 15105
+ 15150 15151
= 15152 1
+ 15103 15148
+ 15105 15151
= 15155 15141
= 15151 1
+ 69 2667
+ 495 2669
= 15159 1
+ 2447 2667
+ 2444 2669
= 15162 14184
refl 15161
law 15164
subst 15163 2667 2445 2686 15165
+ 1 2669
= 15159 15167
refl 15158
law 15169
subst 15168 69 2447 2623 15170
subst 15160 15161 15108 15166 15171
* 112 25
+ 495 386
= 15173 15174
spec 2724 5 2725
spec 15175 1360 15176
subst 15157 15158 15108 15172 15177
refl 15154
law 15179
subst 15156 15148 15108 15178 15180
+ 1 15151
= 15152 15182
= 15150 1
+ 234 14254
* 51 2409
+ 6289 15186
= 15187 1
+ 5 14254
+ 17 15186
= 15190 25
spec 56 1360 1387
refl 15189
law 15193
subst 15191 14254 1360 15192 15194
+ 1 15186
= 15187 15196
refl 15185
law 15198
subst 15197 234 5 13592 15199
subst 15188 15189 15103 15195 15200
spec 13599 1360 13600
subst 15184 15185 15103 15201 15202
refl 15149
law 15204
subst 15183 15147 15103 15203 15205
subst 15153 15154 15109 15181 15206
spec 4049 15103 4050
subst 15107 15149 15109 15207 15208
subst 15107 15109 14942 15146 15209
* 3443 14786
* 3741 14777
= 15212 4047
= 14777 1
* 3741 5
* 12386 17
= 15216 1
+ 234 148
+ 6289 146
= 15219 1
+ 5 148
+ 17 146
= 15222 25
refl 15221
law 15224
subst 15223 148 1360 2894 15225
+ 1 146
= 15219 15227
refl 15218
law 15229
subst 15228 234 5 13592 15230
subst 15220 15221 15103 15226 15231
spec 13690 5 13691
subst 15217 15218 15103 15232 15233
= 14777 2640
refl 14786
law 15236
subst 15235 249 3741 13199 15237
subst 15214 15215 15103 15234 15238
refl 15211
law 15240
subst 15213 14786 15103 15239 15241
* 1 14777
= 14929 15243
refl 14923
law 15245
subst 15244 168 3443 15089 15246
subst 14931 15211 15104 15242 15247
subst 14931 15104 14942 15210 15248
subst 14931 14942 14933 15102 15249
subst 14931 14933 256 14939 15250
subst 14930 14923 256 15251 15246
* 5435 1
= 15253 14804
= 1 14926
= 14926 1
* 255 249
* 15257 256
* 262 702
* 15259 5435
* 1 5435
= 15260 15261
= 1972 1790
spec 66 255 1387
spec 15263 249 15264
refl 15258
law 15266
subst 15262 15257 256 15265 15267
= 1 15260
* 15259 1
* 262 712
= 15270 15271
* 291 1
* 290 59
= 15273 15274
all 15275
spec 86 255 1387
spec 15276 249 15277
spec 15272 256 15278
subst 15269 15258 14924 15279 15267
subst 15256 15258 14746 15268 15280
refl 14924
law 15282
subst 15255 14924 14746 15281 15283
refl 14747
law 15285
subst 15254 14746 14924 15284 15286
subst 14928 256 14923 15252 15287
* 14777 1
* 7882 15289
* 14929 1972
= 15290 15291
* 9448 59
* 709 2079
= 15293 15294
all 15295
* 11031 59
* 9622 70
= 15297 15298
all 15299
all 15300
spec 501 168 1387
spec 15301 255 15302
spec 15296 14786 15303
spec 15292 14787 15304
subst 14922 14925 14747 15288 15305
refl 14808
law 15307
subst 14921 14808 14747 15306 15308
refl 14802
law 15310
subst 14920 14747 14808 15309 15311
subst 14807 14810 14793 14918 15312
+ 14799 1
= 14800 15314
refl 14798
law 15316
subst 15315 14745 14748 1387 15317
subst 14801 14802 14793 15313 15318
+ 14779 1
* 5436 15320
+ 14799 14896
= 15321 15322
* 5514 8
+ 14768 14902
= 15324 15325
all 15326
spec 74 257 1387
spec 15327 14788 15328
spec 15323 1 15329
subst 14796 14798 14793 15319 15330
mp 14794 14795 15331
intro 15332
mp 14785 14790 15333
intro 15334
mp 14776 1387 15335
intro 15336
gen 15337
mp 14751 14767 15338
intro 15339
dne 15340
mp 14744 1387 15341
intro 15342
gen 15343
mp 14639 14735 15344
intro 15345
dne 15346
mp 14636 1387 15347
intro 15348
gen 15349
mp 524 1387 15350
intro 15351
dne 15352
intro 15353
intro 15354
intro 15355
intro 15356
gen 15357
gen 15358
gen 15359
gen 15360
mp 547 14626 15361
intro 15362
* 2422 69
= 15364 1
* 112 83
* 112 69
* 127 15367
= 15368 1
* 112 2838
* 146 148
= 1 15371
spec 4193 70 4194
refl 497
law 15374
subst 15372 497 15370 15373 15375
= 15368 2721
= 15367 1
= 1 3257
= 3257 1
= 3257 70
refl 2838
law 15382
subst 15381 70 2640 2701 15383
subst 15380 14571 14440 14590 15384
subst 15379 2838 14440 15385 15383
* 17 64
= 14968 1
* 1 69
= 14977 59
refl 15389
law 15391
subst 15390 69 2447 2623 15392
* 2640 5
spec 2693 5 2695
* 70 5
= 14985 2640
refl 15396
law 15398
subst 15397 70 2640 2701 15399
= 1 14985
spec 2633 5 2706
subst 15401 15396 15387 15402 15399
subst 15388 15396 15394 15400 15403
subst 15388 15394 15389 15395 15404
subst 15388 15389 14440 15393 15405
= 15367 386
refl 83
law 15408
subst 15407 59 64 2847 15409
subst 15378 15387 14440 15406 15410
subst 15378 14440 2838 15386 15411
refl 15366
law 15413
subst 15377 83 2838 15412 15414
subst 15369 15370 497 15376 15415
spec 13530 59 13531
subst 15365 15366 497 15416 15417
gen 15418
gen 15419
gen 15420
gen 15421
mp 502 15363 15422
intro 15423
spec 484 1 1387
mp 377 15425 1387
* 168 1
* 17 2233
s 15428
= 15427 15429
imp 15430 89
all 15431
imp 15432 89
s 59
* 6 15434
= 15435 488
spec 15431 15434 1387
s 64
* 193 15438
* 1 1356
s 15440
= 15439 15441
subst 1404 5 193 1387 1571
* 6 5
s 15444
* 8739 15445
= 15446 1
+ 1356 15440
+ 1356 15448
+ 1356 15449
+ 1 15450
+ 1 15451
+ 1 15452
+ 51 15453
+ 51 15454
* 193 193
* 193 15456
s 15457
* 6 6
* 6 15459
s 15460
= 1 15461
= 15461 1
+ 15454 51
+ 486 487
+ 486 15465
+ 486 15466
+ 5 15467
+ 5 15468
+ 5 15469
+ 51 15470
+ 15471 51
= 15472 1
+ 15453 51
+ 51 15474
+ 15470 51
+ 51 15476
= 15477 233
= 15476 1
+ 51 15452
+ 1 15480
spec 13629 15452 13631
+ 15452 51
+ 1 15483
+ 15469 51
+ 5 15485
= 15486 8
= 15485 1
+ 51 15451
+ 1 15489
spec 13629 15451 13631
+ 15451 51
+ 1 15492
+ 15468 51
+ 5 15494
= 15495 8
= 15494 1
+ 51 15450
+ 1 15498
spec 13629 15450 13631
+ 15450 51
+ 1 15501
+ 15467 51
+ 5 15503
= 15504 8
= 15503 1
+ 51 15449
+ 1356 15507
+ 486 233
+ 486 1
+ 51 15510
= 15509 15511
+ 2233 8
+ 2233 1
+ 5 15514
= 15513 15515
all 15516
spec 34 1356 1387
spec 15517 51 15518
spec 15512 15449 15519
+ 15449 51
+ 1356 15521
+ 15466 51
+ 486 15523
= 15524 15510
= 15523 1
+ 51 15448
+ 1356 15527
spec 15512 15448 15519
+ 15448 51
+ 1356 15530
+ 15465 51
+ 486 15532
= 15533 15510
= 15532 1
+ 51 15440
+ 1356 15536
spec 15512 15440 15519
+ 15440 51
+ 1356 15539
+ 487 51
+ 486 15541
= 15542 15510
+ 487 1
+ 1 487
= 15544 15545
spec 15 15440 1387
spec 15546 51 15547
refl 15540
law 15549
subst 15543 15539 15536 15548 15550
+ 15465 1
+ 486 15544
= 15552 15553
+ 2233 5
+ 15555 1
= 15556 15513
all 15557
spec 23 1356 1387
spec 15558 15440 15559
spec 15554 51 15560
subst 15535 15540 15537 15551 15561
subst 15535 15537 15527 15538 15562
refl 15531
law 15564
subst 15534 15530 15527 15563 15565
+ 15466 1
+ 486 15552
= 15567 15568
spec 15558 15448 15559
spec 15569 51 15570
subst 15526 15531 15528 15566 15571
subst 15526 15528 15507 15529 15572
refl 15522
law 15574
subst 15525 15521 15507 15573 15575
+ 15467 1
+ 486 15567
= 15577 15578
spec 15558 15449 15559
spec 15579 51 15580
subst 15506 15522 15508 15576 15581
subst 15506 15508 15498 15520 15582
refl 15502
law 15584
subst 15505 15501 15498 15583 15585
+ 15468 1
+ 5 15577
= 15587 15588
spec 22 15450 12194
spec 15589 51 15590
subst 15497 15502 15499 15586 15591
subst 15497 15499 15489 15500 15592
refl 15493
law 15594
subst 15496 15492 15489 15593 15595
+ 15469 1
+ 5 15587
= 15597 15598
spec 22 15451 12194
spec 15599 51 15600
subst 15488 15493 15490 15596 15601
subst 15488 15490 15480 15491 15602
refl 15484
law 15604
subst 15487 15483 15480 15603 15605
+ 15470 1
+ 5 15597
= 15607 15608
spec 22 15452 12194
spec 15609 51 15610
subst 15479 15484 15481 15606 15611
subst 15479 15481 15454 15482 15612
refl 15475
law 15614
subst 15478 15474 15454 15613 15615
+ 15471 1
+ 51 15607
= 15617 15618
spec 3937 15453 3938
spec 15619 51 15620
subst 15473 15475 15455 15616 15621
s 15454
= 1 15472
+ 15454 0
s 15625
+ 15471 0
s 15627
= 15628 193
add0 15454
law 15630
refl 15626
law 15632
subst 15629 15625 15454 15631 15633
addS 15454 0
law 15635
subst 15473 15626 15623 15634 15636
refl 15464
law 15638
subst 15624 15464 15623 15637 15639
= 15461 193
= 15460 1
+ 1 1356
+ 1 15643
+ 51 15644
* 233 15645
+ 5 486
+ 5 15647
+ 51 15648
* 3174 15649
= 15650 1
+ 1 15449
+ 15645 15652
+ 5 15466
+ 15649 15654
= 15655 1
+ 15644 15652
+ 51 15657
+ 15648 15654
+ 51 15659
= 15660 233
= 15659 1
+ 15643 15652
+ 1 15663
+ 15647 15654
+ 5 15665
= 15666 8
= 15665 1
+ 1356 15652
+ 1 15669
+ 486 15654
+ 5 15671
= 15672 8
+ 486 8
+ 5 15510
= 15674 15675
spec 15517 1 15518
spec 15676 15449 15677
refl 15670
law 15679
subst 15673 15669 15451 15678 15680
+ 15647 1
= 15682 15675
spec 22 1356 12194
spec 15683 15652 15684
subst 15668 15670 15452 15681 15685
refl 15664
law 15687
subst 15667 15663 15452 15686 15688
+ 15648 1
+ 5 15682
= 15690 15691
spec 22 15643 12194
spec 15692 15652 15693
subst 15662 15664 15453 15689 15694
refl 15658
law 15696
subst 15661 15657 15453 15695 15697
+ 15649 1
+ 51 15690
= 15699 15700
spec 3937 15644 3938
spec 15701 15652 15702
subst 15656 15658 15454 15698 15703
* 51 15645
* 1 15645
+ 15705 15706
* 51 15649
* 5 15649
+ 15708 15709
= 15710 1
+ 15645 15706
+ 15649 15709
= 15713 15699
= 15709 1
* 1 15644
+ 52 15716
* 5 15648
+ 12245 15718
= 15719 1
+ 1 15716
+ 5 15718
= 15722 8
= 15718 1
* 1 15643
+ 1356 15725
* 5 15647
+ 486 15727
= 15728 15510
* 5 8
+ 486 59
= 15730 15731
spec 73 1 12293
spec 15732 1356 15733
refl 15726
law 15735
subst 15729 15725 15448 15734 15736
spec 15732 15643 15733
subst 15724 15726 15449 15737 15738
refl 15721
law 15740
subst 15723 15716 15449 15739 15741
+ 1 15718
= 15719 15743
refl 15717
law 15745
subst 15744 52 1 12301 15746
subst 15720 15721 15652 15742 15747
spec 12308 15644 12309
subst 15715 15717 15652 15748 15749
refl 15712
law 15751
subst 15714 15706 15652 15750 15752
+ 1 15709
= 15710 15754
= 15708 1
* 51 15644
+ 1573 15757
* 51 15648
+ 1573 15759
= 15760 1
+ 51 15757
+ 51 15759
= 15763 233
= 15759 1
* 51 15643
+ 55 15766
* 51 15647
+ 234 15768
= 15769 1
+ 1 15766
+ 5 15768
= 15772 8
= 15768 1
* 51 1356
+ 55 15775
* 51 486
+ 234 15777
= 15778 1
+ 1 15775
+ 5 15777
= 15781 8
spec 56 1356 1387
refl 15780
law 15784
subst 15782 15775 1356 15783 15785
+ 1 15777
= 15778 15787
refl 15776
law 15789
subst 15788 55 1 12788 15790
subst 15779 15780 15643 15786 15791
spec 4038 1 4039
spec 4037 1356 15793
subst 15774 15776 15643 15792 15794
refl 15771
law 15796
subst 15773 15766 15643 15795 15797
+ 1 15768
= 15769 15799
refl 15767
law 15801
subst 15800 55 1 12788 15802
subst 15770 15771 15644 15798 15803
spec 4037 15643 15793
subst 15765 15767 15644 15804 15805
refl 15762
law 15807
subst 15764 15757 15644 15806 15808
+ 1 15759
= 15760 15810
refl 15758
law 15812
subst 15811 1573 51 1612 15813
subst 15761 15762 15645 15809 15814
spec 4034 15644 4040
subst 15756 15758 15645 15815 15816
refl 15707
law 15818
subst 15755 15705 15645 15817 15819
subst 15711 15712 15653 15753 15820
spec 3178 1 3179
spec 3177 15645 15822
subst 15651 15707 15653 15821 15823
subst 15651 15653 15454 15704 15824
* 233 15456
* 3174 15459
= 15827 3175
= 15459 1
* 233 233
* 3174 3174
= 15831 1
+ 233 15643
spec 3936 15643 14702
* 1 233
+ 4032 15835
* 51 3174
* 5 3174
+ 15837 15838
= 15839 1
+ 233 15835
+ 3174 15838
= 15842 3934
= 15838 1
+ 52 1356
+ 12245 486
+ 1 486
= 15846 15847
refl 15845
law 15849
subst 15848 52 1 12301 15850
spec 12308 1 12309
subst 15844 15845 15643 15851 15852
refl 15841
law 15854
subst 15843 15835 15643 15853 15855
+ 1 15838
= 15839 15857
= 15837 1
+ 1573 234
= 15860 1
+ 51 55
+ 51 234
= 15863 233
refl 15862
law 15865
subst 15864 55 1 12788 15866
+ 1 234
= 15860 15868
refl 4033
law 15870
subst 15869 1573 51 1612 15871
subst 15861 15862 233 15867 15872
spec 4034 1 4040
subst 15859 4033 233 15873 15874
refl 15836
law 15876
subst 15858 4032 233 15875 15877
subst 15840 15841 15833 15856 15878
spec 3177 233 15822
subst 15832 15836 15833 15879 15880
subst 15832 15833 15645 15834 15881
* 233 193
* 3174 6
= 15884 3175
refl 15883
law 15886
subst 15885 193 233 14724 15887
* 1 6
= 15459 15889
refl 15456
law 15891
subst 15890 193 233 14724 15892
subst 15829 15883 15830 15888 15893
subst 15829 15830 15645 15882 15894
refl 15826
law 15896
subst 15828 15456 15645 15895 15897
* 1 15459
= 15460 15899
refl 15457
law 15901
subst 15900 193 233 14724 15902
subst 15642 15826 15646 15898 15903
subst 15642 15646 15454 15825 15904
refl 15458
law 15906
subst 15641 15457 15454 15905 15907
subst 15463 15623 15464 15640 15908
subst 15463 15464 15455 15622 15909
subst 15462 15458 15455 15910 15907
+ 51 233
+ 51 15643
* 15912 15913
+ 51 3174
+ 51 15647
* 15915 15916
= 15917 1
+ 1 15652
+ 51 15919
+ 15913 15920
+ 5 15654
+ 51 15922
+ 15916 15923
= 15924 1
+ 15643 15920
+ 51 15926
+ 15647 15923
+ 51 15928
= 15929 233
= 15928 1
+ 1356 15920
+ 1 15932
+ 486 15923
+ 5 15934
= 15935 8
= 15934 1
+ 1356 15919
+ 51 15938
+ 486 15922
+ 51 15940
= 15941 233
= 15940 1
spec 15676 15652 15677
subst 15943 15670 15452 15681 15944
refl 15939
law 15946
subst 15942 15938 15452 15945 15947
spec 15512 15919 15519
subst 15937 15939 15480 15948 15949
refl 15933
law 15951
subst 15936 15932 15480 15950 15952
spec 15683 15920 15684
subst 15931 15933 15481 15953 15954
subst 15931 15481 15454 15482 15955
refl 15927
law 15957
subst 15930 15926 15454 15956 15958
+ 15916 1
+ 51 15682
= 15960 15961
spec 3937 15643 3938
spec 15962 15920 15963
subst 15925 15927 15455 15959 15964
* 51 15913
* 233 15913
+ 15966 15967
* 51 15916
* 3174 15916
+ 15969 15970
= 15971 1
+ 15913 15967
+ 15916 15970
= 15974 15960
= 15970 1
+ 1 15448
+ 15913 15977
+ 5 15465
+ 15916 15979
= 15980 1
+ 15643 15977
+ 51 15982
+ 15647 15979
+ 51 15984
= 15985 233
= 15984 1
+ 1356 15977
+ 1 15988
+ 486 15979
+ 5 15990
= 15991 8
spec 15676 15448 15677
refl 15989
law 15994
subst 15992 15988 15652 15993 15995
spec 15683 15977 15684
subst 15987 15989 15919 15996 15997
refl 15983
law 15999
subst 15986 15982 15919 15998 16000
spec 15962 15977 15963
subst 15981 15983 15920 16001 16002
* 1 15913
+ 15966 16004
* 5 15916
+ 15969 16006
= 16007 1
+ 15913 16004
+ 15916 16006
= 16010 15960
= 16006 1
+ 52 15725
+ 12245 15727
= 16014 1
+ 1 15725
+ 5 15727
= 16017 8
refl 16016
law 16019
subst 16018 15725 15448 15734 16020
+ 1 15727
= 16014 16022
refl 16013
law 16024
subst 16023 52 1 12301 16025
subst 16015 16016 15977 16021 16026
spec 12308 15643 12309
subst 16012 16013 15977 16027 16028
refl 16009
law 16030
subst 16011 16004 15977 16029 16031
+ 1 16006
= 16007 16033
= 15969 1
+ 1573 15766
+ 1573 15768
= 16037 1
+ 51 15766
+ 51 15768
= 16040 233
refl 16039
law 16042
subst 16041 15766 15643 15795 16043
= 16037 15799
refl 16036
law 16046
subst 16045 1573 51 1612 16047
subst 16038 16039 15913 16044 16048
spec 4034 15643 4040
subst 16035 16036 15913 16049 16050
refl 16005
law 16052
subst 16034 15966 15913 16051 16053
subst 16008 16009 15978 16032 16054
spec 3177 15913 15822
subst 15976 16005 15978 16055 16056
subst 15976 15978 15920 16003 16057
refl 15973
law 16059
subst 15975 15967 15920 16058 16060
+ 1 15970
= 15971 16062
refl 15968
law 16064
subst 16063 15966 15913 16051 16065
subst 15972 15973 15921 16061 16066
* 15915 1
+ 55 3175
= 16068 16069
spec 3178 233 3179
spec 16070 15913 16071
subst 15918 15968 15921 16067 16072
subst 15918 15921 15455 15965 16073
* 193 1
s 16075
* 15912 16076
* 15915 15445
= 16078 16068
= 15445 1
+ 15643 51
+ 15647 51
= 16082 1
+ 51 1356
+ 1 16084
spec 13629 1356 13631
+ 1356 51
+ 1 16087
+ 486 51
+ 5 16089
= 16090 8
= 15510 15847
spec 15 1356 1387
spec 16092 51 16093
refl 16088
law 16095
subst 16091 16087 16084 16094 16096
spec 15683 51 15684
subst 16083 16088 16085 16097 16098
subst 16083 16085 15913 16086 16099
s 15643
= 1 16082
+ 15643 0
s 16103
+ 15647 0
s 16105
= 16106 193
add0 15643
law 16108
refl 16104
law 16110
subst 16107 16103 15643 16109 16111
addS 15643 0
law 16113
subst 16083 16104 16101 16112 16114
refl 16081
law 16116
subst 16102 16081 16101 16115 16117
= 15445 193
= 15444 1
* 233 1
* 3174 5
= 16122 1
+ 55 1356
+ 234 486
= 16125 15847
refl 16124
law 16127
subst 16126 55 1 12788 16128
spec 3177 1 15822
subst 16123 16124 15643 16129 16130
= 15444 64
refl 16075
law 16133
subst 16132 193 233 14724 16134
subst 16120 16121 15643 16131 16135
refl 16076
law 16137
subst 16119 16075 15643 16136 16138
subst 16080 16101 16081 16118 16139
subst 16080 16081 15913 16100 16140
refl 16077
law 16142
subst 16079 16076 15913 16141 16143
* 1 15445
= 15446 16145
s 193
= 8739 1
+ 233 51
+ 3174 51
= 16150 1
+ 51 1375
+ 51 14675
= 16153 233
refl 16152
law 16155
subst 16154 1375 233 14707 16156
spec 3936 51 14702
subst 16151 16152 15912 16157 16158
s 233
= 1 16150
+ 233 0
s 16162
+ 3174 0
s 16164
= 16165 193
add0 233
law 16167
refl 16163
law 16169
subst 16166 16162 233 16168 16170
addS 233 0
law 16172
subst 16151 16163 16160 16171 16173
refl 16149
law 16175
subst 16161 16149 16160 16174 16176
= 8739 193
refl 16147
law 16179
subst 16178 193 233 14724 16180
subst 16148 16160 16149 16177 16181
subst 16148 16149 15912 16159 16182
* 16147 16076
refl 16184
law 16185
subst 16146 16147 15912 16183 16186
subst 15447 16077 15914 16144 16187
subst 15447 15914 15455 16074 16188
subst 15447 15455 15458 15911 16189
subst 15442 193 5 15443 16190
mp 15436 15437 16191
intro 16192
mp 15433 1387 16193
intro 16194
gen 16195
mp 196 15426 16196
intro 16197
dne 16198
intro 16199
gen 16200
mp 494 15424 16201
intro 16202
spec 198 1 1387
= 0 1
imp 16205 89
imp 377 16206
spec 189 0 1387
spec 16207 1 16208
mp 377 16209 1387
subst 1575 1 0 1387 1583
mp 16205 16210 16211
intro 16212
mp 192 16204 16213
intro 16214
gen 16215
mp 485 16203 16216
intro 16217
imp 463 89
all 16219
= 10836 17
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 277 16225
imp 16226 89
imp 16227 89
all 16228
imp 16229 89
* 193 5
spec 447 16231 1387
spec 16230 17 16232
imp 287 89
all 16234
imp 16235 89
spec 16234 1 1387
imp 10843 287
* 527 1
+ 16239 5
= 16240 255
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 4657 16245
imp 16246 89
imp 16247 4666
all 16248
= 456 262
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 454 16254
imp 16255 89
imp 16256 4676
all 16257
all 16258
spec 476 112 1387
spec 16259 17 16260
spec 16249 5 16261
spec 16238 1 16262
mp 463 16263 1387
mp 472 16237 16264
intro 16265
mp 16236 1387 16266
intro 16267
gen 16268
mp 16220 16233 16269
intro 16270
dne 16271
gen 16272
gen 16273
gen 16274
mp 483 16218 16275
intro 16276
mp 462 1387 10970
intro 16278
dne 16279
mp 454 1387 16280
mp 460 1387 1387
intro 16282
intro 16283
mp 462 1387 16284
intro 16285
dne 16286
spec 607 1 1387
= 1 10983
subst 16289 456 127 1387 10994
subst 6316 456 465 10995 16290
mp 466 16288 16291
intro 16292
mp 609 1387 16293
intro 16294
gen 16295
mp 459 16287 16296
intro 16297
dne 16298
mp 469 16281 16299
intro 16300
intro 16301
gen 16302
gen 16303
gen 16304
gen 16305
mp 477 16277 16306
intro 16307
= 436 168
imp 16309 89
all 16310
imp 16311 89
imp 16312 89
imp 434 16313
imp 16314 89
imp 16315 89
all 16316
imp 16317 89
imp 446 16318
all 16319
= 7 168
imp 16321 89
all 16322
imp 16323 89
+ 15427 5
= 16325 0
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16324 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
ind 446
+ 58 0
= 16337 0
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 368 16342
imp 16343 89
spec 16333 0 1387
mp 368 1387 14641
* 193 0
+ 16347 0
= 16348 0
spec 16339 0 1387
* 6 0
+ 16351 0
= 16352 1
mul0 193
law 16354
add0 16347
law 16356
subst 16353 16347 0 16355 16357
mp 16349 16350 16358
intro 16359
mp 16341 16346 16360
intro 16361
mp 16344 16345 16362
intro 16363
mp 16335 16336 16364
+ 712 5
= 16366 249
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 13794 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
mp 440 1387 1387
intro 16377
intro 16378
mp 442 1387 16379
intro 16380
dne 16381
+ 11034 5
= 16383 702
imp 16384 89
all 16385
imp 16386 89
imp 16387 89
imp 13885 16388
imp 16389 89
imp 16390 89
all 16391
imp 16392 89
= 6 249
imp 16394 89
s 168
+ 16396 1
= 16397 702
imp 16398 89
all 16399
imp 16400 89
+ 712 168
= 16402 249
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
imp 16401 16407
imp 16408 89
spec 16391 6 1387
imp 14674 89
= 8034 5
imp 16412 89
all 16413
imp 16414 89
imp 16411 16415
imp 10188 16416
spec 210 6 1387
spec 16417 249 16418
mp 10142 16419 1387
mp 16395 16420 1387
mp 16401 1387 16421
+ 435 6
= 16423 168
spec 16404 1 1387
+ 709 168
= 16426 1
s 436
s 11017
= 16429 193
refl 16428
law 16431
subst 16430 436 17 1387 16432
addS 435 5
law 16434
subst 16427 16428 168 16433 16435
mp 16424 16425 16436
intro 16437
mp 16406 16422 16438
intro 16439
mp 16409 16410 16440
intro 16441
mp 16393 1387 16442
intro 16443
+ 712 0
= 16445 249
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 11786 16450
imp 16451 89
spec 16391 0 1387
spec 368 112 1387
mp 11786 1387 16454
* 249 193
+ 16456 0
= 16457 168
spec 16447 193 1387
+ 11459 0
= 16460 1
+ 435 249
= 11303 1
+ 64 1
+ 64 168
= 16464 16465
= 1 702
= 1 168
refl 6
law 16469
subst 16468 6 249 1387 16470
refl 249
law 16472
subst 16467 249 6 16471 16473
+ 58 6
refl 16475
law 16476
subst 16466 6 249 16474 16477
subst 16463 16423 168 16436 16478
mulS 249 1
law 16480
add0 16456
law 16482
subst 16461 16456 16462 16481 16483
subst 16461 16462 168 16479 16484
mp 16458 16459 16485
intro 16486
mp 16449 16455 16487
intro 16488
mp 16452 16453 16489
intro 16490
mp 16393 1387 16491
intro 16492
mp 16395 16444 16493
intro 16494
dne 16495
mp 16393 1387 16496
intro 16497
gen 16498
mp 439 16382 16499
intro 16500
dne 16501
intro 16502
mp 442 1387 11192
intro 16504
dne 16505
mp 434 16503 16506
mp 16376 1387 16507
intro 16508
gen 16509
mp 445 1387 16510
intro 16511
dne 16512
intro 16513
gen 16514
mp 16320 16365 16515
gen 16516
mp 448 16308 16517
intro 16518
= 8 249
imp 16520 89
all 16521
imp 16522 89
imp 16523 416
imp 377 16524
all 16525
imp 16526 420
imp 16527 89
imp 16528 89
imp 377 16529
imp 16530 89
imp 16531 89
all 16532
imp 16533 89
imp 428 16534
all 16535
= 8 0
imp 16537 89
all 16538
imp 16539 89
imp 16540 416
imp 377 16541
all 16542
imp 16543 200
imp 16544 89
imp 16545 89
imp 377 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
ind 428
= 59 168
imp 16553 89
all 16554
imp 16555 89
imp 16540 16556
imp 377 16557
all 16558
imp 102 89
imp 16559 16560
imp 16561 89
imp 16562 89
imp 368 16563
imp 16564 89
spec 16549 193 1387
= 233 0
imp 16567 89
all 16568
imp 16569 89
spec 181 0 1387
imp 108 377
imp 373 16572
all 16573
spec 125 51 1387
spec 16574 1 16575
spec 16573 0 16576
mp 377 16577 1387
mp 16540 16578 1387
mp 16570 16571 16579
intro 16580
dne 16581
intro 16582
intro 16583
gen 16584
mp 16559 1387 16585
mp 102 16586 10818
intro 16587
mp 16562 16346 16588
intro 16589
mp 16565 16566 16590
intro 16591
mp 16551 16552 16592
= 8 702
imp 16594 89
all 16595
imp 16596 89
imp 16597 416
imp 377 16598
all 16599
imp 764 89
imp 16600 16601
imp 16602 89
imp 16603 89
imp 377 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
* 5 168
= 233 16610
imp 16611 89
all 16612
imp 16613 89
* 17 249
= 59 16615
imp 16616 89
all 16617
imp 16618 89
imp 16523 16619
imp 377 16620
all 16621
= 113 16610
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 16622 16627
imp 16628 89
imp 16629 89
imp 16614 16630
imp 16631 89
spec 16607 15889 1387
= 233 168
imp 16634 89
all 16635
imp 16636 89
spec 384 1 1387
spec 383 6 16638
mp 377 16639 1387
spec 368 5 1387
mp 16637 16640 16641
mp 16614 1387 16642
imp 16468 89
= 70 112
imp 16645 89
all 16646
imp 16647 89
= 70 148
imp 16649 89
all 16650
imp 16651 89
imp 16648 16652
spec 397 1 1387
spec 396 5 16654
spec 16653 168 16655
imp 510 562
imp 377 16657
spec 16658 1 1387
mp 377 16659 1387
spec 399 17 14007
spec 209 168 11565
mp 16523 16662 1387
mp 16644 16663 1387
mp 434 16661 16664
mp 412 16660 16665
mp 416 16656 16666
mp 16619 1387 16667
intro 16668
= 64 16610
spec 16617 5 1387
= 2640 16615
subst 1575 1 168 1387 1583
* 1 249
= 435 16674
spec 66 168 1387
spec 16675 5 16676
subst 16672 168 1 16673 16677
mp 16670 16671 16678
intro 16679
mp 16619 1387 16680
intro 16681
mp 16644 16669 16682
intro 16683
dne 16684
intro 16685
intro 16686
gen 16687
mp 16622 1387 16688
= 8 16610
imp 16690 89
all 16691
imp 16692 89
spec 9938 1 9939
spec 11728 15889 16694
mp 121 16695 1387
spec 407 1 1387
spec 406 6 16697
mp 16637 16698 16641
mp 16693 16696 16699
mp 16626 16689 16700
intro 16701
mp 16629 16643 16702
intro 16703
mp 16632 16633 16704
intro 16705
intro 16706
mp 121 1387 1387
intro 16708
intro 16709
mp 421 1387 16710
intro 16711
dne 16712
mp 121 16707 16713
intro 16714
mp 419 1387 1387
intro 16716
intro 16717
mp 421 1387 16718
intro 16719
dne 16720
mp 419 16715 16721
intro 16722
mp 422 1387 1387
intro 16724
intro 16725
mp 424 1387 16726
intro 16727
dne 16728
mp 422 16723 16729
intro 16730
mp 424 1387 10099
intro 16732
dne 16733
mp 377 16731 16734
intro 16735
mp 425 16736 1387
mp 16609 1387 16737
intro 16738
gen 16739
mp 427 1387 16740
intro 16741
dne 16742
intro 16743
gen 16744
mp 16536 16593 16745
gen 16746
mp 430 16519 16747
intro 16748
+ 3744 1
= 16750 69
imp 16751 89
all 16752
imp 16753 89
= 25 3744
imp 16755 89
all 16756
imp 16757 89
= 113 3746
imp 16759 89
all 16760
imp 16761 89
+ 3746 1
= 16763 5
imp 16764 89
all 16765
imp 16766 89
imp 16767 121
imp 16762 16768
spec 11729 12245 11730
spec 16769 59 16770
= 5 12245
spec 11572 12245 11573
= 1 3744
refl 12245
law 16775
subst 16774 12245 5 12265 16776
mp 16772 16773 16777
mp 16758 16771 16778
= 16763 148
imp 16780 89
all 16781
imp 16782 89
imp 377 16783
imp 13816 16784
= 147 2649
imp 16786 89
all 16787
imp 16788 89
imp 108 16789
imp 11778 16790
all 16791
= 9659 112
imp 16793 89
all 16794
imp 16795 89
* 278 17
+ 16797 1
= 16798 148
imp 16799 89
all 16800
imp 16801 89
imp 108 16802
imp 16796 16803
all 16804
all 16805
spec 157 5 1387
spec 16806 5 16807
spec 16792 51 16808
spec 16785 1 16809
mp 10134 16810 10136
mp 377 16811 1387
mp 16754 16779 16812
intro 16813
gen 16814
gen 16815
mp 408 16749 16816
intro 16817
+ 1354 1
= 16819 14675
imp 16820 89
all 16821
imp 16822 89
= 12931 18
imp 16824 89
all 16825
imp 16826 89
imp 16827 11726
all 16828
spec 166 5 1387
spec 16829 1 16830
spec 164 51 16831
= 169 14675
imp 16833 89
all 16834
imp 16835 89
= 16819 168
imp 16837 89
all 16838
imp 16839 89
+ 3333 1
= 16841 249
imp 16842 89
all 16843
imp 16844 89
= 16841 5
imp 16846 89
all 16847
imp 16848 89
imp 10188 16849
imp 16845 16850
+ 12409 1
= 16852 17
imp 16853 89
all 16854
imp 16855 89
= 16852 5
imp 16857 89
all 16858
imp 16859 89
imp 108 16860
imp 16856 16861
all 16862
spec 125 14675 1387
spec 16863 6 16864
spec 16851 1375 16865
= 14675 6
imp 14678 16849
spec 110 14675 1387
spec 16868 6 16869
subst 16468 6 3174 14695 16470
subst 14678 3174 6 16871 14676
mp 16867 16870 16872
mp 16840 16866 16873
= 7 14675
imp 16875 89
all 16876
imp 16877 89
= 250 168
imp 16879 89
all 16880
imp 16881 89
imp 186 10188
imp 16882 16883
spec 10197 193 10198
spec 16884 1375 16885
mp 173 16886 1387
= 193 1375
imp 14705 186
spec 110 193 1387
spec 16889 1375 16890
subst 14708 1375 233 14707 14722
subst 14705 233 1375 16892 14724
mp 16888 16891 16893
mp 16878 16887 16894
mp 16836 16874 16895
mp 16823 16832 16896
intro 16897
gen 16898
gen 16899
mp 401 16818 16900
intro 16901
= 2721 495
imp 16903 89
all 16904
imp 16905 89
* 112 64
= 16907 69
spec 16904 64 1387
* 127 2447
= 16910 1
* 386 5
* 2649 17
= 16913 2640
refl 16912
law 16915
subst 16914 386 17 1387 16916
= 1 16913
spec 2652 5 2932
subst 16918 16912 16907 16919 16916
subst 16911 16912 69 16917 16920
mp 16908 16909 16921
intro 16922
mp 16906 1387 16923
intro 16924
gen 16925
mp 389 1387 16926
intro 16927
dne 16928
intro 16929
gen 16930
gen 16931
gen 16932
mp 398 16902 16933
intro 16934
+ 1573 1
= 16936 69
imp 16937 89
all 16938
imp 16939 89
= 233 1573
imp 16941 89
all 16942
imp 16943 89
= 16936 5
imp 16945 89
all 16946
imp 16947 89
imp 16948 377
imp 16944 16949
spec 16574 1573 16575
spec 16950 59 16951
= 51 1573
= 51 1
imp 16954 377
spec 110 51 1387
spec 16955 1573 16956
= 1 1573
refl 1573
law 16959
subst 16958 1573 51 1612 16960
mp 16953 16957 16961
mp 16944 16952 16962
= 16936 148
imp 16964 89
all 16965
imp 16966 89
imp 377 16967
imp 636 16968
= 11797 2649
imp 16970 89
all 16971
imp 16972 89
imp 108 16973
imp 506 16974
all 16975
spec 11812 5 11813
spec 16976 51 16977
spec 16969 1 16978
mp 373 16979 1387
mp 377 16980 1387
mp 16940 16963 16981
intro 16982
intro 16983
gen 16984
gen 16985
mp 385 16935 16986
intro 16987
imp 97 368
spec 175 0 1387
spec 16989 1 16990
mp 97 16991 13776
gen 16992
mp 369 16988 16993
intro 16994
= 51 225
imp 16996 89
all 16997
imp 16998 89
imp 16999 89
imp 223 17000
imp 17001 89
= 51 264
imp 17003 89
all 17004
imp 17005 89
imp 17006 89
imp 261 17007
imp 17008 89
* 17 290
* 262 5
+ 17010 17011
s 17012
+ 17013 1
= 17014 297
imp 17015 89
all 17016
imp 17017 89
+ 302 17012
= 51 17019
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
imp 17018 17024
imp 17025 89
+ 17 1971
s 17027
+ 17028 1
= 17029 316
imp 17030 89
all 17031
imp 17032 89
+ 321 17027
= 278 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
imp 17033 17039
imp 17040 89
imp 17041 89
imp 17026 17042
imp 17043 89
imp 287 17044
imp 17009 17045
imp 254 17046
all 17047
all 17048
all 17049
imp 17002 339
imp 17051 89
imp 17052 89
imp 17050 17053
imp 17054 89
imp 17055 89
imp 248 17056
imp 17057 89
imp 17058 89
imp 17002 17059
imp 17060 89
imp 17061 89
all 17062
imp 17063 89
imp 17064 89
all 17065
imp 17066 89
imp 17067 89
all 17068
imp 17069 89
spec 360 51 1387
s 1573
= 217 17072
imp 17073 89
all 17074
imp 17075 89
* 1 17072
+ 17077 51
= 51 17078
imp 17079 89
all 17080
imp 17081 89
imp 17082 89
imp 17076 17083
imp 17084 89
* 249 51
s 17086
= 169 17087
imp 17088 89
all 17089
imp 17090 89
* 1 17087
+ 17092 17
= 51 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17091 17098
imp 17099 89
s 2249
+ 17101 1
* 295 51
s 17103
= 17102 17104
imp 17105 89
all 17106
imp 17107 89
* 1 17104
+ 17109 2249
= 51 17110
imp 17111 89
all 17112
imp 17113 89
imp 17114 89
imp 17108 17115
imp 17116 89
+ 17 1786
s 17118
+ 17119 1
= 17120 316
imp 17121 89
all 17122
imp 17123 89
+ 321 17118
= 278 17125
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
imp 17124 17130
imp 17131 89
imp 17132 89
imp 17117 17133
imp 17134 89
imp 287 17135
imp 17100 17136
imp 254 17137
all 17138
all 17139
all 17140
imp 17085 339
imp 17142 89
imp 17143 89
imp 17141 17144
imp 17145 89
imp 17146 89
imp 248 17147
imp 17148 89
imp 17149 89
imp 17085 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
spec 17068 51 1387
= 0 241
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
imp 239 17164
imp 17165 89
= 0 280
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 277 17171
imp 17172 89
+ 12097 2926
s 17174
+ 17175 1
= 17176 17104
imp 17177 89
all 17178
imp 17179 89
+ 17109 17174
= 51 17181
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 17180 17186
imp 17187 89
+ 17 1328
s 17189
+ 17190 1
= 17191 316
imp 17192 89
all 17193
imp 17194 89
+ 321 17189
= 0 17196
imp 17197 89
all 17198
imp 17199 89
imp 17200 89
imp 17195 17201
imp 17202 89
imp 17203 89
imp 17188 17204
imp 17205 89
imp 17173 17206
imp 17100 17207
imp 254 17208
all 17209
all 17210
all 17211
imp 17166 89
imp 17085 17213
imp 17214 89
imp 17215 89
imp 17212 17216
imp 17217 89
imp 17218 89
imp 17166 17219
imp 17220 89
imp 17221 89
imp 17085 17222
imp 17223 89
imp 17224 89
all 17225
imp 17226 89
spec 17156 0 1387
= 233 17072
imp 17229 89
all 17230
imp 17231 89
+ 17077 0
= 0 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17232 17238
imp 17239 89
= 7 17087
imp 17241 89
all 17242
imp 17243 89
+ 17092 5
= 0 17245
imp 17246 89
all 17247
imp 17248 89
imp 17249 89
imp 17244 17250
imp 17251 89
+ 2949 2649
s 17253
+ 17254 1
= 17255 17104
imp 17256 89
all 17257
imp 17258 89
+ 17109 17253
= 51 17260
imp 17261 89
all 17262
imp 17263 89
imp 17264 89
imp 17259 17265
imp 17266 89
+ 17 12079
s 17268
+ 17269 1
= 17270 17104
imp 17271 89
all 17272
imp 17273 89
+ 17109 17268
= 0 17275
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 17274 17280
imp 17281 89
imp 17282 89
imp 17267 17283
imp 17284 89
imp 17252 17285
imp 17100 17286
imp 254 17287
all 17288
all 17289
all 17290
imp 17240 89
imp 17085 17292
imp 17293 89
imp 17294 89
imp 17291 17295
imp 17296 89
imp 17297 89
imp 17240 17298
imp 17299 89
imp 17300 89
imp 17085 17301
imp 17302 89
spec 17225 51 1387
+ 216 0
= 17305 17072
spec 17074 0 1387
= 17305 1
= 1 17072
= 17072 1
= 17072 193
refl 17072
law 17312
subst 17311 1573 51 1612 17313
subst 17310 216 3149 3296 17314
subst 17309 17072 3149 17315 17313
+ 3149 0
add0 3149
law 17318
= 17305 14710
refl 17305
law 17321
subst 17320 216 3149 3296 17322
subst 17308 17317 3149 17319 17323
subst 17308 3149 17072 17316 17324
mp 17306 17307 17325
intro 17326
mp 17076 1387 17327
* 0 17072
+ 17329 51
= 51 17330
spec 17080 0 1387
= 1 17330
= 17330 1
= 17330 1375
= 17329 1
* 0 3149
spec 49 3149 1387
= 17329 48
refl 17329
law 17340
subst 17339 17072 3149 17315 17341
subst 17336 17337 0 17338 17342
refl 17330
law 17344
subst 17335 17329 0 17343 17345
subst 17334 1593 51 1594 17346
subst 17333 17330 51 17347 17345
mp 17331 17332 17348
intro 17349
mp 17082 17328 17350
intro 17351
mp 17085 1387 17352
= 3149 17072
spec 17230 51 1387
mp 17354 17355 17316
intro 17356
mp 17232 1387 17357
+ 17329 0
= 0 17359
spec 17235 0 1387
= 1 17359
= 17359 1
+ 0 0
add0 0
law 17365
= 17359 14710
refl 17359
law 17368
subst 17367 17329 0 17343 17369
subst 17363 17364 0 17366 17370
subst 17362 17359 0 17371 17369
mp 17360 17361 17372
intro 17373
mp 17237 17358 17374
intro 17375
mp 17240 1387 17376
= 250 112
imp 17378 89
all 17379
imp 17380 89
spec 181 17 1387
= 2 112
imp 17383 89
all 17384
imp 17385 89
= 703 0
imp 17387 89
all 17388
imp 17389 89
imp 97 5652
imp 17390 17391
spec 5665 0 5666
spec 17392 17 17393
mp 254 17394 1387
spec 97 17 1387
mp 17386 17395 17396
mp 17381 17382 17397
intro 17398
dne 17399
intro 17400
intro 17401
intro 17402
gen 17403
gen 17404
gen 17405
mp 17291 1387 17406
mp 17240 17353 17376
intro 17408
mp 17294 17407 17409
intro 17410
mp 17297 17377 17411
intro 17412
mp 17300 17353 17413
intro 17414
mp 17303 17304 17415
intro 17416
mp 17227 17228 17417
intro 17418
mp 17158 17159 17419
intro 17420
mp 17070 17071 17421
intro 17422
gen 17423
gen 17424
mp 364 16995 17425
intro 17426
spec 10197 1 10198
spec 13770 5 17428
spec 10547 1 10548
mp 108 17430 1387
mp 187 17431 1387
mp 186 17429 17432
mp 204 17433 1387
mp 10183 10184 17434
intro 17435
dne 17436
intro 17437
intro 17438
gen 17439
gen 17440
mp 215 17427 17441
intro 17442
mp 192 16204 1387
= 703 112
imp 17445 89
all 17446
imp 17447 89
spec 17446 1 1387
+ 702 5
= 17450 1
= 1 133
refl 135
law 17453
subst 17452 135 17 1387 17454
subst 2254 17 135 17455 2256
= 17450 128
+ 51 3449
+ 112 193
+ 127 6
= 1 17460
= 17460 1
+ 112 233
+ 127 3174
= 17464 1
+ 51 113
+ 51 3728
= 17467 233
spec 12634 1 12635
refl 17466
law 17470
subst 17468 113 3449 17469 17471
+ 127 233
+ 51 128
= 17473 17474
spec 12646 51 12647
spec 17475 1 17476
subst 17465 17466 17458 17472 17477
= 17460 128
refl 17459
law 17480
subst 17479 193 233 14724 17481
subst 17462 17463 17458 17478 17482
subst 17461 17459 17458 17483 17481
+ 3741 1
+ 12386 5
= 17486 1
+ 12386 1
= 17488 17474
spec 3937 112 3938
spec 17489 1 17490
subst 17487 17466 17458 17472 17491
= 17450 13
refl 250
law 17494
subst 17493 249 3741 13199 17495
subst 17451 17485 17458 17492 17496
subst 17451 17458 17459 17484 17497
subst 17457 193 5 15443 17498
subst 17451 135 17 17456 17499
mp 13765 17449 17500
intro 17501
mp 17448 1387 17502
intro 17503
gen 17504
mp 196 17444 17505
intro 17506
dne 17507
mp 13768 1387 17508
intro 17509
= 112 113
= 1 13185
refl 14681
law 17513
subst 17512 14681 17 15079 17514
subst 17511 0 1 16211 17515
subst 8716 25 5 1387 17516
mp 37 1387 17517
intro 17518
dne 17519
mp 13768 1387 17520
intro 17521
mp 192 17510 17522
intro 17523
dne 17524
mp 13768 1387 17525
intro 17526
gen 17527
mp 107 1387 17528
intro 17529
dne 17530
intro 17531
intro 17532
gen 17533
gen 17534
mp 211 17443 17535
intro 17536
imp 186 89
= 8 168
imp 17539 89
all 17540
imp 17541 89
imp 17538 17542
all 17543
imp 206 17544
all 17545
imp 97 89
imp 17547 16540
all 17548
ind 206
mp 97 1387 13776
intro 17551
dne 17552
intro 17553
gen 17554
mp 17549 17550 17555
= 25 249
imp 17557 89
all 17558
imp 17559 89
spec 175 1 1387
spec 174 17 17561
imp 16601 510
spec 17563 1 1387
imp 764 8725
spec 175 17 1387
spec 17565 1 17566
mp 121 17567 1387
subst 5652 193 5 15443 17568
mp 13768 1387 17569
intro 17570
mp 420 17564 17571
mp 412 17562 17572
subst 16597 193 5 15443 17573
mp 17560 1387 17574
intro 17575
gen 17576
mp 196 17444 17577
intro 17578
dne 17579
mp 17542 1387 17580
intro 17581
spec 97 6 1387
subst 16523 0 1 16211 17583
mp 17542 1387 17584
intro 17585
mp 192 17582 17586
intro 17587
dne 17588
intro 17589
gen 17590
intro 17591
gen 17592
mp 17546 17556 17593
mp 207 17537 17594
intro 17595
= 193 0
imp 17597 89
= 6 193
imp 17599 89
all 17600
imp 17601 89
imp 17598 17602
imp 198 17603
all 17604
= 0 0
imp 17606 89
= 0 193
imp 17608 89
all 17609
imp 17610 89
imp 17607 17611
ind 198
refl 0
law 17614
mp 17606 1387 17615
intro 17616
dne 17617
intro 17618
mp 17612 17613 17619
= 193 193
spec 17600 1 1387
refl 193
law 17623
mp 17621 17622 17624
intro 17625
intro 17626
intro 17627
gen 17628
mp 17605 17620 17629
mp 199 17596 17630
intro 17631
mp 186 17429 1387
spec 110 1 1387
spec 109 5 17634
subst 1404 5 1 1387 1571
mp 1575 17635 17636
mp 204 17633 17637
mp 10183 10184 17638
intro 17639
intro 17640
gen 17641
gen 17642
mp 190 17632 17643
intro 17644
nz 1
law 17646
+ 5 193
= 17648 14679
+ 1 6
= 17650 14710
= 6 0
imp 17651 17652
+ 1 168
= 17654 13
= 168 5
imp 17655 17656
all 17657
spec 46 193 1387
spec 17658 0 17659
spec 17653 5 17660
+ 17 6
= 17662 1
= 1 14681
refl 14679
law 17665
subst 17664 14679 5 14685 17666
subst 14659 5 14679 17667 1387
+ 17 3174
= 17669 1
+ 17 233
= 17671 14668
spec 12487 51 12488
spec 17672 1 17673
subst 17670 3935 14656 14666 17674
= 17662 25
refl 17648
law 17677
subst 17676 193 233 14724 17678
subst 17663 13628 14656 17675 17679
subst 17663 14656 7 14700 17680
subst 17663 7 14679 17668 17681
mp 17649 17661 17682
mp 17597 17647 17683
mp 89 1387 17684
intro 17685
gen 17686
mp 179 1387 17687
intro 17688
dne 17689
intro 17690
gen 17691
mp 182 17645 17692
intro 17693
spec 16880 1 1387
+ 249 5
= 17696 193
= 1 135
refl 25
law 17699
subst 17698 25 5 1387 17700
subst 1404 5 25 17701 1571
= 17696 1
+ 51 42
s 25
s 135
= 1 17706
= 17706 1
+ 42 51
+ 5 112
+ 17710 51
= 17711 1
+ 1 3443
spec 13629 17 13631
+ 1 1354
+ 5 3333
= 17716 8
refl 17715
law 17718
subst 17717 1354 3443 3452 17719
+ 17710 1
= 17721 12485
spec 22 17 12194
spec 17722 51 17723
subst 17712 17715 17713 17720 17724
subst 17712 17713 17704 17714 17725
s 42
= 1 17711
+ 42 0
s 17729
+ 17710 0
s 17731
= 17732 193
add0 42
law 17734
refl 17730
law 17736
subst 17733 17729 42 17735 17737
addS 42 0
law 17739
subst 17712 17730 17727 17738 17740
refl 17709
law 17742
subst 17728 17709 17727 17741 17743
= 17706 193
spec 3450 1 3451
refl 17705
law 17747
subst 17745 25 42 17746 17748
subst 17708 17727 17709 17744 17749
subst 17708 17709 17704 17726 17750
subst 17707 17705 17704 17751 17748
+ 3741 5
= 17753 1
+ 51 135
= 17755 233
refl 14668
law 17757
subst 17756 25 42 17746 17758
= 17485 17466
spec 3937 17 3938
spec 17760 1 17761
subst 17754 14668 17704 17759 17762
= 17696 13
refl 169
law 17765
subst 17764 168 3443 15089 17766
subst 17703 14667 17704 17763 17767
subst 17703 17704 17705 17752 17768
subst 17697 25 5 17702 17769
mp 170 17695 17770
intro 17771
mp 16882 1387 17772
intro 17773
gen 17774
mp 107 1387 17775
intro 17776
dne 17777
intro 17778
gen 17779
gen 17780
mp 176 17694 17781
intro 17782
spec 130 1 1387
+ 113 5
= 17785 18
= 12931 113
= 3728 112
imp 17787 17788
= 9592 8
= 9591 5
imp 17790 17791
all 17792
spec 40 113 1387
spec 17793 17 17794
spec 17789 5 17795
+ 3728 17
= 17797 1
+ 1 17710
+ 133 5
= 1 17800
= 17800 1
+ 17 127
+ 17803 5
= 17804 1
+ 5 3449
spec 32 112 12503
+ 17 3728
= 17808 25
refl 12485
law 17810
subst 17809 113 3449 17469 17811
+ 17803 1
+ 17 128
= 17813 17814
spec 12152 112 12153
spec 17815 1 17816
subst 17805 12485 17806 17812 17817
subst 17805 17806 17799 17807 17818
= 17800 13
spec 12634 5 12635
refl 159
law 17822
subst 17820 135 17710 17821 17823
subst 17802 17721 17799 17819 17824
subst 17801 159 17799 17825 17823
+ 3449 5
+ 5 127
+ 17828 17
= 17829 1
+ 1 135
+ 5 133
= 17832 8
refl 17831
law 17834
subst 17833 135 17710 17821 17835
+ 17828 1
= 17837 3602
spec 22 112 12194
spec 17838 5 17839
subst 17830 17831 17799 17836 17840
= 17797 42
refl 17785
law 17843
subst 17842 113 3449 17469 17844
subst 17798 17827 17799 17841 17845
subst 17798 17799 159 17826 17846
subst 17798 159 18 1387 17847
mp 17786 17796 17848
mp 114 17784 17849
intro 17850
mp 132 1387 17851
intro 17852
gen 17853
mp 162 1387 17854
intro 17855
dne 17856
intro 17857
gen 17858
gen 17859
gen 17860
mp 167 17783 17861
intro 17862
* 278 112
+ 17864 1
= 17865 146
imp 17866 89
all 17867
imp 17868 89
* 255 127
+ 17870 1
= 17871 17864
imp 17872 89
all 17873
imp 17874 89
+ 1360 2721
+ 17864 17876
= 17877 146
spec 17873 17876 1387
+ 2409 64
+ 17870 17880
= 17881 1363
= 1 12037
refl 618
law 17884
subst 17883 618 127 1387 17885
subst 10985 127 618 17886 10987
* 12037 5
+ 2409 17888
+ 17870 17889
* 12037 1
= 17890 17891
= 1 3728
refl 113
law 17894
subst 17893 113 17 1387 17895
subst 2254 17 113 17896 2256
= 17890 1
+ 1360 4334
+ 12077 17899
+ 64 17900
* 618 113
* 12037 3728
= 1 17903
= 17903 1
+ 5 278
* 17906 3449
+ 17 255
* 17908 17828
= 17909 1
+ 64 1360
+ 12077 4334
+ 17911 17912
+ 2447 2409
* 127 255
+ 1328 17915
+ 17914 17916
= 17917 1
+ 1360 17912
+ 64 17919
+ 2409 17916
+ 2447 17921
= 17922 12885
+ 2409 12122
+ 1328 4405
= 17924 17925
spec 15133 12077 15134
spec 17926 4334 17927
refl 17920
law 17929
subst 17923 17919 17900 17928 17930
+ 17914 1
+ 2447 4405
= 17932 17933
spec 12995 1360 12996
spec 17934 17912 17935
subst 17918 17920 17901 17931 17936
* 5 3449
* 278 3449
+ 17938 17939
* 17 17828
* 255 17828
+ 17941 17942
= 17943 1
+ 17911 17939
+ 17914 17942
= 17946 17932
= 17942 1
+ 1329 17864
+ 2248 17870
= 17950 1
+ 12077 17864
+ 1328 17870
= 17953 12122
spec 12716 112 12717
refl 17952
law 17956
subst 17954 17864 4334 17955 17957
+ 1 17870
= 17950 17959
refl 17949
law 17961
subst 17960 1329 12077 12718 17962
subst 17951 17952 17912 17958 17963
* 255 8
+ 2248 1787
= 17965 17966
* 262 8
+ 17011 1972
= 17968 17969
all 17970
spec 74 278 1387
spec 17971 1 17972
spec 17967 112 17973
subst 17948 17949 17912 17964 17974
refl 17945
law 17976
subst 17947 17939 17912 17975 17977
+ 1 17942
= 17943 17979
= 17941 1
+ 59 1360
+ 69 2409
= 17983 4406
refl 17982
law 17985
subst 17984 59 64 2847 17986
spec 2867 1 2868
spec 72 112 17988
subst 17981 17982 17911 17987 17989
refl 17940
law 17991
subst 17980 17938 17911 17990 17992
subst 17944 17945 17913 17978 17993
* 17908 1
+ 70 1787
= 17995 17996
* 135 1
+ 386 59
= 17998 17999
all 18000
spec 80 5 1387
spec 18001 278 18002
spec 17997 3449 18003
subst 17910 17940 17913 17994 18004
subst 17910 17913 17901 17937 18005
* 17906 113
* 17908 3728
= 18008 17995
refl 18007
law 18010
subst 18009 113 3449 17469 18011
* 1 3728
= 17903 18013
spec 12348 5 12349
refl 17902
law 18016
subst 18014 618 17906 18015 18017
subst 17905 18007 17907 18012 18018
subst 17905 17907 17901 18006 18019
subst 17904 17902 17901 18020 18017
+ 12077 1360
+ 64 18022
+ 4334 18023
+ 1328 2409
+ 2447 18025
+ 17915 18026
= 18027 1
+ 4334 18022
+ 64 18029
+ 17915 18025
+ 2447 18031
= 18032 12885
= 18031 1
+ 4334 1360
+ 12077 18035
+ 17915 2409
+ 1328 18037
= 18038 12122
+ 17915 1
+ 1 17915
= 18040 18041
spec 15 4334 1387
spec 18042 1360 18043
refl 18036
law 18045
subst 18039 18035 17899 18044 18046
+ 17915 12122
+ 1328 18040
= 18048 18049
* 278 262
+ 18051 8
+ 18051 1
+ 5 18053
= 18052 18054
all 18055
spec 34 4334 1387
spec 18056 12077 18057
spec 18050 1360 18058
subst 18034 18036 17900 18047 18059
refl 18030
law 18061
subst 18033 18029 17900 18060 18062
+ 17915 12885
+ 2447 18040
= 18064 18065
spec 18056 64 18057
spec 18066 18022 18067
subst 18028 18030 17901 18063 18068
* 618 1
+ 1360 18070
+ 4334 18071
+ 17915 17889
= 18073 18040
= 17889 1
+ 64 12077
+ 1360 18076
+ 2447 1328
+ 2409 18078
= 18079 1
+ 1360 12077
+ 64 18081
+ 2409 1328
+ 2447 18083
= 18084 12885
spec 4407 12077 4408
refl 18082
law 18087
subst 18085 18081 18022 18086 18088
+ 2409 12885
= 18090 17933
spec 15133 64 15134
spec 18091 12077 18092
subst 18080 18082 18023 18089 18093
= 17889 4405
= 17888 1
* 17906 1
* 17908 5
= 18098 1
+ 59 1329
+ 69 2248
= 18101 1
+ 64 1329
+ 2447 2248
= 18104 12885
refl 18103
law 18106
subst 18105 1329 12077 12718 18107
= 18101 12722
refl 18100
law 18110
subst 18109 59 64 2847 18111
subst 18102 18103 18076 18108 18112
spec 17997 1 18003
subst 18099 18100 18076 18113 18114
= 17888 64
refl 18070
law 18117
subst 18116 618 17906 18015 18118
subst 18096 18097 18076 18115 18119
refl 18071
law 18121
subst 18095 18070 18076 18120 18122
subst 18075 18077 18023 18094 18123
refl 18072
law 18125
subst 18074 18071 18023 18124 18126
+ 1 17889
= 17890 18128
+ 17864 18071
refl 18130
law 18131
subst 18129 17864 4334 17955 18132
subst 17898 18072 18024 18127 18133
subst 17898 18024 17901 18069 18134
subst 17898 17901 17902 18021 18135
subst 17892 113 17 17897 18136
subst 17882 618 127 17887 18137
mp 17878 17879 18138
intro 18139
mp 17875 1387 18140
intro 18141
gen 18142
mp 116 1387 18143
intro 18144
dne 18145
mp 17869 1387 18146
intro 18147
gen 18148
mp 131 1387 18149
intro 18150
dne 18151
intro 18152
intro 18153
gen 18154
gen 18155
gen 18156
gen 18157
mp 158 17863 18158
intro 18159
+ 278 112
+ 18161 1
= 18162 133
imp 18163 89
all 18164
imp 18165 89
+ 255 127
+ 18167 1
= 18168 18161
imp 18169 89
all 18170
imp 18171 89
+ 18161 8
= 18173 133
spec 18170 8 1387
+ 18167 18
= 18176 3449
+ 12037 1
= 18176 18178
= 18176 1
+ 112 278
+ 5 18181
+ 1 18182
+ 618 113
+ 12037 3728
= 1 18185
= 18185 1
+ 17906 3449
+ 17908 17828
= 18189 1
+ 1 18181
+ 5 18191
spec 32 18181 12503
+ 278 3449
+ 5 18194
+ 255 17828
+ 17 18196
= 18197 25
= 18196 1
+ 1 18161
+ 5 18167
= 18201 8
spec 12348 112 12349
refl 18200
law 18204
subst 18202 18161 18181 18203 18205
+ 255 8
+ 5 9671
= 18207 18208
+ 262 8
+ 5 9686
= 18210 18211
all 18212
spec 34 278 1387
spec 18213 1 18214
spec 18209 112 18215
subst 18199 18200 18191 18206 18216
refl 18195
law 18218
subst 18198 18194 18191 18217 18219
+ 17908 1
+ 17 9671
= 18221 18222
spec 12152 278 12153
spec 18223 3449 18224
subst 18190 18195 18192 18220 18225
subst 18190 18192 18183 18193 18226
+ 17906 113
+ 17908 3728
= 18229 18221
refl 18228
law 18231
subst 18230 113 3449 17469 18232
+ 1 3728
= 18185 18234
refl 18184
law 18236
subst 18235 618 17906 18015 18237
subst 18187 18228 18188 18233 18238
subst 18187 18188 18183 18227 18239
subst 18186 18184 18183 18240 18237
+ 18181 13
+ 127 255
+ 18243 12203
= 18244 1
+ 1 17906
+ 112 18246
+ 5 17908
+ 127 18248
= 18249 1
+ 112 17906
+ 1 18251
+ 127 17908
+ 5 18253
= 18254 8
+ 127 25
= 18256 17814
spec 12646 5 12647
spec 18257 278 18258
refl 18252
law 18260
subst 18255 18251 18182 18259 18261
spec 3603 17906 12654
subst 18250 18252 18183 18262 18263
+ 278 13
+ 112 18265
+ 255 12203
+ 127 18267
= 18268 128
= 18267 1
+ 1 618
+ 5 12037
= 18272 8
refl 18271
law 18274
subst 18273 618 17906 18015 18275
spec 18209 5 18215
subst 18270 18271 18246 18276 18277
refl 18266
law 18279
subst 18269 18265 18246 18278 18280
+ 18243 1
+ 127 9671
= 18282 18283
+ 618 1
= 18285 12643
all 18286
spec 23 112 1387
spec 18287 278 18288
spec 18284 13 18289
subst 18245 18266 18247 18281 18290
subst 18245 18247 18183 18264 18291
+ 18181 8
+ 18243 18
= 18294 18282
refl 18293
law 18296
subst 18295 8 13 12445 18297
+ 1 18
= 18176 18299
refl 18173
law 18301
subst 18300 18161 18181 18203 18302
subst 18180 18293 18242 18298 18303
subst 18180 18242 18183 18292 18304
subst 18180 18183 18184 18241 18305
subst 18179 113 17 17897 18306
subst 18177 618 127 17887 18307
mp 18174 18175 18308
intro 18309
mp 18172 1387 18310
intro 18311
gen 18312
mp 116 1387 18313
intro 18314
dne 18315
mp 18166 1387 18316
intro 18317
gen 18318
mp 131 1387 18319
intro 18320
dne 18321
intro 18322
intro 18323
gen 18324
gen 18325
gen 18326
gen 18327
mp 145 18160 18328
intro 18329
= 3601 17
spec 16794 8 1387
+ 278 18
= 18333 1
= 18333 13
= 1 9591
subst 18336 3728 112 1387 9748
subst 2243 112 3728 18337 2245
+ 1 17828
+ 9591 5
= 1 18340
= 18340 1
+ 9942 5
= 18343 1
+ 5 11019
spec 32 127 12503
+ 17 618
= 18347 25
spec 12410 1 12411
refl 3602
law 18350
subst 18348 128 11019 18349 18351
+ 9942 1
+ 17 9659
= 18353 18354
spec 12152 127 12153
spec 18355 1 18356
subst 18344 3602 18345 18352 18357
subst 18344 18345 18339 18346 18358
= 18340 13
spec 12410 5 12411
refl 12931
law 18362
subst 18360 3728 17828 18361 18363
subst 18342 17837 18339 18359 18364
subst 18341 12931 18339 18365 18363
+ 127 13
+ 278 12203
= 18368 1
+ 5 9591
= 18370 8
refl 18234
law 18372
subst 18371 3728 17828 18361 18373
all 18209
spec 34 127 1387
spec 18375 1 18376
spec 12645 5 18377
subst 18369 18234 18339 18374 18378
= 18333 9659
refl 3601
law 18381
subst 18380 8 13 12445 18382
subst 18334 18367 18339 18379 18383
subst 18334 18339 12931 18366 18384
subst 18335 3728 112 18338 18385
subst 18334 113 17 17897 18386
mp 18331 18332 18387
intro 18388
mp 16796 1387 18389
intro 18390
gen 18391
mp 116 1387 18392
intro 18393
dne 18394
mp 11726 1387 18395
intro 18396
gen 18397
mp 116 1387 18398
intro 18399
dne 18400
intro 18401
intro 18402
gen 18403
gen 18404
gen 18405
mp 126 18330 18406
intro 18407
= 14679 1
spec 106 0 1387
= 14681 1
subst 18411 5 1 1387 14685
mp 18409 18410 18412
intro 18413
intro 18414
gen 18415
gen 18416
mp 111 18408 18417
intro 18418
= 1375 193
spec 100 51 1387
= 1 6
subst 18422 193 233 14724 17624
subst 14709 233 193 18423 14707
mp 18420 18421 18424
intro 18425
gen 18426
mp 103 18419 18427
intro 18428
spec 95 1 1387
spec 3 1 1387
mp 3 18430 18431
intro 18432
gen 18433
mp 98 18429 18434
intro 18435
= 14710 1
spec 90 0 1387
mp 18437 18438 14714
intro 18439
gen 18440
mp 93 18436 18441
intro 18442
* 69 193
* 5 193
* 17 18445
= 18444 18446
imp 84 18447
all 18448
* 59 0
* 1 0
* 5 18451
= 18450 18452
ind 84
* 69 0
= 18455 1
* 5 0
= 1597 70
= 1 18457
mul0 1
law 18460
refl 18451
law 18462
subst 18459 18451 0 18461 18463
refl 18457
law 18465
subst 18458 0 18451 18464 18466
= 1 1597
mul0 5
law 18469
subst 18468 18457 0 18470 18466
subst 16205 18457 18452 18467 18471
mul0 59
law 18473
subst 18456 0 18452 18472 18474
mp 18453 18454 18475
* 495 6
= 18477 1
+ 82 69
+ 2414 495
= 18480 1
+ 83 69
+ 15367 495
= 18483 1
+ 59 5
* 17 18485
+ 69 17
* 112 18487
= 18488 386
* 17 6
= 1 18490
mulS 5 1
law 18492
refl 18445
law 18494
subst 18491 18445 18485 18493 18495
refl 18486
law 18497
subst 18489 18485 18445 18496 18498
= 1 18488
+ 69 1
* 112 18501
+ 15367 386
= 18502 18503
spec 2724 59 2725
spec 18504 5 18505
subst 18500 18486 18482 18506 18498
subst 18484 18486 18446 18499 18507
= 18480 14468
refl 18479
law 18510
subst 18509 82 83 1387 18511
subst 18481 18482 18446 18508 18512
mulS 69 1
law 18514
subst 18478 18479 18446 18513 18515
intro 18516
gen 18517
mp 18449 18476 18518
gen 18519
gen 18520
mp 87 18443 18521
intro 18522
+ 112 17
* 18524 5
= 18525 1
* 1 18
* 5 18524
= 18528 1
+ 2640 64
+ 1360 2447
= 18531 1
+ 70 64
+ 148 2447
+ 148 1
= 18534 18535
spec 66 1 1387
spec 65 5 18537
refl 18533
law 18539
subst 18536 64 59 18538 18540
+ 1 2447
= 18531 18542
spec 65 17 18537
refl 18530
law 18545
subst 18543 2640 70 18544 18546
subst 18532 18533 77 18541 18547
* 5 113
+ 1360 59
= 18549 18550
spec 73 17 12293
spec 18551 5 18552
subst 18529 18530 77 18548 18553
* 18524 1
* 1 18524
= 18555 18556
spec 66 18 1387
spec 18557 1 18558
subst 18526 18527 77 18554 18559
gen 18560
gen 18561
gen 18562
mp 81 18523 18563
intro 18564
* 17 17648
* 17 193
+ 69 18567
= 18566 18568
imp 72 18569
all 18570
* 5 14710
+ 59 18457
= 18572 18573
ind 72
* 17 14679
= 18576 1
= 69 1
+ 59 0
+ 69 0
= 18580 18501
refl 18579
law 18582
subst 18581 0 18457 18471 18583
= 1 18580
add0 59
law 18586
subst 18585 18579 59 18587 18583
subst 18578 18579 18573 18584 18588
= 18576 70
refl 18572
law 18591
subst 18590 14710 1 14714 18592
subst 18577 59 18573 18589 18593
mp 18574 18575 18594
* 112 17662
= 18596 1
* 17 9
s 18
* 112 18599
= 18600 1
+ 68 17
* 112 18
+ 18603 112
= 18604 1
+ 71 17
+ 495 148
+ 18607 112
= 18608 1
+ 70 17
+ 69 18610
+ 148 112
+ 495 18612
+ 495 1
= 18613 18614
* 112 6
= 1 18616
mulS 17 1
law 18618
refl 18567
law 18620
subst 18617 18567 18610 18619 18621
refl 18611
law 18623
subst 18615 18610 18567 18622 18624
+ 18607 1
+ 495 18535
= 18626 18627
+ 2422 5
+ 18629 1
+ 2422 8
= 18630 18631
all 18632
spec 23 69 1387
spec 18633 70 18634
spec 18628 17 18635
subst 18609 18611 18568 18625 18636
= 18604 3449
refl 18602
law 18639
subst 18638 68 71 1387 18640
subst 18605 18606 18568 18637 18641
mulS 17 8
law 18643
subst 18601 18602 18568 18642 18644
= 18596 386
addS 5 1
law 18647
refl 18566
law 18649
subst 18646 17648 9 18648 18650
subst 18597 18598 18568 18645 18651
intro 18652
gen 18653
mp 18571 18595 18654
gen 18655
gen 18656
mp 75 18565 18657
intro 18658
= 18445 16231
imp 65 18660
all 18661
= 18451 48
ind 65
= 18457 1
* 0 5
= 1 18666
spec 49 1 1387
refl 48
law 18669
subst 18667 48 0 18668 18670
subst 18665 0 48 18671 18461
mp 18663 18664 18672
= 18490 1
= 18487 1
+ 64 5
* 6 17
= 1 18677
spec 62 1 1387
spec 61 5 18679
refl 16231
law 18681
subst 18678 16231 18676 18680 18682
= 18487 42
refl 18485
law 18685
subst 18684 59 64 1387 18686
subst 18675 18676 16231 18683 18687
subst 18674 18485 16231 18688 18493
intro 18689
gen 18690
mp 18662 18673 18691
gen 18692
mp 67 18659 18693
intro 18694
* 6 193
+ 18445 193
= 18696 18697
imp 61 18698
all 18699
+ 18451 0
= 16347 18701
ind 61
= 16351 1
+ 18457 0
= 1 18705
add0 18451
law 18707
refl 18701
law 18709
subst 18706 18701 18451 18708 18710
subst 16205 18451 18701 18711 18464
subst 18704 0 18701 18712 16355
mp 18702 18703 18713
* 168 6
= 18715 1
+ 14932 168
= 18717 1
+ 60 6
+ 69 5
+ 18720 168
= 18721 1
+ 60 5
s 18723
+ 18720 17
s 18725
= 18726 1
+ 18485 1
s 18728
+ 18487 5
s 18730
= 18731 1
+ 18485 193
+ 18487 6
= 18734 17650
refl 18733
law 18736
subst 18735 18485 18445 18496 18737
= 1 18734
addS 18485 1
law 18740
subst 18739 18733 18729 18741 18737
subst 18732 18733 18697 18738 18742
= 18726 193
+ 18720 1
+ 18501 5
= 18745 18746
+ 589 1
+ 18614 5
= 18748 18749
all 18750
spec 29 59 1387
spec 18751 1 18752
spec 18747 5 18753
refl 18724
law 18755
subst 18744 18723 18728 18754 18756
subst 18727 18729 18697 18743 18757
addS 60 5
law 18759
subst 18722 18724 18697 18758 18760
= 18717 17654
subst 18762 58 60 1387 16477
subst 18718 18719 18697 18761 18763
mulS 6 1
law 18765
subst 18716 16475 18697 18764 18766
intro 18767
gen 18768
mp 18700 18714 18769
gen 18770
mp 63 18695 18771
intro 18772
* 51 193
= 18774 193
imp 56 18775
all 18776
* 51 0
= 18778 0
ind 56
mul0 51
law 18781
mp 18779 18780 18782
* 51 6
= 18784 1
+ 55 51
+ 234 51
= 18787 1
+ 55 0
s 18789
+ 234 0
s 18791
= 18792 1
s 55
= 235 193
refl 18794
law 18796
subst 18795 55 1 1387 18797
= 18792 193
add0 55
law 18800
refl 18790
law 18802
subst 18799 18789 55 18801 18803
subst 18793 18794 193 18798 18804
addS 55 0
law 18806
subst 18788 18790 193 18805 18807
mulS 51 1
law 18809
subst 18785 18786 193 18808 18810
intro 18811
gen 18812
mp 18777 18783 18813
mp 57 18773 18814
intro 18815
= 12245 1
+ 18451 1
+ 18457 5
= 18819 1
= 18819 13
refl 18818
law 18822
subst 18821 18451 0 18461 18823
subst 18820 2 1 18431 18824
mulS 1 0
law 18826
subst 18817 18818 1 18825 18827
gen 18828
mp 54 18816 18829
intro 18830
* 0 193
= 18832 0
imp 49 18833
all 18834
= 1586 0
ind 49
mp 18836 18837 1602
* 0 6
= 18839 1
+ 48 0
+ 18666 0
= 18842 1
add0 48
law 18844
subst 18843 48 0 1387 18845
mulS 0 1
law 18847
subst 18840 18841 0 18846 18848
intro 18849
gen 18850
mp 18835 18838 18851
mp 50 18831 18852
intro 18853
= 113 25
imp 18855 11016
= 128 8
= 127 5
imp 18857 18858
all 18859
spec 40 17 1387
spec 18860 5 18861
spec 18856 1 18862
= 135 1
= 17710 1
spec 14 5 14706
subst 18865 13 8 18866 1387
subst 18864 42 8 18867 17746
mp 36 18863 18868
intro 18869
gen 18870
gen 18871
gen 18872
mp 47 18854 18873
intro 18874
+ 17 193
= 18876 17648
imp 18877 37
imp 38 18878
all 18879
= 14679 14710
imp 18881 104
ind 38
subst 18411 14710 1 14714 1387
subst 10544 14679 1 18884 17667
intro 18885
mp 18882 18883 18886
= 17705 9
inj 25 8
law 18889
+ 112 6
= 18891 1
subst 18892 17648 9 18648 1387
= 1 18891
addS 17 1
law 18895
refl 18876
law 18897
subst 18894 18876 17705 18896 18898
subst 17708 18876 9 18893 18899
mp 18888 18890 18900
mp 36 1387 18901
intro 18902
intro 18903
gen 18904
mp 18880 18887 18905
gen 18906
gen 18907
mp 41 18875 18908
intro 18909
+ 112 18
= 18911 1
+ 18524 5
= 18913 1
+ 12203 1
+ 17 112
+ 18916 1
= 18917 12911
spec 12152 17 12153
spec 18918 1 18919
= 18913 13
spec 3450 5 3451
refl 19
law 18923
subst 18921 18 12203 18922 18924
subst 18914 18915 31 18920 18925
= 1 18913
+ 18524 1
= 18928 12910
spec 12933 5 12934
spec 18929 1 18930
subst 18927 19 20 18931 18924
subst 18912 19 31 18926 18932
gen 18933
gen 18934
gen 18935
mp 35 18910 18936
intro 18937
+ 17 13
+ 135 17
= 1 18940
spec 12933 1 12934
spec 12151 5 18942
refl 26
law 18944
subst 18941 26 18939 18943 18945
= 18911 113
refl 20
law 18948
subst 18947 8 13 12445 18949
subst 18912 18939 26 18946 18950
subst 18914 20 26 18951 18931
gen 18952
gen 18953
gen 18954
mp 30 18938 18955
intro 18956
+ 18 193
+ 17 17648
= 18958 18959
imp 21 18960
all 18961
+ 8 0
+ 5 14710
= 18963 18964
ind 21
+ 18 0
= 18967 1
= 18 25
= 1 14679
refl 14710
law 18971
subst 18970 14710 1 14714 18972
refl 8
law 18974
subst 18969 1 14710 18973 18975
add0 8
law 18977
subst 18968 8 18964 18976 18978
mp 18965 18966 18979
+ 18524 6
= 18981 1
s 19
s 18913
= 18984 1
s 20
s 18911
= 18987 1
+ 17 9
+ 112 18599
= 18990 113
= 1 17662
subst 18992 17648 9 18648 17678
refl 18989
law 18994
subst 18991 9 17648 18993 18995
= 1 18990
addS 17 8
law 18998
subst 18997 18989 18986 18999 18995
subst 18988 18989 18959 18996 19000
= 18984 193
refl 18983
law 19003
subst 19002 19 20 1387 19004
subst 18985 18986 18959 19001 19005
addS 18 1
law 19007
subst 18982 18983 18959 19006 19008
intro 19009
gen 19010
mp 18962 18980 19011
gen 19012
gen 19013
mp 24 18957 19014
intro 19015
= 17648 14651
imp 14 19017
all 19018
= 14710 2
ind 14
+ 0 5
= 1 19022
refl 2
law 19024
subst 19023 2 1 18431 19025
subst 18409 1 2 19026 14714
mp 19020 19021 19027
= 18599 1
s 13
= 1 14654
spec 11 1 1387
spec 10 5 19032
subst 19031 14651 19030 19033 14726
= 18599 193
refl 9
law 19036
subst 19035 8 13 1387 19037
subst 19029 19030 14651 19034 19038
subst 17663 9 14651 19039 18648
intro 19040
gen 19041
mp 19019 19028 19042
gen 19043
mp 16 19016 19044
intro 19045
+ 6 193
s 17648
= 19047 19048
imp 10 19049
all 19050
+ 193 0
= 19052 14711
ind 10
+ 6 0
= 19055 1
subst 17599 1 14710 18973 17624
add0 193
law 19058
subst 19056 193 14711 19057 19059
mp 19053 19054 19060
+ 168 6
= 19062 1
s 7
s 14657
= 19065 1
s 9
s 18599
= 19068 193
refl 19067
law 19070
subst 19069 9 17648 18993 19071
= 19065 193
refl 19064
law 19074
subst 19073 7 9 1387 19075
subst 19066 19067 19048 19072 19076
addS 6 1
law 19078
subst 19063 19064 19048 19077 19079
intro 19080
gen 19081
mp 19051 19061 19082
gen 19083
mp 12 19046 19084
intro 19085
+ 0 193
= 19087 193
imp 3 19088
all 19089
= 17364 0
ind 3
mp 19091 19092 17366
+ 0 6
= 19094 1
s 2
s 19022
= 19097 193
refl 19096
law 19099
subst 19098 2 1 1387 19100
addS 0 1
law 19102
subst 19095 19096 193 19101 19103
intro 19104
gen 19105
mp 19090 19093 19106
mp 4 19086 19107"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 * n3) = ((n1 * (n4 * n4)) + (Nat.succ 0)))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → ((n3 * n3) = ((n1 * (n4 * n4)) + (Nat.succ 0))))))))))) :=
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
