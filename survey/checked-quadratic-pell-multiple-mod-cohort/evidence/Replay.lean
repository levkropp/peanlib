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
= 4 26
imp 204 9
all 205
imp 206 9
+ 32 1
= 31 208
imp 209 9
all 210
imp 211 9
imp 212 9
imp 207 213
imp 214 9
= 49 50
imp 216 9
all 217
imp 218 9
* 48 5
s 220
= 68 221
imp 222 9
all 223
imp 224 9
* 3 221
+ 226 24
= 13 227
imp 228 9
all 229
imp 230 9
imp 231 9
imp 225 232
imp 233 9
* 24 57
s 235
+ 236 3
s 48
* 238 5
s 239
= 237 240
imp 241 9
all 242
imp 243 9
* 3 240
+ 245 235
= 13 246
imp 247 9
all 248
imp 249 9
imp 250 9
imp 244 251
imp 252 9
imp 234 253
imp 219 254
all 255
all 256
s 13
* 258 24
s 259
= 42 260
imp 261 9
all 262
imp 263 9
* 3 260
+ 265 5
= 31 266
imp 267 9
all 268
imp 269 9
imp 270 9
imp 264 271
imp 272 9
imp 273 9
imp 257 274
imp 275 9
imp 276 9
imp 215 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 282 9
all 283
imp 284 9
imp 285 9
all 286
imp 287 9
all 288
all 289
v n16
v n13
* 291 292
= 42 293
imp 294 9
all 295
imp 296 9
v n18
* 31 298
v n17
* 300 24
+ 299 301
s 302
+ 303 3
= 304 94
imp 305 9
all 306
imp 307 9
+ 99 302
= 57 309
imp 310 9
all 311
imp 312 9
imp 313 9
imp 308 314
imp 315 9
* 24 298
+ 31 317
s 318
+ 319 3
= 320 113
imp 321 9
all 322
imp 323 9
+ 118 318
= 75 325
imp 326 9
all 327
imp 328 9
imp 329 9
imp 324 330
imp 331 9
imp 332 9
imp 316 333
imp 334 9
imp 84 335
imp 66 336
imp 297 337
all 338
all 339
all 340
v n9
s 342
+ 343 3
* 292 43
s 345
* 346 5
s 347
= 344 348
imp 349 9
all 350
imp 351 9
* 3 348
+ 353 342
= 13 354
imp 355 9
all 356
imp 357 9
imp 358 9
imp 352 359
imp 360 9
v n8
s 362
+ 363 3
* 346 24
s 365
= 364 366
imp 367 9
all 368
imp 369 9
* 3 366
+ 371 362
= 31 372
imp 373 9
all 374
imp 375 9
imp 376 9
imp 370 377
imp 378 9
imp 379 9
imp 361 380
imp 381 9
imp 382 9
imp 341 383
imp 384 9
imp 385 9
imp 40 386
imp 387 9
imp 388 9
imp 22 389
imp 390 9
imp 391 9
all 392
imp 393 9
imp 394 9
all 395
imp 396 9
imp 397 9
all 398
imp 399 9
imp 400 9
all 401
imp 402 9
= 49 43
imp 404 9
all 405
imp 406 9
s 108
+ 408 3
= 409 240
imp 410 9
all 411
imp 412 9
+ 245 108
= 13 414
imp 415 9
all 416
imp 417 9
imp 418 9
imp 413 419
imp 420 9
imp 234 421
imp 407 422
all 423
all 424
* 363 24
s 426
= 155 427
imp 428 9
all 429
imp 430 9
* 3 427
+ 432 75
= 31 433
imp 434 9
all 435
imp 436 9
imp 437 9
imp 431 438
imp 439 9
imp 440 9
imp 425 441
imp 442 9
imp 443 9
imp 215 444
imp 445 9
imp 446 9
all 447
imp 448 9
imp 449 9
all 450
imp 451 9
= 23 50
imp 453 9
all 454
imp 455 9
+ 1 24
= 457 75
imp 456 458
+ 50 3
= 460 1
imp 461 9
all 462
imp 463 9
= 24 0
imp 464 465
imp 466 9
imp 459 467
imp 468 9
imp 219 422
all 470
all 471
imp 472 274
imp 473 9
imp 474 9
imp 215 475
imp 476 9
imp 477 9
all 478
imp 479 9
imp 480 9
all 481
imp 482 9
* 362 362
* 484 24
+ 50 485
* 484 3
+ 13 487
= 486 488
imp 489 9
all 490
imp 491 9
imp 492 9
all 493
imp 494 9
* 484 362
* 496 24
+ 75 497
* 57 31
* 499 362
* 496 3
+ 500 501
= 498 502
imp 503 9
all 504
imp 505 9
imp 506 9
all 507
imp 508 9
imp 509 9
imp 495 510
imp 511 9
imp 483 512
imp 469 513
imp 452 514
imp 403 515
all 516
all 517
all 518
all 519
all 520
all 521
imp 194 522
all 523
all 524
all 525
all 526
all 527
= 42 85
imp 529 9
all 530
imp 531 9
v n14
* 31 533
* 292 24
+ 534 535
s 536
+ 537 3
= 538 94
imp 539 9
all 540
imp 541 9
+ 99 536
= 57 543
imp 544 9
all 545
imp 546 9
imp 547 9
imp 542 548
imp 549 9
* 24 533
+ 31 551
s 552
+ 553 3
= 554 113
imp 555 9
all 556
imp 557 9
+ 118 552
= 75 559
imp 560 9
all 561
imp 562 9
imp 563 9
imp 558 564
imp 565 9
imp 566 9
imp 550 567
imp 568 9
imp 84 569
imp 66 570
imp 532 571
all 572
all 573
all 574
* 343 5
s 576
= 364 577
imp 578 9
all 579
imp 580 9
* 3 577
+ 582 362
= 13 583
imp 584 9
all 585
imp 586 9
imp 587 9
imp 581 588
imp 589 9
+ 138 3
* 343 24
s 592
= 591 593
imp 594 9
all 595
imp 596 9
* 3 593
+ 598 57
= 31 599
imp 600 9
all 601
imp 602 9
imp 603 9
imp 597 604
imp 605 9
imp 606 9
imp 590 607
imp 608 9
imp 609 9
imp 575 610
imp 611 9
imp 612 9
imp 40 613
imp 614 9
imp 615 9
imp 22 616
imp 617 9
imp 618 9
all 619
imp 620 9
imp 621 9
all 622
imp 623 9
imp 624 9
all 625
imp 626 9
imp 627 9
all 628
imp 629 9
* 85 43
= 42 631
imp 632 9
all 633
imp 634 9
imp 635 571
all 636
all 637
all 638
* 342 57
s 640
* 641 5
s 642
= 137 643
imp 644 9
all 645
imp 646 9
* 3 643
+ 648 50
= 13 649
imp 650 9
all 651
imp 652 9
imp 653 9
imp 647 654
imp 655 9
* 641 24
s 657
= 155 658
imp 659 9
all 660
imp 661 9
* 3 658
+ 663 75
= 31 664
imp 665 9
all 666
imp 667 9
imp 668 9
imp 662 669
imp 670 9
imp 671 9
imp 656 672
imp 673 9
imp 674 9
imp 639 675
imp 676 9
imp 677 9
imp 40 678
imp 679 9
imp 680 9
imp 22 681
imp 682 9
imp 683 9
all 684
imp 685 9
imp 686 9
all 687
imp 688 9
imp 689 9
all 690
imp 691 9
imp 692 9
all 693
imp 694 9
* 5 5
* 696 3
= 697 24
imp 698 9
all 699
imp 700 9
imp 695 701
imp 630 702
all 703
all 704
all 705
all 706
all 707
all 708
all 709
imp 710 9
imp 528 711
imp 712 9
imp 713 9
imp 290 714
imp 715 9
imp 716 9
imp 203 717
imp 718 9"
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
= 222 240
imp 1084 89
all 1085
imp 1086 89
+ 245 51
= 17 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
= 174 0
imp 1096 89
all 1097
imp 1098 89
* 5 283
s 1100
+ 1101 1
s 173
* 1103 117
s 1104
= 1102 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 1100
= 132 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 477 1118
imp 1099 1119
all 1120
all 1121
imp 1095 89
imp 1122 1123
imp 1124 89
imp 1125 89
imp 1095 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
all 1134
* 5 267
s 1136
+ 1137 1
= 1138 1105
imp 1139 89
all 1140
imp 1141 89
+ 1110 1136
= 132 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1142 1148
imp 1149 89
imp 477 1150
imp 816 1151
all 1152
all 1153
imp 812 89
imp 1154 1155
imp 1156 89
imp 1157 89
imp 1095 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
= 174 938
imp 1167 89
all 1168
imp 1169 89
imp 1170 1151
all 1171
all 1172
* 117 283
s 1174
+ 1175 1
s 707
* 1177 5
s 1178
= 1176 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 1174
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 89
imp 1173 1193
imp 1194 89
imp 1195 89
imp 1095 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1166 1204
all 1205
all 1206
all 1207
imp 1166 89
all 1209
imp 1210 89
all 1211
all 1212
* 17 896
* 889 5
+ 1214 1215
s 1216
+ 1217 1
= 1218 302
imp 1219 89
all 1220
imp 1221 89
+ 307 1216
= 267 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1222 1228
imp 1229 89
* 5 896
+ 17 1231
s 1232
+ 1233 1
= 1234 321
imp 1235 89
all 1236
imp 1237 89
+ 326 1232
= 283 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 1230 1247
imp 1248 89
imp 292 1249
imp 276 1250
imp 259 1251
all 1252
all 1253
all 1254
= 939 224
imp 1256 89
all 1257
imp 1258 89
+ 229 260
= 132 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
= 956 240
imp 1268 89
all 1269
imp 1270 89
+ 245 283
= 17 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1271 1277
imp 1278 89
imp 1279 89
imp 1267 1280
imp 1281 89
imp 1282 89
imp 1255 1283
imp 1284 89
imp 1285 89
imp 253 1286
imp 1287 89
imp 1288 89
imp 237 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
= 5 51
imp 1304 197
imp 1305 89
imp 1303 1306
all 1307
all 1308
all 1309
all 1310
* 5 260
s 1312
+ 1313 1
= 1314 1105
imp 1315 89
all 1316
imp 1317 89
+ 1110 1312
= 132 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 477 1326
imp 1099 1327
all 1328
all 1329
= 255 240
imp 1331 89
all 1332
imp 1333 89
+ 245 117
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 1330 1343
imp 1344 89
imp 1345 89
imp 1095 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
= 1 51
imp 1354 1355
all 1356
all 1357
+ 17 153
+ 17 391
= 1359 1360
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
all 1367
all 1368
imp 526 206
imp 122 196
imp 1371 89
imp 1370 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
all 1377
all 1378
= 255 1179
imp 1380 89
all 1381
imp 1382 89
+ 1184 117
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 1173 1392
imp 1393 89
imp 1394 89
imp 1095 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 174 267
imp 1404 89
all 1405
imp 1406 89
* 5 295
s 1408
+ 1409 1
= 1410 1105
imp 1411 89
all 1412
imp 1413 89
+ 1110 1408
= 132 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1414 1420
imp 1421 89
imp 477 1422
imp 1407 1423
all 1424
all 1425
* 709 5
s 1427
= 255 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 117
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
imp 1441 89
imp 1426 1442
imp 1443 89
imp 1444 89
imp 1095 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
* 1 117
= 5 1454
imp 1455 89
imp 1453 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1403 1461
all 1462
all 1463
all 1464
= 708 1428
imp 1466 89
all 1467
imp 1468 89
+ 1433 132
= 17 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 1469 1475
imp 1476 89
imp 1477 89
imp 1426 1478
imp 1479 89
imp 1480 89
imp 1095 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1453 109
imp 1489 1490
all 1491
all 1492
all 1493
all 1494
= 174 940
imp 1496 89
all 1497
imp 1498 89
imp 1499 1423
all 1500
all 1501
s 709
* 1503 5
s 1504
= 255 1505
imp 1506 89
all 1507
imp 1508 89
* 1 1505
+ 1510 117
= 17 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
imp 1518 89
imp 1502 1519
imp 1520 89
imp 1521 89
imp 1095 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
* 5 117
= 1 1531
imp 1530 1532
imp 1489 1533
all 1534
all 1535
all 1536
all 1537
= 939 1012
imp 1539 89
all 1540
imp 1541 89
+ 1017 260
= 132 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
= 956 1031
imp 1551 89
all 1552
imp 1553 89
+ 1036 283
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 1562 89
imp 1550 1563
imp 1564 89
imp 1565 89
imp 1004 1566
imp 1567 89
imp 1568 89
imp 253 1569
imp 1570 89
imp 1571 89
imp 237 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 255 894
imp 1587 89
all 1588
imp 1589 89
v n14
* 17 1591
v n13
* 1593 5
+ 1592 1594
s 1595
+ 1596 1
= 1597 302
imp 1598 89
all 1599
imp 1600 89
+ 307 1595
= 267 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
imp 1601 1607
imp 1608 89
* 5 1591
+ 17 1610
s 1611
+ 1612 1
= 1613 321
imp 1614 89
all 1615
imp 1616 89
+ 326 1611
= 283 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1625 89
imp 1609 1626
imp 1627 89
imp 292 1628
imp 276 1629
imp 1590 1630
all 1631
all 1632
all 1633
s 293
* 1635 117
s 1636
= 939 1637
imp 1638 89
all 1639
imp 1640 89
* 1 1637
+ 1642 260
= 132 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1641 1648
imp 1649 89
* 1635 5
s 1651
= 956 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 283
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1650 1666
imp 1667 89
imp 1668 89
imp 1634 1669
imp 1670 89
imp 1671 89
imp 253 1672
imp 1673 89
imp 1674 89
imp 237 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
* 283 1
+ 1312 1690
= 117 1691
* 1 260
+ 5 1693
= 17 1694
imp 1695 89
imp 1692 1696
imp 1697 89
imp 1698 89
imp 1689 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1586 1707
all 1708
all 1709
all 1710
all 1711
all 1712
s 295
+ 1714 1
= 1715 1637
imp 1716 89
all 1717
imp 1718 89
+ 1642 295
= 132 1720
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
imp 1719 1725
imp 1726 89
+ 940 1
= 1728 1652
imp 1729 89
all 1730
imp 1731 89
+ 1657 267
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 1740 89
imp 1727 1741
imp 1742 89
imp 1743 89
imp 1634 1744
imp 1745 89
imp 1746 89
imp 253 1747
imp 1748 89
imp 1749 89
imp 237 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
= 117 5
= 17 1
imp 1766 89
imp 1765 1767
imp 1768 89
imp 1689 1769
imp 1764 1770
all 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
v n17
* 17 1779
v n16
* 1781 5
+ 1780 1782
s 1783
+ 1784 1
= 1785 302
imp 1786 89
all 1787
imp 1788 89
+ 307 1783
= 267 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1789 1795
imp 1796 89
* 5 1779
+ 17 1798
s 1799
+ 1800 1
= 1801 321
imp 1802 89
all 1803
imp 1804 89
+ 326 1799
= 283 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1813 89
imp 1797 1814
imp 1815 89
imp 292 1816
imp 276 1817
imp 1590 1818
all 1819
all 1820
all 1821
imp 1822 1744
imp 1823 89
imp 1824 89
imp 253 1825
imp 1826 89
imp 1827 89
imp 237 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
v n15
+ 1843 894
= 255 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 1818
all 1849
all 1850
all 1851
+ 894 293
s 1853
* 1854 117
s 1855
= 939 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 260
= 132 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
* 1854 5
s 1870
= 956 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 283
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
imp 1884 89
imp 1869 1885
imp 1886 89
imp 1887 89
imp 1852 1888
imp 1889 89
imp 1890 89
imp 253 1891
imp 1892 89
imp 1893 89
imp 237 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
* 260 117
* 1006 17
+ 1909 1910
= 5 1911
* 260 17
* 283 117
+ 1913 1914
= 1 1915
imp 1916 89
imp 1912 1917
imp 1918 89
imp 1908 1919
imp 1842 1920
all 1921
all 1922
all 1923
all 1924
all 1925
imp 995 1926
all 1927
all 1928
all 1929
all 1930
all 1931
* 283 5
+ 132 1933
+ 117 1690
= 1934 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
+ 117 1933
+ 17 1690
= 1943 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
= 1934 1944
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1951 1958
imp 1942 1959
all 1960
all 1961
all 1962
all 1963
+ 138 1933
+ 117 17
+ 1966 1690
= 1965 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1942 1974
all 1975
all 1976
all 1977
all 1978
+ 17 132
+ 1980 1933
+ 17 117
+ 1982 1690
= 1981 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1942 1990
all 1991
all 1992
all 1993
all 1994
* 260 5
+ 283 1996
* 260 1
+ 132 1998
= 1997 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
+ 117 1996
+ 17 1998
= 2007 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
+ 283 117
+ 2016 1996
+ 138 1998
= 2017 2018
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2015 2025
imp 2006 2026
all 2027
all 2028
all 2029
all 2030
all 2031
+ 151 1933
+ 500 1690
= 2033 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1942 2041
all 2042
all 2043
all 2044
all 2045
* 17 132
+ 2047 1933
* 17 117
+ 2049 1690
= 2048 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 1942 2057
all 2058
all 2059
all 2060
all 2061
* 132 1
= 2063 117
imp 2064 89
all 2065
imp 2066 89
* 132 5
+ 117 2068
+ 17 2063
= 2069 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 1951
imp 2067 2078
all 2079
all 2080
all 2081
all 2082
= 70 5
imp 2084 89
all 2085
imp 2086 89
+ 0 391
= 1359 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2087 2095
all 2096
all 2097
* 283 17
* 2099 5
+ 151 2100
* 2099 1
+ 500 2102
= 2101 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 1942 2110
all 2111
all 2112
all 2113
all 2114
* 1781 1593
= 255 2116
imp 2117 89
all 2118
imp 2119 89
v n18
* 17 2121
* 1779 5
+ 2122 2123
s 2124
+ 2125 1
= 2126 302
imp 2127 89
all 2128
imp 2129 89
+ 307 2124
= 267 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2130 2136
imp 2137 89
* 5 2121
+ 17 2139
s 2140
+ 2141 1
= 2142 321
imp 2143 89
all 2144
imp 2145 89
+ 326 2140
= 283 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 2138 2155
imp 2156 89
imp 292 2157
imp 276 2158
imp 2120 2159
all 2160
all 2161
all 2162
+ 1635 1
* 1593 889
s 2165
* 2166 117
s 2167
= 2164 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 293
= 132 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
* 2166 5
s 2182
= 1715 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 295
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
imp 2196 89
imp 2181 2197
imp 2198 89
imp 2199 89
imp 2163 2200
imp 2201 89
imp 2202 89
imp 253 2203
imp 2204 89
imp 2205 89
imp 237 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 174 889
imp 2221 89
all 2222
imp 2223 89
s 913
+ 2225 1
= 2226 1105
imp 2227 89
all 2228
imp 2229 89
+ 1110 913
= 132 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 477 2238
imp 2224 2239
all 2240
all 2241
* 1714 5
s 2243
= 956 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 283
= 17 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
imp 2257 89
imp 2242 2258
imp 2259 89
imp 2260 89
imp 1095 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
= 238 260
imp 2270 89
all 2271
imp 2272 89
+ 51 5
= 2274 283
imp 2273 2275
+ 260 1
= 2277 51
imp 2278 89
all 2279
imp 2280 89
= 5 0
imp 2281 2282
imp 2283 89
imp 2276 2284
imp 2285 89
imp 816 2239
all 2287
all 2288
imp 2289 1155
imp 2290 89
imp 2291 89
imp 1095 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
* 295 295
* 2301 5
+ 260 2302
* 2301 1
+ 132 2304
= 2303 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
* 2301 295
* 2313 5
+ 283 2314
* 267 17
* 2316 295
* 2313 1
+ 2317 2318
= 2315 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2312 2327
imp 2328 89
imp 2300 2329
imp 2286 2330
imp 2269 2331
imp 2220 2332
all 2333
all 2334
all 2335
all 2336
all 2337
all 2338
imp 995 2339
all 2340
all 2341
all 2342
all 2343
all 2344
= 8 0
imp 2346 89
all 2347
imp 2348 89
imp 2349 196
all 2350
= 391 18
imp 2352 89
all 2353
imp 2354 89
= 391 5
imp 2356 89
all 2357
imp 2358 89
imp 2355 2359
imp 395 2360
all 2361
all 2362
all 2363
imp 2355 395
imp 2359 2365
all 2366
all 2367
all 2368
imp 2095 2087
all 2370
all 2371
* 894 889
= 255 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 1630
all 2378
all 2379
all 2380
* 293 267
s 2382
* 2383 117
s 2384
= 939 2385
imp 2386 89
all 2387
imp 2388 89
* 1 2385
+ 2390 260
= 132 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
imp 2389 2396
imp 2397 89
* 2383 5
s 2399
= 956 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 283
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
imp 2413 89
imp 2398 2414
imp 2415 89
imp 2416 89
imp 2381 2417
imp 2418 89
imp 2419 89
imp 253 2420
imp 2421 89
imp 2422 89
imp 237 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
* 117 117
* 2438 1
= 2439 5
imp 2440 89
all 2441
imp 2442 89
imp 2437 2443
imp 1764 2444
all 2445
all 2446
all 2447
all 2448
all 2449
all 2450
all 2451
imp 2452 89
imp 2345 2453
imp 2454 89
imp 2455 89
imp 1213 2456
imp 2457 89
hyp
mp 1083 2459 2459
mp 1213 2459 2459
mp 2345 2459 2459
mp 2452 2462 2459
intro 2463
mp 2455 2461 2464
intro 2465
mp 2458 2460 2466
intro 2467
intro 2468
= 174 295
imp 2470 89
all 2471
imp 2472 89
s 316
+ 2474 1
= 2475 1105
imp 2476 89
all 2477
imp 2478 89
+ 1110 316
= 132 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2479 2485
imp 2486 89
imp 477 2487
imp 2473 2488
all 2489
all 2490
* 938 5
s 2492
= 255 2493
imp 2494 89
all 2495
imp 2496 89
* 1 2493
+ 2498 117
= 17 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
imp 2497 2504
imp 2505 89
imp 2506 89
imp 2491 2507
imp 2508 89
imp 2509 89
imp 1095 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
* 5 889
s 2521
+ 2522 1
= 2523 1105
imp 2524 89
all 2525
imp 2526 89
+ 1110 2521
= 132 2528
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2527 2533
imp 2534 89
imp 477 2535
imp 816 2536
all 2537
all 2538
imp 2539 1155
imp 2540 89
imp 2541 89
imp 1095 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
spec 1212 117 2459
spec 2553 17 2554
* 132 132
* 2556 1
= 2557 17
imp 2558 89
all 2559
imp 2560 89
= 238 283
imp 2562 89
all 2563
imp 2564 89
imp 2565 508
+ 283 1
= 2567 51
imp 2568 89
all 2569
imp 2570 89
imp 2571 196
imp 2572 89
imp 2566 2573
imp 2574 89
imp 2575 89
all 2576
= 25 260
imp 2578 89
all 2579
imp 2580 89
= 8 283
imp 2581 2582
= 2277 17
imp 2584 89
all 2585
imp 2586 89
imp 2587 196
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
spec 1378 117 2459
spec 2594 51 2595
* 283 283
* 2597 1
= 2598 117
imp 2599 89
all 2600
imp 2601 89
s 1231
+ 2603 1
= 2604 1105
imp 2605 89
all 2606
imp 2607 89
+ 1110 1231
= 132 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2608 2614
imp 2615 89
imp 477 2616
imp 816 2617
all 2618
all 2619
imp 2620 1155
imp 2621 89
imp 2622 89
imp 1095 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2300 89
all 2634
imp 2635 89
spec 1212 283 2459
spec 2636 1 2637
* 260 260
* 2639 1
= 2640 132
imp 2641 89
all 2642
imp 2643 89
* 267 267
* 2645 5
+ 283 2646
* 2645 1
+ 0 2648
= 2647 2649
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
+ 17 2302
+ 0 2304
= 2657 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
= 2648 5
imp 2666 89
all 2667
imp 2668 89
imp 2665 2669
spec 2371 2597 2459
spec 2670 117 2671
* 2316 267
+ 2673 2646
= 2674 2649
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
+ 2673 2648
= 2647 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
* 295 117
* 2690 295
+ 2691 2304
= 2303 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
+ 2691 2302
+ 17 2304
= 2700 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
= 2303 2701
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2708 2715
imp 2699 2716
* 293 293
* 2718 5
+ 267 2719
* 2718 1
+ 117 2721
= 2720 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
+ 117 2719
+ 17 2721
= 2730 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
= 2720 2731
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2738 2745
imp 2729 2746
all 2747
* 1690 283
* 889 889
* 2750 5
+ 132 2751
* 2750 1
+ 117 2753
= 2752 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
+ 117 2751
+ 17 2753
= 2762 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
= 2752 2763
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2770 2777
imp 2761 2778
all 2779
all 2780
spec 1963 2597 2459
spec 2781 117 2782
spec 2748 2749 2783
spec 2717 0 2784
* 2645 267
* 2786 5
+ 283 2787
* 2786 1
+ 2673 2789
= 2788 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
* 2639 260
= 2640 2798
imp 2799 89
all 2800
imp 2801 89
= 2648 2786
imp 2803 89
all 2804
imp 2805 89
+ 260 2314
+ 17 2318
= 2807 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2815 2715
imp 2806 2816
= 2304 2313
imp 2818 89
all 2819
imp 2820 89
* 2718 293
* 2822 5
+ 117 2823
* 2822 1
+ 17 2825
= 2824 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 2738
imp 2821 2834
all 2835
= 2721 117
imp 2837 89
all 2838
imp 2839 89
imp 2077 2770
imp 2840 2841
all 2842
all 2843
* 2597 283
spec 2082 2597 2459
spec 2844 2845 2846
spec 2836 117 2847
spec 2817 2749 2848
= 2845 2845
spec 2800 283 2459
refl 2845
law 2852
mp 2850 2851 2853
intro 2854
mp 2802 2849 2855
+ 260 2646
+ 132 2648
= 2857 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2797 89
imp 2865 2866
imp 2224 2617
all 2868
all 2869
imp 2870 2258
imp 2871 89
imp 2872 89
imp 1095 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
* 1843 1593
= 255 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 1818
all 2887
all 2888
all 2889
s 2373
* 2891 117
s 2892
= 2164 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 293
= 132 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
* 2891 5
s 2907
= 1715 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 295
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 89
imp 2906 2922
imp 2923 89
imp 2924 89
imp 2890 2925
imp 2926 89
imp 2927 89
imp 253 2928
imp 2929 89
imp 2930 89
imp 237 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
* 1781 1591
= 255 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 2159
all 2951
all 2952
all 2953
+ 996 1
* 1593 896
s 2956
* 2957 117
s 2958
= 2955 2959
imp 2960 89
all 2961
imp 2962 89
* 1 2959
+ 2964 889
= 132 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2963 2970
imp 2971 89
* 2957 5
s 2973
= 2164 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 293
= 17 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 2987 89
imp 2972 2988
imp 2989 89
imp 2990 89
imp 2954 2991
imp 2992 89
imp 2993 89
imp 253 2994
imp 2995 89
imp 2996 89
imp 237 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 174 896
imp 3012 89
all 3013
imp 3014 89
imp 3015 2239
all 3016
all 3017
= 939 1652
imp 3019 89
all 3020
imp 3021 89
+ 1657 260
= 17 3023
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
imp 3022 3028
imp 3029 89
imp 3030 89
imp 3018 3031
imp 3032 89
imp 3033 89
imp 1095 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
= 238 267
imp 3043 89
all 3044
imp 3045 89
+ 51 17
= 3047 260
imp 3046 3048
+ 267 1
= 3050 51
imp 3051 89
all 3052
imp 3053 89
= 17 0
imp 3054 3055
imp 3056 89
imp 3049 3057
imp 3058 89
imp 1407 2239
all 3060
all 3061
imp 3062 1442
imp 3063 89
imp 3064 89
imp 1095 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
+ 267 2302
+ 283 2304
= 3074 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
* 295 17
* 3083 295
+ 3084 2318
= 2807 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 3082 3093
imp 3094 89
imp 3073 3095
imp 3059 3096
imp 3042 3097
imp 3011 3098
* 1779 1843
= 255 3100
imp 3101 89
all 3102
imp 3103 89
v n19
* 17 3105
* 2121 5
+ 3106 3107
s 3108
+ 3109 1
= 3110 302
imp 3111 89
all 3112
imp 3113 89
+ 307 3108
= 267 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3114 3120
imp 3121 89
* 5 3105
+ 17 3123
s 3124
+ 3125 1
= 3126 321
imp 3127 89
all 3128
imp 3129 89
+ 326 3124
= 283 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3130 3136
imp 3137 89
imp 3138 89
imp 3122 3139
imp 3140 89
imp 292 3141
imp 276 3142
imp 3104 3143
all 3144
all 3145
all 3146
s 896
+ 3148 1
* 1591 894
s 3150
* 3151 117
s 3152
= 3149 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 896
= 132 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
* 3151 5
s 3167
= 2955 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 889
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 3181 89
imp 3166 3182
imp 3183 89
imp 3184 89
imp 3147 3185
imp 3186 89
imp 3187 89
imp 253 3188
imp 3189 89
imp 3190 89
imp 237 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
= 174 894
imp 3206 89
all 3207
imp 3208 89
* 5 1593
s 3210
+ 3211 1
= 3212 1105
imp 3213 89
all 3214
imp 3215 89
+ 1110 3210
= 132 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 477 3224
imp 3209 3225
all 3226
all 3227
* 996 5
s 3229
= 1728 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 267
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
imp 3243 89
imp 3228 3244
imp 3245 89
imp 3246 89
imp 1095 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
= 238 295
imp 3256 89
all 3257
imp 3258 89
= 2274 267
imp 3259 3260
+ 295 1
= 3262 51
imp 3263 89
all 3264
imp 3265 89
imp 3266 2282
imp 3267 89
imp 3261 3268
imp 3269 89
imp 816 3225
all 3271
all 3272
imp 3273 1155
imp 3274 89
imp 3275 89
imp 1095 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
+ 295 2719
+ 260 2721
= 3285 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
+ 267 2823
* 293 17
* 3295 293
+ 3296 2825
= 3294 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3293 3305
imp 3306 89
imp 3284 3307
imp 3270 3308
imp 3255 3309
imp 3205 3310
all 3311
* 2121 1781
= 255 3313
imp 3314 89
all 3315
imp 3316 89
v n20
* 17 3318
* 3105 5
+ 3319 3320
s 3321
+ 3322 1
= 3323 302
imp 3324 89
all 3325
imp 3326 89
+ 307 3321
= 267 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3327 3333
imp 3334 89
* 5 3318
+ 17 3336
s 3337
+ 3338 1
= 3339 321
imp 3340 89
all 3341
imp 3342 89
+ 326 3337
= 283 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
imp 3343 3349
imp 3350 89
imp 3351 89
imp 3335 3352
imp 3353 89
imp 292 3354
imp 276 3355
imp 3317 3356
all 3357
all 3358
all 3359
s 894
+ 3361 1
s 2882
* 3363 117
s 3364
= 3362 3365
imp 3366 89
all 3367
imp 3368 89
* 1 3365
+ 3370 894
= 132 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3369 3376
imp 3377 89
* 3363 5
s 3379
= 3149 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 896
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
imp 3393 89
imp 3378 3394
imp 3395 89
imp 3396 89
imp 3360 3397
imp 3398 89
imp 3399 89
imp 253 3400
imp 3401 89
imp 3402 89
imp 237 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 174 1593
imp 3418 89
all 3419
imp 3420 89
s 1610
+ 3422 1
= 3423 1105
imp 3424 89
all 3425
imp 3426 89
+ 1110 1610
= 132 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 477 3435
imp 3421 3436
all 3437
all 3438
* 3148 5
s 3440
= 956 3441
imp 3442 89
all 3443
imp 3444 89
* 1 3441
+ 3446 283
= 17 3447
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
imp 3445 3452
imp 3453 89
imp 3454 89
imp 3439 3455
imp 3456 89
imp 3457 89
imp 1095 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
= 238 293
imp 3467 89
all 3468
imp 3469 89
= 2274 295
imp 3470 3471
+ 293 1
= 3473 51
imp 3474 89
all 3475
imp 3476 89
imp 3477 2282
imp 3478 89
imp 3472 3479
imp 3480 89
imp 816 3436
all 3482
all 3483
imp 3484 1155
imp 3485 89
imp 3486 89
imp 1095 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
+ 293 2751
+ 132 2753
= 3496 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
* 2750 889
* 3505 5
+ 295 3506
* 889 17
* 3508 889
* 3505 1
+ 3509 3510
= 3507 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3504 3519
imp 3520 89
imp 3495 3521
imp 3481 3522
imp 3466 3523
imp 3417 3524
all 3525
all 3526
* 3105 1779
= 255 3528
imp 3529 89
all 3530
imp 3531 89
v n21
* 17 3533
* 3318 5
+ 3534 3535
s 3536
+ 3537 1
= 3538 302
imp 3539 89
all 3540
imp 3541 89
+ 307 3536
= 267 3543
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 3542 3548
imp 3549 89
* 5 3533
+ 17 3551
s 3552
+ 3553 1
= 3554 321
imp 3555 89
all 3556
imp 3557 89
+ 326 3552
= 283 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 3566 89
imp 3550 3567
imp 3568 89
imp 292 3569
imp 276 3570
imp 3532 3571
all 3572
all 3573
all 3574
s 1593
+ 3576 1
s 2946
* 3578 117
s 3579
= 3577 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 1593
= 132 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
* 3578 5
s 3594
= 1715 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 295
= 17 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
imp 3608 89
imp 3593 3609
imp 3610 89
imp 3611 89
imp 3575 3612
imp 3613 89
imp 3614 89
imp 253 3615
imp 3616 89
imp 3617 89
imp 237 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
= 174 1591
imp 3633 89
all 3634
imp 3635 89
* 5 1843
s 3637
+ 3638 1
= 3639 1105
imp 3640 89
all 3641
imp 3642 89
+ 1110 3637
= 132 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
imp 477 3651
imp 3636 3652
all 3653
all 3654
* 3361 5
s 3656
= 956 3657
imp 3658 89
all 3659
imp 3660 89
* 1 3657
+ 3662 283
= 17 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3661 3668
imp 3669 89
imp 3670 89
imp 3655 3671
imp 3672 89
imp 3673 89
imp 1095 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
= 238 889
imp 3683 89
all 3684
imp 3685 89
= 2274 293
imp 3686 3687
+ 889 1
= 3689 51
imp 3690 89
all 3691
imp 3692 89
imp 3693 2282
imp 3694 89
imp 3688 3695
imp 3696 89
imp 816 3652
all 3698
all 3699
imp 3700 1155
imp 3701 89
imp 3702 89
imp 1095 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
* 896 896
* 3712 5
+ 889 3713
* 3712 1
+ 132 3715
= 3714 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
* 3712 896
* 3724 5
+ 283 3725
* 896 17
* 3727 896
* 3724 1
+ 3728 3729
= 3726 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3723 3738
imp 3739 89
imp 3711 3740
imp 3697 3741
imp 3682 3742
imp 3632 3743
all 3744
all 3745
all 3746
* 3318 2121
= 255 3748
imp 3749 89
all 3750
imp 3751 89
v n22
* 17 3753
* 3533 5
+ 3754 3755
s 3756
+ 3757 1
= 3758 302
imp 3759 89
all 3760
imp 3761 89
+ 307 3756
= 267 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
* 5 3753
+ 17 3771
s 3772
+ 3773 1
= 3774 321
imp 3775 89
all 3776
imp 3777 89
+ 326 3772
= 283 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 3770 3787
imp 3788 89
imp 292 3789
imp 276 3790
imp 3752 3791
all 3792
all 3793
all 3794
s 3100
* 3796 117
s 3797
= 2164 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 293
= 132 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
* 3796 5
s 3812
= 1715 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 295
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
imp 3826 89
imp 3811 3827
imp 3828 89
imp 3829 89
imp 3795 3830
imp 3831 89
imp 3832 89
imp 253 3833
imp 3834 89
imp 3835 89
imp 237 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
= 174 1843
imp 3851 89
all 3852
imp 3853 89
* 5 1781
s 3855
+ 3856 1
= 3857 1105
imp 3858 89
all 3859
imp 3860 89
+ 1110 3855
= 132 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
imp 477 3869
imp 3854 3870
all 3871
all 3872
* 3576 5
s 3874
= 956 3875
imp 3876 89
all 3877
imp 3878 89
* 1 3875
+ 3880 283
= 17 3881
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
imp 3879 3886
imp 3887 89
imp 3888 89
imp 3873 3889
imp 3890 89
imp 3891 89
imp 1095 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
= 238 896
imp 3901 89
all 3902
imp 3903 89
= 2274 889
imp 3904 3905
+ 896 1
= 3907 51
imp 3908 89
all 3909
imp 3910 89
imp 3911 2282
imp 3912 89
imp 3906 3913
imp 3914 89
imp 816 3870
all 3916
all 3917
imp 3918 1155
imp 3919 89
imp 3920 89
imp 1095 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
* 894 894
* 3930 5
+ 260 3931
* 3930 1
+ 132 3933
= 3932 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
* 3930 894
* 3942 5
+ 283 3943
* 894 17
* 3945 894
* 3942 1
+ 3946 3947
= 3944 3948
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3941 3956
imp 3957 89
imp 3929 3958
imp 3915 3959
imp 3900 3960
imp 3850 3961
all 3962
all 3963
all 3964
all 3965
* 3533 1593
= 255 3967
imp 3968 89
all 3969
imp 3970 89
v n23
* 17 3972
* 3753 5
+ 3973 3974
s 3975
+ 3976 1
= 3977 302
imp 3978 89
all 3979
imp 3980 89
+ 307 3975
= 267 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3981 3987
imp 3988 89
* 5 3972
+ 17 3990
s 3991
+ 3992 1
= 3993 321
imp 3994 89
all 3995
imp 3996 89
+ 326 3991
= 283 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3997 4003
imp 4004 89
imp 4005 89
imp 3989 4006
imp 4007 89
imp 292 4008
imp 276 4009
imp 3971 4010
all 4011
all 4012
all 4013
* 2121 889
s 4015
* 4016 117
s 4017
= 2164 4018
imp 4019 89
all 4020
imp 4021 89
* 1 4018
+ 4023 293
= 132 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4022 4029
imp 4030 89
* 4016 5
s 4032
= 1715 4033
imp 4034 89
all 4035
imp 4036 89
* 1 4033
+ 4038 295
= 17 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
imp 4046 89
imp 4031 4047
imp 4048 89
imp 4049 89
imp 4014 4050
imp 4051 89
imp 4052 89
imp 253 4053
imp 4054 89
imp 4055 89
imp 237 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
s 1798
+ 4071 1
= 4072 1105
imp 4073 89
all 4074
imp 4075 89
+ 1110 1798
= 132 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4076 4082
imp 4083 89
imp 477 4084
imp 2224 4085
all 4086
all 4087
imp 4088 2258
imp 4089 89
imp 4090 89
imp 1095 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 816 4085
all 4100
all 4101
imp 4102 1155
imp 4103 89
imp 4104 89
imp 1095 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
* 1593 1593
* 4114 5
+ 260 4115
* 4114 1
+ 132 4117
= 4116 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
* 4114 1593
* 4126 5
+ 283 4127
* 2316 1593
* 4126 1
+ 4129 4130
= 4128 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4125 4139
imp 4140 89
imp 4113 4141
imp 2286 4142
imp 4099 4143
imp 4070 4144
all 4145
all 4146
all 4147
all 4148
all 4149
= 255 1843
imp 4151 89
all 4152
imp 4153 89
imp 4154 1818
all 4155
all 4156
all 4157
* 3361 117
s 4159
= 3149 4160
imp 4161 89
all 4162
imp 4163 89
* 1 4160
+ 4165 896
= 132 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4164 4171
imp 4172 89
= 2955 3657
imp 4174 89
all 4175
imp 4176 89
+ 3662 889
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 4185 89
imp 4173 4186
imp 4187 89
imp 4188 89
imp 4158 4189
imp 4190 89
imp 4191 89
imp 253 4192
imp 4193 89
imp 4194 89
imp 237 4195
imp 4196 89
imp 4197 89
all 4198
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
= 255 1781
imp 4210 89
all 4211
imp 4212 89
imp 4213 2159
all 4214
all 4215
all 4216
* 3576 117
s 4218
= 3362 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 894
= 132 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 3889
imp 4233 89
imp 4234 89
imp 4217 4235
imp 4236 89
imp 4237 89
imp 253 4238
imp 4239 89
imp 4240 89
imp 237 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
* 3753 1593
= 255 4256
imp 4257 89
all 4258
imp 4259 89
v n24
* 17 4261
* 3972 5
+ 4262 4263
s 4264
+ 4265 1
= 4266 302
imp 4267 89
all 4268
imp 4269 89
+ 307 4264
= 267 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4270 4276
imp 4277 89
* 5 4261
+ 17 4279
s 4280
+ 4281 1
= 4282 321
imp 4283 89
all 4284
imp 4285 89
+ 326 4280
= 283 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
imp 4286 4292
imp 4293 89
imp 4294 89
imp 4278 4295
imp 4296 89
imp 292 4297
imp 276 4298
imp 4260 4299
all 4300
all 4301
all 4302
* 3105 889
s 4304
* 4305 117
s 4306
= 2164 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 293
= 132 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
* 4305 5
s 4321
= 1715 4322
imp 4323 89
all 4324
imp 4325 89
* 1 4322
+ 4327 295
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4326 4333
imp 4334 89
imp 4335 89
imp 4320 4336
imp 4337 89
imp 4338 89
imp 4303 4339
imp 4340 89
imp 4341 89
imp 253 4342
imp 4343 89
imp 4344 89
imp 237 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
s 2139
+ 4360 1
= 4361 1105
imp 4362 89
all 4363
imp 4364 89
+ 1110 2139
= 132 4366
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
imp 4365 4371
imp 4372 89
imp 477 4373
imp 2224 4374
all 4375
all 4376
imp 4377 2258
imp 4378 89
imp 4379 89
imp 1095 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 816 4374
all 4389
all 4390
imp 4391 1155
imp 4392 89
imp 4393 89
imp 1095 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 2329
imp 2286 4403
imp 4388 4404
imp 4359 4405
all 4406
all 4407
all 4408
all 4409
all 4410
all 4411
imp 4255 4412
= 255 1779
imp 4414 89
all 4415
imp 4416 89
imp 4417 3143
all 4418
all 4419
all 4420
s 1591
* 4422 117
s 4423
= 939 4424
imp 4425 89
all 4426
imp 4427 89
* 1 4424
+ 4429 260
= 132 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4428 4435
imp 4436 89
* 4422 5
s 4438
= 956 4439
imp 4440 89
all 4441
imp 4442 89
* 1 4439
+ 4444 283
= 17 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
imp 4452 89
imp 4437 4453
imp 4454 89
imp 4455 89
imp 4421 4456
imp 4457 89
imp 4458 89
imp 253 4459
imp 4460 89
imp 4461 89
imp 237 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
* 3972 1593
= 255 4477
imp 4478 89
all 4479
imp 4480 89
v n25
* 17 4482
* 4261 5
+ 4483 4484
s 4485
+ 4486 1
= 4487 302
imp 4488 89
all 4489
imp 4490 89
+ 307 4485
= 267 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4491 4497
imp 4498 89
* 5 4482
+ 17 4500
s 4501
+ 4502 1
= 4503 321
imp 4504 89
all 4505
imp 4506 89
+ 326 4501
= 283 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4507 4513
imp 4514 89
imp 4515 89
imp 4499 4516
imp 4517 89
imp 292 4518
imp 276 4519
imp 4481 4520
all 4521
all 4522
all 4523
* 3318 889
s 4525
* 4526 117
s 4527
= 2164 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 293
= 132 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
* 4526 5
s 4542
= 1715 4543
imp 4544 89
all 4545
imp 4546 89
* 1 4543
+ 4548 295
= 17 4549
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
imp 4547 4554
imp 4555 89
imp 4556 89
imp 4541 4557
imp 4558 89
imp 4559 89
imp 4524 4560
imp 4561 89
imp 4562 89
imp 253 4563
imp 4564 89
imp 4565 89
imp 237 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 2332
all 4581
all 4582
all 4583
all 4584
all 4585
all 4586
imp 4476 4587
all 4588
imp 893 3356
all 4590
all 4591
all 4592
imp 4593 975
imp 4594 89
imp 4595 89
imp 253 4596
imp 4597 89
imp 4598 89
imp 237 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
v n26
* 17 4614
* 4482 5
+ 4615 4616
s 4617
+ 4618 1
= 4619 302
imp 4620 89
all 4621
imp 4622 89
+ 307 4617
= 267 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4623 4629
imp 4630 89
* 5 4614
+ 17 4632
s 4633
+ 4634 1
= 4635 321
imp 4636 89
all 4637
imp 4638 89
+ 326 4633
= 283 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4639 4645
imp 4646 89
imp 4647 89
imp 4631 4648
imp 4649 89
imp 292 4650
imp 276 4651
imp 2120 4652
all 4653
all 4654
all 4655
imp 4656 2200
imp 4657 89
imp 4658 89
imp 253 4659
imp 4660 89
imp 4661 89
imp 237 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 2332
all 4677
all 4678
all 4679
all 4680
all 4681
all 4682
imp 4613 4683
all 4684
all 4685
+ 3534 897
s 4687
+ 4688 1
= 4689 302
imp 4690 89
all 4691
imp 4692 89
+ 307 4687
= 267 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
imp 4701 3567
imp 4702 89
imp 292 4703
imp 276 4704
imp 893 4705
all 4706
all 4707
all 4708
imp 4709 975
imp 4710 89
imp 4711 89
imp 253 4712
imp 4713 89
imp 4714 89
imp 237 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
v n27
* 17 4730
+ 4731 2123
s 4732
+ 4733 1
= 4734 302
imp 4735 89
all 4736
imp 4737 89
+ 307 4732
= 267 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4738 4744
imp 4745 89
* 5 4730
+ 17 4747
s 4748
+ 4749 1
= 4750 321
imp 4751 89
all 4752
imp 4753 89
+ 326 4748
= 283 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4754 4760
imp 4761 89
imp 4762 89
imp 4746 4763
imp 4764 89
imp 292 4765
imp 276 4766
imp 2120 4767
all 4768
all 4769
all 4770
imp 4771 2200
imp 4772 89
imp 4773 89
imp 253 4774
imp 4775 89
imp 4776 89
imp 237 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 2332
all 4792
all 4793
all 4794
all 4795
all 4796
all 4797
imp 4729 4798
all 4799
all 4800
all 4801
spec 2344 293 2459
spec 4802 295 4803
spec 4686 267 4804
spec 4589 260 4805
spec 4413 283 4806
mp 4209 4807 2459
spec 4150 283 4808
spec 3966 132 4809
spec 3747 117 4810
spec 3527 17 4811
spec 3312 5 4812
spec 3099 1 4813
mp 2945 4814 2459
mp 2881 4815 2459
mp 2286 4816 2459
mp 2631 4817 2459
mp 2797 2459 2459
intro 4819
intro 4820
mp 2867 4818 4821
intro 4822
dne 4823
mp 2797 2856 4824
mp 2689 2785 4825
* 1996 260
= 2640 4827
imp 4828 89
all 4829
imp 4830 89
imp 2669 2665
spec 2097 2597 2459
spec 4832 2749 4833
= 2598 2749
spec 4829 1 2459
* 2639 5
= 4837 1
* 1 2597
= 1 4827
= 4827 1
* 1 283
* 4842 283
* 1312 1
* 5 1998
= 4844 4845
spec 86 1 2459
spec 85 283 4847
spec 4846 283 4848
= 4827 1693
= 1998 1693
spec 66 283 2459
spec 4851 1 4852
refl 2749
law 4854
subst 4850 1690 4842 4853 4855
subst 4841 4843 4839 4849 4856
subst 4840 2749 4839 4857 4855
* 283 4842
* 260 1312
= 4860 1
* 1996 1
* 260 59
= 4862 4863
* 267 5
* 4865 1
* 267 59
= 4866 4867
all 4868
spec 86 283 2459
spec 4869 1 4870
spec 4864 283 4871
subst 4840 2749 4859 4872 4855
subst 4861 2749 4843 4856 4873
subst 4861 4843 4839 4849 4874
* 283 1690
* 260 1996
= 4877 1998
refl 4876
law 4879
subst 4878 1690 4842 4853 4880
* 260 1998
= 2640 4882
spec 4869 283 4870
spec 4883 1 4884
subst 4838 4876 4859 4881 4885
subst 4838 4859 4839 4875 4886
subst 4838 4839 2749 4858 4887
mp 4835 4836 4888
intro 4889
mp 4831 4834 4890
mp 2681 4826 4891
mp 2656 2672 4892
mp 2644 2459 4893
intro 4894
gen 4895
mp 2633 2638 4896
intro 4897
dne 4898
mp 2602 2459 4899
intro 4900
gen 4901
mp 2577 2596 4902
intro 4903
dne 4904
mp 2561 2459 4905
intro 4906
gen 4907
mp 2520 2555 4908
intro 4909
dne 4910
intro 4911
intro 4912
gen 4913
gen 4914
gen 4915
gen 4916
gen 4917
gen 4918
gen 4919
mp 2452 2469 4920
intro 4921
+ 117 151
= 2063 4923
imp 4924 89
all 4925
imp 4926 89
= 2063 151
imp 4928 89
all 4929
imp 4930 89
= 1690 5
imp 4932 89
all 4933
imp 4934 89
+ 132 5
= 1690 4936
imp 4937 89
all 4938
imp 4939 89
= 1690 132
imp 4941 89
all 4942
imp 4943 89
imp 4940 4944
imp 4935 4945
= 1998 5
imp 4947 89
all 4948
imp 4949 89
= 1998 18
imp 4951 89
all 4952
imp 4953 89
= 1998 17
imp 4955 89
all 4956
imp 4957 89
imp 4954 4958
imp 4950 4959
all 4960
spec 2368 117 2459
spec 4961 17 4962
spec 4946 153 4963
= 153 153
spec 4929 5 2459
refl 153
law 4967
mp 4965 4966 4968
intro 4969
mp 4931 4964 4970
= 391 1359
spec 4925 1 2459
= 2068 1
= 1 4923
refl 1359
law 4976
subst 4975 1359 2088 2459 4977
+ 0 2068
= 1 4979
= 4979 1
+ 0 1454
spec 3 1454 2459
= 4979 2
* 1 132
= 2063 4985
spec 66 117 2459
spec 4986 1 4987
refl 2088
law 4989
subst 4984 391 1454 4988 4990
subst 4981 4982 1454 4983 4991
subst 4980 2088 1454 4992 4990
subst 4974 1454 2088 4993 4988
subst 4974 2088 1359 4978 4994
mp 4972 4973 4995
intro 4996
mp 4927 4971 4997
mp 2067 2459 4998
intro 4999
gen 5000
mp 2091 2459 5001
intro 5002
dne 5003
mp 395 2459 5004
intro 5005
gen 5006
mp 2094 2459 5007
intro 5008
dne 5009
intro 5010
gen 5011
gen 5012
mp 2372 4922 5013
intro 5014
+ 5 17
= 391 5016
imp 5017 89
all 5018
imp 5019 89
= 2063 17
imp 5021 89
all 5022
imp 5023 89
= 2063 18
imp 5025 89
all 5026
imp 5027 89
= 2063 5
imp 5029 89
all 5030
imp 5031 89
imp 5028 5032
imp 5024 5033
= 1690 17
imp 5035 89
all 5036
imp 5037 89
= 1690 18
imp 5039 89
all 5040
imp 5041 89
imp 5042 4935
imp 5038 5043
all 5044
spec 2363 17 2459
spec 5045 1 5046
spec 5034 5 5047
mp 2359 5048 2459
= 25 42
spec 15 5 2459
spec 5050 1 5051
subst 5032 8 13 5052 2459
mp 5020 5049 5053
intro 5054
intro 5055
gen 5056
gen 5057
gen 5058
mp 2369 5015 5059
intro 5060
= 2063 1966
imp 5062 89
all 5063
= 1690 117
imp 5065 89
all 5066
imp 5067 89
+ 132 117
+ 5069 1
= 5070 132
imp 5071 89
all 5072
imp 5073 89
= 1 117
refl 17
law 5076
subst 5075 17 0 2459 5077
spec 92 132 2459
subst 4950 0 17 5078 5079
intro 5080
= 118 0
imp 5082 89
all 5083
imp 5084 89
spec 2350 17 2459
+ 117 132
+ 5087 1
+ 0 132
= 5088 5089
imp 5090 89
all 5091
imp 5092 89
+ 4936 1
+ 0 5
= 5094 5095
imp 5096 89
all 5097
imp 5098 89
= 133 0
imp 5100 89
all 5101
imp 5102 89
imp 5099 5103
+ 623 1
= 5105 18
imp 5106 89
all 5107
imp 5108 89
= 2567 17
imp 5110 89
all 5111
imp 5112 89
imp 5109 5113
all 5114
spec 171 17 2459
spec 5115 0 5116
spec 5104 117 5117
= 5070 5089
imp 5119 89
all 5120
imp 5121 89
= 5088 5069
imp 5123 89
all 5124
imp 5125 89
+ 132 283
+ 5127 1
+ 283 132
= 5128 5129
imp 5130 89
all 5131
imp 5132 89
+ 5129 1
= 5134 5
imp 5135 89
all 5136
imp 5137 89
= 5128 5
imp 5139 89
all 5140
imp 5141 89
imp 5138 5142
imp 5133 5143
+ 0 117
+ 283 260
+ 5146 1
= 5147 17
imp 5148 89
all 5149
imp 5150 89
= 5147 5
imp 5152 89
all 5153
imp 5154 89
imp 113 5155
imp 5151 5156
all 5157
spec 130 1982 2459
spec 5158 1966 5159
spec 5144 5145 5160
= 1982 1966
= 5087 1
imp 5163 5142
spec 115 1982 2459
spec 5164 1966 5165
= 1 5069
+ 1 132
= 133 5168
spec 15 117 2459
spec 5169 17 5170
refl 1966
law 5172
subst 5167 1966 1982 5171 5173
mp 5162 5166 5174
mp 5126 5161 5175
= 133 5089
imp 5177 89
all 5178
imp 5179 89
= 5134 283
imp 5181 89
all 5182
imp 5183 89
= 2567 5
imp 5185 89
all 5186
imp 5187 89
imp 5188 5138
imp 5184 5189
+ 260 283
+ 5191 1
= 5192 17
imp 5193 89
all 5194
imp 5195 89
= 5192 5
imp 5197 89
all 5198
imp 5199 89
imp 113 5200
imp 5196 5201
all 5202
spec 130 1966 2459
spec 5203 117 5204
spec 5190 5145 5205
mp 5074 5206 2459
= 117 5145
= 132 1
imp 5209 5188
spec 115 117 2459
spec 5210 5145 5211
= 1 5089
spec 3 117 2459
refl 5145
law 5215
subst 5213 5145 117 5214 5216
mp 5208 5212 5217
mp 5180 5207 5218
mp 5122 5176 5219
mp 5093 5118 5220
mp 5085 5086 5221
mp 3055 5081 5222
intro 5223
+ 1933 1
= 5225 132
imp 5226 89
all 5227
imp 5228 89
= 5070 1933
imp 5230 89
all 5231
imp 5232 89
= 5134 1913
imp 5234 89
all 5235
imp 5236 89
+ 1913 1
= 5238 5
imp 5239 89
all 5240
imp 5241 89
imp 5242 5138
imp 5237 5243
spec 5203 2063 5204
spec 5244 117 5245
= 1966 2063
= 5069 1
imp 5248 5138
spec 115 1966 2459
spec 5249 2063 5250
= 1 1933
refl 2063
law 5253
subst 5252 2063 1966 2459 5254
mp 5247 5251 5255
mp 5233 5246 5256
+ 2099 1
= 5258 132
imp 5259 89
all 5260
imp 5261 89
= 5225 2099
imp 5263 89
all 5264
imp 5265 89
= 5238 1909
imp 5267 89
all 5268
imp 5269 89
+ 1909 1
= 5271 5
imp 5272 89
all 5273
imp 5274 89
imp 5275 5242
imp 5270 5276
* 267 117
+ 5278 1
= 5279 17
imp 5280 89
all 5281
imp 5282 89
= 5279 5
imp 5284 89
all 5285
imp 5286 89
imp 113 5287
imp 5283 5288
all 5289
spec 130 2063 2459
spec 5290 2068 5291
spec 5277 117 5292
= 2567 283
imp 5294 89
all 5295
imp 5296 89
= 2277 260
imp 5298 89
all 5299
imp 5300 89
= 5238 1996
imp 5302 89
all 5303
imp 5304 89
imp 113 5305
imp 5301 5306
= 3050 267
imp 5308 89
all 5309
imp 5310 89
+ 2316 1
= 5312 4865
imp 5313 89
all 5314
imp 5315 89
imp 113 5316
imp 5311 5317
all 5318
= 3262 117
imp 5320 89
all 5321
imp 5322 89
+ 3083 1
= 5324 153
imp 5325 89
all 5326
imp 5327 89
imp 113 5328
imp 5323 5329
all 5330
all 5331
spec 162 132 2459
spec 5332 132 5333
spec 5319 1 5334
spec 5307 5 5335
spec 97 132 2459
mp 5297 5336 5337
imp 425 417
spec 211 5 2459
spec 5339 1 5340
mp 205 5341 2459
mp 209 5338 5342
mp 5266 5293 5343
= 2068 117
= 2099 1
imp 5346 5275
spec 115 2068 2459
spec 5347 117 5348
mp 5345 5349 2459
mp 5262 5344 5350
mp 5229 5257 5351
mp 5074 5224 5352
mp 5068 2459 5353
intro 5354
= 1998 132
imp 5356 89
all 5357
imp 5358 89
spec 5357 1 2459
+ 132 1690
= 5361 5069
+ 1 1996
= 5363 5168
= 1996 132
imp 5364 5365
+ 1 2316
= 5367 13
= 2316 5
imp 5368 5369
all 5370
spec 46 1690 2459
spec 5371 117 5372
spec 5366 132 5373
= 1997 1
+ 2099 1690
+ 1909 1996
= 5377 1
* 283 25
* 260 140
= 5380 1
= 5380 1998
refl 5379
law 5383
subst 5382 25 5 2459 5384
subst 5381 1933 5069 2459 5385
= 1 5380
* 260 118
+ 1909 1998
= 5388 5389
* 267 8
* 267 1
+ 4865 5392
= 5391 5393
all 5394
spec 74 283 2459
spec 5395 17 5396
spec 5390 1 5397
subst 5387 5379 5376 5398 5384
subst 5378 5379 5069 5386 5399
= 1997 5363
= 1 1909
refl 2099
law 5403
subst 5402 2099 132 2459 5404
refl 5361
law 5406
subst 5401 132 2099 5405 5407
subst 5375 5376 5069 5400 5408
mp 5362 5374 5409
mp 5065 5360 5410
intro 5411
mp 5359 2459 5412
intro 5413
gen 5414
mp 112 2459 5415
intro 5416
dne 5417
mp 5068 2459 5418
intro 5419
mp 205 5355 5420
intro 5421
dne 5422
mp 5068 2459 5423
intro 5424
gen 5425
mp 5064 2459 5426
intro 5427
dne 5428
mp 5024 2459 5429
intro 5430
gen 5431
mp 394 2459 5432
intro 5433
dne 5434
intro 5435
intro 5436
gen 5437
gen 5438
gen 5439
mp 2364 5061 5440
intro 5441
spec 219 1 2459
spec 218 0 5443
mp 2349 5444 2459
spec 102 1 2459
mp 102 5445 5446
intro 5447
gen 5448
mp 2351 5442 5449
intro 5450
* 1781 3576
= 255 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 2159
all 5457
all 5458
all 5459
* 1593 996
s 5461
* 5462 117
s 5463
= 2164 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 293
= 132 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
* 5462 5
s 5478
= 1715 5479
imp 5480 89
all 5481
imp 5482 89
* 1 5479
+ 5484 295
= 17 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5483 5490
imp 5491 89
imp 5492 89
imp 5477 5493
imp 5494 89
imp 5495 89
imp 5460 5496
imp 5497 89
imp 5498 89
imp 253 5499
imp 5500 89
imp 5501 89
imp 237 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
= 174 996
imp 5517 89
all 5518
imp 5519 89
imp 5520 2239
all 5521
all 5522
s 1714
* 5524 5
s 5525
= 956 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 283
= 17 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
imp 5539 89
imp 5523 5540
imp 5541 89
imp 5542 89
imp 1095 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
= 238 938
imp 5552 89
all 5553
imp 5554 89
= 2274 709
imp 5555 5556
= 939 51
imp 5558 89
all 5559
imp 5560 89
imp 5561 2282
imp 5562 89
imp 5557 5563
imp 5564 89
* 940 17
* 5566 295
+ 5567 2318
= 2315 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 2312 5576
imp 5577 89
imp 2300 5578
imp 5565 5579
imp 5551 5580
imp 5516 5581
all 5582
all 5583
all 5584
all 5585
all 5586
imp 2338 5587
all 5588
* 1843 0
= 255 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 1818
all 5595
all 5596
all 5597
* 894 0
s 5599
* 5600 117
s 5601
= 2164 5602
imp 5603 89
all 5604
imp 5605 89
* 1 5602
+ 5607 293
= 132 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5606 5613
imp 5614 89
* 5600 5
s 5616
= 1715 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 295
= 17 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
imp 5630 89
imp 5615 5631
imp 5632 89
imp 5633 89
imp 5598 5634
imp 5635 89
imp 5636 89
imp 253 5637
imp 5638 89
imp 5639 89
imp 237 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 1099 2617
all 5655
all 5656
imp 5657 1280
imp 5658 89
imp 5659 89
imp 1095 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
= 238 0
imp 5669 89
all 5670
imp 5671 89
= 2274 0
imp 5672 5673
= 2 51
imp 5675 89
all 5676
imp 5677 89
imp 5678 2282
imp 5679 89
imp 5674 5680
imp 5681 89
* 0 17
* 5683 267
+ 5684 2789
= 2788 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 2865 5693
imp 5694 89
imp 2631 5695
imp 5682 5696
imp 5668 5697
imp 5654 5698
all 5699
all 5700
all 5701
all 5702
all 5703
ind 2338
= 3074 2701
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
= 283 1
imp 1099 2239
all 5714
all 5715
imp 5716 1343
imp 5717 89
imp 5718 89
imp 1095 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
imp 5727 1355
spec 1357 260 2459
spec 5728 17 5729
mp 5668 5730 2459
subst 5075 17 51 5731 5077
= 132 51
= 117 0
imp 5734 89
imp 5733 5735
imp 259 1818
all 5737
all 5738
all 5739
= 2164 224
imp 5741 89
all 5742
imp 5743 89
+ 229 293
= 132 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
= 1715 240
imp 5753 89
all 5754
imp 5755 89
+ 245 295
= 17 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 5764 89
imp 5752 5765
imp 5766 89
imp 5767 89
imp 5740 5768
imp 5769 89
imp 5770 89
imp 253 5771
imp 5772 89
imp 5773 89
imp 237 5774
imp 5775 89
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
imp 259 2159
all 5789
all 5790
all 5791
= 2955 224
imp 5793 89
all 5794
imp 5795 89
+ 229 889
= 132 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 1280
imp 5805 89
imp 5806 89
imp 5792 5807
imp 5808 89
imp 5809 89
imp 253 5810
imp 5811 89
imp 5812 89
imp 237 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
= 283 51
imp 5828 197
imp 5829 89
imp 5827 5830
imp 259 3143
all 5832
all 5833
all 5834
imp 5835 1283
imp 5836 89
imp 5837 89
imp 253 5838
imp 5839 89
imp 5840 89
imp 237 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 1306
all 5856
+ 3319 1215
s 5858
+ 5859 1
= 5860 302
imp 5861 89
all 5862
imp 5863 89
+ 307 5858
= 267 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5864 5870
imp 5871 89
imp 5872 3352
imp 5873 89
imp 292 5874
imp 276 5875
imp 259 5876
all 5877
all 5878
all 5879
imp 5880 1283
imp 5881 89
imp 5882 89
imp 253 5883
imp 5884 89
imp 5885 89
imp 237 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 1306
all 5901
all 5902
spec 1310 293 2459
spec 5903 295 5904
spec 5857 132 5905
spec 5831 117 5906
= 255 295
imp 5908 89
all 5909
imp 5910 89
imp 5911 2159
all 5912
all 5913
all 5914
* 709 117
s 5916
= 2955 5917
imp 5918 89
all 5919
imp 5920 89
* 1 5917
+ 5922 889
= 132 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5921 5928
imp 5929 89
= 2164 1428
imp 5931 89
all 5932
imp 5933 89
+ 1433 293
= 17 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
imp 5934 5940
imp 5941 89
imp 5942 89
imp 5930 5943
imp 5944 89
imp 5945 89
imp 5915 5946
imp 5947 89
imp 5948 89
imp 253 5949
imp 5950 89
imp 5951 89
imp 237 5952
imp 5953 89
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
* 267 0
mul0 267
law 5968
subst 5966 5967 0 5969 2459
mp 5788 5907 5970
mp 5733 2459 2459
intro 5972
intro 5973
mp 5736 5971 5974
intro 5975
dne 5976
subst 5713 51 17 5732 5977
= 2657 2701
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
spec 1368 2597 2459
spec 5985 132 5986
subst 5712 132 17 5978 5987
mp 2865 2459 5988
* 48 283
* 0 5
* 5991 260
= 1 5992
= 5992 1
* 0 283
spec 49 283 2459
= 5992 1693
spec 49 1 2459
refl 5990
law 5999
subst 5997 48 0 5998 6000
subst 5994 5995 0 5996 6001
subst 5993 5990 0 6002 6000
mp 5734 2459 2459
intro 6004
intro 6005
mp 5736 5971 6006
intro 6007
dne 6008
subst 5209 0 5990 6003 6009
+ 17 2314
= 6011 2808
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
spec 1368 2845 2459
spec 6018 117 6019
subst 2815 117 5990 6010 6020
mp 5692 5989 6021
intro 6022
intro 6023
intro 6024
intro 6025
intro 6026
gen 6027
gen 6028
gen 6029
gen 6030
gen 6031
mp 5704 5705 6032
* 2121 1843
= 255 6034
imp 6035 89
all 6036
imp 6037 89
imp 6038 3356
all 6039
all 6040
all 6041
* 1843 894
s 6043
* 6044 117
s 6045
= 939 6046
imp 6047 89
all 6048
imp 6049 89
* 1 6046
+ 6051 260
= 132 6052
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
imp 6050 6057
imp 6058 89
* 6044 5
s 6060
= 956 6061
imp 6062 89
all 6063
imp 6064 89
* 1 6061
+ 6066 283
= 17 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
imp 6074 89
imp 6059 6075
imp 6076 89
imp 6077 89
imp 6042 6078
imp 6079 89
imp 6080 89
imp 253 6081
imp 6082 89
imp 6083 89
imp 237 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 893 3571
all 6104
all 6105
all 6106
imp 6107 975
imp 6108 89
imp 6109 89
imp 253 6110
imp 6111 89
imp 6112 89
imp 237 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
+ 3754 897
s 6134
+ 6135 1
= 6136 302
imp 6137 89
all 6138
imp 6139 89
+ 307 6134
= 267 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6140 6146
imp 6147 89
imp 6148 3787
imp 6149 89
imp 292 6150
imp 276 6151
imp 893 6152
all 6153
all 6154
all 6155
imp 6156 975
imp 6157 89
imp 6158 89
imp 253 6159
imp 6160 89
imp 6161 89
imp 237 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
all 6180
imp 6181 89
all 6182
spec 1082 889 2459
spec 6183 293 6184
spec 6133 1006 6185
+ 283 2721
= 2720 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
+ 260 2823
* 1714 117
* 6196 293
+ 6197 2825
= 6195 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6194 6206
imp 6207 89
+ 295 2751
+ 260 2753
= 6209 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
+ 267 3506
* 1635 132
* 6219 889
+ 6220 3510
= 6218 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6217 6229
imp 6230 89
imp 3421 3652
all 6232
all 6233
= 255 3441
imp 6235 89
all 6236
imp 6237 89
+ 3446 117
= 17 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
imp 6246 89
imp 6234 6247
imp 6248 89
imp 6249 89
imp 1095 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 3929 89
all 6261
imp 6262 89
spec 1212 293 2459
spec 6263 267 6264
+ 293 3713
+ 267 3715
= 6266 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
+ 295 3725
* 996 283
* 6276 896
+ 6277 3729
= 6275 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6274 6286
imp 6287 89
imp 3686 3467
imp 3693 196
imp 6290 89
imp 6289 6291
imp 6292 89
imp 6293 89
all 6294
= 25 896
imp 6296 89
all 6297
imp 6298 89
= 8 889
imp 6299 6300
= 3907 17
imp 6302 89
all 6303
imp 6304 89
imp 6305 196
imp 6306 89
imp 6301 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
spec 1378 295 2459
spec 6312 51 6313
+ 889 3931
+ 295 3933
= 6315 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
+ 293 3943
* 3148 260
* 6325 894
+ 6326 3947
= 6324 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6323 6335
imp 6336 89
imp 4113 89
all 6338
imp 4402 89
all 6340
imp 6341 89
spec 1212 896 2459
spec 6342 1 6343
+ 896 4115
+ 293 4117
= 6345 6346
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
+ 889 4127
* 3361 267
* 6355 1593
+ 6356 4130
= 6354 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6353 6365
imp 6366 89
* 1591 1591
* 6368 5
+ 894 6369
* 6368 1
+ 17 6371
= 6370 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
* 1591 0
+ 895 6380
* 117 1593
+ 6382 5590
= 6383 1
= 1 295
s 1843
= 174 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 4085
all 6391
all 6392
s 3576
* 6394 5
s 6395
= 2955 6396
imp 6397 89
all 6398
imp 6399 89
* 1 6396
+ 6401 889
= 17 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
imp 6409 89
imp 6393 6410
imp 6411 89
imp 6412 89
imp 1095 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 3854 4085
all 6422
all 6423
imp 6424 3889
imp 6425 89
imp 6426 89
imp 1095 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
= 174 1781
imp 6436 89
all 6437
imp 6438 89
imp 6439 4374
all 6440
all 6441
= 939 4439
imp 6443 89
all 6444
imp 6445 89
+ 4444 260
= 17 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6446 6452
imp 6453 89
imp 6454 89
imp 6442 6455
imp 6456 89
imp 6457 89
imp 1095 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
s 1781
= 174 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 4374
all 6472
all 6473
s 4422
* 6475 5
s 6476
= 255 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 117
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
imp 6490 89
imp 6474 6491
imp 6492 89
imp 6493 89
imp 1095 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 1 6382
imp 6502 6503
imp 6466 6504
= 174 1779
imp 6506 89
all 6507
imp 6508 89
s 3123
+ 6510 1
= 6511 1105
imp 6512 89
all 6513
imp 6514 89
+ 1110 3123
= 132 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6515 6521
imp 6522 89
imp 477 6523
imp 6509 6524
all 6525
all 6526
* 6386 5
s 6528
= 708 6529
imp 6530 89
all 6531
imp 6532 89
* 1 6529
+ 6534 132
= 17 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6533 6540
imp 6541 89
imp 6542 89
imp 6527 6543
imp 6544 89
imp 6545 89
imp 1095 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
s 1779
= 174 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 6524
all 6560
all 6561
s 6386
* 6563 5
s 6564
= 255 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 117
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
imp 6578 89
imp 6562 6579
imp 6580 89
imp 6581 89
imp 1095 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
= 1 1610
imp 6590 6591
imp 6554 6592
all 6593
s 3336
+ 6595 1
= 6596 1105
imp 6597 89
all 6598
imp 6599 89
+ 1110 3336
= 132 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6600 6606
imp 6607 89
imp 477 6608
imp 1407 6609
all 6610
all 6611
imp 6612 1478
imp 6613 89
imp 6614 89
imp 1095 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 1499 6609
all 6624
all 6625
imp 6626 1519
imp 6627 89
imp 6628 89
imp 1095 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
= 1 3637
imp 6637 6638
imp 6623 6639
all 6640
all 6641
spec 1537 894 2459
spec 6642 889 6643
spec 6594 17 6644
spec 6505 267 6645
mp 6435 6646 2459
mp 6421 6647 2459
refl 267
law 6649
subst 6385 267 895 6648 6650
+ 895 0
add0 895
law 6653
+ 6382 1
= 6383 6655
mul0 1591
law 6657
refl 6381
law 6659
subst 6656 6380 0 6658 6660
subst 6384 6652 895 6654 6661
subst 6384 895 267 6651 6662
+ 17 6369
* 283 1843
* 1779 0
+ 6665 6666
+ 6667 6371
= 6664 6668
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
* 132 894
* 117 896
* 1591 6677
+ 6676 6678
* 283 1593
* 1843 6676
+ 6680 6681
= 6682 1
* 1591 117
* 6684 896
+ 6676 6685
= 1 889
= 293 6686
* 132 896
* 117 894
+ 6689 6690
= 295 6691
imp 6692 89
imp 6688 6693
* 3533 2121
+ 6695 3533
= 255 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 4010
all 6701
all 6702
all 6703
+ 4422 1
+ 6034 2121
s 6706
* 6707 117
s 6708
= 6705 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 1591
= 132 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
* 6707 5
s 6723
= 3577 6724
imp 6725 89
all 6726
imp 6727 89
* 1 6724
+ 6729 1593
= 17 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6728 6735
imp 6736 89
imp 6737 89
imp 6722 6738
imp 6739 89
imp 6740 89
imp 6704 6741
imp 6742 89
imp 6743 89
imp 253 6744
imp 6745 89
imp 6746 89
imp 237 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
= 255 3533
imp 6762 89
all 6763
imp 6764 89
imp 6765 4010
all 6766
all 6767
all 6768
+ 6555 1
s 2121
* 6771 117
s 6772
= 6770 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 1779
= 132 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
+ 6467 1
* 6771 5
s 6788
= 6787 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 1781
= 17 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
imp 6802 89
imp 6786 6803
imp 6804 89
imp 6805 89
imp 6769 6806
imp 6807 89
imp 6808 89
imp 253 6809
imp 6810 89
imp 6811 89
imp 237 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
= 255 3753
imp 6827 89
all 6828
imp 6829 89
imp 6830 4299
all 6831
all 6832
all 6833
+ 6771 1
s 3105
* 6836 117
s 6837
= 6835 6838
imp 6839 89
all 6840
imp 6841 89
* 1 6838
+ 6843 2121
= 132 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6842 6849
imp 6850 89
* 6836 5
s 6852
= 6770 6853
imp 6854 89
all 6855
imp 6856 89
* 1 6853
+ 6858 1779
= 17 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6857 6864
imp 6865 89
imp 6866 89
imp 6851 6867
imp 6868 89
imp 6869 89
imp 6834 6870
imp 6871 89
imp 6872 89
imp 253 6873
imp 6874 89
imp 6875 89
imp 237 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
* 3753 3105
+ 6891 3753
= 255 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 4299
all 6897
all 6898
all 6899
+ 6386 1
* 3105 1781
+ 6902 3105
s 6903
* 6904 117
s 6905
= 6901 6906
imp 6907 89
all 6908
imp 6909 89
* 1 6906
+ 6911 1843
= 132 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6910 6917
imp 6918 89
* 6904 5
s 6920
= 956 6921
imp 6922 89
all 6923
imp 6924 89
* 1 6921
+ 6926 283
= 17 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6925 6932
imp 6933 89
imp 6934 89
imp 6919 6935
imp 6936 89
imp 6937 89
imp 6900 6938
imp 6939 89
imp 6940 89
imp 253 6941
imp 6942 89
imp 6943 89
imp 237 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
* 1843 132
* 6959 894
+ 6680 6960
= 889 6961
* 283 894
* 132 1593
+ 6963 6964
= 1 6965
imp 6966 89
imp 6962 6967
imp 6968 89
imp 6958 6969
imp 6890 6970
= 255 3972
imp 6972 89
all 6973
imp 6974 89
imp 6975 4520
all 6976
all 6977
all 6978
+ 6836 1
s 3318
* 6981 117
s 6982
= 6980 6983
imp 6984 89
all 6985
imp 6986 89
* 1 6983
+ 6988 3105
= 132 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6987 6994
imp 6995 89
* 6981 5
s 6997
= 6835 6998
imp 6999 89
all 7000
imp 7001 89
* 1 6998
+ 7003 2121
= 17 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7002 7009
imp 7010 89
imp 7011 89
imp 6996 7012
imp 7013 89
imp 7014 89
imp 6979 7015
imp 7016 89
imp 7017 89
imp 253 7018
imp 7019 89
imp 7020 89
imp 237 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
* 3972 3318
+ 7036 3972
= 255 7037
imp 7038 89
all 7039
imp 7040 89
imp 7041 4520
all 7042
all 7043
all 7044
* 3318 1779
+ 7046 3318
s 7047
* 7048 117
s 7049
= 939 7050
imp 7051 89
all 7052
imp 7053 89
* 1 7050
+ 7055 260
= 132 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7054 7061
imp 7062 89
* 7048 5
s 7064
= 956 7065
imp 7066 89
all 7067
imp 7068 89
* 1 7065
+ 7070 283
= 17 7071
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
imp 7069 7076
imp 7077 89
imp 7078 89
imp 7063 7079
imp 7080 89
imp 7081 89
imp 7045 7082
imp 7083 89
imp 7084 89
imp 253 7085
imp 7086 89
imp 7087 89
imp 237 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
* 260 1591
* 1781 283
* 7104 1593
+ 7103 7105
= 5 7106
* 260 1593
* 283 1591
+ 7108 7109
= 1 7110
imp 7111 89
imp 7107 7112
imp 7113 89
imp 7102 7114
imp 7035 7115
all 7116
= 255 4261
imp 7118 89
all 7119
imp 7120 89
imp 7121 4652
all 7122
all 7123
all 7124
+ 6981 1
s 3533
* 7127 117
s 7128
= 7126 7129
imp 7130 89
all 7131
imp 7132 89
* 1 7129
+ 7134 3318
= 132 7135
imp 7136 89
all 7137
imp 7138 89
imp 7139 89
imp 7133 7140
imp 7141 89
* 7127 5
s 7143
= 1728 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 267
= 17 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
imp 7157 89
imp 7142 7158
imp 7159 89
imp 7160 89
imp 7125 7161
imp 7162 89
imp 7163 89
imp 253 7164
imp 7165 89
imp 7166 89
imp 237 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
* 4261 3533
+ 7182 4261
= 255 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 4652
all 7188
all 7189
all 7190
s 6696
* 7192 117
s 7193
= 939 7194
imp 7195 89
all 7196
imp 7197 89
* 1 7194
+ 7199 260
= 132 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7198 7205
imp 7206 89
* 7192 5
s 7208
= 956 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 283
= 17 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
imp 7222 89
imp 7207 7223
imp 7224 89
imp 7225 89
imp 7191 7226
imp 7227 89
imp 7228 89
imp 253 7229
imp 7230 89
imp 7231 89
imp 237 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
* 267 1843
* 1779 260
* 7248 17
+ 7247 7249
= 5 7250
* 260 1843
+ 2316 7252
= 1 7253
imp 7254 89
imp 7251 7255
imp 7256 89
imp 7246 7257
imp 7181 7258
all 7259
all 7260
= 255 4482
imp 7262 89
all 7263
imp 7264 89
* 4614 5
+ 4731 7266
s 7267
+ 7268 1
= 7269 302
imp 7270 89
all 7271
imp 7272 89
+ 307 7267
= 267 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7273 7279
imp 7280 89
imp 7281 4763
imp 7282 89
imp 292 7283
imp 276 7284
imp 7265 7285
all 7286
all 7287
all 7288
s 3753
* 7290 117
s 7291
= 1715 7292
imp 7293 89
all 7294
imp 7295 89
* 1 7292
+ 7297 295
= 132 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7296 7303
imp 7304 89
* 7290 5
s 7306
= 1728 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 267
= 17 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
imp 7320 89
imp 7305 7321
imp 7322 89
imp 7323 89
imp 7289 7324
imp 7325 89
imp 7326 89
imp 253 7327
imp 7328 89
imp 7329 89
imp 237 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
* 4482 3753
+ 7345 4482
= 255 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 7285
all 7351
all 7352
all 7353
s 6892
* 7355 117
s 7356
= 939 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 260
= 132 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
* 7355 5
s 7371
= 956 7372
imp 7373 89
all 7374
imp 7375 89
* 1 7372
+ 7377 283
= 17 7378
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
imp 7376 7383
imp 7384 89
imp 7385 89
imp 7370 7386
imp 7387 89
imp 7388 89
imp 7354 7389
imp 7390 89
imp 7391 89
imp 253 7392
imp 7393 89
imp 7394 89
imp 237 7395
imp 7396 89
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
* 2121 267
* 7410 17
+ 2690 7411
= 5 7412
+ 3083 5278
= 1 7414
imp 7415 89
imp 7413 7416
imp 7417 89
imp 7409 7418
imp 7344 7419
all 7420
all 7421
all 7422
v n28
* 17 7424
* 4730 5
+ 7425 7426
s 7427
+ 7428 1
= 7429 302
imp 7430 89
all 7431
imp 7432 89
+ 307 7427
= 267 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7433 7439
imp 7440 89
* 5 7424
+ 17 7442
s 7443
+ 7444 1
= 7445 321
imp 7446 89
all 7447
imp 7448 89
+ 326 7443
= 283 7450
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
imp 7449 7455
imp 7456 89
imp 7457 89
imp 7441 7458
imp 7459 89
imp 292 7460
imp 276 7461
imp 1590 7462
all 7463
all 7464
all 7465
imp 7466 1744
imp 7467 89
imp 7468 89
imp 253 7469
imp 7470 89
imp 7471 89
imp 237 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
* 4614 3972
+ 7487 894
= 255 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 7462
all 7493
all 7494
all 7495
+ 7036 293
s 7497
* 7498 117
s 7499
= 939 7500
imp 7501 89
all 7502
imp 7503 89
* 1 7500
+ 7505 260
= 132 7506
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7504 7511
imp 7512 89
* 7498 5
s 7514
= 956 7515
imp 7516 89
all 7517
imp 7518 89
* 1 7515
+ 7520 283
= 17 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7519 7526
imp 7527 89
imp 7528 89
imp 7513 7529
imp 7530 89
imp 7531 89
imp 7496 7532
imp 7533 89
imp 7534 89
imp 253 7535
imp 7536 89
imp 7537 89
imp 237 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
* 293 117
* 3105 295
* 7554 17
+ 7553 7555
= 5 7556
+ 3295 2690
= 1 7558
imp 7559 89
imp 7557 7560
imp 7561 89
imp 7552 7562
imp 7486 7563
all 7564
all 7565
all 7566
all 7567
= 255 6695
imp 7569 89
all 7570
imp 7571 89
imp 7572 4010
all 7573
all 7574
all 7575
s 6034
* 7577 117
s 7578
= 2164 7579
imp 7580 89
all 7581
imp 7582 89
* 1 7579
+ 7584 293
= 132 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 89
imp 7583 7590
imp 7591 89
* 7577 5
s 7593
= 1715 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 295
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
imp 7607 89
imp 7592 7608
imp 7609 89
imp 7610 89
imp 7576 7611
imp 7612 89
imp 7613 89
imp 253 7614
imp 7615 89
imp 7616 89
imp 237 7617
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
imp 7628 89
all 7629
imp 7630 89
= 255 6891
imp 7632 89
all 7633
imp 7634 89
imp 7635 4299
all 7636
all 7637
all 7638
s 6902
* 7640 117
s 7641
= 2955 7642
imp 7643 89
all 7644
imp 7645 89
* 1 7642
+ 7647 889
= 132 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7646 7653
imp 7654 89
* 7640 5
s 7656
= 956 7657
imp 7658 89
all 7659
imp 7660 89
* 1 7657
+ 7662 283
= 17 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7661 7668
imp 7669 89
imp 7670 89
imp 7655 7671
imp 7672 89
imp 7673 89
imp 7639 7674
imp 7675 89
imp 7676 89
imp 253 7677
imp 7678 89
imp 7679 89
imp 237 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
v n29
* 17 7695
* 7424 5
+ 7696 7697
s 7698
+ 7699 1
= 7700 302
imp 7701 89
all 7702
imp 7703 89
+ 307 7698
= 267 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
* 5 7695
+ 17 7713
s 7714
+ 7715 1
= 7716 321
imp 7717 89
all 7718
imp 7719 89
+ 326 7714
= 283 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7720 7726
imp 7727 89
imp 7728 89
imp 7712 7729
imp 7730 89
imp 292 7731
imp 276 7732
imp 1590 7733
all 7734
all 7735
all 7736
imp 7737 1744
imp 7738 89
imp 7739 89
imp 253 7740
imp 7741 89
imp 7742 89
imp 237 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
* 4730 4261
+ 7758 894
= 255 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 7733
all 7764
all 7765
all 7766
+ 7182 293
s 7768
* 7769 117
s 7770
= 939 7771
imp 7772 89
all 7773
imp 7774 89
* 1 7771
+ 7776 260
= 132 7777
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7775 7782
imp 7783 89
* 7769 5
s 7785
= 956 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 283
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
imp 7799 89
imp 7784 7800
imp 7801 89
imp 7802 89
imp 7767 7803
imp 7804 89
imp 7805 89
imp 253 7806
imp 7807 89
imp 7808 89
imp 237 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
* 889 117
* 3318 283
* 7825 17
+ 7824 7826
= 5 7827
+ 3508 1914
= 1 7829
imp 7830 89
imp 7828 7831
imp 7832 89
imp 7823 7833
imp 7757 7834
all 7835
all 7836
all 7837
all 7838
all 7839
imp 7694 7840
= 255 7036
imp 7842 89
all 7843
imp 7844 89
imp 7845 4520
all 7846
all 7847
all 7848
s 7046
* 7850 117
s 7851
= 939 7852
imp 7853 89
all 7854
imp 7855 89
* 1 7852
+ 7857 260
= 132 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7856 7863
imp 7864 89
* 7850 5
s 7866
= 956 7867
imp 7868 89
all 7869
imp 7870 89
* 1 7867
+ 7872 283
= 17 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7871 7878
imp 7879 89
imp 7880 89
imp 7865 7881
imp 7882 89
imp 7883 89
imp 7849 7884
imp 7885 89
imp 7886 89
imp 253 7887
imp 7888 89
imp 7889 89
imp 237 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
v n30
* 17 7905
* 7695 5
+ 7906 7907
s 7908
+ 7909 1
= 7910 302
imp 7911 89
all 7912
imp 7913 89
+ 307 7908
= 267 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
* 5 7905
+ 17 7923
s 7924
+ 7925 1
= 7926 321
imp 7927 89
all 7928
imp 7929 89
+ 326 7924
= 283 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7930 7936
imp 7937 89
imp 7938 89
imp 7922 7939
imp 7940 89
imp 292 7941
imp 276 7942
imp 1590 7943
all 7944
all 7945
all 7946
imp 7947 1744
imp 7948 89
imp 7949 89
imp 253 7950
imp 7951 89
imp 7952 89
imp 237 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
* 7424 4482
+ 7968 894
= 255 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 7943
all 7974
all 7975
all 7976
+ 7345 293
s 7978
* 7979 117
s 7980
= 939 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 260
= 132 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
* 7979 5
s 7995
= 956 7996
imp 7997 89
all 7998
imp 7999 89
* 1 7996
+ 8001 283
= 17 8002
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
imp 8009 89
imp 7994 8010
imp 8011 89
imp 8012 89
imp 7977 8013
imp 8014 89
imp 8015 89
imp 253 8016
imp 8017 89
imp 8018 89
imp 237 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
* 3533 283
* 8034 17
+ 1909 8035
= 5 8036
imp 8037 1917
imp 8038 89
imp 8033 8039
imp 7967 8040
all 8041
all 8042
all 8043
all 8044
all 8045
imp 7904 8046
all 8047
imp 893 4652
all 8049
all 8050
all 8051
imp 8052 975
imp 8053 89
imp 8054 89
imp 253 8055
imp 8056 89
imp 8057 89
imp 237 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
v n31
* 17 8073
* 7905 5
+ 8074 8075
s 8076
+ 8077 1
= 8078 302
imp 8079 89
all 8080
imp 8081 89
+ 307 8076
= 267 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8082 8088
imp 8089 89
* 5 8073
+ 17 8091
s 8092
+ 8093 1
= 8094 321
imp 8095 89
all 8096
imp 8097 89
+ 326 8092
= 283 8099
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 8098 8104
imp 8105 89
imp 8106 89
imp 8090 8107
imp 8108 89
imp 292 8109
imp 276 8110
imp 1590 8111
all 8112
all 8113
all 8114
imp 8115 1744
imp 8116 89
imp 8117 89
imp 253 8118
imp 8119 89
imp 8120 89
imp 237 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 1848 8111
all 8136
all 8137
all 8138
imp 8139 1888
imp 8140 89
imp 8141 89
imp 253 8142
imp 8143 89
imp 8144 89
imp 237 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
* 3753 283
* 8160 17
+ 1909 8161
= 5 8162
imp 8163 1917
imp 8164 89
imp 8159 8165
imp 8135 8166
all 8167
all 8168
all 8169
all 8170
all 8171
imp 8072 8172
all 8173
all 8174
+ 4731 897
s 8176
+ 8177 1
= 8178 302
imp 8179 89
all 8180
imp 8181 89
+ 307 8176
= 267 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8182 8188
imp 8189 89
imp 8190 4763
imp 8191 89
imp 292 8192
imp 276 8193
imp 893 8194
all 8195
all 8196
all 8197
imp 8198 975
imp 8199 89
imp 8200 89
imp 253 8201
imp 8202 89
imp 8203 89
imp 237 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
v n32
* 17 8219
+ 8220 1782
s 8221
+ 8222 1
= 8223 302
imp 8224 89
all 8225
imp 8226 89
+ 307 8221
= 267 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8227 8233
imp 8234 89
* 5 8219
+ 17 8236
s 8237
+ 8238 1
= 8239 321
imp 8240 89
all 8241
imp 8242 89
+ 326 8237
= 283 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8243 8249
imp 8250 89
imp 8251 89
imp 8235 8252
imp 8253 89
imp 292 8254
imp 276 8255
imp 1590 8256
all 8257
all 8258
all 8259
imp 8260 1744
imp 8261 89
imp 8262 89
imp 253 8263
imp 8264 89
imp 8265 89
imp 237 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
all 8278
imp 8279 89
imp 1848 8256
all 8281
all 8282
all 8283
imp 8284 1888
imp 8285 89
imp 8286 89
imp 253 8287
imp 8288 89
imp 8289 89
imp 237 8290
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
imp 8301 89
all 8302
imp 8303 89
imp 8304 1919
imp 8280 8305
all 8306
all 8307
all 8308
all 8309
all 8310
imp 8218 8311
all 8312
all 8313
all 8314
spec 1931 1843 2459
spec 8315 1591 8316
spec 8175 2165 8317
spec 8048 132 8318
spec 7841 117 8319
mp 7631 8320 2459
spec 7568 1593 8321
spec 7423 894 8322
spec 7261 896 8323
spec 7117 293 8324
spec 6971 295 8325
mp 6826 8326 2459
imp 5911 4299
all 8328
all 8329
all 8330
= 6901 5917
imp 8332 89
all 8333
imp 8334 89
+ 5922 1843
= 132 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8335 8341
imp 8342 89
= 6705 1428
imp 8344 89
all 8345
imp 8346 89
+ 1433 1591
= 17 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8347 8353
imp 8354 89
imp 8355 89
imp 8343 8356
imp 8357 89
imp 8358 89
imp 8331 8359
imp 8360 89
imp 8361 89
imp 253 8362
imp 8363 89
imp 8364 89
imp 237 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
+ 2165 1593
* 1591 3148
= 8381 1
* 889 1593
+ 8383 1593
* 1591 896
+ 8385 1591
= 1 8386
+ 1 1591
= 8386 8388
* 1591 1
* 1 1591
= 8390 8391
spec 66 1593 2459
spec 8392 889 8393
refl 8380
law 8395
subst 8389 2165 8383 8394 8396
subst 8387 8380 8384 8397 8396
+ 51 889
* 1593 8399
+ 51 896
* 1591 8401
= 8402 1
+ 1593 8383
+ 1591 1
= 8405 8388
spec 15 1593 2459
spec 8406 8383 8407
* 1593 51
+ 8409 2165
* 1591 51
+ 8411 8385
= 8412 1
+ 1593 2165
+ 1591 8385
= 8415 8405
refl 8414
law 8417
subst 8416 2165 8383 8394 8418
+ 1 8385
= 8412 8420
spec 53 1593 2459
refl 8410
law 8423
subst 8421 8409 1593 8422 8424
subst 8413 8414 8404 8419 8425
* 1591 238
+ 8411 8390
= 8427 8428
* 1843 8
* 1843 5
* 1843 1
+ 8431 8432
= 8430 8433
all 8434
spec 74 1593 2459
spec 8435 51 8436
spec 8429 889 8437
subst 8403 8410 8404 8426 8438
subst 8403 8404 8384 8408 8439
= 8381 8390
= 3148 1
+ 889 51
+ 1 896
= 3907 8444
spec 15 889 2459
spec 8445 51 8446
+ 896 51
= 1 8448
= 8448 1
+ 889 0
s 8451
+ 896 0
s 8453
= 8454 198
add0 889
law 8456
refl 8452
law 8458
subst 8455 8451 889 8457 8459
addS 889 0
law 8461
subst 8450 8452 996 8460 8462
refl 8443
law 8464
subst 8449 8443 996 8463 8465
subst 8442 8443 8399 8447 8466
refl 5461
law 8468
subst 8441 996 8399 8467 8469
subst 8382 8400 8384 8440 8470
subst 8382 8384 8380 8398 8471
subst 8379 5461 8380 8472 2459
mp 6761 8327 8473
mp 6688 2459 2459
intro 8475
intro 8476
mp 6694 8474 8477
intro 8478
dne 8479
refl 293
law 8481
subst 6687 293 6686 8480 8482
* 896 1591
* 117 8484
+ 8485 6676
= 1 6961
= 6961 1
+ 6676 8485
+ 6680 1
+ 1 6680
= 8490 8491
spec 15 6676 2459
spec 8492 8485 8493
= 6961 8490
= 6960 1
* 117 1591
* 8497 896
* 132 1843
* 8499 894
= 8500 1
* 117 8385
* 132 6043
= 8503 2063
* 1 1843
= 8432 8505
spec 66 1591 2459
spec 8506 896 8507
refl 8502
law 8509
subst 8504 8385 8484 8508 8510
* 8499 1
* 132 8432
= 8512 8513
* 1933 1
* 283 59
= 8515 8516
all 8517
spec 86 117 2459
spec 8518 1591 8519
spec 8514 896 8520
subst 8501 8502 8485 8511 8521
* 1 894
= 6960 8523
spec 8506 117 8507
refl 6685
law 8526
subst 8524 6684 8497 8525 8527
subst 8496 8498 8485 8522 8528
refl 6686
law 8530
subst 8495 6685 8485 8529 8531
subst 8488 8489 8486 8494 8532
subst 8487 6686 8486 8533 8531
= 6682 8490
= 6681 1
= 1 6960
* 6959 1
* 1843 2063
= 8538 8539
* 1782 1
* 1781 59
= 8541 8542
all 8543
spec 86 1591 2459
spec 8544 117 8545
spec 8540 896 8546
subst 8537 6685 6678 8547 8527
subst 8536 6685 8498 8528 8548
subst 8536 8498 8502 8521 8549
subst 8536 8502 8485 8511 8550
refl 6679
law 8552
subst 8535 6678 8485 8551 8553
subst 6683 8489 8486 8494 8554
subst 6683 8486 6686 8534 8555
subst 6683 6686 293 8483 8556
* 1781 6680
+ 8558 4115
* 1781 0
+ 8560 4117
= 8559 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
+ 7103 4115
* 132 1591
+ 8570 4117
= 8569 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
+ 7247 6369
+ 6665 6371
= 8579 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
* 1779 7103
+ 8588 6369
= 8589 6372
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
+ 7247 8588
+ 8597 6369
+ 6665 17
+ 8599 6371
= 8598 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
all 8605
imp 8606 89
imp 8596 8607
imp 8587 8608
* 295 1781
* 1843 1843
* 8611 5
+ 8610 8612
* 260 1781
* 8611 1
+ 8614 8615
= 8613 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
+ 117 8612
+ 17 8615
= 8624 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
all 8630
imp 8631 89
+ 8610 117
+ 8633 8612
+ 8614 17
+ 8635 8615
= 8634 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
all 8641
imp 8642 89
imp 8632 8643
imp 8623 8644
all 8645
* 293 1779
* 1781 1781
* 8648 5
+ 8647 8649
* 8648 1
+ 132 8651
= 8650 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
+ 117 8649
+ 17 8651
= 8660 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
+ 8647 117
+ 8669 8649
+ 138 8651
= 8670 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8668 8678
imp 8659 8679
all 8680
all 8681
* 1779 1779
* 8683 5
+ 283 8684
* 8683 1
+ 132 8686
= 8685 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
+ 117 8684
+ 17 8686
= 8695 8696
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
+ 2016 8684
+ 138 8686
= 8704 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8703 8712
imp 8694 8713
all 8714
all 8715
all 8716
spec 2031 3712 2459
spec 8717 6676 8718
spec 8682 895 8719
spec 8646 6678 8720
spec 8609 6380 8721
+ 267 6369
+ 283 6371
= 8723 8724
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
+ 2316 6369
+ 2099 6371
= 8732 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8731 8740
+ 295 8612
+ 117 8615
= 8742 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
+ 3083 8612
+ 500 8615
= 8751 8752
imp 8753 89
all 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8750 8759
all 8760
+ 132 8649
+ 117 8651
= 8762 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
+ 151 8649
+ 500 8651
= 8771 8772
imp 8773 89
all 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8770 8779
all 8780
all 8781
spec 2045 3712 2459
spec 8782 132 8783
spec 8761 17 8784
spec 8741 894 8785
* 3945 1593
+ 8787 4130
= 4128 8788
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 4125 8796
= 2164 7657
imp 8798 89
all 8799
imp 8800 89
+ 7662 293
= 17 8802
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 8801 8807
imp 8808 89
imp 8809 89
imp 7655 8810
imp 8811 89
imp 8812 89
imp 7639 8813
imp 8814 89
imp 8815 89
imp 253 8816
imp 8817 89
imp 8818 89
imp 237 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
all 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
= 238 894
imp 8834 89
all 8835
imp 8836 89
= 3047 896
imp 8837 8838
+ 894 1
= 8840 51
imp 8841 89
all 8842
imp 8843 89
imp 8844 3055
imp 8845 89
imp 8839 8846
imp 8847 89
imp 1407 4374
all 8849
all 8850
imp 8851 1442
imp 8852 89
imp 8853 89
imp 1095 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
* 6368 1591
* 8863 5
+ 260 8864
* 1593 17
* 8866 1591
* 8863 1
+ 8867 8868
= 8865 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8731 8877
imp 8878 89
imp 8862 8879
imp 8848 8880
imp 6466 8881
imp 8833 8882
= 3149 7852
imp 8884 89
all 8885
imp 8886 89
+ 7857 896
= 132 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8887 8893
imp 8894 89
= 2955 7867
imp 8896 89
all 8897
imp 8898 89
+ 7872 889
= 17 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 89
imp 8895 8908
imp 8909 89
imp 8910 89
imp 7849 8911
imp 8912 89
imp 8913 89
imp 253 8914
imp 8915 89
imp 8916 89
imp 237 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
all 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
= 1728 6529
imp 8932 89
all 8933
imp 8934 89
+ 6534 267
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8935 8941
imp 8942 89
imp 8943 89
imp 6527 8944
imp 8945 89
imp 8946 89
imp 1095 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
= 238 1593
imp 8956 89
all 8957
imp 8958 89
= 2274 894
imp 8959 8960
+ 1593 1
= 8962 51
imp 8963 89
all 8964
imp 8965 89
imp 8966 2282
imp 8967 89
imp 8961 8968
imp 8969 89
imp 816 6524
all 8971
all 8972
imp 8973 1155
imp 8974 89
imp 8975 89
imp 1095 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
+ 260 8615
= 8742 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
* 8611 1843
* 8993 5
+ 267 8994
* 1591 17
* 8996 1843
* 8993 1
+ 8997 8998
= 8995 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 8992 9007
imp 9008 89
imp 8984 9009
imp 8970 9010
imp 8955 9011
imp 8931 9012
all 9013
= 255 7182
imp 9015 89
all 9016
imp 9017 89
imp 9018 4652
all 9019
all 9020
all 9021
s 6695
* 9023 117
s 9024
= 3362 9025
imp 9026 89
all 9027
imp 9028 89
* 1 9025
+ 9030 894
= 132 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9029 9036
imp 9037 89
* 9023 5
s 9039
= 3149 9040
imp 9041 89
all 9042
imp 9043 89
* 1 9040
+ 9045 896
= 17 9046
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 9044 9051
imp 9052 89
imp 9053 89
imp 9038 9054
imp 9055 89
imp 9056 89
imp 9022 9057
imp 9058 89
imp 9059 89
imp 253 9060
imp 9061 89
imp 9062 89
imp 237 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
= 174 2121
imp 9078 89
all 9079
imp 9080 89
imp 9081 6609
all 9082
all 9083
* 6467 5
s 9085
= 956 9086
imp 9087 89
all 9088
imp 9089 89
* 1 9086
+ 9091 283
= 17 9092
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
imp 9090 9097
imp 9098 89
imp 9099 89
imp 9084 9100
imp 9101 89
imp 9102 89
imp 1095 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
= 238 1591
imp 9112 89
all 9113
imp 9114 89
= 2274 1593
imp 9115 9116
= 8405 51
imp 9118 89
all 9119
imp 9120 89
imp 9121 2282
imp 9122 89
imp 9117 9123
imp 9124 89
imp 816 6609
all 9126
all 9127
imp 9128 1155
imp 9129 89
imp 9130 89
imp 1095 9131
imp 9132 89
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
+ 293 8649
= 9140 8652
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
* 8648 1781
* 9148 5
+ 295 9149
* 1843 17
* 9151 1781
* 9148 1
+ 9152 9153
= 9150 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9147 9162
imp 9163 89
imp 9139 9164
imp 9125 9165
imp 9111 9166
imp 9077 9167
all 9168
all 9169
= 255 7345
imp 9171 89
all 9172
imp 9173 89
imp 9174 7285
all 9175
all 9176
all 9177
s 6891
* 9179 117
s 9180
= 3577 9181
imp 9182 89
all 9183
imp 9184 89
* 1 9181
+ 9186 1593
= 132 9187
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
* 9179 5
s 9195
= 1715 9196
imp 9197 89
all 9198
imp 9199 89
* 1 9196
+ 9201 295
= 17 9202
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9200 9207
imp 9208 89
imp 9209 89
imp 9194 9210
imp 9211 89
imp 9212 89
imp 9178 9213
imp 9214 89
imp 9215 89
imp 253 9216
imp 9217 89
imp 9218 89
imp 237 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
= 174 3105
imp 9234 89
all 9235
imp 9236 89
s 3551
+ 9238 1
= 9239 1105
imp 9240 89
all 9241
imp 9242 89
+ 1110 3551
= 132 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9243 9249
imp 9250 89
imp 477 9251
imp 9237 9252
all 9253
all 9254
* 6555 5
s 9256
= 956 9257
imp 9258 89
all 9259
imp 9260 89
* 1 9257
+ 9262 283
= 17 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9261 9268
imp 9269 89
imp 9270 89
imp 9255 9271
imp 9272 89
imp 9273 89
imp 1095 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
= 238 1843
imp 9283 89
all 9284
imp 9285 89
= 2274 1591
imp 9286 9287
+ 1843 1
= 9289 51
imp 9290 89
all 9291
imp 9292 89
imp 9293 2282
imp 9294 89
imp 9288 9295
imp 9296 89
imp 816 9252
all 9298
all 9299
imp 9300 1155
imp 9301 89
imp 9302 89
imp 1095 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
+ 889 8684
= 9312 8687
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
all 9317
imp 9318 89
* 8683 1779
* 9320 5
+ 283 9321
* 1781 17
* 9323 1779
* 9320 1
+ 9324 9325
= 9322 9326
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9319 9334
imp 9335 89
imp 9311 9336
imp 9297 9337
imp 9282 9338
imp 9233 9339
all 9340
all 9341
all 9342
= 255 7487
imp 9344 89
all 9345
imp 9346 89
imp 9347 7462
all 9348
all 9349
all 9350
s 7036
* 9352 117
s 9353
= 2164 9354
imp 9355 89
all 9356
imp 9357 89
* 1 9354
+ 9359 293
= 132 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9358 9365
imp 9366 89
* 9352 5
s 9368
= 1715 9369
imp 9370 89
all 9371
imp 9372 89
* 1 9369
+ 9374 295
= 17 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9373 9380
imp 9381 89
imp 9382 89
imp 9367 9383
imp 9384 89
imp 9385 89
imp 9351 9386
imp 9387 89
imp 9388 89
imp 253 9389
imp 9390 89
imp 9391 89
imp 237 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
= 174 3318
imp 9407 89
all 9408
imp 9409 89
s 3771
+ 9411 1
= 9412 1105
imp 9413 89
all 9414
imp 9415 89
+ 1110 3771
= 132 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9416 9422
imp 9423 89
imp 477 9424
imp 9410 9425
all 9426
all 9427
= 956 6789
imp 9429 89
all 9430
imp 9431 89
+ 6794 283
= 17 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9432 9438
imp 9439 89
imp 9440 89
imp 9428 9441
imp 9442 89
imp 9443 89
imp 1095 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
= 238 1781
imp 9453 89
all 9454
imp 9455 89
= 2274 1843
imp 9456 9457
+ 1781 1
= 9459 51
imp 9460 89
all 9461
imp 9462 89
imp 9463 2282
imp 9464 89
imp 9458 9465
imp 9466 89
imp 816 9425
all 9468
all 9469
imp 9470 1155
imp 9471 89
imp 9472 89
imp 1095 9473
imp 9474 89
imp 9475 89
all 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
* 2121 2121
* 9482 5
+ 260 9483
* 9482 1
+ 132 9485
= 9484 9486
imp 9487 89
all 9488
imp 9489 89
imp 9490 89
all 9491
imp 9492 89
* 9482 2121
* 9494 5
+ 283 9495
* 1779 17
* 9497 2121
* 9494 1
+ 9498 9499
= 9496 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
imp 9493 9508
imp 9509 89
imp 9481 9510
imp 9467 9511
imp 9452 9512
imp 9406 9513
all 9514
all 9515
all 9516
all 9517
spec 9518 132 2459
spec 9343 117 9519
spec 9170 17 9520
spec 9014 5 9521
spec 8883 1 9522
mp 7631 9523 2459
mp 6435 9524 2459
mp 3915 9525 2459
mp 4113 9526 2459
mp 4125 2459 2459
intro 9528
intro 9529
mp 8797 9527 9530
intro 9531
dne 9532
mp 4125 8786 9533
mp 8578 8722 9534
+ 6680 4115
+ 0 4117
= 9536 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
+ 7103 6369
+ 0 6371
= 9545 9546
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
all 9551
imp 9552 89
* 17 7103
+ 9554 6369
* 17 0
+ 9556 6371
= 9555 9557
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9553 9564
+ 7247 8612
= 9566 8743
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
* 17 7247
+ 9574 8612
+ 2049 8615
= 9575 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
imp 9573 9583
all 9584
+ 2047 8649
+ 2049 8651
= 9586 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 8770 9594
all 9595
all 9596
spec 2061 3712 2459
spec 9597 6677 9598
spec 9585 0 9599
spec 9565 1591 9600
* 8787 1593
+ 9602 4115
= 9603 9537
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
+ 9602 4117
= 9536 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
* 1593 117
* 9619 1591
* 9620 1591
+ 9621 6371
= 9545 9622
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
+ 9621 6369
= 9630 6372
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
all 9635
imp 9636 89
= 9545 6372
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9637 9644
imp 9629 9645
= 9566 8625
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 8632 9653
imp 9573 9654
all 9655
* 889 1
* 9657 896
* 9658 896
= 8762 8661
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
imp 8668 9666
imp 8770 9667
all 9668
all 9669
spec 1963 3712 2459
spec 9670 6677 9671
spec 9656 9659 9672
spec 9646 0 9673
+ 283 4115
+ 8787 4117
= 9675 9676
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
+ 260 6369
+ 9620 6371
= 9684 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
+ 1913 6369
* 9620 17
+ 9694 6371
= 9693 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
imp 9692 9702
+ 267 8612
= 9704 8743
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
+ 2316 8612
= 9712 8752
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
imp 9711 9719
all 9720
spec 8782 117 8783
spec 9721 9658 9722
spec 9703 896 9723
= 3933 3942
imp 9725 89
all 9726
imp 9727 89
= 4117 4126
imp 9729 89
all 9730
imp 9731 89
+ 17 8868
= 8865 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
= 9684 6372
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9740 9747
imp 9732 9748
= 6371 8863
imp 9750 89
all 9751
imp 9752 89
+ 117 8994
+ 17 8998
= 9754 9755
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 8632
imp 9753 9763
all 9764
= 8615 117
imp 9766 89
all 9767
imp 9768 89
imp 2077 8668
imp 9769 9770
all 9771
all 9772
spec 2082 3712 2459
spec 9773 3724 9774
spec 9765 117 9775
spec 9749 9658 9776
= 3724 3724
spec 9726 896 2459
refl 3724
law 9780
mp 9778 9779 9781
intro 9782
mp 9728 9777 9783
mp 8795 2459 2459
intro 9785
intro 9786
mp 8797 9527 9787
intro 9788
dne 9789
mp 8795 9784 9790
mp 9683 9724 9791
mp 9618 9674 9792
* 897 894
* 9794 894
= 3933 9795
imp 9796 89
all 9797
imp 9798 89
= 4117 5
imp 9800 89
all 9801
imp 9802 89
= 6664 9546
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9803 9810
spec 2097 3712 2459
spec 9811 9659 9812
* 3712 9657
= 9814 9659
spec 9797 9657 2459
* 3930 897
= 9817 1
* 889 3712
* 1 9819
= 1 9795
= 9795 1
* 889 896
* 1 9823
* 9824 896
* 896 894
* 5 9826
* 9827 894
= 9828 1
* 9823 896
* 1 9830
* 9826 894
* 5 9832
= 9833 59
* 9826 1
* 894 1
* 896 9836
= 9835 9837
* 894 5
* 9839 1
* 894 59
= 9840 9841
all 9842
spec 86 889 2459
spec 9843 896 9844
spec 9838 896 9845
refl 9831
law 9847
subst 9834 9830 9819 9846 9848
* 9827 1
* 5 9835
= 9850 9851
spec 85 9823 4847
spec 9852 896 9853
subst 9829 9831 9820 9849 9854
= 9795 8523
= 9794 1
* 1 889
* 9858 896
* 1231 1
* 896 1
* 5 9861
= 9860 9862
spec 85 889 4847
spec 9863 896 9864
= 9794 8523
* 1 896
= 9861 9867
spec 66 889 2459
spec 9868 1 9869
refl 9658
law 9871
subst 9866 9657 9858 9870 9872
subst 9857 9859 9824 9865 9873
refl 9659
law 9875
subst 9856 9658 9824 9874 9876
subst 9822 9825 9820 9855 9877
subst 9821 9659 9820 9878 9876
* 3712 9858
* 3930 1231
= 9881 1
* 896 9824
* 894 9827
= 9884 1
* 896 9823
* 1 9886
* 894 9826
* 5 9888
= 9889 59
= 9888 1
* 896 889
* 9892 896
* 894 896
* 9894 894
= 9895 8523
= 9836 8523
spec 66 896 2459
spec 9897 889 9898
refl 9893
law 9900
subst 9896 9892 9823 9899 9901
= 1 9895
* 9894 1
* 894 9861
= 9904 9905
* 1594 1
* 1593 59
= 9907 9908
all 9909
spec 86 896 2459
spec 9910 889 9911
spec 9906 896 9912
subst 9903 9893 9886 9913 9901
subst 9891 9893 9830 9902 9914
subst 9891 9830 9819 9846 9915
refl 9887
law 9917
subst 9890 9886 9819 9916 9918
* 9867 9823
* 913 1
* 5 9836
= 9921 9922
spec 85 896 4847
spec 9923 9823 9924
* 9861 9823
* 9839 9826
* 1 9826
= 9927 9928
spec 9897 1 9898
refl 9926
law 9931
subst 9929 9861 9867 9930 9932
= 1 9927
spec 9910 1 9911
spec 9842 9823 9935
subst 9934 9926 9883 9936 9932
subst 9885 9926 9920 9933 9937
subst 9885 9920 9887 9925 9938
subst 9885 9887 9820 9919 9939
* 896 9858
* 896 9941
* 894 1231
* 894 9943
= 9944 9836
= 9943 1
* 1 9892
* 5 9894
= 9948 59
refl 9947
law 9950
subst 9949 9892 9823 9899 9951
* 9867 889
spec 9923 889 9924
* 9861 889
* 9839 896
= 9956 9867
refl 9955
law 9958
subst 9957 9861 9867 9930 9959
= 1 9956
spec 9842 889 9935
subst 9961 9955 9941 9962 9959
subst 9946 9955 9953 9960 9963
subst 9946 9953 9947 9954 9964
subst 9946 9947 9824 9952 9965
refl 9942
law 9967
subst 9945 9941 9824 9966 9968
* 894 9836
= 3933 9970
spec 9910 896 9911
spec 9971 9858 9972
subst 9882 9942 9883 9969 9973
subst 9882 9883 9820 9940 9974
= 9817 3933
refl 9814
law 9977
subst 9976 9657 9858 9870 9978
subst 9818 9880 9820 9975 9979
subst 9818 9820 9659 9879 9980
mp 9815 9816 9981
intro 9982
mp 9799 9813 9983
mp 9610 9793 9984
mp 9544 9601 9985
mp 8568 9535 9986
subst 6675 6679 293 8557 9987
subst 6379 6381 267 6663 9988
mp 6353 2459 9989
+ 896 8864
= 9991 9733
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
* 3508 896
+ 1214 9999
* 9861 894
+ 8523 10001
= 10002 6326
= 1 260
= 1715 3875
imp 10005 89
all 10006
imp 10007 89
+ 3880 295
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 89
imp 6424 10017
imp 10018 89
imp 10019 89
imp 1095 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
= 2164 4439
imp 10029 89
all 10030
imp 10031 89
+ 4444 293
= 17 10033
imp 10034 89
all 10035
imp 10036 89
imp 10037 89
imp 10032 10038
imp 10039 89
imp 10040 89
imp 6442 10041
imp 10042 89
imp 10043 89
imp 1095 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
= 255 4439
imp 10053 89
all 10054
imp 10055 89
+ 4444 117
= 17 10057
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 10056 10062
imp 10063 89
imp 10064 89
imp 6442 10065
imp 10066 89
imp 10067 89
imp 1095 10068
imp 10069 89
imp 10070 89
all 10071
imp 10072 89
imp 10073 89
all 10074
imp 10075 89
= 260 1
imp 10076 10077
imp 10052 10078
= 255 6529
imp 10080 89
all 10081
imp 10082 89
+ 6534 117
= 17 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10083 10089
imp 10090 89
imp 10091 89
imp 6527 10092
imp 10093 89
imp 10094 89
imp 1095 10095
imp 10096 89
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
all 10101
imp 10102 89
imp 10103 109
imp 6554 10104
all 10105
imp 6612 1442
imp 10107 89
imp 10108 89
imp 1095 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 10114 89
all 10115
imp 10116 89
imp 10117 109
imp 6623 10118
all 10119
all 10120
spec 1494 894 2459
spec 10121 889 10122
spec 10106 283 10123
spec 10079 17 10124
imp 659 4374
all 10126
all 10127
* 254 5
s 10129
= 2164 10130
imp 10131 89
all 10132
imp 10133 89
* 1 10130
+ 10135 293
= 17 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
imp 10134 10141
imp 10142 89
imp 10143 89
imp 10128 10144
imp 10145 89
imp 10146 89
imp 1095 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
+ 51 260
= 10156 8399
+ 1 267
= 10158 8444
= 267 896
imp 10159 10160
+ 1 295
= 10162 13
= 295 5
imp 10163 10164
all 10165
spec 46 260 2459
spec 10166 889 10167
spec 10161 51 10168
+ 51 267
= 10170 1
= 238 3148
imp 10172 89
all 10173
imp 10174 89
= 10156 996
imp 10175 10176
= 3149 51
imp 10178 89
all 10179
imp 10180 89
= 260 0
imp 10181 10182
imp 10183 89
imp 10177 10184
mp 10177 2459 2459
intro 10186
intro 10187
mp 10185 2459 10188
intro 10189
dne 10190
spec 373 889 2459
mp 10175 10191 10192
subst 10171 996 8399 8467 10193
mp 10157 10169 10194
subst 10155 260 889 10195 2459
mp 10028 10125 10196
mp 6435 10197 2459
refl 283
law 10199
subst 10004 283 17 10198 10200
subst 5075 17 283 10201 5077
* 260 894
* 896 260
* 10204 894
+ 10203 10205
= 10206 1
* 283 9823
* 283 896
+ 10208 10209
= 1 6326
= 6326 1
* 283 889
+ 283 10213
* 10214 896
* 260 896
+ 260 10216
* 10217 894
= 10218 1
+ 10209 10208
+ 10203 1
+ 1 10203
= 10221 10222
spec 15 10209 2459
spec 10223 10208 10224
* 10213 896
+ 10209 10226
* 10216 894
+ 10203 10228
= 10229 10221
* 10216 1
* 260 9861
= 10231 10232
spec 4869 889 4870
spec 10233 896 10234
refl 10227
law 10236
subst 10230 10226 10208 10235 10237
* 10217 1
+ 1998 10231
= 10239 10240
+ 267 5
* 10242 1
+ 5392 59
= 10243 10244
all 10245
spec 80 283 2459
spec 10246 10213 10247
spec 10241 896 10248
subst 10219 10227 10220 10238 10249
subst 10219 10220 10210 10225 10250
= 6326 8523
= 6325 1
* 8399 283
* 8401 260
= 10255 1
* 51 283
* 889 283
+ 10257 10258
* 51 260
+ 10260 10204
= 10261 1
+ 283 10258
+ 260 10204
= 10264 2277
spec 9868 283 9869
refl 10263
law 10267
subst 10265 10258 10213 10266 10268
+ 1 10204
= 10261 10270
spec 56 283 2459
refl 10259
law 10273
subst 10271 10257 283 10272 10274
subst 10262 10263 10214 10269 10275
* 8401 1
+ 55 9861
= 10277 10278
* 2274 1
+ 55 59
= 10280 10281
all 10282
spec 80 51 2459
spec 10283 889 10284
spec 10279 283 10285
subst 10256 10259 10214 10276 10286
= 6325 1693
refl 6276
law 10289
subst 10288 996 8399 8467 10290
subst 10253 10254 10214 10287 10291
refl 6277
law 10293
subst 10252 6276 10214 10292 10294
subst 10212 10215 10210 10251 10295
subst 10211 6277 10210 10296 10294
= 10206 10221
* 10258 896
= 10205 1
= 10205 8523
refl 10299
law 10302
subst 10301 10258 10213 10266 10303
subst 10300 10226 10208 10235 10304
+ 10209 10299
refl 10306
law 10307
subst 10298 10299 10208 10305 10308
subst 10207 10220 10210 10225 10309
subst 10207 10210 6277 10297 10310
subst 10003 283 17 10202 10311
+ 17 8864
* 1593 283
* 10314 1591
+ 7109 10315
+ 10316 8868
= 10313 10317
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
= 1 293
mp 6692 2459 2459
intro 10326
intro 10327
mp 6694 8474 10328
intro 10329
dne 10330
refl 295
law 10332
subst 10325 295 6691 10331 10333
+ 7109 4127
* 894 132
* 10336 1593
+ 10337 4130
= 10335 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
all 10343
imp 10344 89
+ 7108 4127
+ 6964 4130
= 10346 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
* 267 1591
+ 10355 8864
+ 7109 8868
= 10356 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
+ 7252 8864
= 10365 9733
imp 10366 89
all 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
+ 10355 7252
+ 10373 8864
+ 7109 17
+ 10375 8868
= 10374 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10372 10383
imp 10364 10384
* 295 1843
+ 10386 8994
+ 7252 8998
= 10387 10388
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
+ 10386 117
+ 10396 8994
+ 7252 17
+ 10398 8998
= 10397 10399
imp 10400 89
all 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 9762 10406
imp 10395 10407
all 10408
* 293 1781
+ 10410 9149
+ 132 9153
= 10411 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
all 10417
imp 10418 89
+ 117 9149
+ 17 9153
= 10420 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
+ 10410 117
+ 10429 9149
+ 138 9153
= 10430 10431
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10428 10438
imp 10419 10439
all 10440
all 10441
+ 132 9325
= 9322 10443
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
+ 117 9321
+ 17 9325
= 10451 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
+ 2016 9321
+ 138 9325
= 10460 10461
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10459 10468
imp 10450 10469
all 10470
all 10471
all 10472
spec 2031 3724 2459
spec 10473 6689 10474
spec 10442 1214 10475
spec 10409 6690 10476
spec 10385 9999 10477
* 6368 17
* 10479 5
+ 2316 10480
* 10479 1
+ 2099 10482
= 10481 10483
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
imp 8731 10490
* 8611 17
* 10492 5
+ 3083 10493
* 10492 1
+ 500 10495
= 10494 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 8750 10503
all 10504
* 8648 17
* 10506 5
+ 151 10507
* 10506 1
+ 500 10509
= 10508 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 8770 10517
all 10518
all 10519
spec 2114 3712 2459
spec 10520 132 10521
spec 10505 17 10522
spec 10491 896 10523
mp 4125 10524 9533
mp 10354 10478 10525
* 9658 894
* 9794 1593
= 10528 1
* 9657 894
* 10530 896
* 896 117
* 10532 894
= 8523 10533
* 897 1593
= 1 10535
= 889 0
imp 10537 89
= 10530 3508
= 10535 1
* 889 8523
= 9861 10532
= 1 3210
* 117 1843
s 10544
+ 10545 1
= 10546 3875
imp 10547 89
all 10548
imp 10549 89
+ 3880 10544
= 17 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10550 10556
imp 10557 89
imp 10558 89
imp 6424 10559
imp 10560 89
imp 10561 89
imp 1095 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
* 132 1781
s 10571
+ 10572 1
= 10573 4439
imp 10574 89
all 10575
imp 10576 89
+ 4444 10571
= 17 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10577 10583
imp 10584 89
imp 10585 89
imp 6442 10586
imp 10587 89
imp 10588 89
imp 1095 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
= 3210 1
imp 10076 10598
imp 10597 10599
spec 10106 8523 10123
spec 10600 17 10601
= 10573 10130
imp 10603 89
all 10604
imp 10605 89
+ 10135 10571
= 17 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10606 10612
imp 10613 89
imp 10614 89
imp 10128 10615
imp 10616 89
imp 10617 89
imp 1095 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
= 173 1
mp 3906 2459 2459
intro 10628
intro 10629
mp 3914 2459 10630
intro 10631
dne 10632
= 0 889
imp 10634 89
= 2 896
imp 10636 89
all 10637
imp 10638 89
= 0 1
imp 10640 89
imp 10641 382
imp 102 10642
spec 215 0 2459
spec 10643 889 10644
spec 102 889 2459
mp 10639 10645 10646
refl 0
law 10648
subst 196 0 889 2459 10649
mp 10537 2459 10650
intro 10651
mp 10635 10647 10652
mp 3904 10633 10653
+ 5 51
spec 5050 51 5051
+ 17 51
= 1 10657
= 10657 1
+ 5 0
s 10660
+ 17 0
s 10662
= 10663 198
add0 5
law 10665
refl 10661
law 10667
subst 10664 10660 5 10666 10668
addS 5 0
law 10670
subst 10659 10661 6 10669 10671
refl 10655
law 10673
subst 10658 10655 6 10672 10674
subst 10627 10655 2274 10656 10675
subst 10627 2274 889 10654 10676
imp 1499 4374
all 10678
all 10679
* 117 1781
s 10681
+ 10682 1
= 10683 1505
imp 10684 89
all 10685
imp 10686 89
+ 1510 10681
= 17 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10687 10693
imp 10694 89
imp 10695 89
imp 10680 10696
imp 10697 89
imp 10698 89
imp 1095 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
all 10705
imp 10706 89
imp 8862 10707
imp 1170 6524
all 10709
all 10710
* 117 1779
s 10712
+ 10713 1
= 10714 1179
imp 10715 89
all 10716
imp 10717 89
+ 1184 10712
= 17 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10718 10724
imp 10725 89
imp 10726 89
imp 10711 10727
imp 10728 89
imp 10729 89
imp 1095 10730
imp 10731 89
imp 10732 89
all 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 8984 10738
all 10739
spec 1207 894 2459
spec 10740 5 10741
spec 10708 1 10742
mp 4113 10743 2459
subst 10626 6 889 10677 10744
mp 10570 10602 10745
mp 6435 10746 2459
refl 8523
law 10748
subst 10543 8523 17 10747 10749
refl 3508
law 10751
subst 10542 17 8523 10750 10752
* 889 894
* 1 10754
* 896 3210
= 1 10756
= 10756 1
* 9858 894
spec 9863 894 9864
* 1 1593
= 10535 10761
refl 10530
law 10763
subst 10762 9657 9858 9870 10764
* 897 1
* 896 59
= 10766 10767
spec 9843 1 9844
spec 10768 894 10769
subst 10536 10530 10541 10770 10764
subst 10758 10530 10759 10765 10771
subst 10758 10759 10755 10760 10772
refl 10541
law 10774
subst 10757 10541 10755 10773 10775
subst 10540 10759 10755 10760 10765
subst 10540 10755 10541 10776 10777
subst 10540 10541 3508 10753 10778
mp 10539 2459 10779
intro 10780
* 64 1593
= 10782 1454
= 1 896
refl 889
law 10785
subst 10784 889 0 2459 10786
* 5991 1593
= 10788 1
* 0 117
= 1 10790
spec 49 17 2459
refl 5683
law 10793
subst 10791 5683 0 10792 10794
* 0 894
spec 49 894 2459
= 10788 10761
* 48 894
refl 10799
law 10800
subst 10798 48 0 5998 10801
subst 10789 10796 0 10797 10802
subst 10789 0 5683 10795 10803
subst 10783 0 889 10787 10804
mp 10539 2459 10805
intro 10806
mp 10538 10781 10807
intro 10808
dne 10809
subst 10536 10530 3508 10810 10764
refl 9999
law 10812
subst 10534 3508 10530 10811 10813
* 889 9826
* 1 10815
* 10535 894
= 1 10817
= 10817 1
* 10755 896
* 896 1593
* 5 10821
* 10822 894
= 10823 1
* 10754 896
* 1 10825
* 10821 894
* 5 10827
= 10828 59
= 10827 1
* 889 9894
* 1593 894
* 896 10832
= 10833 9861
* 1593 1
= 10835 10761
spec 66 894 2459
spec 10836 896 10837
refl 10831
law 10839
subst 10834 9894 9826 10838 10840
* 10821 1
* 896 10835
= 10842 10843
spec 9843 894 9844
spec 10844 896 10845
subst 10830 10831 10815 10841 10846
refl 10826
law 10848
subst 10829 10825 10815 10847 10849
* 10822 1
* 5 10842
= 10851 10852
spec 85 10754 4847
spec 10853 896 10854
subst 10824 10826 10816 10850 10855
= 10817 8523
refl 10531
law 10858
subst 10857 10530 10755 10777 10859
subst 10819 10820 10816 10856 10860
subst 10818 10531 10816 10861 10859
* 9824 894
* 9827 1593
= 10864 1
* 9823 894
* 1 10866
* 9826 1593
* 5 10868
= 10869 59
spec 9838 894 9845
refl 10867
law 10872
subst 10870 10866 10815 10871 10873
spec 9852 894 9853
subst 10865 10867 10816 10874 10875
= 10528 10761
refl 10527
law 10878
subst 10877 9658 9824 9874 10879
subst 10529 10863 10816 10876 10880
subst 10529 10816 10531 10862 10881
subst 10529 10531 9999 10814 10882
* 9620 1843
+ 10884 8868
= 10313 10885
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
refl 6690
law 10893
+ 9620 8868
= 8865 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
+ 1913 8864
+ 9694 8868
= 10903 10904
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10902 10911
+ 117 8998
= 8995 10913
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
+ 2316 8994
+ 500 8998
= 10921 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10920 10929
all 10930
+ 132 9149
+ 117 9153
= 10932 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
+ 151 9149
+ 500 9153
= 10941 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10940 10949
all 10950
all 10951
spec 2045 3724 2459
spec 10952 117 10953
spec 10931 9658 10954
spec 10912 894 10955
mp 8795 10956 9790
subst 10892 6690 6690 10894 10957
subst 10372 10527 9999 10883 10958
mp 10345 10526 10959
subst 10324 6691 295 10334 10960
subst 9998 10000 6277 10312 10961
mp 6364 9990 10962
intro 10963
mp 6367 2459 10964
intro 10965
gen 10966
mp 6339 6344 10967
intro 10968
dne 10969
mp 6337 2459 10970
intro 10971
gen 10972
mp 6295 6314 10973
intro 10974
dne 10975
mp 6288 2459 10976
intro 10977
gen 10978
mp 6260 6265 10979
intro 10980
dne 10981
mp 6231 2459 10982
intro 10983
gen 10984
mp 6100 2459 10985
intro 10986
dne 10987
mp 6208 2459 10988
intro 10989
gen 10990
mp 6103 6186 10991
intro 10992
dne 10993
intro 10994
intro 10995
intro 10996
intro 10997
gen 10998
gen 10999
gen 11000
gen 11001
gen 11002
intro 11003
gen 11004
mp 5589 6033 11005
intro 11006
gen 11007
gen 11008
gen 11009
gen 11010
gen 11011
mp 2345 5451 11012
intro 11013
* 1909 5
+ 1914 11015
* 132 117
* 1909 1
+ 11017 11018
= 11016 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
* 260 132
* 267 132
* 11028 5
+ 11027 11029
* 283 132
* 11028 1
+ 11031 11032
= 11030 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
* 1909 17
+ 1914 11041
= 11042 11019
imp 11043 89
all 11044
imp 11045 89
spec 11038 5 2459
spec 11044 1 2459
= 11042 1
* 1934 17
+ 283 1913
* 11051 117
= 11052 1
* 1935 17
+ 132 1996
* 11055 117
= 11056 1
* 17 283
* 1 11058
+ 11059 2049
+ 11017 11015
= 1 11061
= 11061 1
+ 2049 11059
* 117 132
+ 11065 1
+ 1 11065
= 11066 11067
spec 15 2049 2459
spec 11068 11059 11069
+ 2049 2102
+ 11065 11015
= 11072 11066
= 11015 1
* 11058 1
* 117 260
* 11076 5
= 11077 1
* 17 4842
* 117 1312
= 11080 1
* 1 17
* 11082 283
* 1531 1
* 5 391
= 11084 11085
spec 85 17 4847
spec 11086 283 11087
* 70 283
* 153 260
= 11090 1693
= 391 1454
spec 66 17 2459
spec 11092 1 11093
refl 11089
law 11095
subst 11091 70 11082 11094 11096
= 1 11090
* 153 1
* 117 59
= 11099 11100
* 2068 1
* 132 59
= 11102 11103
all 11104
spec 86 17 2459
spec 11105 1 11106
spec 11101 283 11107
subst 11098 11089 11079 11108 11096
subst 11081 11089 11083 11097 11109
subst 11081 11083 11059 11088 11110
* 17 1690
* 117 1996
= 11113 391
refl 11112
law 11115
subst 11114 1690 4842 4853 11116
* 11076 1
* 117 1998
= 11118 11119
spec 11105 283 11106
spec 11120 1 11121
subst 11078 11112 11079 11117 11122
subst 11078 11079 11059 11111 11123
= 11015 64
spec 4851 17 4852
refl 2102
law 11127
subst 11125 2099 11058 11126 11128
subst 11074 11075 11059 11124 11129
refl 11071
law 11131
subst 11073 2102 11059 11130 11132
+ 1 11015
= 11061 11134
spec 4986 17 4987
refl 2103
law 11137
subst 11135 500 2049 11136 11138
subst 11063 11071 11064 11133 11139
subst 11063 11064 11060 11070 11140
subst 11062 2103 11060 11141 11138
+ 4842 117
* 11143 17
+ 1312 132
* 11145 117
= 11146 1
* 4842 17
+ 11148 500
* 1312 117
+ 11150 11017
= 11151 1
+ 11059 500
* 5 11076
+ 11154 11017
+ 11154 1
= 11155 11156
refl 11153
law 11158
subst 11157 500 2049 11136 11159
+ 1 11017
= 11151 11161
= 11150 1
* 1 2099
* 5 1909
= 11165 59
refl 11164
law 11167
subst 11166 2099 11058 11126 11168
spec 4846 17 4848
subst 11163 11164 11059 11169 11170
refl 11149
law 11172
subst 11162 11148 11059 11171 11173
subst 11152 11153 11060 11160 11174
* 11145 1
+ 4844 2063
= 11176 11177
* 17 267
+ 11179 5
* 11180 1
* 11179 1
+ 11182 59
= 11181 11183
all 11184
spec 80 4842 2459
spec 11185 117 11186
spec 11178 17 11187
subst 11147 11149 11060 11175 11188
= 11056 1454
= 11055 1
+ 117 4842
spec 5169 4842 5170
= 11055 133
refl 1935
law 11195
subst 11194 1690 4842 4853 11196
subst 11191 11192 11143 11193 11197
refl 11054
law 11199
subst 11190 1935 11143 11198 11200
subst 11057 11144 11060 11189 11201
subst 11057 11060 2103 11142 11202
= 11052 1454
refl 11050
law 11205
subst 11204 1934 1935 2459 11206
subst 11053 11054 2103 11203 11207
* 5 11058
+ 11209 2047
= 1 11052
+ 1100 132
* 11212 17
* 17 260
+ 11214 283
* 11215 117
= 11216 1
* 1100 17
+ 11218 151
* 11214 117
+ 11220 1914
= 11221 1
+ 11209 151
* 17 11076
+ 11224 1914
+ 11224 1
= 11225 11226
= 1690 4842
spec 66 132 2459
spec 11228 17 11229
refl 11223
law 11231
subst 11227 151 2047 11230 11232
+ 1 1914
= 11221 11234
= 11220 1
* 5 2099
* 17 1909
= 11238 70
refl 11237
law 11240
subst 11239 2099 11058 11126 11241
* 11214 1
* 17 1998
= 11243 11244
all 11101
spec 86 5 2459
spec 11246 283 11247
spec 11245 17 11248
subst 11236 11237 11209 11242 11249
refl 11219
law 11251
subst 11235 11218 11209 11250 11252
subst 11222 11223 11210 11233 11253
* 11215 1
+ 11243 1690
= 11255 11256
* 117 267
+ 11258 5
* 11259 1
* 11258 1
+ 11261 59
= 11260 11262
all 11263
spec 80 1100 2459
spec 11264 132 11265
spec 11257 17 11266
subst 11217 11219 11210 11254 11267
= 11051 1
+ 132 1100
+ 1 283
= 2567 11271
spec 15 132 2459
spec 11272 1100 11273
= 11051 2567
spec 4851 5 4852
refl 1934
law 11277
subst 11275 1933 1100 11276 11278
subst 11269 11270 11212 11274 11279
subst 11204 1934 11212 11280 11206
subst 11053 11213 11210 11268 11281
subst 11211 11050 11210 11282 11206
+ 2047 11209
+ 1174 1
+ 1 1174
= 11285 11286
spec 15 2047 2459
spec 11287 11209 11288
+ 2047 2100
+ 1174 11041
= 11291 11285
= 11041 1
* 11058 5
* 11076 17
= 11295 1
* 17 1100
* 117 11214
= 11298 1
* 5 17
* 11300 283
* 2049 1
* 17 391
= 11302 11303
spec 11246 17 11247
spec 11304 283 11305
* 69 283
* 500 260
= 11308 1693
spec 11092 5 11093
refl 11307
law 11311
subst 11309 69 11300 11310 11312
= 1 11308
* 500 1
* 117 70
= 11315 11316
spec 11105 5 11106
spec 11317 283 11318
subst 11314 11307 11297 11319 11312
subst 11299 11307 11301 11313 11320
subst 11299 11301 11209 11306 11321
* 17 1933
* 117 1913
= 11324 391
refl 11323
law 11326
subst 11325 1933 1100 11276 11327
spec 11120 5 11121
subst 11296 11323 11297 11328 11329
subst 11296 11297 11209 11322 11330
= 11041 11082
refl 2100
law 11333
subst 11332 2099 11058 11126 11334
subst 11293 11294 11209 11331 11335
refl 11290
law 11337
subst 11292 2100 11209 11336 11338
+ 1 11041
= 11042 11340
refl 2101
law 11342
subst 11341 151 2047 11230 11343
subst 11049 11290 11284 11339 11344
subst 11049 11284 11210 11289 11345
subst 11049 11210 11050 11283 11346
subst 11049 11050 2103 11208 11347
mp 2104 11048 11348
intro 11349
mp 11046 11047 11350
intro 11351
mp 11040 2459 11352
intro 11353
gen 11354
mp 1938 2459 11355
intro 11356
dne 11357
mp 11026 2459 11358
intro 11359
gen 11360
mp 1941 2459 11361
intro 11362
dne 11363
intro 11364
gen 11365
gen 11366
gen 11367
gen 11368
mp 2115 11014 11369
intro 11370
+ 0 2063
= 2069 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
all 11377
imp 11378 89
* 117 0
+ 17 11380
= 11381 2088
imp 11382 89
all 11383
imp 11384 89
spec 11377 0 2459
+ 5 9556
+ 0 70
= 11387 11388
spec 11383 1 2459
= 11381 1
= 153 1
+ 0 153
= 1 11393
= 11393 1
+ 0 11082
spec 3 11082 2459
= 11393 2
refl 11388
law 11399
subst 11398 70 11082 11094 11400
subst 11395 11396 11082 11397 11401
subst 11394 11388 11082 11402 11400
subst 11392 11082 11388 11403 11094
= 1 153
refl 70
law 11406
subst 11405 70 5 2459 11407
subst 1766 70 11388 11404 11408
= 11381 25
mul0 17
law 11411
refl 11387
law 11413
subst 11410 9556 0 11412 11414
subst 11391 10660 5 10666 11415
subst 11391 5 11388 11409 11416
mp 11389 11390 11417
intro 11418
mp 11385 11386 11419
intro 11420
mp 11379 2459 11421
intro 11422
gen 11423
mp 2086 2459 11424
intro 11425
dne 11426
intro 11427
gen 11428
gen 11429
mp 2098 11371 11430
intro 11431
+ 117 1998
= 11055 11433
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
+ 283 4865
+ 132 5392
= 11441 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
+ 260 296
* 295 1
+ 283 11451
= 11450 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
* 267 500
+ 283 11460
= 11461 11442
imp 11462 89
all 11463
imp 11464 89
spec 11457 69 2459
* 260 69
+ 132 11467
* 260 70
+ 117 11469
= 11468 11470
spec 11463 70 2459
= 11461 1
* 1913 5
+ 132 11474
* 5278 17
+ 283 11476
= 11477 1
* 1913 1
+ 117 11479
* 5278 5
+ 132 11481
= 11482 1
* 1 11214
+ 11484 117
* 267 153
+ 132 11486
= 1 11487
= 11487 1
+ 117 11484
spec 5169 11484 5170
= 11487 133
= 11486 1
* 260 11082
* 267 1531
= 11495 1
* 1 1913
* 5 5278
= 11498 59
* 1 267
= 5392 11500
spec 66 260 2459
spec 11501 17 11502
refl 11497
law 11504
subst 11499 1913 11214 11503 11505
* 1693 17
* 1136 1
* 5 5392
= 11508 11509
spec 85 260 4847
spec 11510 17 11511
* 1998 17
* 4865 117
= 11514 1454
spec 11501 1 11502
refl 11513
law 11517
subst 11515 1998 1693 11516 11518
= 1 11514
* 296 1
* 295 59
= 11521 11522
all 11523
spec 86 260 2459
spec 11524 1 11525
spec 4868 17 11526
subst 11520 11513 11494 11527 11518
subst 11496 11513 11507 11519 11528
subst 11496 11507 11497 11512 11529
subst 11496 11497 11484 11506 11530
= 11486 5392
refl 11469
law 11533
subst 11532 70 11082 11094 11534
subst 11493 11494 11484 11531 11535
refl 11470
law 11537
subst 11492 11469 11484 11536 11538
subst 11489 11490 11485 11491 11539
subst 11488 11470 11485 11540 11538
= 11482 133
= 11481 1
* 11258 5
= 11544 1
* 17 1693
* 117 1136
= 11547 1
* 11082 260
spec 11086 260 11087
* 70 260
* 153 267
= 11552 11500
refl 11551
law 11554
subst 11553 70 11082 11094 11555
= 1 11552
spec 11101 260 11107
subst 11557 11551 11546 11558 11555
subst 11548 11551 11549 11556 11559
subst 11548 11549 11484 11550 11560
* 117 4865
= 11562 391
refl 11244
law 11564
subst 11563 1998 1693 11516 11565
* 117 5392
= 11261 11567
spec 11105 260 11106
spec 11568 1 11569
subst 11545 11244 11546 11566 11570
subst 11545 11546 11484 11561 11571
= 11481 64
refl 11479
law 11574
subst 11573 1913 11214 11503 11575
subst 11543 11243 11484 11572 11576
refl 11480
law 11578
subst 11542 11479 11484 11577 11579
subst 11483 11490 11485 11491 11580
subst 11483 11485 11470 11541 11581
+ 132 64
= 11055 11583
= 1 5278
refl 1913
law 11586
subst 11585 1913 283 2459 11587
subst 11584 283 1913 11588 11196
subst 11191 11480 11470 11582 11589
subst 11269 1935 11470 11590 2459
+ 283 11082
= 11477 11592
refl 11475
law 11594
subst 11593 1913 283 2459 11595
subst 11478 1934 11470 11591 11596
* 5 11214
+ 11598 132
= 1 11477
+ 132 11598
spec 11272 11598 11273
= 11477 2567
= 11476 1
* 11214 5
* 11258 17
= 11606 1
* 17 1312
* 117 11179
= 11609 1
* 11300 260
spec 11304 260 11305
* 69 260
* 500 267
= 11614 11500
refl 11613
law 11616
subst 11615 69 11300 11310 11617
= 1 11614
spec 11317 260 11318
subst 11619 11613 11608 11620 11617
subst 11610 11613 11611 11618 11621
subst 11610 11611 11598 11612 11622
* 17 1996
* 117 2316
= 11625 391
spec 11501 5 11502
refl 11624
law 11628
subst 11626 1996 1312 11627 11629
spec 11568 5 11569
subst 11607 11624 11608 11630 11631
subst 11607 11608 11598 11623 11632
= 11476 11082
refl 11474
law 11635
subst 11634 1913 11214 11503 11636
subst 11604 11605 11598 11633 11637
subst 11603 11474 11598 11638 11595
subst 11478 11601 11599 11602 11639
subst 11600 11475 11599 11640 11595
= 11461 2567
= 11460 1
* 260 11300
* 267 2049
= 11645 1
* 5 1913
* 17 5278
= 11648 70
refl 11647
law 11650
subst 11649 1913 11214 11503 11651
* 1312 17
* 17 5392
= 11182 11654
spec 11246 260 11247
spec 11655 17 11656
* 1996 17
* 2316 117
= 11659 1454
refl 11658
law 11661
subst 11660 1996 1312 11627 11662
= 1 11659
* 2316 1
* 267 70
= 11665 11666
spec 11524 5 11525
spec 11667 17 11668
subst 11664 11658 11644 11669 11662
subst 11646 11658 11653 11663 11670
subst 11646 11653 11647 11657 11671
subst 11646 11647 11598 11652 11672
= 11460 5392
refl 11467
law 11675
subst 11674 69 11300 11310 11676
subst 11643 11644 11598 11673 11677
refl 11468
law 11679
subst 11642 11467 11598 11678 11680
subst 11473 11601 11599 11602 11681
subst 11473 11599 11475 11641 11682
subst 11473 11475 11470 11597 11683
mp 11471 11472 11684
intro 11685
mp 11465 11466 11686
intro 11687
mp 11459 2459 11688
intro 11689
gen 11690
mp 1938 2459 11691
intro 11692
dne 11693
mp 11449 2459 11694
intro 11695
gen 11696
mp 1941 2459 11697
intro 11698
dne 11699
mp 11440 2459 11700
intro 11701
gen 11702
mp 2066 2459 11703
intro 11704
dne 11705
intro 11706
intro 11707
gen 11708
gen 11709
gen 11710
gen 11711
mp 2083 11432 11712
intro 11713
+ 1174 1996
+ 11065 1998
= 11715 11716
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
all 11721
imp 11722 89
* 132 260
+ 11724 4865
* 132 283
+ 11726 5392
= 11725 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
* 260 500
+ 1174 11735
= 11736 11716
imp 11737 89
all 11738
imp 11739 89
spec 11732 69 2459
* 283 69
+ 2047 11742
* 283 70
+ 2049 11744
= 11743 11745
spec 11738 70 2459
= 11736 1
* 17 1934
* 117 11051
= 11750 1
* 17 1935
* 117 11055
= 11753 1
* 260 153
+ 11065 11755
= 1 11756
= 11756 1
= 11756 11066
= 11755 1
* 283 11082
* 260 1531
= 11762 1
* 1690 17
* 1996 117
= 11765 1454
refl 11764
law 11767
subst 11766 1690 4842 4853 11768
= 1 11765
spec 4864 17 4871
subst 11770 11764 11761 11771 11768
subst 11763 11764 11148 11769 11772
subst 11763 11148 11164 11170 11773
subst 11763 11164 11059 11169 11774
= 11755 1998
refl 11744
law 11777
subst 11776 70 11082 11094 11778
subst 11760 11761 11059 11775 11779
refl 11745
law 11781
subst 11759 11744 11059 11780 11782
subst 11758 11064 11060 11070 11783
subst 11757 11745 11060 11784 11782
* 17 11143
* 117 11145
= 11787 1
+ 11079 2049
+ 11080 11065
= 11790 11067
refl 11789
law 11792
subst 11791 11079 11059 11111 11793
+ 1312 1
* 117 11795
+ 11080 391
= 11796 11797
* 132 8
+ 2068 2063
= 11799 11800
all 11801
spec 74 17 2459
spec 11802 4842 11803
spec 11798 117 11804
subst 11788 11789 11060 11794 11805
= 11753 391
refl 11752
law 11808
subst 11807 1935 11143 11198 11809
subst 11754 11786 11060 11806 11810
subst 11754 11060 11745 11785 11811
= 11750 391
refl 11749
law 11814
subst 11813 1934 1935 2459 11815
subst 11751 11752 11745 11812 11816
= 1 11750
* 17 11212
* 117 11215
= 11820 1
+ 11297 2047
+ 11298 1174
= 11823 11286
refl 11822
law 11825
subst 11824 11297 11209 11322 11826
+ 11214 1
* 117 11828
+ 11298 391
= 11829 11830
spec 11802 1100 11803
spec 11831 132 11832
subst 11821 11822 11210 11827 11833
subst 11813 1934 11212 11280 11815
subst 11751 11819 11210 11834 11835
subst 11818 11749 11210 11836 11815
= 11736 11285
= 11735 1
* 283 11300
* 260 2049
= 11841 1
* 1933 17
* 1913 117
= 11844 1454
refl 11843
law 11846
subst 11845 1933 1100 11276 11847
= 1 11844
= 11479 11469
spec 4869 5 4870
spec 11850 17 11851
subst 11849 11843 11840 11852 11847
subst 11842 11843 11218 11848 11853
subst 11842 11218 11237 11249 11854
subst 11842 11237 11209 11242 11855
= 11735 1998
refl 11742
law 11858
subst 11857 69 11300 11310 11859
subst 11839 11840 11209 11856 11860
refl 11743
law 11862
subst 11838 11742 11209 11861 11863
subst 11748 11284 11210 11289 11864
subst 11748 11210 11749 11837 11865
subst 11748 11749 11745 11817 11866
mp 11746 11747 11867
intro 11868
mp 11740 11741 11869
intro 11870
mp 11734 2459 11871
intro 11872
gen 11873
mp 1938 2459 11874
intro 11875
dne 11876
mp 11723 2459 11877
intro 11878
gen 11879
mp 1941 2459 11880
intro 11881
dne 11882
intro 11883
gen 11884
gen 11885
gen 11886
gen 11887
mp 2062 11714 11888
intro 11889
+ 1914 1996
+ 11017 1998
= 11891 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
all 11897
imp 11898 89
+ 11027 4865
+ 11031 5392
= 11900 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
+ 1914 11735
= 11909 11892
imp 11910 89
all 11911
imp 11912 89
spec 11906 69 2459
+ 151 11742
+ 500 11744
= 11915 11916
spec 11911 70 2459
= 11909 1
+ 11017 11755
= 1 11920
= 11920 1
+ 1 11755
= 11920 11923
refl 11916
law 11925
subst 11924 500 2049 11136 11926
subst 11922 11745 11064 11783 11927
subst 11922 11064 11060 11070 11928
subst 11921 11916 11060 11929 11926
subst 11057 11060 11916 11930 11202
subst 11053 11054 11916 11931 11207
+ 1 11735
= 11909 11933
refl 11915
law 11935
subst 11934 151 2047 11230 11936
subst 11919 11743 11284 11864 11937
subst 11919 11284 11210 11289 11938
subst 11919 11210 11050 11283 11939
subst 11919 11050 11916 11932 11940
mp 11917 11918 11941
intro 11942
mp 11913 11914 11943
intro 11944
mp 11908 2459 11945
intro 11946
gen 11947
mp 1938 2459 11948
intro 11949
dne 11950
mp 11899 2459 11951
intro 11952
gen 11953
mp 1941 2459 11954
intro 11955
dne 11956
intro 11957
gen 11958
gen 11959
gen 11960
gen 11961
mp 2046 11890 11962
intro 11963
+ 5069 1996
= 11965 2018
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
+ 5069 1998
= 2017 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
+ 260 132
+ 11981 4865
+ 5129 5392
= 11982 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
+ 5129 4865
+ 17 5392
= 11991 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
= 11982 11992
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 11999 12006
imp 11990 12007
+ 267 283
+ 12009 296
+ 117 11451
= 12010 12011
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
all 12016
imp 12017 89
+ 117 296
+ 17 11451
= 12019 12020
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
= 12010 12020
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12027 12034
imp 12018 12035
all 12036
* 293 5
+ 132 12038
* 293 1
+ 117 12040
= 12039 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
+ 117 12038
+ 17 12040
= 12049 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
= 12039 12050
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
imp 12057 12064
imp 12048 12065
all 12066
all 12067
spec 1963 132 2459
spec 12068 140 12069
spec 12037 18 12070
spec 12008 25 12071
+ 260 4865
+ 283 5392
= 12073 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
+ 260 17
+ 12082 4865
+ 283 17
+ 12084 5392
= 12083 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
imp 12081 12092
+ 267 296
= 12094 12011
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
all 12099
imp 12100 89
+ 267 17
+ 12102 296
+ 1966 11451
= 12103 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12101 12111
all 12112
+ 138 12038
+ 1966 12040
= 12114 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
all 12120
imp 12121 89
imp 12048 12122
all 12123
all 12124
spec 1978 132 2459
spec 12125 117 12126
spec 12113 17 12127
spec 12093 5 12128
mp 2006 12129 2459
mp 11980 12072 12130
+ 132 4865
+ 117 5392
= 12132 12133
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
+ 1980 4865
+ 1982 5392
= 12141 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
all 12147
imp 12148 89
imp 12140 12149
+ 283 296
= 12151 12011
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
+ 17 283
+ 12159 296
+ 1982 11451
= 12160 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
all 12166
imp 12167 89
imp 12158 12168
all 12169
+ 1980 12038
+ 1982 12040
= 12171 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
all 12177
imp 12178 89
imp 12048 12179
all 12180
all 12181
spec 1994 132 2459
spec 12182 5 12183
spec 12170 1 12184
spec 12150 17 12185
mp 2015 12186 2459
mp 11972 12131 12187
intro 12188
intro 12189
gen 12190
gen 12191
gen 12192
gen 12193
gen 12194
mp 2032 11964 12195
intro 12196
+ 117 283
+ 12198 1996
+ 5087 1998
= 12199 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
+ 132 260
+ 12208 4865
+ 5127 5392
= 12209 12210
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
+ 12198 1913
= 12218 12200
imp 12219 89
all 12220
imp 12221 89
spec 12215 5 2459
spec 12220 1 2459
= 12218 1
+ 17 1934
+ 117 11051
= 12227 1
+ 17 1935
+ 117 11055
= 12230 1
+ 4842 1982
+ 5087 1996
= 1 12233
= 12233 1
+ 1982 4842
+ 5087 1312
= 12237 1
+ 17 11143
+ 117 11795
+ 1312 118
= 12240 12241
+ 132 8
+ 5 133
= 12243 12244
all 12245
spec 34 17 2459
spec 12246 4842 12247
spec 12242 117 12248
+ 17 11192
+ 132 1312
+ 117 12251
= 12252 118
refl 12250
law 12254
subst 12253 11192 11143 11193 12255
+ 117 133
= 5088 12257
= 5094 12243
all 12259
spec 23 17 2459
spec 12260 117 12261
spec 12258 4842 12262
subst 12238 12250 12239 12256 12263
subst 12238 12239 12232 12249 12264
= 12233 5088
refl 1983
law 12267
subst 12266 1690 4842 4853 12268
subst 12235 12236 12232 12265 12269
subst 12234 1983 12232 12270 12268
= 12230 118
refl 12229
law 12273
subst 12272 1935 11143 11198 12274
subst 12231 12239 12232 12249 12275
subst 12231 12232 1983 12271 12276
= 12227 118
refl 12226
law 12279
subst 12278 1934 1935 2459 12280
subst 12228 12229 1983 12277 12281
+ 1100 1980
= 1 12227
+ 17 11212
+ 117 11828
+ 11214 118
= 12286 12287
spec 12246 1100 12247
spec 12288 132 12289
subst 12278 1934 11212 11280 12280
subst 12228 12285 12283 12290 12291
subst 12284 12226 12283 12292 12280
+ 1980 1100
+ 12198 11214
= 12295 1
+ 17 11270
+ 283 11214
+ 117 12298
= 12299 118
refl 12297
law 12301
subst 12300 11270 11212 11274 12302
+ 12198 1
+ 117 2567
= 12304 12305
spec 12260 132 12261
spec 12306 1100 12307
subst 12296 12297 12285 12303 12308
subst 12296 12285 12283 12290 12309
= 12218 12304
refl 1981
law 12312
subst 12311 1933 1100 11276 12313
subst 12225 12294 12283 12310 12314
subst 12225 12283 12226 12293 12315
subst 12225 12226 1983 12282 12316
mp 1984 12224 12317
intro 12318
mp 12222 12223 12319
intro 12320
mp 12217 2459 12321
intro 12322
gen 12323
mp 1938 2459 12324
intro 12325
dne 12326
mp 12207 2459 12327
intro 12328
gen 12329
mp 1941 2459 12330
intro 12331
dne 12332
intro 12333
gen 12334
gen 12335
gen 12336
gen 12337
mp 1995 12197 12338
intro 12339
+ 2016 1913
= 12341 11973
imp 12342 89
all 12343
imp 12344 89
spec 11988 5 2459
spec 12343 1 2459
= 12341 1
+ 1934 17
+ 11051 117
= 12350 1
+ 1935 17
+ 11055 117
= 12353 1
= 1 11965
= 11965 1
= 11965 5363
refl 1967
law 12358
subst 12357 1966 1982 5171 12359
subst 12356 1983 12236 12269 12360
subst 12356 12236 12232 12265 12361
subst 12355 1967 12232 12362 12359
+ 11143 17
+ 11145 117
= 12365 1
+ 4842 1966
+ 1312 5069
= 12368 11795
refl 12367
law 12370
subst 12369 1966 1982 5171 12371
+ 11145 1
+ 1312 133
= 12373 12374
+ 11180 1
+ 11179 8
= 12376 12377
all 12378
spec 23 4842 2459
spec 12379 117 12380
spec 12375 17 12381
subst 12366 12367 12232 12372 12382
+ 1 117
= 12353 12384
refl 12352
law 12386
subst 12385 1935 11143 11198 12387
subst 12354 12364 12232 12383 12388
subst 12354 12232 1967 12363 12389
= 12350 12384
refl 12349
law 12392
subst 12391 1934 1935 2459 12393
subst 12351 12352 1967 12390 12394
= 1 12350
+ 11212 17
+ 11215 117
= 12398 1
+ 1100 138
+ 11214 2016
= 12401 11828
spec 11272 17 11273
refl 12400
law 12404
subst 12402 138 1980 12403 12405
+ 11215 1
+ 11214 2567
= 12407 12408
+ 11259 1
+ 11258 8
= 12410 12411
all 12412
spec 23 1100 2459
spec 12413 132 12414
spec 12409 17 12415
subst 12399 12400 12283 12406 12416
subst 12391 1934 11212 11280 12393
subst 12351 12397 12283 12417 12418
subst 12396 12349 12283 12419 12393
+ 1 1913
= 12341 12421
refl 1965
law 12423
subst 12422 138 1980 12403 12424
subst 12348 1981 12294 12314 12425
subst 12348 12294 12283 12310 12426
subst 12348 12283 12349 12420 12427
subst 12348 12349 1967 12395 12428
mp 1968 12347 12429
intro 12430
mp 12345 12346 12431
intro 12432
mp 11990 2459 12433
intro 12434
gen 12435
mp 1938 2459 12436
intro 12437
dne 12438
mp 11980 2459 12439
intro 12440
gen 12441
mp 1941 2459 12442
intro 12443
dne 12444
intro 12445
gen 12446
gen 12447
gen 12448
gen 12449
mp 1979 12340 12450
intro 12451
= 1997 11433
imp 12453 89
all 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
= 12073 11442
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
= 12094 11452
imp 12467 89
all 12468
imp 12469 89
imp 12470 89
all 12471
imp 12472 89
+ 295 12038
+ 260 12040
= 12474 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
all 12480
imp 12481 89
* 295 138
+ 267 12483
= 12484 11452
imp 12485 89
all 12486
imp 12487 89
spec 12480 140 2459
* 267 140
+ 260 12490
* 267 25
+ 132 12492
= 12491 12493
spec 12486 25 2459
= 12484 1
+ 260 5278
+ 12497 4865
* 295 132
+ 267 12499
+ 12500 3083
= 12501 1
+ 283 2316
+ 12503 4865
+ 260 2690
+ 12505 3083
= 12506 1
+ 11441 2316
+ 260 3083
+ 12509 2690
= 12510 1
+ 11442 2316
+ 12151 2690
= 12513 1
+ 11179 132
+ 11500 12515
* 295 140
+ 283 12517
= 1 12518
= 12518 1
+ 11500 11179
+ 132 12521
* 117 295
+ 1408 12523
+ 283 12524
= 12525 1
+ 132 11179
+ 11500 12527
+ 283 12523
+ 1408 12529
+ 1408 1
= 12530 12531
spec 11272 11179 11273
refl 12528
law 12534
subst 12532 12527 12515 12533 12535
+ 283 12531
+ 1408 2567
= 12537 12538
+ 260 8
+ 5 2277
= 12540 12541
all 12542
spec 34 132 2459
spec 12543 11500 12544
spec 12539 11179 12545
subst 12526 12528 12516 12536 12546
= 12518 2567
= 12517 1
* 267 42
+ 5 117
* 295 12551
= 12552 1
+ 5392 2316
+ 296 2690
= 12555 1
+ 11500 2316
+ 1408 2690
= 12558 12531
* 1 295
= 11451 12560
spec 66 267 2459
spec 12561 17 12562
refl 12557
law 12564
subst 12559 2316 11179 12563 12565
+ 1 2690
= 12555 12567
spec 12561 1 12562
refl 12554
law 12570
subst 12568 5392 11500 12569 12571
subst 12556 12557 12521 12566 12572
* 295 8
+ 296 11451
= 12574 12575
* 293 8
+ 12038 12040
= 12577 12578
all 12579
spec 74 267 2459
spec 12580 1 12581
spec 12576 17 12582
subst 12553 12554 12521 12573 12583
= 12517 11451
= 118 12384
spec 15 17 2459
spec 12586 1 12587
refl 12492
law 12589
subst 12585 25 42 12588 12590
subst 12549 12550 12521 12584 12591
refl 12493
law 12593
subst 12548 12492 12521 12592 12594
subst 12520 12522 12516 12547 12595
subst 12519 12493 12516 12596 12594
+ 11500 132
+ 12598 11179
+ 1408 283
+ 12600 12523
= 12601 1
+ 12600 1
= 12603 12538
+ 294 5
+ 12605 1
+ 294 8
= 12606 12607
all 12608
spec 23 11500 2459
spec 12609 132 12610
spec 12604 11179 12611
subst 12602 12528 12516 12536 12612
+ 12598 2316
+ 12600 2690
= 12615 12603
refl 12614
law 12617
subst 12616 2316 11179 12563 12618
= 12513 12567
= 12151 1
+ 132 11500
spec 11272 11500 11273
= 12151 2567
refl 11442
law 12625
subst 12624 5392 11500 12569 12626
subst 12621 12622 12598 12623 12627
refl 12512
law 12629
subst 12620 11442 12598 12628 12630
subst 12514 12614 12599 12619 12631
subst 12514 12599 12516 12613 12632
subst 12514 12516 12493 12597 12633
= 12510 12567
refl 12508
law 12636
subst 12635 11441 11442 2459 12637
subst 12511 12512 12493 12634 12638
+ 11179 283
+ 1136 12640
= 1 12510
+ 1136 283
+ 12643 11179
* 17 295
+ 12645 260
+ 12646 12523
= 12647 1
+ 283 11179
+ 1136 12649
+ 260 12523
+ 12645 12651
+ 12645 1
= 12652 12653
+ 1 260
= 2277 12655
spec 15 283 2459
spec 12656 11179 12657
refl 12650
law 12659
subst 12654 12649 12640 12658 12660
+ 12646 1
+ 12645 2277
= 12662 12663
* 117 293
+ 12665 5
+ 12666 1
+ 12665 8
= 12667 12668
all 12669
spec 23 1136 2459
spec 12670 283 12671
spec 12664 11179 12672
subst 12648 12650 12641 12661 12673
+ 12643 2316
+ 12646 2690
= 12676 12662
refl 12675
law 12678
subst 12677 2316 11179 12563 12679
= 12509 1
+ 283 1136
spec 12656 1136 12657
= 12509 2277
spec 12561 5 12562
refl 11441
law 12686
subst 12684 4865 1136 12685 12687
subst 12681 12682 12643 12683 12688
subst 12635 11441 12643 12689 12637
subst 12511 12675 12644 12680 12690
subst 12511 12644 12641 12674 12691
subst 12642 12508 12641 12692 12637
+ 12640 1136
+ 12523 260
+ 12695 12645
= 12696 1
+ 11179 12643
+ 12523 12653
+ 12523 1
+ 12645 12700
= 12699 12701
* 132 293
+ 12703 8
+ 12703 1
+ 5 12705
= 12704 12706
all 12707
spec 34 11179 2459
spec 12708 1136 12709
spec 12702 283 12710
+ 11179 12682
+ 260 12645
+ 12523 12713
= 12714 12700
refl 12712
law 12716
subst 12715 12682 12643 12683 12717
+ 12695 1
+ 12523 2277
= 12719 12720
+ 12703 5
+ 12722 1
= 12723 12704
all 12724
spec 23 11179 2459
spec 12725 283 12726
spec 12721 1136 12727
subst 12697 12712 12698 12718 12728
subst 12697 12698 12641 12711 12729
+ 12640 4865
+ 12695 3083
= 12732 12719
refl 12731
law 12734
subst 12733 4865 1136 12685 12735
+ 1 3083
= 12506 12737
= 12505 1
= 12505 2277
refl 12503
law 12741
subst 12740 2316 11179 12563 12742
subst 12739 12649 12640 12658 12743
refl 12504
law 12745
subst 12738 12503 12640 12744 12746
subst 12507 12731 12694 12736 12747
subst 12507 12694 12641 12730 12748
subst 12507 12641 12508 12693 12749
subst 12507 12508 12493 12639 12750
= 12501 12737
refl 12498
law 12753
subst 12752 12497 12503 2459 12754
subst 12502 12504 12493 12751 12755
+ 11258 260
+ 1136 12757
= 1 12501
+ 12757 1136
* 132 295
+ 12761 267
+ 12762 12645
= 12763 1
+ 1136 260
+ 11258 12765
+ 12761 12653
+ 12761 1
+ 12645 12768
= 12767 12769
+ 1026 8
+ 1026 1
+ 5 12772
= 12771 12773
all 12774
spec 34 11258 2459
spec 12775 1136 12776
spec 12770 260 12777
+ 260 1136
+ 11258 12779
+ 267 12645
+ 12761 12781
= 12782 12768
= 3050 10158
spec 15 260 2459
spec 12784 1136 12785
refl 12780
law 12787
subst 12783 12779 12765 12786 12788
+ 12762 1
+ 12761 3050
= 12790 12791
+ 1026 5
+ 12793 1
= 12794 12771
all 12795
spec 23 11258 2459
spec 12796 260 12797
spec 12792 1136 12798
subst 12764 12780 12766 12789 12799
subst 12764 12766 12758 12778 12800
+ 12757 4865
+ 12762 3083
= 12803 12790
refl 12802
law 12805
subst 12804 4865 1136 12685 12806
= 12500 1
+ 260 11258
spec 12784 11258 12785
= 12500 3050
spec 12561 117 12562
refl 12497
law 12813
subst 12811 5278 11258 12812 12814
subst 12808 12809 12757 12810 12815
subst 12752 12497 12757 12816 12754
subst 12502 12802 12760 12807 12817
subst 12502 12760 12758 12801 12818
subst 12759 12498 12758 12819 12754
+ 1136 11258
+ 260 12821
+ 12645 12761
+ 267 12823
= 12824 1
+ 1136 12809
+ 267 12761
+ 12645 12827
= 12828 12653
refl 12826
law 12830
subst 12829 12809 12757 12810 12831
+ 267 12653
+ 12645 3050
= 12833 12834
+ 295 8
+ 5 3262
= 12836 12837
all 12838
spec 34 260 2459
spec 12839 1136 12840
spec 12835 11258 12841
subst 12825 12826 12758 12832 12842
= 12484 3050
= 12483 1
* 267 12551
* 295 1980
= 12847 1
+ 4865 5278
+ 3083 12499
= 12850 1
+ 1136 5278
+ 12645 12499
= 12853 12653
refl 12852
law 12855
subst 12854 5278 11258 12812 12856
+ 1 12499
= 12850 12858
refl 12849
law 12860
subst 12859 4865 1136 12685 12861
subst 12851 12852 12821 12857 12862
* 295 25
+ 3083 11451
= 12864 12865
spec 12580 5 12581
spec 12866 117 12867
subst 12848 12849 12821 12863 12868
= 12483 11451
spec 5169 5 5170
refl 12490
law 12872
subst 12870 140 12551 12871 12873
subst 12845 12846 12821 12869 12874
refl 12491
law 12876
subst 12844 12490 12821 12875 12877
subst 12496 12822 12758 12843 12878
subst 12496 12758 12498 12820 12879
subst 12496 12498 12493 12756 12880
mp 12494 12495 12881
intro 12882
mp 12488 12489 12883
intro 12884
mp 12482 2459 12885
intro 12886
gen 12887
mp 11445 2459 12888
intro 12889
dne 12890
mp 12473 2459 12891
intro 12892
gen 12893
mp 11448 2459 12894
intro 12895
dne 12896
mp 12466 2459 12897
intro 12898
gen 12899
mp 1938 2459 12900
intro 12901
dne 12902
mp 12459 2459 12903
intro 12904
gen 12905
mp 1941 2459 12906
intro 12907
dne 12908
intro 12909
intro 12910
gen 12911
gen 12912
gen 12913
gen 12914
mp 1964 12452 12915
intro 12916
= 255 3361
imp 12918 89
all 12919
imp 12920 89
imp 12921 1818
all 12922
all 12923
all 12924
s 1635
* 12926 117
s 12927
= 1715 12928
imp 12929 89
all 12930
imp 12931 89
* 1 12928
+ 12933 295
= 132 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 12932 12939
imp 12940 89
* 12926 5
s 12942
= 1728 12943
imp 12944 89
all 12945
imp 12946 89
* 1 12943
+ 12948 267
= 17 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12947 12954
imp 12955 89
imp 12956 89
imp 12941 12957
imp 12958 89
imp 12959 89
imp 12925 12960
imp 12961 89
imp 12962 89
imp 253 12963
imp 12964 89
imp 12965 89
imp 237 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
all 12975
imp 12976 89
imp 12977 89
all 12978
imp 12979 89
+ 1843 3361
= 255 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 1818
all 12986
all 12987
all 12988
+ 894 1635
s 12990
* 12991 117
s 12992
= 939 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 260
= 132 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
* 12991 5
s 13007
= 956 13008
imp 13009 89
all 13010
imp 13011 89
* 1 13008
+ 13013 283
= 17 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13012 13019
imp 13020 89
imp 13021 89
imp 13006 13022
imp 13023 89
imp 13024 89
imp 12989 13025
imp 13026 89
imp 13027 89
imp 253 13028
imp 13029 89
imp 13030 89
imp 237 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 13045 1919
imp 12980 13046
all 13047
all 13048
all 13049
all 13050
imp 1925 13051
all 13052
* 17 1781
+ 13054 8431
s 13055
+ 13056 1
= 13057 302
imp 13058 89
all 13059
imp 13060 89
+ 307 13055
= 267 13062
imp 13063 89
all 13064
imp 13065 89
imp 13066 89
imp 13061 13067
imp 13068 89
+ 17 3855
s 13070
+ 13071 1
= 13072 321
imp 13073 89
all 13074
imp 13075 89
+ 326 13070
= 283 13077
imp 13078 89
all 13079
imp 13080 89
imp 13081 89
imp 13076 13082
imp 13083 89
imp 13084 89
imp 13069 13085
imp 13086 89
imp 292 13087
imp 276 13088
imp 259 13089
all 13090
all 13091
all 13092
= 1715 224
imp 13094 89
all 13095
imp 13096 89
+ 229 295
= 132 13098
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 13097 13103
imp 13104 89
= 1728 240
imp 13106 89
all 13107
imp 13108 89
+ 245 267
= 17 13110
imp 13111 89
all 13112
imp 13113 89
imp 13114 89
imp 13109 13115
imp 13116 89
imp 13117 89
imp 13105 13118
imp 13119 89
imp 13120 89
imp 13093 13121
imp 13122 89
imp 13123 89
imp 253 13124
imp 13125 89
imp 13126 89
imp 237 13127
imp 13128 89
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
all 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
+ 1591 0
= 255 13142
imp 13143 89
all 13144
imp 13145 89
imp 13146 13089
all 13147
all 13148
all 13149
* 8454 117
s 13151
= 939 13152
imp 13153 89
all 13154
imp 13155 89
* 1 13152
+ 13157 260
= 132 13158
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
imp 13156 13163
imp 13164 89
* 8454 5
s 13166
= 956 13167
imp 13168 89
all 13169
imp 13170 89
* 1 13167
+ 13172 283
= 17 13173
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 13171 13178
imp 13179 89
imp 13180 89
imp 13165 13181
imp 13182 89
imp 13183 89
imp 13150 13184
imp 13185 89
imp 13186 89
imp 253 13187
imp 13188 89
imp 13189 89
imp 237 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
all 13202
imp 13203 89
* 11028 17
+ 1914 13205
= 5 13206
+ 2099 11017
= 1 13208
imp 13209 89
imp 13207 13210
imp 13211 89
imp 13204 13212
imp 13141 13213
all 13214
all 13215
all 13216
all 13217
ind 1925
* 1006 117
+ 1998 13220
= 17 13221
= 1 132
= 117 51
imp 3055 89
imp 13224 13225
imp 5752 1280
imp 13227 89
imp 13228 89
imp 5740 13229
imp 13230 89
imp 13231 89
imp 253 13232
imp 13233 89
imp 13234 89
imp 237 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 13246 89
all 13247
imp 13248 89
imp 5733 197
imp 13250 89
imp 13249 13251
imp 5792 1283
imp 13253 89
imp 13254 89
imp 253 13255
imp 13256 89
imp 13257 89
imp 237 13258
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
imp 13269 89
all 13270
imp 13271 89
imp 13272 1306
all 13273
+ 3106 1215
s 13275
+ 13276 1
= 13277 302
imp 13278 89
all 13279
imp 13280 89
+ 307 13275
= 267 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 13281 13287
imp 13288 89
imp 13289 3139
imp 13290 89
imp 292 13291
imp 276 13292
imp 259 13293
all 13294
all 13295
all 13296
imp 13297 1283
imp 13298 89
imp 13299 89
imp 253 13300
imp 13301 89
imp 13302 89
imp 237 13303
imp 13304 89
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
imp 13317 1306
all 13318
all 13319
spec 1310 295 2459
spec 13320 267 13321
spec 13274 117 13322
spec 13252 17 13323
mp 13141 13324 2459
mp 13224 2459 2459
intro 13326
intro 13327
mp 13226 13325 13328
intro 13329
dne 13330
refl 117
law 13332
subst 13223 117 51 13331 13333
* 260 51
* 1006 1
+ 13335 13336
= 17 13337
mp 3055 2459 2459
intro 13339
intro 13340
mp 13226 13325 13341
intro 13342
dne 13343
subst 5075 17 0 13344 5077
* 283 51
* 11028 0
+ 13346 13347
* 1006 0
+ 13335 13349
= 1 13350
= 13350 1
+ 283 0
add0 283
law 13354
+ 283 13347
+ 260 13349
= 13357 2277
= 13349 1
* 132 267
* 13360 0
mul0 13360
law 13362
* 1 0
= 13349 13364
spec 12561 132 12562
refl 13347
law 13367
subst 13365 11028 13360 13366 13368
subst 13359 13361 0 13363 13369
refl 13356
law 13371
subst 13358 13347 0 13370 13372
+ 1 13349
= 13350 13374
spec 53 283 2459
refl 13348
law 13377
subst 13375 13346 283 13376 13378
subst 13352 13356 13353 13373 13379
subst 13352 13353 283 13355 13380
subst 13351 13348 283 13381 13378
= 5 283
imp 13223 89
imp 13383 13384
= 255 1591
imp 13386 89
all 13387
imp 13388 89
imp 13389 13089
all 13390
all 13391
all 13392
* 3148 117
s 13394
= 2955 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 889
= 132 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
= 2164 3441
imp 13409 89
all 13410
imp 13411 89
+ 3446 293
= 17 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13412 13418
imp 13419 89
imp 13420 89
imp 13408 13421
imp 13422 89
imp 13423 89
imp 13393 13424
imp 13425 89
imp 13426 89
imp 253 13427
imp 13428 89
imp 13429 89
imp 237 13430
imp 13431 89
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
= 939 13395
imp 13445 89
all 13446
imp 13447 89
+ 13400 260
= 132 13449
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 13448 13454
imp 13455 89
imp 13456 3455
imp 13457 89
imp 13458 89
imp 13393 13459
imp 13460 89
imp 13461 89
imp 253 13462
imp 13463 89
imp 13464 89
imp 237 13465
imp 13466 89
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
= 1728 4160
imp 13480 89
all 13481
imp 13482 89
+ 4165 267
= 132 13484
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 13483 13489
imp 13490 89
= 939 3657
imp 13492 89
all 13493
imp 13494 89
+ 3662 260
= 17 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
imp 13495 13501
imp 13502 89
imp 13503 89
imp 13491 13504
imp 13505 89
imp 13506 89
imp 4158 13507
imp 13508 89
imp 13509 89
imp 253 13510
imp 13511 89
imp 13512 89
imp 237 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
imp 13524 89
all 13525
imp 13526 89
imp 4173 3671
imp 13528 89
imp 13529 89
imp 4158 13530
imp 13531 89
imp 13532 89
imp 253 13533
imp 13534 89
imp 13535 89
imp 237 13536
imp 13537 89
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
= 17 260
imp 13551 192
imp 13552 89
imp 13550 13553
imp 13527 13554
= 1715 4219
imp 13556 89
all 13557
imp 13558 89
+ 4224 295
= 132 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13559 13565
imp 13566 89
= 1728 3875
imp 13568 89
all 13569
imp 13570 89
+ 3880 267
= 17 13572
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
imp 13571 13577
imp 13578 89
imp 13579 89
imp 13567 13580
imp 13581 89
imp 13582 89
imp 4217 13583
imp 13584 89
imp 13585 89
imp 253 13586
imp 13587 89
imp 13588 89
imp 237 13589
imp 13590 89
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
= 939 4219
imp 13604 89
all 13605
imp 13606 89
+ 4224 260
= 132 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 13607 13613
imp 13614 89
imp 13615 3889
imp 13616 89
imp 13617 89
imp 4217 13618
imp 13619 89
imp 13620 89
imp 253 13621
imp 13622 89
imp 13623 89
imp 237 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
all 13636
imp 13637 89
imp 13638 1769
imp 13603 13639
all 13640
= 2164 4424
imp 13642 89
all 13643
imp 13644 89
+ 4429 293
= 132 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13645 13651
imp 13652 89
= 1728 4439
imp 13654 89
all 13655
imp 13656 89
+ 4444 267
= 17 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
imp 13665 89
imp 13653 13666
imp 13667 89
imp 13668 89
imp 4421 13669
imp 13670 89
imp 13671 89
imp 253 13672
imp 13673 89
imp 13674 89
imp 237 13675
imp 13676 89
imp 13677 89
all 13678
imp 13679 89
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
= 132 5
imp 13690 1767
imp 13691 89
imp 4476 13692
imp 13689 13693
all 13694
all 13695
= 255 2121
imp 13697 89
all 13698
imp 13699 89
imp 13700 3356
all 13701
all 13702
all 13703
* 6386 117
s 13705
= 1715 13706
imp 13707 89
all 13708
imp 13709 89
* 1 13706
+ 13711 295
= 132 13712
imp 13713 89
all 13714
imp 13715 89
imp 13716 89
imp 13710 13717
imp 13718 89
imp 13719 8944
imp 13720 89
imp 13721 89
imp 13704 13722
imp 13723 89
imp 13724 89
imp 253 13725
imp 13726 89
imp 13727 89
imp 237 13728
imp 13729 89
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
all 13740
imp 13741 89
= 939 13706
imp 13743 89
all 13744
imp 13745 89
+ 13711 260
= 132 13747
imp 13748 89
all 13749
imp 13750 89
imp 13751 89
imp 13746 13752
imp 13753 89
= 956 6529
imp 13755 89
all 13756
imp 13757 89
+ 6534 283
= 17 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13758 13764
imp 13765 89
imp 13766 89
imp 13754 13767
imp 13768 89
imp 13769 89
imp 13704 13770
imp 13771 89
imp 13772 89
imp 253 13773
imp 13774 89
imp 13775 89
imp 237 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
all 13788
imp 13789 89
imp 13790 1769
imp 13742 13791
all 13792
all 13793
all 13794
imp 1590 3571
all 13796
all 13797
all 13798
imp 13799 1744
imp 13800 89
imp 13801 89
imp 253 13802
imp 13803 89
imp 13804 89
imp 237 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13799 1669
imp 13820 89
imp 13821 89
imp 253 13822
imp 13823 89
imp 13824 89
imp 237 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
all 13837
imp 13838 89
imp 13839 1769
imp 13819 13840
all 13841
all 13842
all 13843
all 13844
+ 3754 1594
s 13846
+ 13847 1
= 13848 302
imp 13849 89
all 13850
imp 13851 89
+ 307 13846
= 267 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13852 13858
imp 13859 89
imp 13860 3787
imp 13861 89
imp 292 13862
imp 276 13863
imp 1590 13864
all 13865
all 13866
all 13867
imp 13868 1744
imp 13869 89
imp 13870 89
imp 253 13871
imp 13872 89
imp 13873 89
imp 237 13874
imp 13875 89
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
all 13886
imp 13887 89
imp 13868 1669
imp 13889 89
imp 13890 89
imp 253 13891
imp 13892 89
imp 13893 89
imp 237 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
all 13906
imp 13907 89
imp 13908 1769
imp 13888 13909
all 13910
all 13911
all 13912
all 13913
all 13914
spec 1777 295 2459
spec 13915 267 13916
spec 13845 260 13917
spec 13795 5 13918
spec 13696 1 13919
spec 13641 283 13920
spec 13555 132 13921
imp 5911 1818
all 13923
all 13924
all 13925
= 1728 5917
imp 13927 89
all 13928
imp 13929 89
+ 5922 267
= 132 13931
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 13930 13936
imp 13937 89
= 939 1428
imp 13939 89
all 13940
imp 13941 89
+ 1433 260
= 17 13943
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 13942 13948
imp 13949 89
imp 13950 89
imp 13938 13951
imp 13952 89
imp 13953 89
imp 13926 13954
imp 13955 89
imp 13956 89
imp 253 13957
imp 13958 89
imp 13959 89
imp 237 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
+ 260 0
add0 260
law 13976
subst 13974 13975 260 13977 2459
mp 13479 13922 13978
mp 13444 13979 2459
mp 13383 2459 2459
intro 13981
intro 13982
mp 13385 13980 13983
intro 13984
dne 13985
subst 1766 283 13348 13382 13986
subst 13338 0 17 13345 13987
subst 13222 51 117 13334 13988
mp 13207 2459 13989
+ 1909 1690
= 5 13991
+ 1998 13346
= 5 13993
* 283 0
* 132 51
+ 13995 13996
* 260 0
+ 13998 13346
= 1 13999
= 13999 1
spec 3 132 2459
+ 0 13996
+ 0 13346
= 14004 2
spec 53 132 2459
refl 14003
law 14007
subst 14005 13996 132 14006 14008
+ 1 13346
= 13999 14010
mul0 283
law 14012
refl 13997
law 14014
subst 14011 13995 0 14013 14015
subst 14001 14003 5089 14009 14016
subst 14001 5089 132 14002 14017
subst 14000 13997 132 14018 14015
mp 13223 2459 2459
intro 14020
intro 14021
mp 13385 13980 14022
intro 14023
dne 14024
subst 109 132 13997 14019 14025
subst 13994 0 17 13345 14026
subst 13992 51 117 13334 14027
mp 13209 13990 14028
intro 14029
intro 14030
intro 14031
gen 14032
gen 14033
gen 14034
gen 14035
mp 13218 13219 14036
imp 13389 3143
all 14038
all 14039
all 14040
imp 14041 13459
imp 14042 89
imp 14043 89
imp 253 14044
imp 14045 89
imp 14046 89
imp 237 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
all 14059
imp 14060 89
+ 1231 9657
= 283 14062
+ 5 9867
= 132 14064
imp 14065 89
imp 14063 14066
imp 14067 89
imp 14068 89
imp 14061 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
= 255 3576
imp 14077 89
all 14078
imp 14079 89
imp 14080 2159
all 14081
all 14082
all 14083
s 996
* 14085 117
s 14086
= 2164 14087
imp 14088 89
all 14089
imp 14090 89
* 1 14087
+ 14092 293
= 132 14093
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 14091 14098
imp 14099 89
* 14085 5
s 14101
= 956 14102
imp 14103 89
all 14104
imp 14105 89
* 1 14102
+ 14107 283
= 17 14108
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 14106 14113
imp 14114 89
imp 14115 89
imp 14100 14116
imp 14117 89
imp 14118 89
imp 14084 14119
imp 14120 89
imp 14121 89
imp 253 14122
imp 14123 89
imp 14124 89
imp 237 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
imp 4154 3356
all 14140
all 14141
all 14142
= 939 4160
imp 14144 89
all 14145
imp 14146 89
+ 4165 260
= 132 14148
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 14147 14153
imp 14154 89
imp 14155 3671
imp 14156 89
imp 14157 89
imp 14143 14158
imp 14159 89
imp 14160 89
imp 253 14161
imp 14162 89
imp 14163 89
imp 237 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
imp 14175 89
all 14176
imp 14177 89
+ 913 9861
= 260 14179
+ 5 8523
= 17 14181
imp 14182 89
imp 14180 14183
imp 14184 89
imp 14185 89
imp 14178 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14139 14194
= 255 4422
imp 14196 89
all 14197
imp 14198 89
imp 14199 3143
all 14200
all 14201
all 14202
s 3148
* 14204 117
s 14205
= 939 14206
imp 14207 89
all 14208
imp 14209 89
* 1 14206
+ 14211 260
= 132 14212
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14210 14217
imp 14218 89
* 14204 5
s 14220
= 956 14221
imp 14222 89
all 14223
imp 14224 89
* 1 14221
+ 14226 283
= 17 14227
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14225 14232
imp 14233 89
imp 14234 89
imp 14219 14235
imp 14236 89
imp 14237 89
imp 14203 14238
imp 14239 89
imp 14240 89
imp 253 14241
imp 14242 89
imp 14243 89
imp 237 14244
imp 14245 89
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 4213 3571
all 14259
all 14260
all 14261
imp 14262 13618
imp 14263 89
imp 14264 89
imp 253 14265
imp 14266 89
imp 14267 89
imp 237 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
+ 3210 9836
= 117 14283
+ 5 10761
= 17 14285
imp 14286 89
imp 14284 14287
imp 14288 89
imp 14289 89
imp 14282 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 14258 14298
all 14299
imp 1000 3356
all 14301
all 14302
all 14303
imp 14304 1566
imp 14305 89
imp 14306 89
imp 253 14307
imp 14308 89
imp 14309 89
imp 237 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
imp 1590 3791
all 14325
all 14326
all 14327
imp 14328 1669
imp 14329 89
imp 14330 89
imp 253 14331
imp 14332 89
imp 14333 89
imp 237 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
+ 1610 10835
= 117 14349
+ 5 8391
= 17 14351
imp 14352 89
imp 14350 14353
imp 14354 89
imp 14355 89
imp 14348 14356
imp 14357 89
imp 14358 89
all 14359
imp 14360 89
imp 14361 89
all 14362
imp 14363 89
imp 14324 14364
all 14365
all 14366
imp 1000 4705
all 14368
all 14369
all 14370
imp 14371 1566
imp 14372 89
imp 14373 89
imp 253 14374
imp 14375 89
imp 14376 89
imp 237 14377
imp 14378 89
imp 14379 89
all 14380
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
+ 3973 1594
s 14392
+ 14393 1
= 14394 302
imp 14395 89
all 14396
imp 14397 89
+ 307 14392
= 267 14399
imp 14400 89
all 14401
imp 14402 89
imp 14403 89
imp 14398 14404
imp 14405 89
imp 14406 4006
imp 14407 89
imp 292 14408
imp 276 14409
imp 1590 14410
all 14411
all 14412
all 14413
imp 14414 1669
imp 14415 89
imp 14416 89
imp 253 14417
imp 14418 89
imp 14419 89
imp 237 14420
imp 14421 89
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
+ 3637 1690
= 117 14435
+ 5 8505
= 17 14437
imp 14438 89
imp 14436 14439
imp 14440 89
imp 14441 89
imp 14434 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
all 14448
imp 14449 89
imp 14391 14450
all 14451
all 14452
all 14453
spec 1712 293 2459
spec 14454 295 14455
spec 14367 132 14456
spec 14300 117 14457
spec 14195 17 14458
mp 12980 14459 2459
* 293 260
* 14461 117
+ 11028 14462
= 17 14463
+ 5278 11027
= 5 14465
imp 14466 89
imp 14464 14467
imp 14468 89
* 889 267
* 14470 132
+ 1006 14471
= 117 14472
* 267 283
+ 12499 14474
= 17 14475
imp 14476 89
imp 14473 14477
imp 14478 89
+ 3105 1781
= 255 14480
imp 14481 89
all 14482
imp 14483 89
imp 14484 3571
all 14485
all 14486
all 14487
+ 1781 1593
s 14489
* 14490 117
s 14491
= 939 14492
imp 14493 89
all 14494
imp 14495 89
* 1 14492
+ 14497 260
= 132 14498
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 14496 14503
imp 14504 89
* 14490 5
s 14506
= 956 14507
imp 14508 89
all 14509
imp 14510 89
* 1 14507
+ 14512 283
= 17 14513
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 14511 14518
imp 14519 89
imp 14520 89
imp 14505 14521
imp 14522 89
imp 14523 89
imp 14488 14524
imp 14525 89
imp 14526 89
imp 253 14527
imp 14528 89
imp 14529 89
imp 237 14530
imp 14531 89
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
= 283 14283
= 132 14285
imp 14546 89
imp 14545 14547
imp 14548 89
imp 14549 89
imp 14544 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
all 14556
+ 1779 1591
s 14558
= 255 14559
imp 14560 89
all 14561
imp 14562 89
imp 14563 3143
all 14564
all 14565
all 14566
+ 1591 896
s 14568
s 14569
* 14570 117
s 14571
= 1715 14572
imp 14573 89
all 14574
imp 14575 89
* 1 14572
+ 14577 295
= 132 14578
imp 14579 89
all 14580
imp 14581 89
imp 14582 89
imp 14576 14583
imp 14584 89
* 14570 5
s 14586
= 1728 14587
imp 14588 89
all 14589
imp 14590 89
* 1 14587
+ 14592 267
= 17 14593
imp 14594 89
all 14595
imp 14596 89
imp 14597 89
imp 14591 14598
imp 14599 89
imp 14600 89
imp 14585 14601
imp 14602 89
imp 14603 89
imp 14567 14604
imp 14605 89
imp 14606 89
imp 253 14607
imp 14608 89
imp 14609 89
imp 237 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
+ 2121 1843
s 14625
= 255 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 3356
all 14631
all 14632
all 14633
s 1844
s 14635
* 14636 117
s 14637
= 2164 14638
imp 14639 89
all 14640
imp 14641 89
* 1 14638
+ 14643 293
= 132 14644
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
imp 14642 14649
imp 14650 89
* 14636 5
s 14652
= 956 14653
imp 14654 89
all 14655
imp 14656 89
* 1 14653
+ 14658 283
= 17 14659
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 14657 14664
imp 14665 89
imp 14666 89
imp 14651 14667
imp 14668 89
imp 14669 89
imp 14634 14670
imp 14671 89
imp 14672 89
imp 253 14673
imp 14674 89
imp 14675 89
imp 237 14676
imp 14677 89
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
all 14685
imp 14686 89
imp 14687 89
all 14688
imp 14689 89
+ 3318 1779
= 255 14691
imp 14692 89
all 14693
imp 14694 89
imp 14695 3791
all 14696
all 14697
all 14698
* 14559 117
s 14700
= 939 14701
imp 14702 89
all 14703
imp 14704 89
* 1 14701
+ 14706 260
= 132 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
imp 14705 14712
imp 14713 89
* 14559 5
s 14715
= 956 14716
imp 14717 89
all 14718
imp 14719 89
* 1 14716
+ 14721 283
= 17 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14720 14727
imp 14728 89
imp 14729 89
imp 14714 14730
imp 14731 89
imp 14732 89
imp 14699 14733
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
= 260 14349
imp 14754 14353
imp 14755 89
imp 14756 89
imp 14753 14757
imp 14758 89
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14690 14765
s 14480
= 255 14767
imp 14768 89
all 14769
imp 14770 89
imp 14771 3571
all 14772
all 14773
all 14774
s 14490
* 14776 117
s 14777
= 939 14778
imp 14779 89
all 14780
imp 14781 89
* 1 14778
+ 14783 260
= 132 14784
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
imp 14782 14789
imp 14790 89
* 14776 5
s 14792
= 956 14793
imp 14794 89
all 14795
imp 14796 89
* 1 14793
+ 14798 283
= 17 14799
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
imp 14797 14804
imp 14805 89
imp 14806 89
imp 14791 14807
imp 14808 89
imp 14809 89
imp 14775 14810
imp 14811 89
imp 14812 89
imp 253 14813
imp 14814 89
imp 14815 89
imp 237 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 14821 89
all 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
+ 3533 2121
= 255 14831
imp 14832 89
all 14833
imp 14834 89
imp 14835 4010
all 14836
all 14837
all 14838
* 14626 117
s 14840
= 939 14841
imp 14842 89
all 14843
imp 14844 89
* 1 14841
+ 14846 260
= 132 14847
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 14845 14852
imp 14853 89
* 14626 5
s 14855
= 956 14856
imp 14857 89
all 14858
imp 14859 89
* 1 14856
+ 14861 283
= 17 14862
imp 14863 89
all 14864
imp 14865 89
imp 14866 89
imp 14860 14867
imp 14868 89
imp 14869 89
imp 14854 14870
imp 14871 89
imp 14872 89
imp 14839 14873
imp 14874 89
imp 14875 89
imp 253 14876
imp 14877 89
imp 14878 89
imp 237 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
all 14891
imp 14892 89
+ 3637 8390
= 117 14894
imp 14895 14439
imp 14896 89
imp 14897 89
imp 14893 14898
imp 14899 89
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 14830 14906
all 14907
imp 1000 3791
all 14909
all 14910
all 14911
imp 14912 1566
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
imp 1590 4299
all 14933
all 14934
all 14935
imp 14936 1669
imp 14937 89
imp 14938 89
imp 253 14939
imp 14940 89
imp 14941 89
imp 237 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
all 14954
imp 14955 89
+ 3855 8432
= 117 14957
* 1 1781
+ 5 14959
= 17 14960
imp 14961 89
imp 14958 14962
imp 14963 89
imp 14964 89
imp 14956 14965
imp 14966 89
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14932 14973
all 14974
all 14975
+ 293 260
+ 3973 897
s 14978
+ 14979 1
= 14980 302
imp 14981 89
all 14982
imp 14983 89
+ 307 14978
= 267 14985
imp 14986 89
all 14987
imp 14988 89
imp 14989 89
imp 14984 14990
imp 14991 89
imp 14992 4006
imp 14993 89
imp 292 14994
imp 276 14995
imp 1000 14996
all 14997
all 14998
all 14999
imp 15000 1566
imp 15001 89
imp 15002 89
imp 253 15003
imp 15004 89
imp 15005 89
imp 237 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
+ 4483 1594
s 15021
+ 15022 1
= 15023 302
imp 15024 89
all 15025
imp 15026 89
+ 307 15021
= 267 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 15027 15033
imp 15034 89
imp 15035 4516
imp 15036 89
imp 292 15037
imp 276 15038
imp 1590 15039
all 15040
all 15041
all 15042
imp 15043 1669
imp 15044 89
imp 15045 89
imp 253 15046
imp 15047 89
imp 15048 89
imp 237 15049
imp 15050 89
imp 15051 89
all 15052
imp 15053 89
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
+ 1798 1690
= 117 15064
* 1 1779
+ 5 15066
= 17 15067
imp 15068 89
imp 15065 15069
imp 15070 89
imp 15071 89
imp 15063 15072
imp 15073 89
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
all 15078
imp 15079 89
imp 15020 15080
all 15081
all 15082
all 15083
spec 1712 896 2459
spec 15084 889 15085
spec 14976 14977 15086
spec 14908 117 15087
spec 14766 17 15088
imp 5911 3356
all 15090
all 15091
all 15092
= 2164 5917
imp 15094 89
all 15095
imp 15096 89
+ 5922 293
= 132 15098
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 15097 15103
imp 15104 89
= 1715 1428
imp 15106 89
all 15107
imp 15108 89
+ 1433 295
= 17 15110
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 15109 15115
imp 15116 89
imp 15117 89
imp 15105 15118
imp 15119 89
imp 15120 89
imp 15093 15121
imp 15122 89
imp 15123 89
imp 253 15124
imp 15125 89
imp 15126 89
imp 237 15127
imp 15128 89
imp 15129 89
all 15130
imp 15131 89
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
all 15139
imp 15140 89
+ 293 938
s 14977
+ 889 940
= 15144 1
+ 260 293
+ 51 15146
+ 889 267
s 15148
= 1 15149
= 15149 1
+ 15146 51
+ 267 889
+ 15153 51
= 15154 1
+ 51 293
+ 260 15156
+ 267 238
+ 51 3050
= 15158 15159
spec 12839 51 12840
spec 15160 293 15161
+ 293 51
+ 260 15163
+ 267 8443
= 15165 3050
+ 1 889
= 3689 15167
spec 15 293 2459
spec 15168 51 15169
refl 15164
law 15171
subst 15166 15163 15156 15170 15172
+ 15153 1
+ 267 3689
= 15174 15175
+ 295 5
+ 15177 1
= 15178 12836
all 15179
spec 23 260 2459
spec 15180 293 15181
spec 15176 51 15182
subst 15155 15164 15157 15173 15183
subst 15155 15157 15147 15162 15184
s 15146
= 1 15154
+ 15146 0
s 15188
+ 15153 0
s 15190
= 15191 198
add0 15146
law 15193
refl 15189
law 15195
subst 15192 15188 15146 15194 15196
addS 15146 0
law 15198
subst 15155 15189 15186 15197 15199
refl 15152
law 15201
subst 15187 15152 15186 15200 15202
= 15149 198
spec 15168 260 15169
refl 15143
law 15206
subst 15204 14977 15146 15205 15207
subst 15151 15186 15152 15203 15208
subst 15151 15152 15147 15185 15209
subst 15150 15143 15147 15210 15207
+ 293 10156
+ 889 10170
= 15213 1
+ 51 14977
+ 51 15148
= 15216 238
refl 15215
law 15218
subst 15217 14977 15146 15205 15219
+ 889 238
+ 51 3689
= 15221 15222
+ 896 8
+ 5 3907
= 15224 15225
all 15226
spec 34 293 2459
spec 15227 51 15228
spec 15223 260 15229
subst 15214 15215 15147 15220 15230
= 15144 3689
= 940 1
+ 260 51
spec 12784 51 12785
+ 267 51
= 1 15236
= 15236 1
s 13975
+ 267 0
s 15240
= 15241 198
refl 15239
law 15243
subst 15242 13975 260 13977 15244
addS 260 0
law 15246
subst 15238 15239 938 15245 15247
refl 15234
law 15249
subst 15237 15234 938 15248 15250
subst 15233 15234 10156 15235 15251
refl 15142
law 15253
subst 15232 938 10156 15252 15254
subst 15145 15212 15147 15231 15255
subst 15145 15147 15143 15211 15256
subst 15141 15142 15143 15257 2459
mp 14624 15089 15258
* 896 295
* 15260 283
+ 14461 15261
= 132 15262
* 293 283
* 295 260
+ 15264 15265
= 117 15266
imp 15267 89
imp 15263 15268
imp 15269 89
* 894 293
* 15271 260
+ 14470 15272
= 283 15273
* 889 260
+ 15275 2382
= 132 15276
imp 15277 89
imp 15274 15278
imp 15279 89
* 2165 267
+ 15260 15281
= 1 15282
subst 10004 283 14283 2459 10200
+ 8391 1594
= 15285 15282
* 15271 17
+ 7824 15287
= 1 17
= 5 15288
+ 3508 7553
= 1 15291
imp 15292 89
imp 15290 15293
imp 14262 13583
imp 15295 89
imp 15296 89
imp 253 15297
imp 15298 89
imp 15299 89
imp 237 15300
imp 15301 89
imp 15302 89
all 15303
imp 15304 89
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
all 15312
imp 15313 89
imp 4417 3791
all 15315
all 15316
all 15317
= 1715 4439
imp 15319 89
all 15320
imp 15321 89
+ 4444 295
= 17 15323
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 15322 15328
imp 15329 89
imp 15330 89
imp 13653 15331
imp 15332 89
imp 15333 89
imp 15318 15334
imp 15335 89
imp 15336 89
imp 253 15337
imp 15338 89
imp 15339 89
imp 237 15340
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
all 15346
imp 15347 89
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
= 1728 14701
imp 15355 89
all 15356
imp 15357 89
+ 14706 267
= 132 15359
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 15358 15364
imp 15365 89
imp 15366 14730
imp 15367 89
imp 15368 89
imp 14699 15369
imp 15370 89
imp 15371 89
imp 253 15372
imp 15373 89
imp 15374 89
imp 237 15375
imp 15376 89
imp 15377 89
all 15378
imp 15379 89
imp 15380 89
all 15381
imp 15382 89
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
* 896 132
* 2165 117
+ 15390 15391
= 17 15392
* 889 132
+ 10532 15394
= 1 15395
imp 15396 89
imp 15393 15397
imp 15398 89
imp 15389 15399
imp 15354 15400
imp 13700 4010
all 15402
all 15403
all 15404
= 2955 13706
imp 15406 89
all 15407
imp 15408 89
+ 13711 889
= 132 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15409 15415
imp 15416 89
= 2164 6529
imp 15418 89
all 15419
imp 15420 89
+ 6534 293
= 17 15422
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 15421 15427
imp 15428 89
imp 15429 89
imp 15417 15430
imp 15431 89
imp 15432 89
imp 15405 15433
imp 15434 89
imp 15435 89
imp 253 15436
imp 15437 89
imp 15438 89
imp 237 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
* 894 283
* 8385 132
+ 15454 15455
= 5 15456
* 896 283
+ 10336 15458
= 1 15459
imp 15460 89
imp 15457 15461
imp 15462 89
imp 14893 15463
imp 15453 15464
all 15465
= 255 3105
imp 15467 89
all 15468
imp 15469 89
imp 15470 4299
all 15471
all 15472
all 15473
* 6467 117
s 15475
= 3149 15476
imp 15477 89
all 15478
imp 15479 89
* 1 15476
+ 15481 896
= 132 15482
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
imp 15480 15487
imp 15488 89
= 1728 9086
imp 15490 89
all 15491
imp 15492 89
+ 9091 267
= 17 15494
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 15493 15499
imp 15500 89
imp 15501 89
imp 15489 15502
imp 15503 89
imp 15504 89
imp 15474 15505
imp 15506 89
imp 15507 89
imp 253 15508
imp 15509 89
imp 15510 89
imp 237 15511
imp 15512 89
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
all 15517
imp 15518 89
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
all 15523
imp 15524 89
+ 3753 3105
= 255 15526
imp 15527 89
all 15528
imp 15529 89
imp 15530 4299
all 15531
all 15532
all 15533
* 14767 117
s 15535
= 939 15536
imp 15537 89
all 15538
imp 15539 89
* 1 15536
+ 15541 260
= 132 15542
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 15540 15547
imp 15548 89
* 14767 5
s 15550
= 956 15551
imp 15552 89
all 15553
imp 15554 89
* 1 15551
+ 15556 283
= 17 15557
imp 15558 89
all 15559
imp 15560 89
imp 15561 89
imp 15555 15562
imp 15563 89
imp 15564 89
imp 15549 15565
imp 15566 89
imp 15567 89
imp 15534 15568
imp 15569 89
imp 15570 89
imp 253 15571
imp 15572 89
imp 15573 89
imp 237 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
* 1593 260
* 6043 17
+ 15589 15590
= 5 15591
* 894 260
+ 8866 15593
= 1 15594
imp 15595 89
imp 15592 15596
imp 15597 89
imp 15588 15598
imp 15525 15599
all 15600
all 15601
= 255 3318
imp 15603 89
all 15604
imp 15605 89
imp 15606 4520
all 15607
all 15608
all 15609
* 6555 117
s 15611
= 1715 15612
imp 15613 89
all 15614
imp 15615 89
* 1 15612
+ 15617 295
= 132 15618
imp 15619 89
all 15620
imp 15621 89
imp 15622 89
imp 15616 15623
imp 15624 89
= 1728 9257
imp 15626 89
all 15627
imp 15628 89
+ 9262 267
= 17 15630
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 15629 15635
imp 15636 89
imp 15637 89
imp 15625 15638
imp 15639 89
imp 15640 89
imp 15610 15641
imp 15642 89
imp 15643 89
imp 253 15644
imp 15645 89
imp 15646 89
imp 237 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
all 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
+ 3972 3318
= 255 15662
imp 15663 89
all 15664
imp 15665 89
imp 15666 4520
all 15667
all 15668
all 15669
s 14691
* 15671 117
s 15672
= 939 15673
imp 15674 89
all 15675
imp 15676 89
* 1 15673
+ 15678 260
= 132 15679
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
imp 15677 15684
imp 15685 89
* 15671 5
s 15687
= 956 15688
imp 15689 89
all 15690
imp 15691 89
* 1 15688
+ 15693 283
= 17 15694
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 15692 15699
imp 15700 89
imp 15701 89
imp 15686 15702
imp 15703 89
imp 15704 89
imp 15670 15705
imp 15706 89
imp 15707 89
imp 253 15708
imp 15709 89
imp 15710 89
imp 237 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
* 2116 17
+ 6684 15726
= 5 15727
+ 8996 9619
= 1 15729
imp 15730 89
imp 15728 15731
imp 15732 89
imp 15725 15733
imp 15661 15734
all 15735
all 15736
all 15737
spec 15738 117 2459
spec 15602 17 15739
spec 15466 5 15740
spec 15401 1 15741
mp 15314 15742 2459
mp 14544 15743 2459
mp 15290 2459 2459
intro 15745
intro 15746
mp 15294 15744 15747
intro 15748
dne 15749
refl 5
law 15751
subst 15289 5 15288 15750 15752
* 15392 1591
+ 15754 10835
= 15755 15282
= 1 5
mp 15292 2459 2459
intro 15758
intro 15759
mp 15294 15744 15760
intro 15761
dne 15762
refl 1
law 15764
subst 15757 1 15291 15763 15765
* 1593 15395
+ 15754 15767
+ 9861 15281
= 15768 15769
+ 6382 3945
subst 6385 267 15771 2459 6650
+ 8570 9619
* 896 15773
* 2165 1
+ 15774 15775
= 15768 15776
* 17 1593
+ 117 15778
= 1 267
refl 260
law 15781
subst 15780 260 15779 2459 15782
= 15768 1
* 894 1593
* 293 15785
* 17 15786
* 17 10754
* 293 894
* 117 15789
* 117 8383
+ 15790 15791
+ 15788 15792
+ 15787 15793
* 889 15771
* 15271 15779
+ 15795 15796
+ 132 8497
* 2165 15798
+ 15774 15799
= 1 15800
= 15800 1
+ 15788 15791
+ 15787 15790
+ 15803 15804
* 117 10821
* 132 8484
+ 15806 15807
* 1593 1591
* 889 15809
* 117 15810
* 132 8383
+ 15811 15812
+ 15808 15813
= 15814 1
+ 15787 15792
+ 15788 15816
+ 15811 1
+ 15806 15818
+ 15806 1
+ 15811 15820
= 15819 15821
* 894 1591
* 132 15823
+ 15824 8
+ 15824 1
+ 5 15826
= 15825 15827
all 15828
spec 34 15788 2459
spec 15829 15787 15830
spec 15822 15792 15831
+ 15791 15804
+ 15788 15833
+ 15807 15813
+ 15806 15835
= 15836 15820
= 15835 1
+ 15791 15790
+ 15787 15839
+ 15807 15812
+ 15811 15841
= 15842 15818
+ 15807 1
+ 1 15807
= 15844 15845
spec 15 15791 2459
spec 15846 15790 15847
refl 15840
law 15849
subst 15843 15839 15792 15848 15850
+ 15807 15818
+ 15811 15844
= 15852 15853
* 894 1843
* 283 15855
+ 15856 8
+ 15856 1
+ 5 15858
= 15857 15859
all 15860
spec 34 15791 2459
spec 15861 15787 15862
spec 15854 15790 15863
subst 15838 15840 15816 15851 15864
refl 15834
law 15866
subst 15837 15833 15816 15865 15867
+ 15808 1
+ 15806 15844
= 15869 15870
+ 15824 5
+ 15872 1
= 15873 15825
all 15874
spec 23 15788 2459
spec 15875 15791 15876
spec 15871 15804 15877
subst 15815 15834 15817 15868 15878
subst 15815 15817 15794 15832 15879
+ 15803 15796
+ 15808 15799
= 15882 15869
= 15799 1
+ 15778 117
* 15789 15885
+ 8497 132
* 8383 15887
= 15888 1
* 15789 15778
* 15789 117
+ 15890 15891
* 8383 8497
* 8383 132
+ 15893 15894
= 15895 1
+ 15787 15891
+ 15811 15894
= 15898 15818
= 15894 1
* 293 6690
* 889 6964
= 15902 1
* 12665 894
* 132 889
* 15905 1
* 132 9657
= 15906 15907
spec 8518 293 8519
spec 15908 894 15909
* 7553 894
* 15394 1593
= 15912 10761
= 9657 9858
spec 66 293 2459
spec 15914 117 15915
refl 15911
law 15917
subst 15913 7553 12665 15916 15918
= 1 15912
* 15394 1
* 889 2063
= 15921 15922
all 10768
spec 86 293 2459
spec 15924 117 15925
spec 15923 894 15926
subst 15920 15911 15901 15927 15918
subst 15903 15911 15904 15919 15928
subst 15903 15904 15790 15910 15929
* 894 117
* 293 15931
* 1593 132
* 889 15933
= 15934 9657
spec 10836 117 10837
refl 15932
law 15937
subst 15935 15931 6690 15936 15938
* 8383 1
* 889 10835
= 15940 15941
spec 15924 894 15925
spec 15942 117 15943
subst 15900 15932 15901 15939 15944
subst 15900 15901 15790 15930 15945
refl 15897
law 15947
subst 15899 15891 15790 15946 15948
+ 1 15894
= 15895 15950
= 15893 1
* 17 15785
* 293 15953
* 117 15809
* 889 15955
= 15956 1
* 294 15785
* 117 889
* 15959 1
* 117 9657
= 15960 15961
spec 11105 293 11106
spec 15962 15785 15963
* 3295 15785
* 7824 15809
* 1 15809
= 15966 15967
spec 15914 17 15915
refl 15965
law 15970
subst 15968 3295 294 15969 15971
= 1 15966
* 7824 1
* 889 391
= 15974 15975
spec 15924 17 15925
spec 15976 15785 15977
subst 15973 15965 15954 15978 15971
subst 15957 15965 15958 15972 15979
subst 15957 15958 15787 15964 15980
* 894 15778
* 293 15982
* 1593 8497
* 889 15984
= 15985 9657
= 15984 1
* 895 1593
* 6382 1
* 117 10835
= 15989 15990
spec 11105 894 11106
spec 15991 1593 15992
= 9620 8391
spec 10836 17 10837
refl 8787
law 15996
subst 15994 3945 895 15995 15997
= 1 9620
* 9619 1
* 1593 391
= 16000 16001
* 1591 5
* 16003 1
* 1591 59
= 16004 16005
all 16006
spec 86 894 2459
spec 16007 17 16008
spec 16002 1593 16009
subst 15999 8787 15982 16010 15997
subst 15987 8787 15988 15998 16011
subst 15987 15988 15953 15993 16012
refl 15983
law 16014
subst 15986 15982 15953 16013 16015
spec 15942 15778 15943
subst 15952 15983 15954 16016 16017
subst 15952 15954 15787 15981 16018
refl 15892
law 16020
subst 15951 15890 15787 16019 16021
subst 15896 15897 15804 15949 16022
+ 8497 1
* 8383 16024
+ 15893 15940
= 16025 16026
* 8484 8
* 8484 5
* 8484 1
+ 16029 16030
= 16028 16031
all 16032
spec 74 15789 2459
spec 16033 15778 16034
spec 16027 117 16035
subst 15889 15892 15804 16023 16036
* 15789 15779
* 8383 15798
= 16039 15940
spec 5169 15778 5170
refl 16038
law 16042
subst 16040 15779 15885 16041 16043
* 1 15798
= 15799 16045
spec 10836 293 10837
refl 15796
law 16048
subst 16046 15271 15789 16047 16049
subst 15884 16038 15886 16044 16050
subst 15884 15886 15804 16037 16051
refl 15881
law 16053
subst 15883 15796 15804 16052 16054
+ 1 15799
= 15800 16056
= 15774 1
+ 895 6382
* 889 16059
+ 6382 8570
* 896 16061
= 16062 1
* 889 895
* 889 6382
+ 16064 16065
* 896 6382
* 896 8570
+ 16067 16068
= 16069 1
+ 15788 16065
+ 15806 16068
= 16072 15820
= 16068 1
* 15959 1593
* 6689 1
* 132 9861
= 16076 16077
spec 8518 889 8519
spec 16078 1593 16079
* 7824 1593
* 15390 1591
= 16082 8391
spec 9868 117 9869
refl 16081
law 16085
subst 16083 7824 15959 16084 16086
= 1 16082
* 15390 1
* 896 2063
= 16089 16090
spec 9843 117 9844
spec 16091 1593 16092
subst 16088 16081 16065 16093 16086
subst 16074 16081 16075 16087 16094
subst 16074 16075 15791 16080 16095
refl 16071
law 16097
subst 16073 16065 15791 16096 16098
+ 1 16068
= 16069 16100
= 16067 1
* 17 889
* 16103 894
* 6677 1
* 117 9861
= 16105 16106
spec 11105 889 11106
spec 16107 894 16108
* 3508 894
* 10532 1593
= 16111 10761
spec 9868 17 9869
refl 16110
law 16114
subst 16112 3508 16103 16113 16115
= 1 16111
* 10532 1
* 896 391
= 16118 16119
spec 9843 17 9844
spec 16120 894 16121
subst 16117 16110 16064 16122 16115
subst 16102 16110 16104 16116 16123
subst 16102 16104 15788 16109 16124
refl 16066
law 16126
subst 16101 16064 15788 16125 16127
subst 16070 16071 15803 16099 16128
* 896 6655
+ 16067 9861
= 16130 16131
* 894 8
+ 9839 9836
= 16133 16134
all 16135
spec 74 889 2459
spec 16136 895 16137
spec 16132 6382 16138
subst 16063 16066 15803 16129 16139
= 15774 9861
= 15773 1
+ 6382 895
+ 8570 1
+ 1 8570
= 16144 16145
spec 15 6382 2459
spec 16146 895 16147
= 15773 16144
refl 15771
law 16150
subst 16149 3945 895 15995 16151
subst 16142 16143 16059 16148 16152
refl 15795
law 16154
subst 16141 15771 16059 16153 16155
subst 16058 16060 15803 16140 16156
refl 15797
law 16158
subst 16057 15795 15803 16157 16159
subst 15802 15881 15805 16055 16160
subst 15802 15805 15794 15880 16161
subst 15801 15797 15794 16162 16159
+ 15787 15791
+ 15788 15790
+ 16164 16165
+ 15811 15807
+ 15806 15812
+ 16167 16168
= 16169 1
+ 15791 16165
+ 15787 16171
+ 15807 16168
+ 15811 16173
= 16174 15818
= 16173 1
+ 15788 15839
+ 15806 15841
= 16178 15820
refl 16177
law 16180
subst 16179 15839 15792 15848 16181
+ 15807 15820
= 16183 15870
spec 15861 15788 15862
spec 16184 15790 16185
subst 16176 16177 15793 16182 16186
refl 16172
law 16188
subst 16175 16171 15793 16187 16189
+ 16167 1
= 16191 15853
* 1591 1843
* 896 16193
* 132 16194
+ 16195 5
+ 16196 1
+ 16195 8
= 16197 16198
all 16199
spec 23 15787 2459
spec 16200 15791 16201
spec 16192 16165 16202
subst 16170 16172 15794 16190 16203
* 894 15291
+ 16164 16205
+ 16167 15767
= 16207 16191
= 15767 1
+ 16103 12665
* 894 16210
+ 6677 15905
* 1593 16212
= 16213 1
* 894 16103
* 894 12665
+ 16215 16216
* 1593 6677
* 1593 15905
+ 16218 16219
= 16220 1
+ 15788 16216
+ 15806 16219
= 16223 15820
= 16219 1
* 117 15271
* 132 2165
= 16227 2063
refl 16226
law 16229
subst 16228 15271 15789 16047 16230
* 6690 293
* 6964 1
* 132 10835
= 16233 16234
spec 8518 894 8519
spec 16235 293 16236
* 15931 293
* 15933 889
= 16239 9858
refl 16238
law 16241
subst 16240 15931 6690 15936 16242
= 1 16239
* 15933 1
* 1593 2063
= 16245 16246
spec 16007 117 16008
spec 16247 293 16248
subst 16244 16238 16216 16249 16242
subst 16225 16238 16232 16243 16250
subst 16225 16232 16226 16237 16251
subst 16225 16226 15790 16231 16252
refl 16222
law 16254
subst 16224 16216 15790 16253 16255
+ 1 16219
= 16220 16257
= 16218 1
* 17 2373
* 117 2956
= 16261 391
spec 10836 889 10837
refl 16260
law 16264
subst 16262 2373 10754 16263 16265
* 895 889
spec 15991 889 15992
* 3945 889
* 9619 896
= 16270 9867
refl 16269
law 16272
subst 16271 3945 895 15995 16273
= 1 16270
spec 16002 889 16009
subst 16275 16269 16215 16276 16273
subst 16259 16269 16267 16274 16277
subst 16259 16267 16260 16268 16278
subst 16259 16260 15788 16266 16279
refl 16217
law 16281
subst 16258 16215 15788 16280 16282
subst 16221 16222 16165 16256 16283
+ 6677 1
* 1593 16285
+ 16218 10835
= 16286 16287
* 1591 8
+ 16003 8390
= 16289 16290
all 16291
spec 74 894 2459
spec 16292 16103 16293
spec 16288 12665 16294
subst 16214 16217 16165 16284 16295
= 15767 10835
= 15395 1
+ 16103 7553
+ 6677 15394
= 16300 16285
refl 16299
law 16302
subst 16301 7553 12665 15916 16303
+ 1 15394
= 15395 16305
refl 15291
law 16307
subst 16306 3508 16103 16113 16308
subst 16298 16299 16210 16304 16309
refl 16205
law 16311
subst 16297 15291 16210 16310 16312
subst 16209 16211 16165 16296 16313
refl 16206
law 16315
subst 16208 16205 16165 16314 16316
+ 1 15767
= 15768 16318
* 15288 1593
= 15754 1
* 17 15789
+ 16322 15959
* 16323 1593
+ 15791 6689
* 16325 1591
= 16326 1
* 16322 1593
+ 16328 16075
* 15791 1591
* 6689 1591
+ 16330 16331
= 16332 1
+ 15787 16075
+ 15811 16331
= 16335 15818
refl 16334
law 16337
subst 16336 16075 15791 16080 16338
+ 1 16331
= 16332 16340
= 16330 1
* 15789 1593
* 17 16343
* 8383 1591
* 117 16345
= 16346 391
spec 15942 1593 15943
refl 16344
law 16349
subst 16347 16343 15786 16348 16350
* 15791 1
* 117 15940
= 16352 16353
spec 11105 15789 11106
spec 16354 1593 16355
subst 16342 16344 15787 16351 16356
refl 16329
law 16358
subst 16341 16328 15787 16357 16359
subst 16333 16334 16164 16339 16360
* 16325 1
+ 16352 16076
= 16362 16363
+ 15807 5
* 16365 1
* 15807 1
+ 16367 59
= 16366 16368
all 16369
spec 80 16322 2459
spec 16370 15959 16371
spec 16364 1593 16372
subst 16327 16329 16164 16361 16373
= 15754 8391
= 15392 1
+ 15959 16322
+ 6689 1
+ 1 6689
= 16378 16379
spec 15 15959 2459
spec 16380 16322 16381
+ 15959 15287
+ 6689 15391
= 16384 16378
= 15391 1
* 15789 17
* 8383 117
= 16388 1
* 293 895
= 16065 1
* 294 894
spec 15962 894 15963
* 3295 894
= 16081 10761
refl 16394
law 16396
subst 16395 3295 294 15969 16397
= 1 16081
spec 15976 894 15977
subst 16399 16394 16390 16400 16397
subst 16391 16394 16392 16398 16401
subst 16391 16392 16322 16393 16402
* 293 3945
* 889 9619
= 16405 9657
refl 16404
law 16407
subst 16406 3945 895 15995 16408
spec 15942 17 15943
subst 16389 16404 16390 16409 16410
subst 16389 16390 16322 16403 16411
= 15391 1454
refl 15287
law 16414
subst 16413 15271 15789 16047 16415
subst 16386 16387 16322 16412 16416
refl 16383
law 16418
subst 16385 15287 16322 16417 16419
+ 1 15391
= 15392 16421
refl 15288
law 16423
subst 16422 7824 15959 16084 16424
subst 16376 16383 16377 16420 16425
subst 16376 16377 16323 16382 16426
refl 16320
law 16428
subst 16375 15288 16323 16427 16429
subst 16321 16324 16164 16374 16430
+ 16320 16205
refl 16432
law 16433
subst 16319 16320 16164 16431 16434
subst 15784 16206 16166 16317 16435
subst 15784 16166 15794 16204 16436
subst 15784 15794 15797 16163 16437
subst 15777 15779 260 15783 16438
subst 15770 15771 267 15772 16439
subst 15756 15291 1 15766 16440
subst 15286 15288 5 15753 16441
subst 15283 14283 283 15284 16442
mp 15274 2459 16443
* 896 267
* 889 295
+ 16445 16446
= 1 16447
= 1 283
refl 132
law 16450
subst 16449 132 14285 2459 16451
+ 1 1610
= 16453 16447
+ 15392 8391
= 16455 16447
* 15395 1591
+ 15392 16457
+ 16445 9657
= 16458 16459
* 889 15773
+ 9861 16461
= 16458 16462
= 16458 1
* 17 8383
* 293 1593
* 117 16466
+ 16467 15959
+ 16465 16468
+ 16322 16469
* 889 15779
* 293 15771
+ 16471 16472
* 896 15798
+ 16474 16461
= 1 16475
= 16475 1
+ 16465 15959
+ 16322 16467
+ 16478 16479
+ 8485 6689
* 889 1591
* 132 16482
+ 15791 16483
+ 16481 16484
= 16485 1
+ 16322 16468
+ 16465 16487
+ 15791 1
+ 8485 16489
+ 8485 1
+ 15791 16491
= 16490 16492
* 132 15855
+ 16494 8
+ 16494 1
+ 5 16496
= 16495 16497
all 16498
spec 34 16465 2459
spec 16499 16322 16500
spec 16493 16468 16501
+ 15959 16479
+ 16465 16503
+ 6689 16484
+ 8485 16505
= 16506 16491
= 16505 1
+ 15959 16467
+ 16322 16509
+ 6689 16483
+ 15791 16511
= 16512 16489
spec 16380 16467 16381
refl 16510
law 16515
subst 16513 16509 16468 16514 16516
+ 6689 16489
+ 15791 16378
= 16518 16519
+ 6963 8
+ 6963 1
+ 5 16522
= 16521 16523
all 16524
spec 34 15959 2459
spec 16525 16322 16526
spec 16520 16467 16527
subst 16508 16510 16487 16517 16528
refl 16504
law 16530
subst 16507 16503 16487 16529 16531
+ 16481 1
+ 8485 16378
= 16533 16534
+ 16494 5
+ 16536 1
= 16537 16495
all 16538
spec 23 16465 2459
spec 16539 15959 16540
spec 16535 16479 16541
subst 16486 16504 16488 16532 16542
subst 16486 16488 16470 16502 16543
+ 16478 16472
+ 16481 16461
= 16546 16533
= 16461 1
* 293 16059
* 889 16061
= 16550 1
* 293 6382
+ 16390 16552
* 889 8570
+ 16065 16554
= 16555 1
+ 16322 16552
+ 15791 16554
= 16558 16489
= 16554 1
* 12665 1593
spec 15908 1593 15909
* 7553 1593
* 15394 1591
= 16564 8391
refl 16563
law 16566
subst 16565 7553 12665 15916 16567
= 1 16564
spec 15923 1593 15926
subst 16569 16563 16552 16570 16567
subst 16560 16563 16561 16568 16571
subst 16560 16561 16467 16562 16572
refl 16557
law 16574
subst 16559 16552 16467 16573 16575
+ 1 16554
= 16555 16577
refl 16553
law 16579
subst 16578 16390 16322 16403 16580
subst 16556 16557 16479 16576 16581
* 889 6655
+ 16065 9657
= 16583 16584
* 896 8
+ 897 9861
= 16586 16587
all 16588
spec 74 293 2459
spec 16589 895 16590
spec 16585 6382 16591
subst 16551 16553 16479 16582 16592
= 16461 9657
refl 16472
law 16595
subst 16594 15771 16059 16153 16596
subst 16548 16549 16479 16593 16597
refl 16545
law 16599
subst 16547 16472 16479 16598 16600
+ 1 16461
= 16475 16602
= 16474 1
* 889 15885
* 896 15887
= 16606 1
* 889 15778
+ 16608 7824
* 896 8497
+ 16610 15390
= 16611 1
+ 16465 7824
+ 8485 15390
= 16614 16491
refl 16613
law 16616
subst 16615 7824 15959 16084 16617
+ 1 15390
= 16611 16619
= 16610 1
* 16103 1593
spec 16107 1593 16108
* 3508 1593
* 10532 1591
= 16625 8391
refl 16624
law 16627
subst 16626 3508 16103 16113 16628
= 1 16625
spec 16120 1593 16121
subst 16630 16624 16608 16631 16628
subst 16621 16624 16622 16629 16632
subst 16621 16622 16465 16623 16633
refl 16609
law 16635
subst 16620 16608 16465 16634 16636
subst 16612 16613 16478 16618 16637
* 896 16024
+ 16610 9861
= 16639 16640
spec 16136 15778 16137
spec 16641 117 16642
subst 16607 16609 16478 16638 16643
= 16474 9861
refl 16471
law 16646
subst 16645 15779 15885 16041 16647
subst 16604 16605 16478 16644 16648
refl 16473
law 16650
subst 16603 16471 16478 16649 16651
subst 16477 16545 16480 16601 16652
subst 16477 16480 16470 16544 16653
subst 16476 16473 16470 16654 16651
+ 16465 16467
+ 16323 16656
+ 8485 16483
+ 16325 16658
= 16659 1
+ 15959 16656
+ 16322 16661
+ 6689 16658
+ 15791 16663
= 16664 16489
= 16663 1
+ 16465 16509
+ 8485 16511
= 16668 16491
refl 16667
law 16670
subst 16669 16509 16468 16514 16671
+ 6689 16491
= 16673 16534
spec 16525 16465 16526
spec 16674 16467 16675
subst 16666 16667 16469 16672 16676
refl 16662
law 16678
subst 16665 16661 16469 16677 16679
+ 16325 1
= 16681 16519
+ 16365 1
+ 15807 8
= 16683 16684
all 16685
spec 23 16322 2459
spec 16686 15959 16687
spec 16682 16656 16688
subst 16660 16662 16470 16680 16689
* 15291 1593
+ 16323 16691
+ 16325 16457
= 16693 16681
= 16457 1
* 16210 1593
* 16212 1591
= 16697 1
+ 16622 16561
* 6677 1591
* 15905 1591
+ 16700 16701
= 16702 1
+ 16465 16561
+ 8485 16701
= 16705 16491
refl 16704
law 16707
subst 16706 16561 16467 16562 16708
+ 1 16701
= 16702 16710
refl 16699
law 16712
subst 16711 16622 16465 16623 16713
subst 16703 16704 16656 16709 16714
* 16212 1
+ 16105 15906
= 16716 16717
+ 6676 5
* 16719 1
* 6676 1
+ 16721 59
= 16720 16722
all 16723
spec 80 16103 2459
spec 16724 12665 16725
spec 16718 1593 16726
subst 16698 16699 16656 16715 16727
= 16457 8391
refl 16691
law 16730
subst 16729 15291 16210 16310 16731
subst 16695 16696 16656 16728 16732
refl 16692
law 16734
subst 16694 16691 16656 16733 16735
+ 1 16457
= 16458 16737
+ 15288 16691
refl 16739
law 16740
subst 16738 15288 16323 16427 16741
subst 16464 16692 16657 16736 16742
subst 16464 16657 16470 16690 16743
subst 16464 16470 16473 16655 16744
subst 16463 15779 260 15783 16745
subst 16460 15771 267 15772 16746
subst 16456 15291 1 15766 16747
subst 16454 15288 5 15753 16748
subst 16448 14285 132 16452 16749
mp 15277 16444 16750
intro 16751
intro 16752
mp 14546 2459 2459
intro 16754
intro 16755
mp 14548 2459 16756
intro 16757
dne 16758
mp 14546 16753 16759
intro 16760
mp 14545 2459 2459
intro 16762
intro 16763
mp 14548 2459 16764
intro 16765
dne 16766
mp 14545 16761 16767
intro 16768
mp 14549 2459 2459
intro 16770
intro 16771
mp 14551 2459 16772
intro 16773
dne 16774
mp 14549 16769 16775
intro 16776
mp 14544 2459 2459
intro 16778
intro 16779
mp 14551 2459 16780
intro 16781
dne 16782
mp 14544 16777 16783
intro 16784
mp 14552 16785 2459
mp 15280 2459 16786
intro 16787
gen 16788
mp 14554 2459 16789
intro 16790
dne 16791
mp 15270 2459 16792
intro 16793
gen 16794
mp 14557 15259 16795
intro 16796
dne 16797
intro 16798
mp 14065 2459 2459
intro 16800
intro 16801
mp 14067 2459 16802
intro 16803
dne 16804
mp 14065 16799 16805
intro 16806
mp 14063 2459 2459
intro 16808
intro 16809
mp 14067 2459 16810
intro 16811
dne 16812
mp 14063 16807 16813
intro 16814
mp 14068 2459 2459
intro 16816
intro 16817
mp 14070 2459 16818
intro 16819
dne 16820
mp 14068 16815 16821
intro 16822
mp 14061 2459 2459
intro 16824
intro 16825
mp 14070 2459 16826
intro 16827
dne 16828
mp 14061 16823 16829
intro 16830
mp 14071 16831 2459
mp 14479 2459 16832
intro 16833
gen 16834
mp 14073 2459 16835
intro 16836
dne 16837
mp 14469 2459 16838
intro 16839
gen 16840
mp 14076 14460 16841
intro 16842
dne 16843
intro 16844
intro 16845
gen 16846
gen 16847
gen 16848
gen 16849
intro 16850
gen 16851
mp 13053 14037 16852
intro 16853
gen 16854
gen 16855
gen 16856
gen 16857
gen 16858
mp 1932 12917 16859
intro 16860
imp 12921 1630
all 16862
all 16863
all 16864
imp 16865 12960
imp 16866 89
imp 16867 89
imp 253 16868
imp 16869 89
imp 16870 89
imp 237 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
= 939 12928
imp 16886 89
all 16887
imp 16888 89
+ 12933 260
= 132 16890
imp 16891 89
all 16892
imp 16893 89
imp 16894 89
imp 16889 16895
imp 16896 89
= 956 12943
imp 16898 89
all 16899
imp 16900 89
+ 12948 283
= 17 16902
imp 16903 89
all 16904
imp 16905 89
imp 16906 89
imp 16901 16907
imp 16908 89
imp 16909 89
imp 16897 16910
imp 16911 89
imp 16912 89
imp 16865 16913
imp 16914 89
imp 16915 89
imp 253 16916
imp 16917 89
imp 16918 89
imp 237 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
all 16931
imp 16932 89
imp 16933 1769
imp 16885 16934
all 16935
all 16936
all 16937
all 16938
imp 1775 16939
all 16940
+ 15778 9839
s 16942
+ 16943 1
= 16944 302
imp 16945 89
all 16946
imp 16947 89
+ 307 16942
= 267 16949
imp 16950 89
all 16951
imp 16952 89
imp 16953 89
imp 16948 16954
imp 16955 89
+ 17 3210
s 16957
+ 16958 1
= 16959 321
imp 16960 89
all 16961
imp 16962 89
+ 326 16957
= 283 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16963 16969
imp 16970 89
imp 16971 89
imp 16956 16972
imp 16973 89
imp 292 16974
imp 276 16975
imp 259 16976
all 16977
all 16978
all 16979
imp 16980 13121
imp 16981 89
imp 16982 89
imp 253 16983
imp 16984 89
imp 16985 89
imp 237 16986
imp 16987 89
imp 16988 89
all 16989
imp 16990 89
imp 16991 89
all 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
imp 16980 1283
imp 17001 89
imp 17002 89
imp 253 17003
imp 17004 89
imp 17005 89
imp 237 17006
imp 17007 89
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
all 17012
imp 17013 89
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
imp 17020 1769
imp 17000 17021
all 17022
all 17023
all 17024
all 17025
ind 1775
imp 259 1630
all 17028
all 17029
all 17030
= 1728 224
imp 17032 89
all 17033
imp 17034 89
+ 229 267
= 132 17036
imp 17037 89
all 17038
imp 17039 89
imp 17040 89
imp 17035 17041
imp 17042 89
imp 17043 1280
imp 17044 89
imp 17045 89
imp 17031 17046
imp 17047 89
imp 17048 89
imp 253 17049
imp 17050 89
imp 17051 89
imp 237 17052
imp 17053 89
imp 17054 89
all 17055
imp 17056 89
imp 17057 89
all 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
= 17 51
imp 17067 197
imp 17068 89
imp 17066 17069
* 17 1843
+ 17071 16003
s 17072
+ 17073 1
= 17074 302
imp 17075 89
all 17076
imp 17077 89
+ 307 17072
= 267 17079
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
imp 17078 17084
imp 17085 89
+ 17 3637
s 17087
+ 17088 1
= 17089 321
imp 17090 89
all 17091
imp 17092 89
+ 326 17087
= 283 17094
imp 17095 89
all 17096
imp 17097 89
imp 17098 89
imp 17093 17099
imp 17100 89
imp 17101 89
imp 17086 17102
imp 17103 89
imp 292 17104
imp 276 17105
imp 259 17106
all 17107
all 17108
all 17109
imp 17110 1283
imp 17111 89
imp 17112 89
imp 253 17113
imp 17114 89
imp 17115 89
imp 237 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
all 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 1306
all 17131
+ 13054 1215
s 17133
+ 17134 1
= 17135 302
imp 17136 89
all 17137
imp 17138 89
+ 307 17133
= 267 17140
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 17139 17145
imp 17146 89
imp 17147 13085
imp 17148 89
imp 292 17149
imp 276 17150
imp 259 17151
all 17152
all 17153
all 17154
imp 17155 1283
imp 17156 89
imp 17157 89
imp 253 17158
imp 17159 89
imp 17160 89
imp 237 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
all 17173
imp 17174 89
imp 17175 1306
all 17176
all 17177
spec 1310 283 2459
spec 17178 132 17179
spec 17132 5 17180
spec 17070 1 17181
mp 17020 17182 2459
mp 1304 2459 2459
intro 17184
intro 17185
mp 1305 17183 17186
intro 17187
dne 17188
subst 15289 5 51 17189 15752
imp 17031 13229
imp 17191 89
imp 17192 89
imp 253 17193
imp 17194 89
imp 17195 89
imp 237 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
all 17208
imp 17209 89
imp 17210 13251
spec 17132 117 17180
spec 17211 17 17212
mp 17000 17213 2459
mp 13226 17214 13328
intro 17215
dne 17216
subst 5209 51 5 17190 17217
mp 1765 2459 17218
= 117 1
mp 196 2459 2459
intro 17221
intro 17222
mp 1305 17183 17223
intro 17224
dne 17225
subst 15757 1 0 17226 15765
mp 13226 17214 13341
intro 17228
dne 17229
subst 17220 0 1 17227 17230
mp 1766 17219 17231
intro 17232
intro 17233
intro 17234
gen 17235
gen 17236
gen 17237
gen 17238
mp 17026 17027 17239
+ 1408 5392
= 283 17241
+ 5 12560
= 132 17243
imp 17244 89
imp 17242 17245
imp 17246 89
imp 17247 89
imp 13479 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
all 17254
imp 14080 17106
all 17256
all 17257
all 17258
imp 17259 14119
imp 17260 89
imp 17261 89
imp 253 17262
imp 17263 89
imp 17264 89
imp 237 17265
imp 17266 89
imp 17267 89
all 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 4158 14158
imp 17280 89
imp 17281 89
imp 253 17282
imp 17283 89
imp 17284 89
imp 237 17285
imp 17286 89
imp 17287 89
all 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 17293 89
all 17294
imp 17295 89
imp 17296 89
all 17297
imp 17298 89
+ 316 11451
= 260 17300
* 1 293
+ 5 17302
= 17 17303
imp 17304 89
imp 17301 17305
imp 17306 89
imp 17307 89
imp 17299 17308
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
all 17314
imp 17315 89
imp 17279 17316
imp 14199 13089
all 17318
all 17319
all 17320
imp 17321 14238
imp 17322 89
imp 17323 89
imp 253 17324
imp 17325 89
imp 17326 89
imp 237 17327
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
imp 17338 89
all 17339
imp 17340 89
+ 2521 12040
= 117 17342
+ 5 9858
= 17 17344
imp 17345 89
imp 17343 17346
imp 17347 89
imp 17348 89
imp 13638 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 17354 89
all 17355
imp 17356 89
imp 17341 17357
all 17358
imp 1000 1818
all 17360
all 17361
all 17362
imp 17363 1566
imp 17364 89
imp 17365 89
imp 253 17366
imp 17367 89
imp 17368 89
imp 237 17369
imp 17370 89
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
all 17375
imp 17376 89
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
all 17381
imp 17382 89
imp 1590 3143
all 17384
all 17385
all 17386
imp 17387 1669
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
= 117 14062
= 17 14064
imp 17409 89
imp 17408 17410
imp 17411 89
imp 17412 89
imp 17407 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 17418 89
all 17419
imp 17420 89
imp 17383 17421
all 17422
all 17423
+ 2122 897
s 17425
+ 17426 1
= 17427 302
imp 17428 89
all 17429
imp 17430 89
+ 307 17425
= 267 17432
imp 17433 89
all 17434
imp 17435 89
imp 17436 89
imp 17431 17437
imp 17438 89
imp 17439 2155
imp 17440 89
imp 292 17441
imp 276 17442
imp 1000 17443
all 17444
all 17445
all 17446
imp 17447 1566
imp 17448 89
imp 17449 89
imp 253 17450
imp 17451 89
imp 17452 89
imp 237 17453
imp 17454 89
imp 17455 89
all 17456
imp 17457 89
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 89
all 17465
imp 17466 89
+ 3319 1594
s 17468
+ 17469 1
= 17470 302
imp 17471 89
all 17472
imp 17473 89
+ 307 17468
= 267 17475
imp 17476 89
all 17477
imp 17478 89
imp 17479 89
imp 17474 17480
imp 17481 89
imp 17482 3352
imp 17483 89
imp 292 17484
imp 276 17485
imp 1590 17486
all 17487
all 17488
all 17489
imp 17490 1669
imp 17491 89
imp 17492 89
imp 253 17493
imp 17494 89
imp 17495 89
imp 237 17496
imp 17497 89
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
imp 17507 89
all 17508
imp 17509 89
+ 913 1690
= 117 17511
imp 17512 14183
imp 17513 89
imp 17514 89
imp 17510 17515
imp 17516 89
imp 17517 89
all 17518
imp 17519 89
imp 17520 89
all 17521
imp 17522 89
imp 17467 17523
all 17524
all 17525
all 17526
spec 1712 260 2459
spec 17527 283 17528
spec 17424 132 17529
spec 17359 117 17530
spec 17317 17 17531
mp 16885 17532 2459
= 132 17
imp 1765 89
imp 17534 17535
imp 17536 89
= 283 117
imp 17534 89
imp 17538 17539
imp 17540 89
= 283 17342
= 132 17344
imp 17543 89
imp 17542 17544
imp 17545 89
imp 17546 89
imp 13638 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
all 17553
= 1715 14206
imp 17555 89
all 17556
imp 17557 89
+ 14211 295
= 132 17559
imp 17560 89
all 17561
imp 17562 89
imp 17563 89
imp 17558 17564
imp 17565 89
= 1728 14221
imp 17567 89
all 17568
imp 17569 89
+ 14226 267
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
imp 17321 17582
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
= 255 6386
imp 17603 89
all 17604
imp 17605 89
imp 17606 1818
all 17607
all 17608
all 17609
s 3361
* 17611 117
s 17612
= 2164 17613
imp 17614 89
all 17615
imp 17616 89
* 1 17613
+ 17618 293
= 132 17619
imp 17620 89
all 17621
imp 17622 89
imp 17623 89
imp 17617 17624
imp 17625 89
* 17611 5
s 17627
= 956 17628
imp 17629 89
all 17630
imp 17631 89
* 1 17628
+ 17633 283
= 17 17634
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
imp 17632 17639
imp 17640 89
imp 17641 89
imp 17626 17642
imp 17643 89
imp 17644 89
imp 17610 17645
imp 17646 89
imp 17647 89
imp 253 17648
imp 17649 89
imp 17650 89
imp 237 17651
imp 17652 89
imp 17653 89
all 17654
imp 17655 89
imp 17656 89
all 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
all 17663
imp 17664 89
= 260 14062
imp 17666 17410
imp 17667 89
imp 17668 89
imp 4476 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
all 17675
imp 17676 89
imp 17665 17677
= 255 6467
imp 17679 89
all 17680
imp 17681 89
imp 17682 2159
all 17683
all 17684
all 17685
* 6394 117
s 17687
= 939 17688
imp 17689 89
all 17690
imp 17691 89
* 1 17688
+ 17693 260
= 132 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 17692 17699
imp 17700 89
= 956 6396
imp 17702 89
all 17703
imp 17704 89
+ 6401 283
= 17 17706
imp 17707 89
all 17708
imp 17709 89
imp 17710 89
imp 17705 17711
imp 17712 89
imp 17713 89
imp 17701 17714
imp 17715 89
imp 17716 89
imp 17686 17717
imp 17718 89
imp 17719 89
imp 253 17720
imp 17721 89
imp 17722 89
imp 237 17723
imp 17724 89
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
= 117 14179
imp 17738 14183
imp 17739 89
imp 17740 89
imp 13790 17741
imp 17742 89
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
all 17747
imp 17748 89
imp 17737 17749
all 17750
imp 1000 3143
all 17752
all 17753
all 17754
imp 17755 1566
imp 17756 89
imp 17757 89
imp 253 17758
imp 17759 89
imp 17760 89
imp 237 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
imp 17766 89
all 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 17772 89
all 17773
imp 17774 89
imp 13839 14290
imp 17776 89
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
all 17781
imp 17782 89
imp 17775 17783
all 17784
all 17785
+ 3319 897
s 17787
+ 17788 1
= 17789 302
imp 17790 89
all 17791
imp 17792 89
+ 307 17787
= 267 17794
imp 17795 89
all 17796
imp 17797 89
imp 17798 89
imp 17793 17799
imp 17800 89
imp 17801 3352
imp 17802 89
imp 292 17803
imp 276 17804
imp 1000 17805
all 17806
all 17807
all 17808
imp 17809 1566
imp 17810 89
imp 17811 89
imp 253 17812
imp 17813 89
imp 17814 89
imp 237 17815
imp 17816 89
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17826 89
all 17827
imp 17828 89
+ 1610 1690
= 117 17830
imp 17831 14353
imp 17832 89
imp 17833 89
imp 13908 17834
imp 17835 89
imp 17836 89
all 17837
imp 17838 89
imp 17839 89
all 17840
imp 17841 89
imp 17829 17842
all 17843
all 17844
all 17845
spec 1712 295 2459
spec 17846 267 17847
spec 17786 260 17848
spec 17751 117 17849
spec 17678 17 17850
mp 17602 17851 2459
= 260 132
imp 17538 89
imp 17853 17854
imp 17855 89
= 267 283
imp 17853 89
imp 17857 17858
imp 17859 89
= 295 1
+ 15959 3295
+ 6689 7824
= 17863 1
subst 10004 283 17342 2459 10200
+ 9867 7824
= 17866 1216
imp 4421 15334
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
= 1728 4424
imp 17888 89
all 17889
imp 17890 89
+ 4429 267
= 132 17892
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
imp 17891 17897
imp 17898 89
imp 17899 4453
imp 17900 89
imp 17901 89
imp 4421 17902
imp 17903 89
imp 17904 89
imp 253 17905
imp 17906 89
imp 17907 89
imp 237 17908
imp 17909 89
imp 17910 89
all 17911
imp 17912 89
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
imp 17220 89
imp 17534 17923
imp 17924 89
imp 17922 17925
imp 17887 17926
imp 13704 15433
imp 17928 89
imp 17929 89
imp 253 17930
imp 17931 89
imp 17932 89
imp 237 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
all 17945
imp 17946 89
= 283 5
imp 5209 89
imp 17948 17949
imp 17950 89
imp 13790 17951
imp 17947 17952
all 17953
imp 15470 3571
all 17955
all 17956
all 17957
imp 17958 15505
imp 17959 89
imp 17960 89
imp 253 17961
imp 17962 89
imp 17963 89
imp 237 17964
imp 17965 89
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
all 17976
imp 17977 89
= 939 15476
imp 17979 89
all 17980
imp 17981 89
+ 15481 260
= 132 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 17982 17988
imp 17989 89
imp 17990 9100
imp 17991 89
imp 17992 89
imp 17958 17993
imp 17994 89
imp 17995 89
imp 253 17996
imp 17997 89
imp 17998 89
imp 237 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
all 18005
imp 18006 89
imp 18007 89
all 18008
imp 18009 89
imp 18010 89
all 18011
imp 18012 89
= 260 5
imp 18014 1767
imp 18015 89
imp 18013 18016
imp 17978 18017
all 18018
all 18019
imp 15606 3791
all 18021
all 18022
all 18023
imp 18024 15641
imp 18025 89
imp 18026 89
imp 253 18027
imp 18028 89
imp 18029 89
imp 237 18030
imp 18031 89
imp 18032 89
all 18033
imp 18034 89
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
all 18042
imp 18043 89
= 939 15612
imp 18045 89
all 18046
imp 18047 89
+ 15617 260
= 132 18049
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
imp 18048 18054
imp 18055 89
imp 18056 9271
imp 18057 89
imp 18058 89
imp 18024 18059
imp 18060 89
imp 18061 89
imp 253 18062
imp 18063 89
imp 18064 89
imp 237 18065
imp 18066 89
imp 18067 89
all 18068
imp 18069 89
imp 18070 89
all 18071
imp 18072 89
imp 18073 89
all 18074
imp 18075 89
imp 18076 89
all 18077
imp 18078 89
imp 18079 1769
imp 18044 18080
all 18081
all 18082
all 18083
spec 18084 117 2459
spec 18020 17 18085
spec 17954 5 18086
spec 17927 1 18087
mp 13603 18088 2459
mp 13638 18089 2459
mp 1765 2459 2459
intro 18091
intro 18092
mp 1768 18090 18093
intro 18094
dne 18095
subst 13223 117 5 18096 13333
+ 1214 9657
= 18098 1216
mp 1766 2459 2459
intro 18100
intro 18101
mp 1768 18090 18102
intro 18103
dne 18104
subst 5075 17 1 18105 5077
refl 17342
law 18107
subst 18099 1 17 18106 18108
subst 17867 5 117 18097 18109
subst 17864 17342 283 17865 18110
subst 17861 17862 283 18111 2459
mp 17857 2459 18112
= 267 1
+ 117 16103
+ 132 6677
= 18116 1
subst 16449 132 17344 2459 16451
+ 1 6677
= 18119 1232
+ 17 9867
= 18121 1232
refl 17344
law 18123
subst 18122 1 17 18106 18124
subst 18120 5 117 18097 18125
subst 18117 17344 132 18118 18126
subst 18114 18115 132 18127 2459
mp 17853 18113 18128
intro 18129
intro 18130
mp 17543 2459 2459
intro 18132
intro 18133
mp 17545 2459 18134
intro 18135
dne 18136
mp 17543 18131 18137
intro 18138
mp 17542 2459 2459
intro 18140
intro 18141
mp 17545 2459 18142
intro 18143
dne 18144
mp 17542 18139 18145
intro 18146
mp 17546 2459 2459
intro 18148
intro 18149
mp 17548 2459 18150
intro 18151
dne 18152
mp 17546 18147 18153
intro 18154
mp 13638 2459 2459
intro 18156
intro 18157
mp 17548 2459 18158
intro 18159
dne 18160
mp 13638 18155 18161
intro 18162
mp 17549 18163 2459
mp 17860 2459 18164
intro 18165
gen 18166
mp 17551 2459 18167
intro 18168
dne 18169
mp 17856 2459 18170
intro 18171
gen 18172
mp 17554 17852 18173
intro 18174
dne 18175
intro 18176
mp 17244 2459 2459
intro 18178
intro 18179
mp 17246 2459 18180
intro 18181
dne 18182
mp 17244 18177 18183
intro 18184
mp 17242 2459 2459
intro 18186
intro 18187
mp 17246 2459 18188
intro 18189
dne 18190
mp 17242 18185 18191
intro 18192
mp 17247 2459 2459
intro 18194
intro 18195
mp 17249 2459 18196
intro 18197
dne 18198
mp 17247 18193 18199
intro 18200
mp 13479 2459 2459
intro 18202
intro 18203
mp 17249 2459 18204
intro 18205
dne 18206
mp 13479 18201 18207
intro 18208
mp 17250 18209 2459
mp 17541 2459 18210
intro 18211
gen 18212
mp 17252 2459 18213
intro 18214
dne 18215
mp 17537 2459 18216
intro 18217
gen 18218
mp 17255 17533 18219
intro 18220
dne 18221
intro 18222
intro 18223
gen 18224
gen 18225
gen 18226
gen 18227
intro 18228
gen 18229
mp 16941 17240 18230
gen 18231
gen 18232
mp 1778 16861 18233
intro 18234
= 255 1593
imp 18236 89
all 18237
imp 18238 89
imp 18239 17106
all 18240
all 18241
all 18242
* 996 117
s 18244
= 939 18245
imp 18246 89
all 18247
imp 18248 89
* 1 18245
+ 18250 260
= 132 18251
imp 18252 89
all 18253
imp 18254 89
imp 18255 89
imp 18249 18256
imp 18257 89
= 956 3230
imp 18259 89
all 18260
imp 18261 89
+ 3235 283
= 17 18263
imp 18264 89
all 18265
imp 18266 89
imp 18267 89
imp 18262 18268
imp 18269 89
imp 18270 89
imp 18258 18271
imp 18272 89
imp 18273 89
imp 18243 18274
imp 18275 89
imp 18276 89
imp 253 18277
imp 18278 89
imp 18279 89
imp 237 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
all 18286
imp 18287 89
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
+ 1136 1998
= 132 18295
+ 5 11500
= 117 18297
imp 18298 89
imp 18296 18299
imp 18300 89
imp 18301 89
imp 18294 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 89
all 18308
imp 18309 89
imp 17255 89
= 283 17303
imp 18312 89
imp 17301 18313
imp 18314 89
imp 18315 89
imp 17299 18316
imp 18317 89
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
= 267 17342
= 260 17344
imp 18326 89
imp 18325 18327
imp 18328 89
imp 18329 89
imp 13638 18330
imp 18331 89
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
all 18336
imp 18337 89
* 1714 132
s 18339
= 7 18340
imp 18341 89
all 18342
imp 18343 89
* 1 18340
+ 18345 5
= 283 18346
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
imp 18344 18351
imp 18352 89
imp 18353 89
all 18354
= 7 532
imp 18356 89
all 18357
imp 18358 89
* 1 532
+ 18360 5
= 260 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
imp 18359 18366
imp 18367 89
imp 18368 89
all 18369
imp 18370 89
= 267 470
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
imp 459 18376
imp 18377 89
imp 18378 89
all 18379
imp 18380 89
all 18381
spec 487 117 2459
spec 18382 17 18383
spec 18371 260 18384
= 295 14062
= 267 14064
imp 18387 89
imp 18386 18388
imp 18389 89
imp 18390 89
imp 4476 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
all 18397
imp 18398 89
= 7 1637
imp 18400 89
all 18401
imp 18402 89
+ 1642 5
= 132 18404
imp 18405 89
all 18406
imp 18407 89
imp 18408 89
imp 18403 18409
imp 18410 89
imp 18411 89
all 18412
imp 878 89
all 18414
imp 18415 89
= 260 470
imp 18417 89
all 18418
imp 18419 89
imp 18420 89
imp 459 18421
imp 18422 89
imp 18423 89
all 18424
imp 18425 89
all 18426
spec 487 17 2459
spec 18427 5 18428
spec 18416 267 18429
= 293 14179
= 295 14181
imp 18432 89
imp 18431 18433
imp 18434 89
imp 18435 89
imp 13790 18436
imp 18437 89
imp 18438 89
all 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
= 295 18098
= 267 18121
imp 18446 89
imp 18445 18447
imp 18448 89
imp 18449 89
imp 17922 18450
imp 18451 89
imp 18452 89
all 18453
imp 18454 89
spec 18442 5 2459
spec 18453 1 2459
= 293 230
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
imp 228 18462
imp 18463 89
= 894 269
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 266 18469
imp 18470 89
= 894 1790
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
imp 1789 18476
imp 18477 89
imp 18478 1814
imp 18479 89
imp 292 18480
imp 18471 18481
imp 4154 18482
all 18483
all 18484
all 18485
= 956 4160
imp 18487 89
all 18488
imp 18489 89
+ 4165 283
= 293 18491
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 18490 18496
imp 18497 89
= 708 3657
imp 18499 89
all 18500
imp 18501 89
+ 3662 132
= 17 18503
imp 18504 89
all 18505
imp 18506 89
imp 18507 89
imp 18502 18508
imp 18509 89
imp 18510 89
imp 18498 18511
imp 18512 89
imp 18513 89
imp 18486 18514
imp 18515 89
imp 18516 89
imp 253 18517
imp 18518 89
imp 18519 89
imp 18464 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
spec 13636 283 2459
* 51 267
s 18533
= 222 18534
imp 18535 89
all 18536
imp 18537 89
* 1 18534
+ 18539 51
= 295 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18538 18545
imp 18546 89
* 254 889
s 18548
= 174 18549
imp 18550 89
all 18551
imp 18552 89
* 1 18549
+ 18554 17
= 896 18555
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 18553 18560
imp 18561 89
* 300 889
s 18563
= 13057 18564
imp 18565 89
all 18566
imp 18567 89
* 1 18564
+ 18569 13055
= 896 18570
imp 18571 89
all 18572
imp 18573 89
imp 18574 89
imp 18568 18575
imp 18576 89
imp 18577 13085
imp 18578 89
imp 292 18579
imp 18562 18580
imp 13389 18581
all 18582
all 18583
all 18584
* 3148 267
s 18586
= 708 18587
imp 18588 89
all 18589
imp 18590 89
* 1 18587
+ 18592 132
= 295 18593
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 18591 18598
imp 18599 89
imp 18600 6247
imp 18601 89
imp 18602 89
imp 18585 18603
imp 18604 89
imp 18605 89
imp 253 18606
imp 18607 89
imp 18608 89
imp 18547 18609
imp 18610 89
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
all 18615
imp 18616 89
spec 18529 132 2459
s 10260
= 222 18619
imp 18620 89
all 18621
imp 18622 89
* 1 18619
+ 18624 51
= 267 18625
imp 18626 89
all 18627
imp 18628 89
imp 18629 89
imp 18623 18630
imp 18631 89
= 283 246
imp 18633 89
all 18634
imp 18635 89
imp 18636 89
imp 244 18637
imp 18638 89
* 254 293
s 18640
= 174 18641
imp 18642 89
all 18643
imp 18644 89
* 1 18641
+ 18646 17
= 889 18647
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
imp 18645 18652
imp 18653 89
= 295 285
imp 18655 89
all 18656
imp 18657 89
imp 18658 89
imp 282 18659
imp 18660 89
* 300 293
s 18662
= 17074 18663
imp 18664 89
all 18665
imp 18666 89
* 1 18663
+ 18668 17072
= 889 18669
imp 18670 89
all 18671
imp 18672 89
imp 18673 89
imp 18667 18674
imp 18675 89
= 295 17094
imp 18677 89
all 18678
imp 18679 89
imp 18680 89
imp 17093 18681
imp 18682 89
imp 18683 89
imp 18676 18684
imp 18685 89
imp 18661 18686
imp 18654 18687
imp 18239 18688
all 18689
all 18690
all 18691
* 996 260
s 18693
= 255 18694
imp 18695 89
all 18696
imp 18697 89
* 1 18694
+ 18699 117
= 267 18700
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
imp 18698 18705
imp 18706 89
= 174 3230
imp 18708 89
all 18709
imp 18710 89
+ 3235 17
= 283 18712
imp 18713 89
all 18714
imp 18715 89
imp 18716 89
imp 18711 18717
imp 18718 89
imp 18719 89
imp 18707 18720
imp 18721 89
imp 18722 89
imp 18692 18723
imp 18724 89
imp 18725 89
imp 18639 18726
imp 18727 89
imp 18728 89
imp 18632 18729
imp 18730 89
imp 18731 89
all 18732
imp 18733 89
spec 18615 117 2459
s 10257
= 222 18736
imp 18737 89
all 18738
imp 18739 89
* 1 18736
+ 18741 51
= 260 18742
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
imp 18740 18747
imp 18748 89
= 238 224
imp 18750 89
all 18751
imp 18752 89
+ 229 0
= 132 18754
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
imp 18753 18759
imp 18760 89
* 254 295
s 18762
= 174 18763
imp 18764 89
all 18765
imp 18766 89
* 1 18763
+ 18768 17
= 293 18769
imp 18770 89
all 18771
imp 18772 89
imp 18773 89
imp 18767 18774
imp 18775 89
= 7 262
imp 18777 89
all 18778
imp 18779 89
+ 268 5
= 267 18781
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
imp 18780 18786
imp 18787 89
* 300 295
s 18789
= 1597 18790
imp 18791 89
all 18792
imp 18793 89
* 1 18790
+ 18795 1595
= 293 18796
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
imp 18794 18801
imp 18802 89
= 1613 302
imp 18804 89
all 18805
imp 18806 89
+ 307 1611
= 267 18808
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
imp 18807 18813
imp 18814 89
imp 18815 89
imp 18803 18816
imp 18817 89
imp 18788 18818
imp 18776 18819
imp 1590 18820
all 18821
all 18822
all 18823
* 1635 283
s 18825
= 174 18826
imp 18827 89
all 18828
imp 18829 89
* 1 18826
+ 18831 17
= 260 18832
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
imp 18830 18837
imp 18838 89
imp 18839 18412
imp 18840 89
imp 18841 89
imp 18824 18842
imp 18843 89
imp 18844 89
imp 18761 18845
imp 18846 89
imp 18847 89
imp 18749 18848
imp 18849 89
spec 18732 17 2459
mp 18749 2459 2459
mp 18761 2459 2459
= 708 3576
imp 18854 89
all 18855
imp 18856 89
* 707 293
s 18858
= 255 18859
imp 18860 89
all 18861
imp 18862 89
* 1 18859
+ 18864 117
= 889 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 18863 18870
imp 18871 89
* 707 267
s 18873
= 7 18874
imp 18875 89
all 18876
imp 18877 89
* 1 18874
+ 18879 5
= 295 18880
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
imp 18878 18885
imp 18886 89
+ 10544 16003
s 18888
+ 18889 1
* 1177 293
s 18891
= 18890 18892
imp 18893 89
all 18894
imp 18895 89
* 1 18892
+ 18897 18888
= 889 18898
imp 18899 89
all 18900
imp 18901 89
imp 18902 89
imp 18896 18903
imp 18904 89
+ 117 3637
s 18906
+ 18907 1
* 1177 267
s 18909
= 18908 18910
imp 18911 89
all 18912
imp 18913 89
* 1 18910
+ 18915 18906
= 295 18916
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
imp 18914 18921
imp 18922 89
imp 18923 89
imp 18905 18924
imp 18925 89
imp 18887 18926
imp 18872 18927
imp 18857 18928
= 956 4422
imp 18930 89
all 18931
imp 18932 89
* 709 889
s 18934
= 174 18935
imp 18936 89
all 18937
imp 18938 89
* 1 18935
+ 18940 17
= 896 18941
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 18939 18946
imp 18947 89
* 709 295
s 18949
= 7 18950
imp 18951 89
all 18952
imp 18953 89
* 1 18950
+ 18955 5
= 293 18956
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
imp 18954 18961
imp 18962 89
* 1503 889
s 18964
= 13057 18965
imp 18966 89
all 18967
imp 18968 89
* 1 18965
+ 18970 13055
= 896 18971
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 18969 18976
imp 18977 89
* 1503 295
s 18979
= 13072 18980
imp 18981 89
all 18982
imp 18983 89
* 1 18980
+ 18985 13070
= 293 18986
imp 18987 89
all 18988
imp 18989 89
imp 18990 89
imp 18984 18991
imp 18992 89
imp 18993 89
imp 18978 18994
imp 18995 89
imp 18963 18996
imp 18948 18997
imp 18933 18998
all 18999
* 254 896
s 19001
= 174 19002
imp 19003 89
all 19004
imp 19005 89
* 1 19002
+ 19007 17
= 894 19008
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
imp 19006 19013
imp 19014 89
= 7 18641
imp 19016 89
all 19017
imp 19018 89
+ 18646 5
= 889 19020
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 19019 19025
imp 19026 89
* 300 896
s 19028
= 1785 19029
imp 19030 89
all 19031
imp 19032 89
* 1 19029
+ 19034 1783
= 894 19035
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
imp 19033 19040
imp 19041 89
= 1801 18663
imp 19043 89
all 19044
imp 19045 89
+ 18668 1799
= 889 19047
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
imp 19046 19052
imp 19053 89
imp 19054 89
imp 19042 19055
imp 19056 89
imp 19027 19057
imp 19015 19058
imp 17606 19059
all 19060
all 19061
spec 19062 17 2459
spec 19000 5 19063
spec 18929 1 19064
= 8840 3361
imp 19066 89
all 19067
imp 19068 89
= 708 1593
imp 19070 89
all 19071
imp 19072 89
= 8962 5
imp 19074 89
all 19075
imp 19076 89
= 708 5
imp 19078 89
all 19079
imp 19080 89
imp 19077 19081
imp 19073 19082
= 956 17
imp 19084 89
all 19085
imp 19086 89
= 956 5
imp 19088 89
all 19089
imp 19090 89
imp 113 19091
imp 19087 19092
all 19093
spec 130 173 2459
spec 19094 896 19095
spec 19083 3148 19096
mp 1590 19097 2459
spec 107 896 2459
mp 19069 19098 19099
mp 12921 19065 19100
mp 18776 19101 2459
mp 18788 19102 2459
intro 19103
intro 19104
intro 19105
gen 19106
gen 19107
gen 19108
mp 18824 2459 19109
mp 18839 2459 2459
mp 18411 19111 2459
intro 19112
mp 18841 19110 19113
intro 19114
mp 18844 18853 19115
intro 19116
mp 18847 18852 19117
intro 19118
mp 18850 18851 19119
intro 19120
mp 18734 18735 19121
intro 19122
mp 18617 18618 19123
intro 19124
mp 18531 18532 19125
intro 19126
mp 13638 2459 19127
* 12926 283
s 19129
= 1218 19130
imp 19131 89
all 19132
imp 19133 89
* 1 19130
+ 19135 1216
= 260 19136
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 19134 19141
imp 19142 89
= 1715 19130
imp 19144 89
all 19145
imp 19146 89
+ 19135 295
= 260 19148
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 19147 19153
imp 19154 89
* 14085 260
s 19156
= 2164 19157
imp 19158 89
all 19159
imp 19160 89
* 1 19157
+ 19162 293
= 267 19163
imp 19164 89
all 19165
imp 19166 89
imp 19167 89
imp 19161 19168
imp 19169 89
= 7 19157
imp 19171 89
all 19172
imp 19173 89
+ 19162 5
= 267 19175
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
imp 19174 19180
imp 19181 89
imp 19182 17861
imp 19170 19183
* 14204 267
s 19185
= 174 19186
imp 19187 89
all 19188
imp 19189 89
* 1 19186
+ 19191 17
= 295 19192
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
imp 19190 19197
imp 19198 89
= 7 19186
imp 19200 89
all 19201
imp 19202 89
+ 19191 5
= 295 19204
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 19203 19209
imp 19210 89
imp 19211 109
imp 19199 19212
all 19213
= 7 18763
imp 19215 89
all 19216
imp 19217 89
+ 18768 5
= 293 19219
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
imp 19218 19224
imp 19225 89
imp 19226 109
imp 18776 19227
all 19228
all 19229
= 889 610
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 609 19235
imp 19236 89
= 889 285
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
imp 282 19242
imp 19243 89
imp 19244 109
imp 19237 19245
all 19246
all 19247
all 19248
spec 764 283 2459
spec 19249 132 19250
spec 19230 1714 19251
spec 19214 267 19252
spec 19184 17342 19253
mp 19155 19254 2459
= 1234 12928
imp 19256 89
all 19257
imp 19258 89
+ 12933 1232
= 132 19260
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
imp 19259 19265
imp 19266 89
imp 19267 89
imp 19143 19268
= 2164 1635
imp 19270 89
all 19271
imp 19272 89
= 2955 996
imp 19274 89
all 19275
imp 19276 89
* 996 132
s 19278
= 7 19279
imp 19280 89
all 19281
imp 19282 89
* 1 19279
+ 19284 5
= 283 19285
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
imp 19283 19290
imp 19291 89
+ 6690 897
s 19293
+ 19294 1
= 19295 19157
imp 19296 89
all 19297
imp 19298 89
+ 19162 19293
= 267 19300
imp 19301 89
all 19302
imp 19303 89
imp 19304 89
imp 19299 19305
imp 19306 89
+ 117 913
s 19308
+ 19309 1
* 14085 132
s 19311
= 19310 19312
imp 19313 89
all 19314
imp 19315 89
* 1 19312
+ 19317 19308
= 283 19318
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
imp 19316 19323
imp 19324 89
imp 19325 89
imp 19307 19326
imp 19327 89
imp 19292 19328
imp 18707 19329
imp 19277 19330
= 3149 3148
imp 19332 89
all 19333
imp 19334 89
= 174 18587
imp 19336 89
all 19337
imp 19338 89
+ 18592 17
= 295 19340
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
imp 19339 19345
imp 19346 89
* 3148 283
s 19348
= 7 19349
imp 19350 89
all 19351
imp 19352 89
* 1 19349
+ 19354 5
= 260 19355
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 19353 19360
imp 19361 89
= 16944 19186
imp 19363 89
all 19364
imp 19365 89
+ 19191 16942
= 295 19367
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 19366 19372
imp 19373 89
* 14204 283
s 19375
= 16959 19376
imp 19377 89
all 19378
imp 19379 89
* 1 19376
+ 19381 16957
= 260 19382
imp 19383 89
all 19384
imp 19385 89
imp 19386 89
imp 19380 19387
imp 19388 89
imp 19389 89
imp 19374 19390
imp 19391 89
imp 19362 19392
imp 19347 19393
imp 19335 19394
all 19395
imp 12921 18820
all 19397
all 19398
spec 19399 295 2459
spec 19396 5 19400
spec 19331 1 19401
spec 97 1714 2459
mp 19273 19402 19403
mp 18839 19404 2459
mp 18411 19405 2459
mp 19143 2459 2459
intro 19407
intro 19408
mp 19269 19406 19409
intro 19410
dne 19411
mp 19143 19255 19412
mp 18325 2459 19413
= 1728 12928
imp 19415 89
all 19416
imp 19417 89
+ 12933 267
= 132 19419
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
imp 19418 19424
imp 19425 89
= 1715 19312
imp 19427 89
all 19428
imp 19429 89
+ 19317 295
= 283 19431
imp 19432 89
all 19433
imp 19434 89
imp 19435 89
imp 19430 19436
imp 19437 89
= 7 19312
imp 19439 89
all 19440
imp 19441 89
+ 19317 5
= 283 19443
imp 19444 89
all 19445
imp 19446 89
imp 19447 89
imp 19442 19448
imp 19449 89
imp 19450 18114
imp 19438 19451
= 174 19376
imp 19453 89
all 19454
imp 19455 89
+ 19381 17
= 260 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19456 19462
imp 19463 89
= 7 19376
imp 19465 89
all 19466
imp 19467 89
+ 19381 5
= 260 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 19468 19474
imp 19475 89
imp 19476 109
imp 19464 19477
all 19478
imp 18788 109
imp 276 19480
all 19481
all 19482
= 295 610
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
imp 609 19488
imp 19489 89
imp 18661 109
imp 19490 19491
all 19492
all 19493
all 19494
spec 764 117 2459
spec 19495 17 19496
spec 19483 1714 19497
spec 19479 260 19498
spec 19452 17344 19499
mp 19426 19500 2459
mp 19267 2459 2459
intro 19502
intro 19503
mp 19269 19406 19504
intro 19505
dne 19506
mp 19267 19501 19507
mp 18326 19414 19508
intro 19509
mp 18329 19128 19510
intro 19511
mp 18332 18457 19512
intro 19513
mp 18455 18456 19514
intro 19515
mp 18444 2459 19516
intro 19517
gen 19518
mp 18413 18430 19519
intro 19520
dne 19521
mp 18399 2459 19522
intro 19523
gen 19524
mp 18355 18385 19525
intro 19526
dne 19527
intro 19528
mp 1562 2459 2459
intro 19530
intro 19531
mp 1564 2459 19532
intro 19533
dne 19534
mp 1562 19529 19535
intro 19536
mp 1550 2459 2459
intro 19538
intro 19539
mp 1564 2459 19540
intro 19541
dne 19542
mp 1550 19537 19543
intro 19544
mp 1565 2459 2459
intro 19546
intro 19547
mp 1567 2459 19548
intro 19549
dne 19550
mp 1565 19545 19551
intro 19552
mp 1004 2459 2459
intro 19554
intro 19555
mp 1567 2459 19556
intro 19557
dne 19558
mp 1004 19553 19559
intro 19560
mp 1568 2459 2459
intro 19562
intro 19563
mp 1570 2459 19564
intro 19565
dne 19566
mp 1568 19561 19567
intro 19568
mp 253 2459 2459
intro 19570
intro 19571
mp 1570 2459 19572
intro 19573
dne 19574
mp 253 19569 19575
intro 19576
mp 1571 2459 2459
intro 19578
intro 19579
mp 1573 2459 19580
intro 19581
dne 19582
mp 1571 19577 19583
intro 19584
mp 237 2459 2459
intro 19586
intro 19587
mp 1573 2459 19588
intro 19589
dne 19590
mp 237 19585 19591
intro 19592
mp 1574 19593 2459
mp 18338 2459 19594
intro 19595
gen 19596
mp 1576 2459 19597
intro 19598
dne 19599
mp 18324 2459 19600
intro 19601
gen 19602
mp 1579 2459 19603
intro 19604
dne 19605
mp 18311 2459 19606
intro 19607
gen 19608
mp 1582 2459 19609
intro 19610
dne 19611
mp 18310 2459 19612
intro 19613
gen 19614
mp 1585 2459 19615
intro 19616
dne 19617
intro 19618
gen 19619
gen 19620
gen 19621
gen 19622
gen 19623
mp 1713 18235 19624
intro 19625
s 11724
+ 19627 1
= 19628 1505
imp 19629 89
all 19630
imp 19631 89
+ 1510 11724
= 17 19633
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
imp 19632 19638
imp 19639 89
imp 19640 89
imp 1502 19641
imp 19642 89
imp 19643 89
imp 1095 19644
imp 19645 89
imp 19646 89
all 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
= 174 1714
imp 19653 89
all 19654
imp 19655 89
imp 19656 2488
all 19657
all 19658
s 938
* 19660 5
s 19661
= 708 19662
imp 19663 89
all 19664
imp 19665 89
* 1 19662
+ 19667 132
= 17 19668
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
imp 19666 19673
imp 19674 89
imp 19675 89
imp 19659 19676
imp 19677 89
imp 19678 89
imp 1095 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
= 255 19662
imp 19688 89
all 19689
imp 19690 89
+ 19667 117
= 17 19692
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
imp 19691 19697
imp 19698 89
imp 19699 89
imp 19659 19700
imp 19701 89
imp 19702 89
imp 1095 19703
imp 19704 89
imp 19705 89
all 19706
imp 19707 89
imp 19708 89
all 19709
imp 19710 89
imp 19711 109
imp 19687 19712
= 174 1635
imp 19714 89
all 19715
imp 19716 89
imp 19717 2536
all 19718
all 19719
= 708 1031
imp 19721 89
all 19722
imp 19723 89
+ 1036 132
= 17 19725
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 19724 19730
imp 19731 89
imp 19732 89
imp 19720 19733
imp 19734 89
imp 19735 89
imp 1095 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
imp 19741 89
all 19742
imp 19743 89
= 255 1031
imp 19745 89
all 19746
imp 19747 89
+ 1036 117
= 17 19749
imp 19750 89
all 19751
imp 19752 89
imp 19753 89
imp 19748 19754
imp 19755 89
imp 19756 89
imp 19720 19757
imp 19758 89
imp 19759 89
imp 1095 19760
imp 19761 89
imp 19762 89
all 19763
imp 19764 89
imp 19765 89
all 19766
imp 19767 89
imp 19768 109
imp 19744 19769
all 19770
imp 1407 2617
all 19772
all 19773
imp 19774 1478
imp 19775 89
imp 19776 89
imp 1095 19777
imp 19778 89
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
all 19783
imp 19784 89
imp 19774 1442
imp 19786 89
imp 19787 89
imp 1095 19788
imp 19789 89
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
all 19794
imp 19795 89
imp 19796 109
imp 19785 19797
all 19798
all 19799
spec 1494 117 2459
spec 19800 173 19801
spec 19771 1 19802
spec 19713 1531 19803
mp 1530 19804 2459
s 11258
+ 19806 1
= 19807 19662
imp 19808 89
all 19809
imp 19810 89
+ 19667 11258
= 17 19812
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 19811 19817
imp 19818 89
imp 19819 89
imp 19659 19820
imp 19821 89
imp 19822 89
imp 1095 19823
imp 19824 89
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
all 19829
imp 19830 89
imp 2518 19831
imp 1170 2536
all 19833
all 19834
s 12523
+ 19836 1
= 19837 1179
imp 19838 89
all 19839
imp 19840 89
+ 1184 12523
= 17 19842
imp 19843 89
all 19844
imp 19845 89
imp 19846 89
imp 19841 19847
imp 19848 89
imp 19849 89
imp 19835 19850
imp 19851 89
imp 19852 89
imp 1095 19853
imp 19854 89
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
imp 2550 19861
all 19862
spec 1207 117 2459
spec 19863 17 19864
spec 19832 5 19865
mp 1489 19866 2459
mp 19652 19805 19867
intro 19868
intro 19869
gen 19870
gen 19871
gen 19872
gen 19873
mp 1538 19626 19874
intro 19875
= 708 1505
imp 19877 89
all 19878
imp 19879 89
+ 1510 132
= 17 19881
imp 19882 89
all 19883
imp 19884 89
imp 19885 89
imp 19880 19886
imp 19887 89
imp 19888 89
imp 1502 19889
imp 19890 89
imp 19891 89
imp 1095 19892
imp 19893 89
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 1530 109
imp 19900 19901
all 19902
all 19903
imp 1493 19904
all 19905
imp 1099 1151
all 19907
all 19908
= 708 240
imp 19910 89
all 19911
imp 19912 89
+ 245 132
= 17 19914
imp 19915 89
all 19916
imp 19917 89
imp 19918 89
imp 19913 19919
imp 19920 89
imp 19921 89
imp 19909 19922
imp 19923 89
imp 19924 89
imp 1095 19925
imp 19926 89
imp 19927 89
all 19928
imp 19929 89
imp 19930 89
all 19931
imp 19932 89
imp 19909 1343
imp 19934 89
imp 19935 89
imp 1095 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 19944 109
imp 19933 19945
all 19946
all 19947
ind 1493
imp 1099 1423
all 19950
all 19951
imp 19952 1343
imp 19953 89
imp 19954 89
imp 1095 19955
imp 19956 89
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
all 19961
imp 19962 89
imp 19963 1355
spec 1357 17 2459
spec 19964 1 19965
mp 19944 19966 2459
subst 15757 1 51 19967 15765
spec 19964 5 19965
mp 19933 19969 2459
subst 1766 51 1 19968 19970
intro 19971
intro 19972
gen 19973
gen 19974
mp 19948 19949 19975
= 17 4985
imp 19977 89
imp 2518 19978
imp 19979 89
imp 19980 89
all 19981
= 174 293
imp 19983 89
all 19984
imp 19985 89
imp 19986 2536
all 19987
all 19988
= 255 958
imp 19990 89
all 19991
imp 19992 89
+ 963 117
= 17 19994
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19993 19999
imp 20000 89
imp 20001 89
imp 19989 20002
imp 20003 89
imp 20004 89
imp 1095 20005
imp 20006 89
imp 20007 89
all 20008
imp 20009 89
imp 20010 89
all 20011
imp 20012 89
= 5 4842
imp 20014 89
imp 20013 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 19711 20020
imp 19835 1392
imp 20022 89
imp 20023 89
imp 1095 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
= 5 1693
imp 20033 89
imp 19796 20034
imp 20035 89
imp 20036 89
all 20037
imp 20038 89
imp 20032 20039
all 20040
spec 1464 117 2459
spec 20041 17 20042
spec 20021 5 20043
mp 19900 20044 2459
= 17 4842
imp 20046 89
imp 20013 20047
imp 20048 89
imp 20049 89
all 20050
= 255 2244
imp 20052 89
all 20053
imp 20054 89
+ 2249 117
= 17 20056
imp 20057 89
all 20058
imp 20059 89
imp 20060 89
imp 20055 20061
imp 20062 89
imp 20063 89
imp 2870 20064
imp 20065 89
imp 20066 89
imp 1095 20067
imp 20068 89
imp 20069 89
all 20070
imp 20071 89
imp 20072 89
all 20073
imp 20074 89
imp 20075 20034
imp 20076 89
imp 20077 89
all 20078
imp 20079 89
imp 19768 20080
imp 1170 2617
all 20082
all 20083
imp 20084 1392
imp 20085 89
imp 20086 89
imp 1095 20087
imp 20088 89
imp 20089 89
all 20090
imp 20091 89
imp 20092 89
all 20093
imp 20094 89
= 5 11500
imp 20096 89
imp 3073 20097
imp 20098 89
imp 20099 89
all 20100
imp 20101 89
imp 20095 20102
all 20103
spec 1464 132 2459
spec 20104 117 20105
spec 20081 5 20106
mp 19687 20107 2459
= 117 17
= 11214 1
mp 20046 2459 2459
intro 20111
intro 20112
mp 20048 2459 20113
intro 20114
dne 20115
subst 5075 17 4842 20116 5077
= 11214 1693
= 708 958
imp 20119 89
all 20120
imp 20121 89
+ 963 132
= 17 20123
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
imp 20122 20128
imp 20129 89
imp 20130 89
imp 19989 20131
imp 20132 89
imp 20133 89
imp 1095 20134
imp 20135 89
imp 20136 89
all 20137
imp 20138 89
imp 20139 89
all 20140
imp 20141 89
imp 20075 1766
imp 2881 20143
= 708 1652
imp 20145 89
all 20146
imp 20147 89
+ 1657 132
= 17 20149
imp 20150 89
all 20151
imp 20152 89
imp 20153 89
imp 20148 20154
imp 20155 89
imp 20156 89
imp 3018 20157
imp 20158 89
imp 20159 89
imp 1095 20160
imp 20161 89
imp 20162 89
all 20163
imp 20164 89
imp 20165 89
all 20166
imp 20167 89
= 255 1652
imp 20169 89
all 20170
imp 20171 89
+ 1657 117
= 17 20173
imp 20174 89
all 20175
imp 20176 89
imp 20177 89
imp 20172 20178
imp 20179 89
imp 20180 89
imp 3018 20181
imp 20182 89
imp 20183 89
imp 1095 20184
imp 20185 89
imp 20186 89
all 20187
imp 20188 89
imp 20189 89
all 20190
imp 20191 89
imp 20192 109
imp 20168 20193
all 20194
spec 20195 5 2459
spec 20144 1 20196
= 117 1100
imp 20198 89
imp 20142 20199
mp 20142 2459 2459
intro 20201
intro 20202
mp 20200 2459 20203
intro 20204
dne 20205
mp 20142 20197 20206
mp 20013 2459 2459
intro 20208
intro 20209
mp 20048 2459 20210
intro 20211
dne 20212
mp 20013 20207 20213
refl 1100
law 20215
subst 20118 5 1 20214 20216
subst 20110 4842 17 20117 20217
mp 20198 2459 2459
intro 20219
intro 20220
mp 20200 2459 20221
intro 20222
dne 20223
subst 5209 1100 17 20218 20224
mp 20109 2459 20225
intro 20226
gen 20227
mp 20051 20108 20228
intro 20229
dne 20230
mp 37 2459 20231
intro 20232
gen 20233
mp 19982 20045 20234
intro 20235
dne 20236
intro 20237
intro 20238
gen 20239
gen 20240
intro 20241
gen 20242
mp 19906 19976 20243
gen 20244
mp 1495 19876 20245
intro 20246
imp 19982 89
= 117 4842
imp 20249 89
imp 20013 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
* 709 17
s 20256
= 7 20257
imp 20258 89
all 20259
imp 20260 89
* 1 20257
+ 20262 5
= 117 20263
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
imp 20261 20268
imp 20269 89
imp 20270 89
all 20271
= 283 470
imp 20273 89
all 20274
imp 20275 89
imp 20276 89
imp 459 20277
imp 20278 89
imp 20279 89
all 20280
imp 20281 89
all 20282
spec 487 5 2459
spec 20283 1 20284
spec 485 117 20285
= 132 1693
imp 20287 89
imp 20075 20288
imp 20289 89
imp 20290 89
all 20291
imp 20292 89
spec 20291 1 2459
= 132 1088
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
imp 1087 20299
imp 20300 89
= 260 2480
imp 20302 89
all 20303
imp 20304 89
imp 20305 89
imp 2479 20306
imp 20307 89
imp 18423 20308
imp 2473 20309
all 20310
all 20311
= 174 2493
imp 20313 89
all 20314
imp 20315 89
+ 2498 17
= 132 20317
imp 20318 89
all 20319
imp 20320 89
imp 20321 89
imp 20316 20322
imp 20323 89
imp 20324 89
imp 20312 20325
imp 20326 89
imp 20327 89
imp 20301 20328
imp 20329 89
imp 20330 89
all 20331
imp 20332 89
spec 20011 17 2459
* 51 17
s 20335
= 222 20336
imp 20337 89
all 20338
imp 20339 89
* 1 20336
+ 20341 51
= 117 20342
imp 20343 89
all 20344
imp 20345 89
imp 20346 89
imp 20340 20347
imp 20348 89
* 1103 132
s 20350
= 1410 20351
imp 20352 89
all 20353
imp 20354 89
* 1 20351
+ 20356 1408
= 283 20357
imp 20358 89
all 20359
imp 20360 89
imp 20361 89
imp 20355 20362
imp 20363 89
imp 878 20364
imp 1407 20365
all 20366
all 20367
imp 20368 20271
imp 20369 89
imp 20370 89
imp 20349 20371
imp 20372 89
spec 20331 5 2459
mp 20349 2459 2459
= 255 1714
imp 20376 89
all 20377
imp 20378 89
= 7 535
imp 20380 89
all 20381
imp 20382 89
* 1 535
+ 20384 5
= 260 20385
imp 20386 89
all 20387
imp 20388 89
imp 20389 89
imp 20383 20390
imp 20391 89
* 300 283
s 20393
= 2475 20394
imp 20395 89
all 20396
imp 20397 89
* 1 20394
+ 20399 316
= 260 20400
imp 20401 89
all 20402
imp 20403 89
imp 20404 89
imp 20398 20405
imp 20406 89
imp 20392 20407
imp 20379 20408
* 1103 260
s 20410
= 2523 20411
imp 20412 89
all 20413
imp 20414 89
* 1 20411
+ 20416 2521
= 267 20417
imp 20418 89
all 20419
imp 20420 89
imp 20421 89
imp 20415 20422
imp 20423 89
imp 674 20424
imp 19717 20425
all 20426
spec 20427 5 2459
spec 20409 1 20428
= 3050 940
imp 20430 89
all 20431
imp 20432 89
= 3262 5
imp 20434 89
all 20435
imp 20436 89
= 255 5
imp 20438 89
all 20439
imp 20440 89
imp 20437 20441
imp 5911 20442
= 708 17
imp 20444 89
all 20445
imp 20446 89
imp 113 19081
imp 20447 20448
all 20449
spec 130 6 2459
spec 20450 260 20451
spec 20443 938 20452
mp 1407 20453 2459
spec 107 260 2459
mp 20433 20454 20455
mp 1499 20429 20456
mp 878 20457 2459
intro 20458
intro 20459
gen 20460
gen 20461
mp 20368 2459 20462
mp 20270 20463 2459
intro 20464
mp 20370 20375 20465
intro 20466
mp 20373 20374 20467
intro 20468
mp 20333 20334 20469
intro 20470
mp 20013 2459 20471
* 1503 17
s 20473
= 1314 20474
imp 20475 89
all 20476
imp 20477 89
* 1 20474
+ 20479 1312
= 117 20480
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
imp 20478 20485
imp 20486 89
= 708 20474
imp 20488 89
all 20489
imp 20490 89
+ 20479 132
= 117 20492
imp 20493 89
all 20494
imp 20495 89
imp 20496 89
imp 20491 20497
imp 20498 89
* 19660 117
s 20500
= 956 20501
imp 20502 89
all 20503
imp 20504 89
* 1 20501
+ 20506 283
= 132 20507
imp 20508 89
all 20509
imp 20510 89
imp 20511 89
imp 20505 20512
imp 20513 89
= 7 20501
imp 20515 89
all 20516
imp 20517 89
+ 20506 5
= 132 20519
imp 20520 89
all 20521
imp 20522 89
imp 20523 89
imp 20518 20524
imp 20525 89
imp 20526 5209
imp 20514 20527
* 1010 132
s 20529
= 174 20530
imp 20531 89
all 20532
imp 20533 89
* 1 20530
+ 20535 17
= 283 20536
imp 20537 89
all 20538
imp 20539 89
imp 20540 89
imp 20534 20541
imp 20542 89
= 7 20530
imp 20544 89
all 20545
imp 20546 89
+ 20535 5
= 283 20548
imp 20549 89
all 20550
imp 20551 89
imp 20552 89
imp 20547 20553
imp 20554 89
imp 20555 109
imp 20543 20556
all 20557
= 174 535
imp 20559 89
all 20560
imp 20561 89
+ 20384 17
= 260 20563
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
imp 20562 20568
imp 20569 89
imp 20392 109
imp 20570 20571
all 20572
all 20573
= 267 610
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
imp 609 20579
imp 20580 89
= 267 285
imp 20582 89
all 20583
imp 20584 89
imp 20585 89
imp 282 20586
imp 20587 89
imp 20588 109
imp 20581 20589
all 20590
all 20591
all 20592
spec 764 17 2459
spec 20593 5 20594
spec 20574 707 20595
spec 20558 117 20596
spec 20528 4842 20597
mp 20499 20598 2459
= 956 709
imp 20600 89
all 20601
imp 20602 89
= 939 938
imp 20604 89
all 20605
imp 20606 89
* 938 117
s 20608
= 7 20609
imp 20610 89
all 20611
imp 20612 89
* 1 20609
+ 20614 5
= 132 20615
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
imp 20613 20620
imp 20621 89
= 1138 20501
imp 20623 89
all 20624
imp 20625 89
+ 20506 1136
= 132 20627
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
imp 20626 20632
imp 20633 89
imp 20622 20634
imp 20607 20635
imp 1499 20365
all 20637
spec 20638 132 2459
spec 20636 1 20639
spec 97 707 2459
mp 20603 20640 20641
mp 20270 20642 2459
mp 20487 20599 20643
mp 20249 20472 20644
intro 20645
mp 20252 20294 20646
intro 20647
mp 20293 2459 20648
intro 20649
gen 20650
mp 20272 20286 20651
intro 20652
dne 20653
intro 20654
mp 1391 2459 2459
intro 20656
intro 20657
mp 1393 2459 20658
intro 20659
dne 20660
mp 1391 20655 20661
intro 20662
mp 1173 2459 2459
intro 20664
intro 20665
mp 1393 2459 20666
intro 20667
dne 20668
mp 1173 20663 20669
intro 20670
mp 1394 2459 2459
intro 20672
intro 20673
mp 1396 2459 20674
intro 20675
dne 20676
mp 1394 20671 20677
intro 20678
mp 1095 2459 2459
intro 20680
intro 20681
mp 1396 2459 20682
intro 20683
dne 20684
mp 1095 20679 20685
intro 20686
mp 1397 20687 2459
mp 20255 2459 20688
intro 20689
gen 20690
mp 1399 2459 20691
intro 20692
dne 20693
mp 20248 2459 20694
intro 20695
gen 20696
mp 1402 2459 20697
intro 20698
dne 20699
intro 20700
gen 20701
gen 20702
gen 20703
mp 1465 20247 20704
intro 20705
= 118 132
imp 20707 89
all 20708
imp 20709 89
imp 20710 523
imp 137 196
imp 20712 89
imp 20711 20713
imp 20714 89
imp 20715 89
all 20716
imp 20717 89
spec 20716 1 2459
intro 2459
mp 1370 2459 20720
mp 122 2459 2459
intro 20722
dne 20723
intro 20724
mp 1371 20721 20725
intro 20726
mp 1374 20719 20727
intro 20728
mp 20718 2459 20729
intro 20730
gen 20731
mp 208 5342 20732
intro 20733
dne 20734
mp 1377 2459 20735
intro 20736
+ 1 0
= 20738 5
imp 209 20739
= 0 0
imp 113 20741
imp 20742 89
imp 20740 20743
imp 20744 89
spec 1375 0 2459
= 10660 1
spec 218 5 5443
mp 209 20748 2459
mp 113 20749 2459
add0 1
law 20751
subst 20747 1 5 20750 20752
intro 20753
mp 20740 2459 20754
intro 10649
mp 20742 20755 20756
intro 20757
mp 20745 20746 20758
intro 20759
mp 1377 2459 20760
intro 20761
mp 205 20737 20762
intro 20763
dne 20764
gen 20765
gen 20766
mp 1379 20706 20767
intro 20768
+ 5 70
= 11387 20770
imp 20771 89
all 20772
imp 20773 89
spec 1365 0 2459
* 5 0
+ 1 20776
= 20777 20777
spec 20772 0 2459
refl 20777
law 20780
mp 20778 20779 20781
intro 20782
mp 20774 20775 20783
intro 20784
gen 20785
gen 20786
mp 1369 20769 20787
intro 20788
= 708 20336
imp 20790 89
all 20791
imp 20792 89
+ 20341 132
= 117 20794
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
imp 20793 20799
imp 20800 89
= 7 20336
imp 20802 89
all 20803
imp 20804 89
+ 20341 5
= 117 20806
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
imp 20805 20811
imp 20812 89
imp 20813 17220
imp 20801 20814
= 174 224
imp 20816 89
all 20817
imp 20818 89
+ 229 17
= 132 20820
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
imp 20819 20825
imp 20826 89
= 7 224
imp 20828 89
all 20829
imp 20830 89
+ 229 5
= 132 20832
imp 20833 89
all 20834
imp 20835 89
imp 20836 89
imp 20831 20837
imp 20838 89
imp 20839 109
imp 20827 20840
all 20841
= 260 610
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 609 20847
imp 20848 89
= 260 285
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 282 20854
imp 20855 89
imp 20856 109
imp 20849 20857
all 20858
all 20859
all 20860
spec 764 5 2459
spec 20861 1 20862
spec 762 0 20863
spec 20842 17 20864
spec 20815 51 20865
mp 1342 20866 2459
mp 1095 20867 2459
intro 20868
mp 1342 2459 2459
intro 20870
intro 20871
mp 1344 2459 20872
intro 20873
dne 20874
mp 1342 20869 20875
intro 20876
mp 1330 2459 2459
intro 20878
intro 20879
mp 1344 2459 20880
intro 20881
dne 20882
mp 1330 20877 20883
intro 20884
mp 1345 2459 2459
intro 20886
intro 20887
mp 1347 2459 20888
intro 20889
dne 20890
mp 1345 20885 20891
intro 20892
mp 1347 2459 20682
intro 20894
dne 20895
mp 1095 20893 20896
intro 20897
mp 1348 20898 2459
mp 17067 2459 20899
intro 20900
gen 20901
mp 1350 2459 20902
intro 20903
dne 20904
mp 1304 2459 20905
intro 20906
gen 20907
mp 1353 2459 20908
intro 20909
dne 20910
intro 20911
gen 20912
gen 20913
mp 1358 20789 20914
intro 20915
imp 2282 89
imp 17067 20917
imp 20918 89
imp 13226 89
imp 5736 89
= 132 0
imp 20922 89
imp 5828 20923
imp 20924 89
* 51 132
s 20926
= 1728 20927
imp 20928 89
all 20929
imp 20930 89
* 1 20927
+ 20932 267
= 283 20933
imp 20934 89
all 20935
imp 20936 89
imp 20937 89
imp 20931 20938
imp 20939 89
= 7 20927
imp 20941 89
all 20942
imp 20943 89
+ 20932 5
= 283 20945
imp 20946 89
all 20947
imp 20948 89
imp 20949 89
imp 20944 20950
imp 20951 89
imp 20952 10077
imp 20940 20953
= 174 18736
imp 20955 89
all 20956
imp 20957 89
+ 18741 17
= 260 20959
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
imp 20958 20964
imp 20965 89
= 7 18736
imp 20967 89
all 20968
imp 20969 89
+ 18741 5
= 260 20971
imp 20972 89
all 20973
imp 20974 89
imp 20975 89
imp 20970 20976
imp 20977 89
imp 20978 109
imp 20966 20979
all 20980
spec 19483 0 19497
spec 20981 283 20982
spec 20954 51 20983
mp 1267 20984 2459
mp 237 20985 2459
mp 5828 2459 20986
= 939 20336
imp 20988 89
all 20989
imp 20990 89
+ 20341 260
= 117 20992
imp 20993 89
all 20994
imp 20995 89
imp 20996 89
imp 20991 20997
imp 20998 89
imp 20813 5713
imp 20999 21000
spec 20842 132 20864
spec 21001 0 21002
mp 1279 21003 2459
mp 253 21004 2459
mp 20922 20987 21005
intro 21006
intro 21007
mp 1279 2459 2459
intro 21009
intro 21010
mp 1281 2459 21011
intro 21012
dne 21013
mp 1279 21008 21014
intro 21015
mp 1267 2459 2459
intro 21017
intro 21018
mp 1281 2459 21019
intro 21020
dne 21021
mp 1267 21016 21022
intro 21023
mp 1282 2459 2459
intro 21025
intro 21026
mp 1284 2459 21027
intro 21028
dne 21029
mp 1282 21024 21030
intro 21031
mp 1255 2459 2459
intro 21033
intro 21034
mp 1284 2459 21035
intro 21036
dne 21037
mp 1255 21032 21038
intro 21039
mp 1285 2459 2459
intro 21041
intro 21042
mp 1287 2459 21043
intro 21044
dne 21045
mp 1285 21040 21046
intro 21047
mp 1287 2459 19572
intro 21049
dne 21050
mp 253 21048 21051
intro 21052
mp 1288 2459 2459
intro 21054
intro 21055
mp 1290 2459 21056
intro 21057
dne 21058
mp 1288 21053 21059
intro 21060
mp 1290 2459 19588
intro 21062
dne 21063
mp 237 21061 21064
intro 21065
mp 1291 21066 2459
mp 20925 2459 21067
intro 21068
gen 21069
mp 1293 2459 21070
intro 21071
dne 21072
mp 20921 2459 21073
intro 21074
gen 21075
mp 1296 2459 21076
intro 21077
dne 21078
mp 20920 2459 21079
intro 21080
gen 21081
mp 1299 2459 21082
intro 21083
dne 21084
mp 20919 2459 21085
intro 21086
gen 21087
mp 1302 2459 21088
intro 21089
dne 21090
intro 21091
gen 21092
gen 21093
gen 21094
gen 21095
mp 1311 20916 21096
intro 21097
imp 1403 89
all 21099
imp 21100 89
imp 1211 21101
all 21102
imp 1354 89
all 21104
imp 21105 89
ind 1211
spec 21104 51 2459
spec 1134 1 2459
mp 1134 21108 21109
intro 21110
mp 21106 21107 21111
imp 1530 89
all 21113
imp 21114 89
spec 21113 11082 2459
s 11076
+ 21117 1
= 21118 1505
imp 21119 89
all 21120
imp 21121 89
+ 1510 11076
= 17 21123
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
imp 21122 21128
imp 21129 89
imp 21130 89
imp 1502 21131
imp 21132 89
imp 21133 89
imp 1095 21134
imp 21135 89
imp 21136 89
all 21137
imp 21138 89
imp 21139 89
all 21140
imp 21141 89
imp 1453 21142
imp 816 2488
all 21144
all 21145
imp 21146 1155
imp 21147 89
imp 21148 89
imp 1095 21149
imp 21150 89
imp 21151 89
all 21152
imp 21153 89
imp 21154 89
all 21155
imp 21156 89
imp 1170 2488
all 21158
all 21159
= 19807 1179
imp 21161 89
all 21162
imp 21163 89
+ 1184 11258
= 17 21165
imp 21166 89
all 21167
imp 21168 89
imp 21169 89
imp 21164 21170
imp 21171 89
imp 21172 89
imp 21160 21173
imp 21174 89
imp 21175 89
imp 1095 21176
imp 21177 89
imp 21178 89
all 21179
imp 21180 89
imp 21181 89
all 21182
imp 21183 89
imp 21157 21184
all 21185
spec 1207 17 2459
spec 21186 5 21187
spec 21143 1 21188
mp 1166 21189 2459
mp 1204 21116 21190
intro 21191
mp 21115 2459 21192
intro 21193
gen 21194
mp 1210 2459 21195
intro 21196
dne 21197
intro 21198
gen 21199
mp 21103 21112 21200
gen 21201
mp 1213 21098 21202
intro 21203
* 283 267
s 21205
+ 21206 1
= 21207 19662
imp 21208 89
all 21209
imp 21210 89
+ 19667 21205
= 17 21212
imp 21213 89
all 21214
imp 21215 89
imp 21216 89
imp 21211 21217
imp 21218 89
imp 21219 89
imp 19659 21220
imp 21221 89
imp 21222 89
imp 1095 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
imp 18368 477
imp 19656 21232
all 21233
all 21234
imp 21235 89
imp 21219 21236
imp 21237 89
imp 21238 89
all 21239
imp 21240 89
imp 21241 89
all 21242
imp 674 477
imp 19717 21244
all 21245
all 21246
imp 21247 89
imp 19756 21248
imp 21249 89
imp 21250 89
all 21251
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
= 293 824
imp 21257 89
all 21258
imp 21259 89
imp 21260 89
imp 822 21261
imp 21262 89
imp 21263 477
imp 816 21264
all 21265
all 21266
imp 21267 89
imp 812 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
all 21276
all 21277
spec 847 5 2459
spec 21278 1 21279
spec 845 254 21280
spec 21256 2047 21281
* 260 295
s 21283
+ 21284 1
= 21285 1031
imp 21286 89
all 21287
imp 21288 89
+ 1036 21283
= 17 21290
imp 21291 89
all 21292
imp 21293 89
imp 21294 89
imp 21289 21295
imp 21296 89
imp 21297 89
imp 19720 21298
imp 21299 89
imp 21300 89
imp 1095 21301
imp 21302 89
imp 21303 89
all 21304
imp 21305 89
imp 21306 89
all 21307
imp 21308 89
imp 5520 2617
all 21310
all 21311
* 267 293
s 21313
+ 21314 1
= 21315 5526
imp 21316 89
all 21317
imp 21318 89
+ 5531 21313
= 17 21320
imp 21321 89
all 21322
imp 21323 89
imp 21324 89
imp 21319 21325
imp 21326 89
imp 21327 89
imp 21312 21328
imp 21329 89
imp 21330 89
imp 1095 21331
imp 21332 89
imp 21333 89
all 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
= 117 1088
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
imp 1087 21344
imp 21345 89
= 283 2528
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 2527 21351
imp 21352 89
imp 20279 21353
imp 19717 21354
all 21355
all 21356
= 117 21290
imp 21358 89
all 21359
imp 21360 89
imp 21361 89
imp 21289 21362
imp 21363 89
imp 21364 89
imp 21357 21365
imp 21366 89
imp 21367 89
imp 21346 21368
imp 21369 89
imp 21370 89
all 21371
imp 21372 89
spec 21337 5 2459
spec 21371 1 2459
= 238 940
imp 21376 89
all 21377
imp 21378 89
imp 20952 20813
imp 21379 21380
spec 21234 0 2459
spec 21381 51 21382
spec 373 283 2459
mp 5555 21383 21384
mp 237 21385 2459
mp 1095 2459 21386
= 5 267
imp 21388 89
* 1103 283
s 21390
= 2475 21391
imp 21392 89
all 21393
imp 21394 89
* 1 21391
+ 21396 316
= 260 21397
imp 21398 89
all 21399
imp 21400 89
imp 21401 89
imp 21395 21402
imp 21403 89
+ 1103 1
= 21405 1714
imp 21406 89
all 21407
imp 21408 89
+ 300 1
= 21410 1635
imp 21411 89
all 21412
imp 21413 89
= 7 302
imp 21415 89
all 21416
imp 21417 89
+ 307 5
= 267 21419
imp 21420 89
all 21421
imp 21422 89
imp 21423 89
imp 21418 21424
imp 21425 89
= 7 321
imp 21427 89
all 21428
imp 21429 89
+ 326 5
= 283 21431
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
imp 21430 21436
imp 21437 89
imp 21426 21438
imp 21414 21439
imp 831 18368
imp 5520 21441
all 21442
spec 21443 6 2459
spec 21440 12560 21444
= 21410 6
imp 21446 89
all 21447
imp 21448 89
imp 20441 21449
spec 180 6 2459
spec 21450 267 21451
mp 2473 21452 2459
mp 21409 21445 21453
= 255 293
imp 21455 89
all 21456
imp 21457 89
= 2523 302
imp 21459 89
all 21460
imp 21461 89
+ 307 2521
= 267 21463
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
imp 21462 21468
imp 21469 89
imp 18788 21470
imp 21458 21471
* 1103 267
s 21473
= 2604 21474
imp 21475 89
all 21476
imp 21477 89
* 1 21474
+ 21479 1231
= 295 21480
imp 21481 89
all 21482
imp 21483 89
imp 21484 89
imp 21478 21485
imp 21486 89
imp 831 21487
imp 2224 21488
all 21489
spec 21490 5 2459
spec 21472 1 21491
mp 2473 21492 2459
all 21443
= 174 3148
imp 21495 89
all 21496
imp 21497 89
imp 21498 864
all 21499
all 21500
= 255 1635
imp 21502 89
all 21503
imp 21504 89
imp 292 18788
imp 21505 21506
imp 21501 21507
= 174 3361
imp 21509 89
all 21510
imp 21511 89
* 173 293
s 21513
= 7 21514
imp 21515 89
all 21516
imp 21517 89
* 1 21514
+ 21519 5
= 889 21520
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
imp 21518 21525
imp 21526 89
imp 21527 831
imp 21512 21528
all 21529
all 21530
imp 18368 831
imp 5520 21532
imp 21531 21533
all 21534
* 173 889
s 21536
= 7 21537
imp 21538 89
all 21539
imp 21540 89
* 1 21537
+ 21542 5
= 896 21543
imp 21544 89
all 21545
imp 21546 89
imp 21547 89
imp 21541 21548
imp 21549 89
imp 21550 863
imp 659 21551
all 21552
all 21553
imp 674 863
imp 871 21555
imp 21554 21556
all 21557
all 21558
* 173 896
s 21560
= 7 21561
imp 21562 89
all 21563
imp 21564 89
* 1 21561
+ 21566 5
= 894 21567
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 21565 21572
imp 21573 89
= 889 667
imp 21575 89
all 21576
imp 21577 89
imp 21578 89
imp 665 21579
imp 21580 89
imp 21574 21581
imp 659 21582
all 21583
all 21584
= 295 777
imp 21586 89
all 21587
imp 21588 89
imp 21589 89
imp 775 21590
imp 21591 89
imp 21592 21527
imp 871 21593
imp 21585 21594
all 21595
all 21596
all 21597
* 173 894
s 21599
= 7 21600
imp 21601 89
all 21602
imp 21603 89
* 1 21600
+ 21605 5
= 1593 21606
imp 21607 89
all 21608
imp 21609 89
imp 21610 89
imp 21604 21611
imp 21612 89
imp 21613 674
imp 659 21614
all 21615
all 21616
imp 878 21550
imp 871 21618
imp 21617 21619
all 21620
all 21621
all 21622
all 21623
= 1591 856
imp 21625 89
all 21626
imp 21627 89
imp 21628 89
imp 854 21629
imp 21630 89
imp 21631 674
imp 659 21632
all 21633
all 21634
= 894 667
imp 21636 89
all 21637
imp 21638 89
imp 21639 89
imp 665 21640
imp 21641 89
imp 878 21642
imp 871 21643
imp 21635 21644
all 21645
all 21646
all 21647
all 21648
all 21649
spec 887 283 2459
spec 21650 132 21651
spec 21624 117 21652
spec 21598 17 21653
spec 21559 940 21654
spec 21535 5 21655
spec 21508 1 21656
mp 21494 21657 2459
mp 19656 21658 2459
mp 477 21659 2459
mp 18368 21493 21660
mp 21404 21454 21661
intro 21662
= 25 295
imp 21664 89
all 21665
imp 21666 89
imp 1767 20441
imp 126 21668
spec 215 5 2459
spec 21669 267 21670
= 255 6
imp 21672 89
all 21673
imp 21674 89
imp 21675 126
spec 405 5 2459
spec 21676 267 21677
mp 19656 21678 2459
mp 21667 21671 21679
mp 21389 21680 2459
mp 2473 21663 21681
mp 2487 2459 21682
intro 21683
s 16103
+ 21685 1
s 6
* 21687 132
s 21688
= 21686 21689
imp 21690 89
all 21691
imp 21692 89
* 1 21689
+ 21694 16103
= 283 21695
imp 21696 89
all 21697
imp 21698 89
imp 21699 89
imp 21693 21700
imp 21701 89
subst 15289 5 267 2459 15752
* 12926 132
s 21704
= 2523 21705
imp 21706 89
all 21707
imp 21708 89
* 1 21705
+ 21710 2521
= 283 21711
imp 21712 89
all 21713
imp 21714 89
imp 21715 89
imp 21709 21716
imp 21717 89
s 6196
= 7 21719
imp 21720 89
all 21721
imp 21722 89
* 1 21719
+ 21724 5
= 132 21725
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
imp 21723 21730
imp 21731 89
= 1728 21719
imp 21733 89
all 21734
imp 21735 89
+ 21724 267
= 132 21737
imp 21738 89
all 21739
imp 21740 89
imp 21741 89
imp 21736 21742
imp 21743 89
s 6219
= 1715 21745
imp 21746 89
all 21747
imp 21748 89
* 1 21745
+ 21750 295
= 283 21751
imp 21752 89
all 21753
imp 21754 89
imp 21755 89
imp 21749 21756
imp 21757 89
= 7 21745
imp 21759 89
all 21760
imp 21761 89
+ 21750 5
= 283 21763
imp 21764 89
all 21765
imp 21766 89
imp 21767 89
imp 21762 21768
imp 21769 89
imp 21770 18114
imp 21758 21771
s 6276
= 174 21773
imp 21774 89
all 21775
imp 21776 89
* 1 21773
+ 21778 17
= 260 21779
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
imp 21777 21784
imp 21785 89
= 7 21773
imp 21787 89
all 21788
imp 21789 89
+ 21778 5
= 260 21791
imp 21792 89
all 21793
imp 21794 89
imp 21795 89
imp 21790 21796
imp 21797 89
imp 21798 109
imp 21786 21799
all 21800
spec 19483 267 19497
spec 21801 260 21802
spec 21772 1 21803
* 1714 283
s 21805
= 1728 21806
imp 21807 89
all 21808
imp 21809 89
* 1 21806
+ 21811 267
= 260 21812
imp 21813 89
all 21814
imp 21815 89
imp 21816 89
imp 21810 21817
imp 21818 89
= 1715 1714
imp 21820 89
all 21821
imp 21822 89
* 1635 260
s 21824
= 7 21825
imp 21826 89
all 21827
imp 21828 89
* 1 21825
+ 21830 5
= 267 21831
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
imp 21829 21836
imp 21837 89
imp 21838 21770
imp 19273 21839
spec 21443 267 2459
spec 21840 260 21841
spec 97 940 2459
mp 21823 21842 21843
mp 21819 21844 2459
mp 21744 21804 21845
= 174 576
imp 21847 89
all 21848
imp 21849 89
* 1 576
+ 21851 17
= 283 21852
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
imp 21850 21857
imp 21858 89
subst 21859 5 267 2459 2459
mp 21732 21846 21860
subst 21718 260 1 21861 2459
subst 21702 267 5 21703 21862
mp 2487 2459 21863
intro 21864
mp 21389 21684 21865
intro 21866
dne 21867
intro 21868
intro 21869
gen 21870
gen 21871
mp 19659 2459 21872
mp 21219 21873 2459
intro 21874
mp 21222 21387 21875
intro 21876
mp 21225 21375 21877
intro 21878
mp 21373 21374 21879
intro 21880
intro 21881
mp 21235 2459 2459
intro 21883
intro 21884
mp 21237 2459 21885
intro 21886
dne 21887
mp 21235 21882 21888
intro 21889
mp 21219 2459 2459
intro 21891
intro 21892
mp 21237 2459 21893
intro 21894
dne 21895
mp 21219 21890 21896
intro 21897
mp 21238 21898 2459
mp 21339 2459 21899
intro 21900
gen 21901
mp 21240 2459 21902
intro 21903
dne 21904
mp 21309 2459 21905
intro 21906
gen 21907
mp 21243 21282 21908
intro 21909
dne 21910
intro 21911
mp 812 2459 2459
intro 21913
intro 21914
mp 1156 2459 21915
intro 21916
dne 21917
mp 812 21912 21918
intro 21919
mp 1154 2459 2459
intro 21921
intro 21922
mp 1156 2459 21923
intro 21924
dne 21925
mp 1154 21920 21926
intro 21927
mp 1157 2459 2459
intro 21929
intro 21930
mp 1159 2459 21931
intro 21932
dne 21933
mp 1157 21928 21934
intro 21935
mp 1159 2459 20682
intro 21937
dne 21938
mp 1095 21936 21939
intro 21940
mp 1160 21941 2459
mp 21231 2459 21942
intro 21943
gen 21944
mp 1162 2459 21945
intro 21946
dne 21947
mp 19652 2459 21948
intro 21949
gen 21950
mp 1165 2459 21951
intro 21952
dne 21953
intro 21954
gen 21955
gen 21956
gen 21957
mp 1208 21204 21958
intro 21959
= 51 1088
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
imp 1087 21965
imp 21966 89
= 51 470
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
imp 459 21972
imp 21973 89
* 5 132
s 21975
+ 21976 1
= 21977 1105
imp 21978 89
all 21979
imp 21980 89
+ 1110 21975
= 51 21982
imp 21983 89
all 21984
imp 21985 89
imp 21986 89
imp 21981 21987
imp 21988 89
imp 21974 21989
imp 1099 21990
all 21991
all 21992
imp 21967 89
imp 21993 21994
imp 21995 89
imp 21996 89
imp 21967 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
spec 1132 51 2459
* 51 51
s 22004
= 222 22005
imp 22006 89
all 22007
imp 22008 89
* 1 22005
+ 22010 51
= 51 22011
imp 22012 89
all 22013
imp 22014 89
imp 22015 89
imp 22009 22016
imp 22017 89
* 173 51
s 22019
= 7 22020
imp 22021 89
all 22022
imp 22023 89
* 1 22020
+ 22025 5
= 51 22026
imp 22027 89
all 22028
imp 22029 89
imp 22030 89
imp 22024 22031
imp 22032 89
s 1531
+ 22034 1
* 1103 51
s 22036
= 22035 22037
imp 22038 89
all 22039
imp 22040 89
* 1 22037
+ 22042 1531
= 51 22043
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
imp 22041 22048
imp 22049 89
imp 22033 22050
imp 1099 22051
all 22052
all 22053
imp 22018 89
imp 22054 22055
imp 22056 89
imp 22057 89
imp 22018 22058
imp 22059 89
spec 22000 51 2459
+ 221 0
= 22062 22005
spec 22007 0 2459
= 22062 1
+ 51 51
= 1 22005
= 22005 1
= 1 22066
= 22066 1
+ 51 0
s 22071
= 22072 198
add0 51
law 22074
refl 22072
law 22076
subst 22073 22071 51 22075 22077
addS 51 0
law 22079
subst 22070 22072 221 22078 22080
refl 22066
law 22082
subst 22069 22066 221 22081 22083
= 22005 198
spec 56 51 2459
refl 22005
law 22087
subst 22085 22004 51 22086 22088
subst 22068 221 22066 22084 22089
subst 22067 22005 22066 22090 22088
+ 22066 0
add0 22066
law 22093
= 22062 20738
refl 22062
law 22096
subst 22095 221 22066 22084 22097
subst 22065 22092 22066 22094 22098
subst 22065 22066 22005 22091 22099
mp 22063 22064 22100
intro 22101
mp 22009 2459 22102
* 0 22005
+ 22104 51
= 51 22105
spec 22013 0 2459
= 1 22105
= 22105 1
+ 0 51
spec 3 51 2459
+ 1 51
= 22105 22112
= 22104 1
* 0 22066
spec 49 22066 2459
= 22104 48
refl 22104
law 22118
subst 22117 22005 22066 22090 22119
subst 22114 22115 0 22116 22120
refl 22105
law 22122
subst 22113 22104 0 22121 22123
subst 22109 22110 51 22111 22124
subst 22108 22105 51 22125 22123
mp 22106 22107 22126
intro 22127
mp 22015 22103 22128
intro 22129
mp 22018 2459 22130
= 174 17
imp 22132 89
all 22133
imp 22134 89
spec 186 5 2459
= 2 17
imp 22137 89
all 22138
imp 22139 89
imp 102 20441
imp 259 22141
spec 20450 0 20451
spec 22142 5 22143
mp 1099 22144 2459
spec 102 5 2459
mp 22140 22145 22146
mp 22135 22136 22147
intro 22148
dne 22149
intro 22150
intro 22151
gen 22152
gen 22153
mp 22054 2459 22154
mp 22018 22155 22130
intro 22156
mp 22057 22131 22157
intro 22158
mp 22060 22061 22159
intro 22160
mp 22002 22003 22161
intro 22162
gen 22163
mp 1135 21960 22164
intro 22165
imp 1586 89
all 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 1080 22172
all 22173
imp 1303 89
all 22175
imp 22176 89
imp 22177 89
all 22178
imp 22179 89
ind 1080
+ 16103 12038
s 22182
+ 22183 1
= 22184 302
imp 22185 89
all 22186
imp 22187 89
+ 307 22182
= 267 22189
imp 22190 89
all 22191
imp 22192 89
imp 22193 89
imp 22188 22194
imp 22195 89
+ 17 2521
s 22197
+ 22198 1
= 22199 321
imp 22200 89
all 22201
imp 22202 89
+ 326 22197
= 283 22204
imp 22205 89
all 22206
imp 22207 89
imp 22208 89
imp 22203 22209
imp 22210 89
imp 22211 89
imp 22196 22212
imp 22213 89
imp 292 22214
imp 276 22215
imp 259 22216
all 22217
all 22218
all 22219
imp 237 1280
imp 22221 89
imp 22222 89
imp 22220 22223
imp 22224 89
imp 22225 89
imp 253 22226
imp 22227 89
imp 22228 89
imp 237 22229
imp 22230 89
imp 22231 89
all 22232
imp 22233 89
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
imp 22240 89
all 22241
imp 22242 89
imp 22243 89
all 22244
imp 22245 89
spec 22178 51 2459
spec 22244 0 2459
+ 16103 296
s 22249
+ 22250 1
= 22251 302
imp 22252 89
all 22253
imp 22254 89
+ 307 22249
= 267 22256
imp 22257 89
all 22258
imp 22259 89
imp 22260 89
imp 22255 22261
imp 22262 89
imp 22263 22212
imp 22264 89
imp 292 22265
imp 276 22266
imp 259 22267
all 22268
all 22269
all 22270
imp 22271 347
imp 22272 89
imp 22273 89
imp 253 22274
imp 22275 89
imp 22276 89
imp 237 22277
imp 22278 89
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
all 22283
imp 22284 89
imp 22285 89
all 22286
imp 22287 89
imp 22288 89
all 22289
imp 22290 89
spec 368 5 2459
spec 22291 1 22292
mp 367 22248 22293
intro 22294
mp 22246 22247 22295
intro 22296
mp 22180 22181 22297
= 255 3148
imp 22299 89
all 22300
imp 22301 89
imp 22302 16976
all 22303
all 22304
all 22305
* 5524 117
s 22307
= 939 22308
imp 22309 89
all 22310
imp 22311 89
* 1 22308
+ 22313 260
= 132 22314
imp 22315 89
all 22316
imp 22317 89
imp 22318 89
imp 22312 22319
imp 22320 89
imp 22321 5540
imp 22322 89
imp 22323 89
imp 22306 22324
imp 22325 89
imp 22326 89
imp 253 22327
imp 22328 89
imp 22329 89
imp 237 22330
imp 22331 89
imp 22332 89
all 22333
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 22338 89
all 22339
imp 22340 89
imp 22341 89
all 22342
imp 22343 89
imp 22344 89
all 22345
imp 22346 89
imp 22347 89
all 22348
imp 22349 89
imp 16933 89
all 22351
imp 22352 89
imp 22353 89
all 22354
imp 22355 89
* 267 889
+ 22357 14461
s 22358
+ 22359 1
= 22360 22308
imp 22361 89
all 22362
imp 22363 89
+ 22313 22358
= 132 22365
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
imp 22364 22370
imp 22371 89
imp 22372 5540
imp 22373 89
imp 22374 89
imp 22306 22375
imp 22376 89
imp 22377 89
imp 253 22378
imp 22379 89
imp 22380 89
imp 237 22381
imp 22382 89
imp 22383 89
all 22384
imp 22385 89
imp 22386 89
all 22387
imp 22388 89
imp 22389 89
all 22390
imp 22391 89
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
all 22396
imp 22397 89
+ 21975 391
spec 22354 22399 2459
+ 5 4985
spec 22396 22401 2459
= 255 896
imp 22403 89
all 22404
imp 22405 89
imp 22406 16976
all 22407
all 22408
all 22409
imp 21744 2258
imp 22411 89
imp 22412 89
imp 22410 22413
imp 22414 89
imp 22415 89
imp 253 22416
imp 22417 89
imp 22418 89
imp 237 22419
imp 22420 89
imp 22421 89
all 22422
imp 22423 89
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
+ 22357 15264
s 22434
+ 22435 1
= 22436 22308
imp 22437 89
all 22438
imp 22439 89
+ 22313 22434
= 132 22441
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
imp 22440 22446
imp 22447 89
+ 267 10213
s 22449
+ 22450 1
= 22451 5526
imp 22452 89
all 22453
imp 22454 89
+ 5531 22449
= 17 22456
imp 22457 89
all 22458
imp 22459 89
imp 22460 89
imp 22455 22461
imp 22462 89
imp 22463 89
imp 22448 22464
imp 22465 89
imp 22466 89
imp 22306 22467
imp 22468 89
imp 22469 89
imp 253 22470
imp 22471 89
imp 22472 89
imp 237 22473
imp 22474 89
imp 22475 89
all 22476
imp 22477 89
imp 22478 89
all 22479
imp 22480 89
imp 22481 89
all 22482
imp 22483 89
imp 22484 89
all 22485
imp 22486 89
imp 22433 22487
+ 10216 10258
s 22489
+ 22490 1
= 22491 12928
imp 22492 89
all 22493
imp 22494 89
+ 12933 22489
= 132 22496
imp 22497 89
all 22498
imp 22499 89
imp 22500 89
imp 22495 22501
imp 22502 89
+ 260 10209
s 22504
+ 22505 1
= 22506 12943
imp 22507 89
all 22508
imp 22509 89
+ 12948 22504
= 17 22511
imp 22512 89
all 22513
imp 22514 89
imp 22515 89
imp 22510 22516
imp 22517 89
imp 22518 89
imp 22503 22519
imp 22520 89
imp 22521 89
imp 16865 22522
imp 22523 89
imp 22524 89
imp 253 22525
imp 22526 89
imp 22527 89
imp 237 22528
imp 22529 89
imp 22530 89
all 22531
imp 22532 89
imp 22533 89
all 22534
imp 22535 89
imp 22536 89
all 22537
imp 22538 89
imp 22539 89
all 22540
imp 22541 89
imp 1689 22542
all 22543
imp 893 17106
all 22545
all 22546
all 22547
imp 22548 975
imp 22549 89
imp 22550 89
imp 253 22551
imp 22552 89
imp 22553 89
imp 237 22554
imp 22555 89
imp 22556 89
all 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
imp 1000 17106
all 22569
all 22570
all 22571
+ 10203 15458
s 22573
+ 22574 1
= 22575 1012
imp 22576 89
all 22577
imp 22578 89
+ 1017 22573
= 132 22580
imp 22581 89
all 22582
imp 22583 89
imp 22584 89
imp 22579 22585
imp 22586 89
+ 260 6963
s 22588
+ 22589 1
= 22590 1031
imp 22591 89
all 22592
imp 22593 89
+ 1036 22588
= 17 22595
imp 22596 89
all 22597
imp 22598 89
imp 22599 89
imp 22594 22600
imp 22601 89
imp 22602 89
imp 22587 22603
imp 22604 89
imp 22605 89
imp 22572 22606
imp 22607 89
imp 22608 89
imp 253 22609
imp 22610 89
imp 22611 89
imp 237 22612
imp 22613 89
imp 22614 89
all 22615
imp 22616 89
imp 22617 89
all 22618
imp 22619 89
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
imp 22568 22626
all 22627
all 22628
+ 13054 897
s 22630
+ 22631 1
= 22632 302
imp 22633 89
all 22634
imp 22635 89
+ 307 22630
= 267 22637
imp 22638 89
all 22639
imp 22640 89
imp 22641 89
imp 22636 22642
imp 22643 89
imp 22644 13085
imp 22645 89
imp 292 22646
imp 276 22647
imp 893 22648
all 22649
all 22650
all 22651
imp 22652 975
imp 22653 89
imp 22654 89
imp 253 22655
imp 22656 89
imp 22657 89
imp 237 22658
imp 22659 89
imp 22660 89
all 22661
imp 22662 89
imp 22663 89
all 22664
imp 22665 89
imp 22666 89
all 22667
imp 22668 89
imp 22669 89
all 22670
imp 22671 89
imp 1000 22648
all 22673
all 22674
all 22675
+ 7108 1006
s 22677
+ 22678 1
= 22679 1012
imp 22680 89
all 22681
imp 22682 89
+ 1017 22677
= 132 22684
imp 22685 89
all 22686
imp 22687 89
imp 22688 89
imp 22683 22689
imp 22690 89
+ 260 6680
s 22692
+ 22693 1
= 22694 1031
imp 22695 89
all 22696
imp 22697 89
+ 1036 22692
= 17 22699
imp 22700 89
all 22701
imp 22702 89
imp 22703 89
imp 22698 22704
imp 22705 89
imp 22706 89
imp 22691 22707
imp 22708 89
imp 22709 89
imp 22676 22710
imp 22711 89
imp 22712 89
imp 253 22713
imp 22714 89
imp 22715 89
imp 237 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
all 22725
imp 22726 89
imp 22727 89
all 22728
imp 22729 89
imp 22672 22730
all 22731
all 22732
all 22733
spec 1073 132 2459
spec 22734 117 22735
spec 22629 17 22736
spec 22544 5 22737
spec 22488 1 22738
mp 995 22739 2459
mp 1068 22402 22740
intro 22741
mp 22398 22400 22742
intro 22743
mp 22356 2459 22744
intro 22745
gen 22746
mp 1076 2459 22747
intro 22748
dne 22749
mp 22350 2459 22750
intro 22751
gen 22752
mp 1079 2459 22753
intro 22754
dne 22755
intro 22756
gen 22757
mp 22174 22298 22758
gen 22759
gen 22760
mp 1083 22166 22761
intro 22762
* 260 889
+ 267 22764
s 22765
+ 22766 1
= 22767 5526
imp 22768 89
all 22769
imp 22770 89
+ 5531 22765
= 17 22772
imp 22773 89
all 22774
imp 22775 89
imp 22776 89
imp 22771 22777
imp 22778 89
imp 22779 89
imp 22372 22780
imp 22781 89
imp 22782 89
imp 22306 22783
imp 22784 89
imp 22785 89
imp 253 22786
imp 22787 89
imp 22788 89
imp 237 22789
imp 22790 89
imp 22791 89
all 22792
imp 22793 89
imp 22794 89
all 22795
imp 22796 89
imp 22797 89
all 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
* 295 896
+ 22804 14470
s 22805
+ 22806 1
= 22807 12928
imp 22808 89
all 22809
imp 22810 89
+ 12933 22805
= 132 22812
imp 22813 89
all 22814
imp 22815 89
imp 22816 89
imp 22811 22817
imp 22818 89
* 267 896
+ 295 22820
s 22821
+ 22822 1
= 22823 12943
imp 22824 89
all 22825
imp 22826 89
+ 12948 22821
= 17 22828
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 22827 22833
imp 22834 89
imp 22835 89
imp 22819 22836
imp 22837 89
imp 22838 89
imp 16865 22839
imp 22840 89
imp 22841 89
imp 253 22842
imp 22843 89
imp 22844 89
imp 237 22845
imp 22846 89
imp 22847 89
all 22848
imp 22849 89
imp 22850 89
all 22851
imp 22852 89
imp 22853 89
all 22854
imp 22855 89
imp 22856 89
all 22857
imp 22858 89
+ 15789 15260
s 22860
+ 22861 1
= 22862 14087
imp 22863 89
all 22864
imp 22865 89
+ 14092 22860
= 132 22867
imp 22868 89
all 22869
imp 22870 89
imp 22871 89
imp 22866 22872
imp 22873 89
* 295 894
+ 293 22875
s 22876
+ 22877 1
= 22878 14102
imp 22879 89
all 22880
imp 22881 89
+ 14107 22876
= 17 22883
imp 22884 89
all 22885
imp 22886 89
imp 22887 89
imp 22882 22888
imp 22889 89
imp 22890 89
imp 22874 22891
imp 22892 89
imp 22893 89
imp 17259 22894
imp 22895 89
imp 22896 89
imp 253 22897
imp 22898 89
imp 22899 89
imp 237 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
imp 22905 89
all 22906
imp 22907 89
imp 22908 89
all 22909
imp 22910 89
imp 22911 89
all 22912
imp 22913 89
+ 8383 15271
s 22915
+ 22916 1
= 22917 14206
imp 22918 89
all 22919
imp 22920 89
+ 14211 22915
= 132 22922
imp 22923 89
all 22924
imp 22925 89
imp 22926 89
imp 22921 22927
imp 22928 89
+ 889 16466
s 22930
+ 22931 1
= 22932 14221
imp 22933 89
all 22934
imp 22935 89
+ 14226 22930
= 17 22937
imp 22938 89
all 22939
imp 22940 89
imp 22941 89
imp 22936 22942
imp 22943 89
imp 22944 89
imp 22929 22945
imp 22946 89
imp 22947 89
imp 17321 22948
imp 22949 89
imp 22950 89
imp 253 22951
imp 22952 89
imp 22953 89
imp 237 22954
imp 22955 89
imp 22956 89
all 22957
imp 22958 89
imp 22959 89
all 22960
imp 22961 89
imp 22962 89
all 22963
imp 22964 89
imp 22965 89
all 22966
imp 22967 89
= 22807 12943
imp 22969 89
all 22970
imp 22971 89
+ 12948 22805
= 17 22973
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
imp 22972 22978
imp 22979 89
imp 21498 832
all 22981
all 22982
imp 22983 89
imp 22980 22984
imp 22985 89
imp 22986 89
all 22987
imp 22988 89
imp 22989 89
all 22990
= 255 14102
imp 22992 89
all 22993
imp 22994 89
+ 14107 117
= 17 22996
imp 22997 89
all 22998
imp 22999 89
imp 23000 89
imp 22995 23001
imp 23002 89
imp 863 477
imp 21512 23004
all 23005
all 23006
imp 23007 89
imp 23003 23008
imp 23009 89
imp 23010 89
all 23011
imp 23012 89
imp 23013 89
all 23014
imp 23015 89
* 283 295
+ 23017 11028
imp 21527 477
imp 816 23019
all 23020
all 23021
imp 23022 89
imp 812 23023
imp 23024 89
imp 23025 89
all 23026
imp 23027 89
imp 23028 89
all 23029
imp 23030 89
all 23031
= 896 824
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
imp 822 23037
imp 23038 89
imp 23039 477
imp 816 23040
all 23041
all 23042
imp 23043 89
imp 812 23044
imp 23045 89
imp 23046 89
all 23047
imp 23048 89
imp 23049 89
all 23050
imp 23051 89
all 23052
all 23053
spec 847 117 2459
spec 23054 17 23055
spec 23032 938 23056
spec 23016 23018 23057
+ 8484 2165
s 23059
+ 23060 1
= 23061 17613
imp 23062 89
all 23063
imp 23064 89
+ 17618 23059
= 132 23066
imp 23067 89
all 23068
imp 23069 89
imp 23070 89
imp 23065 23071
imp 23072 89
+ 896 16482
s 23074
+ 23075 1
= 23076 17628
imp 23077 89
all 23078
imp 23079 89
+ 17633 23074
= 17 23081
imp 23082 89
all 23083
imp 23084 89
imp 23085 89
imp 23080 23086
imp 23087 89
imp 23088 89
imp 23073 23089
imp 23090 89
imp 23091 89
imp 17610 23092
imp 23093 89
imp 23094 89
imp 253 23095
imp 23096 89
imp 23097 89
imp 237 23098
imp 23099 89
imp 23100 89
all 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
+ 15855 8385
s 23113
+ 23114 1
= 23115 17688
imp 23116 89
all 23117
imp 23118 89
+ 17693 23113
= 132 23120
imp 23121 89
all 23122
imp 23123 89
imp 23124 89
imp 23119 23125
imp 23126 89
* 896 1843
+ 894 23128
s 23129
+ 23130 1
= 23131 6396
imp 23132 89
all 23133
imp 23134 89
+ 6401 23129
= 17 23136
imp 23137 89
all 23138
imp 23139 89
imp 23140 89
imp 23135 23141
imp 23142 89
imp 23143 89
imp 23127 23144
imp 23145 89
imp 23146 89
imp 17686 23147
imp 23148 89
imp 23149 89
imp 253 23150
imp 23151 89
imp 23152 89
imp 237 23153
imp 23154 89
imp 23155 89
all 23156
imp 23157 89
imp 23158 89
all 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
all 23165
imp 23166 89
= 174 3576
imp 23168 89
all 23169
imp 23170 89
imp 23171 832
all 23172
all 23173
imp 23174 89
imp 22944 23175
imp 23176 89
imp 23177 89
all 23178
imp 23179 89
imp 23180 89
all 23181
= 255 17628
imp 23183 89
all 23184
imp 23185 89
+ 17633 117
= 17 23187
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
imp 23186 23192
imp 23193 89
= 174 4422
imp 23195 89
all 23196
imp 23197 89
imp 23198 23004
all 23199
all 23200
imp 23201 89
imp 23194 23202
imp 23203 89
imp 23204 89
all 23205
imp 23206 89
imp 23207 89
all 23208
imp 23209 89
spec 23032 1714 23056
spec 23210 22765 23211
= 255 6555
imp 23213 89
all 23214
imp 23215 89
imp 23216 3143
all 23217
all 23218
all 23219
* 1593 1781
+ 23221 6043
s 23222
+ 23223 1
* 6475 117
s 23225
= 23224 23226
imp 23227 89
all 23228
imp 23229 89
* 1 23226
+ 23231 23222
= 132 23232
imp 23233 89
all 23234
imp 23235 89
imp 23236 89
imp 23230 23237
imp 23238 89
* 894 1781
+ 1593 23240
s 23241
+ 23242 1
= 23243 6477
imp 23244 89
all 23245
imp 23246 89
+ 6482 23241
= 17 23248
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
imp 23247 23253
imp 23254 89
imp 23255 89
imp 23239 23256
imp 23257 89
imp 23258 89
imp 23220 23259
imp 23260 89
imp 23261 89
imp 253 23262
imp 23263 89
imp 23264 89
imp 237 23265
imp 23266 89
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
= 255 6771
imp 23280 89
all 23281
imp 23282 89
imp 23283 3356
all 23284
all 23285
all 23286
* 1591 1779
+ 23288 2116
s 23289
+ 23290 1
* 6563 117
s 23292
= 23291 23293
imp 23294 89
all 23295
imp 23296 89
* 1 23293
+ 23298 23289
= 132 23299
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
imp 23297 23304
imp 23305 89
* 1593 1779
+ 1591 23307
s 23308
+ 23309 1
= 23310 6565
imp 23311 89
all 23312
imp 23313 89
+ 6570 23308
= 17 23315
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
imp 23314 23320
imp 23321 89
imp 23322 89
imp 23306 23323
imp 23324 89
imp 23325 89
imp 23287 23326
imp 23327 89
imp 23328 89
imp 253 23329
imp 23330 89
imp 23331 89
imp 237 23332
imp 23333 89
imp 23334 89
all 23335
imp 23336 89
imp 23337 89
all 23338
imp 23339 89
imp 23340 89
all 23341
imp 23342 89
imp 23343 89
all 23344
imp 23345 89
= 267 230
imp 23347 89
all 23348
imp 23349 89
imp 23350 89
imp 228 23351
imp 23352 89
= 889 269
imp 23354 89
all 23355
imp 23356 89
imp 23357 89
imp 266 23358
imp 23359 89
= 889 3115
imp 23361 89
all 23362
imp 23363 89
imp 23364 89
imp 3114 23365
imp 23366 89
imp 23367 3139
imp 23368 89
imp 292 23369
imp 23360 23370
imp 23216 23371
all 23372
all 23373
all 23374
= 267 23232
imp 23376 89
all 23377
imp 23378 89
imp 23379 89
imp 23230 23380
imp 23381 89
imp 23382 23256
imp 23383 89
imp 23384 89
imp 23375 23385
imp 23386 89
imp 23387 89
imp 253 23388
imp 23389 89
imp 23390 89
imp 23353 23391
imp 23392 89
imp 23393 89
all 23394
imp 23395 89
imp 23396 89
all 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
spec 23344 117 2459
= 2126 18790
imp 23404 89
all 23405
imp 23406 89
+ 18795 2124
= 293 23408
imp 23409 89
all 23410
imp 23411 89
imp 23412 89
imp 23407 23413
imp 23414 89
imp 23415 2155
imp 23416 89
imp 292 23417
imp 18776 23418
imp 17682 23419
all 23420
all 23421
all 23422
* 6394 283
s 23424
= 23115 23425
imp 23426 89
all 23427
imp 23428 89
* 1 23425
+ 23430 23113
= 260 23431
imp 23432 89
all 23433
imp 23434 89
imp 23435 89
imp 23429 23436
imp 23437 89
imp 23438 23144
imp 23439 89
imp 23440 89
imp 23423 23441
imp 23442 89
imp 23443 89
imp 253 23444
imp 23445 89
imp 23446 89
imp 18749 23447
imp 23448 89
imp 23449 89
all 23450
imp 23451 89
imp 23452 89
all 23453
imp 23454 89
spec 23400 17 2459
= 222 20927
imp 23457 89
all 23458
imp 23459 89
+ 20932 51
= 283 23461
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
imp 23460 23466
imp 23467 89
= 117 246
imp 23469 89
all 23470
imp 23471 89
imp 23472 89
imp 244 23473
imp 23474 89
* 254 267
s 23476
= 174 23477
imp 23478 89
all 23479
imp 23480 89
* 1 23477
+ 23482 17
= 295 23483
imp 23484 89
all 23485
imp 23486 89
imp 23487 89
imp 23481 23488
imp 23489 89
* 300 267
s 23491
= 1785 23492
imp 23493 89
all 23494
imp 23495 89
* 1 23492
+ 23497 1783
= 295 23498
imp 23499 89
all 23500
imp 23501 89
imp 23502 89
imp 23496 23503
imp 23504 89
= 260 1806
imp 23506 89
all 23507
imp 23508 89
imp 23509 89
imp 1805 23510
imp 23511 89
imp 23512 89
imp 23505 23513
imp 23514 89
imp 20856 23515
imp 23490 23516
imp 17606 23517
all 23518
all 23519
all 23520
* 17611 132
s 23522
= 23061 23523
imp 23524 89
all 23525
imp 23526 89
* 1 23523
+ 23528 23059
= 283 23529
imp 23530 89
all 23531
imp 23532 89
imp 23533 89
imp 23527 23534
imp 23535 89
= 117 23081
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
imp 23080 23541
imp 23542 89
imp 23543 89
imp 23536 23544
imp 23545 89
imp 23546 89
imp 23521 23547
imp 23548 89
imp 23549 89
imp 23475 23550
imp 23551 89
imp 23552 89
imp 23468 23553
imp 23554 89
imp 23555 89
all 23556
imp 23557 89
spec 23453 5 2459
spec 23556 1 2459
= 238 3361
imp 23561 89
all 23562
imp 23563 89
* 51 295
s 23565
= 7 23566
imp 23567 89
all 23568
imp 23569 89
* 1 23566
+ 23571 5
= 293 23572
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
imp 23570 23577
imp 23578 89
imp 23579 20952
imp 23564 23580
imp 21527 18368
imp 23171 23582
all 23583
spec 23584 0 2459
spec 23581 51 23585
mp 10175 23586 10192
mp 18547 23587 2459
mp 237 2459 23588
= 238 18736
imp 23590 89
all 23591
imp 23592 89
+ 18741 0
= 260 23594
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
imp 23593 23599
imp 23600 89
= 7 18619
imp 23602 89
all 23603
imp 23604 89
+ 18624 5
= 267 23606
imp 23607 89
all 23608
imp 23609 89
imp 23610 89
imp 23605 23611
imp 23612 89
imp 23613 20813
imp 23564 23614
spec 23173 0 2459
spec 23615 0 23616
mp 10175 23617 10192
mp 23601 23618 2459
mp 253 2459 23619
= 17 1593
imp 23621 89
= 21410 4422
imp 23623 89
all 23624
imp 23625 89
+ 1177 1
= 23627 6386
imp 23628 89
all 23629
imp 23630 89
* 1177 896
s 23632
= 7 23633
imp 23634 89
all 23635
imp 23636 89
* 1 23633
+ 23638 5
= 894 23639
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
imp 23637 23644
imp 23645 89
= 7 18910
imp 23647 89
all 23648
imp 23649 89
+ 18915 5
= 295 23651
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
imp 23650 23656
imp 23657 89
imp 23646 23658
imp 23631 23659
imp 21613 863
imp 6471 23661
all 23662
spec 23663 173 2459
spec 23660 14894 23664
= 23627 6
imp 23666 89
all 23667
imp 23668 89
imp 19081 23669
spec 180 173 2459
spec 23670 1593 23671
mp 13389 23672 2459
mp 23626 23665 23673
= 13072 18790
imp 23675 89
all 23676
imp 23677 89
+ 18795 13070
= 293 23679
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
imp 23678 23684
imp 23685 89
imp 23686 89
imp 18577 23687
= 708 1843
imp 23689 89
all 23690
imp 23691 89
* 707 896
s 23693
= 255 23694
imp 23695 89
all 23696
imp 23697 89
* 1 23694
+ 23699 117
= 894 23700
imp 23701 89
all 23702
imp 23703 89
imp 23704 89
imp 23698 23705
imp 23706 89
= 7 18859
imp 23708 89
all 23709
imp 23710 89
+ 18864 5
= 889 23712
imp 23713 89
all 23714
imp 23715 89
imp 23716 89
imp 23711 23717
imp 23718 89
+ 10712 1782
s 23720
+ 23721 1
= 23722 23633
imp 23723 89
all 23724
imp 23725 89
+ 23638 23720
= 894 23727
imp 23728 89
all 23729
imp 23730 89
imp 23731 89
imp 23726 23732
imp 23733 89
+ 117 1798
s 23735
+ 23736 1
= 23737 18892
imp 23738 89
all 23739
imp 23740 89
+ 18897 23735
= 889 23742
imp 23743 89
all 23744
imp 23745 89
imp 23746 89
imp 23741 23747
imp 23748 89
imp 23749 89
imp 23734 23750
imp 23751 89
imp 23719 23752
imp 23707 23753
imp 23692 23754
= 956 1781
imp 23756 89
all 23757
imp 23758 89
* 709 894
s 23760
= 174 23761
imp 23762 89
all 23763
imp 23764 89
* 1 23761
+ 23766 17
= 1593 23767
imp 23768 89
all 23769
imp 23770 89
imp 23771 89
imp 23765 23772
imp 23773 89
= 7 18935
imp 23775 89
all 23776
imp 23777 89
+ 18940 5
= 896 23779
imp 23780 89
all 23781
imp 23782 89
imp 23783 89
imp 23778 23784
imp 23785 89
* 1503 894
s 23787
= 2126 23788
imp 23789 89
all 23790
imp 23791 89
* 1 23788
+ 23793 2124
= 1593 23794
imp 23795 89
all 23796
imp 23797 89
imp 23798 89
imp 23792 23799
imp 23800 89
= 2142 18965
imp 23802 89
all 23803
imp 23804 89
+ 18970 2140
= 896 23806
imp 23807 89
all 23808
imp 23809 89
imp 23810 89
imp 23805 23811
imp 23812 89
imp 23813 89
imp 23801 23814
imp 23815 89
imp 23786 23816
imp 23774 23817
imp 23759 23818
all 23819
* 254 1593
s 23821
= 174 23822
imp 23823 89
all 23824
imp 23825 89
* 1 23822
+ 23827 17
= 1591 23828
imp 23829 89
all 23830
imp 23831 89
imp 23832 89
imp 23826 23833
imp 23834 89
= 7 19002
imp 23836 89
all 23837
imp 23838 89
+ 19007 5
= 894 23840
imp 23841 89
all 23842
imp 23843 89
imp 23844 89
imp 23839 23845
imp 23846 89
* 300 1593
s 23848
= 3110 23849
imp 23850 89
all 23851
imp 23852 89
* 1 23849
+ 23854 3108
= 1591 23855
imp 23856 89
all 23857
imp 23858 89
imp 23859 89
imp 23853 23860
imp 23861 89
= 3126 19029
imp 23863 89
all 23864
imp 23865 89
+ 19034 3124
= 894 23867
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
imp 23866 23872
imp 23873 89
imp 23874 89
imp 23862 23875
imp 23876 89
imp 23847 23877
imp 23835 23878
imp 4417 23879
all 23880
all 23881
spec 23882 17 2459
spec 23820 5 23883
spec 23755 1 23884
mp 13389 23885 2459
all 23663
* 173 1593
s 23888
= 7 23889
imp 23890 89
all 23891
imp 23892 89
* 1 23889
+ 23894 5
= 1591 23895
imp 23896 89
all 23897
imp 23898 89
imp 23899 89
imp 23893 23900
imp 23901 89
imp 23902 21527
imp 6559 23903
all 23904
all 23905
= 708 6386
imp 23907 89
all 23908
imp 23909 89
= 7 23694
imp 23911 89
all 23912
imp 23913 89
+ 23699 5
= 894 23915
imp 23916 89
all 23917
imp 23918 89
imp 23919 89
imp 23914 23920
imp 23921 89
imp 18887 23922
imp 23910 23923
imp 23906 23924
= 174 6771
imp 23926 89
all 23927
imp 23928 89
* 173 1591
s 23930
= 7 23931
imp 23932 89
all 23933
imp 23934 89
* 1 23931
+ 23936 5
= 1843 23937
imp 23938 89
all 23939
imp 23940 89
imp 23941 89
imp 23935 23942
imp 23943 89
imp 23944 21550
imp 23929 23945
all 23946
all 23947
imp 863 21613
imp 6471 23949
imp 23948 23950
all 23951
* 173 1843
s 23953
= 7 23954
imp 23955 89
all 23956
imp 23957 89
* 1 23954
+ 23959 5
= 1781 23960
imp 23961 89
all 23962
imp 23963 89
imp 23964 89
imp 23958 23965
imp 23966 89
imp 23967 21574
imp 659 23968
all 23969
all 23970
imp 21527 23902
imp 871 23972
imp 23971 23973
all 23974
all 23975
* 173 1781
s 23977
= 7 23978
imp 23979 89
all 23980
imp 23981 89
* 1 23978
+ 23983 5
= 1779 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23982 23989
imp 23990 89
= 1593 667
imp 23992 89
all 23993
imp 23994 89
imp 23995 89
imp 665 23996
imp 23997 89
imp 23991 23998
imp 659 23999
all 24000
all 24001
= 896 777
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 775 24007
imp 24008 89
imp 24009 23944
imp 871 24010
imp 24002 24011
all 24012
all 24013
all 24014
* 173 1779
s 24016
= 7 24017
imp 24018 89
all 24019
imp 24020 89
* 1 24017
+ 24022 5
= 2121 24023
imp 24024 89
all 24025
imp 24026 89
imp 24027 89
imp 24021 24028
imp 24029 89
imp 24030 674
imp 659 24031
all 24032
all 24033
imp 878 23967
imp 871 24035
imp 24034 24036
all 24037
all 24038
all 24039
all 24040
= 3105 856
imp 24042 89
all 24043
imp 24044 89
imp 24045 89
imp 854 24046
imp 24047 89
imp 24048 674
imp 659 24049
all 24050
all 24051
= 1779 667
imp 24053 89
all 24054
imp 24055 89
imp 24056 89
imp 665 24057
imp 24058 89
imp 878 24059
imp 871 24060
imp 24052 24061
all 24062
all 24063
all 24064
all 24065
all 24066
spec 887 889 2459
spec 24067 293 24068
spec 24041 260 24069
spec 24015 283 24070
spec 23976 3576 24071
spec 23952 17 24072
spec 23925 5 24073
mp 23887 24074 2459
mp 14199 24075 2459
mp 276 24076 2459
mp 18562 23886 24077
imp 21550 674
imp 6471 24079
all 24080
all 24081
imp 21574 831
imp 6559 24083
all 24084
all 24085
* 707 283
s 24087
= 7 24088
imp 24089 89
all 24090
imp 24091 89
* 1 24088
+ 24093 5
= 260 24094
imp 24095 89
all 24096
imp 24097 89
imp 24098 89
imp 24092 24099
imp 24100 89
imp 24101 23719
imp 23910 24102
imp 24086 24103
imp 23929 23661
all 24105
all 24106
imp 674 21550
imp 6471 24108
imp 24107 24109
all 24110
imp 659 23903
all 24112
all 24113
imp 831 21574
imp 871 24115
imp 24114 24116
all 24117
all 24118
= 896 667
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
imp 665 24124
imp 24125 89
imp 23944 24126
imp 659 24127
all 24128
all 24129
= 293 777
imp 24131 89
all 24132
imp 24133 89
imp 24134 89
imp 775 24135
imp 24136 89
imp 24137 21613
imp 871 24138
imp 24130 24139
all 24140
all 24141
all 24142
imp 23967 674
imp 659 24144
all 24145
all 24146
imp 878 23902
imp 871 24148
imp 24147 24149
all 24150
all 24151
all 24152
all 24153
= 1779 856
imp 24155 89
all 24156
imp 24157 89
imp 24158 89
imp 854 24159
imp 24160 89
imp 24161 674
imp 659 24162
all 24163
all 24164
= 1843 667
imp 24166 89
all 24167
imp 24168 89
imp 24169 89
imp 665 24170
imp 24171 89
imp 878 24172
imp 871 24173
imp 24165 24174
all 24175
all 24176
all 24177
all 24178
all 24179
spec 887 295 2459
spec 24180 267 24181
spec 24154 132 24182
spec 24143 117 24183
spec 24119 3576 24184
spec 24111 17 24185
spec 24104 1 24186
mp 24082 24187 2459
mp 14199 24188 2459
mp 292 24189 2459
mp 19226 24078 24190
mp 18577 2459 2459
intro 24192
intro 24193
mp 23688 24191 24194
intro 24195
dne 24196
mp 18577 23674 24197
mp 13069 2459 24198
= 7 18892
imp 24200 89
all 24201
imp 24202 89
+ 18897 5
= 889 24204
imp 24205 89
all 24206
imp 24207 89
imp 24208 89
imp 24203 24209
imp 24210 89
* 1177 283
s 24212
= 7 24213
imp 24214 89
all 24215
imp 24216 89
* 1 24213
+ 24218 5
= 260 24219
imp 24220 89
all 24221
imp 24222 89
imp 24223 89
imp 24217 24224
imp 24225 89
imp 24211 24226
imp 23631 24227
spec 24081 173 2459
spec 24228 14437 24229
mp 23626 24230 23673
mp 23686 2459 2459
intro 24232
intro 24233
mp 23688 24191 24234
intro 24235
dne 24236
mp 23686 24231 24237
mp 13084 24199 24238
intro 24239
intro 24240
= 118 1591
imp 24242 89
all 24243
imp 24244 89
imp 17923 19081
imp 769 24246
spec 215 17 2459
spec 24247 1593 24248
= 708 6
imp 24250 89
all 24251
imp 24252 89
imp 24253 769
spec 405 17 2459
spec 24254 1593 24255
mp 14199 24256 2459
mp 24245 24249 24257
mp 23622 24258 2459
mp 13389 24241 24259
mp 13087 2459 24260
intro 24261
+ 10712 9323
s 24263
+ 24264 1
* 21687 267
s 24266
= 24265 24267
imp 24268 89
all 24269
imp 24270 89
* 1 24267
+ 24272 24263
= 295 24273
imp 24274 89
all 24275
imp 24276 89
imp 24277 89
imp 24271 24278
imp 24279 89
+ 117 1780
s 24281
+ 24282 1
* 21687 283
s 24284
= 24283 24285
imp 24286 89
all 24287
imp 24288 89
* 1 24285
+ 24290 24281
= 260 24291
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
imp 24289 24296
imp 24297 89
imp 24298 89
imp 24280 24299
imp 24300 89
subst 5075 17 1593 2459 5077
+ 1798 9323
s 24303
+ 24304 1
* 6563 267
s 24306
= 24305 24307
imp 24308 89
all 24309
imp 24310 89
* 1 24307
+ 24312 24303
= 295 24313
imp 24314 89
all 24315
imp 24316 89
imp 24317 89
imp 24311 24318
imp 24319 89
+ 5 1780
s 24321
+ 24322 1
* 6563 283
s 24324
= 24323 24325
imp 24326 89
all 24327
imp 24328 89
* 1 24325
+ 24330 24321
= 260 24331
imp 24332 89
all 24333
imp 24334 89
imp 24335 89
imp 24329 24336
imp 24337 89
imp 24338 89
imp 24320 24339
imp 24340 89
* 4422 260
s 24342
= 174 24343
imp 24344 89
all 24345
imp 24346 89
* 1 24343
+ 24348 17
= 267 24349
imp 24350 89
all 24351
imp 24352 89
imp 24353 89
imp 24347 24354
imp 24355 89
= 3577 24343
imp 24357 89
all 24358
imp 24359 89
+ 24348 1593
= 267 24361
imp 24362 89
all 24363
imp 24364 89
imp 24365 89
imp 24360 24366
imp 24367 89
* 6386 267
s 24369
= 6705 24370
imp 24371 89
all 24372
imp 24373 89
* 1 24370
+ 24375 1591
= 295 24376
imp 24377 89
all 24378
imp 24379 89
imp 24380 89
imp 24374 24381
imp 24382 89
= 7 24370
imp 24384 89
all 24385
imp 24386 89
+ 24375 5
= 295 24388
imp 24389 89
all 24390
imp 24391 89
imp 24392 89
imp 24387 24393
imp 24394 89
= 1593 1
imp 24395 24396
imp 24383 24397
* 6467 295
s 24399
= 174 24400
imp 24401 89
all 24402
imp 24403 89
* 1 24400
+ 24405 17
= 293 24406
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
imp 24404 24411
imp 24412 89
= 7 24400
imp 24414 89
all 24415
imp 24416 89
+ 24405 5
= 293 24418
imp 24419 89
all 24420
imp 24421 89
imp 24422 89
imp 24417 24423
imp 24424 89
imp 24425 109
imp 24413 24426
all 24427
imp 19027 109
imp 18654 24429
all 24430
all 24431
= 896 610
imp 24433 89
all 24434
imp 24435 89
imp 24436 89
imp 609 24437
imp 24438 89
= 896 285
imp 24440 89
all 24441
imp 24442 89
imp 24443 89
imp 282 24444
imp 24445 89
imp 24446 109
imp 24439 24447
all 24448
all 24449
all 24450
spec 764 260 2459
spec 24451 283 24452
spec 24432 1593 24453
spec 24428 894 24454
spec 24398 5 24455
* 4422 889
s 24457
= 3577 24458
imp 24459 89
all 24460
imp 24461 89
* 1 24458
+ 24463 1593
= 896 24464
imp 24465 89
all 24466
imp 24467 89
imp 24468 89
imp 24462 24469
imp 24470 89
= 6705 4422
imp 24472 89
all 24473
imp 24474 89
= 6901 6386
imp 24476 89
all 24477
imp 24478 89
* 6386 896
s 24480
= 7 24481
imp 24482 89
all 24483
imp 24484 89
* 1 24481
+ 24486 5
= 894 24487
imp 24488 89
all 24489
imp 24490 89
imp 24491 89
imp 24485 24492
imp 24493 89
imp 24494 24395
imp 24479 24495
spec 23663 1593 2459
spec 24496 894 24497
spec 97 3576 2459
mp 24475 24498 24499
mp 24471 24500 2459
mp 24368 24456 24501
* 6 267
s 24503
= 255 24504
imp 24505 89
all 24506
imp 24507 89
* 1 24504
+ 24509 117
= 295 24510
imp 24511 89
all 24512
imp 24513 89
imp 24514 89
imp 24508 24515
imp 24516 89
subst 24517 17 1593 2459 2459
mp 24356 24502 24518
+ 23288 1782
s 24520
+ 24521 1
= 24522 24307
imp 24523 89
all 24524
imp 24525 89
+ 24312 24520
= 295 24527
imp 24528 89
all 24529
imp 24530 89
imp 24531 89
imp 24526 24532
imp 24533 89
+ 1591 1798
s 24535
+ 24536 1
= 24537 24325
imp 24538 89
all 24539
imp 24540 89
+ 24330 24535
= 260 24542
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
imp 24541 24547
imp 24548 89
imp 24549 89
imp 24534 24550
imp 24551 89
* 4422 132
s 24553
= 7 24554
imp 24555 89
all 24556
imp 24557 89
* 1 24554
+ 24559 5
= 283 24560
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
imp 24558 24565
imp 24566 89
= 3362 24554
imp 24568 89
all 24569
imp 24570 89
+ 24559 894
= 283 24572
imp 24573 89
all 24574
imp 24575 89
imp 24576 89
imp 24571 24577
imp 24578 89
* 6386 283
s 24580
= 3577 24581
imp 24582 89
all 24583
imp 24584 89
* 1 24581
+ 24586 1593
= 260 24587
imp 24588 89
all 24589
imp 24590 89
imp 24591 89
imp 24585 24592
imp 24593 89
= 7 24581
imp 24595 89
all 24596
imp 24597 89
+ 24586 5
= 260 24599
imp 24600 89
all 24601
imp 24602 89
imp 24603 89
imp 24598 24604
imp 24605 89
= 894 1
imp 24606 24607
imp 24594 24608
* 6467 260
s 24610
= 174 24611
imp 24612 89
all 24613
imp 24614 89
* 1 24611
+ 24616 17
= 267 24617
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
imp 24615 24622
imp 24623 89
= 7 24611
imp 24625 89
all 24626
imp 24627 89
+ 24616 5
= 267 24629
imp 24630 89
all 24631
imp 24632 89
imp 24633 89
imp 24628 24634
imp 24635 89
imp 24636 109
imp 24624 24637
all 24638
= 7 23477
imp 24640 89
all 24641
imp 24642 89
+ 23482 5
= 295 24644
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
imp 24643 24649
imp 24650 89
imp 24651 109
imp 23490 24652
all 24653
all 24654
= 293 610
imp 24656 89
all 24657
imp 24658 89
imp 24659 89
imp 609 24660
imp 24661 89
= 293 285
imp 24663 89
all 24664
imp 24665 89
imp 24666 89
imp 282 24667
imp 24668 89
imp 24669 109
imp 24662 24670
all 24671
all 24672
all 24673
spec 764 132 2459
spec 24674 117 24675
spec 24655 1593 24676
spec 24639 896 24677
spec 24609 1 24678
* 4422 295
s 24680
= 3362 24681
imp 24682 89
all 24683
imp 24684 89
* 1 24681
+ 24686 894
= 293 24687
imp 24688 89
all 24689
imp 24690 89
imp 24691 89
imp 24685 24692
imp 24693 89
* 6386 293
s 24695
= 7 24696
imp 24697 89
all 24698
imp 24699 89
* 1 24696
+ 24701 5
= 889 24702
imp 24703 89
all 24704
imp 24705 89
imp 24706 89
imp 24700 24707
imp 24708 89
imp 24709 24606
imp 24479 24710
spec 24081 1593 2459
spec 24711 896 24712
mp 24475 24713 24499
mp 24694 24714 2459
mp 24579 24679 24715
* 6 283
s 24717
= 174 24718
imp 24719 89
all 24720
imp 24721 89
* 1 24718
+ 24723 17
= 260 24724
imp 24725 89
all 24726
imp 24727 89
imp 24728 89
imp 24722 24729
imp 24730 89
subst 24731 17 1593 2459 2459
mp 24567 24716 24732
* 6475 132
s 24734
= 23243 24735
imp 24736 89
all 24737
imp 24738 89
* 1 24735
+ 24740 23241
= 283 24741
imp 24742 89
all 24743
imp 24744 89
imp 24745 89
imp 24739 24746
imp 24747 89
* 6475 260
s 24749
= 23224 24750
imp 24751 89
all 24752
imp 24753 89
* 1 24750
+ 24755 23222
= 267 24756
imp 24757 89
all 24758
imp 24759 89
imp 24760 89
imp 24754 24761
imp 24762 89
mp 24763 2459 2459
mp 24748 24764 2459
intro 24765
subst 24552 896 1 24733 24766
subst 24341 894 5 24519 24767
subst 24301 1593 17 24302 24768
mp 13087 2459 24769
intro 24770
mp 23622 24262 24771
intro 24772
dne 24773
intro 24774
intro 24775
intro 24776
gen 24777
gen 24778
gen 24779
mp 17321 2459 24780
mp 22929 2459 2459
mp 22944 24782 2459
intro 24783
mp 22947 24781 24784
intro 24785
mp 22950 23620 24786
intro 24787
mp 22953 23589 24788
intro 24789
mp 22956 23560 24790
intro 24791
mp 23558 23559 24792
intro 24793
mp 23455 23456 24794
intro 24795
mp 23402 23403 24796
intro 24797
intro 24798
mp 23174 2459 2459
intro 24800
intro 24801
mp 23176 2459 24802
intro 24803
dne 24804
mp 23174 24799 24805
intro 24806
mp 22944 2459 2459
intro 24808
intro 24809
mp 23176 2459 24810
intro 24811
dne 24812
mp 22944 24807 24813
intro 24814
mp 23177 24815 2459
mp 23346 2459 24816
intro 24817
gen 24818
mp 23179 2459 24819
intro 24820
dne 24821
mp 23279 2459 24822
intro 24823
gen 24824
mp 23182 23212 24825
intro 24826
dne 24827
intro 24828
mp 22983 2459 2459
intro 24830
intro 24831
mp 22985 2459 24832
intro 24833
dne 24834
mp 22983 24829 24835
intro 24836
mp 22980 2459 2459
intro 24838
intro 24839
mp 22985 2459 24840
intro 24841
dne 24842
mp 22980 24837 24843
intro 24844
mp 22986 24845 2459
mp 23167 2459 24846
intro 24847
gen 24848
mp 22988 2459 24849
intro 24850
dne 24851
mp 23112 2459 24852
intro 24853
gen 24854
mp 22991 23058 24855
intro 24856
dne 24857
intro 24858
mp 971 2459 2459
intro 24860
intro 24861
mp 973 2459 24862
intro 24863
dne 24864
mp 971 24859 24865
intro 24866
mp 955 2459 2459
intro 24868
intro 24869
mp 973 2459 24870
intro 24871
dne 24872
mp 955 24867 24873
intro 24874
mp 974 2459 2459
intro 24876
intro 24877
mp 976 2459 24878
intro 24879
dne 24880
mp 974 24875 24881
intro 24882
mp 937 2459 2459
intro 24884
intro 24885
mp 976 2459 24886
intro 24887
dne 24888
mp 937 24883 24889
intro 24890
mp 977 2459 2459
intro 24892
intro 24893
mp 979 2459 24894
intro 24895
dne 24896
mp 977 24891 24897
intro 24898
mp 979 2459 19572
intro 24900
dne 24901
mp 253 24899 24902
intro 24903
mp 980 2459 2459
intro 24905
intro 24906
mp 982 2459 24907
intro 24908
dne 24909
mp 980 24904 24910
intro 24911
mp 982 2459 19588
intro 24913
dne 24914
mp 237 24912 24915
intro 24916
mp 983 24917 2459
mp 22968 2459 24918
intro 24919
gen 24920
mp 985 2459 24921
intro 24922
dne 24923
mp 22914 2459 24924
intro 24925
gen 24926
mp 988 2459 24927
intro 24928
dne 24929
mp 22859 2459 24930
intro 24931
gen 24932
mp 991 2459 24933
intro 24934
dne 24935
mp 22803 2459 24936
intro 24937
gen 24938
mp 994 2459 24939
intro 24940
dne 24941
intro 24942
gen 24943
gen 24944
gen 24945
gen 24946
gen 24947
mp 1074 22763 24948
intro 24949
imp 24651 89
all 24951
imp 863 89
all 24953
imp 24954 89
= 889 470
imp 24956 89
all 24957
imp 24958 89
imp 24959 89
imp 459 24960
imp 24961 89
imp 24962 89
all 24963
imp 24964 89
all 24965
spec 487 260 2459
spec 24966 283 24967
spec 24955 5 24968
* 707 295
s 24970
= 7 24971
imp 24972 89
all 24973
imp 24974 89
* 1 24971
+ 24976 5
= 293 24977
imp 24978 89
all 24979
imp 24980 89
imp 24981 89
imp 24975 24982
imp 24983 89
* 707 260
s 24985
= 174 24986
imp 24987 89
all 24988
imp 24989 89
* 1 24986
+ 24991 17
= 267 24992
imp 24993 89
all 24994
imp 24995 89
imp 24996 89
imp 24990 24997
imp 24998 89
= 7 24986
imp 25000 89
all 25001
imp 25002 89
+ 24991 5
= 267 25004
imp 25005 89
all 25006
imp 25007 89
imp 25008 89
imp 25003 25009
imp 25010 89
imp 25011 109
imp 24999 25012
* 709 267
s 25014
= 174 25015
imp 25016 89
all 25017
imp 25018 89
* 1 25015
+ 25020 17
= 295 25021
imp 25022 89
all 25023
imp 25024 89
imp 25025 89
imp 25019 25026
imp 25027 89
= 7 25015
imp 25029 89
all 25030
imp 25031 89
+ 25020 5
= 295 25033
imp 25034 89
all 25035
imp 25036 89
imp 25037 89
imp 25032 25038
imp 25039 89
imp 25040 109
imp 25028 25041
all 25042
spec 19230 17 19251
spec 25043 1 25044
spec 25013 5 25045
= 255 132
imp 25047 89
all 25048
imp 25049 89
= 708 283
imp 25051 89
all 25052
imp 25053 89
imp 24984 25011
imp 25054 25055
imp 816 21528
all 25057
spec 25058 17 2459
spec 25056 1 25059
mp 25050 25060 2459
mp 24651 25061 2459
mp 20392 25046 25062
mp 20570 25063 2459
subst 24984 1 5 25064 2459
mp 23490 2459 25065
intro 25066
gen 25067
mp 24952 24969 25068
intro 25069
dne 25070
intro 25071
intro 25072
intro 25073
gen 25074
gen 25075
gen 25076
gen 25077
gen 25078
gen 25079
gen 25080
mp 888 24950 25081
intro 25082
imp 515 421
imp 382 25084
all 25085
+ 12084 1
= 25087 5
imp 25088 89
all 25089
imp 25090 89
imp 25091 89
imp 25086 25092
imp 25093 89
imp 25094 89
imp 382 25095
imp 25096 89
imp 25097 89
all 25098
+ 260 117
+ 25100 1
= 25101 5
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
imp 424 25106
imp 25107 89
imp 25108 89
imp 382 25109
imp 25110 89
imp 25111 89
all 25112
imp 25113 89
spec 434 118 2459
spec 25114 5 25115
imp 1407 23004
all 25117
all 25118
imp 25119 89
imp 1477 25120
imp 25121 89
imp 25122 89
all 25123
imp 25124 89
imp 25125 89
all 25126
imp 25127 89
imp 831 784
imp 816 25129
all 25130
all 25131
imp 25132 89
all 25133
imp 2582 89
all 25135
imp 25136 89
imp 25137 421
imp 382 25138
all 25139
= 2277 5
imp 25141 89
all 25142
imp 25143 89
imp 863 784
imp 1407 25145
all 25146
all 25147
imp 25148 89
all 25149
imp 25150 89
imp 25144 25151
imp 25140 25152
imp 382 25153
= 3050 5
imp 25155 89
all 25156
imp 25157 89
imp 21527 784
imp 659 25159
all 25160
all 25161
imp 25162 89
all 25163
imp 25164 89
imp 25158 25165
imp 424 25166
imp 382 25167
all 25168
imp 24126 784
imp 659 25170
all 25171
all 25172
imp 25173 89
all 25174
imp 25175 89
imp 20437 25176
imp 424 25177
imp 382 25178
all 25179
all 25180
spec 797 132 2459
spec 25181 117 25182
spec 25169 17 25183
spec 25154 1 25184
mp 382 25185 2459
mp 25086 25186 2459
= 2567 12084
imp 25188 89
all 25189
imp 25190 89
= 2277 25100
imp 25192 89
all 25193
imp 25194 89
imp 25105 25144
imp 25195 25196
= 3050 17
imp 25198 89
all 25199
imp 25200 89
imp 113 25158
imp 25201 25202
all 25203
spec 130 132 2459
spec 25204 4936 25205
spec 25197 1 25206
= 4936 4936
spec 25189 5 2459
refl 4936
law 25210
mp 25208 25209 25211
intro 25212
mp 25191 25207 25213
mp 25091 25214 2459
mp 5188 25187 25215
= 956 2493
imp 25217 89
all 25218
imp 25219 89
+ 2498 283
= 17 25221
imp 25222 89
all 25223
imp 25224 89
imp 25225 89
imp 25220 25226
imp 25227 89
imp 2473 23019
all 25229
all 25230
imp 25231 89
imp 25228 25232
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 25237 89
all 25238
imp 25239 89
= 708 5917
imp 25241 89
all 25242
imp 25243 89
+ 5922 132
= 5 25245
imp 25246 89
all 25247
imp 25248 89
imp 25249 89
imp 25244 25250
imp 25251 89
= 132 18361
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
imp 18359 25257
imp 25258 89
= 117 18361
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
imp 18359 25264
imp 25265 89
imp 25259 25266
imp 1407 25267
all 25268
all 25269
imp 25270 89
imp 25252 25271
imp 25272 89
imp 25273 89
all 25274
imp 25137 567
imp 382 25276
all 25277
= 8 260
imp 25279 89
all 25280
imp 25281 89
imp 25282 645
imp 382 25283
all 25284
* 938 132
s 25286
= 174 25287
imp 25288 89
all 25289
imp 25290 89
* 1 25287
+ 25292 17
= 5 25293
imp 25294 89
all 25295
imp 25296 89
imp 25297 89
imp 25291 25298
imp 25299 89
= 283 667
imp 25301 89
all 25302
imp 25303 89
imp 25304 89
imp 665 25305
imp 25306 89
imp 25307 681
imp 2473 25308
all 25309
all 25310
imp 25311 89
imp 25300 25312
imp 25313 89
imp 25314 89
all 25315
imp 25316 89
imp 417 25317
imp 25285 25318
imp 641 25319
imp 417 519
imp 382 25321
all 25322
= 5 20563
imp 25324 89
all 25325
imp 25326 89
imp 25327 89
imp 20562 25328
imp 25329 89
= 260 824
imp 25331 89
all 25332
imp 25333 89
imp 25334 89
imp 822 25335
imp 25336 89
= 117 824
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
imp 822 25342
imp 25343 89
imp 25337 25344
imp 659 25345
all 25346
all 25347
imp 25348 89
imp 25330 25349
imp 25350 89
imp 25351 89
all 25352
imp 25353 89
imp 515 25354
imp 25323 25355
imp 511 25356
all 25357
spec 697 1 2459
spec 696 5 25359
spec 25358 117 25360
spec 25320 17 25361
mp 378 25362 2459
mp 25278 25363 2459
= 25101 17
imp 25365 89
all 25366
imp 25367 89
= 118 25100
imp 25369 89
all 25370
imp 25371 89
+ 267 132
= 133 25373
imp 25374 89
all 25375
imp 25376 89
+ 25373 1
= 25378 5
imp 25379 89
all 25380
imp 25381 89
imp 25382 769
imp 25377 25383
imp 113 5188
imp 5113 25385
all 25386
spec 130 17 2459
spec 25387 12084 25388
spec 25384 5 25389
= 12159 12084
spec 25370 283 2459
spec 12586 283 12587
mp 25391 25392 25393
intro 25394
mp 25372 25390 25395
mp 25368 25396 2459
mp 122 25364 25397
= 939 958
imp 25399 89
all 25400
imp 25401 89
+ 963 260
= 17 25403
imp 25404 89
all 25405
imp 25406 89
imp 25407 89
imp 25402 25408
imp 25409 89
imp 21550 477
imp 19986 25411
all 25412
all 25413
imp 25414 89
imp 25410 25415
imp 25416 89
imp 25417 89
all 25418
imp 25419 89
imp 25420 89
all 25421
imp 25422 89
spec 25421 1 2459
imp 863 25266
imp 1407 25425
all 25426
all 25427
imp 25428 89
imp 25252 25429
imp 25430 89
spec 25235 17 2459
mp 25252 2459 2459
= 283 18781
imp 25434 89
all 25435
imp 25436 89
imp 25437 89
imp 18780 25438
imp 25439 89
= 132 18781
imp 25441 89
all 25442
imp 25443 89
imp 25444 89
imp 18780 25445
imp 25446 89
imp 25440 25447
imp 5911 25448
= 283 824
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
imp 822 25454
imp 25455 89
imp 25337 25456
imp 19986 25457
all 25458
spec 25459 5 2459
spec 25449 1 25460
mp 1407 25461 2459
imp 19027 25440
imp 5911 25463
imp 21550 25337
imp 19986 25465
all 25466
spec 25467 5 2459
spec 25464 1 25468
mp 1407 25469 2459
mp 863 25470 2459
mp 25259 25462 25471
intro 25472
intro 25473
gen 25474
gen 25475
mp 25428 25433 25476
intro 25477
mp 25431 25432 25478
intro 25479
mp 25237 25424 25480
intro 25481
intro 25482
mp 25270 2459 2459
intro 25484
intro 25485
mp 25272 2459 25486
intro 25487
dne 25488
mp 25270 25483 25489
intro 25490
intro 25433
intro 25492
mp 25272 2459 25493
intro 25494
dne 25495
mp 25252 25491 25496
intro 25497
mp 25273 25498 2459
mp 25423 2459 25499
intro 25500
gen 25501
mp 25275 25398 25502
intro 25503
dne 25504
mp 25240 2459 25505
intro 25506
gen 25507
mp 25134 25216 25508
intro 25509
dne 25510
intro 25511
mp 25091 2459 2459
intro 25513
intro 25514
mp 25093 2459 25515
intro 25516
dne 25517
mp 25091 25512 25518
intro 25519
mp 25086 2459 2459
intro 25521
intro 25522
mp 25093 2459 25523
intro 25524
dne 25525
mp 25086 25520 25526
intro 25527
mp 25094 2459 2459
intro 25529
intro 25530
mp 25096 2459 25531
intro 25532
dne 25533
mp 25094 25528 25534
intro 25535
mp 382 2459 2459
intro 25537
intro 25538
mp 25096 2459 25539
intro 25540
dne 25541
mp 382 25536 25542
intro 25543
mp 25097 25544 2459
mp 25128 2459 25545
intro 25546
gen 25547
mp 25099 25116 25548
intro 25549
dne 25550
gen 25551
gen 25552
gen 25553
gen 25554
mp 848 25083 25555
intro 25556
= 174 132
imp 25558 89
all 25559
imp 25560 89
imp 831 25266
imp 25561 25562
all 25563
all 25564
imp 25565 89
all 25566
imp 25567 89
imp 417 25568
all 25569
= 25 17
imp 25571 89
all 25572
imp 25573 89
spec 25569 5 2459
spec 97 5 2459
mp 25574 25575 25576
intro 25577
= 174 707
imp 25579 89
all 25580
imp 25581 89
imp 25582 25562
all 25583
all 25584
imp 25585 89
all 25586
imp 25587 89
imp 574 25588
imp 25569 25589
all 25590
imp 1099 785
all 25592
all 25593
imp 25594 89
all 25595
imp 25596 89
imp 22140 25597
ind 25569
= 0 470
imp 25600 89
all 25601
imp 25602 89
imp 25603 89
imp 459 25604
imp 25605 89
imp 18368 25606
imp 1099 25607
all 25608
all 25609
spec 25595 0 2459
mp 25610 25611 22154
intro 25612
intro 25613
mp 25598 25599 25614
mp 417 2459 2459
= 174 709
imp 25617 89
all 25618
imp 25619 89
imp 863 681
imp 25620 25621
all 25622
all 25623
imp 25624 89
all 25625
imp 25626 89
imp 18788 89
all 25628
imp 831 89
all 25630
imp 25631 89
= 293 470
imp 25633 89
all 25634
imp 25635 89
imp 25636 89
imp 459 25637
imp 25638 89
imp 25639 89
all 25640
imp 25641 89
all 25642
spec 487 283 2459
spec 25643 132 25644
spec 25632 5 25645
imp 21527 25344
imp 1170 25647
all 25648
all 25649
imp 25650 89
all 25651
imp 25652 89
= 174 24088
imp 25654 89
all 25655
imp 25656 89
+ 24093 17
= 5 25658
imp 25659 89
all 25660
imp 25661 89
imp 25662 89
imp 25657 25663
imp 25664 89
imp 25456 25344
imp 816 25666
all 25667
all 25668
imp 25669 89
imp 25665 25670
imp 25671 89
imp 25672 89
all 25673
= 59 260
imp 25675 89
all 25676
imp 25677 89
imp 25137 25678
imp 382 25679
all 25680
* 709 260
s 25682
= 174 25683
imp 25684 89
all 25685
imp 25686 89
* 1 25683
+ 25688 17
= 5 25689
imp 25690 89
all 25691
imp 25692 89
imp 25693 89
imp 25687 25694
imp 25695 89
= 260 856
imp 25697 89
all 25698
imp 25699 89
imp 25700 89
imp 854 25701
imp 25702 89
= 117 856
imp 25704 89
all 25705
imp 25706 89
imp 25707 89
imp 854 25708
imp 25709 89
imp 25703 25710
imp 1407 25711
all 25712
all 25713
imp 25714 89
imp 25696 25715
imp 25716 89
imp 25717 89
all 25718
imp 25719 89
imp 25137 25720
imp 25681 25721
imp 2565 25722
= 59 267
imp 25724 89
all 25725
imp 25726 89
imp 417 25727
imp 382 25728
all 25729
= 5 23483
imp 25731 89
all 25732
imp 25733 89
imp 25734 89
imp 23481 25735
imp 25736 89
= 267 21520
imp 25738 89
all 25739
imp 25740 89
imp 25741 89
imp 21518 25742
imp 25743 89
= 117 21520
imp 25745 89
all 25746
imp 25747 89
imp 25748 89
imp 21518 25749
imp 25750 89
imp 25744 25751
imp 659 25752
all 25753
all 25754
imp 25755 89
imp 25737 25756
imp 25757 89
imp 25758 89
all 25759
imp 25760 89
imp 25282 25761
imp 25730 25762
imp 2273 25763
all 25764
= 295 667
imp 25766 89
all 25767
imp 25768 89
imp 25769 89
imp 665 25770
imp 25771 89
imp 25772 681
imp 659 25773
all 25774
all 25775
imp 25776 89
imp 655 25777
imp 25778 89
imp 25779 89
all 25780
imp 25781 89
imp 417 25782
imp 648 25783
imp 641 25784
all 25785
all 25786
spec 697 5 2459
spec 25787 117 25788
spec 25765 17 25789
spec 25723 1 25790
mp 511 25791 2459
= 8 267
imp 25793 89
all 25794
imp 25795 89
imp 25796 25678
imp 382 25797
spec 25798 1 2459
mp 382 25799 2459
= 133 260
imp 25801 89
all 25802
imp 25803 89
= 25 283
imp 25805 89
all 25806
imp 25807 89
imp 5188 113
imp 25808 25809
spec 130 1 2459
spec 129 117 25811
spec 25810 283 25812
mp 515 25813 2459
mp 25804 25814 2459
mp 25282 25800 25815
intro 25816
intro 25817
gen 25818
mp 522 25792 25819
= 3050 132
imp 25821 89
all 25822
imp 25823 89
imp 20437 113
imp 21667 25825
spec 129 260 25811
spec 25826 117 25827
= 8 295
imp 25829 89
all 25830
imp 25831 89
imp 18887 25832
= 8 293
imp 25834 89
all 25835
imp 25836 89
imp 863 25837
all 25838
imp 6300 89
all 25840
imp 25841 89
imp 24962 25842
all 25843
all 25844
spec 702 260 2459
spec 25845 283 25846
spec 25839 17 25847
spec 25833 1 25848
mp 18788 25849 2459
mp 25796 25828 25850
mp 25824 25851 2459
mp 515 25820 25852
imp 21550 25710
imp 1499 25854
all 25855
all 25856
imp 25857 89
all 25858
imp 25859 89
spec 25858 1 2459
imp 13383 89
= 255 267
imp 25863 89
all 25864
imp 25865 89
= 260 19219
imp 25867 89
all 25868
imp 25869 89
imp 25870 89
imp 19218 25871
imp 25872 89
= 132 19219
imp 25874 89
all 25875
imp 25876 89
imp 25877 89
imp 19218 25878
imp 25879 89
imp 25873 25880
imp 25866 25881
= 283 21520
imp 25883 89
all 25884
imp 25885 89
imp 25886 89
imp 21518 25887
imp 25888 89
imp 25744 25889
imp 2473 25890
all 25891
spec 25892 5 2459
spec 25882 1 25893
mp 816 25894 2459
= 7 18549
imp 25896 89
all 25897
imp 25898 89
+ 18554 5
= 896 25900
imp 25901 89
all 25902
imp 25903 89
imp 25904 89
imp 25899 25905
imp 25906 89
imp 25907 25873
imp 25866 25908
imp 21574 25744
imp 2473 25910
all 25911
spec 25912 5 2459
spec 25909 1 25913
mp 816 25914 2459
mp 21527 25915 2459
mp 25456 25895 25916
intro 25917
spec 21669 283 21670
spec 21676 283 21677
mp 1170 25920 2459
mp 2581 25919 25921
mp 25862 25922 2459
mp 816 25918 25923
mp 25344 2459 25924
intro 25925
* 6 295
s 25927
= 174 25928
imp 25929 89
all 25930
imp 25931 89
* 1 25928
+ 25933 17
= 132 25934
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
imp 25932 25939
imp 25940 89
subst 15289 5 283 2459 15752
* 938 293
s 25943
= 7 25944
imp 25945 89
all 25946
imp 25947 89
* 1 25944
+ 25949 5
= 889 25950
imp 25951 89
all 25952
imp 25953 89
imp 25954 89
imp 25948 25955
imp 25956 89
* 940 295
s 25958
= 7 25959
imp 25960 89
all 25961
imp 25962 89
* 1 25959
+ 25964 5
= 132 25965
imp 25966 89
all 25967
imp 25968 89
imp 25969 89
imp 25963 25970
imp 25971 89
= 708 25944
imp 25973 89
all 25974
imp 25975 89
+ 25949 132
= 889 25977
imp 25978 89
all 25979
imp 25980 89
imp 25981 89
imp 25976 25982
imp 25983 89
* 940 889
s 25985
= 956 25986
imp 25987 89
all 25988
imp 25989 89
* 1 25986
+ 25991 283
= 896 25992
imp 25993 89
all 25994
imp 25995 89
imp 25996 89
imp 25990 25997
imp 25998 89
= 7 25986
imp 26000 89
all 26001
imp 26002 89
+ 25991 5
= 896 26004
imp 26005 89
all 26006
imp 26007 89
imp 26008 89
imp 26003 26009
imp 26010 89
imp 26011 5209
imp 25999 26012
* 1714 896
s 26014
= 174 26015
imp 26016 89
all 26017
imp 26018 89
* 1 26015
+ 26020 17
= 894 26021
imp 26022 89
all 26023
imp 26024 89
imp 26025 89
imp 26019 26026
imp 26027 89
= 7 26015
imp 26029 89
all 26030
imp 26031 89
+ 26020 5
= 894 26033
imp 26034 89
all 26035
imp 26036 89
imp 26037 89
imp 26032 26038
imp 26039 89
imp 26040 109
imp 26028 26041
all 26042
* 254 894
s 26044
= 174 26045
imp 26046 89
all 26047
imp 26048 89
* 1 26045
+ 26050 17
= 1593 26051
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
imp 26049 26056
imp 26057 89
= 7 26045
imp 26059 89
all 26060
imp 26061 89
+ 26050 5
= 1593 26063
imp 26064 89
all 26065
imp 26066 89
imp 26067 89
imp 26062 26068
imp 26069 89
imp 26070 109
imp 26058 26071
all 26072
all 26073
= 1591 610
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
imp 609 26079
imp 26080 89
= 1591 285
imp 26082 89
all 26083
imp 26084 89
imp 26085 89
imp 282 26086
imp 26087 89
imp 26088 109
imp 26081 26089
all 26090
all 26091
all 26092
spec 764 293 2459
spec 26093 295 26094
spec 26074 283 26095
spec 26043 117 26096
spec 26013 1 26097
mp 25984 26098 2459
mp 25957 26099 2459
subst 25972 117 1 26100 2459
intro 26101
* 6 889
s 26103
= 174 26104
imp 26105 89
all 26106
imp 26107 89
* 1 26104
+ 26109 17
= 896 26110
imp 26111 89
all 26112
imp 26113 89
imp 26114 89
imp 26108 26115
imp 26116 89
subst 10004 283 5 25942 10200
subst 26117 5 283 26118 2459
mp 25957 26102 26119
subst 25941 283 5 25942 26120
mp 25344 2459 26121
intro 26122
mp 25862 25926 26123
intro 26124
dne 26125
intro 26126
intro 26127
gen 26128
gen 26129
mp 25650 25861 26130
intro 26131
intro 26132
mp 25669 2459 2459
intro 26134
intro 26135
mp 25671 2459 26136
intro 26137
dne 26138
mp 25669 26133 26139
intro 26140
mp 25665 2459 2459
intro 26142
intro 26143
mp 25671 2459 26144
intro 26145
dne 26146
mp 25665 26141 26147
intro 26148
mp 25672 26149 2459
mp 25860 2459 26150
intro 26151
gen 26152
mp 25674 25853 26153
intro 26154
dne 26155
mp 25653 2459 26156
intro 26157
gen 26158
mp 25629 25646 26159
intro 26160
dne 26161
mp 25627 2459 26162
intro 26163
gen 26164
mp 25567 25616 26165
intro 26166
dne 26167
intro 26168
= 25 173
imp 26170 89
all 26171
imp 26172 89
imp 191 113
imp 26173 26174
spec 129 198 25811
spec 26175 17 26176
spec 107 1 2459
mp 107 26177 26178
mp 574 26179 2459
mp 417 26169 26180
intro 26181
intro 26182
gen 26183
mp 25591 25615 26184
mp 25570 25578 26185
intro 26186
intro 26187
intro 26188
gen 26189
gen 26190
gen 26191
gen 26192
mp 798 25557 26193
intro 26194
+ 618 5
= 26196 283
imp 26197 89
all 26198
imp 26199 89
imp 26200 89
imp 282 26201
imp 26202 89
+ 618 17
= 26204 283
imp 26205 89
all 26206
imp 26207 89
imp 26208 89
imp 609 26209
imp 26210 89
= 255 24088
imp 26212 89
all 26213
imp 26214 89
* 24088 1
+ 26216 117
= 26217 260
imp 26218 89
all 26219
imp 26220 89
imp 26221 89
imp 26215 26222
imp 26223 89
+ 26216 5
= 26225 260
imp 26226 89
all 26227
imp 26228 89
imp 26229 89
imp 24092 26230
imp 26231 89
imp 26232 1766
imp 26224 26233
* 25683 1
+ 26235 17
= 26236 267
imp 26237 89
all 26238
imp 26239 89
imp 26240 89
imp 25687 26241
imp 26242 89
= 7 25683
imp 26244 89
all 26245
imp 26246 89
+ 26235 5
= 26248 267
imp 26249 89
all 26250
imp 26251 89
imp 26252 89
imp 26247 26253
imp 26254 89
imp 26255 109
imp 26243 26256
all 26257
= 733 295
imp 26259 89
all 26260
imp 26261 89
imp 26262 89
imp 732 26263
imp 26264 89
= 441 295
imp 26266 89
all 26267
imp 26268 89
imp 26269 89
imp 439 26270
imp 26271 89
imp 26272 109
imp 26265 26273
all 26274
all 26275
spec 752 132 2459
spec 26276 454 26277
spec 26258 5 26278
spec 26234 1 26279
imp 24101 26232
* 661 1
+ 26282 5
= 26283 267
imp 26284 89
all 26285
imp 26286 89
imp 26287 89
imp 665 26288
imp 26289 89
imp 674 26290
all 26291
= 295 470
imp 26293 89
all 26294
imp 26295 89
imp 26296 89
imp 459 26297
imp 26298 89
= 461 295
imp 26300 89
all 26301
imp 26302 89
imp 26303 89
imp 459 26304
imp 26305 89
imp 26299 26306
all 26307
all 26308
spec 757 132 2459
spec 26309 117 26310
spec 26292 17 26311
spec 26281 5 26312
mp 617 26313 2459
mp 26211 26280 26314
spec 26281 1 26312
mp 292 26316 2459
mp 26203 26315 26317
intro 26318
intro 26319
gen 26320
gen 26321
gen 26322
gen 26323
gen 26324
mp 765 26195 26325
intro 26326
mp 459 2459 2459
intro 26328
intro 26329
mp 476 2459 26330
intro 26331
dne 26332
mp 459 2459 26333
mp 474 2459 2459
intro 26335
intro 26336
mp 476 2459 26337
intro 26338
dne 26339
spec 26206 1 2459
* 278 5
+ 26342 17
= 26343 1
subst 16449 132 470 2459 16451
= 26343 42
= 618 284
spec 66 455 2459
spec 26347 1 26348
refl 461
law 26350
subst 26346 460 469 26349 26351
subst 26344 470 132 26345 26352
mp 462 26341 26353
intro 26354
mp 26208 2459 26355
intro 26356
gen 26357
mp 473 26340 26358
intro 26359
dne 26360
mp 465 26334 26361
intro 26362
intro 26363
gen 26364
gen 26365
gen 26366
gen 26367
mp 758 26327 26368
intro 26369
imp 719 89
all 26371
+ 714 17
= 715 26373
= 5168 12384
= 132 117
imp 26375 26376
= 11271 13
imp 26378 17948
all 26379
spec 46 117 2459
spec 26380 17 26381
spec 26377 714 26382
+ 20256 132
= 26384 1
* 709 1
+ 26386 117
+ 20256 117
= 26387 26388
imp 417 1766
imp 126 26390
spec 219 5 2459
spec 26391 1 26392
= 255 709
imp 26394 89
all 26395
imp 26396 89
= 708 938
imp 26398 89
all 26399
imp 26400 89
+ 1427 117
= 26402 260
+ 26386 132
= 26404 260
imp 26405 209
imp 26403 26406
imp 26401 26407
= 956 940
imp 26409 89
all 26410
imp 26411 89
+ 2492 132
= 26413 267
* 938 1
+ 26415 283
= 26416 267
imp 26417 209
imp 26414 26418
imp 26412 26419
all 26420
= 939 1714
imp 26422 89
all 26423
imp 26424 89
+ 957 283
= 26426 295
* 940 1
+ 26428 17
= 26429 295
imp 26430 209
imp 26427 26431
imp 26425 26432
all 26433
all 26434
= 708 1635
imp 26436 89
all 26437
imp 26438 89
+ 2243 117
= 26440 293
* 1714 1
+ 26442 17
= 26443 293
imp 26444 209
imp 26441 26445
imp 26439 26446
all 26447
all 26448
all 26449
= 715 889
= 718 889
imp 26452 209
imp 26451 26453
imp 713 26454
all 26455
all 26456
all 26457
all 26458
spec 727 283 2459
spec 26459 132 26460
spec 26450 17 26461
spec 26435 117 26462
spec 26421 1 26463
spec 26408 5 26464
mp 26397 26465 2459
mp 719 26466 2459
mp 716 26467 2459
mp 113 26393 26468
= 956 938
imp 26470 89
all 26471
imp 26472 89
= 26384 260
= 26387 260
imp 26475 417
imp 26474 26476
imp 26473 26477
= 939 940
imp 26479 89
all 26480
imp 26481 89
+ 2492 283
= 26483 267
+ 26415 132
= 26485 267
imp 26486 209
imp 26484 26487
imp 26482 26488
all 26489
= 1728 1714
imp 26491 89
all 26492
imp 26493 89
+ 957 260
= 26495 295
imp 26496 26431
imp 26494 26497
all 26498
all 26499
spec 26450 117 26461
spec 26500 17 26501
spec 26490 5 26502
spec 26478 1 26503
mp 713 26504 2459
mp 716 26505 2459
mp 719 26506 2459
mp 209 26469 26507
subst 15289 5 1 26508 15752
subst 15757 1 5 26509 15765
refl 26373
law 26511
subst 26389 5 1 26510 26512
= 1 26402
refl 718
law 26515
subst 26514 718 283 2459 26516
subst 10077 718 26373 26513 26517
subst 26385 283 26373 26518 2459
mp 26374 26383 26519
mp 20109 2459 26520
intro 26521
gen 26522
mp 26372 2459 26523
intro 26524
dne 26525
mp 37 2459 26526
intro 26527
gen 26528
mp 736 2459 26529
intro 26530
dne 26531
intro 26532
mp 744 2459 2459
intro 26534
intro 26535
mp 746 2459 26536
intro 26537
dne 26538
mp 744 26533 26539
intro 26540
mp 439 2459 2459
intro 26542
intro 26543
mp 746 2459 26544
intro 26545
dne 26546
mp 439 26541 26547
intro 26548
mp 747 26549 2459
intro 26550
mp 737 2459 2459
intro 26552
intro 26553
mp 739 2459 26554
intro 26555
dne 26556
mp 737 26551 26557
intro 26558
mp 732 2459 2459
intro 26560
intro 26561
mp 739 2459 26562
intro 26563
dne 26564
mp 732 26559 26565
intro 26566
mp 740 26567 2459
intro 26568
intro 26569
gen 26570
gen 26571
gen 26572
gen 26573
mp 753 26370 26574
intro 26575
s 26384
+ 26577 1
= 26578 26384
imp 26579 89
all 26580
imp 26581 89
spec 186 715 2459
+ 26402 1
= 26584 26384
imp 26585 89
all 26586
imp 26587 89
= 26578 26402
imp 26589 89
all 26590
imp 26591 89
+ 20608 283
s 26593
+ 26594 1
* 938 17
+ 26596 132
= 26595 26597
imp 26598 89
all 26599
imp 26600 89
+ 26597 1
= 26602 5
imp 26603 89
all 26604
imp 26605 89
= 26595 5
imp 26607 89
all 26608
imp 26609 89
imp 26606 26610
imp 26601 26611
* 940 132
+ 26613 260
s 26614
+ 26615 1
= 26616 17
imp 26617 89
all 26618
imp 26619 89
= 26616 5
imp 26621 89
all 26622
imp 26623 89
imp 113 26624
imp 26620 26625
all 26626
s 715
spec 130 26628 2459
spec 26627 718 26629
spec 26612 715 26630
+ 20256 709
+ 26632 1
= 26633 26402
imp 26634 89
all 26635
imp 26636 89
= 26578 26632
imp 26638 89
all 26639
imp 26640 89
+ 20608 938
= 26595 26642
imp 26643 89
all 26644
imp 26645 89
+ 26642 1
= 26647 5
imp 26648 89
all 26649
imp 26650 89
imp 26651 26610
imp 26646 26652
+ 714 707
spec 26627 26654 26629
spec 26653 718 26655
+ 20256 707
+ 26657 1
= 26658 26632
imp 26659 89
all 26660
imp 26661 89
= 26578 26657
imp 26663 89
all 26664
imp 26665 89
+ 20608 709
= 26595 26667
imp 26668 89
all 26669
imp 26670 89
+ 26667 1
= 26672 5
imp 26673 89
all 26674
imp 26675 89
imp 26676 26610
imp 26671 26677
+ 714 254
spec 26627 26679 26629
spec 26678 26654 26680
= 26628 26679
= 26577 1
imp 26683 26610
spec 115 26628 2459
spec 26684 26679 26685
= 1 26657
addS 714 117
law 26688
refl 26679
law 26690
subst 26687 26679 26628 26689 26691
mp 26682 26686 26692
mp 26666 26681 26693
+ 20256 1
= 26695 20256
imp 26696 89
all 26697
imp 26698 89
+ 20608 1
= 26700 20608
imp 26701 89
all 26702
imp 26703 89
+ 20608 5
= 26672 26705
imp 26706 89
all 26707
imp 26708 89
imp 19091 26709
imp 26704 26710
+ 26613 1
= 26712 26613
imp 26713 89
all 26714
imp 26715 89
+ 26613 17
+ 26717 1
+ 26613 5
= 26718 26719
imp 26720 89
all 26721
imp 26722 89
imp 113 26723
imp 26716 26724
all 26725
+ 21805 1
= 26727 117
imp 26728 89
all 26729
imp 26730 89
+ 21805 17
+ 26732 1
= 26733 140
imp 26734 89
all 26735
imp 26736 89
imp 113 26737
imp 26731 26738
all 26739
all 26740
spec 149 714 2459
spec 26741 714 26742
spec 26726 254 26743
spec 26711 707 26744
spec 97 714 2459
mp 26699 26745 26746
mp 713 26747 2459
mp 26662 26694 26748
mp 26641 26656 26749
+ 1427 1
= 26751 26402
imp 26752 89
all 26753
imp 26754 89
= 26633 1427
imp 26756 89
all 26757
imp 26758 89
= 26647 26596
imp 26760 89
all 26761
imp 26762 89
+ 26596 1
= 26764 5
imp 26765 89
all 26766
imp 26767 89
imp 26768 26651
imp 26763 26769
+ 26613 940
+ 26771 1
= 26772 17
imp 26773 89
all 26774
imp 26775 89
= 26772 5
imp 26777 89
all 26778
imp 26779 89
imp 113 26780
imp 26776 26781
all 26782
spec 130 26654 2459
spec 26783 717 26784
spec 26770 718 26785
* 709 173
+ 26787 1
= 26788 1427
imp 26789 89
all 26790
imp 26791 89
= 26633 26787
imp 26793 89
all 26794
imp 26795 89
* 938 254
= 26647 26797
imp 26798 89
all 26799
imp 26800 89
+ 26797 1
= 26802 5
imp 26803 89
all 26804
imp 26805 89
imp 26806 26651
imp 26801 26807
* 707 6
spec 26783 26809 26784
spec 26808 717 26810
= 26654 26809
= 26632 1
imp 26813 26651
spec 115 26654 2459
spec 26814 26809 26815
= 1 26787
mulS 707 5
law 26818
refl 26809
law 26820
subst 26817 26809 26654 26819 26821
mp 26812 26816 26822
mp 26796 26811 26823
= 26802 2492
imp 26825 89
all 26826
imp 26827 89
imp 20441 26828
imp 20607 26829
= 1728 940
imp 26831 89
all 26832
imp 26833 89
+ 5566 1
= 26835 957
imp 26836 89
all 26837
imp 26838 89
imp 113 26839
imp 26834 26840
all 26841
= 1715 117
imp 26843 89
all 26844
imp 26845 89
* 1714 17
+ 26847 1
= 26848 153
imp 26849 89
all 26850
imp 26851 89
imp 113 26852
imp 26846 26853
all 26854
all 26855
spec 162 707 2459
spec 26856 707 26857
spec 26842 6 26858
spec 26830 1 26859
mp 20603 26860 20641
mp 191 26861 2459
mp 26792 26824 26862
mp 26759 26786 26863
= 718 718
spec 26753 17 2459
mp 26865 26866 26516
intro 26867
mp 26755 26864 26868
mp 26637 26750 26869
mp 26592 26631 26870
= 718 715
= 26402 1
imp 26873 26606
spec 115 718 2459
spec 26874 715 26875
= 1 26384
refl 715
law 26878
subst 26877 715 283 2459 26879
subst 26873 283 715 26880 2459
mp 26872 26876 26881
mp 26588 26871 26882
mp 26582 26583 26883
intro 26884
imp 209 89
spec 705 1 2459
spec 704 5 26887
mp 26886 26888 2459
mp 191 26885 26889
intro 26890
dne 26891
intro 26892
intro 26893
intro 26894
gen 26895
gen 26896
gen 26897
gen 26898
gen 26899
gen 26900
mp 728 26576 26901
intro 26902
imp 15757 89
spec 215 1 2459
spec 214 5 26905
mp 209 26906 5342
imp 1766 126
spec 115 5 2459
spec 26908 1 26909
subst 15757 1 5 2459 15765
mp 109 26910 26911
mp 113 2459 26912
intro 26913
mp 26904 26907 26914
intro 26915
gen 26916
gen 26917
mp 706 26903 26918
intro 26919
+ 5 469
= 26921 132
spec 25806 469 2459
* 5 278
+ 17 26924
= 26925 1
spec 5050 469 5051
subst 26926 470 132 26345 26927
mp 26922 26923 26928
intro 26929
mp 25808 2459 26930
intro 26931
gen 26932
mp 473 26340 26933
intro 26934
dne 26935
intro 26936
gen 26937
gen 26938
gen 26939
gen 26940
mp 703 26920 26941
intro 26942
= 7 132
imp 26944 89
all 26945
imp 26946 89
* 24718 1
* 24088 17
s 26949
= 26948 26950
imp 26951 89
all 26952
imp 26953 89
imp 26947 26954
all 26955
imp 26956 89
all 26957
imp 209 519
imp 382 26959
all 26960
* 6 260
s 26962
* 26963 1
* 262 17
s 26965
= 26964 26966
imp 26967 89
all 26968
imp 26969 89
imp 574 26970
all 26971
imp 26972 89
all 26973
imp 26974 89
imp 26961 26975
imp 511 26976
spec 591 17 2459
spec 26977 5 26978
mp 641 26979 2459
mp 648 26980 2459
+ 24093 117
= 5 26982
imp 26983 89
all 26984
imp 26985 89
imp 26986 89
imp 26215 26987
imp 26988 89
imp 831 25344
imp 816 26990
all 26991
all 26992
imp 26993 89
imp 26989 26994
imp 26995 89
imp 26996 89
all 26997
imp 26998 89
s 26342
* 277 283
+ 27001 17
* 27000 27002
+ 283 27003
= 27004 610
imp 27005 89
all 27006
imp 27007 89
imp 27008 89
imp 609 27009
imp 27010 89
* 25683 117
s 27012
* 25682 267
+ 27014 132
* 27013 27015
+ 267 27016
= 27017 667
imp 27018 89
all 27019
imp 27020 89
imp 27021 89
imp 665 27022
imp 27023 89
imp 674 27024
imp 659 27025
all 27026
all 27027
imp 27028 89
imp 27011 27029
imp 27030 89
s 460
* 454 132
+ 27033 5
* 27032 27034
+ 132 27035
spec 26997 27036 2459
= 25 277
imp 27038 89
all 27039
imp 27040 89
imp 126 21675
spec 180 5 2459
spec 27042 454 27043
= 133 277
imp 27045 89
all 27046
imp 27047 89
= 25 132
imp 27049 89
all 27050
imp 27051 89
= 118 283
imp 27053 89
all 27054
imp 27055 89
imp 5188 126
imp 27056 27057
= 133 17
imp 27059 89
all 27060
imp 27061 89
imp 113 769
imp 27062 27063
all 27064
spec 130 5 2459
spec 27065 117 27066
spec 27058 454 27067
mp 27052 27068 2459
+ 20926 1
= 27070 277
imp 27071 89
all 27072
imp 27073 89
= 133 20926
imp 27075 89
all 27076
imp 27077 89
= 2567 10257
imp 27079 89
all 27080
imp 27081 89
+ 10257 1
= 27083 5
imp 27084 89
all 27085
imp 27086 89
imp 27087 5188
imp 27082 27088
imp 113 25144
imp 2587 27090
all 27091
spec 130 117 2459
spec 27092 223 27093
spec 27089 454 27094
= 117 223
spec 5210 223 5211
= 1 20926
spec 56 117 2459
refl 223
law 27100
subst 27098 223 117 27099 27101
mp 27096 27097 27102
mp 27078 27095 27103
= 133 132
imp 27105 89
all 27106
imp 27107 89
= 238 254
imp 27109 89
all 27110
imp 27111 89
= 238 707
imp 27113 89
all 27114
imp 27115 89
= 27083 714
imp 27117 89
all 27118
imp 27119 89
imp 5188 27120
imp 27116 27121
= 238 709
imp 27123 89
all 27124
imp 27125 89
+ 20335 1
= 27127 1427
imp 27128 89
all 27129
imp 27130 89
imp 113 27131
imp 27126 27132
all 27133
= 27127 153
imp 27135 89
all 27136
imp 27137 89
imp 113 27138
imp 641 27139
all 27140
all 27141
spec 162 51 2459
spec 27142 173 27143
spec 27134 117 27144
spec 27122 117 27145
spec 373 17 2459
mp 27112 27146 27147
spec 97 117 2459
mp 27108 27148 27149
mp 27074 27104 27150
mp 27048 27069 27151
mp 27041 27044 27152
mp 609 2459 27153
* 1 27034
+ 27155 132
* 27156 455
+ 27157 5
= 27036 27158
spec 27006 27156 2459
s 618
* 27161 27002
+ 283 27162
* 1 27002
+ 27164 283
* 27165 278
+ 27166 17
= 27163 27167
s 26216
* 24087 260
+ 27170 5
* 27169 27171
+ 260 27172
* 1 27171
+ 27174 260
* 27175 24088
+ 27176 5
= 27173 27177
all 27178
s 26235
* 25682 17
+ 27181 5
* 27180 27182
+ 17 27183
* 1 27182
+ 27185 17
* 27186 25683
+ 27187 5
= 27184 27188
all 27189
all 27190
spec 604 454 2459
spec 27191 132 27192
spec 27179 5 27193
spec 27168 1 27194
mp 27159 27160 27195
intro 27196
mp 27008 27154 27197
intro 27198
mp 27011 2459 27199
= 26282 27016
imp 27201 89
all 27202
imp 27203 89
* 23477 1
= 27205 5
imp 27206 89
all 27207
imp 27208 89
= 15177 23483
imp 27210 89
all 27211
imp 27212 89
imp 27213 89
imp 23481 27214
imp 27215 89
imp 27209 27216
imp 23490 27217
+ 27170 117
* 26950 27219
= 174 24971
imp 27221 89
all 27222
imp 27223 89
+ 24976 17
= 293 27225
imp 27226 89
all 27227
imp 27228 89
imp 27229 89
imp 27224 27230
imp 27231 89
* 24971 1
= 27233 5
imp 27234 89
all 27235
imp 27236 89
+ 293 5
= 27238 27225
imp 27239 89
all 27240
imp 27241 89
imp 27242 89
imp 27224 27243
imp 27244 89
imp 27237 27245
imp 27232 27246
all 27247
* 18641 1
= 27249 5
imp 27250 89
all 27251
imp 27252 89
+ 889 5
= 27254 18647
imp 27255 89
all 27256
imp 27257 89
imp 27258 89
imp 18645 27259
imp 27260 89
imp 27253 27261
imp 18654 27262
all 27263
all 27264
+ 896 5
= 27266 610
imp 27267 89
all 27268
imp 27269 89
imp 27270 89
imp 609 27271
imp 27272 89
imp 622 27273
imp 24439 27274
all 27275
all 27276
all 27277
spec 636 260 2459
spec 27278 283 27279
spec 27265 5 27280
spec 27248 1 27281
spec 27218 27220 27282
mp 674 27283 2459
= 26282 27013
imp 27285 89
all 27286
imp 27287 89
* 938 267
s 27289
* 27290 132
s 27291
= 27205 27292
imp 27293 89
all 27294
imp 27295 89
* 27292 5
= 27205 27297
imp 27298 89
all 27299
imp 27300 89
imp 27296 27301
= 27233 17
imp 27303 89
all 27304
imp 27305 89
= 27233 69
imp 27307 89
all 27308
imp 27309 89
imp 27306 27310
all 27311
spec 402 24718 2459
spec 27312 26950 27313
spec 27302 27219 27314
= 7 260
imp 27316 89
all 27317
imp 27318 89
* 24504 1
= 27320 27292
imp 27321 89
all 27322
imp 27323 89
imp 27319 27324
spec 27325 5 2459
mp 659 27326 2459
mp 27288 27315 27327
mp 27204 27284 27328
intro 27329
intro 27330
gen 27331
gen 27332
mp 27028 27200 27333
intro 27334
mp 27031 27037 27335
intro 27336
mp 26999 2459 27337
intro 27338
gen 27339
mp 26958 26981 27340
intro 27341
dne 27342
intro 27343
intro 27344
intro 27345
gen 27346
gen 27347
gen 27348
gen 27349
mp 698 26943 27350
intro 27351
mp 609 2459 2459
intro 27353
intro 27354
mp 616 2459 27355
intro 27356
dne 27357
mp 609 2459 27358
mp 614 2459 2459
intro 27360
intro 27361
mp 616 2459 27362
intro 27363
dne 27364
= 12082 26982
imp 27366 89
all 27367
imp 27368 89
= 26216 17
imp 27370 89
all 27371
+ 267 117
+ 25688 132
= 27373 27374
imp 27375 89
all 27376
imp 27377 89
* 8 24088
+ 27379 117
= 12082 27380
spec 27376 8 2459
* 18 25683
+ 27383 132
= 12384 27384
* 5 24088
+ 27386 117
subst 15780 260 27387 2459 15782
* 17 25683
+ 27389 132
+ 27390 1
= 27391 27384
* 25683 5
= 1 27393
refl 26216
law 27395
subst 27394 26216 17 2459 27396
subst 5075 17 26216 27397 5077
+ 27390 27393
= 27399 1
* 1 11726
* 5 11726
+ 1100 117
+ 27402 27403
+ 5 27404
+ 4842 27405
+ 27401 27406
+ 1 27407
= 1 27384
= 27384 1
+ 27402 1100
+ 5 27411
+ 4842 27412
+ 27401 27413
+ 1 27414
+ 27415 117
* 283 260
* 5 27417
* 17 27417
+ 27419 11214
+ 17 27420
+ 1312 27421
+ 27418 27422
+ 5 27423
+ 27424 132
= 27425 1
+ 27414 117
+ 1 27427
+ 27423 132
+ 5 27429
= 27430 8
= 27429 1
+ 27413 117
+ 27401 27433
+ 27422 132
+ 27418 27435
+ 27418 1
= 27436 27437
= 27435 1
+ 27412 117
+ 4842 27440
+ 27421 132
+ 1312 27442
= 27443 11795
= 27442 1
+ 27411 117
+ 5 27446
+ 27420 132
+ 17 27448
= 27449 25
+ 27420 1
+ 27419 11828
= 27451 27452
* 260 267
* 117 27454
+ 27455 5
+ 27456 1
+ 27455 8
= 27457 27458
all 27459
spec 23 27402 2459
spec 27460 1100 27461
spec 27453 117 27462
refl 27447
law 27464
subst 27450 27446 27404 27463 27465
+ 27421 1
+ 17 27451
= 27467 27468
+ 117 8
= 164 27470
all 27471
spec 23 5 2459
spec 27472 27411 27473
spec 27469 117 27474
subst 27445 27447 27405 27466 27475
refl 27441
law 27477
subst 27444 27440 27405 27476 27478
+ 27422 1
+ 1312 27467
= 27480 27481
spec 12379 27412 12380
spec 27482 117 27483
subst 27439 27441 27406 27479 27484
refl 27434
law 27486
subst 27438 27433 27406 27485 27487
+ 27423 1
+ 27418 27480
= 27489 27490
* 17 27454
+ 27492 5
+ 27493 1
+ 27492 8
= 27494 27495
all 27496
spec 23 27401 2459
spec 27497 27413 27498
spec 27491 117 27499
subst 27432 27434 27407 27488 27500
refl 27428
law 27502
subst 27431 27427 27407 27501 27503
+ 27424 1
+ 5 27489
= 27505 27506
spec 23 1 2459
spec 22 27414 27508
spec 27507 117 27509
subst 27426 27428 27408 27504 27510
= 27384 5168
= 27383 1
+ 11726 283
+ 51 27514
* 13 27515
+ 27417 260
+ 51 27517
* 5016 27518
= 27519 1
+ 27401 4842
+ 1 27521
+ 27522 27412
+ 27418 1312
+ 5 27524
+ 27525 27421
= 27526 1
+ 27521 27412
+ 1 27528
+ 27524 27421
+ 5 27530
= 27531 8
+ 27524 1
+ 27418 11795
= 27533 27534
spec 27497 4842 27498
spec 27535 27412 27536
refl 27529
law 27538
subst 27532 27528 27414 27537 27539
+ 27525 1
+ 5 27533
= 27541 27542
spec 22 27521 27508
spec 27543 27412 27544
subst 27527 27529 27415 27540 27545
* 1 27515
* 5 27515
+ 27547 27548
* 5 27518
* 17 27518
+ 27550 27551
= 27552 1
+ 27522 27548
+ 27525 27551
= 27555 27541
= 27551 1
* 5 51
* 5 27514
+ 27558 27559
* 17 51
* 17 27517
+ 27561 27562
= 27563 1
+ 5 27559
+ 17 27562
= 27566 25
+ 27417 1
* 17 27568
+ 27419 70
= 27569 27570
* 117 8
+ 153 391
= 27572 27573
all 27574
spec 74 5 2459
spec 27575 11726 27576
spec 27571 283 27577
refl 27565
law 27579
subst 27567 27559 27411 27578 27580
+ 1 27562
= 27563 27582
spec 53 5 2459
refl 27560
law 27585
subst 27583 27558 5 27584 27586
subst 27564 27565 27412 27581 27587
* 17 238
+ 27561 70
= 27589 27590
spec 27575 51 27576
spec 27591 27514 27592
subst 27557 27560 27412 27588 27593
refl 27554
law 27595
subst 27556 27548 27412 27594 27596
+ 1 27551
= 27552 27598
= 27550 1
* 1 27514
+ 52 27601
* 5 27517
+ 27558 27603
= 27604 1
+ 1 27601
+ 5 27603
= 27607 8
* 5 27568
+ 27418 59
= 27609 27610
spec 74 1 2459
spec 73 11726 27612
spec 27611 283 27613
refl 27606
law 27615
subst 27608 27601 27521 27614 27616
+ 1 27603
= 27604 27618
spec 53 1 2459
refl 27602
law 27621
subst 27619 52 1 27620 27622
subst 27605 27606 27522 27617 27623
* 5 238
+ 27558 59
= 27625 27626
spec 73 51 27612
spec 27627 27514 27628
subst 27600 27602 27522 27624 27629
refl 27549
law 27631
subst 27599 27547 27522 27630 27632
subst 27553 27554 27523 27597 27633
* 5016 1
+ 59 70
= 27635 27636
spec 80 1 2459
spec 79 5 27638
spec 27637 27515 27639
subst 27520 27549 27523 27634 27640
subst 27520 27523 27415 27546 27641
* 13 24088
* 5016 25683
= 27644 27635
= 25683 1
+ 27514 51
+ 27517 51
= 27648 1
+ 51 283
+ 11726 27650
+ 27417 238
+ 51 27568
= 27652 27653
+ 27454 8
+ 27454 1
+ 5 27656
= 27655 27657
all 27658
spec 34 11726 2459
spec 27659 51 27660
spec 27654 283 27661
+ 283 51
+ 11726 27663
+ 27417 15234
= 27665 27568
spec 12656 51 12657
refl 27664
law 27668
subst 27666 27663 27650 27667 27669
+ 27517 1
+ 27417 2277
= 27671 27672
+ 27454 5
+ 27674 1
= 27675 27655
all 27676
spec 23 11726 2459
spec 27677 283 27678
spec 27673 51 27679
subst 27649 27664 27651 27670 27680
subst 27649 27651 27515 27662 27681
s 27514
= 1 27648
+ 27514 0
s 27685
+ 27517 0
s 27687
= 27688 198
add0 27514
law 27690
refl 27686
law 27692
subst 27689 27685 27514 27691 27693
addS 27514 0
law 27695
subst 27649 27686 27683 27694 27696
refl 27647
law 27698
subst 27684 27647 27683 27697 27699
= 25683 198
= 25682 1
+ 51 132
* 27703 283
* 27650 260
= 27705 1
+ 283 11726
spec 12656 11726 12657
+ 10257 11726
+ 10260 27417
+ 1 27417
= 27710 27711
refl 27709
law 27713
subst 27712 10257 283 10272 27714
* 27650 1
+ 55 1690
= 27716 27717
spec 10283 132 10284
spec 27718 283 27719
subst 27706 27709 27707 27715 27720
subst 27706 27707 27514 27708 27721
= 25682 1693
= 709 1
+ 132 51
spec 11272 51 11273
= 1 27663
= 27663 1
+ 132 0
s 27729
s 13353
= 27731 198
add0 132
law 27733
refl 27730
law 27735
subst 27732 27729 132 27734 27736
addS 132 0
law 27738
subst 27728 27730 707 27737 27739
refl 27725
law 27741
subst 27727 27725 707 27740 27742
subst 27724 27725 27703 27726 27743
refl 24087
law 27745
subst 27723 707 27703 27744 27746
subst 27702 27704 27514 27722 27747
refl 24088
law 27749
subst 27701 24087 27514 27748 27750
subst 27646 27683 27647 27700 27751
subst 27646 27647 27515 27682 27752
refl 27643
law 27754
subst 27645 24088 27515 27753 27755
= 27383 25688
refl 27379
law 27758
subst 27757 8 13 5052 27759
subst 27513 27643 27516 27756 27760
subst 27513 27516 27415 27642 27761
refl 27380
law 27763
subst 27512 27379 27415 27762 27764
subst 27410 27416 27408 27511 27765
subst 27409 27380 27408 27766 27764
+ 27405 27522
+ 11214 132
+ 27419 27769
+ 17 27770
+ 27771 27525
= 27772 1
+ 4842 27404
+ 27401 27774
+ 1 27775
+ 5 27776
+ 1312 27770
+ 27418 27778
+ 5 27779
+ 17 27780
= 27781 1
+ 5 27775
+ 1 27783
+ 17 27779
+ 5 27785
= 27786 8
= 27785 1
+ 5 27774
+ 27401 27789
+ 17 27778
+ 27418 27791
= 27792 27437
+ 17 11795
+ 1312 25
= 27794 27795
+ 5 118
= 27470 27797
all 27798
spec 34 5 2459
spec 27799 4842 27800
spec 27796 27404 27801
refl 27790
law 27803
subst 27793 27789 27406 27802 27804
+ 17 27437
+ 27418 25
= 27806 27807
spec 27799 27401 27800
spec 27808 27774 27809
subst 27788 27790 27407 27805 27810
refl 27784
law 27812
subst 27787 27783 27407 27811 27813
spec 27799 1 27800
spec 32 27775 27815
subst 27782 27784 27408 27814 27816
+ 27404 27522
+ 5 27818
+ 27770 27525
+ 17 27820
= 27821 25
= 27820 1
+ 4842 27403
+ 27401 27824
+ 1 27825
+ 27402 27826
+ 1312 27769
+ 27418 27828
+ 5 27829
+ 27419 27830
= 27831 1
+ 27402 27825
+ 1 27833
+ 27419 27829
+ 5 27835
= 27836 8
= 27835 1
+ 27402 27824
+ 27401 27839
+ 27419 27828
+ 27418 27841
= 27842 27437
+ 27419 11795
+ 27419 1
+ 1312 27845
= 27844 27846
+ 27455 1
+ 5 27848
= 27458 27849
all 27850
spec 34 27402 2459
spec 27851 4842 27852
spec 27847 27403 27853
refl 27840
law 27855
subst 27843 27839 27774 27854 27856
+ 27419 27437
+ 27418 27845
= 27858 27859
spec 27851 27401 27852
spec 27860 27824 27861
subst 27838 27840 27775 27857 27862
refl 27834
law 27864
subst 27837 27833 27775 27863 27865
+ 27419 8
+ 5 27845
= 27867 27868
spec 27851 1 27852
spec 27869 27825 27870
subst 27832 27834 27776 27866 27871
+ 27403 27522
+ 27402 27873
+ 27769 27525
+ 27419 27875
= 27876 27845
= 27875 1
+ 27401 11143
+ 1 27879
+ 1100 27880
+ 27418 11145
+ 5 27882
+ 11214 27883
= 27884 1
+ 1100 27879
+ 1 27886
+ 11214 27882
+ 5 27888
= 27889 8
= 27888 1
+ 1100 11143
+ 27401 27892
+ 11214 11145
+ 27418 27894
= 27895 27437
+ 11214 11795
+ 1312 11828
= 27897 27898
+ 11258 1
+ 5 27900
= 12411 27901
all 27902
spec 34 1100 2459
spec 27903 4842 27904
spec 27899 117 27905
refl 27893
law 27907
subst 27896 27892 27824 27906 27908
+ 11214 27437
+ 27418 11828
= 27910 27911
spec 27903 27401 27904
spec 27912 11143 27913
subst 27891 27893 27825 27909 27914
refl 27887
law 27916
subst 27890 27886 27825 27915 27917
+ 11214 8
+ 5 11828
= 27919 27920
spec 27903 1 27904
spec 27921 27879 27922
subst 27885 27887 27826 27918 27923
+ 117 27522
+ 1100 27925
+ 132 27525
+ 11214 27927
= 27928 11828
= 27927 1
+ 117 27521
+ 1 27931
+ 132 27524
+ 5 27933
= 27934 8
= 27933 1
+ 27401 11192
+ 27418 12251
= 27938 27437
refl 27937
law 27940
subst 27939 11192 11143 11193 27941
+ 132 27437
+ 27418 133
= 27943 27944
+ 283 8
+ 5 2567
= 27946 27947
all 27948
spec 34 117 2459
spec 27949 27401 27950
spec 27945 4842 27951
subst 27936 27937 27879 27942 27952
refl 27932
law 27954
subst 27935 27931 27879 27953 27955
spec 27949 1 27950
spec 12245 27521 27957
subst 27930 27932 27880 27956 27958
refl 27926
law 27960
subst 27929 27925 27880 27959 27961
+ 27769 1
+ 11214 133
= 27963 27964
spec 12413 117 12414
spec 27965 27522 27966
subst 27878 27926 27881 27962 27967
subst 27878 27881 27826 27924 27968
refl 27874
law 27970
subst 27877 27873 27826 27969 27971
+ 27770 1
+ 27419 27963
= 27973 27974
spec 27460 27403 27461
spec 27975 27522 27976
subst 27823 27874 27827 27972 27977
subst 27823 27827 27776 27872 27978
refl 27819
law 27980
subst 27822 27818 27776 27979 27981
+ 27771 1
+ 17 27973
= 27983 27984
spec 27472 27404 27473
spec 27985 27522 27986
subst 27773 27819 27777 27982 27987
subst 27773 27777 27408 27817 27988
+ 27405 26216
+ 27771 27393
= 27991 27983
= 27393 1
* 27515 1
* 27518 5
= 27995 1
* 27514 1
+ 55 27997
* 27517 5
+ 239 27999
= 28000 1
+ 1 27997
+ 5 27999
= 28003 8
= 27999 1
* 11726 1
+ 28006 1690
* 27417 5
+ 28008 1996
= 28009 1
+ 27401 1690
+ 27418 1996
= 28012 27437
refl 28011
law 28014
subst 28013 1690 4842 4853 28015
= 28009 5363
= 28008 1
* 132 4842
* 283 1312
= 28020 1
* 4985 283
* 1100 1
* 5 1690
= 28023 28024
spec 85 132 4847
spec 28025 283 28026
* 2063 283
* 1933 260
= 28029 1693
spec 11228 1 11229
refl 28028
law 28032
subst 28030 2063 4985 28031 28033
= 1 28029
all 4864
spec 86 132 2459
spec 28036 1 28037
spec 8517 283 28038
subst 28035 28028 28019 28039 28033
subst 28021 28028 28022 28034 28040
subst 28021 28022 27401 28027 28041
* 132 1690
* 283 1996
= 28044 1690
refl 28043
law 28046
subst 28045 1690 4842 4853 28047
* 27417 1
* 283 1998
= 28049 28050
spec 28036 283 28037
spec 28051 1 28052
subst 28018 28043 28019 28048 28053
subst 28018 28019 27401 28042 28054
refl 28007
law 28056
subst 28017 28006 27401 28055 28057
subst 28010 28011 27521 28016 28058
* 27517 1
+ 28049 1998
= 28060 28061
* 27674 1
* 27454 1
+ 28064 59
= 28063 28065
all 28066
spec 80 11726 2459
spec 28067 283 28068
spec 28062 1 28069
subst 28005 28007 27521 28059 28070
refl 28002
law 28072
subst 28004 27997 27521 28071 28073
+ 1 27999
= 28000 28075
spec 56 1 2459
refl 27998
law 28078
subst 28076 55 1 28077 28079
subst 28001 28002 27522 28074 28080
* 27518 1
+ 55 28060
= 28082 28083
spec 10283 27514 10284
spec 28084 1 28085
subst 27996 27998 27522 28081 28086
= 27393 64
subst 28088 24088 27515 27753 27396
subst 27993 27994 27522 28087 28089
refl 27990
law 28091
subst 27992 26216 27522 28090 28092
+ 1 27393
= 27399 28094
= 27390 1
= 27390 5168
= 27389 1
= 27389 70
refl 27386
law 28100
subst 28099 24088 27515 27753 28101
subst 28098 27548 27412 27594 28102
refl 27387
law 28104
subst 28097 27386 27412 28103 28105
subst 28096 27440 27405 27476 28106
+ 27387 26216
refl 28108
law 28109
subst 28095 27387 27405 28107 28110
subst 27400 27990 27768 28093 28111
subst 27400 27768 27408 27989 28112
subst 27400 27408 27380 27767 28113
subst 27392 26216 17 27398 28114
subst 27385 27387 260 27388 28115
mp 27381 27382 28116
intro 28117
mp 27378 2459 28118
intro 28119
gen 28120
mp 27372 2459 28121
intro 28122
dne 28123
mp 27369 2459 28124
intro 28125
gen 28126
mp 613 27365 28127
intro 28128
dne 28129
mp 627 27359 28130
intro 28131
intro 28132
intro 28133
gen 28134
gen 28135
gen 28136
gen 28137
gen 28138
mp 637 27352 28139
intro 28140
+ 11017 17
* 799 28142
+ 117 28143
= 28144 1
* 1 1531
* 1 2049
* 17 2438
* 1 28148
+ 17 2049
+ 5 28150
+ 28149 28151
+ 28147 28152
+ 28146 28153
+ 64 28154
* 5 28142
+ 28156 117
* 28157 707
+ 28158 17
= 1 28159
= 28159 1
+ 28149 28150
+ 28147 28162
+ 28146 28163
+ 64 28164
+ 28165 5
* 5 2047
* 5 11065
* 117 2556
* 5 28169
+ 117 11065
+ 28170 28171
+ 28168 28172
+ 28167 28173
+ 11300 28174
+ 28175 17
= 28176 1
+ 28164 5
+ 64 28178
+ 28174 17
+ 11300 28180
+ 11300 1
= 28181 28182
= 28180 1
+ 28163 5
+ 28146 28185
+ 28173 17
+ 28167 28187
+ 28167 1
= 28188 28189
= 28187 1
+ 28162 5
+ 28147 28192
+ 28172 17
+ 28168 28194
+ 28168 1
= 28195 28196
= 28194 1
+ 28150 5
+ 28149 28199
+ 28171 17
+ 28170 28201
+ 28170 1
= 28202 28203
= 28201 1
+ 5 2049
+ 17 28206
+ 117 25
+ 17 118
= 28208 28209
spec 12246 5 12247
spec 28210 2049 28211
+ 2049 5
+ 17 28213
+ 11065 17
+ 117 28215
= 28216 118
spec 11068 5 11069
refl 28214
law 28219
subst 28217 28213 28206 28218 28220
+ 28171 1
+ 117 11066
= 28222 28223
spec 12260 2049 12261
spec 28224 5 28225
subst 28205 28214 28207 28221 28226
subst 28205 28207 28151 28212 28227
refl 28200
law 28229
subst 28204 28199 28151 28228 28230
+ 28172 1
+ 28170 28222
= 28232 28233
* 132 2597
* 17 28235
+ 28236 5
+ 28237 1
+ 28236 8
= 28238 28239
all 28240
spec 23 28149 2459
spec 28241 28150 28242
spec 28234 5 28243
subst 28198 28200 28152 28231 28244
refl 28193
law 28246
subst 28197 28192 28152 28245 28247
+ 28173 1
+ 28168 28232
= 28249 28250
* 17 11726
+ 28252 5
+ 28253 1
+ 28252 8
= 28254 28255
all 28256
spec 23 28147 2459
spec 28257 28162 28258
spec 28251 5 28259
subst 28191 28193 28153 28248 28260
refl 28186
law 28262
subst 28190 28185 28153 28261 28263
+ 28174 1
+ 28167 28249
= 28265 28266
* 17 1174
+ 28268 5
+ 28269 1
+ 28268 8
= 28270 28271
all 28272
spec 23 28146 2459
spec 28273 28163 28274
spec 28267 5 28275
subst 28184 28186 28154 28264 28276
refl 28179
law 28278
subst 28183 28178 28154 28277 28279
+ 28175 1
+ 11300 28265
= 28281 28282
+ 28213 1
+ 2049 8
= 28284 28285
all 28286
spec 23 64 2459
spec 28287 28164 28288
spec 28283 5 28289
subst 28177 28179 28155 28280 28290
= 28159 42
= 28158 1
+ 28147 17
+ 64 28294
+ 51 117
* 28295 28296
+ 28168 117
+ 11300 28298
* 28299 27703
= 28300 1
+ 64 28146
+ 28302 28163
+ 11300 28167
+ 28304 1
+ 11300 28189
= 28305 28306
spec 28287 28146 28288
spec 28307 28163 28308
* 64 28296
* 28294 28296
+ 28310 28311
* 11300 27703
* 28298 27703
+ 28313 28314
= 28315 1
+ 28302 28311
+ 28304 28314
= 28318 28305
= 28314 1
+ 28147 28149
+ 28321 28150
+ 28168 28170
+ 28323 1
+ 28168 28203
= 28324 28325
spec 28257 28149 28258
spec 28326 28150 28327
* 28147 28296
* 17 28296
+ 28329 28330
* 28168 27703
* 117 27703
+ 28332 28333
= 28334 1
+ 28321 28330
+ 28323 28333
= 28337 28324
= 28333 1
+ 27561 2049
* 117 51
+ 28341 11065
= 28342 11067
spec 53 17 2459
refl 28340
law 28345
subst 28343 27561 17 28344 28346
* 117 238
+ 28341 391
= 28348 28349
spec 11802 51 11803
spec 28350 117 28351
subst 28339 28340 28150 28347 28352
refl 28336
law 28354
subst 28338 28330 28150 28353 28355
+ 1 28333
= 28334 28357
= 28332 1
* 28147 51
* 28147 117
+ 28360 28361
* 28168 51
* 28168 132
+ 28363 28364
= 28365 1
+ 28147 28361
+ 28168 28364
= 28368 28196
= 28364 1
* 2049 117
* 1 28371
* 11065 132
* 5 28373
= 28374 59
* 11065 1
* 117 2063
= 28376 28377
spec 11105 117 11106
spec 28378 117 28379
refl 28372
law 28381
subst 28375 28371 28148 28380 28382
* 28168 1
* 5 28376
= 28384 28385
spec 85 2049 4847
spec 28386 117 28387
subst 28370 28372 28149 28383 28388
refl 28367
law 28390
subst 28369 28361 28149 28389 28391
+ 1 28364
= 28365 28393
spec 53 28147 2459
refl 28362
law 28396
subst 28394 28360 28147 28395 28397
subst 28366 28367 28321 28392 28398
* 28168 238
+ 28363 28384
= 28400 28401
* 28252 8
* 28252 5
* 28252 1
+ 28404 28405
= 28403 28406
all 28407
spec 74 28147 2459
spec 28408 51 28409
spec 28402 117 28410
subst 28359 28362 28321 28399 28411
refl 28331
law 28413
subst 28358 28329 28321 28412 28414
subst 28335 28336 28322 28356 28415
* 28298 1
+ 28384 391
= 28417 28418
* 28253 1
+ 28405 59
= 28420 28421
all 28422
spec 80 28147 2459
spec 28423 17 28424
spec 28419 28296 28425
subst 28320 28331 28322 28416 28426
subst 28320 28322 28163 28328 28427
refl 28317
law 28429
subst 28319 28311 28163 28428 28430
+ 1 28314
= 28315 28432
= 28313 1
* 64 51
* 64 117
+ 28435 28436
* 11300 51
* 11300 132
+ 28438 28439
= 28440 1
+ 64 28436
+ 11300 28439
= 28443 28182
* 11300 1
* 5 70
= 28445 28446
spec 85 5 4847
spec 28447 117 28448
refl 28442
law 28450
subst 28444 28436 28146 28449 28451
+ 1 28439
= 28440 28453
spec 53 64 2459
refl 28437
law 28456
subst 28454 28435 64 28455 28457
subst 28441 28442 28302 28452 28458
* 11300 238
+ 28438 28445
= 28460 28461
* 2049 8
* 2049 5
+ 28464 11302
= 28463 28465
all 28466
spec 74 64 2459
spec 28467 51 28468
spec 28462 117 28469
subst 28434 28437 28302 28459 28470
refl 28312
law 28472
subst 28433 28310 28302 28471 28473
subst 28316 28317 28303 28431 28474
* 28299 1
+ 28445 28417
= 28476 28477
* 28213 1
+ 11302 59
= 28479 28480
all 28481
spec 80 64 2459
spec 28482 28294 28483
spec 28478 28296 28484
subst 28301 28312 28303 28475 28485
subst 28301 28303 28165 28309 28486
* 28295 254
* 28299 707
= 28489 28476
= 707 1
+ 117 51
spec 5169 51 5170
= 1 27725
= 27725 1
+ 117 0
s 28496
= 27730 198
add0 117
law 28499
refl 28497
law 28501
subst 28498 28496 117 28500 28502
addS 117 0
law 28504
subst 28495 28497 254 28503 28505
refl 28492
law 28507
subst 28494 28492 254 28506 28508
subst 28491 28492 28296 28493 28509
refl 28488
law 28511
subst 28490 254 28296 28510 28512
* 1 707
= 28158 28514
= 28157 1
+ 64 28147
+ 28517 17
+ 11300 28168
+ 28519 1
+ 11300 28196
= 28520 28521
spec 28287 28147 28288
spec 28522 17 28523
= 28157 12384
= 28156 1
* 1 28206
* 5 25
+ 11300 59
= 28528 28529
spec 73 5 27612
spec 28530 2049 28531
= 28156 59
= 28142 1
= 28142 42
refl 594
law 28536
subst 28535 500 2049 11136 28537
subst 28534 28213 28206 28218 28538
refl 597
law 28540
subst 28533 594 28206 28539 28541
subst 28526 28527 28517 28532 28542
refl 598
law 28544
subst 28525 597 28517 28543 28545
subst 28516 28518 28295 28524 28546
refl 599
law 28548
subst 28515 598 28295 28547 28549
subst 28293 28488 28297 28513 28550
subst 28293 28297 28165 28487 28551
refl 600
law 28553
subst 28292 599 28165 28552 28554
subst 28161 28166 28155 28291 28555
subst 28160 600 28155 28556 28554
+ 28149 28206
+ 28147 28558
+ 28146 28559
+ 64 28560
+ 17 28561
+ 17 11065
+ 28170 28563
+ 28168 28564
+ 28167 28565
+ 11300 28566
+ 117 28567
= 28568 1
+ 17 28560
+ 64 28570
+ 117 28566
+ 11300 28572
= 28573 28182
= 28572 1
+ 17 28559
+ 28146 28576
+ 117 28565
+ 28167 28578
= 28579 28189
= 28578 1
+ 17 28558
+ 28147 28582
+ 117 28564
+ 28168 28584
= 28585 28196
= 28584 1
+ 28149 28207
+ 117 28563
+ 28170 28589
= 28590 28203
refl 28588
law 28592
subst 28591 28207 28151 28212 28593
+ 117 28203
+ 28170 118
= 28595 28596
spec 12246 28149 12247
spec 28597 28206 28598
subst 28587 28588 28152 28594 28599
refl 28583
law 28601
subst 28586 28582 28152 28600 28602
+ 117 28196
+ 28168 118
= 28604 28605
spec 12246 28147 12247
spec 28606 28558 28607
subst 28581 28583 28153 28603 28608
refl 28577
law 28610
subst 28580 28576 28153 28609 28611
+ 117 28189
+ 28167 118
= 28613 28614
spec 12246 28146 12247
spec 28615 28559 28616
subst 28575 28577 28154 28612 28617
refl 28571
law 28619
subst 28574 28570 28154 28618 28620
+ 117 28182
+ 11300 118
= 28622 28623
spec 12246 64 12247
spec 28624 28560 28625
subst 28569 28571 28155 28621 28626
= 28144 118
= 28143 1
+ 1 1454
+ 51 28630
* 28631 28206
+ 5 21975
+ 51 28633
* 28634 28563
= 28635 1
+ 28146 28321
+ 64 28637
+ 28206 28638
+ 28167 28323
+ 11300 28640
+ 28563 28641
= 28642 1
+ 28149 2049
+ 28147 28644
+ 28146 28645
+ 64 28646
+ 5 28647
+ 28170 11065
+ 28168 28649
+ 28167 28650
+ 11300 28651
+ 17 28652
= 28653 1
+ 5 28646
+ 64 28655
+ 17 28651
+ 11300 28657
= 28658 28182
= 28657 1
+ 5 28645
+ 28146 28661
+ 17 28650
+ 28167 28663
= 28664 28189
= 28663 1
+ 5 28644
+ 28147 28667
+ 17 28649
+ 28168 28669
= 28670 28196
+ 17 28203
+ 28170 25
= 28672 28673
spec 27799 28149 27800
spec 28674 2049 28675
refl 28668
law 28677
subst 28671 28667 28558 28676 28678
+ 17 28196
+ 28168 25
= 28680 28681
spec 27799 28147 27800
spec 28682 28644 28683
subst 28666 28668 28559 28679 28684
refl 28662
law 28686
subst 28665 28661 28559 28685 28687
+ 17 28189
+ 28167 25
= 28689 28690
spec 27799 28146 27800
spec 28691 28645 28692
subst 28660 28662 28560 28688 28693
refl 28656
law 28695
subst 28659 28655 28560 28694 28696
+ 17 28182
+ 11300 25
= 28698 28699
spec 27799 64 27800
spec 28700 28646 28701
subst 28654 28656 28561 28697 28702
+ 2049 28638
+ 5 28704
+ 11065 28641
+ 17 28706
= 28707 25
= 28706 1
+ 2049 28637
+ 64 28710
+ 11065 28640
+ 11300 28712
= 28713 28182
= 28712 1
+ 2049 28321
+ 28146 28716
+ 11065 28323
+ 28167 28718
= 28719 28189
= 28718 1
+ 2049 28149
+ 28147 28722
+ 11065 28170
+ 28168 28724
= 28725 28196
spec 11068 28149 11069
refl 28723
law 28728
subst 28726 28722 28644 28727 28729
+ 11065 28196
+ 28168 11066
= 28731 28732
+ 11726 8
+ 11726 1
+ 5 28735
= 28734 28736
all 28737
spec 34 2049 2459
spec 28738 28147 28739
spec 28733 28149 28740
subst 28721 28723 28645 28730 28741
refl 28717
law 28743
subst 28720 28716 28645 28742 28744
+ 11065 28189
+ 28167 11066
= 28746 28747
spec 28738 28146 28739
spec 28748 28321 28749
subst 28715 28717 28646 28745 28750
refl 28711
law 28752
subst 28714 28710 28646 28751 28753
+ 11065 28182
+ 11300 11066
= 28755 28756
spec 28738 64 28739
spec 28757 28637 28758
subst 28709 28711 28647 28754 28759
refl 28705
law 28761
subst 28708 28704 28647 28760 28762
+ 28563 1
+ 17 11066
= 28764 28765
spec 27472 2049 27473
spec 28766 28638 28767
subst 28643 28705 28648 28763 28768
subst 28643 28648 28561 28703 28769
* 51 28206
* 28630 28206
+ 28771 28772
* 51 28563
* 28633 28563
+ 28774 28775
= 28776 1
+ 28206 28772
+ 28563 28775
= 28779 28764
= 28775 1
+ 28146 28149
+ 28517 28782
+ 28167 28170
+ 28519 28784
= 28785 1
+ 28147 28782
+ 64 28787
+ 28168 28784
+ 11300 28789
= 28790 28182
+ 28168 28189
+ 28167 28196
= 28792 28793
+ 28252 1
+ 5 28795
= 28255 28796
all 28797
spec 34 28147 2459
spec 28798 28146 28799
spec 28794 28149 28800
refl 28788
law 28802
subst 28791 28787 28637 28801 28803
spec 28522 28782 28523
subst 28786 28788 28638 28804 28805
* 1454 28206
+ 28527 28807
* 5 28563
* 21975 28563
+ 28809 28810
= 28811 1
+ 28517 28807
+ 28519 28810
= 28814 28520
= 28810 1
* 1454 5
* 1454 2049
+ 28817 28818
* 21975 17
* 21975 11065
+ 28820 28821
= 28822 1
+ 28146 28818
+ 28167 28821
= 28825 28189
= 28821 1
* 117 2049
* 1 28828
* 132 11065
* 5 28830
= 28831 59
= 28830 1
* 500 117
* 11017 132
= 28835 4985
refl 28834
law 28837
subst 28836 500 2049 11136 28838
= 1 28835
* 11017 1
* 132 391
= 28841 28842
spec 8518 17 8519
spec 28843 117 28844
subst 28840 28834 28828 28845 28838
subst 28833 28834 28371 28839 28846
subst 28833 28371 28148 28380 28847
refl 28829
law 28849
subst 28832 28828 28148 28848 28850
* 21975 1
* 5 2063
= 28852 28853
spec 85 117 4847
spec 28854 2049 28855
subst 28827 28829 28149 28851 28856
refl 28824
law 28858
subst 28826 28818 28149 28857 28859
+ 1 28821
= 28822 28861
= 28820 1
* 1 153
* 5 151
= 28865 59
spec 4986 5 4987
refl 28864
law 28868
subst 28866 153 1531 28867 28869
spec 28854 5 28855
subst 28863 28864 28146 28870 28871
refl 28819
law 28873
subst 28862 28817 28146 28872 28874
subst 28823 28824 28782 28860 28875
* 21975 25
+ 28820 28852
= 28877 28878
* 11058 8
+ 11294 11075
= 28880 28881
all 28882
spec 74 1454 2459
spec 28883 5 28884
spec 28879 2049 28885
subst 28816 28819 28782 28876 28886
refl 28813
law 28888
subst 28815 28807 28782 28887 28889
+ 1 28810
= 28811 28891
refl 28808
law 28893
subst 28892 28527 28517 28532 28894
subst 28812 28813 28783 28890 28895
* 28633 1
+ 59 28852
= 28897 28898
spec 79 1454 27638
spec 28899 28206 28900
subst 28781 28808 28783 28896 28901
subst 28781 28783 28638 28806 28902
refl 28778
law 28904
subst 28780 28772 28638 28903 28905
+ 1 28775
= 28776 28907
= 28774 1
* 51 2049
+ 239 28910
* 51 11065
+ 20335 28912
= 28913 1
+ 5 28910
+ 17 28912
= 28916 25
spec 56 2049 2459
refl 28915
law 28919
subst 28917 28910 2049 28918 28920
+ 1 28912
= 28913 28922
spec 56 5 2459
refl 28911
law 28925
subst 28923 239 5 28924 28926
subst 28914 28915 28206 28921 28927
* 51 25
+ 20335 55
= 28929 28930
* 51 8
+ 239 55
= 28932 28933
all 28934
spec 74 51 2459
spec 28935 5 28936
spec 28931 2049 28937
subst 28909 28911 28206 28928 28938
refl 28773
law 28940
subst 28908 28771 28206 28939 28941
subst 28777 28778 28639 28906 28942
* 28634 1
+ 55 28897
= 28944 28945
spec 10283 28630 10284
spec 28946 28206 28947
subst 28636 28773 28639 28943 28948
subst 28636 28639 28561 28770 28949
* 28631 594
* 28634 28142
= 28952 28944
refl 28951
law 28954
subst 28953 594 28206 28539 28955
* 1 28142
= 28143 28957
= 799 1
+ 28630 51
+ 28633 51
= 28961 1
+ 51 1454
+ 1 28963
+ 5 238
+ 51 8
= 28965 28966
spec 34 1 2459
spec 33 51 28968
spec 28967 1454 28969
+ 1454 51
+ 1 28971
+ 21975 51
+ 5 28973
= 28974 8
+ 21975 1
+ 1 21975
= 28976 28977
spec 15 1454 2459
spec 28978 51 28979
refl 28972
law 28981
subst 28975 28971 28963 28980 28982
+ 28633 1
+ 5 28976
= 28984 28985
spec 22 1454 27508
spec 28986 51 28987
subst 28962 28972 28964 28983 28988
subst 28962 28964 28631 28970 28989
s 28630
= 1 28961
+ 28630 0
s 28993
+ 28633 0
s 28995
= 28996 198
add0 28630
law 28998
refl 28994
law 29000
subst 28997 28993 28630 28999 29001
addS 28630 0
law 29003
subst 28962 28994 28991 29002 29004
refl 28960
law 29006
subst 28992 28960 28991 29005 29007
= 799 198
= 714 1
* 28296 1
* 27703 5
= 29012 1
+ 55 391
+ 239 2068
= 29015 1
+ 1 391
+ 5 2068
= 29018 8
refl 29017
law 29020
subst 29019 391 1454 4988 29021
+ 1 2068
= 29015 29023
refl 29014
law 29025
subst 29024 55 1 28077 29026
subst 29016 29017 28630 29022 29027
* 27703 1
+ 55 2063
= 29029 29030
spec 10283 117 10284
spec 29031 1 29032
subst 29013 29014 28630 29028 29033
= 714 64
refl 440
law 29036
subst 29035 254 28296 28510 29037
subst 29010 29011 28630 29034 29038
refl 593
law 29040
subst 29009 440 28630 29039 29041
subst 28959 28991 28960 29008 29042
subst 28959 28960 28631 28990 29043
refl 595
law 29045
subst 28958 593 28631 29044 29046
subst 28629 28951 28632 28956 29047
subst 28629 28632 28561 28950 29048
refl 596
law 29050
subst 28628 595 28561 29049 29051
subst 28145 28562 28155 28627 29052
subst 28145 28155 600 28557 29053
gen 29054
gen 29055
gen 29056
gen 29057
mp 605 28141 29058
intro 29059
imp 574 26954
all 29061
imp 29062 89
all 29063
imp 29064 89
imp 209 29065
all 29066
spec 29066 1 2459
spec 97 1 2459
mp 97 29068 29069
intro 29070
imp 439 26954
all 29072
imp 29073 89
all 29074
imp 29075 89
imp 530 29076
imp 29066 29077
all 29078
= 7 0
imp 29080 89
all 29081
imp 29082 89
imp 29083 583
all 29084
imp 29085 89
all 29086
imp 29087 89
imp 102 29088
ind 29066
* 6 117
s 29091
* 29092 1
* 455 0
s 29094
= 29093 29095
imp 29096 89
all 29097
imp 29098 89
imp 29083 29099
all 29100
spec 29086 0 2459
spec 186 1 2459
imp 102 191
imp 1099 29104
= 255 17
imp 29106 89
all 29107
imp 29108 89
imp 113 20441
imp 29109 29110
all 29111
spec 130 198 2459
spec 29112 0 29113
spec 29105 1 29114
mp 29083 29115 2459
mp 102 29116 5446
mp 185 29103 29117
intro 29118
dne 29119
intro 29120
gen 29121
mp 29101 29102 29122
intro 29123
intro 29124
mp 29089 29090 29125
spec 26175 5 26176
mp 107 29127 26178
mp 530 29128 2459
mp 209 2459 29129
= 7 707
imp 29131 89
all 29132
imp 29133 89
* 25683 17
s 29135
= 26964 29136
imp 29137 89
all 29138
imp 29139 89
imp 29134 29140
all 29141
imp 29142 89
all 29143
imp 29144 89
* 535 5
= 29146 27169
imp 29147 89
all 29148
imp 29149 89
imp 29150 89
all 29151
= 118 117
imp 29153 89
all 29154
imp 29155 89
* 661 5
= 29157 27180
imp 29158 89
all 29159
imp 29160 89
imp 29161 89
all 29162
imp 29163 89
imp 26947 29164
imp 27108 29165
imp 25681 29166
imp 2565 29167
imp 25282 25727
imp 382 29169
all 29170
* 818 5
s 27205
= 29172 29173
imp 29174 89
all 29175
imp 29176 89
imp 29177 89
all 29178
imp 29179 89
imp 530 29180
imp 25808 29181
imp 29171 29182
imp 2273 29183
all 29184
= 59 295
imp 29186 89
all 29187
imp 29188 89
imp 515 29189
imp 382 29190
all 29191
* 850 5
* 18763 1
s 29194
= 29193 29195
imp 29196 89
all 29197
imp 29198 89
imp 29199 89
all 29200
imp 29201 89
imp 530 29202
imp 526 29203
imp 29192 29204
imp 3046 29205
all 29206
all 29207
spec 551 117 2459
spec 29208 17 29209
spec 29185 17 29210
spec 29168 5 29211
mp 511 29212 2459
mp 522 29213 2459
spec 97 17 2459
mp 29156 29214 29215
mp 871 29216 2459
= 7 709
imp 29218 89
all 29219
imp 29220 89
* 27290 17
s 29222
= 27320 29223
imp 29224 89
all 29225
imp 29226 89
imp 29221 29227
all 29228
imp 29229 89
all 29230
imp 29231 89
= 7 938
imp 29233 89
all 29234
imp 29235 89
* 25928 1
* 25959 17
s 29238
= 29237 29239
imp 29240 89
all 29241
imp 29242 89
imp 29236 29243
all 29244
imp 29245 89
all 29246
imp 29247 89
* 132 29223
+ 29249 17
* 27290 29250
s 29251
= 27320 29252
imp 29253 89
all 29254
imp 29255 89
imp 29221 29256
all 29257
* 17 27169
+ 29259 1
spec 29246 29260 2459
* 850 1
= 29262 5
imp 29263 89
all 29264
imp 29265 89
s 27393
* 27013 29267
* 117 29267
+ 29269 5
* 25683 29270
s 29271
= 1 29252
* 27290 1
s 29274
* 132 29275
+ 29276 1
* 27290 29277
s 29278
* 27292 29275
= 29279 29280
* 25959 1
s 29282
* 5 29283
+ 29284 1
* 25959 29285
s 29286
* 25959 5
s 29288
* 29289 29283
= 29287 29290
all 29291
spec 562 25683 2459
spec 29292 117 29293
spec 29281 5 29294
refl 29272
law 29296
subst 29273 29272 29268 29295 29297
* 27292 29223
= 27320 29299
imp 29300 89
all 29301
imp 29302 89
* 25959 283
s 29304
= 29262 29305
imp 29306 89
all 29307
imp 29308 89
* 29305 5
= 29262 29310
imp 29311 89
all 29312
imp 29313 89
imp 29309 29314
= 27249 17
imp 29316 89
all 29317
imp 29318 89
= 27249 69
imp 29320 89
all 29321
imp 29322 89
imp 29319 29323
all 29324
* 198 260
s 29326
spec 402 29327 2459
spec 29325 27013 29328
spec 29315 29267 29329
= 7 283
imp 29331 89
all 29332
imp 29333 89
= 29237 29305
imp 29335 89
all 29336
imp 29337 89
imp 27319 29338
spec 29339 1 2459
spec 214 132 26905
spec 405 1 2459
spec 404 132 29342
mp 29221 29343 2459
mp 25137 29341 29344
mp 13384 29345 2459
mp 29334 29340 29346
mp 27324 29330 29347
mp 29303 2459 29348
intro 29349
* 25959 117
s 29351
* 29305 29352
= 29237 29353
imp 29354 89
all 29355
imp 29356 89
subst 15757 1 132 2459 15765
* 938 295
s 29359
* 29360 1
= 29361 5
imp 29362 89
all 29363
imp 29364 89
* 29267 27013
= 1 29299
* 27292 1
* 1 27292
= 29368 29369
spec 66 27013 2459
spec 29370 29267 29371
refl 29268
law 29373
subst 29367 29268 29366 29372 29374
* 25015 1
= 29376 29223
imp 29377 89
all 29378
imp 29379 89
= 29361 29352
imp 29381 89
all 29382
imp 29383 89
* 29352 5
= 29361 29385
imp 29386 89
all 29387
imp 29388 89
imp 29384 29389
* 940 293
s 29391
* 29392 1
= 29393 17
imp 29394 89
all 29395
imp 29396 89
= 29393 69
imp 29398 89
all 29399
imp 29400 89
imp 29397 29401
all 29402
spec 402 24986 2459
spec 29403 29267 29404
spec 29390 27013 29405
* 24986 17
= 29407 29267
spec 29378 17 2459
mp 29408 29409 2459
intro 29410
mp 29380 29406 29411
subst 29365 29366 29268 29375 29412
subst 29357 132 1 29358 29413
mp 29303 2459 29414
intro 29415
mp 13384 29350 29416
intro 29417
dne 29418
subst 29266 29268 29272 29298 29419
intro 29420
gen 29421
mp 29258 29261 29422
intro 29423
mp 29248 2459 29424
intro 29425
gen 29426
mp 29149 2459 29427
intro 29428
dne 29429
mp 29232 2459 29430
intro 29431
gen 29432
mp 29152 29217 29433
intro 29434
dne 29435
mp 29145 2459 29436
intro 29437
gen 29438
mp 29064 29130 29439
intro 29440
dne 29441
intro 29442
intro 29443
gen 29444
mp 29079 29126 29445
mp 29067 29071 29446
intro 29447
intro 29448
gen 29449
gen 29450
mp 592 29060 29451
intro 29452
s 153
* 17 29454
+ 29455 5
* 117 29456
s 29457
= 29458 1
* 17 17
* 5 29460
* 1 29461
+ 11082 11300
+ 29462 29463
+ 51 29464
s 500
* 29466 29454
= 1 29467
= 29467 1
+ 51 11300
+ 51 11082
* 29470 29471
+ 51 2049
+ 51 1531
* 29473 29474
= 29475 1
+ 29462 11300
+ 29471 29477
* 5 28148
+ 29479 2049
+ 29474 29480
= 29481 1
+ 11082 29477
+ 51 29483
+ 1531 29480
+ 51 29485
= 29486 238
+ 29479 1
+ 1531 29488
+ 1531 1
+ 29479 29490
= 29489 29491
+ 2047 8
+ 2047 1
+ 5 29494
= 29493 29495
all 29496
spec 34 11082 2459
spec 29497 29462 29498
spec 29492 11300 29499
refl 29484
law 29501
subst 29487 29483 29464 29500 29502
+ 29474 1
+ 51 29490
= 29504 29505
+ 2274 1
= 29507 28966
all 29508
spec 23 51 2459
spec 29509 11082 29510
spec 29506 29477 29511
subst 29482 29484 29465 29503 29512
* 51 29471
* 11300 29471
+ 29514 29515
* 51 29474
* 2049 29474
+ 29517 29518
= 29519 1
+ 29471 29515
+ 29474 29518
= 29522 29504
= 29518 1
+ 11300 29462
+ 2049 1
+ 1 2049
= 29526 29527
spec 15 11300 2459
spec 29528 29462 29529
* 11300 11082
+ 28438 29531
* 2049 51
* 2049 1531
+ 29533 29534
= 29535 1
+ 11300 29531
+ 2049 29534
= 29538 29526
= 29534 1
* 1 29460
* 5 29541
* 5 2438
* 17 29543
= 29544 1
* 64 29460
spec 28447 29460 28448
* 59 29460
* 69 2438
* 1 2438
= 29549 29550
= 70 11082
spec 66 5 2459
spec 29552 1 29553
refl 29548
law 29555
subst 29551 59 64 29554 29556
= 1 29549
spec 11246 1 11247
spec 84 29460 29559
subst 29558 29548 29542 29560 29556
subst 29545 29548 29546 29557 29561
subst 29545 29546 29462 29547 29562
* 17 11082
* 5 29564
* 117 1531
* 17 29566
= 29567 70
= 29566 1
* 11082 17
spec 11086 17 11087
* 70 17
* 153 117
= 29573 1454
refl 29572
law 29575
subst 29574 70 11082 11094 29576
= 1 29573
spec 11101 17 11107
subst 29578 29572 29564 29579 29576
subst 29569 29572 29570 29577 29580
subst 29569 29570 29541 29571 29581
refl 29565
law 29583
subst 29568 29564 29541 29582 29584
spec 11304 11082 11305
subst 29540 29565 29542 29585 29586
subst 29540 29542 29462 29563 29587
refl 29537
law 29589
subst 29539 29531 29462 29588 29590
+ 1 29534
= 29535 29592
spec 53 11300 2459
refl 29532
law 29595
subst 29593 28438 11300 29594 29596
subst 29536 29537 29525 29591 29597
* 2049 238
+ 29533 11302
= 29599 29600
* 11065 8
* 11065 5
+ 29603 28376
= 29602 29604
all 29605
spec 74 11300 2459
spec 29606 51 29607
spec 29601 11082 29608
subst 29524 29532 29525 29598 29609
subst 29524 29525 29477 29530 29610
refl 29521
law 29612
subst 29523 29515 29477 29611 29613
+ 1 29518
= 29519 29615
= 29517 1
* 51 11082
+ 22004 29618
* 51 1531
+ 22004 29620
= 29621 1
+ 51 29618
+ 51 29620
= 29624 238
spec 56 11082 2459
refl 29623
law 29627
subst 29625 29618 11082 29626 29628
+ 1 29620
= 29621 29630
refl 29619
law 29632
subst 29631 22004 51 22086 29633
subst 29622 29623 29471 29629 29634
* 51 238
+ 22004 55
= 29636 29637
spec 28935 51 28936
spec 29638 11082 29639
subst 29617 29619 29471 29635 29640
refl 29516
law 29642
subst 29616 29514 29471 29641 29643
subst 29520 29521 29478 29614 29644
* 29473 1
+ 55 11302
= 29646 29647
spec 10283 11300 10284
spec 29648 29471 29649
subst 29476 29516 29478 29645 29650
subst 29476 29478 29465 29513 29651
* 29470 553
* 29473 29454
= 29654 29646
= 29454 1
+ 11082 51
+ 1 1531
= 29490 29658
spec 15 11082 2459
spec 29659 51 29660
s 11082
+ 1531 51
= 1 29663
= 29663 1
+ 11082 0
s 29666
+ 1531 0
s 29668
= 29669 198
add0 11082
law 29671
refl 29667
law 29673
subst 29670 29666 11082 29672 29674
addS 11082 0
law 29676
subst 29665 29667 29662 29675 29677
refl 29657
law 29679
subst 29664 29657 29662 29678 29680
= 29454 198
refl 553
law 29683
subst 29682 70 11082 11094 29684
subst 29656 29662 29657 29681 29685
subst 29656 29657 29471 29661 29686
refl 29653
law 29688
subst 29655 553 29471 29687 29689
* 1 29454
= 29467 29691
= 29466 1
+ 11300 51
spec 29528 51 29529
s 11300
+ 2049 51
= 1 29697
= 29697 1
+ 11300 0
s 29700
+ 2049 0
s 29702
= 29703 198
add0 11300
law 29705
refl 29701
law 29707
subst 29704 29700 11300 29706 29708
addS 11300 0
law 29710
subst 29699 29701 29696 29709 29711
refl 29694
law 29713
subst 29698 29694 29696 29712 29714
= 29466 198
refl 558
law 29717
subst 29716 69 11300 11310 29718
subst 29693 29696 29694 29715 29719
subst 29693 29694 29470 29695 29720
refl 559
law 29722
subst 29692 558 29470 29721 29723
subst 29469 29653 29472 29690 29724
subst 29469 29472 29465 29652 29725
subst 29468 559 29465 29726 29723
+ 29464 51
+ 1531 2049
+ 29479 29729
+ 29730 51
= 29731 1
+ 51 29463
+ 29462 29733
+ 29479 238
+ 51 29488
= 29735 29736
* 17 28169
+ 29738 8
+ 29738 1
+ 5 29740
= 29739 29741
all 29742
spec 34 29462 2459
spec 29743 51 29744
spec 29737 29463 29745
+ 29463 51
+ 29462 29747
+ 29729 51
+ 29479 29749
= 29750 29488
= 29749 1
+ 11082 29470
+ 1531 238
= 29754 29505
spec 29497 51 29498
spec 29755 11300 29756
+ 11082 29694
+ 1531 29697
= 29759 29490
refl 29758
law 29761
subst 29760 29694 29470 29695 29762
+ 29729 1
+ 1531 29526
= 29764 29765
+ 2047 5
+ 29767 1
= 29768 29493
all 29769
spec 23 11082 2459
spec 29770 11300 29771
spec 29766 51 29772
subst 29752 29758 29753 29763 29773
subst 29752 29753 29733 29757 29774
refl 29748
law 29776
subst 29751 29747 29733 29775 29777
+ 29730 1
+ 29479 29764
= 29779 29780
+ 29738 5
+ 29782 1
= 29783 29739
all 29784
spec 23 29462 2459
spec 29785 29463 29786
spec 29781 51 29787
subst 29732 29748 29734 29778 29788
subst 29732 29734 29465 29746 29789
s 29464
= 1 29731
+ 29464 0
s 29793
+ 29730 0
s 29795
= 29796 198
add0 29464
law 29798
refl 29794
law 29800
subst 29797 29793 29464 29799 29801
addS 29464 0
law 29803
subst 29732 29794 29791 29802 29804
refl 29728
law 29806
subst 29792 29728 29791 29805 29807
= 29458 198
= 29457 1
* 1 11300
+ 29811 5
+ 1 29812
* 17 29813
* 5 2049
+ 29815 17
+ 5 29816
* 117 29817
= 29818 1
* 17 29812
+ 70 29820
* 117 29816
+ 153 29822
= 29823 1
+ 11082 29820
+ 1531 29822
= 29826 29490
= 29822 1
* 17 29811
+ 29829 69
* 117 29815
+ 29831 500
= 29832 1
+ 29462 69
+ 29479 500
= 29835 29488
refl 29834
law 29837
subst 29836 69 11300 11310 29838
+ 1 500
= 29832 29840
= 29831 1
* 17 11300
* 1 29843
* 5 28828
= 29845 59
= 28828 1
* 11300 17
spec 11304 17 11305
* 69 17
= 28834 1454
refl 29850
law 29852
subst 29851 69 11300 11310 29853
= 1 28834
spec 11317 17 11318
subst 29855 29850 29843 29856 29853
subst 29847 29850 29848 29854 29857
subst 29847 29848 29461 29849 29858
refl 29844
law 29860
subst 29846 29843 29461 29859 29861
* 11082 11300
spec 11086 11300 11087
* 70 11300
* 153 2049
= 29866 28147
refl 29865
law 29868
subst 29867 70 11082 11094 29869
= 1 29866
spec 11101 11300 11107
subst 29871 29865 29829 29872 29869
subst 29842 29865 29863 29870 29873
subst 29842 29863 29844 29864 29874
subst 29842 29844 29462 29862 29875
refl 29830
law 29877
subst 29841 29829 29462 29876 29878
subst 29833 29834 29477 29839 29879
+ 29815 1
* 117 29881
+ 29831 391
= 29882 29883
spec 11802 29811 11803
spec 29884 5 29885
subst 29828 29830 29477 29880 29886
refl 29825
law 29888
subst 29827 29820 29477 29887 29889
+ 1 29822
= 29823 29891
refl 29821
law 29893
subst 29892 70 11082 11094 29894
subst 29824 29825 29483 29890 29895
spec 11802 1 11803
spec 27574 29812 29897
subst 29819 29821 29483 29896 29898
subst 29819 29483 29464 29500 29899
= 29457 391
= 29456 1
+ 29812 1
+ 29816 5
= 29904 1
+ 29811 13
+ 29815 8
+ 5 29881
= 29907 29908
* 17 11065
+ 29910 8
+ 29910 1
+ 5 29912
= 29911 29913
all 29914
spec 34 29811 2459
spec 29915 1 29916
spec 29909 5 29917
+ 29811 8
+ 29815 18
= 29920 29881
refl 29919
law 29922
subst 29921 8 13 5052 29923
+ 29816 1
+ 29815 25
= 29925 29926
+ 29910 5
+ 29928 1
= 29929 29911
all 29930
spec 23 29811 2459
spec 29931 5 29932
spec 29927 1 29933
subst 29905 29919 29906 29924 29934
subst 29905 29906 29813 29918 29935
= 29456 13
= 29455 1
* 5 29471
* 17 29474
= 29940 1
+ 5 29811
spec 5050 29811 5051
* 5 11082
+ 27558 29944
* 17 1531
+ 27561 29946
= 29947 1
+ 5 29944
+ 17 29946
= 29950 25
= 29946 1
* 64 17
spec 28447 17 28448
* 59 17
* 69 117
= 29956 1454
refl 29955
law 29958
subst 29957 59 64 29554 29959
= 1 29956
spec 84 17 29559
subst 29961 29955 29944 29962 29959
subst 29952 29955 29953 29960 29963
subst 29952 29953 29811 29954 29964
refl 29949
law 29966
subst 29951 29944 29811 29965 29967
+ 1 29946
= 29947 29969
refl 29945
law 29971
subst 29970 27558 5 27584 29972
subst 29948 29949 29942 29968 29973
spec 27591 11082 27592
subst 29941 29945 29942 29974 29975
subst 29941 29942 29812 29943 29976
= 29455 70
refl 554
law 29979
subst 29978 553 29471 29687 29980
subst 29938 29939 29812 29977 29981
refl 555
law 29983
subst 29937 554 29812 29982 29984
subst 29902 29903 29813 29936 29985
refl 556
law 29987
subst 29901 555 29813 29986 29988
subst 29810 29814 29464 29900 29989
refl 557
law 29991
subst 29809 556 29464 29990 29992
subst 29459 29791 29728 29808 29993
subst 29459 29728 29465 29790 29994
subst 29459 29465 559 29727 29995
gen 29996
gen 29997
gen 29998
mp 563 29453 29999
intro 30000
* 262 5
* 24986 1
s 30003
= 30002 30004
imp 30005 89
all 30006
imp 30007 89
imp 30008 89
all 30009
imp 30010 89
= 58 283
imp 30012 89
all 30013
spec 25680 198 2459
spec 373 1 2459
mp 373 30015 30016
imp 769 191
imp 25561 30018
spec 29112 17 29113
spec 30019 117 30020
+ 198 5
= 30022 17
spec 572 5 2459
+ 6 17
= 30025 1
+ 51 13
+ 173 5
= 1 30028
= 30028 1
+ 3047 5
= 30031 1
+ 51 18
= 30033 238
refl 28966
law 30035
subst 30034 8 13 5052 30036
+ 3047 1
+ 51 25
= 30038 30039
spec 29509 5 29510
spec 30040 1 30041
subst 30032 28966 30027 30037 30042
= 30028 13
refl 7
law 30045
subst 30044 6 2274 10676 30046
subst 30030 29507 30027 30043 30047
subst 30029 7 30027 30048 30046
+ 238 5
spec 29509 1 29510
spec 29508 5 30051
= 30025 42
= 6 1
spec 15 1 2459
spec 14 51 30055
= 1 10655
= 10655 1
s 20738
= 10661 198
refl 30059
law 30061
subst 30060 20738 1 20752 30062
addS 1 0
law 30064
subst 30058 30059 198 30063 30065
refl 22112
law 30067
subst 30057 22112 198 30066 30068
subst 30054 22112 238 30056 30069
refl 30022
law 30071
subst 30053 198 238 30070 30072
subst 30026 30050 30027 30052 30073
subst 30026 30027 7 30049 30074
subst 30026 7 17 2459 30075
mp 30023 30024 30076
intro 30077
mp 574 30021 30078
mp 20710 30079 2459
mp 26947 30017 30080
* 18874 5
s 29376
= 30082 30083
imp 30084 89
all 30085
imp 30086 89
imp 30087 89
all 30088
imp 30089 89
* 262 1
* 261 261
* 261 30092
s 30093
= 30091 30094
imp 30095 89
all 30096
= 238 261
imp 30098 89
all 30099
imp 30100 89
spec 498 531 2459
= 238 714
imp 30103 89
all 30104
imp 30105 89
imp 382 30106
imp 27116 30107
spec 389 173 2459
spec 30108 283 30109
mp 27112 30110 27147
mp 2273 30111 2459
mp 30101 30102 30112
* 18950 5
s 29361
= 30114 30115
imp 30116 89
all 30117
imp 30118 89
imp 30119 89
all 30120
imp 30121 89
* 707 17
* 707 18873
* 30123 30124
+ 30125 5
* 18874 30126
= 30127 30083
imp 30128 89
all 30129
imp 30130 89
* 254 261
* 10129 30132
+ 30133 1
spec 30120 30134 2459
* 262 30134
* 24986 30133
s 30137
= 30136 30138
spec 30129 30133 2459
= 30127 1
* 262 30133
+ 30142 30091
* 18874 30125
+ 30144 30082
= 30145 1
+ 30142 30094
* 18873 18873
* 18873 30148
s 30149
+ 30144 30150
= 30151 1
* 660 30133
s 30153
+ 30142 30154
* 23476 30125
s 30156
+ 30144 30157
= 30158 1
+ 262 660
* 30160 30133
s 30161
+ 18874 23476
* 30163 30125
s 30164
* 1 30125
s 30166
= 30165 30167
= 1 25015
= 25015 1
+ 254 173
* 30171 260
s 30172
+ 707 254
* 30174 267
s 30175
= 30176 1
+ 261 660
s 30178
= 1 30163
+ 18874 1
+ 18873 1
s 30182
= 30181 30183
spec 11 261 2459
spec 30184 660 30185
refl 30160
law 30187
subst 30180 30160 30179 30186 30188
= 30176 198
* 30174 1
+ 717 440
= 30191 30192
+ 709 5
* 30194 1
+ 26386 59
= 30195 30196
all 30197
spec 80 254 2459
spec 30198 173 30199
spec 30193 260 30200
refl 30173
law 30202
subst 30190 30172 30178 30201 30203
subst 30177 30179 30160 30189 30204
s 11500
= 25015 30206
+ 254 17
s 30208
= 1 30174
addS 254 17
law 30211
refl 30171
law 30213
subst 30210 30171 30209 30212 30214
= 709 198
+ 707 117
= 1 30217
refl 30208
law 30219
subst 30218 30208 132 2459 30220
refl 707
law 30222
subst 30216 132 30208 30221 30223
subst 27724 30209 30171 30215 30224
refl 24986
law 30226
subst 30207 707 30171 30225 30227
subst 30170 30173 30160 30205 30228
subst 30169 24986 30160 30229 30227
refl 30162
law 30231
subst 30168 30160 24986 30230 30232
+ 30142 30153
s 30234
+ 30144 30156
s 30236
= 30237 198
= 1 30164
* 30163 1
* 18874 1
* 23476 1
+ 30241 30242
= 30240 30243
+ 18950 5
* 30245 1
* 18950 1
+ 30247 59
= 30246 30248
all 30249
spec 80 262 2459
spec 30250 660 30251
spec 30244 30133 30252
refl 30161
law 30254
subst 30239 30161 30234 30253 30255
refl 30235
law 30257
subst 30238 30234 30161 30256 30258
addS 30142 30153
law 30260
subst 30159 30235 30162 30259 30261
subst 30159 30162 30138 30233 30262
+ 30144 198
= 30151 30264
= 1 30156
= 30156 1
* 173 10129
* 260 30132
* 30268 30269
* 267 30124
* 1 30271
= 30272 30149
* 254 30123
= 1 30274
= 30274 1
* 173 5
* 254 30277
* 254 17
* 707 30279
= 30280 717
refl 30278
law 30282
subst 30281 30277 260 2459 30283
+ 29815 1531
+ 11300 30285
+ 5 30286
= 1 30280
= 30280 1
+ 5 11300
* 28296 30290
* 27703 28150
= 30292 1
+ 30290 30285
+ 28150 1
+ 17 29526
= 30295 30296
spec 27472 11300 27473
spec 30297 30285 30298
* 51 30290
* 117 30290
+ 30300 30301
* 51 28150
* 132 28150
+ 30303 30304
= 30305 1
+ 30290 30301
+ 28150 30304
= 30308 30295
= 30304 1
+ 1531 29815
+ 1 2047
= 29494 30312
spec 15 1531 2459
spec 30313 29815 30314
* 117 11300
+ 153 30316
* 132 2049
+ 151 30318
= 30319 1
+ 1531 30316
+ 2047 30318
= 30322 29494
= 30318 1
* 5 500
* 17 11017
= 30326 70
refl 30325
law 30328
subst 30327 500 2049 11136 30329
* 1531 17
* 2047 1
* 17 2063
= 30332 30333
spec 11246 117 11247
spec 30334 17 30335
* 153 17
* 151 117
= 30338 1454
refl 30337
law 30340
subst 30339 153 1531 28867 30341
= 1 30338
* 151 1
* 132 70
= 30344 30345
spec 8518 5 8519
spec 30346 17 30347
subst 30343 30337 30316 30348 30341
subst 30324 30337 30331 30342 30349
subst 30324 30331 30325 30336 30350
subst 30324 30325 29815 30330 30351
refl 30321
law 30353
subst 30323 30316 29815 30352 30354
+ 1 30318
= 30319 30356
refl 30317
law 30358
subst 30357 153 1531 28867 30359
subst 30320 30321 30311 30355 30360
* 132 25
+ 151 2063
= 30362 30363
* 283 8
+ 1933 1690
= 30365 30366
all 30367
spec 74 117 2459
spec 30368 5 30369
spec 30364 11300 30370
subst 30310 30317 30311 30361 30371
subst 30310 30311 30285 30315 30372
refl 30307
law 30374
subst 30309 30301 30285 30373 30375
+ 1 30304
= 30305 30377
= 30303 1
* 51 11300
+ 239 30380
+ 20335 28910
= 30382 1
+ 5 30380
+ 17 28910
= 30385 25
spec 56 11300 2459
refl 30384
law 30388
subst 30386 30380 11300 30387 30389
+ 1 28910
= 30382 30391
refl 30381
law 30393
subst 30392 239 5 28924 30394
subst 30383 30384 30290 30390 30395
spec 28931 11300 28937
subst 30379 30381 30290 30396 30397
refl 30302
law 30399
subst 30378 30300 30290 30398 30400
subst 30306 30307 30294 30376 30401
spec 29031 30290 29032
subst 30293 30302 30294 30402 30403
subst 30293 30294 30287 30299 30404
* 28296 30277
* 27703 30279
= 30407 29029
= 30279 1
* 3047 5
* 28296 17
= 30411 1
+ 239 69
+ 20335 500
= 30414 1
+ 5 69
+ 17 500
= 30417 25
refl 30416
law 30419
subst 30418 69 11300 11310 30420
= 30414 29840
refl 30413
law 30423
subst 30422 239 5 28924 30424
subst 30415 30416 30290 30421 30425
= 29011 29014
spec 10283 17 10284
spec 30427 5 30428
subst 30412 30413 30290 30426 30429
= 30279 11082
= 254 1
spec 12586 51 12587
= 1 28492
= 28492 1
= 28497 198
add0 17
law 30437
refl 10663
law 30439
subst 30436 10662 17 30438 30440
addS 17 0
law 30442
subst 30435 10663 173 30441 30443
refl 10657
law 30445
subst 30434 10657 173 30444 30446
subst 30432 10657 3047 30433 30447
refl 30277
law 30449
subst 30431 173 3047 30448 30450
subst 30409 30410 30290 30430 30451
refl 30406
law 30453
subst 30408 30277 30290 30452 30454
* 1 30279
= 30280 30456
subst 30457 254 28296 28510 30283
subst 30289 30406 30291 30455 30458
subst 30289 30291 30287 30405 30459
subst 30288 30278 30287 30460 30283
+ 5 1531
* 3047 30462
+ 17 2047
* 28296 30464
= 30465 1
+ 11300 29815
+ 30462 30467
+ 2049 29910
+ 30464 30469
= 30470 1
+ 1531 30467
+ 5 30472
+ 2047 30469
+ 17 30474
= 30475 25
= 30474 1
+ 11300 30311
+ 2047 29910
+ 2049 30479
= 30480 29526
refl 30478
law 30482
subst 30481 30311 30285 30315 30483
+ 2047 29526
+ 2049 29494
= 30485 30486
+ 1174 8
+ 5 11285
= 30488 30489
all 30490
spec 34 1531 2459
spec 30491 11300 30492
spec 30487 29815 30493
subst 30477 30478 30286 30484 30494
refl 30473
law 30496
subst 30476 30472 30286 30495 30497
+ 30464 1
+ 17 29494
= 30499 30500
spec 27472 1531 27473
spec 30501 30467 30502
subst 30471 30473 30287 30498 30503
* 51 30462
* 17 30462
+ 30505 30506
* 51 30464
* 117 30464
+ 30508 30509
= 30510 1
+ 30462 30506
+ 30464 30509
= 30513 30499
= 30509 1
+ 69 29946
* 117 2047
+ 500 30517
= 30518 1
+ 11300 29946
+ 2049 30517
= 30521 29526
= 30517 1
* 11300 117
spec 11304 117 11305
* 500 132
= 30526 4985
refl 29956
law 30528
subst 30527 69 11300 11310 30529
= 1 30526
spec 11317 117 11318
subst 30531 29956 29946 30532 30529
subst 30523 29956 30524 30530 30533
subst 30523 30524 29815 30525 30534
refl 30520
law 30536
subst 30522 29946 29815 30535 30537
+ 1 30517
= 30518 30539
refl 30516
law 30541
subst 30540 69 11300 11310 30542
subst 30519 30520 30467 30538 30543
* 117 25
+ 500 391
= 30545 30546
spec 11802 5 11803
spec 30547 1531 30548
subst 30515 30516 30467 30544 30549
refl 30512
law 30551
subst 30514 30506 30467 30550 30552
+ 1 30509
= 30510 30554
= 30508 1
+ 239 29620
* 51 2047
+ 20335 30558
= 30559 1
+ 5 29620
+ 17 30558
= 30562 25
spec 56 1531 2459
refl 30561
law 30565
subst 30563 29620 1531 30564 30566
+ 1 30558
= 30559 30568
refl 30557
law 30570
subst 30569 239 5 28924 30571
subst 30560 30561 30462 30567 30572
spec 28931 1531 28937
subst 30556 30557 30462 30573 30574
refl 30507
law 30576
subst 30555 30505 30462 30575 30577
subst 30511 30512 30468 30553 30578
spec 30427 30462 30428
subst 30466 30507 30468 30579 30580
subst 30466 30468 30287 30504 30581
* 3047 10129
* 28296 30123
= 30584 29011
= 30123 1
* 28296 5
* 27703 17
= 30588 1
+ 239 153
+ 20335 151
= 30591 1
+ 5 153
+ 17 151
= 30594 25
refl 30593
law 30596
subst 30595 153 1531 28867 30597
+ 1 151
= 30591 30599
refl 30590
law 30601
subst 30600 239 5 28924 30602
subst 30592 30593 30462 30598 30603
spec 29031 5 29032
subst 30589 30590 30462 30604 30605
= 30123 11082
refl 10129
law 30608
subst 30607 254 28296 28510 30609
subst 30586 30587 30462 30606 30610
refl 30583
law 30612
subst 30585 10129 30462 30611 30613
* 1 30123
= 30274 30615
refl 30268
law 30617
subst 30616 173 3047 30448 30618
subst 30276 30583 30463 30614 30619
subst 30276 30463 30287 30582 30620
subst 30276 30287 30278 30461 30621
subst 30276 30278 261 30284 30622
subst 30275 30268 261 30623 30618
* 18873 1
= 30625 30149
= 1 30271
= 30271 1
* 260 254
* 30629 261
* 267 707
* 30631 18873
* 1 18873
= 30632 30633
spec 11501 254 11502
refl 30630
law 30636
subst 30634 30629 261 30635 30637
= 1 30632
* 30631 1
* 267 717
= 30640 30641
spec 11524 254 11525
spec 30642 261 30643
subst 30639 30630 30269 30644 30637
subst 30628 30630 30092 30638 30645
refl 30269
law 30647
subst 30627 30269 30092 30646 30648
refl 30093
law 30650
subst 30626 30092 30269 30649 30651
subst 30273 261 30268 30624 30652
* 30123 1
* 23476 30654
* 30274 5392
= 30655 30656
* 24970 59
* 714 11451
= 30658 30659
all 30660
* 20256 59
* 1427 70
= 30662 30663
all 30664
all 30665
spec 506 173 2459
spec 30666 260 30667
spec 30661 10129 30668
spec 30657 30132 30669
subst 30267 30270 30093 30653 30670
refl 30153
law 30672
subst 30266 30153 30093 30671 30673
refl 30147
law 30675
subst 30265 30093 30153 30674 30676
subst 30152 30155 30138 30263 30677
+ 30144 1
= 30145 30679
refl 30143
law 30681
subst 30680 30091 30094 2459 30682
subst 30146 30147 30138 30678 30683
+ 30125 1
* 18874 30685
+ 30144 30241
= 30686 30687
* 18950 8
+ 30114 30247
= 30689 30690
all 30691
spec 74 262 2459
spec 30692 30133 30693
spec 30688 1 30694
subst 30141 30143 30138 30684 30695
mp 30139 30140 30696
intro 30697
mp 30131 30135 30698
intro 30699
mp 30122 2459 30700
intro 30701
gen 30702
mp 30097 30113 30703
intro 30704
dne 30705
mp 30090 2459 30706
intro 30707
gen 30708
mp 30014 30081 30709
intro 30710
dne 30711
mp 30011 2459 30712
intro 30713
gen 30714
mp 529 2459 30715
intro 30716
dne 30717
intro 30718
intro 30719
intro 30720
intro 30721
gen 30722
gen 30723
gen 30724
gen 30725
mp 552 30001 30726
intro 30727
* 11017 69
= 30729 1
* 117 83
* 117 69
* 132 30732
= 30733 1
* 117 28446
* 151 153
= 1 30736
spec 30346 70 30347
refl 502
law 30739
subst 30737 502 30735 30738 30740
= 30733 2063
= 30732 1
* 17 153
= 1 30744
= 30744 1
= 30744 70
refl 28446
law 30748
subst 30747 70 11082 11094 30749
subst 30746 29944 29811 29965 30750
subst 30745 28446 29811 30751 30749
* 17 64
= 30316 1
* 1 69
= 30325 59
refl 30755
law 30757
subst 30756 69 11300 11310 30758
* 11082 5
spec 11086 5 11087
* 70 5
= 30337 11082
refl 30762
law 30764
subst 30763 70 11082 11094 30765
= 1 30337
spec 11101 5 11107
subst 30767 30762 30753 30768 30765
subst 30754 30762 30760 30766 30769
subst 30754 30760 30755 30761 30770
subst 30754 30755 29811 30759 30771
= 30732 391
refl 83
law 30774
subst 30773 59 64 29554 30775
subst 30743 30753 29811 30772 30776
subst 30743 29811 28446 30752 30777
refl 30731
law 30779
subst 30742 83 28446 30778 30780
subst 30734 30735 502 30741 30781
spec 28843 59 28844
subst 30730 30731 502 30782 30783
gen 30784
gen 30785
gen 30786
gen 30787
mp 507 30728 30788
intro 30789
spec 489 1 2459
mp 382 30791 2459
* 173 1
* 17 29460
s 30794
= 30793 30795
imp 30796 89
all 30797
imp 30798 89
s 59
* 6 30800
= 30801 493
spec 30797 30800 2459
s 64
* 198 30804
* 1 1
* 1 30806
s 30807
= 30805 30808
subst 15289 5 198 2459 15752
* 6 5
s 30811
* 21687 30812
= 30813 1
+ 30806 30807
+ 30806 30815
+ 30806 30816
+ 1 30817
+ 1 30818
+ 1 30819
+ 51 30820
+ 51 30821
* 198 198
* 198 30823
s 30824
* 6 6
* 6 30826
s 30827
= 1 30828
= 30828 1
+ 30821 51
+ 491 492
+ 491 30832
+ 491 30833
+ 5 30834
+ 5 30835
+ 5 30836
+ 51 30837
+ 30838 51
= 30839 1
+ 30820 51
+ 51 30841
+ 30837 51
+ 51 30843
= 30844 238
= 30843 1
+ 51 30819
+ 1 30847
spec 28967 30819 28969
+ 30819 51
+ 1 30850
+ 30836 51
+ 5 30852
= 30853 8
= 30852 1
+ 51 30818
+ 1 30856
spec 28967 30818 28969
+ 30818 51
+ 1 30859
+ 30835 51
+ 5 30861
= 30862 8
= 30861 1
+ 51 30817
+ 1 30865
spec 28967 30817 28969
+ 30817 51
+ 1 30868
+ 30834 51
+ 5 30870
= 30871 8
= 30870 1
+ 51 30816
+ 30806 30874
+ 491 238
+ 491 1
+ 51 30877
= 30876 30878
+ 29460 8
+ 29460 1
+ 5 30881
= 30880 30882
all 30883
spec 34 30806 2459
spec 30884 51 30885
spec 30879 30816 30886
+ 30816 51
+ 30806 30888
+ 30833 51
+ 491 30890
= 30891 30877
= 30890 1
+ 51 30815
+ 30806 30894
spec 30879 30815 30886
+ 30815 51
+ 30806 30897
+ 30832 51
+ 491 30899
= 30900 30877
= 30899 1
+ 51 30807
+ 30806 30903
spec 30879 30807 30886
+ 30807 51
+ 30806 30906
+ 492 51
+ 491 30908
= 30909 30877
+ 492 1
+ 1 492
= 30911 30912
spec 15 30807 2459
spec 30913 51 30914
refl 30907
law 30916
subst 30910 30906 30903 30915 30917
+ 30832 1
+ 491 30911
= 30919 30920
+ 29460 5
+ 30922 1
= 30923 30880
all 30924
spec 23 30806 2459
spec 30925 30807 30926
spec 30921 51 30927
subst 30902 30907 30904 30918 30928
subst 30902 30904 30894 30905 30929
refl 30898
law 30931
subst 30901 30897 30894 30930 30932
+ 30833 1
+ 491 30919
= 30934 30935
spec 30925 30815 30926
spec 30936 51 30937
subst 30893 30898 30895 30933 30938
subst 30893 30895 30874 30896 30939
refl 30889
law 30941
subst 30892 30888 30874 30940 30942
+ 30834 1
+ 491 30934
= 30944 30945
spec 30925 30816 30926
spec 30946 51 30947
subst 30873 30889 30875 30943 30948
subst 30873 30875 30865 30887 30949
refl 30869
law 30951
subst 30872 30868 30865 30950 30952
+ 30835 1
+ 5 30944
= 30954 30955
spec 22 30817 27508
spec 30956 51 30957
subst 30864 30869 30866 30953 30958
subst 30864 30866 30856 30867 30959
refl 30860
law 30961
subst 30863 30859 30856 30960 30962
+ 30836 1
+ 5 30954
= 30964 30965
spec 22 30818 27508
spec 30966 51 30967
subst 30855 30860 30857 30963 30968
subst 30855 30857 30847 30858 30969
refl 30851
law 30971
subst 30854 30850 30847 30970 30972
+ 30837 1
+ 5 30964
= 30974 30975
spec 22 30819 27508
spec 30976 51 30977
subst 30846 30851 30848 30973 30978
subst 30846 30848 30821 30849 30979
refl 30842
law 30981
subst 30845 30841 30821 30980 30982
+ 30838 1
+ 51 30974
= 30984 30985
spec 29509 30820 29510
spec 30986 51 30987
subst 30840 30842 30822 30983 30988
s 30821
= 1 30839
+ 30821 0
s 30992
+ 30838 0
s 30994
= 30995 198
add0 30821
law 30997
refl 30993
law 30999
subst 30996 30992 30821 30998 31000
addS 30821 0
law 31002
subst 30840 30993 30990 31001 31003
refl 30831
law 31005
subst 30991 30831 30990 31004 31006
= 30828 198
= 30827 1
+ 1 30806
+ 1 31010
+ 51 31011
* 238 31012
+ 5 491
+ 5 31014
+ 51 31015
* 2274 31016
= 31017 1
+ 1 30816
+ 31012 31019
+ 5 30833
+ 31016 31021
= 31022 1
+ 31011 31019
+ 51 31024
+ 31015 31021
+ 51 31026
= 31027 238
= 31026 1
+ 31010 31019
+ 1 31030
+ 31014 31021
+ 5 31032
= 31033 8
= 31032 1
+ 30806 31019
+ 1 31036
+ 491 31021
+ 5 31038
= 31039 8
+ 491 8
+ 5 30877
= 31041 31042
spec 30884 1 30885
spec 31043 30816 31044
refl 31037
law 31046
subst 31040 31036 30818 31045 31047
+ 31014 1
= 31049 31042
spec 22 30806 27508
spec 31050 31019 31051
subst 31035 31037 30819 31048 31052
refl 31031
law 31054
subst 31034 31030 30819 31053 31055
+ 31015 1
+ 5 31049
= 31057 31058
spec 22 31010 27508
spec 31059 31019 31060
subst 31029 31031 30820 31056 31061
refl 31025
law 31063
subst 31028 31024 30820 31062 31064
+ 31016 1
+ 51 31057
= 31066 31067
spec 29509 31011 29510
spec 31068 31019 31069
subst 31023 31025 30821 31065 31070
* 51 31012
* 1 31012
+ 31072 31073
* 51 31016
* 5 31016
+ 31075 31076
= 31077 1
+ 31012 31073
+ 31016 31076
= 31080 31066
= 31076 1
* 1 31011
+ 52 31083
* 5 31015
+ 27558 31085
= 31086 1
+ 1 31083
+ 5 31085
= 31089 8
= 31085 1
* 1 31010
+ 30806 31092
* 5 31014
+ 491 31094
= 31095 30877
* 5 8
+ 491 59
= 31097 31098
spec 73 1 27612
spec 31099 30806 31100
refl 31093
law 31102
subst 31096 31092 30815 31101 31103
spec 31099 31010 31100
subst 31091 31093 30816 31104 31105
refl 31088
law 31107
subst 31090 31083 30816 31106 31108
+ 1 31085
= 31086 31110
refl 31084
law 31112
subst 31111 52 1 27620 31113
subst 31087 31088 31019 31109 31114
spec 27627 31011 27628
subst 31082 31084 31019 31115 31116
refl 31079
law 31118
subst 31081 31073 31019 31117 31119
+ 1 31076
= 31077 31121
= 31075 1
* 51 31011
+ 22004 31124
* 51 31015
+ 22004 31126
= 31127 1
+ 51 31124
+ 51 31126
= 31130 238
= 31126 1
* 51 31010
+ 55 31133
* 51 31014
+ 239 31135
= 31136 1
+ 1 31133
+ 5 31135
= 31139 8
= 31135 1
* 51 30806
+ 55 31142
* 51 491
+ 239 31144
= 31145 1
+ 1 31142
+ 5 31144
= 31148 8
spec 56 30806 2459
refl 31147
law 31151
subst 31149 31142 30806 31150 31152
+ 1 31144
= 31145 31154
refl 31143
law 31156
subst 31155 55 1 28077 31157
subst 31146 31147 31010 31153 31158
spec 28935 1 28936
spec 28934 30806 31160
subst 31141 31143 31010 31159 31161
refl 31138
law 31163
subst 31140 31133 31010 31162 31164
+ 1 31135
= 31136 31166
refl 31134
law 31168
subst 31167 55 1 28077 31169
subst 31137 31138 31011 31165 31170
spec 28934 31010 31160
subst 31132 31134 31011 31171 31172
refl 31129
law 31174
subst 31131 31124 31011 31173 31175
+ 1 31126
= 31127 31177
refl 31125
law 31179
subst 31178 22004 51 22086 31180
subst 31128 31129 31012 31176 31181
spec 29638 31011 29639
subst 31123 31125 31012 31182 31183
refl 31074
law 31185
subst 31122 31072 31012 31184 31186
subst 31078 31079 31020 31120 31187
spec 10283 1 10284
spec 10282 31012 31189
subst 31018 31074 31020 31188 31190
subst 31018 31020 30821 31071 31191
* 238 30823
* 2274 30826
= 31194 10280
= 30826 1
* 238 238
* 2274 2274
= 31198 1
+ 238 31010
spec 29508 31010 30051
* 1 238
+ 29636 31202
* 51 2274
* 5 2274
+ 31204 31205
= 31206 1
+ 238 31202
+ 2274 31205
= 31209 29507
= 31205 1
+ 52 30806
+ 27558 491
+ 1 491
= 31213 31214
refl 31212
law 31216
subst 31215 52 1 27620 31217
spec 27627 1 27628
subst 31211 31212 31010 31218 31219
refl 31208
law 31221
subst 31210 31202 31010 31220 31222
+ 1 31205
= 31206 31224
= 31204 1
+ 22004 239
= 31227 1
+ 51 55
+ 51 239
= 31230 238
refl 31229
law 31232
subst 31231 55 1 28077 31233
+ 1 239
= 31227 31235
refl 29637
law 31237
subst 31236 22004 51 22086 31238
subst 31228 31229 238 31234 31239
spec 29638 1 29639
subst 31226 29637 238 31240 31241
refl 31203
law 31243
subst 31225 29636 238 31242 31244
subst 31207 31208 31200 31223 31245
spec 10282 238 31189
subst 31199 31203 31200 31246 31247
subst 31199 31200 31012 31201 31248
* 238 198
* 2274 6
= 31251 10280
refl 31250
law 31253
subst 31252 198 238 30070 31254
* 1 6
= 30826 31256
refl 30823
law 31258
subst 31257 198 238 30070 31259
subst 31196 31250 31197 31255 31260
subst 31196 31197 31012 31249 31261
refl 31193
law 31263
subst 31195 30823 31012 31262 31264
* 1 30826
= 30827 31266
refl 30824
law 31268
subst 31267 198 238 30070 31269
subst 31009 31193 31013 31265 31270
subst 31009 31013 30821 31192 31271
refl 30825
law 31273
subst 31008 30824 30821 31272 31274
subst 30830 30990 30831 31007 31275
subst 30830 30831 30822 30989 31276
subst 30829 30825 30822 31277 31274
+ 51 238
+ 51 31010
* 31279 31280
+ 51 2274
+ 51 31014
* 31282 31283
= 31284 1
+ 1 31019
+ 51 31286
+ 31280 31287
+ 5 31021
+ 51 31289
+ 31283 31290
= 31291 1
+ 31010 31287
+ 51 31293
+ 31014 31290
+ 51 31295
= 31296 238
= 31295 1
+ 30806 31287
+ 1 31299
+ 491 31290
+ 5 31301
= 31302 8
= 31301 1
+ 30806 31286
+ 51 31305
+ 491 31289
+ 51 31307
= 31308 238
= 31307 1
spec 31043 31019 31044
subst 31310 31037 30819 31048 31311
refl 31306
law 31313
subst 31309 31305 30819 31312 31314
spec 30879 31286 30886
subst 31304 31306 30847 31315 31316
refl 31300
law 31318
subst 31303 31299 30847 31317 31319
spec 31050 31287 31051
subst 31298 31300 30848 31320 31321
subst 31298 30848 30821 30849 31322
refl 31294
law 31324
subst 31297 31293 30821 31323 31325
+ 31283 1
+ 51 31049
= 31327 31328
spec 29509 31010 29510
spec 31329 31287 31330
subst 31292 31294 30822 31326 31331
* 51 31280
* 238 31280
+ 31333 31334
* 51 31283
* 2274 31283
+ 31336 31337
= 31338 1
+ 31280 31334
+ 31283 31337
= 31341 31327
= 31337 1
+ 1 30815
+ 31280 31344
+ 5 30832
+ 31283 31346
= 31347 1
+ 31010 31344
+ 51 31349
+ 31014 31346
+ 51 31351
= 31352 238
= 31351 1
+ 30806 31344
+ 1 31355
+ 491 31346
+ 5 31357
= 31358 8
spec 31043 30815 31044
refl 31356
law 31361
subst 31359 31355 31019 31360 31362
spec 31050 31344 31051
subst 31354 31356 31286 31363 31364
refl 31350
law 31366
subst 31353 31349 31286 31365 31367
spec 31329 31344 31330
subst 31348 31350 31287 31368 31369
* 1 31280
+ 31333 31371
* 5 31283
+ 31336 31373
= 31374 1
+ 31280 31371
+ 31283 31373
= 31377 31327
= 31373 1
+ 52 31092
+ 27558 31094
= 31381 1
+ 1 31092
+ 5 31094
= 31384 8
refl 31383
law 31386
subst 31385 31092 30815 31101 31387
+ 1 31094
= 31381 31389
refl 31380
law 31391
subst 31390 52 1 27620 31392
subst 31382 31383 31344 31388 31393
spec 27627 31010 27628
subst 31379 31380 31344 31394 31395
refl 31376
law 31397
subst 31378 31371 31344 31396 31398
+ 1 31373
= 31374 31400
= 31336 1
+ 22004 31133
+ 22004 31135
= 31404 1
+ 51 31133
+ 51 31135
= 31407 238
refl 31406
law 31409
subst 31408 31133 31010 31162 31410
= 31404 31166
refl 31403
law 31413
subst 31412 22004 51 22086 31414
subst 31405 31406 31280 31411 31415
spec 29638 31010 29639
subst 31402 31403 31280 31416 31417
refl 31372
law 31419
subst 31401 31333 31280 31418 31420
subst 31375 31376 31345 31399 31421
spec 10282 31280 31189
subst 31343 31372 31345 31422 31423
subst 31343 31345 31287 31370 31424
refl 31340
law 31426
subst 31342 31334 31287 31425 31427
+ 1 31337
= 31338 31429
refl 31335
law 31431
subst 31430 31333 31280 31418 31432
subst 31339 31340 31288 31428 31433
* 31282 1
+ 55 10280
= 31435 31436
spec 10283 238 10284
spec 31437 31280 31438
subst 31285 31335 31288 31434 31439
subst 31285 31288 30822 31332 31440
* 198 1
s 31442
* 31279 31443
* 31282 30812
= 31445 31435
= 30812 1
+ 31010 51
+ 31014 51
= 31449 1
+ 51 30806
+ 1 31451
spec 28967 30806 28969
+ 30806 51
+ 1 31454
+ 491 51
+ 5 31456
= 31457 8
= 30877 31214
spec 15 30806 2459
spec 31459 51 31460
refl 31455
law 31462
subst 31458 31454 31451 31461 31463
spec 31050 51 31051
subst 31450 31455 31452 31464 31465
subst 31450 31452 31280 31453 31466
s 31010
= 1 31449
+ 31010 0
s 31470
+ 31014 0
s 31472
= 31473 198
add0 31010
law 31475
refl 31471
law 31477
subst 31474 31470 31010 31476 31478
addS 31010 0
law 31480
subst 31450 31471 31468 31479 31481
refl 31448
law 31483
subst 31469 31448 31468 31482 31484
= 30812 198
= 30811 1
* 238 1
* 2274 5
= 31489 1
+ 55 30806
+ 239 491
= 31492 31214
refl 31491
law 31494
subst 31493 55 1 28077 31495
spec 10282 1 31189
subst 31490 31491 31010 31496 31497
= 30811 64
refl 31442
law 31500
subst 31499 198 238 30070 31501
subst 31487 31488 31010 31498 31502
refl 31443
law 31504
subst 31486 31442 31010 31503 31505
subst 31447 31468 31448 31485 31506
subst 31447 31448 31280 31467 31507
refl 31444
law 31509
subst 31446 31443 31280 31508 31510
* 1 30812
= 30813 31512
s 198
= 21687 1
+ 238 51
+ 2274 51
= 31517 1
+ 51 22112
+ 51 10655
= 31520 238
refl 31519
law 31522
subst 31521 22112 238 30056 31523
spec 29508 51 30051
subst 31518 31519 31279 31524 31525
s 238
= 1 31517
+ 238 0
s 31529
+ 2274 0
s 31531
= 31532 198
add0 238
law 31534
refl 31530
law 31536
subst 31533 31529 238 31535 31537
addS 238 0
law 31539
subst 31518 31530 31527 31538 31540
refl 31516
law 31542
subst 31528 31516 31527 31541 31543
= 21687 198
refl 31514
law 31546
subst 31545 198 238 30070 31547
subst 31515 31527 31516 31544 31548
subst 31515 31516 31279 31526 31549
* 31514 31443
refl 31551
law 31552
subst 31513 31514 31279 31550 31553
subst 30814 31444 31281 31511 31554
subst 30814 31281 30822 31441 31555
subst 30814 30822 30825 31278 31556
subst 30809 198 5 30810 31557
mp 30802 30803 31558
intro 31559
mp 30799 2459 31560
intro 31561
gen 31562
mp 201 30792 31563
intro 31564
dne 31565
intro 31566
gen 31567
mp 499 30790 31568
intro 31569
spec 203 1 2459
imp 382 10641
spec 194 0 2459
spec 31572 1 31573
mp 382 31574 2459
subst 15757 1 0 2459 15765
mp 10640 31575 31576
intro 31577
mp 197 31571 31578
intro 31579
gen 31580
mp 490 31570 31581
intro 31582
imp 468 89
all 31584
= 26196 17
imp 31586 89
all 31587
imp 31588 89
imp 31589 89
imp 282 31590
imp 31591 89
imp 31592 89
all 31593
imp 31594 89
* 198 5
spec 452 31596 2459
spec 31595 17 31597
imp 292 89
all 31599
imp 31600 89
spec 31599 1 2459
imp 26203 292
* 532 1
+ 31604 5
= 31605 260
imp 31606 89
all 31607
imp 31608 89
imp 31609 89
imp 18359 31610
imp 31611 89
imp 31612 18368
all 31613
= 461 267
imp 31615 89
all 31616
imp 31617 89
imp 31618 89
imp 459 31619
imp 31620 89
imp 31621 18378
all 31622
all 31623
spec 481 117 2459
spec 31624 17 31625
spec 31614 5 31626
spec 31603 1 31627
mp 468 31628 2459
mp 477 31602 31629
intro 31630
mp 31601 2459 31631
intro 31632
gen 31633
mp 31585 31598 31634
intro 31635
dne 31636
gen 31637
gen 31638
gen 31639
mp 488 31583 31640
intro 31641
mp 467 2459 26330
intro 31643
dne 31644
mp 459 2459 31645
mp 465 2459 2459
intro 31647
intro 31648
mp 467 2459 31649
intro 31650
dne 31651
spec 612 1 2459
= 1 26343
subst 31654 461 132 2459 26351
subst 5713 461 470 26352 31655
mp 471 31653 31656
intro 31657
mp 614 2459 31658
intro 31659
gen 31660
mp 464 31652 31661
intro 31662
dne 31663
mp 474 31646 31664
intro 31665
intro 31666
gen 31667
gen 31668
gen 31669
gen 31670
mp 482 31642 31671
intro 31672
= 441 173
imp 31674 89
all 31675
imp 31676 89
imp 31677 89
imp 439 31678
imp 31679 89
imp 31680 89
all 31681
imp 31682 89
imp 451 31683
all 31684
= 7 173
imp 31686 89
all 31687
imp 31688 89
+ 30793 5
= 31690 0
imp 31691 89
all 31692
imp 31693 89
imp 31694 89
imp 31689 31695
imp 31696 89
imp 31697 89
all 31698
imp 31699 89
ind 451
+ 58 0
= 31702 0
imp 31703 89
all 31704
imp 31705 89
imp 31706 89
imp 373 31707
imp 31708 89
spec 31698 0 2459
mp 373 2459 30016
* 198 0
+ 31712 0
= 31713 0
spec 31704 0 2459
* 6 0
+ 31716 0
= 31717 1
mul0 198
law 31719
add0 31712
law 31721
subst 31718 31712 0 31720 31722
mp 31714 31715 31723
intro 31724
mp 31706 31711 31725
intro 31726
mp 31709 31710 31727
intro 31728
mp 31700 31701 31729
+ 717 5
= 31731 254
imp 31732 89
all 31733
imp 31734 89
imp 31735 89
imp 29134 31736
imp 31737 89
imp 31738 89
all 31739
imp 31740 89
mp 445 2459 2459
intro 31742
intro 31743
mp 447 2459 31744
intro 31745
dne 31746
+ 26386 5
= 31748 707
imp 31749 89
all 31750
imp 31751 89
imp 31752 89
imp 29221 31753
imp 31754 89
imp 31755 89
all 31756
imp 31757 89
= 6 254
imp 31759 89
= 21405 707
imp 31761 89
all 31762
imp 31763 89
+ 717 173
= 31765 254
imp 31766 89
all 31767
imp 31768 89
imp 31769 89
imp 31764 31770
imp 31771 89
spec 31756 6 2459
imp 10627 89
= 21410 5
imp 31775 89
all 31776
imp 31777 89
imp 31774 31778
imp 20441 31779
spec 215 6 2459
spec 31780 254 31781
mp 25582 31782 2459
mp 31760 31783 2459
mp 31764 2459 31784
+ 440 6
= 31786 173
spec 31767 1 2459
+ 714 173
= 31789 1
s 441
s 26373
= 31792 198
refl 31791
law 31794
subst 31793 441 17 2459 31795
addS 440 5
law 31797
subst 31790 31791 173 31796 31798
mp 31787 31788 31799
intro 31800
mp 31769 31785 31801
intro 31802
mp 31772 31773 31803
intro 31804
mp 31758 2459 31805
intro 31806
+ 717 0
= 31808 254
imp 31809 89
all 31810
imp 31811 89
imp 31812 89
imp 27116 31813
imp 31814 89
spec 31756 0 2459
spec 373 117 2459
mp 27116 2459 31817
* 254 198
+ 31819 0
= 31820 173
spec 31810 198 2459
+ 26809 0
= 31823 1
+ 440 254
= 26654 1
+ 64 1
+ 64 173
= 31827 31828
= 1 707
= 1 173
refl 6
law 31832
subst 31831 6 254 2459 31833
refl 254
law 31835
subst 31830 254 6 31834 31836
+ 58 6
refl 31838
law 31839
subst 31829 6 254 31837 31840
subst 31826 31786 173 31799 31841
mulS 254 1
law 31843
add0 31819
law 31845
subst 31824 31819 31825 31844 31846
subst 31824 31825 173 31842 31847
mp 31821 31822 31848
intro 31849
mp 31812 31818 31850
intro 31851
mp 31815 31816 31852
intro 31853
mp 31758 2459 31854
intro 31855
mp 31760 31807 31856
intro 31857
dne 31858
mp 31758 2459 31859
intro 31860
gen 31861
mp 444 31747 31862
intro 31863
dne 31864
intro 31865
mp 447 2459 26544
intro 31867
dne 31868
mp 439 31866 31869
mp 31741 2459 31870
intro 31871
gen 31872
mp 450 2459 31873
intro 31874
dne 31875
intro 31876
gen 31877
mp 31685 31730 31878
gen 31879
mp 453 31673 31880
intro 31881
= 8 254
imp 31883 89
all 31884
imp 31885 89
imp 31886 421
imp 382 31887
all 31888
imp 31889 425
imp 31890 89
imp 31891 89
imp 382 31892
imp 31893 89
imp 31894 89
all 31895
imp 31896 89
imp 433 31897
all 31898
imp 2349 421
imp 382 31900
all 31901
imp 31902 205
imp 31903 89
imp 31904 89
imp 382 31905
imp 31906 89
imp 31907 89
all 31908
imp 31909 89
ind 433
= 59 173
imp 31912 89
all 31913
imp 31914 89
imp 2349 31915
imp 382 31916
all 31917
imp 107 89
imp 31918 31919
imp 31920 89
imp 31921 89
imp 373 31922
imp 31923 89
spec 31908 198 2459
spec 186 0 2459
imp 113 382
imp 378 31927
all 31928
spec 130 51 2459
spec 31929 1 31930
spec 31928 0 31931
mp 382 31932 2459
mp 2349 31933 2459
mp 5672 31926 31934
intro 31935
dne 31936
intro 31937
intro 31938
gen 31939
mp 31918 2459 31940
mp 107 31941 26178
intro 31942
mp 31921 31711 31943
intro 31944
mp 31924 31925 31945
intro 31946
mp 31910 31911 31947
= 8 707
imp 31949 89
all 31950
imp 31951 89
imp 31952 421
imp 382 31953
all 31954
imp 769 89
imp 31955 31956
imp 31957 89
imp 31958 89
imp 382 31959
imp 31960 89
imp 31961 89
all 31962
imp 31963 89
* 5 173
= 238 31965
imp 31966 89
all 31967
imp 31968 89
* 17 254
= 59 31970
imp 31971 89
all 31972
imp 31973 89
imp 31886 31974
imp 382 31975
all 31976
= 118 31965
imp 31978 89
all 31979
imp 31980 89
imp 31981 89
imp 31977 31982
imp 31983 89
imp 31984 89
imp 31969 31985
imp 31986 89
spec 31962 31256 2459
= 238 173
imp 31989 89
all 31990
imp 31991 89
spec 389 1 2459
spec 388 6 31993
mp 382 31994 2459
spec 373 5 2459
mp 31992 31995 31996
mp 31969 2459 31997
imp 31831 89
= 70 117
imp 32000 89
all 32001
imp 32002 89
= 70 153
imp 32004 89
all 32005
imp 32006 89
imp 32003 32007
spec 402 1 2459
spec 401 5 32009
spec 32008 173 32010
imp 515 567
imp 382 32012
spec 32013 1 2459
mp 382 32014 2459
spec 404 17 29342
spec 214 173 26905
mp 31886 32017 2459
mp 31999 32018 2459
mp 439 32016 32019
mp 417 32015 32020
mp 421 32011 32021
mp 31974 2459 32022
intro 32023
= 64 31965
spec 31972 5 2459
= 11082 31970
subst 15757 1 173 2459 15765
* 1 254
= 440 32029
spec 66 173 2459
spec 32030 5 32031
subst 32027 173 1 32028 32032
mp 32025 32026 32033
intro 32034
mp 31974 2459 32035
intro 32036
mp 31999 32024 32037
intro 32038
dne 32039
intro 32040
intro 32041
gen 32042
mp 31977 2459 32043
= 8 31965
imp 32045 89
all 32046
imp 32047 89
spec 25387 1 25388
spec 27064 31256 32049
mp 126 32050 2459
spec 412 1 2459
spec 411 6 32052
mp 31992 32053 31996
mp 32048 32051 32054
mp 31981 32044 32055
intro 32056
mp 31984 31998 32057
intro 32058
mp 31987 31988 32059
intro 32060
intro 32061
mp 126 2459 2459
intro 32063
intro 32064
mp 426 2459 32065
intro 32066
dne 32067
mp 126 32062 32068
intro 32069
mp 424 2459 2459
intro 32071
intro 32072
mp 426 2459 32073
intro 32074
dne 32075
mp 424 32070 32076
intro 32077
mp 427 2459 2459
intro 32079
intro 32080
mp 429 2459 32081
intro 32082
dne 32083
mp 427 32078 32084
intro 32085
mp 429 2459 25539
intro 32087
dne 32088
mp 382 32086 32089
intro 32090
mp 430 32091 2459
mp 31964 2459 32092
intro 32093
gen 32094
mp 432 2459 32095
intro 32096
dne 32097
intro 32098
gen 32099
mp 31899 31948 32100
gen 32101
mp 435 31882 32102
intro 32103
+ 27561 1
= 32105 69
imp 32106 89
all 32107
imp 32108 89
= 25 27561
imp 32110 89
all 32111
imp 32112 89
= 118 28341
imp 32114 89
all 32115
imp 32116 89
+ 28341 1
= 32118 5
imp 32119 89
all 32120
imp 32121 89
imp 32122 126
imp 32117 32123
spec 27065 27558 27066
spec 32124 59 32125
= 5 27558
spec 26908 27558 26909
= 1 27561
refl 27558
law 32130
subst 32129 27558 5 27584 32131
mp 32127 32128 32132
mp 32113 32126 32133
= 32118 153
imp 32135 89
all 32136
imp 32137 89
imp 382 32138
imp 29156 32139
= 152 2068
imp 32141 89
all 32142
imp 32143 89
imp 113 32144
imp 27108 32145
all 32146
= 2567 117
imp 32148 89
all 32149
imp 32150 89
= 5258 153
imp 32152 89
all 32153
imp 32154 89
imp 113 32155
imp 32151 32156
all 32157
all 32158
spec 162 5 2459
spec 32159 5 32160
spec 32147 51 32161
spec 32140 1 32162
mp 25574 32163 25576
mp 382 32164 2459
mp 32109 32134 32165
intro 32166
gen 32167
gen 32168
mp 413 32104 32169
intro 32170
+ 10657 1
= 32172 10655
imp 32173 89
all 32174
imp 32175 89
= 5094 18
imp 32177 89
all 32178
imp 32179 89
imp 32180 27062
all 32181
spec 171 5 2459
spec 32182 1 32183
spec 169 51 32184
= 174 10655
imp 32186 89
all 32187
imp 32188 89
= 32172 173
imp 32190 89
all 32191
imp 32192 89
+ 28492 1
= 32194 254
imp 32195 89
all 32196
imp 32197 89
= 32194 5
imp 32199 89
all 32200
imp 32201 89
imp 20441 32202
imp 32198 32203
+ 27725 1
= 32205 17
imp 32206 89
all 32207
imp 32208 89
= 32205 5
imp 32210 89
all 32211
imp 32212 89
imp 113 32213
imp 32209 32214
all 32215
spec 130 10655 2459
spec 32216 6 32217
spec 32204 22112 32218
= 10655 6
imp 10659 32202
spec 115 10655 2459
spec 32221 6 32222
subst 31831 6 2274 10676 31833
subst 10659 2274 6 32224 10656
mp 32220 32223 32225
mp 32193 32219 32226
= 7 10655
imp 32228 89
all 32229
imp 32230 89
= 255 173
imp 32232 89
all 32233
imp 32234 89
imp 191 20441
imp 32235 32236
spec 20450 198 20451
spec 32237 22112 32238
mp 178 32239 2459
= 198 22112
imp 30054 191
spec 115 198 2459
spec 32242 22112 32243
subst 30057 22112 238 30056 30068
subst 30054 238 22112 32245 30070
mp 32241 32244 32246
mp 32231 32240 32247
mp 32189 32227 32248
mp 32176 32185 32249
intro 32250
gen 32251
gen 32252
mp 406 32171 32253
intro 32254
= 2063 500
imp 32256 89
all 32257
imp 32258 89
* 117 64
= 32260 69
spec 32257 64 2459
* 132 11300
= 32263 1
* 391 5
* 2068 17
= 32266 11082
refl 32265
law 32268
subst 32267 391 17 2459 32269
= 1 32266
spec 8518 1 8519
spec 11104 5 32272
subst 32271 32265 32260 32273 32269
subst 32264 32265 69 32270 32274
mp 32261 32262 32275
intro 32276
mp 32259 2459 32277
intro 32278
gen 32279
mp 394 2459 32280
intro 32281
dne 32282
intro 32283
gen 32284
gen 32285
gen 32286
mp 403 32255 32287
intro 32288
+ 22004 1
= 32290 69
imp 32291 89
all 32292
imp 32293 89
= 238 22004
imp 32295 89
all 32296
imp 32297 89
= 32290 5
imp 32299 89
all 32300
imp 32301 89
imp 32302 382
imp 32298 32303
spec 31929 22004 31930
spec 32304 59 32305
= 51 22004
= 51 1
imp 32308 382
spec 115 51 2459
spec 32309 22004 32310
= 1 22004
refl 22004
law 32313
subst 32312 22004 51 22086 32314
mp 32307 32311 32315
mp 32298 32306 32316
= 32290 153
imp 32318 89
all 32319
imp 32320 89
imp 382 32321
imp 641 32322
= 27127 2068
imp 32324 89
all 32325
imp 32326 89
imp 113 32327
imp 511 32328
all 32329
spec 27142 5 27143
spec 32330 51 32331
spec 32323 1 32332
mp 378 32333 2459
mp 382 32334 2459
mp 32294 32317 32335
intro 32336
intro 32337
gen 32338
gen 32339
mp 390 32289 32340
intro 32341
imp 102 373
spec 180 0 2459
spec 32343 1 32344
mp 102 32345 5446
gen 32346
mp 374 32342 32347
intro 32348
= 51 230
imp 32350 89
all 32351
imp 32352 89
imp 32353 89
imp 228 32354
imp 32355 89
= 51 269
imp 32357 89
all 32358
imp 32359 89
imp 32360 89
imp 266 32361
imp 32362 89
+ 12645 4865
s 32364
+ 32365 1
= 32366 302
imp 32367 89
all 32368
imp 32369 89
+ 307 32364
= 51 32371
imp 32372 89
all 32373
imp 32374 89
imp 32375 89
imp 32370 32376
imp 32377 89
+ 17 1408
s 32379
+ 32380 1
= 32381 321
imp 32382 89
all 32383
imp 32384 89
+ 326 32379
= 283 32386
imp 32387 89
all 32388
imp 32389 89
imp 32390 89
imp 32385 32391
imp 32392 89
imp 32393 89
imp 32378 32394
imp 32395 89
imp 292 32396
imp 32363 32397
imp 259 32398
all 32399
all 32400
all 32401
imp 32356 344
imp 32403 89
imp 32404 89
imp 32402 32405
imp 32406 89
imp 32407 89
imp 253 32408
imp 32409 89
imp 32410 89
imp 32356 32411
imp 32412 89
imp 32413 89
all 32414
imp 32415 89
imp 32416 89
all 32417
imp 32418 89
imp 32419 89
all 32420
imp 32421 89
spec 365 51 2459
* 254 51
s 32424
= 174 32425
imp 32426 89
all 32427
imp 32428 89
* 1 32425
+ 32430 17
= 51 32431
imp 32432 89
all 32433
imp 32434 89
imp 32435 89
imp 32429 32436
imp 32437 89
+ 11179 1996
s 32439
+ 32440 1
* 300 51
s 32442
= 32441 32443
imp 32444 89
all 32445
imp 32446 89
* 1 32443
+ 32448 32439
= 51 32449
imp 32450 89
all 32451
imp 32452 89
imp 32453 89
imp 32447 32454
imp 32455 89
+ 17 1136
s 32457
+ 32458 1
= 32459 321
imp 32460 89
all 32461
imp 32462 89
+ 326 32457
= 283 32464
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
imp 32463 32469
imp 32470 89
imp 32471 89
imp 32456 32472
imp 32473 89
imp 292 32474
imp 32438 32475
imp 259 32476
all 32477
all 32478
all 32479
imp 22018 344
imp 32481 89
imp 32482 89
imp 32480 32483
imp 32484 89
imp 32485 89
imp 253 32486
imp 32487 89
imp 32488 89
imp 22018 32489
imp 32490 89
imp 32491 89
all 32492
imp 32493 89
imp 32494 89
all 32495
imp 32496 89
spec 32420 51 2459
= 0 246
imp 32499 89
all 32500
imp 32501 89
imp 32502 89
imp 244 32503
imp 32504 89
= 0 285
imp 32506 89
all 32507
imp 32508 89
imp 32509 89
imp 282 32510
imp 32511 89
+ 11214 1933
s 32513
+ 32514 1
= 32515 32443
imp 32516 89
all 32517
imp 32518 89
+ 32448 32513
= 51 32520
imp 32521 89
all 32522
imp 32523 89
imp 32524 89
imp 32519 32525
imp 32526 89
+ 17 1312
s 32528
+ 32529 1
= 32530 321
imp 32531 89
all 32532
imp 32533 89
+ 326 32528
= 0 32535
imp 32536 89
all 32537
imp 32538 89
imp 32539 89
imp 32534 32540
imp 32541 89
imp 32542 89
imp 32527 32543
imp 32544 89
imp 32512 32545
imp 32438 32546
imp 259 32547
all 32548
all 32549
all 32550
imp 32505 89
imp 22018 32552
imp 32553 89
imp 32554 89
imp 32551 32555
imp 32556 89
imp 32557 89
imp 32505 32558
imp 32559 89
imp 32560 89
imp 22018 32561
imp 32562 89
imp 32563 89
all 32564
imp 32565 89
spec 32495 0 2459
= 238 22005
imp 32568 89
all 32569
imp 32570 89
+ 22010 0
= 0 32572
imp 32573 89
all 32574
imp 32575 89
imp 32576 89
imp 32571 32577
imp 32578 89
= 7 32425
imp 32580 89
all 32581
imp 32582 89
+ 32430 5
= 0 32584
imp 32585 89
all 32586
imp 32587 89
imp 32588 89
imp 32583 32589
imp 32590 89
+ 11058 2068
s 32592
+ 32593 1
= 32594 32443
imp 32595 89
all 32596
imp 32597 89
+ 32448 32592
= 51 32599
imp 32600 89
all 32601
imp 32602 89
imp 32603 89
imp 32598 32604
imp 32605 89
+ 17 1100
s 32607
+ 32608 1
= 32609 32443
imp 32610 89
all 32611
imp 32612 89
+ 32448 32607
= 0 32614
imp 32615 89
all 32616
imp 32617 89
imp 32618 89
imp 32613 32619
imp 32620 89
imp 32621 89
imp 32606 32622
imp 32623 89
imp 32591 32624
imp 32438 32625
imp 259 32626
all 32627
all 32628
all 32629
imp 32579 89
imp 22018 32631
imp 32632 89
imp 32633 89
imp 32630 32634
imp 32635 89
imp 32636 89
imp 32579 32637
imp 32638 89
imp 32639 89
imp 22018 32640
imp 32641 89
spec 32564 51 2459
= 22066 22005
spec 32569 51 2459
mp 32644 32645 22091
intro 32646
mp 32571 2459 32647
+ 22104 0
= 0 32649
spec 32574 0 2459
= 1 32649
= 32649 1
+ 0 0
add0 0
law 32655
= 32649 20738
refl 32649
law 32658
subst 32657 22104 0 22121 32659
subst 32653 32654 0 32656 32660
subst 32652 32649 0 32661 32659
mp 32650 32651 32662
intro 32663
mp 32576 32648 32664
intro 32665
mp 32579 2459 32666
= 255 117
imp 32668 89
all 32669
imp 32670 89
spec 186 17 2459
= 2 117
imp 32673 89
all 32674
imp 32675 89
= 708 0
imp 32677 89
all 32678
imp 32679 89
imp 102 19081
imp 32680 32681
spec 19094 0 19095
spec 32682 17 32683
mp 259 32684 2459
spec 102 17 2459
mp 32676 32685 32686
mp 32671 32672 32687
intro 32688
dne 32689
intro 32690
intro 32691
intro 32692
gen 32693
gen 32694
gen 32695
mp 32630 2459 32696
mp 32579 22131 32666
intro 32698
mp 32633 32697 32699
intro 32700
mp 32636 32667 32701
intro 32702
mp 32639 22131 32703
intro 32704
mp 32642 32643 32705
intro 32706
mp 32566 32567 32707
intro 32708
mp 32497 32498 32709
intro 32710
mp 32422 32423 32711
intro 32712
gen 32713
gen 32714
mp 369 32349 32715
intro 32716
spec 20450 1 20451
spec 29111 5 32718
spec 21669 1 21670
mp 113 32720 2459
mp 192 32721 2459
mp 191 32719 32722
mp 209 32723 2459
mp 22135 22136 32724
intro 32725
dne 32726
intro 32727
intro 32728
gen 32729
gen 32730
mp 220 32717 32731
intro 32732
mp 197 31571 2459
= 708 117
imp 32735 89
all 32736
imp 32737 89
spec 32736 1 2459
+ 707 5
= 32740 1
= 1 138
refl 140
law 32743
subst 32742 140 17 2459 32744
subst 5075 17 140 32745 5077
= 32740 133
+ 51 12384
+ 117 198
+ 132 6
= 1 32750
= 32750 1
+ 117 238
+ 132 2274
= 32754 1
+ 51 118
+ 51 4936
= 32757 238
spec 5169 1 5170
refl 32756
law 32760
subst 32758 118 12384 32759 32761
+ 132 238
+ 51 133
= 32763 32764
spec 27949 51 27950
spec 32765 1 32766
subst 32755 32756 32748 32762 32767
= 32750 133
refl 32749
law 32770
subst 32769 198 238 30070 32771
subst 32752 32753 32748 32768 32772
subst 32751 32749 32748 32773 32771
+ 28296 1
+ 27703 5
= 32776 1
+ 27703 1
= 32778 32764
spec 29509 117 29510
spec 32779 1 32780
subst 32777 32756 32748 32762 32781
= 32740 13
refl 255
law 32784
subst 32783 254 28296 28510 32785
subst 32741 32775 32748 32782 32786
subst 32741 32748 32749 32774 32787
subst 32747 198 5 30810 32788
subst 32741 140 17 32746 32789
mp 29106 32739 32790
intro 32791
mp 32738 2459 32792
intro 32793
gen 32794
mp 201 32734 32795
intro 32796
dne 32797
mp 29109 2459 32798
intro 32799
= 117 118
= 1 28496
refl 10662
law 32803
subst 32802 10662 17 30438 32804
subst 32801 0 1 31576 32805
subst 17220 25 5 2459 32806
mp 37 2459 32807
intro 32808
dne 32809
mp 29109 2459 32810
intro 32811
mp 197 32800 32812
intro 32813
dne 32814
mp 29109 2459 32815
intro 32816
gen 32817
mp 112 2459 32818
intro 32819
dne 32820
intro 32821
intro 32822
gen 32823
gen 32824
mp 216 32733 32825
intro 32826
imp 191 89
= 8 173
imp 32829 89
all 32830
imp 32831 89
imp 32828 32832
all 32833
imp 211 32834
all 32835
imp 102 89
imp 32837 2349
all 32838
ind 211
mp 102 2459 5446
intro 32841
dne 32842
intro 32843
gen 32844
mp 32839 32840 32845
= 25 254
imp 32847 89
all 32848
imp 32849 89
spec 180 1 2459
spec 179 17 32851
imp 31956 515
spec 32853 1 2459
imp 769 24253
spec 180 17 2459
spec 32855 1 32856
mp 126 32857 2459
subst 19081 198 5 30810 32858
mp 29109 2459 32859
intro 32860
mp 425 32854 32861
mp 417 32852 32862
subst 31952 198 5 30810 32863
mp 32850 2459 32864
intro 32865
gen 32866
mp 201 32734 32867
intro 32868
dne 32869
mp 32832 2459 32870
intro 32871
spec 102 6 2459
subst 31886 0 1 31576 32873
mp 32832 2459 32874
intro 32875
mp 197 32872 32876
intro 32877
dne 32878
intro 32879
gen 32880
intro 32881
gen 32882
mp 32836 32846 32883
mp 212 32827 32884
intro 32885
= 198 0
imp 32887 89
= 6 198
imp 32889 89
all 32890
imp 32891 89
imp 32888 32892
imp 203 32893
all 32894
imp 20741 89
= 0 198
imp 32897 89
all 32898
imp 32899 89
imp 32896 32900
ind 203
mp 20741 2459 10649
intro 32903
dne 32904
intro 32905
mp 32901 32902 32906
= 198 198
spec 32890 1 2459
refl 198
law 32910
mp 32908 32909 32911
intro 32912
intro 32913
intro 32914
gen 32915
mp 32895 32907 32916
mp 204 32886 32917
intro 32918
mp 191 32719 2459
spec 115 1 2459
spec 114 5 32921
subst 15289 5 1 2459 15752
mp 15757 32922 32923
mp 209 32920 32924
mp 22135 22136 32925
intro 32926
intro 32927
gen 32928
gen 32929
mp 195 32919 32930
intro 32931
nz 1
law 32933
+ 5 198
= 32935 10660
+ 1 6
= 32937 20738
= 6 0
imp 32938 32939
+ 1 173
= 32941 13
= 173 5
imp 32942 32943
all 32944
spec 46 198 2459
spec 32945 0 32946
spec 32940 5 32947
+ 17 6
= 32949 1
= 1 10662
refl 10660
law 32952
subst 32951 10660 5 10666 32953
subst 30030 5 10660 32954 2459
+ 17 2274
= 32956 1
+ 17 238
= 32958 30039
spec 27799 51 27800
spec 32959 1 32960
subst 32957 28966 30027 30037 32961
= 32949 25
refl 32935
law 32964
subst 32963 198 238 30070 32965
subst 32950 28965 30027 32962 32966
subst 32950 30027 7 30049 32967
subst 32950 7 10660 32955 32968
mp 32936 32948 32969
mp 32887 32934 32970
mp 89 2459 32971
intro 32972
gen 32973
mp 184 2459 32974
intro 32975
dne 32976
intro 32977
gen 32978
mp 187 32932 32979
intro 32980
spec 32233 1 2459
+ 254 5
= 32983 198
= 1 140
refl 25
law 32986
subst 32985 25 5 2459 32987
subst 15289 5 25 32988 15752
= 32983 1
+ 51 42
s 25
s 140
= 1 32993
= 32993 1
+ 42 51
+ 12551 51
= 32997 1
+ 1 3047
spec 28967 17 28969
+ 1 10657
+ 5 28492
= 33002 8
refl 33001
law 33004
subst 33003 10657 3047 30433 33005
+ 12551 1
= 33007 27797
spec 22 17 27508
spec 33008 51 33009
subst 32998 33001 32999 33006 33010
subst 32998 32999 32991 33000 33011
s 42
= 1 32997
+ 42 0
s 33015
+ 12551 0
s 33017
= 33018 198
add0 42
law 33020
refl 33016
law 33022
subst 33019 33015 42 33021 33023
addS 42 0
law 33025
subst 32998 33016 33013 33024 33026
refl 32996
law 33028
subst 33014 32996 33013 33027 33029
= 32993 198
refl 32992
law 33032
subst 33031 25 42 12588 33033
subst 32995 33013 32996 33030 33034
subst 32995 32996 32991 33012 33035
subst 32994 32992 32991 33036 33033
+ 28296 5
= 33038 1
+ 51 140
= 33040 238
refl 30039
law 33042
subst 33041 25 42 12588 33043
= 32775 32756
spec 29509 17 29510
spec 33045 1 33046
subst 33039 30039 32991 33044 33047
= 32983 13
refl 174
law 33050
subst 33049 173 3047 30448 33051
subst 32990 30038 32991 33048 33052
subst 32990 32991 32992 33037 33053
subst 32984 25 5 32989 33054
mp 175 32982 33055
intro 33056
mp 32235 2459 33057
intro 33058
gen 33059
mp 112 2459 33060
intro 33061
dne 33062
intro 33063
gen 33064
gen 33065
mp 181 32981 33066
intro 33067
spec 135 1 2459
+ 118 5
= 33070 18
= 5094 118
= 4936 117
imp 33072 33073
= 25087 8
= 12084 5
imp 33075 33076
all 33077
spec 40 118 2459
spec 33078 17 33079
spec 33074 5 33080
+ 4936 17
= 33082 1
+ 1 12551
+ 138 5
= 1 33085
= 33085 1
+ 1980 5
= 33088 1
+ 5 12384
spec 32 117 27815
+ 17 4936
= 33092 25
refl 27797
law 33094
subst 33093 118 12384 32759 33095
+ 1980 1
+ 17 133
= 33097 33098
spec 27472 117 27473
spec 33099 1 33100
subst 33089 27797 33090 33096 33101
subst 33089 33090 33084 33091 33102
= 33085 13
refl 164
law 33105
subst 33104 140 12551 12871 33106
subst 33087 33007 33084 33103 33107
subst 33086 164 33084 33108 33106
+ 12384 5
+ 5 132
+ 33111 17
= 33112 1
+ 1 140
+ 5 138
= 33115 8
refl 33114
law 33117
subst 33116 140 12551 12871 33118
+ 33111 1
= 33120 12244
spec 22 117 27508
spec 33121 5 33122
subst 33113 33114 33084 33119 33123
= 33082 42
refl 33070
law 33126
subst 33125 118 12384 32759 33127
subst 33083 33110 33084 33124 33128
subst 33083 33084 164 33109 33129
subst 33083 164 18 2459 33130
mp 33071 33081 33131
mp 119 33069 33132
intro 33133
mp 137 2459 33134
intro 33135
gen 33136
mp 167 2459 33137
intro 33138
dne 33139
intro 33140
gen 33141
gen 33142
gen 33143
mp 172 33068 33144
intro 33145
+ 1914 1
= 33147 151
imp 33148 89
all 33149
imp 33150 89
+ 11027 1
= 33152 1914
imp 33153 89
all 33154
imp 33155 89
+ 1531 2063
+ 1914 33157
= 33158 151
spec 33154 33157 2459
+ 2047 64
+ 11027 33161
= 33162 1454
= 1 12082
refl 623
law 33165
subst 33164 623 132 2459 33166
subst 16449 132 623 33167 16451
* 12082 5
+ 2047 33169
+ 11027 33170
* 12082 1
= 33171 33172
= 1 4936
refl 118
law 33175
subst 33174 118 17 2459 33176
subst 5075 17 118 33177 5077
= 33171 1
+ 1531 1174
+ 4842 33180
+ 64 33181
* 623 118
* 12082 4936
= 1 33184
= 33184 1
+ 5 283
* 33187 12384
+ 17 260
* 33189 33111
= 33190 1
+ 64 1531
+ 4842 1174
+ 33192 33193
+ 11300 2047
+ 1312 11724
+ 33195 33196
= 33197 1
+ 1531 33193
+ 64 33199
+ 2047 33196
+ 11300 33201
= 33202 28182
+ 2047 11795
+ 1312 29494
= 33204 33205
spec 30491 4842 30492
spec 33206 1174 33207
refl 33200
law 33209
subst 33203 33199 33181 33208 33210
+ 33195 1
+ 11300 29494
= 33212 33213
spec 28287 1531 28288
spec 33214 33193 33215
subst 33198 33200 33182 33211 33216
* 5 12384
* 283 12384
+ 33218 33219
* 17 33111
* 260 33111
+ 33221 33222
= 33223 1
+ 33192 33219
+ 33195 33222
= 33226 33212
= 33222 1
+ 1690 1914
+ 1996 11027
= 33230 1
+ 4842 1914
+ 1312 11027
= 33233 11795
spec 4851 117 4852
refl 33232
law 33236
subst 33234 1914 1174 33235 33237
+ 1 11027
= 33230 33239
refl 33229
law 33241
subst 33240 1690 4842 4853 33242
subst 33231 33232 33193 33238 33243
* 260 8
+ 1996 1998
= 33245 33246
spec 5395 1 5396
spec 33247 117 33248
subst 33228 33229 33193 33244 33249
refl 33225
law 33251
subst 33227 33219 33193 33250 33252
+ 1 33222
= 33223 33254
= 33221 1
+ 59 1531
+ 69 2047
= 33258 30312
refl 33257
law 33260
subst 33259 59 64 29554 33261
spec 27575 1 27576
spec 72 117 33263
subst 33256 33257 33192 33262 33264
refl 33220
law 33266
subst 33255 33218 33192 33265 33267
subst 33224 33225 33194 33253 33268
* 33189 1
+ 70 1998
= 33270 33271
* 140 1
+ 391 59
= 33273 33274
all 33275
spec 80 5 2459
spec 33276 283 33277
spec 33272 12384 33278
subst 33191 33220 33194 33269 33279
subst 33191 33194 33182 33217 33280
* 33187 118
* 33189 4936
= 33283 33270
refl 33282
law 33285
subst 33284 118 12384 32759 33286
* 1 4936
= 33184 33288
spec 12656 5 12657
refl 33183
law 33291
subst 33289 623 33187 33290 33292
subst 33186 33282 33188 33287 33293
subst 33186 33188 33182 33281 33294
subst 33185 33183 33182 33295 33292
+ 4842 1531
+ 64 33297
+ 1174 33298
+ 1312 2047
+ 11300 33300
+ 11724 33301
= 33302 1
+ 1174 33297
+ 64 33304
+ 11724 33300
+ 11300 33306
= 33307 28182
= 33306 1
+ 1174 1531
+ 4842 33310
+ 11724 2047
+ 1312 33312
= 33313 11795
+ 11724 1
+ 1 11724
= 33315 33316
spec 15 1174 2459
spec 33317 1531 33318
refl 33311
law 33320
subst 33314 33310 33180 33319 33321
+ 11724 11795
+ 1312 33315
= 33323 33324
+ 21205 8
+ 21205 1
+ 5 33327
= 33326 33328
all 33329
spec 34 1174 2459
spec 33330 4842 33331
spec 33325 1531 33332
subst 33309 33311 33181 33322 33333
refl 33305
law 33335
subst 33308 33304 33181 33334 33336
+ 11724 28182
+ 11300 33315
= 33338 33339
spec 33330 64 33331
spec 33340 33297 33341
subst 33303 33305 33182 33337 33342
* 623 1
+ 1531 33344
+ 1174 33345
+ 11724 33170
= 33347 33315
= 33170 1
+ 64 4842
+ 1531 33350
+ 11300 1312
+ 2047 33352
= 33353 1
+ 1531 4842
+ 64 33355
+ 2047 1312
+ 11300 33357
= 33358 28182
spec 30313 4842 30314
refl 33356
law 33361
subst 33359 33355 33297 33360 33362
+ 2047 28182
= 33364 33213
spec 30491 64 30492
spec 33365 4842 33366
subst 33354 33356 33298 33363 33367
= 33170 29494
= 33169 1
* 33187 1
* 33189 5
= 33372 1
+ 59 1690
+ 69 1996
= 33375 1
+ 64 1690
+ 11300 1996
= 33378 28182
refl 33377
law 33380
subst 33379 1690 4842 4853 33381
= 33375 5363
refl 33374
law 33384
subst 33383 59 64 29554 33385
subst 33376 33377 33350 33382 33386
spec 33272 1 33278
subst 33373 33374 33350 33387 33388
= 33169 64
refl 33344
law 33391
subst 33390 623 33187 33290 33392
subst 33370 33371 33350 33389 33393
refl 33345
law 33395
subst 33369 33344 33350 33394 33396
subst 33349 33351 33298 33368 33397
refl 33346
law 33399
subst 33348 33345 33298 33398 33400
+ 1 33170
= 33171 33402
+ 1914 33345
refl 33404
law 33405
subst 33403 1914 1174 33235 33406
subst 33179 33346 33299 33401 33407
subst 33179 33299 33182 33343 33408
subst 33179 33182 33183 33296 33409
subst 33173 118 17 33178 33410
subst 33163 623 132 33168 33411
mp 33159 33160 33412
intro 33413
mp 33156 2459 33414
intro 33415
gen 33416
mp 121 2459 33417
intro 33418
dne 33419
mp 33151 2459 33420
intro 33421
gen 33422
mp 136 2459 33423
intro 33424
dne 33425
intro 33426
intro 33427
gen 33428
gen 33429
gen 33430
gen 33431
mp 163 33146 33432
intro 33433
+ 2016 1
= 33435 138
imp 33436 89
all 33437
imp 33438 89
+ 11981 1
= 33440 2016
imp 33441 89
all 33442
imp 33443 89
+ 2016 8
= 33445 138
spec 33442 8 2459
+ 11981 18
= 33448 12384
+ 12082 1
= 33448 33450
= 33448 1
+ 5 12198
+ 1 33453
+ 623 118
+ 12082 4936
= 1 33456
= 33456 1
+ 33187 12384
+ 33189 33111
= 33460 1
+ 1 12198
+ 5 33462
spec 32 12198 27815
+ 283 12384
+ 5 33465
+ 260 33111
+ 17 33467
= 33468 25
= 33467 1
+ 1 2016
+ 5 11981
= 33472 8
spec 12656 117 12657
refl 33471
law 33475
subst 33473 2016 12198 33474 33476
+ 267 8
+ 5 3050
= 33478 33479
all 33480
spec 34 283 2459
spec 33481 1 33482
spec 12542 117 33483
subst 33470 33471 33462 33477 33484
refl 33466
law 33486
subst 33469 33465 33462 33485 33487
+ 33189 1
+ 17 2277
= 33489 33490
spec 27472 283 27473
spec 33491 12384 33492
subst 33461 33466 33463 33488 33493
subst 33461 33463 33454 33464 33494
+ 33187 118
+ 33189 4936
= 33497 33489
refl 33496
law 33499
subst 33498 118 12384 32759 33500
+ 1 4936
= 33456 33502
refl 33455
law 33504
subst 33503 623 33187 33290 33505
subst 33458 33496 33459 33501 33506
subst 33458 33459 33454 33495 33507
subst 33457 33455 33454 33508 33505
+ 12198 13
+ 12208 5016
= 33511 1
+ 1 33187
+ 117 33513
+ 5 33189
+ 132 33515
= 33516 1
+ 117 33187
+ 1 33518
+ 132 33189
+ 5 33520
= 33521 8
+ 132 25
= 33523 33098
spec 27949 5 27950
spec 33524 283 33525
refl 33519
law 33527
subst 33522 33518 33453 33526 33528
spec 12245 33187 27957
subst 33517 33519 33454 33529 33530
+ 283 13
+ 117 33532
+ 260 5016
+ 132 33534
= 33535 133
= 33534 1
+ 1 623
+ 5 12082
= 33539 8
refl 33538
law 33541
subst 33540 623 33187 33290 33542
spec 12542 5 33483
subst 33537 33538 33513 33543 33544
refl 33533
law 33546
subst 33536 33532 33513 33545 33547
+ 12208 1
+ 132 2277
= 33549 33550
= 5105 27946
all 33552
spec 23 117 2459
spec 33553 283 33554
spec 33551 13 33555
subst 33512 33533 33514 33548 33556
subst 33512 33514 33454 33531 33557
+ 12198 8
+ 12208 18
= 33560 33549
refl 33559
law 33562
subst 33561 8 13 5052 33563
+ 1 18
= 33448 33565
refl 33445
law 33567
subst 33566 2016 12198 33474 33568
subst 33452 33559 33510 33564 33569
subst 33452 33510 33454 33558 33570
subst 33452 33454 33455 33509 33571
subst 33451 118 17 33178 33572
subst 33449 623 132 33168 33573
mp 33446 33447 33574
intro 33575
mp 33444 2459 33576
intro 33577
gen 33578
mp 121 2459 33579
intro 33580
dne 33581
mp 33439 2459 33582
intro 33583
gen 33584
mp 136 2459 33585
intro 33586
dne 33587
intro 33588
intro 33589
gen 33590
gen 33591
gen 33592
gen 33593
mp 150 33434 33594
intro 33595
= 12243 17
spec 32149 8 2459
+ 283 18
= 33599 1
= 33599 13
= 1 12084
subst 33602 4936 117 2459 25211
subst 13223 117 4936 33603 13333
+ 1 33111
+ 12084 5
= 1 33606
= 33606 1
+ 12159 5
= 33609 1
+ 5 5168
spec 32 132 27815
+ 17 623
= 33613 25
spec 11272 1 11273
refl 12244
law 33616
subst 33614 133 5168 33615 33617
+ 12159 1
+ 17 2567
= 33619 33620
spec 27472 132 27473
spec 33621 1 33622
subst 33610 12244 33611 33618 33623
subst 33610 33611 33605 33612 33624
= 33606 13
spec 11272 5 11273
refl 5094
law 33628
subst 33626 4936 33111 33627 33629
subst 33608 33120 33605 33625 33630
subst 33607 5094 33605 33631 33629
+ 132 13
+ 283 5016
= 33634 1
+ 5 12084
= 33636 8
refl 33502
law 33638
subst 33637 4936 33111 33627 33639
spec 12543 1 12544
spec 27948 5 33641
subst 33635 33502 33605 33640 33642
= 33599 2567
refl 12243
law 33645
subst 33644 8 13 5052 33646
subst 33600 33633 33605 33643 33647
subst 33600 33605 5094 33632 33648
subst 33601 4936 117 33604 33649
subst 33600 118 17 33178 33650
mp 33597 33598 33651
intro 33652
mp 32151 2459 33653
intro 33654
gen 33655
mp 121 2459 33656
intro 33657
dne 33658
mp 27062 2459 33659
intro 33660
gen 33661
mp 121 2459 33662
intro 33663
dne 33664
intro 33665
intro 33666
gen 33667
gen 33668
gen 33669
mp 131 33596 33670
intro 33671
spec 111 0 2459
= 10662 1
subst 33674 5 1 2459 10666
mp 20747 33673 33675
intro 33676
intro 33677
gen 33678
gen 33679
mp 116 33672 33680
intro 33681
= 22112 198
spec 105 51 2459
= 1 6
subst 33685 198 238 30070 32911
subst 30058 238 198 33686 30056
mp 33683 33684 33687
intro 33688
gen 33689
mp 108 33682 33690
intro 33691
spec 100 1 2459
spec 3 1 2459
mp 3 33693 33694
intro 33695
gen 33696
mp 103 33692 33697
intro 33698
= 20738 1
spec 95 0 2459
mp 33700 33701 20752
intro 33702
gen 33703
mp 98 33699 33704
intro 33705
= 13364 0
spec 90 0 2459
mul0 1
law 33709
mp 33707 33708 33710
intro 33711
gen 33712
mp 93 33706 33713
intro 33714
* 69 198
* 5 198
* 17 33717
= 33716 33718
imp 84 33719
all 33720
* 59 0
* 5 13364
= 33722 33723
ind 84
* 69 0
= 33726 1
= 9556 70
= 1 20776
refl 13364
law 33730
subst 33729 13364 0 33710 33731
refl 20776
law 33733
subst 33728 0 13364 33732 33734
= 1 9556
mul0 5
law 33737
subst 33736 20776 0 33738 33734
subst 10640 20776 33723 33735 33739
mul0 59
law 33741
subst 33727 0 33723 33740 33742
mp 33724 33725 33743
* 500 6
= 33745 1
+ 82 69
* 500 5
+ 33748 500
= 33749 1
+ 83 69
+ 30732 500
= 33752 1
+ 59 5
* 17 33754
+ 69 17
* 117 33756
= 33757 391
* 17 6
= 1 33759
mulS 5 1
law 33761
refl 33717
law 33763
subst 33760 33717 33754 33762 33764
refl 33755
law 33766
subst 33758 33754 33717 33765 33767
= 1 33757
+ 69 1
* 117 33770
+ 30732 391
= 33771 33772
spec 11802 59 11803
spec 33773 5 33774
subst 33769 33755 33751 33775 33767
subst 33753 33755 33718 33768 33776
= 33749 29840
refl 33747
law 33779
subst 33778 82 83 2459 33780
subst 33750 33751 33718 33777 33781
mulS 69 1
law 33783
subst 33746 33747 33718 33782 33784
intro 33785
gen 33786
mp 33721 33744 33787
gen 33788
gen 33789
mp 87 33715 33790
intro 33791
* 1966 5
= 33793 1
* 1 18
* 5 1966
= 33796 1
+ 11082 64
+ 1531 11300
= 33799 1
+ 70 64
+ 153 11300
+ 153 1
= 33802 33803
spec 66 1 2459
spec 65 5 33805
refl 33801
law 33807
subst 33804 64 59 33806 33808
+ 1 11300
= 33799 33810
spec 65 17 33805
refl 33798
law 33813
subst 33811 11082 70 33812 33814
subst 33800 33801 77 33809 33815
* 5 118
+ 1531 59
= 33817 33818
spec 73 17 27612
spec 33819 5 33820
subst 33797 33798 77 33816 33821
* 1966 1
* 1 1966
= 33823 33824
spec 66 18 2459
spec 33825 1 33826
subst 33794 33795 77 33822 33827
gen 33828
gen 33829
gen 33830
mp 81 33792 33831
intro 33832
* 17 32935
* 17 198
+ 69 33835
= 33834 33836
imp 72 33837
all 33838
* 5 20738
+ 59 20776
= 33840 33841
ind 72
* 17 10660
= 33844 1
= 69 1
+ 59 0
+ 69 0
= 33848 33770
refl 33847
law 33850
subst 33849 0 20776 33739 33851
= 1 33848
add0 59
law 33854
subst 33853 33847 59 33855 33851
subst 33846 33847 33841 33852 33856
= 33844 70
refl 33840
law 33859
subst 33858 20738 1 20752 33860
subst 33845 59 33841 33857 33861
mp 33842 33843 33862
* 117 32949
= 33864 1
* 17 9
s 18
* 117 33867
= 33868 1
+ 68 17
* 117 18
+ 33871 117
= 33872 1
+ 71 17
+ 500 153
+ 33875 117
= 33876 1
+ 70 17
+ 69 33878
+ 153 117
+ 500 33880
+ 500 1
= 33881 33882
* 117 6
= 1 33884
mulS 17 1
law 33886
refl 33835
law 33888
subst 33885 33835 33878 33887 33889
refl 33879
law 33891
subst 33883 33878 33835 33890 33892
+ 33875 1
+ 500 33803
= 33894 33895
+ 11017 5
+ 33897 1
+ 11017 8
= 33898 33899
all 33900
spec 23 69 2459
spec 33901 70 33902
spec 33896 17 33903
subst 33877 33879 33836 33893 33904
= 33872 12384
refl 33870
law 33907
subst 33906 68 71 2459 33908
subst 33873 33874 33836 33905 33909
mulS 17 8
law 33911
subst 33869 33870 33836 33910 33912
= 33864 391
addS 5 1
law 33915
refl 33834
law 33917
subst 33914 32935 9 33916 33918
subst 33865 33866 33836 33913 33919
intro 33920
gen 33921
mp 33839 33863 33922
gen 33923
gen 33924
mp 75 33833 33925
intro 33926
= 33717 31596
imp 65 33928
all 33929
= 13364 48
ind 65
= 20776 1
= 1 5991
refl 48
law 33935
subst 33934 48 0 5998 33936
subst 33933 0 48 33937 33710
mp 33931 33932 33938
= 33759 1
= 33756 1
+ 64 5
* 6 17
= 1 33943
spec 62 1 2459
spec 61 5 33945
refl 31596
law 33947
subst 33944 31596 33942 33946 33948
= 33756 42
refl 33754
law 33951
subst 33950 59 64 2459 33952
subst 33941 33942 31596 33949 33953
subst 33940 33754 31596 33954 33762
intro 33955
gen 33956
mp 33930 33939 33957
gen 33958
mp 67 33927 33959
intro 33960
* 6 198
+ 33717 198
= 33962 33963
imp 61 33964
all 33965
+ 13364 0
= 31712 33967
ind 61
= 31716 1
+ 20776 0
= 1 33971
add0 13364
law 33973
refl 33967
law 33975
subst 33972 33967 13364 33974 33976
subst 10640 13364 33967 33977 33732
subst 33970 0 33967 33978 31720
mp 33968 33969 33979
* 173 6
= 33981 1
+ 30277 173
= 33983 1
+ 60 6
+ 69 5
+ 33986 173
= 33987 1
+ 60 5
s 33989
+ 33986 17
s 33991
= 33992 1
+ 33754 1
s 33994
+ 33756 5
s 33996
= 33997 1
+ 33754 198
+ 33756 6
= 34000 32937
refl 33999
law 34002
subst 34001 33754 33717 33765 34003
= 1 34000
addS 33754 1
law 34006
subst 34005 33999 33995 34007 34003
subst 33998 33999 33963 34004 34008
= 33992 198
+ 33986 1
+ 33770 5
= 34011 34012
+ 594 1
+ 33882 5
= 34014 34015
all 34016
spec 29 59 2459
spec 34017 1 34018
spec 34013 5 34019
refl 33990
law 34021
subst 34010 33989 33994 34020 34022
subst 33993 33995 33963 34009 34023
addS 60 5
law 34025
subst 33988 33990 33963 34024 34026
= 33983 32941
subst 34028 58 60 2459 31840
subst 33984 33985 33963 34027 34029
mulS 6 1
law 34031
subst 33982 31838 33963 34030 34032
intro 34033
gen 34034
mp 33966 33980 34035
gen 34036
mp 63 33961 34037
intro 34038
* 51 198
= 34040 198
imp 56 34041
all 34042
* 51 0
= 34044 0
ind 56
mul0 51
law 34047
mp 34045 34046 34048
* 51 6
= 34050 1
+ 55 51
+ 239 51
= 34053 1
+ 55 0
s 34055
+ 239 0
s 34057
= 34058 1
s 55
= 240 198
refl 34060
law 34062
subst 34061 55 1 2459 34063
= 34058 198
add0 55
law 34066
refl 34056
law 34068
subst 34065 34055 55 34067 34069
subst 34059 34060 198 34064 34070
addS 55 0
law 34072
subst 34054 34056 198 34071 34073
mulS 51 1
law 34075
subst 34051 34052 198 34074 34076
intro 34077
gen 34078
mp 34043 34049 34079
mp 57 34039 34080
intro 34081
= 27558 1
+ 13364 1
+ 20776 5
= 34085 1
= 34085 13
refl 34084
law 34088
subst 34087 13364 0 33710 34089
subst 34086 2 1 33694 34090
mulS 1 0
law 34092
subst 34083 34084 1 34091 34093
gen 34094
mp 54 34082 34095
intro 34096
* 0 198
= 34098 0
imp 49 34099
all 34100
* 0 0
= 34102 0
ind 49
mul0 0
law 34105
mp 34103 34104 34106
* 0 6
= 34108 1
+ 48 0
+ 5991 0
= 34111 1
add0 48
law 34113
subst 34112 48 0 2459 34114
mulS 0 1
law 34116
subst 34109 34110 0 34115 34117
intro 34118
gen 34119
mp 34101 34107 34120
mp 50 34097 34121
intro 34122
= 118 25
imp 34124 20109
= 133 8
imp 34126 13690
all 34127
spec 40 17 2459
spec 34128 5 34129
spec 34125 1 34130
= 140 1
= 12551 1
spec 14 5 30055
subst 34133 13 8 34134 2459
subst 34132 42 8 34135 12588
mp 36 34131 34136
intro 34137
gen 34138
gen 34139
gen 34140
mp 47 34123 34141
intro 34142
+ 17 198
= 34144 32935
imp 34145 37
imp 38 34146
all 34147
= 10660 20738
imp 34149 109
ind 38
subst 33674 20738 1 20752 2459
subst 1766 10660 1 34152 32954
intro 34153
mp 34150 34151 34154
= 32992 9
inj 25 8
law 34157
+ 117 6
= 34159 1
subst 34160 32935 9 33916 2459
= 1 34159
addS 17 1
law 34163
refl 34144
law 34165
subst 34162 34144 32992 34164 34166
subst 32995 34144 9 34161 34167
mp 34156 34158 34168
mp 36 2459 34169
intro 34170
intro 34171
gen 34172
mp 34148 34155 34173
gen 34174
gen 34175
mp 41 34143 34176
intro 34177
+ 117 18
= 34179 1
+ 1966 5
= 34181 1
+ 5016 1
+ 1982 1
= 34184 28209
spec 27472 17 27473
spec 34185 1 34186
= 34181 13
spec 12586 5 12587
refl 19
law 34190
subst 34188 18 5016 34189 34191
subst 34182 34183 31 34187 34192
= 1 34181
+ 1966 1
= 34195 28208
spec 12260 5 12261
spec 34196 1 34197
subst 34194 19 20 34198 34191
subst 34180 19 31 34193 34199
gen 34200
gen 34201
gen 34202
mp 35 34178 34203
intro 34204
+ 17 13
+ 140 17
= 1 34207
spec 12260 1 12261
spec 27471 5 34209
refl 26
law 34211
subst 34208 26 34206 34210 34212
= 34179 118
refl 20
law 34215
subst 34214 8 13 5052 34216
subst 34180 34206 26 34213 34217
subst 34182 20 26 34218 34198
gen 34219
gen 34220
gen 34221
mp 30 34205 34222
intro 34223
+ 18 198
+ 17 32935
= 34225 34226
imp 21 34227
all 34228
+ 8 0
+ 5 20738
= 34230 34231
ind 21
+ 18 0
= 34234 1
= 18 25
= 1 10660
refl 20738
law 34238
subst 34237 20738 1 20752 34239
refl 8
law 34241
subst 34236 1 20738 34240 34242
add0 8
law 34244
subst 34235 8 34231 34243 34245
mp 34232 34233 34246
+ 1966 6
= 34248 1
s 19
s 34181
= 34251 1
s 20
s 34179
= 34254 1
+ 17 9
+ 117 33867
= 34257 118
= 1 32949
subst 34259 32935 9 33916 32965
refl 34256
law 34261
subst 34258 9 32935 34260 34262
= 1 34257
addS 17 8
law 34265
subst 34264 34256 34253 34266 34262
subst 34255 34256 34226 34263 34267
= 34251 198
refl 34250
law 34270
subst 34269 19 20 2459 34271
subst 34252 34253 34226 34268 34272
addS 18 1
law 34274
subst 34249 34250 34226 34273 34275
intro 34276
gen 34277
mp 34229 34247 34278
gen 34279
gen 34280
mp 24 34224 34281
intro 34282
= 32935 30022
imp 14 34284
all 34285
= 20738 2
ind 14
= 1 5095
refl 2
law 34290
subst 34289 2 1 33694 34291
subst 20747 1 2 34292 20752
mp 34287 34288 34293
= 33867 1
s 13
= 1 30025
spec 11 1 2459
spec 10 5 34298
subst 34297 30022 34296 34299 30072
= 33867 198
refl 9
law 34302
subst 34301 8 13 2459 34303
subst 34295 34296 30022 34300 34304
subst 32950 9 30022 34305 33916
intro 34306
gen 34307
mp 34286 34294 34308
gen 34309
mp 16 34283 34310
intro 34311
+ 6 198
s 32935
= 34313 34314
imp 10 34315
all 34316
+ 198 0
= 34318 30059
ind 10
+ 6 0
= 34321 1
subst 32889 1 20738 34240 32911
add0 198
law 34324
subst 34322 198 30059 34323 34325
mp 34319 34320 34326
+ 173 6
= 34328 1
s 7
s 30028
= 34331 1
s 9
s 33867
= 34334 198
refl 34333
law 34336
subst 34335 9 32935 34260 34337
= 34331 198
refl 34330
law 34340
subst 34339 7 9 2459 34341
subst 34332 34333 34314 34338 34342
addS 6 1
law 34344
subst 34329 34330 34314 34343 34345
intro 34346
gen 34347
mp 34317 34327 34348
gen 34349
mp 12 34312 34350
intro 34351
+ 0 198
= 34353 198
imp 3 34354
all 34355
= 32654 0
ind 3
mp 34357 34358 32656
+ 0 6
= 34360 1
s 2
s 5095
= 34363 198
refl 34362
law 34365
subst 34364 2 1 2459 34366
addS 0 1
law 34368
subst 34361 34362 198 34367 34369
intro 34370
gen 34371
mp 34356 34359 34372
mp 4 34352 34373"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (n2 * n5)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ (n2 * n5)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (n2 * n5)) * n12))) + n6)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ (n2 * n5)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n2 * n5)) * n14))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n3)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n5) → False)) → False) → (((Nat.succ 0) + n9) = n5)) → ((((∀ n11 : Nat, (((n5 + n11) = (Nat.succ 0)) → False)) → False) → (n9 = 0)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n9) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n3)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (((∀ n12 : Nat, (((n6 + ((n4 * n4) * n11)) = (n8 + ((n4 * n4) * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + (((n4 * n4) * n4) * n11)) = (((n5 * n10) * n4) + (((n4 * n4) * n4) * n12))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (n2 * n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (n2 * n4)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (n2 * n4)) * n8))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 * n4)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n2 * n4)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, ((((n4 * n4) * n7) = n6) → False)) → False)))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))))))) → (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (n2 * n5))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ (n2 * n5)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (n2 * n5)) * n12))) + n6)))) ∧ ((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ (n2 * n5)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n2 * n5)) * n14))) + n7)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n3)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n3))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)))))))) → ((((∃ n11 : Nat, (((Nat.succ 0) + n11) = n5)) → (((Nat.succ 0) + n9) = n5)) ∧ ((∃ n11 : Nat, ((n5 + n11) = (Nat.succ 0))) → (n9 = 0))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n9)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n3)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n3))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n9) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n9) * n12))) + n10)))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((n6 + ((n4 * n4) * n11)) = (n8 + ((n4 * n4) * n12))))) ∧ (∃ n11 : Nat, (∃ n12 : Nat, ((n7 + (((n4 * n4) * n4) * n11)) = (((n5 * n10) * n4) + (((n4 * n4) * n4) * n12)))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (n2 * n4))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (n2 * n4)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (n2 * n4)) * n8))) + n5)))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n2 * n4)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n2 * n4)) * n10))) + n6)))))))))))) → (∃ n7 : Nat, (((n4 * n4) * n7) = n6)))))))))))))) :=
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
