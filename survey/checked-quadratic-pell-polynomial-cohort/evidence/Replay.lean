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
  peanis_table% "v n17
v n15
* 0 1
v n16
v n14
* 3 4
+ 2 5
v n12
+ 6 7
v n11
* 8 9
* 3 1
* 0 4
+ 11 12
v n13
+ 13 14
v n10
* 15 16
+ 10 17
v n9
+ 18 19
v n7
* 3 21
v n6
* 0 23
+ 22 24
v n5
+ 25 26
+ 20 27
v n8
v n3
* 0 30
v n2
* 3 32
+ 31 33
+ 29 34
v n0
+ 35 36
* 1 9
* 4 16
+ 38 39
+ 40 30
+ 41 23
* 3 42
* 4 9
* 1 16
+ 44 45
+ 46 32
+ 47 21
* 0 48
+ 43 49
+ 37 50
* 14 9
* 7 16
+ 52 53
v n1
+ 54 55
v n4
+ 56 57
+ 51 58
+ 28 59
* 15 9
* 8 16
+ 61 62
+ 63 29
* 0 21
* 3 23
+ 65 66
+ 67 57
+ 64 68
* 3 30
* 0 32
+ 70 71
+ 19 72
+ 73 55
* 0 42
* 3 48
+ 75 76
+ 74 77
* 7 9
* 14 16
+ 79 80
+ 81 36
+ 82 26
+ 78 83
+ 69 84
= 60 85
all 86
all 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97
all 98
all 99
all 100
all 101
all 102
all 103"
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
v n17
v n15
* 69 70
v n16
v n14
* 72 73
+ 71 74
v n12
+ 75 76
v n11
* 77 78
* 72 70
* 69 73
+ 80 81
v n13
+ 82 83
v n10
* 84 85
+ 79 86
v n9
+ 87 88
v n7
* 72 90
v n6
* 69 92
+ 91 93
v n5
+ 94 95
+ 89 96
v n8
v n3
* 69 99
* 72 17
+ 100 101
+ 98 102
+ 103 1
* 70 78
* 73 85
+ 105 106
+ 107 99
+ 108 92
* 72 109
* 73 78
* 70 85
+ 111 112
+ 113 17
+ 114 90
* 69 115
+ 110 116
+ 104 117
* 83 78
* 76 85
+ 119 120
+ 121 5
v n4
+ 122 123
+ 118 124
+ 97 125
* 84 78
* 77 85
+ 127 128
+ 129 98
* 69 90
* 72 92
+ 131 132
+ 133 123
+ 130 134
* 72 99
* 69 17
+ 136 137
+ 88 138
+ 139 5
* 69 109
* 72 115
+ 141 142
+ 140 143
* 76 78
* 83 85
+ 145 146
+ 147 1
+ 148 95
+ 144 149
+ 135 150
= 126 151
all 152
all 153
all 154
all 155
all 156
all 157
all 158
all 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169
hyp
intro 171
v n18
* 173 72
+ 174 71
+ 175 83
* 176 76
* 69 72
* 173 70
+ 178 179
+ 180 73
* 181 78
+ 177 182
+ 183 85
* 69 98
* 173 90
+ 185 186
+ 187 92
+ 184 188
* 173 123
+ 190 100
+ 88 191
+ 192 5
* 72 76
+ 194 105
+ 195 123
+ 196 90
* 69 197
* 70 76
* 72 78
+ 199 200
+ 201 99
+ 202 98
* 173 203
+ 198 204
+ 193 205
* 73 76
+ 207 119
+ 208 17
+ 209 95
+ 206 210
+ 189 211
= 212 1
* 17 72
* 17 69
* 99 72
* 99 69
* 92 72
* 92 69
* 90 72
* 90 69
* 85 76
* 85 83
* 73 72
* 85 224
* 73 69
* 85 226
* 70 72
* 85 228
* 70 69
* 85 230
* 78 76
* 78 83
* 78 224
* 78 226
* 78 228
* 78 230
+ 236 237
+ 235 238
+ 234 239
+ 233 240
+ 232 241
+ 231 242
+ 229 243
+ 227 244
+ 225 245
+ 223 246
+ 222 247
+ 88 248
+ 98 249
+ 221 250
+ 220 251
+ 219 252
+ 218 253
+ 95 254
+ 123 255
+ 217 256
+ 216 257
+ 215 258
+ 214 259
+ 5 260
+ 1 261
* 181 76
* 176 78
+ 263 264
+ 265 88
* 173 98
+ 267 131
+ 268 95
+ 266 269
* 69 123
* 173 99
+ 271 272
+ 85 273
+ 274 17
* 173 197
* 69 203
+ 276 277
+ 275 278
* 83 76
+ 280 111
+ 281 5
+ 282 92
+ 279 283
+ 270 284
= 1 285
= 285 1
+ 235 236
+ 233 288
+ 231 289
+ 225 290
+ 222 291
+ 98 292
+ 221 293
+ 218 294
+ 123 295
+ 234 237
+ 232 297
+ 229 298
+ 227 299
+ 223 300
+ 88 301
+ 220 302
+ 219 303
+ 95 304
+ 217 305
+ 216 306
+ 215 307
+ 214 308
+ 5 309
+ 1 310
+ 296 311
* 98 173
* 72 173
* 78 314
* 76 73
* 70 173
* 76 317
* 72 69
* 76 319
+ 318 320
+ 316 321
+ 315 322
+ 237 323
+ 233 324
+ 88 325
+ 313 326
+ 221 327
+ 95 328
* 99 173
* 123 69
* 123 173
* 90 173
* 98 69
* 78 73
* 78 317
* 78 319
* 76 83
* 76 230
* 76 314
+ 339 340
+ 338 341
+ 337 342
+ 336 343
+ 335 344
+ 85 345
+ 334 346
+ 333 347
+ 92 348
+ 332 349
+ 331 350
+ 330 351
+ 217 352
+ 17 353
+ 5 354
+ 329 355
= 356 1
+ 217 255
+ 216 358
+ 215 359
+ 214 360
+ 5 361
+ 1 362
+ 123 363
+ 320 340
+ 318 365
+ 339 366
+ 316 367
+ 338 368
+ 315 369
+ 337 370
+ 336 371
+ 237 372
+ 335 373
+ 233 374
+ 85 375
+ 88 376
+ 313 377
+ 334 378
+ 333 379
+ 221 380
+ 92 381
+ 332 382
+ 331 383
+ 330 384
+ 217 385
+ 17 386
+ 5 387
+ 95 388
= 389 1
+ 123 362
+ 1 391
+ 95 387
+ 5 393
= 394 8
= 393 1
+ 123 361
+ 5 397
+ 95 386
+ 17 399
= 400 25
= 399 1
+ 123 360
+ 214 403
+ 95 385
+ 217 405
+ 217 1
= 406 407
= 405 1
+ 123 359
+ 215 410
+ 95 384
+ 330 412
+ 330 1
= 413 414
= 412 1
+ 123 358
+ 216 417
+ 95 383
+ 331 419
+ 331 1
= 420 421
+ 332 1
+ 95 423
+ 95 1
+ 332 425
= 424 426
+ 92 8
+ 92 1
+ 5 429
= 428 430
all 431
spec 34 123 171
spec 432 217 433
spec 427 255 434
refl 418
law 436
subst 422 417 257 435 437
+ 95 421
+ 331 425
= 439 440
spec 432 216 433
spec 441 358 442
subst 416 418 258 438 443
refl 411
law 445
subst 415 410 258 444 446
+ 95 414
+ 330 425
= 448 449
spec 432 215 433
spec 450 359 451
subst 409 411 259 447 452
refl 404
law 454
subst 408 403 259 453 455
+ 95 407
+ 217 425
= 457 458
spec 432 214 433
spec 459 360 460
subst 402 404 260 456 461
refl 398
law 463
subst 401 397 260 462 464
+ 95 25
+ 17 425
= 466 467
spec 432 5 433
spec 468 361 469
subst 396 398 261 465 470
refl 392
law 472
subst 395 391 261 471 473
+ 95 8
+ 5 425
= 475 476
spec 432 1 433
spec 477 362 478
subst 390 392 262 474 479
+ 295 311
+ 123 481
+ 328 355
+ 95 483
= 484 425
= 483 1
+ 95 253
+ 217 487
+ 216 488
+ 215 489
+ 214 490
+ 5 491
+ 1 492
+ 218 493
+ 92 380
+ 332 495
+ 331 496
+ 330 497
+ 217 498
+ 17 499
+ 5 500
+ 221 501
= 502 1
+ 218 492
+ 1 504
+ 221 500
+ 5 506
= 507 8
= 506 1
+ 218 491
+ 5 510
+ 221 499
+ 17 512
= 513 25
= 512 1
+ 218 490
+ 214 516
+ 221 498
+ 217 518
= 519 407
= 518 1
+ 218 489
+ 215 522
+ 221 497
+ 330 524
= 525 414
= 524 1
+ 218 488
+ 216 528
+ 221 496
+ 331 530
= 531 421
= 530 1
+ 218 487
+ 217 534
+ 221 495
+ 332 536
= 537 423
+ 221 429
+ 221 1
+ 92 540
= 539 541
+ 313 8
+ 313 1
+ 5 544
= 543 545
all 546
spec 34 218 171
spec 547 95 548
spec 542 253 549
refl 535
law 551
subst 538 534 255 550 552
+ 221 423
+ 332 540
= 554 555
spec 547 217 548
spec 556 487 557
subst 533 535 358 553 558
refl 529
law 560
subst 532 528 358 559 561
+ 221 421
+ 331 540
= 563 564
spec 547 216 548
spec 565 488 566
subst 527 529 359 562 567
refl 523
law 569
subst 526 522 359 568 570
+ 221 414
+ 330 540
= 572 573
spec 547 215 548
spec 574 489 575
subst 521 523 360 571 576
refl 517
law 578
subst 520 516 360 577 579
+ 221 407
+ 217 540
= 581 582
spec 547 214 548
spec 583 490 584
subst 515 517 361 580 585
refl 511
law 587
subst 514 510 361 586 588
+ 221 25
+ 17 540
= 590 591
spec 547 5 548
spec 592 491 593
subst 509 511 362 589 594
refl 505
law 596
subst 508 504 362 595 597
+ 221 8
+ 5 540
= 599 600
spec 547 1 548
spec 601 492 602
subst 503 505 363 598 603
+ 294 311
+ 218 605
+ 327 355
+ 221 607
= 608 540
= 607 1
+ 220 250
+ 219 611
+ 95 612
+ 217 613
+ 216 614
+ 215 615
+ 214 616
+ 5 617
+ 1 618
+ 221 619
+ 334 377
+ 333 621
+ 92 622
+ 332 623
+ 331 624
+ 330 625
+ 217 626
+ 17 627
+ 5 628
+ 313 629
= 630 1
+ 221 618
+ 1 632
+ 313 628
+ 5 634
= 635 8
= 634 1
+ 221 617
+ 5 638
+ 313 627
+ 17 640
= 641 25
= 640 1
+ 221 616
+ 214 644
+ 313 626
+ 217 646
= 647 407
= 646 1
+ 221 615
+ 215 650
+ 313 625
+ 330 652
= 653 414
= 652 1
+ 221 614
+ 216 656
+ 313 624
+ 331 658
= 659 421
= 658 1
+ 221 613
+ 217 662
+ 313 623
+ 332 664
= 665 423
= 664 1
+ 221 612
+ 95 668
+ 313 622
+ 92 670
= 671 429
= 670 1
+ 221 611
+ 219 674
+ 313 621
+ 333 676
+ 333 1
= 677 678
+ 334 1
+ 313 680
+ 334 544
= 681 682
v n19
* 88 684
+ 685 8
+ 685 1
+ 5 687
= 686 688
all 689
spec 34 221 171
spec 690 220 691
spec 683 250 692
refl 675
law 694
subst 679 674 252 693 695
+ 313 678
+ 333 544
= 697 698
spec 690 219 691
spec 699 611 700
subst 673 675 253 696 701
refl 669
law 703
subst 672 668 253 702 704
+ 313 429
+ 92 544
= 706 707
spec 690 95 691
spec 708 612 709
subst 667 669 487 705 710
refl 663
law 712
subst 666 662 487 711 713
+ 313 423
+ 332 544
= 715 716
spec 690 217 691
spec 717 613 718
subst 661 663 488 714 719
refl 657
law 721
subst 660 656 488 720 722
+ 313 421
+ 331 544
= 724 725
spec 690 216 691
spec 726 614 727
subst 655 657 489 723 728
refl 651
law 730
subst 654 650 489 729 731
+ 313 414
+ 330 544
= 733 734
spec 690 215 691
spec 735 615 736
subst 649 651 490 732 737
refl 645
law 739
subst 648 644 490 738 740
+ 313 407
+ 217 544
= 742 743
spec 690 214 691
spec 744 616 745
subst 643 645 491 741 746
refl 639
law 748
subst 642 638 491 747 749
+ 313 25
+ 17 544
= 751 752
spec 690 5 691
spec 753 617 754
subst 637 639 492 750 755
refl 633
law 757
subst 636 632 492 756 758
spec 690 1 691
spec 546 618 760
subst 631 633 493 759 761
+ 293 311
+ 221 763
+ 326 355
+ 313 765
= 766 544
= 765 1
+ 220 249
+ 219 769
+ 95 770
+ 217 771
+ 216 772
+ 215 773
+ 214 774
+ 5 775
+ 1 776
+ 98 777
+ 334 376
+ 333 779
+ 92 780
+ 332 781
+ 331 782
+ 330 783
+ 217 784
+ 17 785
+ 5 786
+ 88 787
= 788 1
+ 98 776
+ 1 790
+ 88 786
+ 5 792
= 793 8
= 792 1
+ 98 775
+ 5 796
+ 88 785
+ 17 798
= 799 25
= 798 1
+ 98 774
+ 214 802
+ 88 784
+ 217 804
= 805 407
= 804 1
+ 98 773
+ 215 808
+ 88 783
+ 330 810
= 811 414
= 810 1
+ 98 772
+ 216 814
+ 88 782
+ 331 816
= 817 421
= 816 1
+ 98 771
+ 217 820
+ 88 781
+ 332 822
= 823 423
= 822 1
+ 98 770
+ 95 826
+ 88 780
+ 92 828
= 829 429
= 828 1
+ 98 769
+ 219 832
+ 88 779
+ 333 834
= 835 678
+ 88 680
+ 88 1
+ 334 838
= 837 839
+ 85 8
+ 85 1
+ 5 842
= 841 843
all 844
spec 34 98 171
spec 845 220 846
spec 840 249 847
refl 833
law 849
subst 836 832 611 848 850
+ 88 678
+ 333 838
= 852 853
spec 845 219 846
spec 854 769 855
subst 831 833 612 851 856
refl 827
law 858
subst 830 826 612 857 859
+ 88 429
+ 92 838
= 861 862
spec 845 95 846
spec 863 770 864
subst 825 827 613 860 865
refl 821
law 867
subst 824 820 613 866 868
+ 88 423
+ 332 838
= 870 871
spec 845 217 846
spec 872 771 873
subst 819 821 614 869 874
refl 815
law 876
subst 818 814 614 875 877
+ 88 421
+ 331 838
= 879 880
spec 845 216 846
spec 881 772 882
subst 813 815 615 878 883
refl 809
law 885
subst 812 808 615 884 886
+ 88 414
+ 330 838
= 888 889
spec 845 215 846
spec 890 773 891
subst 807 809 616 887 892
refl 803
law 894
subst 806 802 616 893 895
+ 88 407
+ 217 838
= 897 898
spec 845 214 846
spec 899 774 900
subst 801 803 617 896 901
refl 797
law 903
subst 800 796 617 902 904
+ 88 25
+ 17 838
= 906 907
spec 845 5 846
spec 908 775 909
subst 795 797 618 905 910
refl 791
law 912
subst 794 790 618 911 913
+ 88 8
+ 5 838
= 915 916
spec 845 1 846
spec 917 776 918
subst 789 791 619 914 919
+ 292 311
+ 98 921
+ 325 355
+ 88 923
= 924 838
= 923 1
+ 88 247
+ 220 927
+ 219 928
+ 95 929
+ 217 930
+ 216 931
+ 215 932
+ 214 933
+ 5 934
+ 1 935
+ 222 936
+ 85 374
+ 334 938
+ 333 939
+ 92 940
+ 332 941
+ 331 942
+ 330 943
+ 217 944
+ 17 945
+ 5 946
+ 233 947
= 948 1
+ 222 935
+ 1 950
+ 233 946
+ 5 952
= 953 8
= 952 1
+ 222 934
+ 5 956
+ 233 945
+ 17 958
= 959 25
= 958 1
+ 222 933
+ 214 962
+ 233 944
+ 217 964
= 965 407
= 964 1
+ 222 932
+ 215 968
+ 233 943
+ 330 970
= 971 414
= 970 1
+ 222 931
+ 216 974
+ 233 942
+ 331 976
= 977 421
= 976 1
+ 222 930
+ 217 980
+ 233 941
+ 332 982
= 983 423
= 982 1
+ 222 929
+ 95 986
+ 233 940
+ 92 988
= 989 429
= 988 1
+ 222 928
+ 219 992
+ 233 939
+ 333 994
= 995 678
= 994 1
+ 222 927
+ 220 998
+ 233 938
+ 334 1000
= 1001 680
+ 233 842
+ 233 1
+ 85 1004
= 1003 1005
+ 316 8
+ 316 1
+ 5 1008
= 1007 1009
all 1010
spec 34 222 171
spec 1011 88 1012
spec 1006 247 1013
refl 999
law 1015
subst 1002 998 249 1014 1016
+ 233 680
+ 334 1004
= 1018 1019
spec 1011 220 1012
spec 1020 927 1021
subst 997 999 769 1017 1022
refl 993
law 1024
subst 996 992 769 1023 1025
+ 233 678
+ 333 1004
= 1027 1028
spec 1011 219 1012
spec 1029 928 1030
subst 991 993 770 1026 1031
refl 987
law 1033
subst 990 986 770 1032 1034
+ 233 429
+ 92 1004
= 1036 1037
spec 1011 95 1012
spec 1038 929 1039
subst 985 987 771 1035 1040
refl 981
law 1042
subst 984 980 771 1041 1043
+ 233 423
+ 332 1004
= 1045 1046
spec 1011 217 1012
spec 1047 930 1048
subst 979 981 772 1044 1049
refl 975
law 1051
subst 978 974 772 1050 1052
+ 233 421
+ 331 1004
= 1054 1055
spec 1011 216 1012
spec 1056 931 1057
subst 973 975 773 1053 1058
refl 969
law 1060
subst 972 968 773 1059 1061
+ 233 414
+ 330 1004
= 1063 1064
spec 1011 215 1012
spec 1065 932 1066
subst 967 969 774 1062 1067
refl 963
law 1069
subst 966 962 774 1068 1070
+ 233 407
+ 217 1004
= 1072 1073
spec 1011 214 1012
spec 1074 933 1075
subst 961 963 775 1071 1076
refl 957
law 1078
subst 960 956 775 1077 1079
+ 233 25
+ 17 1004
= 1081 1082
spec 1011 5 1012
spec 1083 934 1084
subst 955 957 776 1080 1085
refl 951
law 1087
subst 954 950 776 1086 1088
+ 233 8
+ 5 1004
= 1090 1091
spec 1011 1 1012
spec 1092 935 1093
subst 949 951 777 1089 1094
+ 291 311
+ 222 1096
+ 324 355
+ 233 1098
= 1099 1004
= 1098 1
+ 223 245
+ 88 1102
+ 220 1103
+ 219 1104
+ 95 1105
+ 217 1106
+ 216 1107
+ 215 1108
+ 214 1109
+ 5 1110
+ 1 1111
+ 225 1112
+ 335 372
+ 85 1114
+ 334 1115
+ 333 1116
+ 92 1117
+ 332 1118
+ 331 1119
+ 330 1120
+ 217 1121
+ 17 1122
+ 5 1123
+ 237 1124
= 1125 1
+ 225 1111
+ 1 1127
+ 237 1123
+ 5 1129
= 1130 8
= 1129 1
+ 225 1110
+ 5 1133
+ 237 1122
+ 17 1135
= 1136 25
= 1135 1
+ 225 1109
+ 214 1139
+ 237 1121
+ 217 1141
= 1142 407
= 1141 1
+ 225 1108
+ 215 1145
+ 237 1120
+ 330 1147
= 1148 414
= 1147 1
+ 225 1107
+ 216 1151
+ 237 1119
+ 331 1153
= 1154 421
= 1153 1
+ 225 1106
+ 217 1157
+ 237 1118
+ 332 1159
= 1160 423
= 1159 1
+ 225 1105
+ 95 1163
+ 237 1117
+ 92 1165
= 1166 429
= 1165 1
+ 225 1104
+ 219 1169
+ 237 1116
+ 333 1171
= 1172 678
= 1171 1
+ 225 1103
+ 220 1175
+ 237 1115
+ 334 1177
= 1178 680
= 1177 1
+ 225 1102
+ 88 1181
+ 237 1114
+ 85 1183
= 1184 842
+ 335 1
+ 237 1186
+ 237 1
+ 335 1188
= 1187 1189
+ 340 8
+ 340 1
+ 5 1192
= 1191 1193
all 1194
spec 34 225 171
spec 1195 223 1196
spec 1190 245 1197
refl 1182
law 1199
subst 1185 1181 247 1198 1200
+ 237 842
+ 85 1188
= 1202 1203
spec 1195 88 1196
spec 1204 1102 1205
subst 1180 1182 927 1201 1206
refl 1176
law 1208
subst 1179 1175 927 1207 1209
+ 237 680
+ 334 1188
= 1211 1212
spec 1195 220 1196
spec 1213 1103 1214
subst 1174 1176 928 1210 1215
refl 1170
law 1217
subst 1173 1169 928 1216 1218
+ 237 678
+ 333 1188
= 1220 1221
spec 1195 219 1196
spec 1222 1104 1223
subst 1168 1170 929 1219 1224
refl 1164
law 1226
subst 1167 1163 929 1225 1227
+ 237 429
+ 92 1188
= 1229 1230
spec 1195 95 1196
spec 1231 1105 1232
subst 1162 1164 930 1228 1233
refl 1158
law 1235
subst 1161 1157 930 1234 1236
+ 237 423
+ 332 1188
= 1238 1239
spec 1195 217 1196
spec 1240 1106 1241
subst 1156 1158 931 1237 1242
refl 1152
law 1244
subst 1155 1151 931 1243 1245
+ 237 421
+ 331 1188
= 1247 1248
spec 1195 216 1196
spec 1249 1107 1250
subst 1150 1152 932 1246 1251
refl 1146
law 1253
subst 1149 1145 932 1252 1254
+ 237 414
+ 330 1188
= 1256 1257
spec 1195 215 1196
spec 1258 1108 1259
subst 1144 1146 933 1255 1260
refl 1140
law 1262
subst 1143 1139 933 1261 1263
+ 237 407
+ 217 1188
= 1265 1266
spec 1195 214 1196
spec 1267 1109 1268
subst 1138 1140 934 1264 1269
refl 1134
law 1271
subst 1137 1133 934 1270 1272
+ 237 25
+ 17 1188
= 1274 1275
spec 1195 5 1196
spec 1276 1110 1277
subst 1132 1134 935 1273 1278
refl 1128
law 1280
subst 1131 1127 935 1279 1281
+ 237 8
+ 5 1188
= 1283 1284
spec 1195 1 1196
spec 1285 1111 1286
subst 1126 1128 936 1282 1287
+ 290 311
+ 225 1289
+ 323 355
+ 237 1291
= 1292 1188
= 1291 1
+ 229 242
+ 227 1295
+ 223 1296
+ 88 1297
+ 220 1298
+ 219 1299
+ 95 1300
+ 217 1301
+ 216 1302
+ 215 1303
+ 214 1304
+ 5 1305
+ 1 1306
+ 231 1307
+ 337 369
+ 336 1309
+ 335 1310
+ 85 1311
+ 334 1312
+ 333 1313
+ 92 1314
+ 332 1315
+ 331 1316
+ 330 1317
+ 217 1318
+ 17 1319
+ 5 1320
+ 315 1321
= 1322 1
+ 231 1306
+ 1 1324
+ 315 1320
+ 5 1326
= 1327 8
= 1326 1
+ 231 1305
+ 5 1330
+ 315 1319
+ 17 1332
= 1333 25
= 1332 1
+ 231 1304
+ 214 1336
+ 315 1318
+ 217 1338
= 1339 407
= 1338 1
+ 231 1303
+ 215 1342
+ 315 1317
+ 330 1344
= 1345 414
= 1344 1
+ 231 1302
+ 216 1348
+ 315 1316
+ 331 1350
= 1351 421
= 1350 1
+ 231 1301
+ 217 1354
+ 315 1315
+ 332 1356
= 1357 423
= 1356 1
+ 231 1300
+ 95 1360
+ 315 1314
+ 92 1362
= 1363 429
= 1362 1
+ 231 1299
+ 219 1366
+ 315 1313
+ 333 1368
= 1369 678
= 1368 1
+ 231 1298
+ 220 1372
+ 315 1312
+ 334 1374
= 1375 680
= 1374 1
+ 231 1297
+ 88 1378
+ 315 1311
+ 85 1380
= 1381 842
= 1380 1
+ 231 1296
+ 223 1384
+ 315 1310
+ 335 1386
= 1387 1186
= 1386 1
+ 231 1295
+ 227 1390
+ 315 1309
+ 336 1392
+ 336 1
= 1393 1394
+ 337 1
+ 315 1396
+ 315 1
+ 337 1398
= 1397 1399
* 69 684
* 76 1401
+ 1402 8
+ 1402 1
+ 5 1404
= 1403 1405
all 1406
spec 34 231 171
spec 1407 229 1408
spec 1400 242 1409
refl 1391
law 1411
subst 1395 1390 244 1410 1412
+ 315 1394
+ 336 1398
= 1414 1415
spec 1407 227 1408
spec 1416 1295 1417
subst 1389 1391 245 1413 1418
refl 1385
law 1420
subst 1388 1384 245 1419 1421
+ 315 1186
+ 335 1398
= 1423 1424
spec 1407 223 1408
spec 1425 1296 1426
subst 1383 1385 1102 1422 1427
refl 1379
law 1429
subst 1382 1378 1102 1428 1430
+ 315 842
+ 85 1398
= 1432 1433
spec 1407 88 1408
spec 1434 1297 1435
subst 1377 1379 1103 1431 1436
refl 1373
law 1438
subst 1376 1372 1103 1437 1439
+ 315 680
+ 334 1398
= 1441 1442
spec 1407 220 1408
spec 1443 1298 1444
subst 1371 1373 1104 1440 1445
refl 1367
law 1447
subst 1370 1366 1104 1446 1448
+ 315 678
+ 333 1398
= 1450 1451
spec 1407 219 1408
spec 1452 1299 1453
subst 1365 1367 1105 1449 1454
refl 1361
law 1456
subst 1364 1360 1105 1455 1457
+ 315 429
+ 92 1398
= 1459 1460
spec 1407 95 1408
spec 1461 1300 1462
subst 1359 1361 1106 1458 1463
refl 1355
law 1465
subst 1358 1354 1106 1464 1466
+ 315 423
+ 332 1398
= 1468 1469
spec 1407 217 1408
spec 1470 1301 1471
subst 1353 1355 1107 1467 1472
refl 1349
law 1474
subst 1352 1348 1107 1473 1475
+ 315 421
+ 331 1398
= 1477 1478
spec 1407 216 1408
spec 1479 1302 1480
subst 1347 1349 1108 1476 1481
refl 1343
law 1483
subst 1346 1342 1108 1482 1484
+ 315 414
+ 330 1398
= 1486 1487
spec 1407 215 1408
spec 1488 1303 1489
subst 1341 1343 1109 1485 1490
refl 1337
law 1492
subst 1340 1336 1109 1491 1493
+ 315 407
+ 217 1398
= 1495 1496
spec 1407 214 1408
spec 1497 1304 1498
subst 1335 1337 1110 1494 1499
refl 1331
law 1501
subst 1334 1330 1110 1500 1502
+ 315 25
+ 17 1398
= 1504 1505
spec 1407 5 1408
spec 1506 1305 1507
subst 1329 1331 1111 1503 1508
refl 1325
law 1510
subst 1328 1324 1111 1509 1511
+ 315 8
+ 5 1398
= 1513 1514
spec 1407 1 1408
spec 1515 1306 1516
subst 1323 1325 1112 1512 1517
+ 289 311
+ 231 1519
+ 322 355
+ 315 1521
= 1522 1398
= 1521 1
+ 232 240
+ 229 1525
+ 227 1526
+ 223 1527
+ 88 1528
+ 220 1529
+ 219 1530
+ 95 1531
+ 217 1532
+ 216 1533
+ 215 1534
+ 214 1535
+ 5 1536
+ 1 1537
+ 233 1538
+ 338 367
+ 337 1540
+ 336 1541
+ 335 1542
+ 85 1543
+ 334 1544
+ 333 1545
+ 92 1546
+ 332 1547
+ 331 1548
+ 330 1549
+ 217 1550
+ 17 1551
+ 5 1552
+ 316 1553
= 1554 1
+ 233 1537
+ 1 1556
+ 316 1552
+ 5 1558
= 1559 8
= 1558 1
+ 233 1536
+ 5 1562
+ 316 1551
+ 17 1564
= 1565 25
= 1564 1
+ 233 1535
+ 214 1568
+ 316 1550
+ 217 1570
= 1571 407
= 1570 1
+ 233 1534
+ 215 1574
+ 316 1549
+ 330 1576
= 1577 414
= 1576 1
+ 233 1533
+ 216 1580
+ 316 1548
+ 331 1582
= 1583 421
= 1582 1
+ 233 1532
+ 217 1586
+ 316 1547
+ 332 1588
= 1589 423
= 1588 1
+ 233 1531
+ 95 1592
+ 316 1546
+ 92 1594
= 1595 429
= 1594 1
+ 233 1530
+ 219 1598
+ 316 1545
+ 333 1600
= 1601 678
= 1600 1
+ 233 1529
+ 220 1604
+ 316 1544
+ 334 1606
= 1607 680
= 1606 1
+ 233 1528
+ 88 1610
+ 316 1543
+ 85 1612
= 1613 842
= 1612 1
+ 233 1527
+ 223 1616
+ 316 1542
+ 335 1618
= 1619 1186
= 1618 1
+ 233 1526
+ 227 1622
+ 316 1541
+ 336 1624
= 1625 1394
= 1624 1
+ 233 1525
+ 229 1628
+ 316 1540
+ 337 1630
= 1631 1396
+ 338 1
+ 316 1633
+ 338 1008
= 1634 1635
* 83 70
+ 1637 8
+ 1637 1
+ 5 1639
= 1638 1640
all 1641
spec 34 233 171
spec 1642 232 1643
spec 1636 240 1644
refl 1629
law 1646
subst 1632 1628 242 1645 1647
+ 316 1396
+ 337 1008
= 1649 1650
spec 1642 229 1643
spec 1651 1525 1652
subst 1627 1629 1295 1648 1653
refl 1623
law 1655
subst 1626 1622 1295 1654 1656
+ 316 1394
+ 336 1008
= 1658 1659
spec 1642 227 1643
spec 1660 1526 1661
subst 1621 1623 1296 1657 1662
refl 1617
law 1664
subst 1620 1616 1296 1663 1665
+ 316 1186
+ 335 1008
= 1667 1668
spec 1642 223 1643
spec 1669 1527 1670
subst 1615 1617 1297 1666 1671
refl 1611
law 1673
subst 1614 1610 1297 1672 1674
+ 316 842
+ 85 1008
= 1676 1677
spec 1642 88 1643
spec 1678 1528 1679
subst 1609 1611 1298 1675 1680
refl 1605
law 1682
subst 1608 1604 1298 1681 1683
+ 316 680
+ 334 1008
= 1685 1686
spec 1642 220 1643
spec 1687 1529 1688
subst 1603 1605 1299 1684 1689
refl 1599
law 1691
subst 1602 1598 1299 1690 1692
+ 316 678
+ 333 1008
= 1694 1695
spec 1642 219 1643
spec 1696 1530 1697
subst 1597 1599 1300 1693 1698
refl 1593
law 1700
subst 1596 1592 1300 1699 1701
+ 316 429
+ 92 1008
= 1703 1704
spec 1642 95 1643
spec 1705 1531 1706
subst 1591 1593 1301 1702 1707
refl 1587
law 1709
subst 1590 1586 1301 1708 1710
+ 316 423
+ 332 1008
= 1712 1713
spec 1642 217 1643
spec 1714 1532 1715
subst 1585 1587 1302 1711 1716
refl 1581
law 1718
subst 1584 1580 1302 1717 1719
+ 316 421
+ 331 1008
= 1721 1722
spec 1642 216 1643
spec 1723 1533 1724
subst 1579 1581 1303 1720 1725
refl 1575
law 1727
subst 1578 1574 1303 1726 1728
+ 316 414
+ 330 1008
= 1730 1731
spec 1642 215 1643
spec 1732 1534 1733
subst 1573 1575 1304 1729 1734
refl 1569
law 1736
subst 1572 1568 1304 1735 1737
+ 316 407
+ 217 1008
= 1739 1740
spec 1642 214 1643
spec 1741 1535 1742
subst 1567 1569 1305 1738 1743
refl 1563
law 1745
subst 1566 1562 1305 1744 1746
+ 316 25
+ 17 1008
= 1748 1749
spec 1642 5 1643
spec 1750 1536 1751
subst 1561 1563 1306 1747 1752
refl 1557
law 1754
subst 1560 1556 1306 1753 1755
spec 1642 1 1643
spec 1010 1537 1757
subst 1555 1557 1307 1756 1758
+ 288 311
+ 233 1760
+ 321 355
+ 316 1762
= 1763 1008
= 1762 1
+ 234 238
+ 232 1766
+ 229 1767
+ 227 1768
+ 223 1769
+ 88 1770
+ 220 1771
+ 219 1772
+ 95 1773
+ 217 1774
+ 216 1775
+ 215 1776
+ 214 1777
+ 5 1778
+ 1 1779
+ 235 1780
+ 339 365
+ 338 1782
+ 337 1783
+ 336 1784
+ 335 1785
+ 85 1786
+ 334 1787
+ 333 1788
+ 92 1789
+ 332 1790
+ 331 1791
+ 330 1792
+ 217 1793
+ 17 1794
+ 5 1795
+ 318 1796
= 1797 1
+ 235 1779
+ 1 1799
+ 318 1795
+ 5 1801
= 1802 8
= 1801 1
+ 235 1778
+ 5 1805
+ 318 1794
+ 17 1807
= 1808 25
= 1807 1
+ 235 1777
+ 214 1811
+ 318 1793
+ 217 1813
= 1814 407
= 1813 1
+ 235 1776
+ 215 1817
+ 318 1792
+ 330 1819
= 1820 414
= 1819 1
+ 235 1775
+ 216 1823
+ 318 1791
+ 331 1825
= 1826 421
= 1825 1
+ 235 1774
+ 217 1829
+ 318 1790
+ 332 1831
= 1832 423
= 1831 1
+ 235 1773
+ 95 1835
+ 318 1789
+ 92 1837
= 1838 429
= 1837 1
+ 235 1772
+ 219 1841
+ 318 1788
+ 333 1843
= 1844 678
= 1843 1
+ 235 1771
+ 220 1847
+ 318 1787
+ 334 1849
= 1850 680
= 1849 1
+ 235 1770
+ 88 1853
+ 318 1786
+ 85 1855
= 1856 842
= 1855 1
+ 235 1769
+ 223 1859
+ 318 1785
+ 335 1861
= 1862 1186
= 1861 1
+ 235 1768
+ 227 1865
+ 318 1784
+ 336 1867
= 1868 1394
= 1867 1
+ 235 1767
+ 229 1871
+ 318 1783
+ 337 1873
= 1874 1396
= 1873 1
+ 235 1766
+ 232 1877
+ 318 1782
+ 338 1879
= 1880 1633
+ 339 1
+ 318 1882
+ 318 1
+ 339 1884
= 1883 1885
* 72 684
* 83 1887
+ 1888 8
+ 1888 1
+ 5 1890
= 1889 1891
all 1892
spec 34 235 171
spec 1893 234 1894
spec 1886 238 1895
refl 1878
law 1897
subst 1881 1877 240 1896 1898
+ 318 1633
+ 338 1884
= 1900 1901
spec 1893 232 1894
spec 1902 1766 1903
subst 1876 1878 1525 1899 1904
refl 1872
law 1906
subst 1875 1871 1525 1905 1907
+ 318 1396
+ 337 1884
= 1909 1910
spec 1893 229 1894
spec 1911 1767 1912
subst 1870 1872 1526 1908 1913
refl 1866
law 1915
subst 1869 1865 1526 1914 1916
+ 318 1394
+ 336 1884
= 1918 1919
spec 1893 227 1894
spec 1920 1768 1921
subst 1864 1866 1527 1917 1922
refl 1860
law 1924
subst 1863 1859 1527 1923 1925
+ 318 1186
+ 335 1884
= 1927 1928
spec 1893 223 1894
spec 1929 1769 1930
subst 1858 1860 1528 1926 1931
refl 1854
law 1933
subst 1857 1853 1528 1932 1934
+ 318 842
+ 85 1884
= 1936 1937
spec 1893 88 1894
spec 1938 1770 1939
subst 1852 1854 1529 1935 1940
refl 1848
law 1942
subst 1851 1847 1529 1941 1943
+ 318 680
+ 334 1884
= 1945 1946
spec 1893 220 1894
spec 1947 1771 1948
subst 1846 1848 1530 1944 1949
refl 1842
law 1951
subst 1845 1841 1530 1950 1952
+ 318 678
+ 333 1884
= 1954 1955
spec 1893 219 1894
spec 1956 1772 1957
subst 1840 1842 1531 1953 1958
refl 1836
law 1960
subst 1839 1835 1531 1959 1961
+ 318 429
+ 92 1884
= 1963 1964
spec 1893 95 1894
spec 1965 1773 1966
subst 1834 1836 1532 1962 1967
refl 1830
law 1969
subst 1833 1829 1532 1968 1970
+ 318 423
+ 332 1884
= 1972 1973
spec 1893 217 1894
spec 1974 1774 1975
subst 1828 1830 1533 1971 1976
refl 1824
law 1978
subst 1827 1823 1533 1977 1979
+ 318 421
+ 331 1884
= 1981 1982
spec 1893 216 1894
spec 1983 1775 1984
subst 1822 1824 1534 1980 1985
refl 1818
law 1987
subst 1821 1817 1534 1986 1988
+ 318 414
+ 330 1884
= 1990 1991
spec 1893 215 1894
spec 1992 1776 1993
subst 1816 1818 1535 1989 1994
refl 1812
law 1996
subst 1815 1811 1535 1995 1997
+ 318 407
+ 217 1884
= 1999 2000
spec 1893 214 1894
spec 2001 1777 2002
subst 1810 1812 1536 1998 2003
refl 1806
law 2005
subst 1809 1805 1536 2004 2006
+ 318 25
+ 17 1884
= 2008 2009
spec 1893 5 1894
spec 2010 1778 2011
subst 1804 1806 1537 2007 2012
refl 1800
law 2014
subst 1803 1799 1537 2013 2015
+ 318 8
+ 5 1884
= 2017 2018
spec 1893 1 1894
spec 2019 1779 2020
subst 1798 1800 1538 2016 2021
+ 236 311
+ 235 2023
+ 320 355
+ 318 2025
= 2026 1884
= 2025 1
+ 236 310
+ 1 2029
+ 320 354
+ 5 2031
= 2032 8
= 2031 1
+ 236 309
+ 5 2035
+ 320 353
+ 17 2037
= 2038 25
= 2037 1
+ 236 308
+ 214 2041
+ 320 352
+ 217 2043
= 2044 407
= 2043 1
+ 236 307
+ 215 2047
+ 320 351
+ 330 2049
= 2050 414
= 2049 1
+ 236 306
+ 216 2053
+ 320 350
+ 331 2055
= 2056 421
= 2055 1
+ 236 305
+ 217 2059
+ 320 349
+ 332 2061
= 2062 423
= 2061 1
+ 236 304
+ 95 2065
+ 320 348
+ 92 2067
= 2068 429
= 2067 1
+ 236 303
+ 219 2071
+ 320 347
+ 333 2073
= 2074 678
= 2073 1
+ 236 302
+ 220 2077
+ 320 346
+ 334 2079
= 2080 680
= 2079 1
+ 236 301
+ 88 2083
+ 320 345
+ 85 2085
= 2086 842
= 2085 1
+ 236 300
+ 223 2089
+ 320 344
+ 335 2091
= 2092 1186
= 2091 1
+ 236 299
+ 227 2095
+ 320 343
+ 336 2097
= 2098 1394
= 2097 1
+ 236 298
+ 229 2101
+ 320 342
+ 337 2103
= 2104 1396
= 2103 1
+ 236 297
+ 232 2107
+ 320 341
+ 338 2109
= 2110 1633
+ 320 1882
+ 320 1
+ 339 2113
= 2112 2114
* 69 173
* 83 2116
+ 2117 8
+ 2117 1
+ 5 2119
= 2118 2120
all 2121
spec 34 236 171
spec 2122 234 2123
spec 2115 237 2124
refl 2108
law 2126
subst 2111 2107 1766 2125 2127
+ 320 1633
+ 338 2113
= 2129 2130
spec 2122 232 2123
spec 2131 297 2132
subst 2106 2108 1767 2128 2133
refl 2102
law 2135
subst 2105 2101 1767 2134 2136
+ 320 1396
+ 337 2113
= 2138 2139
spec 2122 229 2123
spec 2140 298 2141
subst 2100 2102 1768 2137 2142
refl 2096
law 2144
subst 2099 2095 1768 2143 2145
+ 320 1394
+ 336 2113
= 2147 2148
spec 2122 227 2123
spec 2149 299 2150
subst 2094 2096 1769 2146 2151
refl 2090
law 2153
subst 2093 2089 1769 2152 2154
+ 320 1186
+ 335 2113
= 2156 2157
spec 2122 223 2123
spec 2158 300 2159
subst 2088 2090 1770 2155 2160
refl 2084
law 2162
subst 2087 2083 1770 2161 2163
+ 320 842
+ 85 2113
= 2165 2166
spec 2122 88 2123
spec 2167 301 2168
subst 2082 2084 1771 2164 2169
refl 2078
law 2171
subst 2081 2077 1771 2170 2172
+ 320 680
+ 334 2113
= 2174 2175
spec 2122 220 2123
spec 2176 302 2177
subst 2076 2078 1772 2173 2178
refl 2072
law 2180
subst 2075 2071 1772 2179 2181
+ 320 678
+ 333 2113
= 2183 2184
spec 2122 219 2123
spec 2185 303 2186
subst 2070 2072 1773 2182 2187
refl 2066
law 2189
subst 2069 2065 1773 2188 2190
+ 320 429
+ 92 2113
= 2192 2193
spec 2122 95 2123
spec 2194 304 2195
subst 2064 2066 1774 2191 2196
refl 2060
law 2198
subst 2063 2059 1774 2197 2199
+ 320 423
+ 332 2113
= 2201 2202
spec 2122 217 2123
spec 2203 305 2204
subst 2058 2060 1775 2200 2205
refl 2054
law 2207
subst 2057 2053 1775 2206 2208
+ 320 421
+ 331 2113
= 2210 2211
spec 2122 216 2123
spec 2212 306 2213
subst 2052 2054 1776 2209 2214
refl 2048
law 2216
subst 2051 2047 1776 2215 2217
+ 320 414
+ 330 2113
= 2219 2220
spec 2122 215 2123
spec 2221 307 2222
subst 2046 2048 1777 2218 2223
refl 2042
law 2225
subst 2045 2041 1777 2224 2226
+ 320 407
+ 217 2113
= 2228 2229
spec 2122 214 2123
spec 2230 308 2231
subst 2040 2042 1778 2227 2232
refl 2036
law 2234
subst 2039 2035 1778 2233 2235
+ 320 25
+ 17 2113
= 2237 2238
spec 2122 5 2123
spec 2239 309 2240
subst 2034 2036 1779 2236 2241
refl 2030
law 2243
subst 2033 2029 1779 2242 2244
+ 320 8
+ 5 2113
= 2246 2247
spec 2122 1 2123
spec 2248 310 2249
subst 2028 2030 1780 2245 2250
refl 2024
law 2252
subst 2027 2023 1780 2251 2253
+ 321 1
+ 318 2113
= 2255 2256
+ 1888 5
+ 2258 1
= 2259 1889
all 2260
spec 23 235 171
spec 2261 236 2262
spec 2257 311 2263
subst 1765 2024 1781 2254 2264
subst 1765 1781 1538 2022 2265
refl 1761
law 2267
subst 1764 1760 1538 2266 2268
+ 322 1
+ 316 2255
= 2270 2271
+ 1637 5
+ 2273 1
= 2274 1638
all 2275
spec 23 233 171
spec 2276 288 2277
spec 2272 311 2278
subst 1524 1761 1539 2269 2279
subst 1524 1539 1307 1759 2280
refl 1520
law 2282
subst 1523 1519 1307 2281 2283
+ 323 1
+ 315 2270
= 2285 2286
+ 1402 5
+ 2288 1
= 2289 1403
all 2290
spec 23 231 171
spec 2291 289 2292
spec 2287 311 2293
subst 1294 1520 1308 2284 2294
subst 1294 1308 1112 1518 2295
refl 1290
law 2297
subst 1293 1289 1112 2296 2298
+ 324 1
+ 237 2285
= 2300 2301
+ 340 5
+ 2303 1
= 2304 1191
all 2305
spec 23 225 171
spec 2306 290 2307
spec 2302 311 2308
subst 1101 1290 1113 2299 2309
subst 1101 1113 936 1288 2310
refl 1097
law 2312
subst 1100 1096 936 2311 2313
+ 325 1
+ 233 2300
= 2315 2316
+ 316 5
+ 2318 1
= 2319 1007
all 2320
spec 23 222 171
spec 2321 291 2322
spec 2317 311 2323
subst 926 1097 937 2314 2324
subst 926 937 777 1095 2325
refl 922
law 2327
subst 925 921 777 2326 2328
+ 326 1
+ 88 2315
= 2330 2331
+ 85 5
+ 2333 1
= 2334 841
all 2335
spec 23 98 171
spec 2336 292 2337
spec 2332 311 2338
subst 768 922 778 2329 2339
subst 768 778 619 920 2340
refl 764
law 2342
subst 767 763 619 2341 2343
+ 327 1
+ 313 2330
= 2345 2346
+ 685 5
+ 2348 1
= 2349 686
all 2350
spec 23 221 171
spec 2351 293 2352
spec 2347 311 2353
subst 610 764 620 2344 2354
subst 610 620 493 762 2355
refl 606
law 2357
subst 609 605 493 2356 2358
+ 328 1
+ 221 2345
= 2360 2361
+ 313 5
+ 2363 1
= 2364 543
all 2365
spec 23 218 171
spec 2366 294 2367
spec 2362 311 2368
subst 486 606 494 2359 2369
subst 486 494 363 604 2370
refl 482
law 2372
subst 485 481 363 2371 2373
+ 329 1
+ 95 2360
= 2375 2376
+ 92 5
+ 2378 1
= 2379 428
all 2380
spec 23 123 171
spec 2381 295 2382
spec 2377 311 2383
subst 357 482 364 2374 2384
subst 357 364 262 480 2385
+ 296 150
+ 329 284
= 2388 2375
= 284 1
+ 229 297
+ 227 2391
+ 88 2392
+ 220 2393
+ 219 2394
+ 217 2395
+ 216 2396
+ 215 2397
+ 214 2398
+ 5 2399
+ 223 232
+ 95 2401
+ 1 2402
+ 2400 2403
+ 337 341
+ 336 2405
+ 85 2406
+ 334 2407
+ 333 2408
+ 332 2409
+ 331 2410
+ 330 2411
+ 217 2412
+ 17 2413
+ 335 338
+ 92 2415
+ 5 2416
+ 2414 2417
= 2418 1
+ 1 309
+ 5 2420
+ 99 8
+ 99 1
+ 5 2423
= 2422 2424
all 2425
spec 34 5 171
spec 2426 1 2427
spec 32 309 2428
+ 2399 2403
+ 5 2430
+ 2413 2417
+ 17 2432
= 2433 25
= 2432 1
+ 1 308
+ 214 2436
+ 217 8
+ 5 407
= 2438 2439
+ 332 8
+ 5 423
= 2441 2442
all 2443
spec 34 214 171
spec 2444 1 2445
spec 2440 308 2446
+ 2398 2403
+ 214 2448
+ 2412 2417
+ 217 2450
= 2451 407
= 2450 1
+ 1 307
+ 215 2454
+ 330 8
+ 5 414
= 2456 2457
* 123 684
+ 2459 8
+ 2459 1
+ 5 2461
= 2460 2462
all 2463
spec 34 215 171
spec 2464 1 2465
spec 2458 307 2466
+ 2397 2403
+ 215 2468
+ 2411 2417
+ 330 2470
= 2471 414
= 2470 1
+ 1 306
+ 216 2474
+ 331 8
+ 5 421
= 2476 2477
* 95 173
+ 2479 8
+ 2479 1
+ 5 2481
= 2480 2482
all 2483
spec 34 216 171
spec 2484 1 2485
spec 2478 306 2486
+ 2396 2403
+ 216 2488
+ 2410 2417
+ 331 2490
= 2491 421
= 2490 1
+ 1 305
+ 217 2494
* 95 684
+ 2496 8
+ 2496 1
+ 5 2498
= 2497 2499
all 2500
spec 34 217 171
spec 2501 1 2502
spec 2443 305 2503
+ 2395 2403
+ 217 2505
+ 2409 2417
+ 332 2507
= 2508 423
= 2507 1
+ 95 303
+ 1 2511
+ 219 2512
+ 92 347
+ 5 2514
+ 333 2515
= 2516 1
+ 219 2511
+ 1 2518
+ 333 2514
+ 5 2520
= 2521 8
+ 333 429
+ 92 678
= 2523 2524
* 98 684
+ 2526 8
+ 2526 1
+ 5 2528
= 2527 2529
all 2530
spec 34 219 171
spec 2531 95 2532
spec 2525 303 2533
refl 2519
law 2535
subst 2522 2518 305 2534 2536
+ 333 8
+ 5 678
= 2538 2539
spec 2531 1 2532
spec 2540 2511 2541
subst 2517 2519 2494 2537 2542
+ 2394 2403
+ 219 2544
+ 2408 2417
+ 333 2546
= 2547 678
= 2546 1
+ 95 302
+ 1 2550
+ 220 2551
+ 92 346
+ 5 2553
+ 334 2554
= 2555 1
+ 220 2550
+ 1 2557
+ 334 2553
+ 5 2559
= 2560 8
+ 334 429
+ 92 680
= 2562 2563
* 88 173
+ 2565 8
+ 2565 1
+ 5 2567
= 2566 2568
all 2569
spec 34 220 171
spec 2570 95 2571
spec 2564 302 2572
refl 2558
law 2574
subst 2561 2557 2511 2573 2575
+ 334 8
+ 5 680
= 2577 2578
spec 2570 1 2571
spec 2579 2550 2580
subst 2556 2558 2512 2576 2581
+ 2393 2403
+ 220 2583
+ 2407 2417
+ 334 2585
= 2586 680
= 2585 1
+ 95 301
+ 1 2589
+ 88 2590
+ 92 345
+ 5 2592
+ 85 2593
= 2594 1
+ 88 2589
+ 1 2596
+ 85 2592
+ 5 2598
= 2599 8
+ 85 429
+ 92 842
= 2601 2602
+ 78 8
+ 78 1
+ 5 2605
= 2604 2606
all 2607
spec 34 88 171
spec 2608 95 2609
spec 2603 301 2610
refl 2597
law 2612
subst 2600 2596 2550 2611 2613
spec 2608 1 2609
spec 844 2589 2615
subst 2595 2597 2551 2614 2616
+ 2392 2403
+ 88 2618
+ 2406 2417
+ 85 2620
= 2621 842
= 2620 1
+ 223 299
+ 95 2624
+ 1 2625
+ 227 2626
+ 335 343
+ 92 2628
+ 5 2629
+ 336 2630
= 2631 1
+ 227 2625
+ 1 2633
+ 336 2629
+ 5 2635
= 2636 8
= 2635 1
+ 227 2624
+ 95 2639
+ 336 2628
+ 92 2641
= 2642 429
+ 336 1186
+ 335 1394
= 2644 2645
* 76 1887
+ 2647 8
+ 2647 1
+ 5 2649
= 2648 2650
all 2651
spec 34 227 171
spec 2652 223 2653
spec 2646 299 2654
refl 2640
law 2656
subst 2643 2639 301 2655 2657
+ 336 429
+ 92 1394
= 2659 2660
spec 2652 95 2653
spec 2661 2624 2662
subst 2638 2640 2589 2658 2663
refl 2634
law 2665
subst 2637 2633 2589 2664 2666
+ 336 8
+ 5 1394
= 2668 2669
spec 2652 1 2653
spec 2670 2625 2671
subst 2632 2634 2590 2667 2672
+ 2391 2403
+ 227 2674
+ 2405 2417
+ 336 2676
= 2677 1394
= 2676 1
+ 223 298
+ 95 2680
+ 1 2681
+ 229 2682
+ 335 342
+ 92 2684
+ 5 2685
+ 337 2686
= 2687 1
+ 229 2681
+ 1 2689
+ 337 2685
+ 5 2691
= 2692 8
= 2691 1
+ 229 2680
+ 95 2695
+ 337 2684
+ 92 2697
= 2698 429
+ 337 1186
+ 335 1396
= 2700 2701
* 76 2116
+ 2703 8
+ 2703 1
+ 5 2705
= 2704 2706
all 2707
spec 34 229 171
spec 2708 223 2709
spec 2702 298 2710
refl 2696
law 2712
subst 2699 2695 2624 2711 2713
+ 337 429
+ 92 1396
= 2715 2716
spec 2708 95 2709
spec 2717 2680 2718
subst 2694 2696 2625 2714 2719
refl 2690
law 2721
subst 2693 2689 2625 2720 2722
+ 337 8
+ 5 1396
= 2724 2725
spec 2708 1 2709
spec 2726 2681 2727
subst 2688 2690 2626 2723 2728
+ 297 2403
+ 229 2730
+ 341 2417
+ 337 2732
= 2733 1396
= 2732 1
+ 232 237
+ 223 2736
+ 95 2737
+ 1 2738
+ 234 2739
+ 338 340
+ 335 2741
+ 92 2742
+ 5 2743
+ 339 2744
= 2745 1
+ 234 2738
+ 1 2747
+ 339 2743
+ 5 2749
= 2750 8
= 2749 1
+ 234 2737
+ 95 2753
+ 339 2742
+ 92 2755
= 2756 429
= 2755 1
+ 234 2736
+ 223 2759
+ 339 2741
+ 335 2761
= 2762 1186
+ 339 1633
+ 338 1882
= 2764 2765
* 83 314
+ 2767 8
+ 2767 1
+ 5 2769
= 2768 2770
all 2771
spec 34 234 171
spec 2772 232 2773
spec 2766 237 2774
refl 2760
law 2776
subst 2763 2759 298 2775 2777
+ 339 1186
+ 335 1882
= 2779 2780
spec 2772 223 2773
spec 2781 2736 2782
subst 2758 2760 2680 2778 2783
refl 2754
law 2785
subst 2757 2753 2680 2784 2786
+ 339 429
+ 92 1882
= 2788 2789
spec 2772 95 2773
spec 2790 2737 2791
subst 2752 2754 2681 2787 2792
refl 2748
law 2794
subst 2751 2747 2681 2793 2795
+ 339 8
+ 5 1882
= 2797 2798
spec 2772 1 2773
spec 2799 2738 2800
subst 2746 2748 2682 2796 2801
+ 237 2403
+ 234 2803
+ 340 2417
+ 339 2805
= 2806 1882
= 2805 1
+ 237 2402
+ 1 2809
+ 340 2416
+ 5 2811
= 2812 8
= 2811 1
+ 237 2401
+ 95 2815
+ 340 2415
+ 92 2817
= 2818 429
= 2817 1
+ 237 232
+ 223 2821
+ 340 338
+ 335 2823
= 2824 1186
+ 1 340
= 1192 2826
spec 15 237 171
spec 2827 232 2828
refl 2822
law 2830
subst 2825 2821 2736 2829 2831
+ 340 1186
+ 335 1192
= 2833 2834
* 83 1401
+ 2836 8
+ 2836 1
+ 5 2838
= 2837 2839
all 2840
spec 34 237 171
spec 2841 223 2842
spec 2835 232 2843
subst 2820 2822 2737 2832 2844
refl 2816
law 2846
subst 2819 2815 2737 2845 2847
+ 340 429
+ 92 1192
= 2849 2850
spec 2841 95 2842
spec 2851 2401 2852
subst 2814 2816 2738 2848 2853
refl 2810
law 2855
subst 2813 2809 2738 2854 2856
spec 2841 1 2842
spec 1194 2402 2858
subst 2808 2810 2739 2857 2859
refl 2804
law 2861
subst 2807 2803 2739 2860 2862
+ 341 1
+ 339 1192
= 2864 2865
+ 2767 5
+ 2867 1
= 2868 2768
all 2869
spec 23 234 171
spec 2870 237 2871
spec 2866 2403 2872
subst 2735 2804 2740 2863 2873
subst 2735 2740 2682 2802 2874
refl 2731
law 2876
subst 2734 2730 2682 2875 2877
+ 2405 1
+ 337 2864
= 2879 2880
+ 2703 5
+ 2882 1
= 2883 2704
all 2884
spec 23 229 171
spec 2885 297 2886
spec 2881 2403 2887
subst 2679 2731 2683 2878 2888
subst 2679 2683 2626 2729 2889
refl 2675
law 2891
subst 2678 2674 2626 2890 2892
+ 2406 1
+ 336 2879
= 2894 2895
+ 2647 5
+ 2897 1
= 2898 2648
all 2899
spec 23 227 171
spec 2900 2391 2901
spec 2896 2403 2902
subst 2623 2675 2627 2893 2903
subst 2623 2627 2590 2673 2904
refl 2619
law 2906
subst 2622 2618 2590 2905 2907
+ 2407 1
+ 85 2894
= 2909 2910
+ 78 5
+ 2912 1
= 2913 2604
all 2914
spec 23 88 171
spec 2915 2392 2916
spec 2911 2403 2917
subst 2588 2619 2591 2908 2918
subst 2588 2591 2551 2617 2919
refl 2584
law 2921
subst 2587 2583 2551 2920 2922
+ 2408 1
+ 334 2909
= 2924 2925
+ 2565 5
+ 2927 1
= 2928 2566
all 2929
spec 23 220 171
spec 2930 2393 2931
spec 2926 2403 2932
subst 2549 2584 2552 2923 2933
subst 2549 2552 2512 2582 2934
refl 2545
law 2936
subst 2548 2544 2512 2935 2937
+ 2409 1
+ 333 2924
= 2939 2940
+ 2526 5
+ 2942 1
= 2943 2527
all 2944
spec 23 219 171
spec 2945 2394 2946
spec 2941 2403 2947
subst 2510 2545 2513 2938 2948
subst 2510 2513 2494 2543 2949
refl 2506
law 2951
subst 2509 2505 2494 2950 2952
+ 2410 1
+ 332 2939
= 2954 2955
+ 2496 5
+ 2957 1
= 2958 2497
all 2959
spec 23 217 171
spec 2960 2395 2961
spec 2956 2403 2962
subst 2493 2506 2495 2953 2963
subst 2493 2495 2474 2504 2964
refl 2489
law 2966
subst 2492 2488 2474 2965 2967
+ 2411 1
+ 331 2954
= 2969 2970
+ 2479 5
+ 2972 1
= 2973 2480
all 2974
spec 23 216 171
spec 2975 2396 2976
spec 2971 2403 2977
subst 2473 2489 2475 2968 2978
subst 2473 2475 2454 2487 2979
refl 2469
law 2981
subst 2472 2468 2454 2980 2982
+ 2412 1
+ 330 2969
= 2984 2985
+ 2459 5
+ 2987 1
= 2988 2460
all 2989
spec 23 215 171
spec 2990 2397 2991
spec 2986 2403 2992
subst 2453 2469 2455 2983 2993
subst 2453 2455 2436 2467 2994
refl 2449
law 2996
subst 2452 2448 2436 2995 2997
+ 2413 1
+ 217 2984
= 2999 3000
+ 332 5
+ 3002 1
= 3003 2441
all 3004
spec 23 214 171
spec 3005 2398 3006
spec 3001 2403 3007
subst 2435 2449 2437 2998 3008
subst 2435 2437 2420 2447 3009
refl 2431
law 3011
subst 2434 2430 2420 3010 3012
+ 2414 1
+ 17 2999
= 3014 3015
+ 99 5
+ 3017 1
= 3018 2422
all 3019
spec 23 5 171
spec 3020 2399 3021
spec 3016 2403 3022
subst 2419 2431 2421 3013 3023
subst 2419 2421 311 2429 3024
+ 2400 149
+ 2414 283
= 3027 3014
= 283 1
+ 1 2401
+ 3030 95
+ 5 2415
+ 3032 92
= 3033 1
+ 2401 95
+ 1 3035
+ 2415 92
+ 5 3037
= 3038 8
= 3037 1
+ 95 232
+ 223 3041
+ 335 429
+ 92 1186
= 3043 3044
* 76 70
+ 3046 8
+ 3046 1
+ 5 3048
= 3047 3049
all 3050
spec 34 223 171
spec 3051 95 3052
spec 3045 232 3053
+ 232 95
+ 223 3055
+ 338 92
+ 335 3057
= 3058 1186
+ 1 338
= 1633 3060
spec 15 232 171
spec 3061 95 3062
refl 3056
law 3064
subst 3059 3055 3041 3063 3065
+ 2415 1
+ 335 1633
= 3067 3068
+ 3046 5
+ 3070 1
= 3071 3047
all 3072
spec 23 223 171
spec 3073 232 3074
spec 3069 95 3075
subst 3040 3056 3042 3066 3076
subst 3040 3042 2402 3054 3077
refl 3036
law 3079
subst 3039 3035 2402 3078 3080
+ 3032 1
+ 5 3067
= 3082 3083
spec 23 1 171
spec 22 2401 3085
spec 3084 95 3086
subst 3034 3036 2403 3081 3087
+ 1 92
= 283 3089
= 282 1
+ 2401 1
+ 2415 5
= 3093 1
+ 1 232
+ 223 3095
+ 335 8
+ 5 1186
= 3097 3098
spec 3051 1 3052
spec 3099 232 3100
+ 232 1
+ 223 3102
+ 338 5
+ 335 3104
= 3105 1186
spec 3061 1 3062
refl 3103
law 3108
subst 3106 3102 3095 3107 3109
spec 3069 1 3075
subst 3094 3103 3096 3110 3111
subst 3094 3096 3030 3101 3112
= 282 13
= 281 1
+ 232 223
spec 3061 223 3062
+ 232 146
+ 338 111
= 3119 1633
* 73 1
* 1 73
= 3121 3122
spec 47 83 171
spec 3123 85 3124
refl 3118
law 3126
subst 3120 146 223 3125 3127
+ 1 111
= 281 3129
* 83 1
* 1 83
= 3131 3132
spec 47 76 171
spec 3133 78 3134
refl 147
law 3136
subst 3130 145 232 3135 3137
subst 3115 3118 3116 3128 3138
subst 3115 3116 2401 3117 3139
refl 148
law 3141
subst 3114 147 2401 3140 3142
subst 3091 3092 3030 3113 3143
refl 149
law 3145
subst 3090 148 3030 3144 3146
subst 3029 3031 2403 3088 3147
refl 3026
law 3149
subst 3028 149 2403 3148 3150
+ 1 283
= 284 3152
= 279 1
+ 216 88
+ 215 3155
+ 5 3156
+ 220 2392
+ 219 3158
+ 217 3159
+ 214 3160
+ 3157 3161
+ 331 85
+ 330 3163
+ 17 3164
+ 334 2406
+ 333 3166
+ 332 3167
+ 217 3168
+ 3165 3169
= 3170 1
+ 3156 3161
+ 5 3172
+ 3164 3169
+ 17 3174
= 3175 25
= 3174 1
+ 214 2397
+ 215 3178
+ 330 407
+ 217 414
= 3180 3181
spec 2464 214 2465
spec 3182 2397 3183
+ 3155 3161
+ 215 3185
+ 3163 3169
+ 330 3187
= 3188 414
= 3187 1
+ 214 2396
+ 216 3191
+ 331 407
+ 217 421
= 3193 3194
spec 2484 214 2485
spec 3195 2396 3196
+ 88 3161
+ 216 3198
+ 85 3169
+ 331 3200
= 3201 421
= 3200 1
+ 88 3160
+ 214 3204
+ 85 3168
+ 217 3206
= 3207 407
= 3206 1
+ 88 3159
+ 217 3210
+ 85 3167
+ 332 3212
= 3213 423
= 3212 1
+ 88 3158
+ 219 3216
+ 85 3166
+ 333 3218
= 3219 678
+ 85 680
+ 334 842
= 3221 3222
spec 2608 220 2609
spec 3223 2392 3224
refl 3217
law 3226
subst 3220 3216 2394 3225 3227
+ 85 678
+ 333 842
= 3229 3230
spec 2608 219 2609
spec 3231 3158 3232
subst 3215 3217 2395 3228 3233
refl 3211
law 3235
subst 3214 3210 2395 3234 3236
+ 85 423
+ 332 842
= 3238 3239
spec 2608 217 2609
spec 3240 3159 3241
subst 3209 3211 2396 3237 3242
refl 3205
law 3244
subst 3208 3204 2396 3243 3245
+ 85 407
+ 217 842
= 3247 3248
spec 2608 214 2609
spec 3249 3160 3250
subst 3203 3205 3191 3246 3251
refl 3199
law 3253
subst 3202 3198 3191 3252 3254
+ 3163 1
+ 331 842
= 3256 3257
spec 2975 88 2976
spec 3258 3161 3259
subst 3190 3199 3192 3255 3260
subst 3190 3192 3178 3197 3261
refl 3186
law 3263
subst 3189 3185 3178 3262 3264
+ 3164 1
+ 330 3256
= 3266 3267
spec 2990 3155 2991
spec 3268 3161 3269
subst 3177 3186 3179 3265 3270
subst 3177 3179 2399 3184 3271
refl 3173
law 3273
subst 3176 3172 2399 3272 3274
+ 3165 1
+ 17 3266
= 3276 3277
spec 3020 3156 3021
spec 3278 3161 3279
subst 3171 3173 2400 3275 3280
+ 3157 143
+ 3165 278
= 3283 3276
= 278 1
+ 227 237
+ 219 3286
+ 217 3287
+ 229 234
+ 220 3289
+ 214 3290
+ 3288 3291
+ 336 340
+ 333 3293
+ 332 3294
+ 337 339
+ 334 3296
+ 217 3297
+ 3295 3298
= 3299 1
+ 214 3159
+ 217 3301
+ 332 407
+ 217 423
= 3303 3304
spec 2501 214 2502
spec 3305 3159 3306
+ 3287 3291
+ 217 3308
+ 3294 3298
+ 332 3310
= 3311 423
= 3310 1
+ 214 3158
+ 219 3314
+ 333 407
+ 217 678
= 3316 3317
spec 2531 214 2532
spec 3318 3158 3319
+ 3286 3291
+ 219 3321
+ 3293 3298
+ 333 3323
= 3324 678
= 3323 1
+ 220 2391
+ 214 3327
+ 227 3328
+ 334 2405
+ 217 3330
+ 336 3331
= 3332 1
+ 227 3327
+ 214 3334
+ 336 3330
+ 217 3336
= 3337 407
+ 336 680
+ 334 1394
= 3339 3340
spec 2652 220 2653
spec 3341 2391 3342
refl 3335
law 3344
subst 3338 3334 3158 3343 3345
+ 336 407
+ 217 1394
= 3347 3348
spec 2652 214 2653
spec 3349 3327 3350
subst 3333 3335 3314 3346 3351
+ 237 3291
+ 227 3353
+ 340 3298
+ 336 3355
= 3356 1394
= 3355 1
+ 237 3290
+ 214 3359
+ 340 3297
+ 217 3361
= 3362 407
= 3361 1
+ 237 3289
+ 220 3365
+ 340 3296
+ 334 3367
= 3368 680
= 3367 1
+ 237 234
+ 229 3371
+ 340 339
+ 337 3373
= 3374 1396
spec 2827 234 2828
refl 3372
law 3377
subst 3375 3371 297 3376 3378
+ 340 1396
+ 337 1192
= 3380 3381
spec 2841 229 2842
spec 3382 234 3383
subst 3370 3372 2391 3379 3384
refl 3366
law 3386
subst 3369 3365 2391 3385 3387
+ 340 680
+ 334 1192
= 3389 3390
spec 2841 220 2842
spec 3391 3289 3392
subst 3364 3366 3327 3388 3393
refl 3360
law 3395
subst 3363 3359 3327 3394 3396
+ 340 407
+ 217 1192
= 3398 3399
spec 2841 214 2842
spec 3400 3290 3401
subst 3358 3360 3328 3397 3402
refl 3354
law 3404
subst 3357 3353 3328 3403 3405
+ 3293 1
+ 336 1192
= 3407 3408
spec 2900 237 2901
spec 3409 3291 3410
subst 3326 3354 3329 3406 3411
subst 3326 3329 3314 3352 3412
refl 3322
law 3414
subst 3325 3321 3314 3413 3415
+ 3294 1
+ 333 3407
= 3417 3418
spec 2945 3286 2946
spec 3419 3291 3420
subst 3313 3322 3315 3416 3421
subst 3313 3315 3301 3320 3422
refl 3309
law 3424
subst 3312 3308 3301 3423 3425
+ 3295 1
+ 332 3417
= 3427 3428
spec 2960 3287 2961
spec 3429 3291 3430
subst 3300 3309 3302 3426 3431
subst 3300 3302 3161 3307 3432
+ 3288 142
+ 3295 277
= 3435 3427
= 277 1
* 85 70
+ 3438 335
+ 90 3439
+ 17 3440
* 72 3441
* 78 72
+ 3443 3046
+ 98 3444
+ 99 3445
* 69 3446
= 3447 1
* 72 3440
+ 101 3449
* 69 3445
+ 100 3451
= 3452 1
+ 214 3449
+ 217 3451
= 3455 407
= 3451 1
* 72 3439
+ 91 3458
* 69 3444
+ 185 3460
= 3461 1
+ 220 3458
+ 334 3460
= 3464 680
= 3460 1
* 72 3438
* 72 335
+ 3467 3468
* 69 3443
* 69 3046
+ 3470 3471
= 3472 1
+ 229 3468
+ 337 3471
= 3475 1396
= 3471 1
* 78 74
* 76 71
* 76 1
= 3479 3480
* 69 1
* 1 69
= 3482 3483
spec 47 72 171
spec 3484 73 3485
refl 3478
law 3487
subst 3481 74 224 3486 3488
* 3443 73
* 76 69
* 3491 1
* 76 3482
= 3492 3493
* 83 5
* 3495 1
* 83 40
= 3496 3497
all 3498
spec 67 78 171
spec 3499 72 3500
spec 3494 73 3501
* 200 73
* 69 76
* 3504 70
* 1 70
= 3505 3506
spec 3484 78 3485
refl 3503
law 3509
subst 3507 200 3443 3508 3510
= 1 3505
* 3504 1
* 69 3480
= 3513 3514
* 173 5
* 3516 1
* 173 40
= 3517 3518
all 3519
spec 67 72 171
spec 3520 78 3521
spec 3515 73 3522
subst 3512 3503 3468 3523 3510
subst 3477 3503 3490 3511 3524
subst 3477 3490 3478 3502 3525
subst 3477 3478 234 3489 3526
refl 3474
law 3528
subst 3476 3468 234 3527 3529
+ 1 3471
= 3472 3531
= 3470 1
* 85 80
* 78 178
* 78 1
= 3535 3536
spec 3484 70 3485
refl 3534
law 3539
subst 3537 80 228 3538 3540
* 85 72
* 3542 70
* 78 69
* 3544 1
* 78 3482
= 3545 3546
* 76 5
* 3548 1
* 76 40
= 3549 3550
all 3551
spec 67 85 171
spec 3552 72 3553
spec 3547 70 3554
* 72 85
* 3556 70
* 69 78
* 3558 72
* 1 72
= 3559 3560
spec 3484 85 3485
refl 3557
law 3563
subst 3561 3556 3542 3562 3564
= 1 3559
* 3558 1
* 69 3536
= 3567 3568
spec 3520 85 3521
spec 3569 70 3570
subst 3566 3557 3467 3571 3564
subst 3533 3557 3543 3565 3572
subst 3533 3543 3534 3555 3573
subst 3533 3534 229 3541 3574
refl 3469
law 3576
subst 3532 3467 229 3575 3577
subst 3473 3474 3289 3530 3578
+ 3443 1
* 69 3580
+ 3470 3482
= 3581 3582
* 173 8
* 173 1
+ 3516 3585
= 3584 3586
all 3587
spec 55 72 171
spec 3588 3438 3589
spec 3583 335 3590
subst 3466 3469 3289 3579 3591
refl 3463
law 3593
subst 3465 3458 3289 3592 3594
+ 1 3460
= 3461 3596
spec 3484 90 3485
refl 3459
law 3599
subst 3597 91 220 3598 3600
subst 3462 3463 3290 3595 3601
+ 98 1
* 69 3603
+ 185 3482
= 3604 3605
spec 3588 90 3589
spec 3606 3439 3607
subst 3457 3459 3290 3602 3608
refl 3454
law 3610
subst 3456 3449 3290 3609 3611
+ 1 3451
= 3452 3613
spec 3484 17 3485
refl 3450
law 3616
subst 3614 101 214 3615 3617
subst 3453 3454 3291 3612 3618
* 69 2423
+ 100 3482
= 3620 3621
spec 3588 17 3589
spec 3622 3440 3623
subst 3448 3450 3291 3619 3624
= 277 3482
= 203 1
+ 17 3439
+ 3628 90
+ 99 3444
+ 3630 98
= 3631 1
+ 3439 90
+ 17 3633
+ 3444 98
+ 99 3635
= 3636 2423
= 3635 1
+ 90 335
+ 3438 3639
+ 3443 3603
+ 98 3580
= 3641 3642
+ 3491 8
+ 3491 1
+ 5 3645
= 3644 3646
all 3647
spec 34 3438 171
spec 3648 90 3649
spec 3643 335 3650
+ 335 90
+ 3438 3652
+ 3046 98
+ 3443 3654
= 3655 3580
+ 1 3046
= 3048 3657
spec 15 335 171
spec 3658 90 3659
refl 3653
law 3661
subst 3656 3652 3639 3660 3662
+ 3444 1
+ 3443 3048
= 3664 3665
+ 3491 5
+ 3667 1
= 3668 3644
all 3669
spec 23 3438 171
spec 3670 335 3671
spec 3666 90 3672
subst 3638 3653 3640 3663 3673
subst 3638 3640 3440 3651 3674
refl 3634
law 3676
subst 3637 3633 3440 3675 3677
+ 3630 1
+ 99 3664
= 3679 3680
+ 123 5
+ 3682 1
+ 123 8
= 3683 3684
all 3685
spec 23 17 171
spec 3686 3439 3687
spec 3681 90 3688
subst 3632 3634 3441 3678 3689
+ 1 98
= 203 3691
= 202 1
+ 3439 17
+ 3444 99
= 3695 1
+ 17 335
+ 3438 3697
+ 3443 2423
+ 99 3580
= 3699 3700
spec 3648 17 3649
spec 3701 335 3702
+ 335 17
+ 3438 3704
+ 3046 99
+ 3443 3706
= 3707 3580
spec 3658 17 3659
refl 3705
law 3710
subst 3708 3704 3697 3709 3711
spec 3666 17 3672
subst 3696 3705 3698 3712 3713
subst 3696 3698 3628 3703 3714
+ 1 99
= 202 3716
= 201 1
+ 335 3438
spec 3658 3438 3659
+ 335 112
+ 3046 200
= 3722 3048
* 72 1
= 3724 3560
spec 47 70 171
spec 3725 85 3726
refl 3721
law 3728
subst 3723 112 3438 3727 3729
+ 1 200
= 201 3731
* 70 1
= 3733 3506
spec 47 73 171
spec 3734 78 3735
refl 113
law 3737
subst 3732 111 335 3736 3738
subst 3718 3721 3719 3730 3739
subst 3718 3719 3439 3720 3740
refl 114
law 3742
subst 3717 113 3439 3741 3743
subst 3693 3694 3628 3715 3744
refl 115
law 3746
subst 3692 114 3628 3745 3747
subst 3627 3629 3441 3690 3748
refl 142
law 3750
subst 3626 115 3441 3749 3751
subst 3437 3442 3291 3625 3752
refl 3434
law 3754
subst 3436 142 3291 3753 3755
+ 1 277
= 278 3757
= 276 1
* 85 73
* 78 70
+ 3760 3761
+ 92 3762
+ 99 3763
* 69 3764
* 76 72
+ 3761 3766
+ 90 3767
+ 123 3768
* 173 3769
= 3770 1
* 69 3763
+ 100 3772
* 173 3768
+ 190 3774
= 3775 1
+ 217 3772
+ 332 3774
= 3778 423
= 3774 1
* 69 3762
+ 93 3781
* 173 3767
+ 186 3783
= 3784 1
+ 219 3781
+ 333 3783
= 3787 678
= 3783 1
* 69 3760
* 69 3761
+ 3790 3791
* 173 3761
* 173 3766
+ 3793 3794
= 3795 1
+ 227 3791
+ 336 3794
= 3798 1394
= 3794 1
* 78 71
* 76 174
= 3802 3480
* 1 173
= 3585 3804
spec 47 69 171
spec 3805 70 3806
refl 3801
law 3808
subst 3803 71 230 3807 3809
* 3544 70
* 76 173
* 3812 1
* 76 3585
= 3813 3814
spec 3499 69 3500
spec 3815 70 3816
* 3558 70
* 173 76
* 3819 72
= 3820 3560
spec 3805 78 3806
refl 3818
law 3823
subst 3821 3558 3544 3822 3824
= 1 3820
* 3819 1
* 173 3480
= 3827 3828
* 684 5
* 3830 1
* 684 40
= 3831 3832
all 3833
spec 67 69 171
spec 3834 78 3835
spec 3829 70 3836
subst 3826 3818 3791 3837 3824
subst 3800 3818 3811 3825 3838
subst 3800 3811 3801 3817 3839
subst 3800 3801 237 3810 3840
refl 3797
law 3842
subst 3799 3791 237 3841 3843
+ 1 3794
= 3795 3845
= 3793 1
* 85 81
* 78 179
= 3849 3536
spec 3805 73 3806
refl 3848
law 3852
subst 3850 81 226 3851 3853
* 85 69
* 3855 73
* 78 173
* 3857 1
* 78 3585
= 3858 3859
spec 3552 69 3553
spec 3860 73 3861
* 69 85
* 3863 73
* 173 78
* 3865 70
= 3866 3506
spec 3805 85 3806
refl 3864
law 3869
subst 3867 3863 3855 3868 3870
= 1 3866
* 3865 1
* 173 3536
= 3873 3874
spec 3834 85 3835
spec 3875 73 3876
subst 3872 3864 3790 3877 3870
subst 3847 3864 3856 3871 3878
subst 3847 3856 3848 3862 3879
subst 3847 3848 227 3854 3880
refl 3792
law 3882
subst 3846 3790 227 3881 3883
subst 3796 3797 3286 3844 3884
+ 3761 1
* 173 3886
+ 3793 3585
= 3887 3888
* 684 8
* 684 1
+ 3830 3891
= 3890 3892
all 3893
spec 55 69 171
spec 3894 3760 3895
spec 3889 3761 3896
subst 3789 3792 3286 3885 3897
refl 3786
law 3899
subst 3788 3781 3286 3898 3900
+ 1 3783
= 3784 3902
spec 3805 92 3806
refl 3782
law 3905
subst 3903 93 219 3904 3906
subst 3785 3786 3287 3901 3907
+ 90 1
* 173 3909
+ 186 3585
= 3910 3911
spec 3894 92 3895
spec 3912 3762 3913
subst 3780 3782 3287 3908 3914
refl 3777
law 3916
subst 3779 3772 3287 3915 3917
+ 1 3774
= 3775 3919
spec 3805 99 3806
refl 3773
law 3922
subst 3920 100 217 3921 3923
subst 3776 3777 3288 3918 3924
+ 123 1
* 173 3926
+ 190 3585
= 3927 3928
spec 3894 99 3895
spec 3929 3763 3930
subst 3771 3773 3288 3925 3931
= 276 3585
= 197 1
+ 99 3762
+ 3935 92
+ 123 3767
+ 3937 90
= 3938 1
+ 3762 92
+ 99 3940
+ 3767 90
+ 123 3942
= 3943 3926
= 3942 1
+ 92 3761
+ 3760 3946
+ 3761 3909
+ 90 3886
= 3948 3949
+ 3766 8
+ 3766 1
+ 5 3952
= 3951 3953
all 3954
spec 34 3760 171
spec 3955 92 3956
spec 3950 3761 3957
+ 3761 92
+ 3760 3959
+ 3766 90
+ 3761 3961
= 3962 3886
+ 1 3766
= 3952 3964
spec 15 3761 171
spec 3965 92 3966
refl 3960
law 3968
subst 3963 3959 3946 3967 3969
+ 3767 1
+ 3761 3952
= 3971 3972
+ 3766 5
+ 3974 1
= 3975 3951
all 3976
spec 23 3760 171
spec 3977 3761 3978
spec 3973 92 3979
subst 3945 3960 3947 3970 3980
subst 3945 3947 3763 3958 3981
refl 3941
law 3983
subst 3944 3940 3763 3982 3984
+ 3937 1
+ 123 3971
= 3986 3987
+ 95 5
+ 3989 1
= 3990 475
all 3991
spec 23 99 171
spec 3992 3762 3993
spec 3988 92 3994
subst 3939 3941 3764 3985 3995
+ 1 90
= 197 3997
= 196 1
+ 3762 99
+ 3767 123
= 4001 1
+ 99 3761
+ 3760 4003
+ 3761 3926
+ 123 3886
= 4005 4006
spec 3955 99 3956
spec 4007 3761 4008
+ 3761 99
+ 3760 4010
+ 3766 123
+ 3761 4012
= 4013 3886
spec 3965 99 3966
refl 4011
law 4016
subst 4014 4010 4003 4015 4017
spec 3973 99 3979
subst 4002 4011 4004 4018 4019
subst 4002 4004 3935 4009 4020
+ 1 123
= 196 4022
= 195 1
+ 3761 3760
spec 3965 3760 3966
+ 3761 106
+ 3766 105
= 4028 3952
spec 3734 85 3735
refl 4027
law 4031
subst 4029 106 3760 4030 4032
+ 1 105
= 195 4034
spec 3725 78 3726
refl 107
law 4037
subst 4035 105 3761 4036 4038
subst 4024 4027 4025 4033 4039
subst 4024 4025 3762 4026 4040
refl 108
law 4042
subst 4023 107 3762 4041 4043
subst 3999 4000 3935 4021 4044
refl 109
law 4046
subst 3998 108 3935 4045 4047
subst 3934 3936 3764 3996 4048
refl 141
law 4050
subst 3933 109 3764 4049 4051
subst 3759 3765 3288 3932 4052
refl 143
law 4054
subst 3758 141 3288 4053 4055
subst 3285 3434 3292 3756 4056
subst 3285 3292 3161 3433 4057
refl 3282
law 4059
subst 3284 143 3161 4058 4060
+ 1 278
= 279 4062
= 275 1
+ 3156 5
+ 3164 17
= 4066 1
+ 5 3155
+ 215 4068
+ 330 25
+ 17 414
= 4070 4071
spec 2464 5 2465
spec 4072 3155 4073
+ 3155 5
+ 215 4075
+ 3163 17
+ 330 4077
= 4078 414
= 4077 1
+ 5 88
+ 216 4081
+ 331 25
+ 17 421
= 4083 4084
spec 2484 5 2485
spec 4085 88 4086
+ 88 5
+ 216 4088
+ 85 17
+ 331 4090
= 4091 421
+ 1 85
= 842 4093
spec 15 88 171
spec 4094 5 4095
refl 4089
law 4097
subst 4092 4088 4081 4096 4098
spec 3258 5 3259
subst 4080 4089 4082 4099 4100
subst 4080 4082 4068 4087 4101
refl 4076
law 4103
subst 4079 4075 4068 4102 4104
spec 3268 5 3269
subst 4067 4076 4069 4105 4106
subst 4067 4069 3157 4074 4107
+ 1 17
= 275 4109
= 274 1
+ 215 216
+ 88 4112
+ 330 331
+ 85 4114
= 4115 1
+ 88 216
+ 215 4117
+ 85 331
+ 330 4119
= 4120 414
spec 4094 216 4095
refl 4118
law 4123
subst 4121 4117 3155 4122 4124
+ 85 414
+ 330 842
= 4126 4127
spec 2608 215 2609
spec 4128 216 4129
subst 4116 4118 3156 4125 4130
= 274 842
= 273 1
+ 216 215
+ 1 331
= 421 4135
spec 15 216 171
spec 4136 215 4137
+ 216 137
+ 331 272
= 4140 421
spec 3805 17 3806
refl 4139
law 4143
subst 4141 137 215 4142 4144
+ 1 272
= 273 4146
spec 3484 99 3485
refl 138
law 4149
subst 4147 136 216 4148 4150
subst 4133 4139 4134 4145 4151
subst 4133 4134 4112 4138 4152
refl 139
law 4154
subst 4132 138 4112 4153 4155
subst 4111 4113 3156 4131 4156
refl 140
law 4158
subst 4110 139 3156 4157 4159
subst 4064 4065 3157 4108 4160
refl 144
law 4162
subst 4063 140 3157 4161 4163
subst 3154 3282 3162 4061 4164
subst 3154 3162 2400 3281 4165
refl 150
law 4167
subst 3153 144 2400 4166 4168
subst 2390 3026 2404 3151 4169
subst 2390 2404 311 3025 4170
refl 2387
law 4172
subst 2389 150 311 4171 4173
+ 1 284
= 285 4175
= 270 1
+ 218 221
+ 123 4178
+ 293 4179
+ 221 313
+ 95 4181
+ 326 4182
= 4183 1
+ 221 292
+ 218 4185
+ 123 4186
+ 98 4187
+ 313 325
+ 221 4189
+ 95 4190
+ 88 4191
= 4192 1
+ 98 4186
+ 123 4194
+ 88 4190
+ 95 4196
= 4197 425
= 4196 1
+ 98 4185
+ 218 4200
+ 88 4189
+ 221 4202
= 4203 540
+ 88 544
+ 313 838
= 4205 4206
spec 845 221 846
spec 4207 292 4208
refl 4201
law 4210
subst 4204 4200 294 4209 4211
+ 88 540
+ 221 838
= 4213 4214
spec 845 218 846
spec 4215 4185 4216
subst 4199 4201 295 4212 4217
refl 4195
law 4219
subst 4198 4194 295 4218 4220
+ 88 425
+ 95 838
= 4222 4223
spec 845 123 846
spec 4224 4186 4225
subst 4193 4195 296 4221 4226
+ 292 4179
+ 98 4228
+ 325 4182
+ 88 4230
= 4231 838
= 4230 1
+ 221 291
+ 218 4234
+ 123 4235
+ 222 4236
+ 313 324
+ 221 4238
+ 95 4239
+ 233 4240
= 4241 1
+ 222 4235
+ 123 4243
+ 233 4239
+ 95 4245
= 4246 425
= 4245 1
+ 222 4234
+ 218 4249
+ 233 4238
+ 221 4251
= 4252 540
+ 233 544
+ 313 1004
= 4254 4255
spec 1011 221 1012
spec 4256 291 4257
refl 4250
law 4259
subst 4253 4249 4185 4258 4260
+ 233 540
+ 221 1004
= 4262 4263
spec 1011 218 1012
spec 4264 4234 4265
subst 4248 4250 4186 4261 4266
refl 4244
law 4268
subst 4247 4243 4186 4267 4269
+ 233 425
+ 95 1004
= 4271 4272
spec 1011 123 1012
spec 4273 4235 4274
subst 4242 4244 4187 4270 4275
+ 291 4179
+ 222 4277
+ 324 4182
+ 233 4279
= 4280 1004
= 4279 1
+ 221 290
+ 218 4283
+ 123 4284
+ 225 4285
+ 313 323
+ 221 4287
+ 95 4288
+ 237 4289
= 4290 1
+ 225 4284
+ 123 4292
+ 237 4288
+ 95 4294
= 4295 425
= 4294 1
+ 225 4283
+ 218 4298
+ 237 4287
+ 221 4300
= 4301 540
+ 237 544
+ 313 1188
= 4303 4304
spec 1195 221 1196
spec 4305 290 4306
refl 4299
law 4308
subst 4302 4298 4234 4307 4309
+ 237 540
+ 221 1188
= 4311 4312
spec 1195 218 1196
spec 4313 4283 4314
subst 4297 4299 4235 4310 4315
refl 4293
law 4317
subst 4296 4292 4235 4316 4318
+ 237 425
+ 95 1188
= 4320 4321
spec 1195 123 1196
spec 4322 4284 4323
subst 4291 4293 4236 4319 4324
+ 290 4179
+ 225 4326
+ 323 4182
+ 237 4328
= 4329 1188
= 4328 1
+ 221 289
+ 218 4332
+ 123 4333
+ 231 4334
+ 313 322
+ 221 4336
+ 95 4337
+ 315 4338
= 4339 1
+ 231 4333
+ 123 4341
+ 315 4337
+ 95 4343
= 4344 425
= 4343 1
+ 231 4332
+ 218 4347
+ 315 4336
+ 221 4349
= 4350 540
+ 315 544
+ 313 1398
= 4352 4353
spec 1407 221 1408
spec 4354 289 4355
refl 4348
law 4357
subst 4351 4347 4283 4356 4358
+ 315 540
+ 221 1398
= 4360 4361
spec 1407 218 1408
spec 4362 4332 4363
subst 4346 4348 4284 4359 4364
refl 4342
law 4366
subst 4345 4341 4284 4365 4367
+ 315 425
+ 95 1398
= 4369 4370
spec 1407 123 1408
spec 4371 4333 4372
subst 4340 4342 4285 4368 4373
+ 289 4179
+ 231 4375
+ 322 4182
+ 315 4377
= 4378 1398
= 4377 1
+ 221 288
+ 218 4381
+ 123 4382
+ 233 4383
+ 313 321
+ 221 4385
+ 95 4386
+ 316 4387
= 4388 1
+ 233 4382
+ 123 4390
+ 316 4386
+ 95 4392
= 4393 425
= 4392 1
+ 233 4381
+ 218 4396
+ 316 4385
+ 221 4398
= 4399 540
+ 316 544
+ 313 1008
= 4401 4402
spec 1642 221 1643
spec 4403 288 4404
refl 4397
law 4406
subst 4400 4396 4332 4405 4407
+ 316 540
+ 221 1008
= 4409 4410
spec 1642 218 1643
spec 4411 4381 4412
subst 4395 4397 4333 4408 4413
refl 4391
law 4415
subst 4394 4390 4333 4414 4416
+ 316 425
+ 95 1008
= 4418 4419
spec 1642 123 1643
spec 4420 4382 4421
subst 4389 4391 4334 4417 4422
+ 288 4179
+ 233 4424
+ 321 4182
+ 316 4426
= 4427 1008
= 4426 1
+ 221 236
+ 218 4430
+ 123 4431
+ 235 4432
+ 313 320
+ 221 4434
+ 95 4435
+ 318 4436
= 4437 1
+ 235 4431
+ 123 4439
+ 318 4435
+ 95 4441
= 4442 425
= 4441 1
+ 235 4430
+ 218 4445
+ 318 4434
+ 221 4447
= 4448 540
+ 318 544
+ 313 1884
= 4450 4451
spec 1893 221 1894
spec 4452 236 4453
refl 4446
law 4455
subst 4449 4445 4381 4454 4456
+ 318 540
+ 221 1884
= 4458 4459
spec 1893 218 1894
spec 4460 4430 4461
subst 4444 4446 4382 4457 4462
refl 4440
law 4464
subst 4443 4439 4382 4463 4465
+ 318 425
+ 95 1884
= 4467 4468
spec 1893 123 1894
spec 4469 4431 4470
subst 4438 4440 4383 4466 4471
+ 236 4179
+ 235 4473
+ 320 4182
+ 318 4475
= 4476 1884
= 4475 1
+ 236 4178
+ 123 4479
+ 320 4181
+ 95 4481
= 4482 425
= 4481 1
+ 236 221
+ 218 4485
+ 320 313
+ 221 4487
= 4488 540
+ 1 320
= 2113 4490
spec 15 236 171
spec 4491 221 4492
refl 4486
law 4494
subst 4489 4485 4430 4493 4495
+ 320 540
+ 221 2113
= 4497 4498
spec 2122 218 2123
spec 4499 221 4500
subst 4484 4486 4431 4496 4501
refl 4480
law 4503
subst 4483 4479 4431 4502 4504
+ 320 425
+ 95 2113
= 4506 4507
spec 2122 123 2123
spec 4508 4178 4509
subst 4478 4480 4432 4505 4510
refl 4474
law 4512
subst 4477 4473 4432 4511 4513
spec 2257 4179 2263
subst 4429 4474 4433 4514 4515
subst 4429 4433 4383 4472 4516
refl 4425
law 4518
subst 4428 4424 4383 4517 4519
spec 2272 4179 2278
subst 4380 4425 4384 4520 4521
subst 4380 4384 4334 4423 4522
refl 4376
law 4524
subst 4379 4375 4334 4523 4525
spec 2287 4179 2293
subst 4331 4376 4335 4526 4527
subst 4331 4335 4285 4374 4528
refl 4327
law 4530
subst 4330 4326 4285 4529 4531
spec 2302 4179 2308
subst 4282 4327 4286 4532 4533
subst 4282 4286 4236 4325 4534
refl 4278
law 4536
subst 4281 4277 4236 4535 4537
spec 2317 4179 2323
subst 4233 4278 4237 4538 4539
subst 4233 4237 4187 4276 4540
refl 4229
law 4542
subst 4232 4228 4187 4541 4543
spec 2332 4179 2338
subst 4184 4229 4188 4544 4545
subst 4184 4188 296 4227 4546
+ 293 134
+ 326 269
= 4549 2330
= 269 1
+ 4178 123
+ 4181 95
= 4553 1
+ 123 221
+ 218 4555
+ 221 425
+ 95 540
= 4557 4558
spec 547 123 548
spec 4559 221 4560
+ 221 123
+ 218 4562
+ 313 95
+ 221 4564
= 4565 540
+ 1 313
= 544 4567
spec 15 221 171
spec 4568 123 4569
refl 4563
law 4571
subst 4566 4562 4555 4570 4572
+ 4181 1
+ 221 544
= 4574 4575
spec 2366 221 2367
spec 4576 123 4577
subst 4554 4563 4556 4573 4578
subst 4554 4556 4179 4561 4579
+ 1 95
= 269 4581
= 268 1
+ 221 218
spec 4568 218 4569
+ 221 132
+ 313 131
= 4587 544
spec 3484 92 3485
refl 4586
law 4590
subst 4588 132 218 4589 4591
+ 1 131
= 268 4593
spec 3805 90 3806
refl 133
law 4596
subst 4594 131 221 4595 4597
subst 4583 4586 4584 4592 4598
subst 4583 4584 4178 4585 4599
refl 134
law 4601
subst 4582 133 4178 4600 4602
subst 4551 4552 4179 4580 4603
refl 4548
law 4605
subst 4550 134 4179 4604 4606
+ 1 269
= 270 4608
= 266 1
+ 292 98
+ 325 88
= 4612 1
+ 98 291
+ 222 4614
+ 233 838
+ 88 1004
= 4616 4617
spec 1011 98 1012
spec 4618 291 4619
+ 291 98
+ 222 4621
+ 324 88
+ 233 4623
= 4624 1004
= 4623 1
+ 98 290
+ 225 4627
+ 237 838
+ 88 1188
= 4629 4630
spec 1195 98 1196
spec 4631 290 4632
+ 290 98
+ 225 4634
+ 323 88
+ 237 4636
= 4637 1188
= 4636 1
+ 98 289
+ 231 4640
+ 315 838
+ 88 1398
= 4642 4643
spec 1407 98 1408
spec 4644 289 4645
+ 289 98
+ 231 4647
+ 322 88
+ 315 4649
= 4650 1398
= 4649 1
+ 98 288
+ 233 4653
+ 316 838
+ 88 1008
= 4655 4656
spec 1642 98 1643
spec 4657 288 4658
+ 288 98
+ 233 4660
+ 321 88
+ 316 4662
= 4663 1008
= 4662 1
+ 98 236
+ 235 4666
+ 318 838
+ 88 1884
= 4668 4669
spec 1893 98 1894
spec 4670 236 4671
+ 236 98
+ 235 4673
+ 320 88
+ 318 4675
= 4676 1884
spec 4491 98 4492
refl 4674
law 4679
subst 4677 4673 4666 4678 4680
spec 2257 98 2263
subst 4665 4674 4667 4681 4682
subst 4665 4667 4653 4672 4683
refl 4661
law 4685
subst 4664 4660 4653 4684 4686
spec 2272 98 2278
subst 4652 4661 4654 4687 4688
subst 4652 4654 4640 4659 4689
refl 4648
law 4691
subst 4651 4647 4640 4690 4692
spec 2287 98 2293
subst 4639 4648 4641 4693 4694
subst 4639 4641 4627 4646 4695
refl 4635
law 4697
subst 4638 4634 4627 4696 4698
spec 2302 98 2308
subst 4626 4635 4628 4699 4700
subst 4626 4628 4614 4633 4701
refl 4622
law 4703
subst 4625 4621 4614 4702 4704
spec 2317 98 2323
subst 4613 4622 4615 4705 4706
subst 4613 4615 293 4620 4707
+ 1 88
= 266 4709
= 265 1
+ 225 231
+ 222 4712
+ 289 4713
+ 237 315
+ 233 4715
+ 322 4716
= 4717 1
+ 231 288
+ 225 4719
+ 222 4720
+ 233 4721
+ 315 321
+ 237 4723
+ 233 4724
+ 316 4725
= 4726 1
+ 233 4720
+ 222 4728
+ 316 4724
+ 233 4730
= 4731 1004
= 4730 1
+ 233 4719
+ 225 4734
+ 316 4723
+ 237 4736
= 4737 1188
+ 316 1398
+ 315 1008
= 4739 4740
spec 1642 231 1643
spec 4741 288 4742
refl 4735
law 4744
subst 4738 4734 290 4743 4745
+ 316 1188
+ 237 1008
= 4747 4748
spec 1642 225 1643
spec 4749 4719 4750
subst 4733 4735 291 4746 4751
refl 4729
law 4753
subst 4732 4728 291 4752 4754
+ 316 1004
+ 233 1008
= 4756 4757
spec 1642 222 1643
spec 4758 4720 4759
subst 4727 4729 292 4755 4760
+ 288 4713
+ 233 4762
+ 321 4716
+ 316 4764
= 4765 1008
= 4764 1
+ 231 236
+ 225 4768
+ 222 4769
+ 235 4770
+ 315 320
+ 237 4772
+ 233 4773
+ 318 4774
= 4775 1
+ 235 4769
+ 222 4777
+ 318 4773
+ 233 4779
= 4780 1004
= 4779 1
+ 235 4768
+ 225 4783
+ 318 4772
+ 237 4785
= 4786 1188
+ 318 1398
+ 315 1884
= 4788 4789
spec 1893 231 1894
spec 4790 236 4791
refl 4784
law 4793
subst 4787 4783 4719 4792 4794
+ 318 1188
+ 237 1884
= 4796 4797
spec 1893 225 1894
spec 4798 4768 4799
subst 4782 4784 4720 4795 4800
refl 4778
law 4802
subst 4781 4777 4720 4801 4803
+ 318 1004
+ 233 1884
= 4805 4806
spec 1893 222 1894
spec 4807 4769 4808
subst 4776 4778 4721 4804 4809
+ 236 4713
+ 235 4811
+ 320 4716
+ 318 4813
= 4814 1884
= 4813 1
+ 236 4712
+ 222 4817
+ 320 4715
+ 233 4819
= 4820 1004
= 4819 1
+ 236 231
+ 225 4823
+ 320 315
+ 237 4825
= 4826 1188
spec 4491 231 4492
refl 4824
law 4829
subst 4827 4823 4768 4828 4830
+ 320 1188
+ 237 2113
= 4832 4833
spec 2122 225 2123
spec 4834 231 4835
subst 4822 4824 4769 4831 4836
refl 4818
law 4838
subst 4821 4817 4769 4837 4839
+ 320 1004
+ 233 2113
= 4841 4842
spec 2122 222 2123
spec 4843 4712 4844
subst 4816 4818 4770 4840 4845
refl 4812
law 4847
subst 4815 4811 4770 4846 4848
spec 2257 4713 2263
subst 4767 4812 4771 4849 4850
subst 4767 4771 4721 4810 4851
refl 4763
law 4853
subst 4766 4762 4721 4852 4854
spec 2272 4713 2278
subst 4718 4763 4722 4855 4856
subst 4718 4722 292 4761 4857
+ 289 128
+ 322 264
= 4860 2270
= 264 1
+ 224 230
+ 76 4863
* 4864 85
+ 230 314
+ 83 4866
* 4867 78
= 4868 1
* 4863 85
+ 120 4870
* 4866 78
+ 119 4872
= 4873 1
+ 222 4870
+ 233 4872
= 4876 1004
= 4872 1
* 224 85
* 230 85
+ 4879 4880
* 230 78
* 314 78
+ 4882 4883
= 4884 1
+ 225 4880
+ 237 4883
= 4887 1188
= 4883 1
* 70 3855
* 72 3857
= 4891 1
* 3438 69
* 3443 1
* 78 3724
= 4894 4895
spec 3552 70 3553
spec 4896 69 4897
* 112 69
* 200 173
= 4900 3804
refl 4899
law 4902
subst 4901 112 3438 3727 4903
= 1 4900
* 200 1
* 72 3536
= 4906 4907
* 69 5
* 4909 1
* 69 40
= 4910 4911
all 4912
spec 67 70 171
spec 4913 85 4914
spec 4908 69 4915
subst 4905 4899 4890 4916 4903
subst 4892 4899 4893 4904 4917
subst 4892 4893 231 4898 4918
* 70 3863
* 72 3865
= 4921 3724
refl 4920
law 4923
subst 4922 3863 3855 3868 4924
* 314 1
* 72 3585
= 4926 4927
spec 4913 69 4914
spec 4928 85 4929
subst 4889 4920 4890 4925 4930
subst 4889 4890 231 4919 4931
refl 4886
law 4933
subst 4888 4880 231 4932 4934
+ 1 4883
= 4884 4936
= 4882 1
* 73 3542
* 70 3544
= 4940 1
* 3760 72
* 3761 1
* 78 3733
= 4943 4944
spec 3552 73 3553
spec 4945 72 4946
* 106 72
* 105 69
= 4949 3483
refl 4948
law 4951
subst 4950 106 3760 4030 4952
= 1 4949
* 105 1
* 70 3536
= 4955 4956
* 72 5
* 4958 1
* 72 40
= 4959 4960
all 4961
spec 67 73 171
spec 4962 85 4963
spec 4957 72 4964
subst 4954 4948 4939 4965 4952
subst 4941 4948 4942 4953 4966
subst 4941 4942 225 4947 4967
* 73 3556
* 70 3558
= 4970 3733
refl 4969
law 4972
subst 4971 3556 3542 3562 4973
* 230 1
* 70 3482
= 4975 4976
spec 4962 72 4963
spec 4977 85 4978
subst 4938 4969 4939 4974 4979
subst 4938 4939 225 4968 4980
refl 4881
law 4982
subst 4937 4879 225 4981 4983
subst 4885 4886 4712 4935 4984
* 4866 1
+ 4975 4926
= 4986 4987
+ 314 5
* 4989 1
+ 4926 40
= 4990 4991
all 4992
spec 61 224 171
spec 4993 230 4994
spec 4988 85 4995
subst 4878 4881 4712 4985 4996
refl 4875
law 4998
subst 4877 4870 4712 4997 4999
+ 1 4872
= 4873 5001
spec 3133 85 3134
refl 4871
law 5004
subst 5002 120 222 5003 5005
subst 4874 4875 4713 5000 5006
* 4867 1
+ 3131 4986
= 5008 5009
+ 73 5
* 5011 1
+ 3121 40
= 5012 5013
all 5014
spec 61 76 171
spec 5015 4863 5016
spec 5010 85 5017
subst 4869 4871 4713 5007 5018
* 1 78
= 264 5020
= 176 1
+ 4863 76
+ 4866 83
= 5024 1
+ 76 230
+ 224 5026
+ 83 1
+ 230 5028
+ 230 1
+ 83 5030
= 5029 5031
+ 314 8
+ 314 1
+ 5 5034
= 5033 5035
all 5036
spec 34 224 171
spec 5037 76 5038
spec 5032 230 5039
+ 230 76
+ 224 5041
+ 314 83
+ 230 5043
= 5044 5030
+ 1 314
= 5034 5046
spec 15 230 171
spec 5047 76 5048
refl 5042
law 5050
subst 5045 5041 5026 5049 5051
+ 4866 1
+ 230 5034
= 5053 5054
+ 4989 1
= 5056 5033
all 5057
spec 23 224 171
spec 5058 230 5059
spec 5055 76 5060
subst 5025 5042 5027 5052 5061
subst 5025 5027 4864 5040 5062
+ 1 83
= 176 5064
= 175 1
+ 230 224
spec 5047 224 5048
+ 230 74
+ 314 71
= 5070 5034
refl 5069
law 5072
subst 5071 74 224 3486 5073
+ 1 71
= 175 5075
refl 75
law 5077
subst 5076 71 230 3807 5078
subst 5066 5069 5067 5074 5079
subst 5066 5067 4863 5068 5080
refl 77
law 5082
subst 5065 75 4863 5081 5083
subst 5022 5023 4864 5063 5084
refl 128
law 5086
subst 5021 77 4864 5085 5087
subst 4862 4865 4713 5019 5088
refl 4859
law 5090
subst 4861 128 4713 5089 5091
+ 1 264
= 265 5093
= 263 1
+ 226 228
+ 83 5096
* 5097 78
+ 317 319
+ 73 5099
* 5100 76
= 5101 1
* 5096 78
+ 119 5103
* 5099 76
+ 207 5105
= 5106 1
+ 233 5103
+ 316 5105
= 5109 1008
= 5105 1
* 226 78
* 228 78
+ 5112 5113
* 317 76
* 319 76
+ 5115 5116
= 5117 1
+ 235 5113
+ 318 5116
= 5120 1884
= 5116 1
* 70 3443
* 72 3491
= 5124 1
* 3761 72
* 3766 1
* 76 3724
= 5127 5128
spec 3499 70 3500
spec 5129 72 5130
* 105 72
* 194 69
= 5133 3483
refl 5132
law 5135
subst 5134 105 3761 4036 5136
= 1 5133
* 194 1
* 72 3480
= 5139 5140
spec 4913 78 4914
spec 5141 72 5142
subst 5138 5132 5123 5143 5136
subst 5125 5132 5126 5137 5144
subst 5125 5126 236 5131 5145
* 70 200
* 72 3504
= 5148 3724
refl 5147
law 5150
subst 5149 200 3443 3508 5151
* 319 1
* 72 3482
= 5153 5154
spec 4913 72 4914
spec 5155 78 5156
subst 5122 5147 5123 5152 5157
subst 5122 5123 236 5146 5158
refl 5119
law 5160
subst 5121 5113 236 5159 5161
+ 1 5116
= 5117 5163
= 5115 1
* 73 3544
* 70 3812
= 5167 1
* 335 69
* 3046 1
* 76 3733
= 5170 5171
spec 3499 73 3500
spec 5172 69 5173
* 111 69
* 199 173
= 5176 3804
refl 5175
law 5178
subst 5177 111 335 3736 5179
= 1 5176
* 199 1
* 70 3480
= 5182 5183
spec 4962 78 4963
spec 5184 69 5185
subst 5181 5175 5166 5186 5179
subst 5168 5175 5169 5180 5187
subst 5168 5169 235 5174 5188
* 73 3558
* 70 3819
= 5191 3733
refl 5190
law 5193
subst 5192 3558 3544 3822 5194
* 317 1
* 70 3585
= 5196 5197
spec 4962 69 4963
spec 5198 78 5199
subst 5165 5190 5166 5195 5200
subst 5165 5166 235 5189 5201
refl 5114
law 5203
subst 5164 5112 235 5202 5204
subst 5118 5119 288 5162 5205
* 5099 1
+ 5196 5153
= 5207 5208
+ 1887 5
* 5210 1
* 1887 1
+ 5212 40
= 5211 5213
all 5214
spec 61 226 171
spec 5215 228 5216
spec 5209 78 5217
subst 5111 5114 288 5206 5218
refl 5108
law 5220
subst 5110 5103 288 5219 5221
+ 1 5105
= 5106 5223
spec 3123 78 3124
refl 5104
law 5226
subst 5224 119 233 5225 5227
subst 5107 5108 289 5222 5228
* 5100 1
+ 3121 5207
= 5230 5231
+ 70 5
* 5233 1
+ 3733 40
= 5234 5235
all 5236
spec 61 83 171
spec 5237 5096 5238
spec 5232 78 5239
subst 5102 5104 289 5229 5240
* 1 76
= 263 5242
= 181 1
+ 5096 83
+ 5099 73
= 5246 1
+ 83 228
+ 226 5248
+ 73 1
+ 317 5250
+ 317 1
+ 73 5252
= 5251 5253
+ 1887 8
+ 1887 1
+ 5 5256
= 5255 5257
all 5258
spec 34 226 171
spec 5259 83 5260
spec 5254 228 5261
+ 228 83
+ 226 5263
+ 319 73
+ 317 5265
= 5266 5252
+ 319 1
+ 1 319
= 5268 5269
spec 15 228 171
spec 5270 83 5271
refl 5264
law 5273
subst 5267 5263 5248 5272 5274
+ 5099 1
+ 317 5268
= 5276 5277
+ 5210 1
= 5279 5255
all 5280
spec 23 226 171
spec 5281 228 5282
spec 5278 83 5283
subst 5247 5264 5249 5275 5284
subst 5247 5249 5097 5262 5285
+ 1 73
= 181 5287
= 180 1
+ 228 226
spec 5270 226 5271
+ 228 81
+ 319 179
= 5293 5268
refl 5292
law 5295
subst 5294 81 226 3851 5296
+ 1 179
= 180 5298
refl 82
law 5300
subst 5299 80 228 3538 5301
subst 5289 5292 5290 5297 5302
subst 5289 5290 5096 5291 5303
refl 84
law 5305
subst 5288 82 5096 5304 5306
subst 5244 5245 5097 5286 5307
refl 127
law 5309
subst 5243 84 5097 5308 5310
subst 5095 5098 289 5241 5311
refl 129
law 5313
subst 5094 127 289 5312 5314
subst 4711 4859 4714 5092 5315
subst 4711 4714 292 4858 5316
refl 130
law 5318
subst 4710 129 292 5317 5319
subst 4610 4611 293 4708 5320
refl 135
law 5322
subst 4609 130 293 5321 5323
subst 4177 4548 4180 4607 5324
subst 4177 4180 296 4547 5325
refl 151
law 5327
subst 4176 135 296 5326 5328
subst 287 2387 312 4174 5329
subst 287 312 262 2386 5330
subst 286 151 262 5331 5328
+ 217 296
+ 216 5333
+ 215 5334
+ 214 5335
+ 5 5336
+ 1 5337
+ 305 5338
+ 332 329
+ 331 5340
+ 330 5341
+ 217 5342
+ 17 5343
+ 5 5344
+ 349 5345
= 5346 1
+ 123 254
+ 217 5348
+ 216 5349
+ 215 5350
+ 214 5351
+ 5 5352
+ 1 5353
+ 95 5354
+ 95 381
+ 332 5356
+ 331 5357
+ 330 5358
+ 217 5359
+ 17 5360
+ 5 5361
+ 92 5362
= 5363 1
+ 95 5353
+ 1 5365
+ 92 5361
+ 5 5367
= 5368 8
= 5367 1
+ 95 5352
+ 5 5371
+ 92 5360
+ 17 5373
= 5374 25
= 5373 1
+ 95 5351
+ 214 5377
+ 92 5359
+ 217 5379
= 5380 407
= 5379 1
+ 95 5350
+ 215 5383
+ 92 5358
+ 330 5385
= 5386 414
= 5385 1
+ 95 5349
+ 216 5389
+ 92 5357
+ 331 5391
= 5392 421
= 5391 1
+ 95 5348
+ 217 5395
+ 92 5356
+ 332 5397
= 5398 423
+ 92 425
+ 95 429
= 5400 5401
+ 90 8
+ 5 3909
= 5403 5404
all 5405
spec 34 95 171
spec 5406 123 5407
spec 5402 254 5408
refl 5396
law 5410
subst 5399 5395 256 5409 5411
+ 92 423
+ 332 429
= 5413 5414
spec 5406 217 5407
spec 5415 5348 5416
subst 5394 5396 257 5412 5417
refl 5390
law 5419
subst 5393 5389 257 5418 5420
+ 92 421
+ 331 429
= 5422 5423
spec 5406 216 5407
spec 5424 5349 5425
subst 5388 5390 258 5421 5426
refl 5384
law 5428
subst 5387 5383 258 5427 5429
+ 92 414
+ 330 429
= 5431 5432
spec 5406 215 5407
spec 5433 5350 5434
subst 5382 5384 259 5430 5435
refl 5378
law 5437
subst 5381 5377 259 5436 5438
+ 92 407
+ 217 429
= 5440 5441
spec 5406 214 5407
spec 5442 5351 5443
subst 5376 5378 260 5439 5444
refl 5372
law 5446
subst 5375 5371 260 5445 5447
+ 92 25
+ 17 429
= 5449 5450
spec 5406 5 5407
spec 5451 5352 5452
subst 5370 5372 261 5448 5453
refl 5366
law 5455
subst 5369 5365 261 5454 5456
spec 5406 1 5407
spec 431 5353 5458
subst 5364 5366 262 5457 5459
+ 304 5338
+ 95 5461
+ 348 5345
+ 92 5463
= 5464 429
= 5463 1
+ 218 252
+ 123 5467
+ 217 5468
+ 216 5469
+ 215 5470
+ 214 5471
+ 5 5472
+ 1 5473
+ 219 5474
+ 221 379
+ 95 5476
+ 332 5477
+ 331 5478
+ 330 5479
+ 217 5480
+ 17 5481
+ 5 5482
+ 333 5483
= 5484 1
+ 219 5473
+ 1 5486
+ 333 5482
+ 5 5488
= 5489 8
= 5488 1
+ 219 5472
+ 5 5492
+ 333 5481
+ 17 5494
= 5495 25
= 5494 1
+ 219 5471
+ 214 5498
+ 333 5480
+ 217 5500
= 5501 407
= 5500 1
+ 219 5470
+ 215 5504
+ 333 5479
+ 330 5506
= 5507 414
= 5506 1
+ 219 5469
+ 216 5510
+ 333 5478
+ 331 5512
= 5513 421
= 5512 1
+ 219 5468
+ 217 5516
+ 333 5477
+ 332 5518
= 5519 423
= 5518 1
+ 219 5467
+ 123 5522
+ 333 5476
+ 95 5524
= 5525 425
+ 333 540
+ 221 678
= 5527 5528
spec 2531 218 2532
spec 5529 252 5530
refl 5523
law 5532
subst 5526 5522 254 5531 5533
+ 333 425
+ 95 678
= 5535 5536
spec 2531 123 2532
spec 5537 5467 5538
subst 5521 5523 5348 5534 5539
refl 5517
law 5541
subst 5520 5516 5348 5540 5542
+ 333 423
+ 332 678
= 5544 5545
spec 2531 217 2532
spec 5546 5468 5547
subst 5515 5517 5349 5543 5548
refl 5511
law 5550
subst 5514 5510 5349 5549 5551
+ 333 421
+ 331 678
= 5553 5554
spec 2531 216 2532
spec 5555 5469 5556
subst 5509 5511 5350 5552 5557
refl 5505
law 5559
subst 5508 5504 5350 5558 5560
+ 333 414
+ 330 678
= 5562 5563
spec 2531 215 2532
spec 5564 5470 5565
subst 5503 5505 5351 5561 5566
refl 5499
law 5568
subst 5502 5498 5351 5567 5569
spec 3318 5471 3319
subst 5497 5499 5352 5570 5571
refl 5493
law 5573
subst 5496 5492 5352 5572 5574
+ 333 25
+ 17 678
= 5576 5577
spec 2531 5 2532
spec 5578 5472 5579
subst 5491 5493 5353 5575 5580
refl 5487
law 5582
subst 5490 5486 5353 5581 5583
spec 2540 5473 2541
subst 5485 5487 5354 5584 5585
+ 303 5338
+ 219 5587
+ 347 5345
+ 333 5589
= 5590 678
= 5589 1
+ 218 251
+ 123 5593
+ 217 5594
+ 216 5595
+ 215 5596
+ 214 5597
+ 5 5598
+ 1 5599
+ 220 5600
+ 221 378
+ 95 5602
+ 332 5603
+ 331 5604
+ 330 5605
+ 217 5606
+ 17 5607
+ 5 5608
+ 334 5609
= 5610 1
+ 220 5599
+ 1 5612
+ 334 5608
+ 5 5614
= 5615 8
= 5614 1
+ 220 5598
+ 5 5618
+ 334 5607
+ 17 5620
= 5621 25
= 5620 1
+ 220 5597
+ 214 5624
+ 334 5606
+ 217 5626
= 5627 407
= 5626 1
+ 220 5596
+ 215 5630
+ 334 5605
+ 330 5632
= 5633 414
= 5632 1
+ 220 5595
+ 216 5636
+ 334 5604
+ 331 5638
= 5639 421
= 5638 1
+ 220 5594
+ 217 5642
+ 334 5603
+ 332 5644
= 5645 423
= 5644 1
+ 220 5593
+ 123 5648
+ 334 5602
+ 95 5650
= 5651 425
+ 334 540
+ 221 680
= 5653 5654
spec 2570 218 2571
spec 5655 251 5656
refl 5649
law 5658
subst 5652 5648 5467 5657 5659
+ 334 425
+ 95 680
= 5661 5662
spec 2570 123 2571
spec 5663 5593 5664
subst 5647 5649 5468 5660 5665
refl 5643
law 5667
subst 5646 5642 5468 5666 5668
+ 334 423
+ 332 680
= 5670 5671
spec 2570 217 2571
spec 5672 5594 5673
subst 5641 5643 5469 5669 5674
refl 5637
law 5676
subst 5640 5636 5469 5675 5677
+ 334 421
+ 331 680
= 5679 5680
spec 2570 216 2571
spec 5681 5595 5682
subst 5635 5637 5470 5678 5683
refl 5631
law 5685
subst 5634 5630 5470 5684 5686
+ 334 414
+ 330 680
= 5688 5689
spec 2570 215 2571
spec 5690 5596 5691
subst 5629 5631 5471 5687 5692
refl 5625
law 5694
subst 5628 5624 5471 5693 5695
+ 334 407
+ 217 680
= 5697 5698
spec 2570 214 2571
spec 5699 5597 5700
subst 5623 5625 5472 5696 5701
refl 5619
law 5703
subst 5622 5618 5472 5702 5704
+ 334 25
+ 17 680
= 5706 5707
spec 2570 5 2571
spec 5708 5598 5709
subst 5617 5619 5473 5705 5710
refl 5613
law 5712
subst 5616 5612 5473 5711 5713
spec 2579 5599 2580
subst 5611 5613 5474 5714 5715
+ 302 5338
+ 220 5717
+ 346 5345
+ 334 5719
= 5720 680
= 5719 1
+ 98 248
+ 221 5723
+ 218 5724
+ 123 5725
+ 217 5726
+ 216 5727
+ 215 5728
+ 214 5729
+ 5 5730
+ 1 5731
+ 88 5732
+ 88 375
+ 313 5734
+ 221 5735
+ 95 5736
+ 332 5737
+ 331 5738
+ 330 5739
+ 217 5740
+ 17 5741
+ 5 5742
+ 85 5743
= 5744 1
+ 88 5731
+ 1 5746
+ 85 5742
+ 5 5748
= 5749 8
= 5748 1
+ 88 5730
+ 5 5752
+ 85 5741
+ 17 5754
= 5755 25
= 5754 1
+ 88 5729
+ 214 5758
+ 85 5740
+ 217 5760
= 5761 407
= 5760 1
+ 88 5728
+ 215 5764
+ 85 5739
+ 330 5766
= 5767 414
= 5766 1
+ 88 5727
+ 216 5770
+ 85 5738
+ 331 5772
= 5773 421
= 5772 1
+ 88 5726
+ 217 5776
+ 85 5737
+ 332 5778
= 5779 423
= 5778 1
+ 88 5725
+ 123 5782
+ 85 5736
+ 95 5784
= 5785 425
= 5784 1
+ 88 5724
+ 218 5788
+ 85 5735
+ 221 5790
= 5791 540
= 5790 1
+ 88 5723
+ 221 5794
+ 85 5734
+ 313 5796
= 5797 544
+ 85 838
+ 88 842
= 5799 5800
spec 2608 98 2609
spec 5801 248 5802
refl 5795
law 5804
subst 5798 5794 250 5803 5805
+ 85 544
+ 313 842
= 5807 5808
spec 2608 221 2609
spec 5809 5723 5810
subst 5793 5795 251 5806 5811
refl 5789
law 5813
subst 5792 5788 251 5812 5814
+ 85 540
+ 221 842
= 5816 5817
spec 2608 218 2609
spec 5818 5724 5819
subst 5787 5789 5593 5815 5820
refl 5783
law 5822
subst 5786 5782 5593 5821 5823
+ 85 425
+ 95 842
= 5825 5826
spec 2608 123 2609
spec 5827 5725 5828
subst 5781 5783 5594 5824 5829
refl 5777
law 5831
subst 5780 5776 5594 5830 5832
spec 3240 5726 3241
subst 5775 5777 5595 5833 5834
refl 5771
law 5836
subst 5774 5770 5595 5835 5837
+ 85 421
= 5839 3257
spec 2608 216 2609
spec 5840 5727 5841
subst 5769 5771 5596 5838 5842
refl 5765
law 5844
subst 5768 5764 5596 5843 5845
spec 4128 5728 4129
subst 5763 5765 5597 5846 5847
refl 5759
law 5849
subst 5762 5758 5597 5848 5850
spec 3249 5729 3250
subst 5757 5759 5598 5851 5852
refl 5753
law 5854
subst 5756 5752 5598 5853 5855
+ 85 25
+ 17 842
= 5857 5858
spec 2608 5 2609
spec 5859 5730 5860
subst 5751 5753 5599 5856 5861
refl 5747
law 5863
subst 5750 5746 5599 5862 5864
spec 844 5731 2615
subst 5745 5747 5600 5865 5866
+ 301 5338
+ 88 5868
+ 345 5345
+ 85 5870
= 5871 842
= 5870 1
+ 222 246
+ 98 5874
+ 221 5875
+ 218 5876
+ 123 5877
+ 217 5878
+ 216 5879
+ 215 5880
+ 214 5881
+ 5 5882
+ 1 5883
+ 223 5884
+ 233 373
+ 88 5886
+ 313 5887
+ 221 5888
+ 95 5889
+ 332 5890
+ 331 5891
+ 330 5892
+ 217 5893
+ 17 5894
+ 5 5895
+ 335 5896
= 5897 1
+ 223 5883
+ 1 5899
+ 335 5895
+ 5 5901
= 5902 8
= 5901 1
+ 223 5882
+ 5 5905
+ 335 5894
+ 17 5907
= 5908 25
= 5907 1
+ 223 5881
+ 214 5911
+ 335 5893
+ 217 5913
= 5914 407
= 5913 1
+ 223 5880
+ 215 5917
+ 335 5892
+ 330 5919
= 5920 414
= 5919 1
+ 223 5879
+ 216 5923
+ 335 5891
+ 331 5925
= 5926 421
= 5925 1
+ 223 5878
+ 217 5929
+ 335 5890
+ 332 5931
= 5932 423
= 5931 1
+ 223 5877
+ 123 5935
+ 335 5889
+ 95 5937
= 5938 425
= 5937 1
+ 223 5876
+ 218 5941
+ 335 5888
+ 221 5943
= 5944 540
= 5943 1
+ 223 5875
+ 221 5947
+ 335 5887
+ 313 5949
= 5950 544
= 5949 1
+ 223 5874
+ 98 5953
+ 335 5886
+ 88 5955
= 5956 838
+ 335 1004
+ 233 1186
= 5958 5959
spec 3051 222 3052
spec 5960 246 5961
refl 5954
law 5963
subst 5957 5953 248 5962 5964
+ 335 838
+ 88 1186
= 5966 5967
spec 3051 98 3052
spec 5968 5874 5969
subst 5952 5954 5723 5965 5970
refl 5948
law 5972
subst 5951 5947 5723 5971 5973
+ 335 544
+ 313 1186
= 5975 5976
spec 3051 221 3052
spec 5977 5875 5978
subst 5946 5948 5724 5974 5979
refl 5942
law 5981
subst 5945 5941 5724 5980 5982
+ 335 540
+ 221 1186
= 5984 5985
spec 3051 218 3052
spec 5986 5876 5987
subst 5940 5942 5725 5983 5988
refl 5936
law 5990
subst 5939 5935 5725 5989 5991
+ 335 425
+ 95 1186
= 5993 5994
spec 3051 123 3052
spec 5995 5877 5996
subst 5934 5936 5726 5992 5997
refl 5930
law 5999
subst 5933 5929 5726 5998 6000
+ 335 423
+ 332 1186
= 6002 6003
spec 3051 217 3052
spec 6004 5878 6005
subst 5928 5930 5727 6001 6006
refl 5924
law 6008
subst 5927 5923 5727 6007 6009
+ 335 421
+ 331 1186
= 6011 6012
spec 3051 216 3052
spec 6013 5879 6014
subst 5922 5924 5728 6010 6015
refl 5918
law 6017
subst 5921 5917 5728 6016 6018
+ 335 414
+ 330 1186
= 6020 6021
spec 3051 215 3052
spec 6022 5880 6023
subst 5916 5918 5729 6019 6024
refl 5912
law 6026
subst 5915 5911 5729 6025 6027
+ 335 407
+ 217 1186
= 6029 6030
spec 3051 214 3052
spec 6031 5881 6032
subst 5910 5912 5730 6028 6033
refl 5906
law 6035
subst 5909 5905 5730 6034 6036
+ 335 25
+ 17 1186
= 6038 6039
spec 3051 5 3052
spec 6040 5882 6041
subst 5904 5906 5731 6037 6042
refl 5900
law 6044
subst 5903 5899 5731 6043 6045
spec 3099 5883 3100
subst 5898 5900 5732 6046 6047
+ 300 5338
+ 223 6049
+ 344 5345
+ 335 6051
= 6052 1186
= 6051 1
+ 225 244
+ 222 6055
+ 98 6056
+ 221 6057
+ 218 6058
+ 123 6059
+ 217 6060
+ 216 6061
+ 215 6062
+ 214 6063
+ 5 6064
+ 1 6065
+ 227 6066
+ 237 371
+ 233 6068
+ 88 6069
+ 313 6070
+ 221 6071
+ 95 6072
+ 332 6073
+ 331 6074
+ 330 6075
+ 217 6076
+ 17 6077
+ 5 6078
+ 336 6079
= 6080 1
+ 227 6065
+ 1 6082
+ 336 6078
+ 5 6084
= 6085 8
= 6084 1
+ 227 6064
+ 5 6088
+ 336 6077
+ 17 6090
= 6091 25
= 6090 1
+ 227 6063
+ 214 6094
+ 336 6076
+ 217 6096
= 6097 407
= 6096 1
+ 227 6062
+ 215 6100
+ 336 6075
+ 330 6102
= 6103 414
= 6102 1
+ 227 6061
+ 216 6106
+ 336 6074
+ 331 6108
= 6109 421
= 6108 1
+ 227 6060
+ 217 6112
+ 336 6073
+ 332 6114
= 6115 423
= 6114 1
+ 227 6059
+ 123 6118
+ 336 6072
+ 95 6120
= 6121 425
= 6120 1
+ 227 6058
+ 218 6124
+ 336 6071
+ 221 6126
= 6127 540
= 6126 1
+ 227 6057
+ 221 6130
+ 336 6070
+ 313 6132
= 6133 544
= 6132 1
+ 227 6056
+ 98 6136
+ 336 6069
+ 88 6138
= 6139 838
= 6138 1
+ 227 6055
+ 222 6142
+ 336 6068
+ 233 6144
= 6145 1004
+ 336 1188
+ 237 1394
= 6147 6148
spec 2652 225 2653
spec 6149 244 6150
refl 6143
law 6152
subst 6146 6142 246 6151 6153
+ 336 1004
+ 233 1394
= 6155 6156
spec 2652 222 2653
spec 6157 6055 6158
subst 6141 6143 5874 6154 6159
refl 6137
law 6161
subst 6140 6136 5874 6160 6162
+ 336 838
+ 88 1394
= 6164 6165
spec 2652 98 2653
spec 6166 6056 6167
subst 6135 6137 5875 6163 6168
refl 6131
law 6170
subst 6134 6130 5875 6169 6171
+ 336 544
+ 313 1394
= 6173 6174
spec 2652 221 2653
spec 6175 6057 6176
subst 6129 6131 5876 6172 6177
refl 6125
law 6179
subst 6128 6124 5876 6178 6180
+ 336 540
+ 221 1394
= 6182 6183
spec 2652 218 2653
spec 6184 6058 6185
subst 6123 6125 5877 6181 6186
refl 6119
law 6188
subst 6122 6118 5877 6187 6189
+ 336 425
+ 95 1394
= 6191 6192
spec 2652 123 2653
spec 6193 6059 6194
subst 6117 6119 5878 6190 6195
refl 6113
law 6197
subst 6116 6112 5878 6196 6198
+ 336 423
+ 332 1394
= 6200 6201
spec 2652 217 2653
spec 6202 6060 6203
subst 6111 6113 5879 6199 6204
refl 6107
law 6206
subst 6110 6106 5879 6205 6207
+ 336 421
+ 331 1394
= 6209 6210
spec 2652 216 2653
spec 6211 6061 6212
subst 6105 6107 5880 6208 6213
refl 6101
law 6215
subst 6104 6100 5880 6214 6216
+ 336 414
+ 330 1394
= 6218 6219
spec 2652 215 2653
spec 6220 6062 6221
subst 6099 6101 5881 6217 6222
refl 6095
law 6224
subst 6098 6094 5881 6223 6225
spec 3349 6063 3350
subst 6093 6095 5882 6226 6227
refl 6089
law 6229
subst 6092 6088 5882 6228 6230
+ 336 25
+ 17 1394
= 6232 6233
spec 2652 5 2653
spec 6234 6064 6235
subst 6087 6089 5883 6231 6236
refl 6083
law 6238
subst 6086 6082 5883 6237 6239
spec 2670 6065 2671
subst 6081 6083 5884 6240 6241
+ 299 5338
+ 227 6243
+ 343 5345
+ 336 6245
= 6246 1394
= 6245 1
+ 225 243
+ 222 6249
+ 98 6250
+ 221 6251
+ 218 6252
+ 123 6253
+ 217 6254
+ 216 6255
+ 215 6256
+ 214 6257
+ 5 6258
+ 1 6259
+ 229 6260
+ 237 370
+ 233 6262
+ 88 6263
+ 313 6264
+ 221 6265
+ 95 6266
+ 332 6267
+ 331 6268
+ 330 6269
+ 217 6270
+ 17 6271
+ 5 6272
+ 337 6273
= 6274 1
+ 229 6259
+ 1 6276
+ 337 6272
+ 5 6278
= 6279 8
= 6278 1
+ 229 6258
+ 5 6282
+ 337 6271
+ 17 6284
= 6285 25
= 6284 1
+ 229 6257
+ 214 6288
+ 337 6270
+ 217 6290
= 6291 407
= 6290 1
+ 229 6256
+ 215 6294
+ 337 6269
+ 330 6296
= 6297 414
= 6296 1
+ 229 6255
+ 216 6300
+ 337 6268
+ 331 6302
= 6303 421
= 6302 1
+ 229 6254
+ 217 6306
+ 337 6267
+ 332 6308
= 6309 423
= 6308 1
+ 229 6253
+ 123 6312
+ 337 6266
+ 95 6314
= 6315 425
= 6314 1
+ 229 6252
+ 218 6318
+ 337 6265
+ 221 6320
= 6321 540
= 6320 1
+ 229 6251
+ 221 6324
+ 337 6264
+ 313 6326
= 6327 544
= 6326 1
+ 229 6250
+ 98 6330
+ 337 6263
+ 88 6332
= 6333 838
= 6332 1
+ 229 6249
+ 222 6336
+ 337 6262
+ 233 6338
= 6339 1004
+ 337 1188
+ 237 1396
= 6341 6342
spec 2708 225 2709
spec 6343 243 6344
refl 6337
law 6346
subst 6340 6336 6055 6345 6347
+ 337 1004
+ 233 1396
= 6349 6350
spec 2708 222 2709
spec 6351 6249 6352
subst 6335 6337 6056 6348 6353
refl 6331
law 6355
subst 6334 6330 6056 6354 6356
+ 337 838
+ 88 1396
= 6358 6359
spec 2708 98 2709
spec 6360 6250 6361
subst 6329 6331 6057 6357 6362
refl 6325
law 6364
subst 6328 6324 6057 6363 6365
+ 337 544
+ 313 1396
= 6367 6368
spec 2708 221 2709
spec 6369 6251 6370
subst 6323 6325 6058 6366 6371
refl 6319
law 6373
subst 6322 6318 6058 6372 6374
+ 337 540
+ 221 1396
= 6376 6377
spec 2708 218 2709
spec 6378 6252 6379
subst 6317 6319 6059 6375 6380
refl 6313
law 6382
subst 6316 6312 6059 6381 6383
+ 337 425
+ 95 1396
= 6385 6386
spec 2708 123 2709
spec 6387 6253 6388
subst 6311 6313 6060 6384 6389
refl 6307
law 6391
subst 6310 6306 6060 6390 6392
+ 337 423
+ 332 1396
= 6394 6395
spec 2708 217 2709
spec 6396 6254 6397
subst 6305 6307 6061 6393 6398
refl 6301
law 6400
subst 6304 6300 6061 6399 6401
+ 337 421
+ 331 1396
= 6403 6404
spec 2708 216 2709
spec 6405 6255 6406
subst 6299 6301 6062 6402 6407
refl 6295
law 6409
subst 6298 6294 6062 6408 6410
+ 337 414
+ 330 1396
= 6412 6413
spec 2708 215 2709
spec 6414 6256 6415
subst 6293 6295 6063 6411 6416
refl 6289
law 6418
subst 6292 6288 6063 6417 6419
+ 337 407
+ 217 1396
= 6421 6422
spec 2708 214 2709
spec 6423 6257 6424
subst 6287 6289 6064 6420 6425
refl 6283
law 6427
subst 6286 6282 6064 6426 6428
+ 337 25
+ 17 1396
= 6430 6431
spec 2708 5 2709
spec 6432 6258 6433
subst 6281 6283 6065 6429 6434
refl 6277
law 6436
subst 6280 6276 6065 6435 6437
spec 2726 6259 2727
subst 6275 6277 6066 6438 6439
+ 298 5338
+ 229 6441
+ 342 5345
+ 337 6443
= 6444 1396
= 6443 1
+ 231 241
+ 225 6447
+ 222 6448
+ 98 6449
+ 221 6450
+ 218 6451
+ 123 6452
+ 217 6453
+ 216 6454
+ 215 6455
+ 214 6456
+ 5 6457
+ 1 6458
+ 232 6459
+ 315 368
+ 237 6461
+ 233 6462
+ 88 6463
+ 313 6464
+ 221 6465
+ 95 6466
+ 332 6467
+ 331 6468
+ 330 6469
+ 217 6470
+ 17 6471
+ 5 6472
+ 338 6473
= 6474 1
+ 232 6458
+ 1 6476
+ 338 6472
+ 5 6478
= 6479 8
= 6478 1
+ 232 6457
+ 5 6482
+ 338 6471
+ 17 6484
= 6485 25
= 6484 1
+ 232 6456
+ 214 6488
+ 338 6470
+ 217 6490
= 6491 407
= 6490 1
+ 232 6455
+ 215 6494
+ 338 6469
+ 330 6496
= 6497 414
= 6496 1
+ 232 6454
+ 216 6500
+ 338 6468
+ 331 6502
= 6503 421
= 6502 1
+ 232 6453
+ 217 6506
+ 338 6467
+ 332 6508
= 6509 423
= 6508 1
+ 232 6452
+ 123 6512
+ 338 6466
+ 95 6514
= 6515 425
= 6514 1
+ 232 6451
+ 218 6518
+ 338 6465
+ 221 6520
= 6521 540
= 6520 1
+ 232 6450
+ 221 6524
+ 338 6464
+ 313 6526
= 6527 544
= 6526 1
+ 232 6449
+ 98 6530
+ 338 6463
+ 88 6532
= 6533 838
= 6532 1
+ 232 6448
+ 222 6536
+ 338 6462
+ 233 6538
= 6539 1004
= 6538 1
+ 232 6447
+ 225 6542
+ 338 6461
+ 237 6544
= 6545 1188
+ 338 1398
+ 315 1633
= 6547 6548
* 83 73
+ 6550 8
+ 6550 1
+ 5 6552
= 6551 6553
all 6554
spec 34 232 171
spec 6555 231 6556
spec 6549 241 6557
refl 6543
law 6559
subst 6546 6542 243 6558 6560
+ 338 1188
+ 237 1633
= 6562 6563
spec 6555 225 6556
spec 6564 6447 6565
subst 6541 6543 6249 6561 6566
refl 6537
law 6568
subst 6540 6536 6249 6567 6569
+ 338 1004
+ 233 1633
= 6571 6572
spec 6555 222 6556
spec 6573 6448 6574
subst 6535 6537 6250 6570 6575
refl 6531
law 6577
subst 6534 6530 6250 6576 6578
+ 338 838
+ 88 1633
= 6580 6581
spec 6555 98 6556
spec 6582 6449 6583
subst 6529 6531 6251 6579 6584
refl 6525
law 6586
subst 6528 6524 6251 6585 6587
+ 338 544
+ 313 1633
= 6589 6590
spec 6555 221 6556
spec 6591 6450 6592
subst 6523 6525 6252 6588 6593
refl 6519
law 6595
subst 6522 6518 6252 6594 6596
+ 338 540
+ 221 1633
= 6598 6599
spec 6555 218 6556
spec 6600 6451 6601
subst 6517 6519 6253 6597 6602
refl 6513
law 6604
subst 6516 6512 6253 6603 6605
+ 338 425
+ 95 1633
= 6607 6608
spec 6555 123 6556
spec 6609 6452 6610
subst 6511 6513 6254 6606 6611
refl 6507
law 6613
subst 6510 6506 6254 6612 6614
+ 338 423
+ 332 1633
= 6616 6617
spec 6555 217 6556
spec 6618 6453 6619
subst 6505 6507 6255 6615 6620
refl 6501
law 6622
subst 6504 6500 6255 6621 6623
+ 338 421
+ 331 1633
= 6625 6626
spec 6555 216 6556
spec 6627 6454 6628
subst 6499 6501 6256 6624 6629
refl 6495
law 6631
subst 6498 6494 6256 6630 6632
+ 338 414
+ 330 1633
= 6634 6635
spec 6555 215 6556
spec 6636 6455 6637
subst 6493 6495 6257 6633 6638
refl 6489
law 6640
subst 6492 6488 6257 6639 6641
+ 338 407
+ 217 1633
= 6643 6644
spec 6555 214 6556
spec 6645 6456 6646
subst 6487 6489 6258 6642 6647
refl 6483
law 6649
subst 6486 6482 6258 6648 6650
+ 338 25
+ 17 1633
= 6652 6653
spec 6555 5 6556
spec 6654 6457 6655
subst 6481 6483 6259 6651 6656
refl 6477
law 6658
subst 6480 6476 6259 6657 6659
+ 338 8
+ 5 1633
= 6661 6662
spec 6555 1 6556
spec 6663 6458 6664
subst 6475 6477 6260 6660 6665
+ 297 5338
+ 232 6667
+ 341 5345
+ 338 6669
= 6670 1633
= 6669 1
+ 233 239
+ 231 6673
+ 225 6674
+ 222 6675
+ 98 6676
+ 221 6677
+ 218 6678
+ 123 6679
+ 217 6680
+ 216 6681
+ 215 6682
+ 214 6683
+ 5 6684
+ 1 6685
+ 234 6686
+ 316 366
+ 315 6688
+ 237 6689
+ 233 6690
+ 88 6691
+ 313 6692
+ 221 6693
+ 95 6694
+ 332 6695
+ 331 6696
+ 330 6697
+ 217 6698
+ 17 6699
+ 5 6700
+ 339 6701
= 6702 1
+ 234 6685
+ 1 6704
+ 339 6700
+ 5 6706
= 6707 8
= 6706 1
+ 234 6684
+ 5 6710
+ 339 6699
+ 17 6712
= 6713 25
= 6712 1
+ 234 6683
+ 214 6716
+ 339 6698
+ 217 6718
= 6719 407
= 6718 1
+ 234 6682
+ 215 6722
+ 339 6697
+ 330 6724
= 6725 414
= 6724 1
+ 234 6681
+ 216 6728
+ 339 6696
+ 331 6730
= 6731 421
= 6730 1
+ 234 6680
+ 217 6734
+ 339 6695
+ 332 6736
= 6737 423
= 6736 1
+ 234 6679
+ 123 6740
+ 339 6694
+ 95 6742
= 6743 425
= 6742 1
+ 234 6678
+ 218 6746
+ 339 6693
+ 221 6748
= 6749 540
= 6748 1
+ 234 6677
+ 221 6752
+ 339 6692
+ 313 6754
= 6755 544
= 6754 1
+ 234 6676
+ 98 6758
+ 339 6691
+ 88 6760
= 6761 838
= 6760 1
+ 234 6675
+ 222 6764
+ 339 6690
+ 233 6766
= 6767 1004
= 6766 1
+ 234 6674
+ 225 6770
+ 339 6689
+ 237 6772
= 6773 1188
= 6772 1
+ 234 6673
+ 231 6776
+ 339 6688
+ 315 6778
= 6779 1398
+ 339 1008
+ 316 1882
= 6781 6782
spec 2772 233 2773
spec 6783 239 6784
refl 6777
law 6786
subst 6780 6776 241 6785 6787
+ 339 1398
+ 315 1882
= 6789 6790
spec 2772 231 2773
spec 6791 6673 6792
subst 6775 6777 6447 6788 6793
refl 6771
law 6795
subst 6774 6770 6447 6794 6796
+ 339 1188
+ 237 1882
= 6798 6799
spec 2772 225 2773
spec 6800 6674 6801
subst 6769 6771 6448 6797 6802
refl 6765
law 6804
subst 6768 6764 6448 6803 6805
+ 339 1004
+ 233 1882
= 6807 6808
spec 2772 222 2773
spec 6809 6675 6810
subst 6763 6765 6449 6806 6811
refl 6759
law 6813
subst 6762 6758 6449 6812 6814
+ 339 838
+ 88 1882
= 6816 6817
spec 2772 98 2773
spec 6818 6676 6819
subst 6757 6759 6450 6815 6820
refl 6753
law 6822
subst 6756 6752 6450 6821 6823
+ 339 544
+ 313 1882
= 6825 6826
spec 2772 221 2773
spec 6827 6677 6828
subst 6751 6753 6451 6824 6829
refl 6747
law 6831
subst 6750 6746 6451 6830 6832
+ 339 540
+ 221 1882
= 6834 6835
spec 2772 218 2773
spec 6836 6678 6837
subst 6745 6747 6452 6833 6838
refl 6741
law 6840
subst 6744 6740 6452 6839 6841
+ 339 425
+ 95 1882
= 6843 6844
spec 2772 123 2773
spec 6845 6679 6846
subst 6739 6741 6453 6842 6847
refl 6735
law 6849
subst 6738 6734 6453 6848 6850
+ 339 423
+ 332 1882
= 6852 6853
spec 2772 217 2773
spec 6854 6680 6855
subst 6733 6735 6454 6851 6856
refl 6729
law 6858
subst 6732 6728 6454 6857 6859
+ 339 421
+ 331 1882
= 6861 6862
spec 2772 216 2773
spec 6863 6681 6864
subst 6727 6729 6455 6860 6865
refl 6723
law 6867
subst 6726 6722 6455 6866 6868
+ 339 414
+ 330 1882
= 6870 6871
spec 2772 215 2773
spec 6872 6682 6873
subst 6721 6723 6456 6869 6874
refl 6717
law 6876
subst 6720 6716 6456 6875 6877
+ 339 407
+ 217 1882
= 6879 6880
spec 2772 214 2773
spec 6881 6683 6882
subst 6715 6717 6457 6878 6883
refl 6711
law 6885
subst 6714 6710 6457 6884 6886
+ 339 25
+ 17 1882
= 6888 6889
spec 2772 5 2773
spec 6890 6684 6891
subst 6709 6711 6458 6887 6892
refl 6705
law 6894
subst 6708 6704 6458 6893 6895
spec 2799 6685 2800
subst 6703 6705 6459 6896 6897
+ 237 5338
+ 234 6899
+ 340 5345
+ 339 6901
= 6902 1882
= 6901 1
+ 237 5337
+ 1 6905
+ 340 5344
+ 5 6907
= 6908 8
= 6907 1
+ 237 5336
+ 5 6911
+ 340 5343
+ 17 6913
= 6914 25
= 6913 1
+ 237 5335
+ 214 6917
+ 340 5342
+ 217 6919
= 6920 407
= 6919 1
+ 237 5334
+ 215 6923
+ 340 5341
+ 330 6925
= 6926 414
= 6925 1
+ 237 5333
+ 216 6929
+ 340 5340
+ 331 6931
= 6932 421
= 6931 1
+ 237 296
+ 217 6935
+ 340 329
+ 332 6937
= 6938 423
= 6937 1
+ 237 295
+ 123 6941
+ 340 328
+ 95 6943
= 6944 425
= 6943 1
+ 237 294
+ 218 6947
+ 340 327
+ 221 6949
= 6950 540
= 6949 1
+ 237 293
+ 221 6953
+ 340 326
+ 313 6955
= 6956 544
= 6955 1
+ 237 292
+ 98 6959
+ 340 325
+ 88 6961
= 6962 838
= 6961 1
+ 237 291
+ 222 6965
+ 340 324
+ 233 6967
= 6968 1004
= 6967 1
+ 237 290
+ 225 6971
+ 340 323
+ 237 6973
= 6974 1188
= 6973 1
+ 237 289
+ 231 6977
+ 340 322
+ 315 6979
= 6980 1398
= 6979 1
+ 237 288
+ 233 6983
+ 340 321
+ 316 6985
= 6986 1008
= 6985 1
+ 237 236
+ 235 6989
+ 340 320
+ 318 6991
= 6992 1884
spec 2827 236 2828
refl 6990
law 6995
subst 6993 6989 238 6994 6996
+ 340 1884
+ 318 1192
= 6998 6999
spec 2841 235 2842
spec 7000 236 7001
subst 6988 6990 239 6997 7002
refl 6984
law 7004
subst 6987 6983 239 7003 7005
+ 340 1008
+ 316 1192
= 7007 7008
spec 2841 233 2842
spec 7009 288 7010
subst 6982 6984 6673 7006 7011
refl 6978
law 7013
subst 6981 6977 6673 7012 7014
+ 340 1398
+ 315 1192
= 7016 7017
spec 2841 231 2842
spec 7018 289 7019
subst 6976 6978 6674 7015 7020
refl 6972
law 7022
subst 6975 6971 6674 7021 7023
+ 340 1188
+ 237 1192
= 7025 7026
spec 2841 225 2842
spec 7027 290 7028
subst 6970 6972 6675 7024 7029
refl 6966
law 7031
subst 6969 6965 6675 7030 7032
+ 340 1004
+ 233 1192
= 7034 7035
spec 2841 222 2842
spec 7036 291 7037
subst 6964 6966 6676 7033 7038
refl 6960
law 7040
subst 6963 6959 6676 7039 7041
+ 340 838
+ 88 1192
= 7043 7044
spec 2841 98 2842
spec 7045 292 7046
subst 6958 6960 6677 7042 7047
refl 6954
law 7049
subst 6957 6953 6677 7048 7050
+ 340 544
+ 313 1192
= 7052 7053
spec 2841 221 2842
spec 7054 293 7055
subst 6952 6954 6678 7051 7056
refl 6948
law 7058
subst 6951 6947 6678 7057 7059
+ 340 540
+ 221 1192
= 7061 7062
spec 2841 218 2842
spec 7063 294 7064
subst 6946 6948 6679 7060 7065
refl 6942
law 7067
subst 6945 6941 6679 7066 7068
+ 340 425
+ 95 1192
= 7070 7071
spec 2841 123 2842
spec 7072 295 7073
subst 6940 6942 6680 7069 7074
refl 6936
law 7076
subst 6939 6935 6680 7075 7077
+ 340 423
+ 332 1192
= 7079 7080
spec 2841 217 2842
spec 7081 296 7082
subst 6934 6936 6681 7078 7083
refl 6930
law 7085
subst 6933 6929 6681 7084 7086
+ 340 421
+ 331 1192
= 7088 7089
spec 2841 216 2842
spec 7090 5333 7091
subst 6928 6930 6682 7087 7092
refl 6924
law 7094
subst 6927 6923 6682 7093 7095
+ 340 414
+ 330 1192
= 7097 7098
spec 2841 215 2842
spec 7099 5334 7100
subst 6922 6924 6683 7096 7101
refl 6918
law 7103
subst 6921 6917 6683 7102 7104
spec 3400 5335 3401
subst 6916 6918 6684 7105 7106
refl 6912
law 7108
subst 6915 6911 6684 7107 7109
+ 340 25
+ 17 1192
= 7111 7112
spec 2841 5 2842
spec 7113 5336 7114
subst 6910 6912 6685 7110 7115
refl 6906
law 7117
subst 6909 6905 6685 7116 7118
spec 1194 5337 2858
subst 6904 6906 6686 7119 7120
refl 6900
law 7122
subst 6903 6899 6686 7121 7123
spec 2866 5338 2872
subst 6672 6900 6687 7124 7125
subst 6672 6687 6459 6898 7126
refl 6668
law 7128
subst 6671 6667 6459 7127 7129
+ 342 1
+ 338 2864
= 7131 7132
+ 6550 5
+ 7134 1
= 7135 6551
all 7136
spec 23 232 171
spec 7137 297 7138
spec 7133 5338 7139
subst 6446 6668 6460 7130 7140
subst 6446 6460 6260 6666 7141
refl 6442
law 7143
subst 6445 6441 6260 7142 7144
+ 343 1
+ 337 7131
= 7146 7147
spec 2885 298 2886
spec 7148 5338 7149
subst 6248 6442 6261 7145 7150
subst 6248 6261 6066 6440 7151
refl 6244
law 7153
subst 6247 6243 6066 7152 7154
+ 344 1
+ 336 7146
= 7156 7157
spec 2900 299 2901
spec 7158 5338 7159
subst 6054 6244 6067 7155 7160
subst 6054 6067 5884 6242 7161
refl 6050
law 7163
subst 6053 6049 5884 7162 7164
+ 345 1
+ 335 7156
= 7166 7167
spec 3073 300 3074
spec 7168 5338 7169
subst 5873 6050 5885 7165 7170
subst 5873 5885 5732 6048 7171
refl 5869
law 7173
subst 5872 5868 5732 7172 7174
+ 346 1
+ 85 7166
= 7176 7177
spec 2915 301 2916
spec 7178 5338 7179
subst 5722 5869 5733 7175 7180
subst 5722 5733 5600 5867 7181
refl 5718
law 7183
subst 5721 5717 5600 7182 7184
+ 347 1
+ 334 7176
= 7186 7187
spec 2930 302 2931
spec 7188 5338 7189
subst 5592 5718 5601 7185 7190
subst 5592 5601 5474 5716 7191
refl 5588
law 7193
subst 5591 5587 5474 7192 7194
+ 348 1
+ 333 7186
= 7196 7197
spec 2945 303 2946
spec 7198 5338 7199
subst 5466 5588 5475 7195 7200
subst 5466 5475 5354 5586 7201
refl 5462
law 7203
subst 5465 5461 5354 7202 7204
+ 349 1
+ 92 7196
= 7206 7207
+ 90 5
+ 7209 1
= 7210 5403
all 7211
spec 23 95 171
spec 7212 304 7213
spec 7208 5338 7214
subst 5347 5462 5355 7205 7215
subst 5347 5355 262 5460 7216
+ 305 125
+ 349 211
= 7219 7206
= 211 1
+ 98 4720
+ 221 7222
+ 218 7223
+ 217 7224
+ 216 7225
+ 215 7226
+ 214 7227
+ 1 7228
+ 222 233
+ 123 7230
+ 5 7231
+ 7229 7232
+ 88 4724
+ 313 7234
+ 221 7235
+ 332 7236
+ 331 7237
+ 330 7238
+ 217 7239
+ 5 7240
+ 233 316
+ 95 7242
+ 17 7243
+ 7241 7244
= 7245 1
+ 7228 7232
+ 1 7247
+ 7240 7244
+ 5 7249
= 7250 8
= 7249 1
+ 5 5335
+ 214 7253
+ 217 25
+ 17 407
= 7255 7256
spec 2444 5 2445
spec 7257 5335 7258
+ 7227 7232
+ 214 7260
+ 7239 7244
+ 217 7262
= 7263 407
= 7262 1
+ 5 5334
+ 215 7266
spec 4072 5334 4073
+ 7226 7232
+ 215 7269
+ 7238 7244
+ 330 7271
= 7272 414
= 7271 1
+ 5 5333
+ 216 7275
spec 4085 5333 4086
+ 7225 7232
+ 216 7278
+ 7237 7244
+ 331 7280
= 7281 421
= 7280 1
+ 5 296
+ 217 7284
+ 332 25
+ 17 423
= 7286 7287
spec 2501 5 2502
spec 7288 296 7289
+ 7224 7232
+ 217 7291
+ 7236 7244
+ 332 7293
= 7294 423
= 7293 1
+ 123 294
+ 5 7297
+ 218 7298
+ 95 327
+ 17 7300
+ 221 7301
= 7302 1
+ 218 7297
+ 5 7304
+ 221 7300
+ 17 7306
= 7307 25
spec 4559 294 4560
refl 7305
law 7310
subst 7308 7304 296 7309 7311
spec 592 7297 593
subst 7303 7305 7284 7312 7313
+ 7223 7232
+ 218 7315
+ 7235 7244
+ 221 7317
= 7318 540
= 7317 1
+ 123 293
+ 5 7321
+ 221 7322
+ 95 326
+ 17 7324
+ 313 7325
= 7326 1
+ 221 7321
+ 5 7328
+ 313 7324
+ 17 7330
= 7331 25
+ 313 425
+ 95 544
= 7333 7334
spec 690 123 691
spec 7335 293 7336
refl 7329
law 7338
subst 7332 7328 7297 7337 7339
spec 753 7321 754
subst 7327 7329 7298 7340 7341
+ 7222 7232
+ 221 7343
+ 7234 7244
+ 313 7345
= 7346 544
= 7345 1
+ 123 292
+ 5 7349
+ 98 7350
+ 95 325
+ 17 7352
+ 88 7353
= 7354 1
+ 98 7349
+ 5 7356
+ 88 7352
+ 17 7358
= 7359 25
spec 4224 292 4225
refl 7357
law 7362
subst 7360 7356 7321 7361 7363
spec 908 7349 909
subst 7355 7357 7322 7364 7365
+ 4720 7232
+ 98 7367
+ 4724 7244
+ 88 7369
= 7370 838
= 7369 1
+ 222 290
+ 123 7373
+ 5 7374
+ 225 7375
+ 233 323
+ 95 7377
+ 17 7378
+ 237 7379
= 7380 1
+ 225 7374
+ 5 7382
+ 237 7378
+ 17 7384
= 7385 25
= 7384 1
+ 225 7373
+ 123 7388
+ 237 7377
+ 95 7390
= 7391 425
+ 237 1004
+ 233 1188
= 7393 7394
spec 1195 222 1196
spec 7395 290 7396
refl 7389
law 7398
subst 7392 7388 292 7397 7399
spec 4322 7373 4323
subst 7387 7389 7349 7400 7401
refl 7383
law 7403
subst 7386 7382 7349 7402 7404
spec 1276 7374 1277
subst 7381 7383 7350 7405 7406
+ 4719 7232
+ 225 7408
+ 4723 7244
+ 237 7410
= 7411 1188
= 7410 1
+ 222 289
+ 123 7414
+ 5 7415
+ 231 7416
+ 233 322
+ 95 7418
+ 17 7419
+ 315 7420
= 7421 1
+ 231 7415
+ 5 7423
+ 315 7419
+ 17 7425
= 7426 25
= 7425 1
+ 231 7414
+ 123 7429
+ 315 7418
+ 95 7431
= 7432 425
+ 315 1004
+ 233 1398
= 7434 7435
spec 1407 222 1408
spec 7436 289 7437
refl 7430
law 7439
subst 7433 7429 7373 7438 7440
spec 4371 7414 4372
subst 7428 7430 7374 7441 7442
refl 7424
law 7444
subst 7427 7423 7374 7443 7445
spec 1506 7415 1507
subst 7422 7424 7375 7446 7447
+ 288 7232
+ 231 7449
+ 321 7244
+ 315 7451
= 7452 1398
= 7451 1
+ 233 236
+ 222 7455
+ 123 7456
+ 5 7457
+ 235 7458
+ 316 320
+ 233 7460
+ 95 7461
+ 17 7462
+ 318 7463
= 7464 1
+ 235 7457
+ 5 7466
+ 318 7462
+ 17 7468
= 7469 25
= 7468 1
+ 235 7456
+ 123 7472
+ 318 7461
+ 95 7474
= 7475 425
= 7474 1
+ 235 7455
+ 222 7478
+ 318 7460
+ 233 7480
= 7481 1004
+ 318 1008
+ 316 1884
= 7483 7484
spec 1893 233 1894
spec 7485 236 7486
refl 7479
law 7488
subst 7482 7478 289 7487 7489
spec 4807 7455 4808
subst 7477 7479 7414 7490 7491
refl 7473
law 7493
subst 7476 7472 7414 7492 7494
spec 4469 7456 4470
subst 7471 7473 7415 7495 7496
refl 7467
law 7498
subst 7470 7466 7415 7497 7499
spec 2010 7457 2011
subst 7465 7467 7416 7500 7501
+ 236 7232
+ 235 7503
+ 320 7244
+ 318 7505
= 7506 1884
= 7505 1
+ 236 7231
+ 5 7509
+ 320 7243
+ 17 7511
= 7512 25
= 7511 1
+ 236 7230
+ 123 7515
+ 320 7242
+ 95 7517
= 7518 425
= 7517 1
+ 236 233
+ 222 7521
+ 320 316
+ 233 7523
= 7524 1004
spec 4491 233 4492
refl 7522
law 7527
subst 7525 7521 7455 7526 7528
spec 4843 233 4844
subst 7520 7522 7456 7529 7530
refl 7516
law 7532
subst 7519 7515 7456 7531 7533
spec 4508 7230 4509
subst 7514 7516 7457 7534 7535
refl 7510
law 7537
subst 7513 7509 7457 7536 7538
spec 2239 7231 2240
subst 7508 7510 7458 7539 7540
refl 7504
law 7542
subst 7507 7503 7458 7541 7543
spec 2257 7232 2263
subst 7454 7504 7459 7544 7545
subst 7454 7459 7416 7502 7546
refl 7450
law 7548
subst 7453 7449 7416 7547 7549
+ 4723 1
+ 315 2255
= 7551 7552
spec 2291 288 2292
spec 7553 7232 7554
subst 7413 7450 7417 7550 7555
subst 7413 7417 7375 7448 7556
refl 7409
law 7558
subst 7412 7408 7375 7557 7559
+ 4724 1
+ 237 7551
= 7561 7562
spec 2306 4719 2307
spec 7563 7232 7564
subst 7372 7409 7376 7560 7565
subst 7372 7376 7350 7407 7566
refl 7368
law 7568
subst 7371 7367 7350 7567 7569
+ 7234 1
+ 88 7561
= 7571 7572
spec 2336 4720 2337
spec 7573 7232 7574
subst 7348 7368 7351 7570 7575
subst 7348 7351 7322 7366 7576
refl 7344
law 7578
subst 7347 7343 7322 7577 7579
+ 7235 1
+ 313 7571
= 7581 7582
spec 2351 7222 2352
spec 7583 7232 7584
subst 7320 7344 7323 7580 7585
subst 7320 7323 7298 7342 7586
refl 7316
law 7588
subst 7319 7315 7298 7587 7589
+ 7236 1
+ 221 7581
= 7591 7592
spec 2366 7223 2367
spec 7593 7232 7594
subst 7296 7316 7299 7590 7595
subst 7296 7299 7284 7314 7596
refl 7292
law 7598
subst 7295 7291 7284 7597 7599
+ 7237 1
+ 332 7591
= 7601 7602
spec 2960 7224 2961
spec 7603 7232 7604
subst 7283 7292 7285 7600 7605
subst 7283 7285 7275 7290 7606
refl 7279
law 7608
subst 7282 7278 7275 7607 7609
+ 7238 1
+ 331 7601
= 7611 7612
spec 2975 7225 2976
spec 7613 7232 7614
subst 7274 7279 7276 7610 7615
subst 7274 7276 7266 7277 7616
refl 7270
law 7618
subst 7273 7269 7266 7617 7619
+ 7239 1
+ 330 7611
= 7621 7622
spec 2990 7226 2991
spec 7623 7232 7624
subst 7265 7270 7267 7620 7625
subst 7265 7267 7253 7268 7626
refl 7261
law 7628
subst 7264 7260 7253 7627 7629
+ 7240 1
+ 217 7621
= 7631 7632
spec 3005 7227 3006
spec 7633 7232 7634
subst 7252 7261 7254 7630 7635
subst 7252 7254 5337 7259 7636
refl 7248
law 7638
subst 7251 7247 5337 7637 7639
+ 7241 1
+ 5 7631
= 7641 7642
spec 22 7228 3085
spec 7643 7232 7644
subst 7246 7248 5338 7640 7645
+ 7229 124
+ 7241 210
= 7648 7641
= 210 1
+ 5 7230
+ 7651 123
+ 17 7242
+ 7653 95
= 7654 1
+ 7230 123
+ 5 7656
+ 7242 95
+ 17 7658
= 7659 25
= 7658 1
+ 123 233
+ 222 7662
spec 4273 233 4274
+ 233 123
+ 222 7665
+ 316 95
+ 233 7667
= 7668 1004
+ 1 316
= 1008 7670
spec 15 233 171
spec 7671 123 7672
refl 7666
law 7674
subst 7669 7665 7662 7673 7675
+ 7242 1
= 7677 4757
spec 2321 233 2322
spec 7678 123 7679
subst 7661 7666 7663 7676 7680
subst 7661 7663 7231 7664 7681
refl 7657
law 7683
subst 7660 7656 7231 7682 7684
+ 7653 1
+ 17 7677
= 7686 7687
spec 3020 7230 3021
spec 7688 123 7689
subst 7655 7657 7232 7685 7690
= 210 4581
= 209 1
+ 7230 5
+ 7242 17
= 7695 1
+ 5 233
+ 222 7697
spec 1083 233 1084
+ 233 5
+ 222 7700
+ 316 17
+ 233 7702
= 7703 1004
spec 7671 5 7672
refl 7701
law 7706
subst 7704 7700 7697 7705 7707
spec 7678 5 7679
subst 7696 7701 7698 7708 7709
subst 7696 7698 7651 7699 7710
= 209 4109
= 208 1
+ 233 222
spec 7671 222 7672
+ 233 120
+ 316 119
= 7717 1008
refl 7716
law 7719
subst 7718 120 222 5003 7720
+ 1 119
= 208 7722
refl 121
law 7724
subst 7723 119 233 5225 7725
subst 7713 7716 7714 7721 7726
subst 7713 7714 7230 7715 7727
refl 122
law 7729
subst 7712 121 7230 7728 7730
subst 7693 7694 7651 7711 7731
refl 124
law 7733
subst 7692 122 7651 7732 7734
subst 7650 7652 7232 7691 7735
refl 7647
law 7737
subst 7649 124 7232 7736 7738
+ 1 210
= 211 7740
= 206 1
+ 217 98
+ 214 7743
+ 1 7744
+ 221 4720
+ 218 7746
+ 216 7747
+ 215 7748
+ 7745 7749
+ 332 88
+ 217 7751
+ 5 7752
+ 313 4724
+ 221 7754
+ 331 7755
+ 330 7756
+ 7753 7757
= 7758 1
+ 7744 7749
+ 1 7760
+ 7752 7757
+ 5 7762
= 7763 8
= 7762 1
+ 7743 7749
+ 214 7766
+ 7751 7757
+ 217 7768
= 7769 407
= 7768 1
+ 216 7224
+ 215 7772
+ 217 7773
+ 331 7236
+ 330 7775
+ 332 7776
= 7777 1
+ 217 7772
+ 215 7779
+ 332 7775
+ 330 7781
= 7782 414
+ 332 421
+ 331 423
= 7784 7785
spec 2501 216 2502
spec 7786 7224 7787
refl 7780
law 7789
subst 7783 7779 7226 7788 7790
+ 332 414
+ 330 423
= 7792 7793
spec 2501 215 2502
spec 7794 7772 7795
subst 7778 7780 7227 7791 7796
+ 98 7749
+ 217 7798
+ 88 7757
+ 332 7800
= 7801 423
= 7800 1
+ 98 7748
+ 215 7804
+ 88 7756
+ 330 7806
= 7807 414
= 7806 1
+ 98 7747
+ 216 7810
+ 88 7755
+ 331 7812
= 7813 421
= 7812 1
+ 98 7746
+ 218 7816
+ 88 7754
+ 221 7818
= 7819 540
spec 4207 4720 4208
refl 7817
law 7822
subst 7820 7816 7223 7821 7823
spec 4215 7746 4216
subst 7815 7817 7224 7824 7825
refl 7811
law 7827
subst 7814 7810 7224 7826 7828
spec 881 7747 882
subst 7809 7811 7772 7829 7830
refl 7805
law 7832
subst 7808 7804 7772 7831 7833
spec 890 7748 891
subst 7803 7805 7773 7834 7835
refl 7799
law 7837
subst 7802 7798 7773 7836 7838
+ 7751 1
= 7840 871
spec 2960 98 2961
spec 7841 7749 7842
subst 7771 7799 7774 7839 7843
subst 7771 7774 7227 7797 7844
refl 7767
law 7846
subst 7770 7766 7227 7845 7847
+ 7752 1
+ 217 7840
= 7849 7850
spec 3005 7743 3006
spec 7851 7749 7852
subst 7765 7767 7228 7848 7853
refl 7761
law 7855
subst 7764 7760 7228 7854 7856
+ 7753 1
+ 5 7849
= 7858 7859
spec 22 7744 3085
spec 7860 7749 7861
subst 7759 7761 7229 7857 7862
+ 7745 117
+ 7753 205
= 7865 7858
= 205 1
+ 225 236
+ 218 7868
+ 216 7869
+ 231 235
+ 221 7871
+ 215 7872
+ 7870 7873
+ 237 320
+ 221 7875
+ 331 7876
+ 315 318
+ 313 7878
+ 330 7879
+ 7877 7880
= 7881 1
+ 215 7747
+ 216 7883
+ 331 414
+ 330 421
= 7885 7886
spec 2484 215 2485
spec 7887 7747 7888
+ 7869 7873
+ 216 7890
+ 7876 7880
+ 331 7892
= 7893 421
= 7892 1
+ 215 7746
+ 218 7896
spec 574 7746 575
+ 7868 7873
+ 218 7899
+ 7875 7880
+ 221 7901
= 7902 540
= 7901 1
+ 221 4719
+ 215 7905
+ 225 7906
+ 313 4723
+ 330 7908
+ 237 7909
= 7910 1
+ 225 7905
+ 215 7912
+ 237 7908
+ 330 7914
= 7915 414
spec 4305 4719 4306
refl 7913
law 7918
subst 7916 7912 7746 7917 7919
spec 1258 7905 1259
subst 7911 7913 7896 7920 7921
+ 236 7873
+ 225 7923
+ 320 7880
+ 237 7925
= 7926 1188
= 7925 1
+ 236 7872
+ 215 7929
+ 320 7879
+ 330 7931
= 7932 414
= 7931 1
+ 236 7871
+ 221 7935
+ 320 7878
+ 313 7937
= 7938 544
= 7937 1
+ 236 235
+ 231 7941
+ 320 318
+ 315 7943
= 7944 1398
spec 4491 235 4492
refl 7942
law 7947
subst 7945 7941 288 7946 7948
+ 320 1398
+ 315 2113
= 7950 7951
spec 2122 231 2123
spec 7952 235 7953
subst 7940 7942 4719 7949 7954
refl 7936
law 7956
subst 7939 7935 4719 7955 7957
+ 320 544
+ 313 2113
= 7959 7960
spec 2122 221 2123
spec 7961 7871 7962
subst 7934 7936 7905 7958 7963
refl 7930
law 7965
subst 7933 7929 7905 7964 7966
spec 2221 7872 2222
subst 7928 7930 7906 7967 7968
refl 7924
law 7970
subst 7927 7923 7906 7969 7971
+ 7875 1
= 7973 4833
spec 2306 236 2307
spec 7974 7873 7975
subst 7904 7924 7907 7972 7976
subst 7904 7907 7896 7922 7977
refl 7900
law 7979
subst 7903 7899 7896 7978 7980
+ 7876 1
+ 221 7973
= 7982 7983
spec 2366 7868 2367
spec 7984 7873 7985
subst 7895 7900 7897 7981 7986
subst 7895 7897 7883 7898 7987
refl 7891
law 7989
subst 7894 7890 7883 7988 7990
+ 7877 1
+ 331 7982
= 7992 7993
spec 2975 7869 2976
spec 7994 7873 7995
subst 7882 7891 7884 7991 7996
subst 7882 7884 7749 7889 7997
+ 7870 116
+ 7877 204
= 8000 7992
= 204 1
* 69 3441
* 173 3446
= 8004 1
* 69 3440
+ 137 8006
* 173 3445
+ 272 8008
= 8009 1
+ 215 8006
+ 330 8008
= 8012 414
= 8008 1
* 69 3439
+ 131 8015
* 173 3444
+ 267 8017
= 8018 1
+ 221 8015
+ 313 8017
= 8021 544
= 8017 1
* 69 3438
* 69 335
+ 8024 8025
* 173 3443
* 173 3046
+ 8027 8028
= 8029 1
+ 231 8025
+ 315 8028
= 8032 1398
= 8028 1
* 78 81
* 76 179
= 8036 3480
refl 8035
law 8038
subst 8037 81 226 3851 8039
* 3544 73
spec 3815 73 3816
* 3558 73
* 3819 70
= 8044 3506
refl 8043
law 8046
subst 8045 3558 3544 3822 8047
= 1 8044
spec 3829 73 3836
subst 8049 8043 8025 8050 8047
subst 8034 8043 8041 8048 8051
subst 8034 8041 8035 8042 8052
subst 8034 8035 235 8040 8053
refl 8031
law 8055
subst 8033 8025 235 8054 8056
+ 1 8028
= 8029 8058
= 8027 1
* 85 71
* 78 174
= 8062 3536
refl 8061
law 8064
subst 8063 71 230 3807 8065
* 3855 70
spec 3860 70 3861
* 3863 70
* 3865 72
= 8070 3560
refl 8069
law 8072
subst 8071 3863 3855 3868 8073
= 1 8070
spec 3875 70 3876
subst 8075 8069 8024 8076 8073
subst 8060 8069 8067 8074 8077
subst 8060 8067 8061 8068 8078
subst 8060 8061 231 8066 8079
refl 8026
law 8081
subst 8059 8024 231 8080 8082
subst 8030 8031 7871 8057 8083
* 173 3580
+ 8027 3585
= 8085 8086
spec 3894 3438 3895
spec 8087 335 8088
subst 8023 8026 7871 8084 8089
refl 8020
law 8091
subst 8022 8015 7871 8090 8092
+ 1 8017
= 8018 8094
refl 8016
law 8096
subst 8095 131 221 4595 8097
subst 8019 8020 7872 8093 8098
* 173 3603
+ 267 3585
= 8100 8101
spec 3894 90 3895
spec 8102 3439 8103
subst 8014 8016 7872 8099 8104
refl 8011
law 8106
subst 8013 8006 7872 8105 8107
+ 1 8008
= 8009 8109
refl 8007
law 8111
subst 8110 137 215 4142 8112
subst 8010 8011 7873 8108 8113
* 173 2423
+ 272 3585
= 8115 8116
spec 3894 17 3895
spec 8117 3440 8118
subst 8005 8007 7873 8114 8119
= 204 3585
refl 116
law 8122
subst 8121 115 3441 3749 8123
subst 8002 8003 7873 8120 8124
refl 7999
law 8126
subst 8001 116 7873 8125 8127
+ 1 204
= 205 8129
= 198 1
* 72 3764
* 69 3769
= 8133 1
* 72 3763
+ 136 8135
* 69 3768
+ 271 8137
= 8138 1
+ 216 8135
+ 331 8137
= 8141 421
= 8137 1
* 72 3762
+ 132 8144
* 69 3767
+ 131 8146
= 8147 1
+ 218 8144
+ 221 8146
= 8150 540
= 8146 1
* 72 3760
* 72 3761
+ 8153 8154
* 69 3766
+ 3791 8156
= 8157 1
+ 225 8154
+ 237 8156
= 8160 1188
= 8156 1
* 78 80
* 76 178
= 8164 3480
refl 8163
law 8166
subst 8165 80 228 3538 8167
* 3443 70
spec 3494 70 3501
* 200 70
* 3504 72
= 8172 3560
refl 8171
law 8174
subst 8173 200 3443 3508 8175
= 1 8172
spec 3515 70 3522
subst 8177 8171 8154 8178 8175
subst 8162 8171 8169 8176 8179
subst 8162 8169 8163 8170 8180
subst 8162 8163 236 8168 8181
refl 8159
law 8183
subst 8161 8154 236 8182 8184
+ 1 8156
= 8157 8186
= 3791 1
* 85 74
= 3801 3536
refl 8189
law 8191
subst 8190 74 224 3486 8192
* 3542 73
spec 3547 73 3554
* 3556 73
= 3818 3506
refl 8196
law 8198
subst 8197 3556 3542 3562 8199
= 1 3818
spec 3569 73 3570
subst 8201 8196 8153 8202 8199
subst 8188 8196 8194 8200 8203
subst 8188 8194 8189 8195 8204
subst 8188 8189 225 8193 8205
refl 8155
law 8207
subst 8187 8153 225 8206 8208
subst 8158 8159 7868 8185 8209
* 69 3886
+ 3791 3482
= 8211 8212
spec 3588 3760 3589
spec 8213 3761 8214
subst 8152 8155 7868 8210 8215
refl 8149
law 8217
subst 8151 8144 7868 8216 8218
+ 1 8146
= 8147 8220
refl 8145
law 8222
subst 8221 132 218 4589 8223
subst 8148 8149 7869 8219 8224
* 69 3909
+ 131 3482
= 8226 8227
spec 3588 92 3589
spec 8228 3762 8229
subst 8143 8145 7869 8225 8230
refl 8140
law 8232
subst 8142 8135 7869 8231 8233
+ 1 8137
= 8138 8235
refl 8136
law 8237
subst 8236 136 216 4148 8238
subst 8139 8140 7870 8234 8239
* 69 3926
+ 271 3482
= 8241 8242
spec 3588 99 3589
spec 8243 3763 8244
subst 8134 8136 7870 8240 8245
= 198 3482
refl 110
law 8248
subst 8247 109 3764 4049 8249
subst 8131 8132 7870 8246 8250
refl 117
law 8252
subst 8130 110 7870 8251 8253
subst 7867 7999 7874 8128 8254
subst 7867 7874 7749 7998 8255
refl 7864
law 8257
subst 7866 117 7749 8256 8258
+ 1 205
= 206 8260
= 193 1
+ 7744 1
+ 7752 5
= 8264 1
+ 1 7743
+ 214 8266
spec 2440 7743 2446
+ 7743 1
+ 214 8269
+ 7751 5
+ 217 8271
= 8272 407
= 8271 1
+ 217 3691
spec 2443 98 2503
+ 217 3603
+ 332 4088
= 8278 423
= 838 4709
spec 15 98 171
spec 8280 1 8281
refl 8277
law 8283
subst 8279 3603 3691 8282 8284
spec 7841 1 7842
subst 8274 8277 8275 8285 8286
subst 8274 8275 8266 8276 8287
refl 8270
law 8289
subst 8273 8269 8266 8288 8290
spec 7851 1 7852
subst 8265 8270 8267 8291 8292
subst 8265 8267 7745 8268 8293
= 193 13
= 192 1
+ 214 217
+ 98 8297
+ 217 332
+ 88 8299
= 8300 1
+ 98 217
+ 214 8302
+ 88 332
+ 217 8304
= 8305 407
spec 8280 217 8281
refl 8303
law 8308
subst 8306 8302 7743 8307 8309
spec 899 217 900
subst 8301 8303 7744 8310 8311
= 192 838
= 191 1
+ 217 214
+ 1 332
= 423 8316
spec 15 217 171
spec 8317 214 8318
+ 217 101
+ 332 100
= 8321 423
refl 8320
law 8323
subst 8322 101 214 3615 8324
+ 1 100
= 191 8326
refl 102
law 8328
subst 8327 100 217 3921 8329
subst 8314 8320 8315 8325 8330
subst 8314 8315 8297 8319 8331
refl 103
law 8333
subst 8313 102 8297 8332 8334
subst 8296 8298 7744 8312 8335
refl 104
law 8337
subst 8295 103 7744 8336 8338
subst 8262 8263 7745 8294 8339
refl 118
law 8341
subst 8261 104 7745 8340 8342
subst 7742 7864 7750 8259 8343
subst 7742 7750 7229 7863 8344
refl 125
law 8346
subst 7741 118 7229 8345 8347
subst 7221 7647 7233 7739 8348
subst 7221 7233 5338 7646 8349
refl 7218
law 8351
subst 7220 125 5338 8350 8352
+ 1 211
= 212 8354
= 189 1
+ 219 220
+ 95 8357
+ 302 8358
+ 333 334
+ 92 8360
+ 346 8361
= 8362 1
+ 220 301
+ 219 8364
+ 95 8365
+ 88 8366
+ 334 345
+ 333 8368
+ 92 8369
+ 85 8370
= 8371 1
+ 88 8365
+ 95 8373
+ 85 8369
+ 92 8375
= 8376 429
= 8375 1
+ 88 8364
+ 219 8379
+ 85 8368
+ 333 8381
= 8382 678
spec 3223 301 3224
refl 8380
law 8385
subst 8383 8379 303 8384 8386
spec 3231 8364 3232
subst 8378 8380 304 8387 8388
refl 8374
law 8390
subst 8377 8373 304 8389 8391
spec 2603 8365 2610
subst 8372 8374 305 8392 8393
+ 301 8358
+ 88 8395
+ 345 8361
+ 85 8397
= 8398 842
= 8397 1
+ 220 300
+ 219 8401
+ 95 8402
+ 223 8403
+ 334 344
+ 333 8405
+ 92 8406
+ 335 8407
= 8408 1
+ 223 8402
+ 95 8410
+ 335 8406
+ 92 8412
= 8413 429
= 8412 1
+ 223 8401
+ 219 8416
+ 335 8405
+ 333 8418
= 8419 678
+ 335 680
+ 334 1186
= 8421 8422
spec 3051 220 3052
spec 8423 300 8424
refl 8417
law 8426
subst 8420 8416 8364 8425 8427
+ 335 678
+ 333 1186
= 8429 8430
spec 3051 219 3052
spec 8431 8401 8432
subst 8415 8417 8365 8428 8433
refl 8411
law 8435
subst 8414 8410 8365 8434 8436
spec 3045 8402 3053
subst 8409 8411 8366 8437 8438
+ 300 8358
+ 223 8440
+ 344 8361
+ 335 8442
= 8443 1186
= 8442 1
+ 220 299
+ 219 8446
+ 95 8447
+ 227 8448
+ 334 343
+ 333 8450
+ 92 8451
+ 336 8452
= 8453 1
+ 227 8447
+ 95 8455
+ 336 8451
+ 92 8457
= 8458 429
= 8457 1
+ 227 8446
+ 219 8461
+ 336 8450
+ 333 8463
= 8464 678
spec 3341 299 3342
refl 8462
law 8467
subst 8465 8461 8401 8466 8468
+ 336 678
+ 333 1394
= 8470 8471
spec 2652 219 2653
spec 8472 8446 8473
subst 8460 8462 8402 8469 8474
refl 8456
law 8476
subst 8459 8455 8402 8475 8477
spec 2661 8447 2662
subst 8454 8456 8403 8478 8479
+ 299 8358
+ 227 8481
+ 343 8361
+ 336 8483
= 8484 1394
= 8483 1
+ 220 298
+ 219 8487
+ 95 8488
+ 229 8489
+ 334 342
+ 333 8491
+ 92 8492
+ 337 8493
= 8494 1
+ 229 8488
+ 95 8496
+ 337 8492
+ 92 8498
= 8499 429
= 8498 1
+ 229 8487
+ 219 8502
+ 337 8491
+ 333 8504
= 8505 678
+ 337 680
+ 334 1396
= 8507 8508
spec 2708 220 2709
spec 8509 298 8510
refl 8503
law 8512
subst 8506 8502 8446 8511 8513
+ 337 678
+ 333 1396
= 8515 8516
spec 2708 219 2709
spec 8517 8487 8518
subst 8501 8503 8447 8514 8519
refl 8497
law 8521
subst 8500 8496 8447 8520 8522
spec 2717 8488 2718
subst 8495 8497 8448 8523 8524
+ 298 8358
+ 229 8526
+ 342 8361
+ 337 8528
= 8529 1396
= 8528 1
+ 220 297
+ 219 8532
+ 95 8533
+ 232 8534
+ 334 341
+ 333 8536
+ 92 8537
+ 338 8538
= 8539 1
+ 232 8533
+ 95 8541
+ 338 8537
+ 92 8543
= 8544 429
= 8543 1
+ 232 8532
+ 219 8547
+ 338 8536
+ 333 8549
= 8550 678
+ 338 680
+ 334 1633
= 8552 8553
spec 6555 220 6556
spec 8554 297 8555
refl 8548
law 8557
subst 8551 8547 8487 8556 8558
+ 338 678
+ 333 1633
= 8560 8561
spec 6555 219 6556
spec 8562 8532 8563
subst 8546 8548 8488 8559 8564
refl 8542
law 8566
subst 8545 8541 8488 8565 8567
+ 338 429
+ 92 1633
= 8569 8570
spec 6555 95 6556
spec 8571 8533 8572
subst 8540 8542 8489 8568 8573
+ 297 8358
+ 232 8575
+ 341 8361
+ 338 8577
= 8578 1633
= 8577 1
+ 220 237
+ 219 8581
+ 95 8582
+ 234 8583
+ 334 340
+ 333 8585
+ 92 8586
+ 339 8587
= 8588 1
+ 234 8582
+ 95 8590
+ 339 8586
+ 92 8592
= 8593 429
= 8592 1
+ 234 8581
+ 219 8596
+ 339 8585
+ 333 8598
= 8599 678
+ 339 680
+ 334 1882
= 8601 8602
spec 2772 220 2773
spec 8603 237 8604
refl 8597
law 8606
subst 8600 8596 8532 8605 8607
+ 339 678
+ 333 1882
= 8609 8610
spec 2772 219 2773
spec 8611 8581 8612
subst 8595 8597 8533 8608 8613
refl 8591
law 8615
subst 8594 8590 8533 8614 8616
spec 2790 8582 2791
subst 8589 8591 8534 8617 8618
+ 237 8358
+ 234 8620
+ 340 8361
+ 339 8622
= 8623 1882
= 8622 1
+ 237 8357
+ 95 8626
+ 340 8360
+ 92 8628
= 8629 429
= 8628 1
+ 237 220
+ 219 8632
+ 340 334
+ 333 8634
= 8635 678
spec 2827 220 2828
refl 8633
law 8638
subst 8636 8632 8581 8637 8639
+ 340 678
+ 333 1192
= 8641 8642
spec 2841 219 2842
spec 8643 220 8644
subst 8631 8633 8582 8640 8645
refl 8627
law 8647
subst 8630 8626 8582 8646 8648
spec 2851 8357 2852
subst 8625 8627 8583 8649 8650
refl 8621
law 8652
subst 8624 8620 8583 8651 8653
spec 2866 8358 2872
subst 8580 8621 8584 8654 8655
subst 8580 8584 8534 8619 8656
refl 8576
law 8658
subst 8579 8575 8534 8657 8659
spec 7133 8358 7139
subst 8531 8576 8535 8660 8661
subst 8531 8535 8489 8574 8662
refl 8527
law 8664
subst 8530 8526 8489 8663 8665
spec 7148 8358 7149
subst 8486 8527 8490 8666 8667
subst 8486 8490 8448 8525 8668
refl 8482
law 8670
subst 8485 8481 8448 8669 8671
spec 7158 8358 7159
subst 8445 8482 8449 8672 8673
subst 8445 8449 8403 8480 8674
refl 8441
law 8676
subst 8444 8440 8403 8675 8677
spec 7168 8358 7169
subst 8400 8441 8404 8678 8679
subst 8400 8404 8366 8439 8680
refl 8396
law 8682
subst 8399 8395 8366 8681 8683
spec 7178 8358 7179
subst 8363 8396 8367 8684 8685
subst 8363 8367 305 8394 8686
+ 302 96
+ 346 188
= 8689 7176
= 188 1
+ 8357 95
+ 8360 92
= 8693 1
+ 95 220
+ 219 8695
spec 2525 220 2533
+ 220 95
+ 219 8698
+ 334 92
+ 333 8700
= 8701 678
+ 1 334
= 680 8703
spec 15 220 171
spec 8704 95 8705
refl 8699
law 8707
subst 8702 8698 8695 8706 8708
+ 8360 1
+ 333 680
= 8710 8711
spec 2945 220 2946
spec 8712 95 8713
subst 8694 8699 8696 8709 8714
subst 8694 8696 8358 8697 8715
= 188 3089
= 187 1
+ 220 219
spec 8704 219 8705
+ 220 93
+ 334 186
= 8722 680
refl 8721
law 8724
subst 8723 93 219 3904 8725
+ 1 186
= 187 8727
refl 94
law 8729
subst 8728 91 220 3598 8730
subst 8718 8721 8719 8726 8731
subst 8718 8719 8357 8720 8732
refl 96
law 8734
subst 8717 94 8357 8733 8735
subst 8691 8692 8358 8716 8736
refl 8688
law 8738
subst 8690 96 8358 8737 8739
+ 1 188
= 189 8741
= 184 1
+ 301 88
+ 345 85
= 8745 1
+ 88 300
+ 223 8747
+ 335 842
+ 85 1186
= 8749 8750
spec 3051 88 3052
spec 8751 300 8752
+ 300 88
+ 223 8754
+ 344 85
+ 335 8756
= 8757 1186
= 8756 1
+ 88 299
+ 227 8760
+ 336 842
+ 85 1394
= 8762 8763
spec 2652 88 2653
spec 8764 299 8765
+ 299 88
+ 227 8767
+ 343 85
+ 336 8769
= 8770 1394
= 8769 1
+ 88 298
+ 229 8773
+ 337 842
+ 85 1396
= 8775 8776
spec 2708 88 2709
spec 8777 298 8778
+ 298 88
+ 229 8780
+ 342 85
+ 337 8782
= 8783 1396
= 8782 1
+ 88 297
+ 232 8786
+ 338 842
+ 85 1633
= 8788 8789
spec 6555 88 6556
spec 8790 297 8791
+ 297 88
+ 232 8793
+ 341 85
+ 338 8795
= 8796 1633
= 8795 1
+ 88 237
+ 234 8799
+ 339 842
+ 85 1882
= 8801 8802
spec 2772 88 2773
spec 8803 237 8804
+ 237 88
+ 234 8806
+ 340 85
+ 339 8808
= 8809 1882
spec 2827 88 2828
refl 8807
law 8812
subst 8810 8806 8799 8811 8813
spec 2866 88 2872
subst 8798 8807 8800 8814 8815
subst 8798 8800 8786 8805 8816
refl 8794
law 8818
subst 8797 8793 8786 8817 8819
spec 7133 88 7139
subst 8785 8794 8787 8820 8821
subst 8785 8787 8773 8792 8822
refl 8781
law 8824
subst 8784 8780 8773 8823 8825
spec 7148 88 7149
subst 8772 8781 8774 8826 8827
subst 8772 8774 8760 8779 8828
refl 8768
law 8830
subst 8771 8767 8760 8829 8831
spec 7158 88 7159
subst 8759 8768 8761 8832 8833
subst 8759 8761 8747 8766 8834
refl 8755
law 8836
subst 8758 8754 8747 8835 8837
spec 7168 88 7169
subst 8746 8755 8748 8838 8839
subst 8746 8748 302 8753 8840
= 184 4093
= 183 1
+ 227 229
+ 223 8844
+ 298 8845
+ 336 337
+ 335 8847
+ 342 8848
= 8849 1
+ 223 2392
+ 232 8851
+ 335 2406
+ 338 8853
= 8854 1
+ 232 2392
+ 223 8856
+ 338 2406
+ 335 8858
= 8859 1186
= 8858 1
+ 232 2391
+ 227 8862
+ 338 2405
+ 336 8864
= 8865 1394
+ 338 1396
+ 337 1633
= 8867 8868
spec 6555 229 6556
spec 8869 297 8870
refl 8863
law 8872
subst 8866 8862 299 8871 8873
+ 338 1394
+ 336 1633
= 8875 8876
spec 6555 227 6556
spec 8877 2391 8878
subst 8861 8863 300 8874 8879
refl 8857
law 8881
subst 8860 8856 300 8880 8882
+ 338 1186
= 8884 3068
spec 6555 223 6556
spec 8885 2392 8886
subst 8855 8857 301 8883 8887
+ 297 8845
+ 232 8889
+ 341 8848
+ 338 8891
= 8892 1633
= 8891 1
+ 229 237
+ 227 8895
+ 223 8896
+ 234 8897
+ 337 340
+ 336 8899
+ 335 8900
+ 339 8901
= 8902 1
+ 234 8896
+ 223 8904
+ 339 8900
+ 335 8906
= 8907 1186
= 8906 1
+ 234 8895
+ 227 8910
+ 339 8899
+ 336 8912
= 8913 1394
+ 339 1396
+ 337 1882
= 8915 8916
spec 2772 229 2773
spec 8917 237 8918
refl 8911
law 8920
subst 8914 8910 2391 8919 8921
+ 339 1394
+ 336 1882
= 8923 8924
spec 2772 227 2773
spec 8925 8895 8926
subst 8909 8911 2392 8922 8927
refl 8905
law 8929
subst 8908 8904 2392 8928 8930
spec 2781 8896 2782
subst 8903 8905 8851 8931 8932
+ 237 8845
+ 234 8934
+ 340 8848
+ 339 8936
= 8937 1882
= 8936 1
+ 237 8844
+ 223 8940
+ 340 8847
+ 335 8942
= 8943 1186
= 8942 1
+ 237 229
+ 227 8946
+ 340 337
+ 336 8948
= 8949 1394
spec 2827 229 2828
refl 8947
law 8952
subst 8950 8946 8895 8951 8953
+ 340 1394
= 8955 3408
spec 2841 227 2842
spec 8956 229 8957
subst 8945 8947 8896 8954 8958
refl 8941
law 8960
subst 8944 8940 8896 8959 8961
spec 2835 8844 2843
subst 8939 8941 8897 8962 8963
refl 8935
law 8965
subst 8938 8934 8897 8964 8966
spec 2866 8845 2872
subst 8894 8935 8898 8967 8968
subst 8894 8898 8851 8933 8969
refl 8890
law 8971
subst 8893 8889 8851 8970 8972
spec 7133 8845 7139
subst 8850 8890 8852 8973 8974
subst 8850 8852 301 8888 8975
+ 298 86
+ 342 182
= 8978 7131
= 182 1
* 5097 85
* 5100 78
= 8982 1
* 5096 85
+ 146 8984
* 5099 78
+ 111 8986
= 8987 1
+ 223 8984
+ 335 8986
= 8990 1186
= 8986 1
* 226 85
* 228 85
+ 8993 8994
* 317 78
* 319 78
+ 8996 8997
= 8998 1
+ 227 8994
+ 336 8997
= 9001 1394
= 8997 1
* 70 3542
* 72 3544
= 9005 1
* 3438 72
spec 4896 72 4897
* 112 72
* 200 69
= 9010 3483
refl 9009
law 9012
subst 9011 112 3438 3727 9013
= 1 9010
spec 4908 72 4915
subst 9015 9009 9004 9016 9013
subst 9006 9009 9007 9014 9017
subst 9006 9007 229 9008 9018
* 70 3556
* 72 3558
= 9021 3724
refl 9020
law 9023
subst 9022 3556 3542 3562 9024
spec 5155 85 5156
subst 9003 9020 9004 9025 9026
subst 9003 9004 229 9019 9027
refl 9000
law 9029
subst 9002 8994 229 9028 9030
+ 1 8997
= 8998 9032
= 8996 1
* 73 3855
* 70 3857
= 9036 1
* 3760 69
spec 4945 69 4946
* 106 69
* 105 173
= 9041 3804
refl 9040
law 9043
subst 9042 106 3760 4030 9044
= 1 9041
spec 4957 69 4964
subst 9046 9040 9035 9047 9044
subst 9037 9040 9038 9045 9048
subst 9037 9038 227 9039 9049
* 73 3863
* 70 3865
= 9052 3733
refl 9051
law 9054
subst 9053 3863 3855 3868 9055
spec 5198 85 5199
subst 9034 9051 9035 9056 9057
subst 9034 9035 227 9050 9058
refl 8995
law 9060
subst 9033 8993 227 9059 9061
subst 8999 9000 8844 9031 9062
spec 5209 85 5217
subst 8992 8995 8844 9063 9064
refl 8989
law 9066
subst 8991 8984 8844 9065 9067
+ 1 8986
= 8987 9069
refl 8985
law 9071
subst 9070 146 223 3125 9072
subst 8988 8989 8845 9068 9073
spec 5232 85 5239
subst 8983 8985 8845 9074 9075
= 182 5020
refl 86
law 9078
subst 9077 84 5097 5308 9079
subst 8980 8981 8845 9076 9080
refl 8977
law 9082
subst 8979 86 8845 9081 9083
+ 1 182
= 183 9085
= 177 1
* 4864 78
* 4867 76
= 9089 1
* 4863 78
+ 145 9091
* 4866 76
+ 280 9093
= 9094 1
+ 232 9091
+ 338 9093
= 9097 1633
= 9093 1
* 224 78
+ 9100 4882
* 230 76
* 314 76
+ 9102 9103
= 9104 1
+ 234 4882
+ 339 9103
= 9107 1882
= 9103 1
* 72 3812
= 9110 1
* 3761 69
spec 5129 69 5130
* 194 173
= 9114 3804
refl 4949
law 9116
subst 9115 105 3761 4036 9117
= 1 9114
spec 5141 69 5142
subst 9119 4949 4940 9120 9117
subst 9111 4949 9112 9118 9121
subst 9111 9112 237 9113 9122
* 72 3819
= 9124 3724
refl 4970
law 9126
subst 9125 3558 3544 3822 9127
spec 4928 78 4929
subst 9109 4970 4940 9128 9129
subst 9109 4940 237 9123 9130
refl 9106
law 9132
subst 9108 4882 237 9131 9133
+ 1 9103
= 9104 9135
= 9102 1
* 73 3443
* 70 3491
= 9139 1
* 335 72
spec 5172 72 5173
* 111 72
* 199 69
= 9144 3483
refl 9143
law 9146
subst 9145 111 335 3736 9147
= 1 9144
spec 5184 72 5185
subst 9149 9143 9138 9150 9147
subst 9140 9143 9141 9148 9151
subst 9140 9141 234 9142 9152
* 73 200
* 70 3504
= 9155 3733
refl 9154
law 9157
subst 9156 200 3443 3508 9158
spec 4977 78 4978
subst 9137 9154 9138 9159 9160
subst 9137 9138 234 9153 9161
refl 9101
law 9163
subst 9136 9100 234 9162 9164
subst 9105 9106 297 9134 9165
spec 4988 78 4995
subst 9099 9101 297 9166 9167
refl 9096
law 9169
subst 9098 9091 297 9168 9170
+ 1 9093
= 9094 9172
refl 9092
law 9174
subst 9173 145 232 3135 9175
subst 9095 9096 298 9171 9176
spec 5010 78 5017
subst 9090 9092 298 9177 9178
= 177 5242
refl 79
law 9181
subst 9180 77 4864 5085 9182
subst 9087 9088 298 9179 9183
refl 87
law 9185
subst 9086 79 298 9184 9186
subst 8843 8977 8846 9084 9187
subst 8843 8846 301 8976 9188
refl 89
law 9190
subst 8842 87 301 9189 9191
subst 8743 8744 302 8841 9192
refl 97
law 9194
subst 8742 89 302 9193 9195
subst 8356 8688 8359 8740 9196
subst 8356 8359 305 8687 9197
refl 126
law 9199
subst 8355 97 305 9198 9200
subst 213 7218 5339 8353 9201
subst 213 5339 262 7217 9202
subst 213 262 151 5332 9203
gen 9204
gen 9205
gen 9206
gen 9207
gen 9208
gen 9209
gen 9210
gen 9211
gen 9212
gen 9213
gen 9214
gen 9215
gen 9216
gen 9217
gen 9218
gen 9219
gen 9220
gen 9221
mp 170 172 9222
intro 9223
s 1
* 50 9225
* 5 9225
* 17 9227
= 9226 9228
imp 65 9229
all 9230
* 40 0
* 1 0
* 5 9233
= 9232 9234
ind 65
* 50 0
= 9237 1
= 0 1
* 5 0
* 17 0
= 9241 51
= 1 9240
mul0 1
law 9244
refl 9233
law 9246
subst 9243 9233 0 9245 9247
refl 9240
law 9249
subst 9242 0 9233 9248 9250
= 1 9241
mul0 5
law 9253
subst 9252 9240 0 9254 9250
subst 9239 9240 9234 9251 9255
mul0 40
law 9257
subst 9238 0 9234 9256 9258
mp 9235 9236 9259
* 99 17
* 9261 6
= 9262 1
+ 63 50
* 9261 5
+ 9265 9261
= 9266 1
+ 64 50
* 99 50
+ 9269 9261
= 9270 1
+ 40 5
* 17 9272
+ 50 17
* 99 9274
* 99 1
= 9275 9276
* 17 6
= 1 9278
mulS 5 1
law 9280
refl 9227
law 9282
subst 9279 9227 9272 9281 9283
refl 9273
law 9285
subst 9277 9272 9227 9284 9286
= 1 9275
+ 50 1
* 99 9289
+ 9269 9276
= 9290 9291
* 123 8
* 123 5
* 123 1
+ 9294 9295
= 9293 9296
all 9297
spec 55 17 171
spec 9298 40 9299
spec 9292 5 9300
subst 9288 9273 9268 9301 9286
subst 9271 9273 9228 9287 9302
+ 1 9261
= 9266 9304
refl 9264
law 9306
subst 9305 63 64 171 9307
subst 9267 9268 9228 9303 9308
mulS 50 1
law 9310
subst 9263 9264 9228 9309 9311
intro 9312
gen 9313
mp 9231 9260 9314
gen 9315
gen 9316
mp 68 9224 9317
intro 9318
+ 99 17
* 9320 5
= 9321 1
* 1 18
* 5 9320
= 9324 1
* 1 17
+ 9326 45
* 5 99
* 5 17
+ 9328 9329
= 9330 1
+ 51 45
* 99 5
+ 9333 9329
+ 9333 1
= 9334 9335
spec 47 1 171
spec 46 5 9337
refl 9332
law 9339
subst 9336 45 40 9338 9340
+ 1 9329
= 9330 9342
spec 46 17 9337
refl 9327
law 9345
subst 9343 9326 51 9344 9346
subst 9331 9332 58 9341 9347
* 5 2423
+ 9328 40
= 9349 9350
spec 55 1 171
spec 54 17 9352
spec 9351 5 9353
subst 9325 9327 58 9348 9354
* 9320 1
* 1 9320
= 9356 9357
spec 47 18 171
spec 9358 1 9359
subst 9322 9323 58 9355 9360
gen 9361
gen 9362
gen 9363
mp 62 9319 9364
intro 9365
+ 5 9225
* 17 9367
* 17 9225
+ 50 9369
= 9368 9370
imp 53 9371
all 9372
+ 1 0
* 5 9374
+ 40 9240
= 9375 9376
ind 53
+ 5 0
* 17 9379
= 9380 1
= 50 1
+ 40 0
+ 50 0
= 9384 9289
refl 9383
law 9386
subst 9385 0 9240 9255 9387
= 1 9384
add0 40
law 9390
subst 9389 9383 40 9391 9387
subst 9382 9383 9376 9388 9392
= 9380 51
add0 1
law 9395
refl 9375
law 9397
subst 9394 9374 1 9396 9398
subst 9381 40 9376 9393 9399
mp 9377 9378 9400
+ 17 6
* 99 9402
= 9403 1
* 17 9
s 18
* 99 9406
= 9407 1
+ 49 17
* 99 18
+ 9410 99
= 9411 1
+ 52 17
+ 9261 9333
+ 9414 99
= 9415 1
+ 51 17
+ 50 9417
+ 9333 99
+ 9261 9419
+ 9261 1
= 9420 9421
* 99 6
= 1 9423
mulS 17 1
law 9425
refl 9369
law 9427
subst 9424 9369 9417 9426 9428
refl 9418
law 9430
subst 9422 9417 9369 9429 9431
+ 9414 1
+ 9261 9335
= 9433 9434
* 123 99
+ 9436 5
+ 9437 1
+ 9436 8
= 9438 9439
all 9440
spec 23 50 171
spec 9441 51 9442
spec 9435 17 9443
subst 9416 9418 9370 9432 9444
= 9411 3716
refl 9409
law 9447
subst 9446 49 52 171 9448
subst 9412 9413 9370 9445 9449
mulS 17 8
law 9451
subst 9408 9409 9370 9450 9452
= 9403 9276
addS 5 1
law 9455
refl 9368
law 9457
subst 9454 9367 9 9456 9458
subst 9404 9405 9370 9453 9459
intro 9460
gen 9461
mp 9373 9401 9462
gen 9463
gen 9464
mp 56 9366 9465
intro 9466
* 9225 5
= 9227 9468
imp 46 9469
all 9470
= 9233 36
ind 46
= 9240 1
* 0 5
= 1 9475
spec 37 1 171
refl 36
law 9478
subst 9476 36 0 9477 9479
subst 9474 0 36 9480 9245
mp 9472 9473 9481
= 9278 1
= 9274 1
+ 45 5
* 6 17
= 1 9486
spec 43 1 171
spec 42 5 9488
refl 9468
law 9490
subst 9487 9468 9485 9489 9491
= 9274 4109
refl 9272
law 9494
subst 9493 40 45 171 9495
subst 9484 9485 9468 9492 9496
subst 9483 9272 9468 9497 9281
intro 9498
gen 9499
mp 9471 9482 9500
gen 9501
mp 48 9467 9502
intro 9503
* 6 9225
+ 9227 9225
= 9505 9506
imp 42 9507
all 9508
* 9225 0
+ 9233 0
= 9510 9511
ind 42
* 6 0
= 9514 1
+ 9240 0
= 1 9516
add0 9233
law 9518
refl 9511
law 9520
subst 9517 9511 9233 9519 9521
subst 9239 9233 9511 9522 9248
mul0 9225
law 9524
subst 9515 0 9511 9523 9525
mp 9512 9513 9526
s 17
* 9528 6
= 9529 1
+ 39 6
* 9528 5
+ 9532 9528
= 9533 1
+ 41 6
+ 50 5
+ 9536 9528
= 9537 1
+ 41 5
s 9539
+ 9536 17
s 9541
= 9542 1
+ 9272 1
s 9544
+ 9274 5
s 9546
= 9547 1
+ 9272 9225
+ 9274 6
+ 1 6
= 9550 9551
refl 9549
law 9553
subst 9552 9272 9227 9284 9554
= 1 9550
addS 9272 1
law 9557
subst 9556 9549 9545 9558 9554
subst 9548 9549 9506 9555 9559
= 9542 9225
+ 9536 1
+ 9289 5
= 9562 9563
+ 9261 5
+ 9565 1
+ 9421 5
= 9566 9567
all 9568
spec 29 40 171
spec 9569 1 9570
spec 9564 5 9571
refl 9540
law 9573
subst 9561 9539 9544 9572 9574
subst 9543 9545 9506 9560 9575
addS 41 5
law 9577
subst 9538 9540 9506 9576 9578
+ 1 9528
= 9533 9580
refl 9531
law 9582
subst 9581 39 41 171 9583
subst 9534 9535 9506 9579 9584
mulS 6 1
law 9586
subst 9530 9531 9506 9585 9587
intro 9588
gen 9589
mp 9509 9527 9590
gen 9591
mp 44 9504 9592
intro 9593
* 0 9225
= 9595 0
imp 37 9596
all 9597
* 0 0
= 9599 0
ind 37
mul0 0
law 9602
mp 9600 9601 9603
* 0 6
= 9605 1
+ 36 0
+ 9475 0
= 9608 1
add0 36
law 9610
subst 9609 36 0 171 9611
mulS 0 1
law 9613
subst 9606 9607 0 9612 9614
intro 9615
gen 9616
mp 9598 9604 9617
mp 38 9594 9618
intro 9619
+ 99 18
= 9621 1
+ 9320 5
= 9623 1
+ 5 17
+ 9625 1
+ 17 99
+ 9627 1
+ 17 2423
= 9628 9629
spec 3020 17 3021
spec 9630 1 9631
= 9623 13
= 2423 3716
spec 15 17 171
spec 9634 5 9635
refl 19
law 9637
subst 9633 18 9625 9636 9638
subst 9624 9626 31 9632 9639
= 1 9623
+ 9320 1
+ 99 25
= 9642 9643
spec 3686 5 3687
spec 9644 1 9645
subst 9641 19 20 9646 9638
subst 9622 19 31 9640 9647
gen 9648
gen 9649
gen 9650
mp 35 9620 9651
intro 9652
+ 17 13
+ 3017 17
= 1 9655
spec 3686 1 3687
spec 3019 5 9657
refl 26
law 9659
subst 9656 26 9654 9658 9660
= 9621 2423
= 25 4109
spec 15 5 171
spec 9663 1 9664
refl 20
law 9666
subst 9662 8 13 9665 9667
subst 9622 9654 26 9661 9668
subst 9624 20 26 9669 9646
gen 9670
gen 9671
gen 9672
mp 30 9653 9673
intro 9674
+ 18 9225
+ 17 9367
= 9676 9677
imp 21 9678
all 9679
+ 8 0
+ 5 9374
= 9681 9682
ind 21
+ 18 0
= 9685 1
= 18 25
= 1 9379
refl 9374
law 9689
subst 9688 9374 1 9396 9690
refl 8
law 9692
subst 9687 1 9374 9691 9693
add0 8
law 9695
subst 9686 8 9682 9694 9696
mp 9683 9684 9697
+ 9320 6
= 9699 1
s 19
s 9623
= 9702 1
s 20
s 9621
= 9705 1
+ 17 9
+ 99 9406
= 9708 2423
= 1 9402
refl 9367
law 9711
subst 9710 9367 9 9456 9712
refl 9707
law 9714
subst 9709 9 9367 9713 9715
= 1 9708
addS 17 8
law 9718
subst 9717 9707 9704 9719 9715
subst 9706 9707 9677 9716 9720
= 9702 9225
refl 9701
law 9723
subst 9722 19 20 171 9724
subst 9703 9704 9677 9721 9725
addS 18 1
law 9727
subst 9700 9701 9677 9726 9728
intro 9729
gen 9730
mp 9680 9698 9731
gen 9732
gen 9733
mp 24 9675 9734
intro 9735
+ 9225 5
= 9367 9737
imp 14 9738
all 9739
= 9374 2
ind 14
= 9379 1
+ 0 5
= 1 9744
spec 3 1 171
refl 2
law 9747
subst 9745 2 1 9746 9748
subst 9743 1 2 9749 9396
mp 9741 9742 9750
= 9402 1
= 9406 1
s 13
+ 6 17
= 1 9755
spec 11 1 171
spec 10 5 9757
refl 9737
law 9759
subst 9756 9737 9754 9758 9760
= 9406 9225
refl 9
law 9763
subst 9762 8 13 171 9764
subst 9753 9754 9737 9761 9765
subst 9752 9 9737 9766 9456
intro 9767
gen 9768
mp 9740 9751 9769
gen 9770
mp 16 9736 9771
intro 9772
+ 6 9225
s 9367
= 9774 9775
imp 10 9776
all 9777
+ 9225 0
s 9374
= 9779 9780
ind 10
+ 6 0
= 9783 1
= 6 9225
refl 9225
law 9786
subst 9785 1 9374 9691 9787
add0 9225
law 9789
subst 9784 9225 9780 9788 9790
mp 9781 9782 9791
+ 9528 6
= 9793 1
s 7
+ 9528 5
s 9796
= 9797 1
s 9
s 9406
= 9800 9225
refl 9799
law 9802
subst 9801 9 9367 9713 9803
= 9797 9225
refl 9795
law 9806
subst 9805 7 9 171 9807
subst 9798 9799 9775 9804 9808
addS 6 1
law 9810
subst 9794 9795 9775 9809 9811
intro 9812
gen 9813
mp 9778 9792 9814
gen 9815
mp 12 9773 9816
intro 9817
+ 0 9225
= 9819 9225
imp 3 9820
all 9821
+ 0 0
= 9823 0
ind 3
add0 0
law 9826
mp 9824 9825 9827
+ 0 6
= 9829 1
s 2
s 9744
= 9832 9225
refl 9831
law 9834
subst 9833 2 1 171 9835
addS 0 1
law 9837
subst 9830 9831 9225 9836 9838
intro 9839
gen 9840
mp 9822 9828 9841
mp 4 9818 9842"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((((((((n0 * n2) + (n1 * n3)) + n5) * n6) + ((((n1 * n2) + (n0 * n3)) + n4) * n7)) + n8) + (((n1 * n10) + (n0 * n11)) + n12)) + ((((n9 + ((n0 * n14) + (n1 * n15))) + n17) + ((n1 * ((((n2 * n6) + (n3 * n7)) + n14) + n11)) + (n0 * ((((n3 * n6) + (n2 * n7)) + n15) + n10)))) + ((((n4 * n6) + (n5 * n7)) + n16) + n13))) = ((((((((n1 * n2) + (n0 * n3)) + n4) * n6) + ((((n0 * n2) + (n1 * n3)) + n5) * n7)) + n9) + (((n0 * n10) + (n1 * n11)) + n13)) + ((((n8 + ((n1 * n14) + (n0 * n15))) + n16) + ((n0 * ((((n2 * n6) + (n3 * n7)) + n14) + n11)) + (n1 * ((((n3 * n6) + (n2 * n7)) + n15) + n10)))) + ((((n5 * n6) + (n4 * n7)) + n17) + n12)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((((((((n0 * n2) + (n1 * n3)) + n5) * n6) + ((((n1 * n2) + (n0 * n3)) + n4) * n7)) + n8) + (((n1 * n10) + (n0 * n11)) + n12)) + ((((n9 + ((n0 * n14) + (n1 * n15))) + n17) + ((n1 * ((((n2 * n6) + (n3 * n7)) + n14) + n11)) + (n0 * ((((n3 * n6) + (n2 * n7)) + n15) + n10)))) + ((((n4 * n6) + (n5 * n7)) + n16) + n13))) = ((((((((n1 * n2) + (n0 * n3)) + n4) * n6) + ((((n0 * n2) + (n1 * n3)) + n5) * n7)) + n9) + (((n0 * n10) + (n1 * n11)) + n13)) + ((((n8 + ((n1 * n14) + (n0 * n15))) + n16) + ((n0 * ((((n2 * n6) + (n3 * n7)) + n14) + n11)) + (n1 * ((((n3 * n6) + (n2 * n7)) + n15) + n10)))) + ((((n5 * n6) + (n4 * n7)) + n17) + n12)))))))))))))))))))))) :=
  exportedNegative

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
