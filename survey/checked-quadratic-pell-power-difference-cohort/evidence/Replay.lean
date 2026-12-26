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
* 31 31
+ 24 1
= 291 292
= 42 87
imp 294 9
all 295
imp 296 9
v n14
* 31 298
v n13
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
+ 138 3
v n8
s 343
* 344 5
s 345
= 342 346
imp 347 9
all 348
imp 349 9
* 3 346
+ 351 57
= 13 352
imp 353 9
all 354
imp 355 9
imp 356 9
imp 350 357
imp 358 9
* 344 24
s 360
= 137 361
imp 362 9
all 363
imp 364 9
* 3 361
+ 366 50
= 31 367
imp 368 9
all 369
imp 370 9
imp 371 9
imp 365 372
imp 373 9
imp 374 9
imp 359 375
imp 376 9
imp 377 9
imp 341 378
imp 379 9
imp 380 9
imp 40 381
imp 382 9
imp 383 9
imp 22 384
imp 385 9
imp 386 9
all 387
imp 388 9
imp 389 9
all 390
imp 391 9
imp 392 9
all 393
imp 394 9
imp 395 9
all 396
imp 397 9
= 49 343
imp 399 9
all 400
imp 401 9
v n9
* 24 403
s 404
+ 405 3
= 406 240
imp 407 9
all 408
imp 409 9
+ 245 404
= 13 411
imp 412 9
all 413
imp 414 9
imp 415 9
imp 410 416
imp 417 9
imp 234 418
imp 402 419
all 420
all 421
* 136 24
s 423
= 42 424
imp 425 9
all 426
imp 427 9
* 3 424
+ 429 5
= 31 430
imp 431 9
all 432
imp 433 9
imp 434 9
imp 428 435
imp 436 9
imp 437 9
imp 422 438
imp 439 9
imp 440 9
imp 215 441
imp 442 9
imp 443 9
all 444
imp 445 9
imp 446 9
all 447
imp 448 9
* 57 31
+ 450 24
* 2 57
* 452 75
* 453 3
+ 451 454
* 75 31
+ 456 5
* 75 75
+ 458 1
* 459 3
+ 457 460
= 455 461
imp 462 9
all 463
imp 464 9
imp 449 465
imp 398 466
all 467
all 468
all 469
all 470
imp 293 471
all 472
all 473
all 474
imp 475 9
imp 290 476
imp 477 9
imp 478 9
imp 203 479
imp 480 9"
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
= 217 235
imp 1079 89
all 1080
imp 1081 89
+ 240 51
= 17 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1082 1088
imp 1089 89
= 169 0
imp 1091 89
all 1092
imp 1093 89
* 5 278
s 1095
+ 1096 1
s 168
* 1098 112
s 1099
= 1097 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 1095
= 127 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 472 1113
imp 1094 1114
all 1115
all 1116
imp 1090 89
imp 1117 1118
imp 1119 89
imp 1120 89
imp 1090 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
all 1129
* 5 262
s 1131
+ 1132 1
= 1133 1100
imp 1134 89
all 1135
imp 1136 89
+ 1105 1131
= 127 1138
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
imp 1137 1143
imp 1144 89
imp 472 1145
imp 811 1146
all 1147
all 1148
imp 807 89
imp 1149 1150
imp 1151 89
imp 1152 89
imp 1090 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
= 169 933
imp 1162 89
all 1163
imp 1164 89
imp 1165 1146
all 1166
all 1167
* 112 278
s 1169
+ 1170 1
s 702
* 1172 5
s 1173
= 1171 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 1169
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1168 1188
imp 1189 89
imp 1190 89
imp 1090 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1161 1199
all 1200
all 1201
all 1202
imp 1161 89
all 1204
imp 1205 89
all 1206
all 1207
* 17 891
* 884 5
+ 1209 1210
s 1211
+ 1212 1
= 1213 297
imp 1214 89
all 1215
imp 1216 89
+ 302 1211
= 262 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
* 5 891
+ 17 1226
s 1227
+ 1228 1
= 1229 316
imp 1230 89
all 1231
imp 1232 89
+ 321 1227
= 278 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 1225 1242
imp 1243 89
imp 287 1244
imp 271 1245
imp 254 1246
all 1247
all 1248
all 1249
= 934 219
imp 1251 89
all 1252
imp 1253 89
+ 224 255
= 127 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1254 1260
imp 1261 89
= 951 235
imp 1263 89
all 1264
imp 1265 89
+ 240 278
= 17 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1266 1272
imp 1273 89
imp 1274 89
imp 1262 1275
imp 1276 89
imp 1277 89
imp 1250 1278
imp 1279 89
imp 1280 89
imp 248 1281
imp 1282 89
imp 1283 89
imp 232 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 5 51
imp 1299 192
imp 1300 89
imp 1298 1301
all 1302
all 1303
all 1304
all 1305
* 5 255
s 1307
+ 1308 1
= 1309 1100
imp 1310 89
all 1311
imp 1312 89
+ 1105 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 472 1321
imp 1094 1322
all 1323
all 1324
= 250 235
imp 1326 89
all 1327
imp 1328 89
+ 240 112
= 17 1330
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
imp 1329 1335
imp 1336 89
imp 1337 89
imp 1325 1338
imp 1339 89
imp 1340 89
imp 1090 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
= 1 51
imp 1349 1350
all 1351
all 1352
= 934 1007
imp 1354 89
all 1355
imp 1356 89
+ 1012 255
= 127 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
= 951 1026
imp 1366 89
all 1367
imp 1368 89
+ 1031 278
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1369 1375
imp 1376 89
imp 1377 89
imp 1365 1378
imp 1379 89
imp 1380 89
imp 999 1381
imp 1382 89
imp 1383 89
imp 248 1384
imp 1385 89
imp 1386 89
imp 232 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
= 250 889
imp 1402 89
all 1403
imp 1404 89
v n14
* 17 1406
v n13
* 1408 5
+ 1407 1409
s 1410
+ 1411 1
= 1412 297
imp 1413 89
all 1414
imp 1415 89
+ 302 1410
= 262 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1416 1422
imp 1423 89
* 5 1406
+ 17 1425
s 1426
+ 1427 1
= 1428 316
imp 1429 89
all 1430
imp 1431 89
+ 321 1426
= 278 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1424 1441
imp 1442 89
imp 287 1443
imp 271 1444
imp 1405 1445
all 1446
all 1447
all 1448
s 288
* 1450 112
s 1451
= 934 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 255
= 127 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
* 1450 5
s 1466
= 951 1467
imp 1468 89
all 1469
imp 1470 89
* 1 1467
+ 1472 278
= 17 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1471 1478
imp 1479 89
imp 1480 89
imp 1465 1481
imp 1482 89
imp 1483 89
imp 1449 1484
imp 1485 89
imp 1486 89
imp 248 1487
imp 1488 89
imp 1489 89
imp 232 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
* 278 1
+ 1307 1505
= 112 1506
* 1 255
+ 5 1508
= 17 1509
imp 1510 89
imp 1507 1511
imp 1512 89
imp 1513 89
imp 1504 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1401 1522
all 1523
all 1524
all 1525
all 1526
all 1527
= 250 1174
imp 1529 89
all 1530
imp 1531 89
+ 1179 112
= 17 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
imp 1532 1538
imp 1539 89
imp 1540 89
imp 1168 1541
imp 1542 89
imp 1543 89
imp 1090 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
= 169 262
imp 1553 89
all 1554
imp 1555 89
* 5 290
s 1557
+ 1558 1
= 1559 1100
imp 1560 89
all 1561
imp 1562 89
+ 1105 1557
= 127 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 472 1571
imp 1556 1572
all 1573
all 1574
* 704 5
s 1576
= 250 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 112
= 17 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
imp 1575 1591
imp 1592 89
imp 1593 89
imp 1090 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
* 1 112
= 5 1603
imp 1604 89
imp 1602 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1552 1610
all 1611
all 1612
all 1613
* 17 17
+ 5 51
= 1615 1616
= 250 891
imp 1618 89
all 1619
imp 1620 89
imp 1621 1445
all 1622
all 1623
all 1624
+ 935 1
s 290
* 1627 112
s 1628
= 1626 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 262
= 127 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
* 1627 5
s 1643
= 934 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 255
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1642 1658
imp 1659 89
imp 1660 89
imp 1625 1661
imp 1662 89
imp 1663 89
imp 248 1664
imp 1665 89
imp 1666 89
imp 232 1667
imp 1668 89
imp 1669 89
all 1670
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
= 169 290
imp 1682 89
all 1683
imp 1684 89
s 311
+ 1686 1
= 1687 1100
imp 1688 89
all 1689
imp 1690 89
+ 1105 311
= 127 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
imp 472 1699
imp 1685 1700
all 1701
all 1702
* 933 5
s 1704
= 250 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 112
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1718 89
imp 1703 1719
imp 1720 89
imp 1721 89
imp 1090 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
* 262 17
+ 1731 5
* 216 262
* 1733 278
* 1734 1
+ 1732 1735
* 278 17
+ 1737 112
* 278 278
+ 1739 51
* 1740 1
+ 1738 1741
= 1736 1742
imp 1743 89
all 1744
imp 1745 89
imp 1730 1746
imp 1681 1747
all 1748
all 1749
all 1750
all 1751
imp 1617 1752
all 1753
all 1754
all 1755
imp 1756 89
imp 1208 1757
imp 1758 89
hyp
mp 1078 1760 1760
mp 1208 1760 1760
mp 1756 1762 1760
intro 1763
mp 1759 1761 1764
intro 1765
intro 1766
s 891
= 250 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 1445
all 1773
all 1774
all 1775
s 1627
* 1777 112
s 1778
= 1626 1779
imp 1780 89
all 1781
imp 1782 89
* 1 1779
+ 1784 262
= 127 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1783 1790
imp 1791 89
* 1777 5
s 1793
= 934 1794
imp 1795 89
all 1796
imp 1797 89
* 1 1794
+ 1799 255
= 17 1800
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1798 1805
imp 1806 89
imp 1807 89
imp 1792 1808
imp 1809 89
imp 1810 89
imp 1776 1811
imp 1812 89
imp 1813 89
imp 248 1814
imp 1815 89
imp 1816 89
imp 232 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
= 169 1627
imp 1832 89
all 1833
imp 1834 89
imp 1835 1700
all 1836
all 1837
s 933
* 1839 5
s 1840
= 250 1841
imp 1842 89
all 1843
imp 1844 89
* 1 1841
+ 1846 112
= 17 1847
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1845 1852
imp 1853 89
imp 1854 89
imp 1838 1855
imp 1856 89
imp 1857 89
imp 1090 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 1746
imp 1831 1867
all 1868
all 1869
all 1870
imp 1751 1871
all 1872
* 17 1408
* 889 5
+ 1874 1875
s 1876
+ 1877 1
= 1878 297
imp 1879 89
all 1880
imp 1881 89
+ 302 1876
= 262 1883
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
* 5 1408
+ 17 1891
s 1892
+ 1893 1
= 1894 316
imp 1895 89
all 1896
imp 1897 89
+ 321 1892
= 278 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1906 89
imp 1890 1907
imp 1908 89
imp 287 1909
imp 271 1910
imp 254 1911
all 1912
all 1913
all 1914
= 1626 219
imp 1916 89
all 1917
imp 1918 89
+ 224 262
= 127 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
= 934 235
imp 1928 89
all 1929
imp 1930 89
+ 240 255
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1927 1940
imp 1941 89
imp 1942 89
imp 1915 1943
imp 1944 89
imp 1945 89
imp 248 1946
imp 1947 89
imp 1948 89
imp 232 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1094 1572
all 1964
all 1965
imp 1966 1338
imp 1967 89
imp 1968 89
imp 1090 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
* 255 17
+ 1978 5
* 216 255
* 1980 127
* 1981 1
+ 1979 1982
+ 146 112
* 127 127
+ 1985 51
* 1986 1
+ 1984 1987
= 1983 1988
imp 1989 89
all 1990
imp 1991 89
imp 1977 1992
imp 1963 1993
all 1994
all 1995
all 1996
ind 1751
* 262 112
+ 1999 17
+ 2000 1735
* 278 112
+ 2002 5
+ 2003 1741
= 2001 2004
imp 2005 89
all 2006
imp 2007 89
= 1 112
= 17 51
= 5 0
imp 2011 89
imp 2010 2012
imp 254 1445
all 2014
all 2015
all 2016
+ 1627 1
= 2018 219
imp 2019 89
all 2020
imp 2021 89
+ 224 290
= 127 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 1275
imp 2031 89
imp 2032 89
imp 2017 2033
imp 2034 89
imp 2035 89
imp 248 2036
imp 2037 89
imp 2038 89
imp 232 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
= 112 51
imp 2054 192
imp 2055 89
imp 2053 2056
v n15
* 17 2058
* 1406 5
+ 2059 2060
s 2061
+ 2062 1
= 2063 297
imp 2064 89
all 2065
imp 2066 89
+ 302 2061
= 262 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
* 5 2058
+ 17 2076
s 2077
+ 2078 1
= 2079 316
imp 2080 89
all 2081
imp 2082 89
+ 321 2077
= 278 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2083 2089
imp 2090 89
imp 2091 89
imp 2075 2092
imp 2093 89
imp 287 2094
imp 271 2095
imp 254 2096
all 2097
all 2098
all 2099
imp 2100 1278
imp 2101 89
imp 2102 89
imp 248 2103
imp 2104 89
imp 2105 89
imp 232 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 1301
all 2121
v n16
* 17 2123
+ 2124 1210
s 2125
+ 2126 1
= 2127 297
imp 2128 89
all 2129
imp 2130 89
+ 302 2125
= 262 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2131 2137
imp 2138 89
* 5 2123
+ 17 2140
s 2141
+ 2142 1
= 2143 316
imp 2144 89
all 2145
imp 2146 89
+ 321 2141
= 278 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 89
imp 2139 2156
imp 2157 89
imp 287 2158
imp 271 2159
imp 254 2160
all 2161
all 2162
all 2163
imp 2164 1278
imp 2165 89
imp 2166 89
imp 248 2167
imp 2168 89
imp 2169 89
imp 232 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 1301
all 2185
all 2186
spec 1305 278 1760
spec 2187 127 2188
spec 2122 17 2189
spec 2057 5 2190
mp 1963 2191 1760
mp 2010 1760 1760
intro 2193
intro 2194
mp 2013 2192 2195
intro 2196
dne 2197
refl 17
law 2199
subst 2009 17 51 2198 2200
* 262 5
+ 2202 17
+ 2203 1735
* 278 5
+ 2205 51
+ 2206 1741
= 2204 2207
imp 2208 89
all 2209
imp 2210 89
= 1 17
mp 2011 1760 1760
intro 2213
intro 2214
mp 2013 2192 2215
intro 2216
dne 2217
refl 5
law 2219
subst 2212 5 0 2218 2220
* 262 0
+ 2222 5
+ 2223 1735
* 278 0
+ 2225 51
+ 2226 1741
= 2224 2227
imp 2228 89
all 2229
imp 2230 89
= 1 5
imp 1094 1700
all 2233
all 2234
imp 2235 1338
imp 2236 89
imp 2237 89
imp 1090 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 1350
spec 1352 112 1760
spec 2247 1 2248
mp 1977 2249 1760
refl 1
law 2251
subst 2232 1 51 2250 2252
* 216 278
* 2254 112
* 2255 0
+ 2226 2256
* 112 0
+ 2258 51
* 112 112
+ 2260 51
* 2261 0
+ 2259 2262
= 2257 2263
* 255 0
+ 2265 51
+ 2266 1982
* 127 0
+ 2268 51
+ 2269 1987
= 2267 2270
imp 2271 89
spec 2272 0 1760
* 1981 0
+ 2266 2274
= 2275 1
* 1986 0
+ 2269 2277
= 1 2278
= 2278 1
+ 51 0
add0 51
law 2282
+ 51 2262
+ 51 2277
= 2285 233
= 2277 1
+ 51 2260
* 2288 0
mul0 2288
law 2290
* 1 0
= 2277 2292
+ 1985 1
+ 1 1985
= 2294 2295
spec 15 2260 1760
spec 2296 51 2297
refl 2262
law 2299
subst 2293 2261 2288 2298 2300
subst 2287 2289 0 2291 2301
refl 2284
law 2303
subst 2286 2262 0 2302 2304
+ 1 2277
= 2278 2306
= 2269 1
+ 0 51
spec 3 51 1760
+ 1 51
= 2269 2311
mul0 112
law 2313
refl 2259
law 2315
subst 2312 2258 0 2314 2316
subst 2308 2309 51 2310 2317
refl 2263
law 2319
subst 2307 2259 51 2318 2320
subst 2280 2284 2281 2305 2321
subst 2280 2281 51 2283 2322
subst 2279 2263 51 2323 2320
+ 51 2256
+ 51 2274
= 2326 233
= 2274 1
+ 1169 1169
* 2329 0
mul0 2329
law 2331
= 2274 2292
= 1981 1
+ 278 278
* 2335 112
+ 255 255
* 2337 127
= 2338 1
+ 2002 2002
* 255 127
+ 2341 2341
= 2342 1
+ 1169 2002
* 127 255
+ 2345 2341
+ 2345 1
= 2346 2347
* 255 1
= 2349 1508
spec 66 278 1760
spec 2350 112 2351
refl 2344
law 2353
subst 2348 2002 1169 2352 2354
+ 1 2341
= 2342 2356
refl 2340
law 2358
subst 2357 2002 1169 2352 2359
subst 2343 2344 2329 2355 2360
* 2337 1
+ 2349 2349
= 2362 2363
+ 262 5
* 2365 1
* 262 1
+ 2367 59
= 2366 2368
all 2369
spec 80 278 1760
spec 2370 278 2371
spec 2364 112 2372
subst 2339 2340 2329 2361 2373
* 1 127
= 1981 2375
= 1980 1
+ 51 51
* 2378 278
* 2378 255
= 2380 1
* 51 278
+ 2382 2382
* 51 255
+ 2384 2384
= 2385 1
+ 278 2382
+ 255 2384
+ 255 1
= 2388 2389
spec 56 278 1760
refl 2387
law 2392
subst 2390 2382 278 2391 2393
+ 1 2384
= 2385 2395
refl 2383
law 2397
subst 2396 2382 278 2391 2398
subst 2386 2387 2335 2394 2399
* 2378 1
+ 55 55
= 2401 2402
+ 51 5
* 2404 1
+ 55 59
= 2405 2406
all 2407
spec 80 51 1760
spec 2408 51 2409
spec 2403 278 2410
subst 2381 2383 2335 2400 2411
= 1980 1508
= 1 2378
= 2378 1
s 2281
= 2416 193
refl 2416
law 2418
subst 2417 2281 51 2283 2419
addS 51 0
law 2421
subst 2415 2416 216 2420 2422
refl 2378
law 2424
subst 2414 2378 216 2423 2425
refl 2254
law 2427
subst 2413 216 2378 2426 2428
subst 2377 2379 2335 2412 2429
refl 2255
law 2431
subst 2376 2254 2335 2430 2432
subst 2334 2336 2329 2374 2433
refl 2256
law 2435
subst 2333 2255 2329 2434 2436
subst 2328 2330 0 2332 2437
refl 2325
law 2439
subst 2327 2256 0 2438 2440
+ 1 2274
= 2275 2442
= 2266 1
= 2266 2311
mul0 278
law 2446
refl 2226
law 2448
subst 2445 2225 0 2447 2449
subst 2444 2309 51 2310 2450
refl 2257
law 2452
subst 2443 2226 51 2451 2453
subst 2276 2325 2281 2441 2454
subst 2276 2281 51 2283 2455
subst 2276 51 2263 2324 2456
mp 2264 2273 2457
intro 2458
subst 2231 51 1 2253 2459
subst 2211 0 5 2221 2460
subst 2008 51 17 2201 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
mp 1997 1998 2467
= 250 1408
imp 2469 89
all 2470
imp 2471 89
* 2058 5
+ 2124 2473
s 2474
+ 2475 1
= 2476 297
imp 2477 89
all 2478
imp 2479 89
+ 302 2474
= 262 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
imp 2488 2156
imp 2489 89
imp 287 2490
imp 271 2491
imp 2472 2492
all 2493
all 2494
all 2495
* 991 112
s 2497
= 934 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 255
= 127 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
* 991 5
s 2512
= 951 2513
imp 2514 89
all 2515
imp 2516 89
* 1 2513
+ 2518 278
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2517 2524
imp 2525 89
imp 2526 89
imp 2511 2527
imp 2528 89
imp 2529 89
imp 2496 2530
imp 2531 89
imp 2532 89
imp 248 2533
imp 2534 89
imp 2535 89
imp 232 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
+ 1557 2367
= 127 2551
* 1 290
+ 5 2553
= 112 2554
imp 2555 89
imp 2552 2556
imp 2557 89
imp 2558 89
imp 2550 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
s 889
= 250 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 2096
all 2572
all 2573
all 2574
s 1450
* 2576 112
s 2577
= 2018 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 290
= 127 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
* 2576 5
s 2592
= 951 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 278
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2606 89
imp 2591 2607
imp 2608 89
imp 2609 89
imp 2575 2610
imp 2611 89
imp 2612 89
imp 248 2613
imp 2614 89
imp 2615 89
imp 232 2616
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
= 250 1406
imp 2631 89
all 2632
imp 2633 89
v n17
* 17 2635
* 2123 5
+ 2636 2637
s 2638
+ 2639 1
= 2640 297
imp 2641 89
all 2642
imp 2643 89
+ 302 2638
= 262 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2644 2650
imp 2651 89
* 5 2635
+ 17 2653
s 2654
+ 2655 1
= 2656 316
imp 2657 89
all 2658
imp 2659 89
+ 321 2654
= 278 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2660 2666
imp 2667 89
imp 2668 89
imp 2652 2669
imp 2670 89
imp 287 2671
imp 271 2672
imp 2634 2673
all 2674
all 2675
all 2676
* 1768 112
s 2678
= 934 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 255
= 127 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
* 1768 5
s 2693
= 951 2694
imp 2695 89
all 2696
imp 2697 89
* 1 2694
+ 2699 278
= 17 2700
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
imp 2698 2705
imp 2706 89
imp 2707 89
imp 2692 2708
imp 2709 89
imp 2710 89
imp 2677 2711
imp 2712 89
imp 2713 89
imp 248 2714
imp 2715 89
imp 2716 89
imp 232 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
* 290 1
+ 311 2732
= 278 2733
* 1 288
+ 5 2735
= 17 2736
imp 2737 89
imp 2734 2738
imp 2739 89
imp 2740 89
imp 2731 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2630 2749
s 1408
= 250 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 2492
all 2756
all 2757
all 2758
s 991
* 2760 112
s 2761
= 934 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 255
= 127 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
* 2760 5
s 2776
= 951 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 278
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2775 2791
imp 2792 89
imp 2793 89
imp 2759 2794
imp 2795 89
imp 2796 89
imp 248 2797
imp 2798 89
imp 2799 89
imp 232 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
= 250 2058
imp 2815 89
all 2816
imp 2817 89
v n18
* 17 2819
* 2635 5
+ 2820 2821
s 2822
+ 2823 1
= 2824 297
imp 2825 89
all 2826
imp 2827 89
+ 302 2822
= 262 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
* 5 2819
+ 17 2837
s 2838
+ 2839 1
= 2840 316
imp 2841 89
all 2842
imp 2843 89
+ 321 2838
= 278 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
imp 2852 89
imp 2836 2853
imp 2854 89
imp 287 2855
imp 271 2856
imp 2818 2857
all 2858
all 2859
all 2860
* 2567 112
s 2862
= 934 2863
imp 2864 89
all 2865
imp 2866 89
* 1 2863
+ 2868 255
= 127 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 2867 2874
imp 2875 89
* 2567 5
s 2877
= 951 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 278
= 17 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
imp 2891 89
imp 2876 2892
imp 2893 89
imp 2894 89
imp 2861 2895
imp 2896 89
imp 2897 89
imp 248 2898
imp 2899 89
imp 2900 89
imp 232 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
* 5 884
* 288 1
+ 2916 2917
= 112 2918
* 1 884
+ 5 2920
= 17 2921
imp 2922 89
imp 2919 2923
imp 2924 89
imp 2925 89
imp 2915 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2814 2934
all 2935
imp 995 2673
all 2937
all 2938
all 2939
imp 2940 1381
imp 2941 89
imp 2942 89
imp 248 2943
imp 2944 89
imp 2945 89
imp 232 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
v n19
* 17 2961
* 2819 5
+ 2962 2963
s 2964
+ 2965 1
= 2966 297
imp 2967 89
all 2968
imp 2969 89
+ 302 2964
= 262 2971
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
imp 2970 2976
imp 2977 89
* 5 2961
+ 17 2979
s 2980
+ 2981 1
= 2982 316
imp 2983 89
all 2984
imp 2985 89
+ 321 2980
= 278 2987
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 89
imp 2978 2995
imp 2996 89
imp 287 2997
imp 271 2998
imp 1405 2999
all 3000
all 3001
all 3002
imp 3003 1484
imp 3004 89
imp 3005 89
imp 248 3006
imp 3007 89
imp 3008 89
imp 232 3009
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
* 884 1
+ 1226 3024
= 112 3025
* 1 891
+ 5 3027
= 17 3028
imp 3029 89
imp 3026 3030
imp 3031 89
imp 3032 89
imp 3023 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 2960 3041
all 3042
all 3043
+ 2820 892
s 3045
+ 3046 1
= 3047 297
imp 3048 89
all 3049
imp 3050 89
+ 302 3045
= 262 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3051 3057
imp 3058 89
imp 3059 2853
imp 3060 89
imp 287 3061
imp 271 3062
imp 995 3063
all 3064
all 3065
all 3066
imp 3067 1381
imp 3068 89
imp 3069 89
imp 248 3070
imp 3071 89
imp 3072 89
imp 232 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
v n20
* 17 3088
+ 3089 1409
s 3090
+ 3091 1
= 3092 297
imp 3093 89
all 3094
imp 3095 89
+ 302 3090
= 262 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3096 3102
imp 3103 89
* 5 3088
+ 17 3105
s 3106
+ 3107 1
= 3108 316
imp 3109 89
all 3110
imp 3111 89
+ 321 3106
= 278 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3112 3118
imp 3119 89
imp 3120 89
imp 3104 3121
imp 3122 89
imp 287 3123
imp 271 3124
imp 1405 3125
all 3126
all 3127
all 3128
imp 3129 1484
imp 3130 89
imp 3131 89
imp 248 3132
imp 3133 89
imp 3134 89
imp 232 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
+ 908 1505
= 112 3150
* 1 889
+ 5 3152
= 17 3153
imp 3154 89
imp 3151 3155
imp 3156 89
imp 3157 89
imp 3149 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3087 3166
all 3167
all 3168
all 3169
spec 1527 255 1760
spec 3170 278 3171
spec 3044 112 3172
spec 2936 17 3173
spec 2750 5 3174
mp 1831 3175 1760
* 290 112
+ 3177 17
* 216 290
* 3179 255
* 3180 1
+ 3178 3181
* 255 112
+ 3183 127
* 255 255
+ 3185 51
* 3186 1
+ 3184 3187
= 3182 3188
imp 3189 89
all 3190
imp 3191 89
* 288 127
+ 3193 112
* 216 288
* 3195 262
* 3196 1
+ 3194 3197
* 262 127
+ 3199 278
* 262 262
+ 3201 51
* 3202 1
+ 3200 3203
= 3198 3204
imp 3205 89
all 3206
imp 3207 89
= 169 891
imp 3209 89
all 3210
imp 3211 89
s 908
+ 3213 1
= 3214 1100
imp 3215 89
all 3216
imp 3217 89
+ 1105 908
= 127 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 472 3226
imp 3212 3227
all 3228
all 3229
= 250 1467
imp 3231 89
all 3232
imp 3233 89
+ 1472 112
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 3230 3243
imp 3244 89
imp 3245 89
imp 1090 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
* 1 262
= 112 3255
imp 3256 89
imp 3254 3257
imp 3258 89
imp 3259 89
all 3260
= 169 991
imp 3262 89
all 3263
imp 3264 89
s 1226
+ 3266 1
= 3267 1100
imp 3268 89
all 3269
imp 3270 89
+ 1105 1226
= 127 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3271 3277
imp 3278 89
imp 472 3279
imp 3265 3280
all 3281
all 3282
= 951 1794
imp 3284 89
all 3285
imp 3286 89
+ 1799 278
= 17 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3287 3293
imp 3294 89
imp 3295 89
imp 3283 3296
imp 3297 89
imp 3298 89
imp 1090 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
= 169 1768
imp 3308 89
all 3309
imp 3310 89
imp 3311 3227
all 3312
all 3313
= 250 2593
imp 3315 89
all 3316
imp 3317 89
+ 2598 112
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 3314 3327
imp 3328 89
imp 3329 89
imp 1090 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
= 169 889
imp 3339 89
all 3340
imp 3341 89
s 1891
+ 3343 1
= 3344 1100
imp 3345 89
all 3346
imp 3347 89
+ 1105 1891
= 127 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3348 3354
imp 3355 89
imp 472 3356
imp 3342 3357
all 3358
all 3359
= 250 2513
imp 3361 89
all 3362
imp 3363 89
+ 2518 112
= 17 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3364 3370
imp 3371 89
imp 3372 89
imp 3360 3373
imp 3374 89
imp 3375 89
imp 1090 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
= 5 2553
imp 3385 89
imp 3384 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3338 3391
imp 1165 3357
all 3393
all 3394
imp 3395 1541
imp 3396 89
imp 3397 89
imp 1090 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
s 1425
+ 3407 1
= 3408 1100
imp 3409 89
all 3410
imp 3411 89
+ 1105 1425
= 127 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3412 3418
imp 3419 89
imp 472 3420
imp 1556 3421
all 3422
all 3423
imp 3424 1591
imp 3425 89
imp 3426 89
imp 1090 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
= 5 2735
imp 3436 89
imp 3435 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3406 3442
all 3443
spec 1613 255 1760
spec 3444 278 3445
spec 3392 17 3446
mp 3307 3447 1760
* 884 278
+ 3449 127
* 216 884
* 3451 290
* 3452 1
+ 3450 3453
+ 1001 255
* 290 290
+ 3456 51
* 3457 1
+ 3455 3458
= 3454 3459
imp 3460 89
all 3461
imp 3462 89
* 884 17
+ 3464 5
+ 3465 3453
* 290 17
+ 3467 112
+ 3468 3458
= 3466 3469
imp 3470 89
all 3471
= 1626 2679
imp 3473 89
all 3474
imp 3475 89
+ 2684 262
= 127 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
= 934 2694
imp 3485 89
all 3486
imp 3487 89
+ 2699 255
= 17 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
imp 3488 3494
imp 3495 89
imp 3496 89
imp 3484 3497
imp 3498 89
imp 3499 89
imp 2677 3500
imp 3501 89
imp 3502 89
imp 248 3503
imp 3504 89
imp 3505 89
imp 232 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
= 2018 2863
imp 3521 89
all 3522
imp 3523 89
+ 2868 290
= 127 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
= 1626 2878
imp 3533 89
all 3534
imp 3535 89
+ 2883 262
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3536 3542
imp 3543 89
imp 3544 89
imp 3532 3545
imp 3546 89
imp 3547 89
imp 2861 3548
imp 3549 89
imp 3550 89
imp 248 3551
imp 3552 89
imp 3553 89
imp 232 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
* 891 112
+ 3569 5
* 216 891
* 3571 288
* 3572 1
+ 3570 3573
* 288 112
+ 3575 127
* 288 288
+ 3577 51
* 3578 1
+ 3576 3579
= 3574 3580
imp 3581 89
all 3582
imp 3583 89
imp 3384 3584
imp 3568 3585
= 250 2123
imp 3587 89
all 3588
imp 3589 89
imp 3590 2999
all 3591
all 3592
all 3593
+ 1450 1
* 2751 112
s 3596
= 3595 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 288
= 127 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
* 2751 5
s 3611
= 934 3612
imp 3613 89
all 3614
imp 3615 89
* 1 3612
+ 3617 255
= 17 3618
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 3616 3623
imp 3624 89
imp 3625 89
imp 3610 3626
imp 3627 89
imp 3628 89
imp 3594 3629
imp 3630 89
imp 3631 89
imp 248 3632
imp 3633 89
imp 3634 89
imp 232 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
= 169 1408
imp 3650 89
all 3651
imp 3652 89
imp 3653 3421
all 3654
all 3655
= 250 2694
imp 3657 89
all 3658
imp 3659 89
+ 2699 112
= 17 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 89
imp 3656 3669
imp 3670 89
imp 3671 89
imp 1090 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
* 889 17
+ 3681 5
* 216 889
* 3683 884
* 3684 1
+ 3682 3685
+ 3464 278
* 884 884
+ 3688 51
* 3689 1
+ 3687 3690
= 3686 3691
imp 3692 89
all 3693
imp 3694 89
imp 3680 3695
imp 3649 3696
all 3697
= 250 2635
imp 3699 89
all 3700
imp 3701 89
* 2961 5
+ 3089 3703
s 3704
+ 3705 1
= 3706 297
imp 3707 89
all 3708
imp 3709 89
+ 302 3704
= 262 3711
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
imp 3710 3716
imp 3717 89
imp 3718 3121
imp 3719 89
imp 287 3720
imp 271 3721
imp 3702 3722
all 3723
all 3724
all 3725
s 1406
* 3727 112
s 3728
= 1626 3729
imp 3730 89
all 3731
imp 3732 89
* 1 3729
+ 3734 262
= 127 3735
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
imp 3733 3740
imp 3741 89
* 3727 5
s 3743
= 934 3744
imp 3745 89
all 3746
imp 3747 89
* 1 3744
+ 3749 255
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3748 3755
imp 3756 89
imp 3757 89
imp 3742 3758
imp 3759 89
imp 3760 89
imp 3726 3761
imp 3762 89
imp 3763 89
imp 248 3764
imp 3765 89
imp 3766 89
imp 232 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
= 169 1406
imp 3782 89
all 3783
imp 3784 89
s 2076
+ 3786 1
= 3787 1100
imp 3788 89
all 3789
imp 3790 89
+ 1105 2076
= 127 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
imp 472 3799
imp 3785 3800
all 3801
all 3802
= 250 2878
imp 3804 89
all 3805
imp 3806 89
+ 2883 112
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3807 3813
imp 3814 89
imp 3815 89
imp 3803 3816
imp 3817 89
imp 3818 89
imp 1090 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
* 1408 17
+ 3828 5
* 216 1408
* 3830 891
* 3831 1
+ 3829 3832
* 891 17
+ 3834 112
* 891 891
+ 3836 51
* 3837 1
+ 3835 3838
= 3833 3839
imp 3840 89
all 3841
imp 3842 89
imp 3827 3843
imp 3781 3844
all 3845
all 3846
spec 3847 17 1760
spec 3698 5 3848
spec 3586 1 3849
mp 3520 3850 1760
mp 3254 3851 1760
* 891 255
+ 3853 278
+ 3854 3573
* 288 255
+ 3856 262
+ 3857 3579
= 3855 3858
imp 3859 89
all 3860
imp 3861 89
* 889 262
+ 3863 255
+ 3864 3685
* 884 262
+ 3866 5
+ 3867 3690
= 3865 3868
imp 3869 89
all 3870
imp 3871 89
* 112 884
* 288 17
+ 3873 3874
= 1 262
refl 255
law 3877
subst 3876 255 3875 1760 3878
+ 1875 255
+ 3880 3685
* 278 889
* 891 127
+ 3882 3883
+ 1210 3884
+ 3885 3690
= 3881 3886
imp 3887 89
all 3888
imp 3889 89
* 17 884
+ 112 3891
= 1 255
refl 278
law 3894
subst 3893 278 3892 1760 3895
* 127 889
+ 278 3897
* 889 3898
+ 3899 5
+ 3900 3685
* 884 3898
+ 3902 3884
+ 3903 3690
= 3901 3904
imp 3905 89
all 3906
imp 3907 89
= 1 278
refl 127
law 3910
subst 3909 127 1557 1760 3911
* 884 3892
+ 3913 1557
+ 2732 17
* 3452 3915
+ 3914 3916
* 290 3892
+ 3918 3875
* 3457 3915
+ 3919 3920
= 3917 3921
* 112 891
+ 127 3923
* 891 3924
+ 3925 289
+ 3926 3573
* 288 3924
* 127 891
* 884 112
+ 3929 3930
+ 3928 3931
+ 3932 3579
= 3927 3933
imp 3934 89
spec 3935 3915 1760
* 288 5
+ 3937 112
* 3572 3938
+ 3926 3939
= 3940 1
* 3688 17
+ 3930 3942
+ 3943 291
+ 3944 3916
* 3836 112
+ 3883 3946
+ 3947 3874
+ 3948 3939
= 3949 1
* 290 3466
+ 3930 3874
* 884 290
* 3953 17
+ 17 3954
+ 3952 3955
+ 3951 3956
+ 3569 17
* 3572 5
+ 3958 3959
* 288 3960
+ 3883 3930
* 891 288
* 3963 112
+ 112 3964
+ 3962 3965
+ 3961 3966
= 3967 1
* 290 3469
+ 3969 3956
* 3578 5
+ 3576 3971
* 288 3972
+ 3973 3966
= 3974 1
* 290 3456
* 1 3976
* 17 3456
* 290 884
* 17 3979
* 112 290
+ 3981 3873
+ 289 3982
+ 3980 3983
+ 3978 3984
+ 17 3985
+ 3977 3986
+ 2553 3987
* 3578 3938
+ 3932 3989
= 1 3990
= 3990 1
+ 17 3978
+ 3977 3993
+ 2553 3994
+ 3984 3995
* 288 891
* 112 3997
* 127 288
+ 3999 3929
+ 3873 4000
+ 3998 4001
* 288 3577
* 5 4003
* 112 3577
+ 112 4005
+ 4004 4006
+ 311 4007
+ 4002 4008
= 4009 1
+ 3978 3983
+ 17 4011
+ 3977 4012
+ 2553 4013
+ 3980 4014
+ 4005 4001
+ 112 4016
+ 4004 4017
+ 311 4018
+ 3998 4019
= 4020 1
+ 3980 4013
+ 2553 4022
+ 3998 4018
+ 311 4024
+ 311 1
= 4025 4026
= 4024 1
+ 3980 4012
+ 3977 4029
+ 3998 4017
+ 4004 4031
+ 4004 1
= 4032 4033
= 4031 1
+ 3980 4011
+ 17 4036
+ 3998 4016
+ 112 4038
= 4039 113
+ 4005 1
+ 3998 4041
+ 3998 1
+ 4005 4043
= 4042 4044
* 884 889
* 127 4046
+ 4047 8
+ 4047 1
+ 5 4049
= 4048 4050
all 4051
spec 34 3980 1760
spec 4052 3978 4053
spec 4045 3983 4054
refl 4037
law 4056
subst 4040 4036 3985 4055 4057
+ 3998 113
+ 112 4043
= 4059 4060
spec 4052 17 4053
spec 4061 4011 4062
subst 4035 4037 3986 4058 4063
refl 4030
law 4065
subst 4034 4029 3986 4064 4066
+ 3998 4033
+ 4004 4043
= 4068 4069
spec 4052 3977 4053
spec 4070 4012 4071
subst 4028 4030 3987 4067 4072
refl 4023
law 4074
subst 4027 4022 3987 4073 4075
+ 3998 4026
+ 311 4043
= 4077 4078
spec 4052 2553 4053
spec 4079 4013 4080
subst 4021 4023 3988 4076 4081
+ 3983 3995
+ 3980 4083
+ 4001 4008
+ 3998 4085
= 4086 4043
= 4085 1
+ 3978 3982
+ 17 4089
+ 3977 4090
+ 2553 4091
+ 289 4092
+ 4005 4000
+ 112 4094
+ 4004 4095
+ 311 4096
+ 3873 4097
= 4098 1
+ 289 4091
+ 2553 4100
+ 3873 4096
+ 311 4102
= 4103 4026
= 4102 1
+ 289 4090
+ 3977 4106
+ 3873 4095
+ 4004 4108
= 4109 4033
= 4108 1
+ 289 4089
+ 17 4112
+ 3873 4094
+ 112 4114
= 4115 113
+ 3873 4041
+ 3873 1
+ 4005 4118
= 4117 4119
+ 3929 8
+ 3929 1
+ 5 4122
= 4121 4123
all 4124
spec 34 289 1760
spec 4125 3978 4126
spec 4120 3982 4127
refl 4113
law 4129
subst 4116 4112 4011 4128 4130
+ 3873 113
+ 112 4118
= 4132 4133
spec 4125 17 4126
spec 4134 4089 4135
subst 4111 4113 4012 4131 4136
refl 4107
law 4138
subst 4110 4106 4012 4137 4139
+ 3873 4033
+ 4004 4118
= 4141 4142
spec 4125 3977 4126
spec 4143 4090 4144
subst 4105 4107 4013 4140 4145
refl 4101
law 4147
subst 4104 4100 4013 4146 4148
+ 3873 4026
+ 311 4118
= 4150 4151
spec 4125 2553 4126
spec 4152 4091 4153
subst 4099 4101 4014 4149 4154
+ 3982 3995
+ 289 4156
+ 4000 4008
+ 3873 4158
= 4159 4118
= 4158 1
+ 3978 3873
+ 17 4162
+ 3977 4163
+ 2553 4164
+ 3981 4165
+ 4005 3929
+ 112 4167
+ 4004 4168
+ 311 4169
+ 3999 4170
= 4171 1
+ 3981 4164
+ 2553 4173
+ 3999 4169
+ 311 4175
= 4176 4026
= 4175 1
+ 3981 4163
+ 3977 4179
+ 3999 4168
+ 4004 4181
= 4182 4033
= 4181 1
+ 3981 4162
+ 17 4185
+ 3999 4167
+ 112 4187
= 4188 113
+ 3999 4041
+ 3999 1
+ 4005 4191
= 4190 4192
* 278 884
+ 4194 8
+ 4194 1
+ 5 4196
= 4195 4197
all 4198
spec 34 3981 1760
spec 4199 3978 4200
spec 4193 3873 4201
refl 4186
law 4203
subst 4189 4185 4089 4202 4204
+ 3999 113
+ 112 4191
= 4206 4207
spec 4199 17 4200
spec 4208 4162 4209
subst 4184 4186 4090 4205 4210
refl 4180
law 4212
subst 4183 4179 4090 4211 4213
+ 3999 4033
+ 4004 4191
= 4215 4216
spec 4199 3977 4200
spec 4217 4163 4218
subst 4178 4180 4091 4214 4219
refl 4174
law 4221
subst 4177 4173 4091 4220 4222
+ 3999 4026
+ 311 4191
= 4224 4225
spec 4199 2553 4200
spec 4226 4164 4227
subst 4172 4174 4092 4223 4228
+ 3873 3995
+ 3981 4230
+ 3929 4008
+ 3999 4232
= 4233 4191
= 4232 1
+ 3873 3994
+ 2553 4236
+ 3929 4007
+ 311 4238
= 4239 4026
= 4238 1
+ 3873 3993
+ 3977 4242
+ 3929 4006
+ 4004 4244
= 4245 4033
= 4244 1
+ 3873 3978
+ 17 4248
+ 3929 4005
+ 112 4250
= 4251 113
+ 1 3929
= 4122 4253
spec 15 3873 1760
spec 4254 3978 4255
refl 4249
law 4257
subst 4252 4248 4162 4256 4258
+ 3929 113
+ 112 4122
= 4260 4261
+ 3882 8
+ 3882 1
+ 5 4264
= 4263 4265
all 4266
spec 34 3873 1760
spec 4267 17 4268
spec 4262 3978 4269
subst 4247 4249 4163 4259 4270
refl 4243
law 4272
subst 4246 4242 4163 4271 4273
+ 3929 4033
+ 4004 4122
= 4275 4276
spec 4267 3977 4268
spec 4277 3993 4278
subst 4241 4243 4164 4274 4279
refl 4237
law 4281
subst 4240 4236 4164 4280 4282
+ 3929 4026
+ 311 4122
= 4284 4285
spec 4267 2553 4268
spec 4286 3994 4287
subst 4235 4237 4165 4283 4288
refl 4231
law 4290
subst 4234 4230 4165 4289 4291
+ 4000 1
+ 3999 4122
= 4293 4294
+ 4194 5
+ 4296 1
= 4297 4195
all 4298
spec 23 3981 1760
spec 4299 3873 4300
spec 4295 3995 4301
subst 4161 4231 4166 4292 4302
subst 4161 4166 4092 4229 4303
refl 4157
law 4305
subst 4160 4156 4092 4304 4306
+ 4001 1
+ 3873 4293
= 4308 4309
+ 3929 5
+ 4311 1
= 4312 4121
all 4313
spec 23 289 1760
spec 4314 3982 4315
spec 4310 3995 4316
subst 4088 4157 4093 4307 4317
subst 4088 4093 4014 4155 4318
refl 4084
law 4320
subst 4087 4083 4014 4319 4321
+ 4002 1
+ 3998 4308
= 4323 4324
+ 4047 5
+ 4326 1
= 4327 4048
all 4328
spec 23 3980 1760
spec 4329 3983 4330
spec 4325 3995 4331
subst 4010 4084 4015 4322 4332
subst 4010 4015 3988 4082 4333
+ 3984 3920
+ 4002 3989
= 4336 4323
= 3989 1
+ 51 3456
+ 2553 17
* 4339 4340
+ 51 3577
+ 311 112
* 4342 4343
= 4344 1
+ 3977 3978
+ 4340 4346
+ 4004 4005
+ 4343 4348
= 4349 1
+ 17 4346
+ 2553 4351
+ 112 4348
+ 311 4353
= 4354 4026
+ 112 4033
+ 4004 113
= 4356 4357
+ 127 8
+ 5 128
= 4359 4360
all 4361
spec 34 17 1760
spec 4362 3977 4363
spec 4358 3978 4364
refl 4352
law 4366
subst 4355 4351 3994 4365 4367
+ 4343 1
+ 311 113
= 4369 4370
+ 3891 5
+ 4372 1
+ 3891 8
= 4373 4374
all 4375
spec 23 2553 1760
spec 4376 17 4377
spec 4371 4346 4378
subst 4350 4352 3995 4368 4379
* 51 4340
* 3456 4340
+ 4381 4382
* 51 4343
* 3577 4343
+ 4384 4385
= 4386 1
+ 4340 4382
+ 4343 4385
= 4389 4369
= 4385 1
* 3456 2553
* 3456 17
+ 4392 4393
* 3577 311
* 3577 112
+ 4395 4396
= 4397 1
+ 3977 4393
+ 4004 4396
= 4400 4033
= 4396 1
* 17 290
* 290 4403
* 112 288
* 288 4405
= 4406 1
* 4403 290
* 4405 1
* 112 2917
= 4409 4410
* 127 5
* 4412 1
* 127 59
= 4413 4414
all 4415
spec 86 17 1760
spec 4416 290 4417
spec 4411 290 4418
* 3467 290
* 3575 288
= 4421 2735
= 2917 2735
spec 66 290 1760
spec 4423 17 4424
refl 4420
law 4426
subst 4422 3467 4403 4425 4427
= 1 4421
* 3575 1
* 288 386
= 4430 4431
* 1210 1
* 884 59
= 4433 4434
all 4435
spec 86 290 1760
spec 4436 17 4437
spec 4432 290 4438
subst 4429 4420 4404 4439 4427
subst 4407 4420 4408 4428 4440
subst 4407 4408 3978 4419 4441
* 290 3467
* 288 3575
= 4444 2917
refl 4443
law 4446
subst 4445 3467 4403 4425 4447
* 3577 1
* 288 2917
= 4449 4450
spec 4436 290 4437
spec 4451 17 4452
subst 4402 4443 4404 4448 4453
subst 4402 4404 3978 4442 4454
refl 4399
law 4456
subst 4401 4393 3978 4455 4457
+ 1 4396
= 4397 4459
= 4395 1
* 1 3456
* 290 4462
* 5 3577
* 288 4464
= 4465 1
* 2553 3456
* 311 1
* 5 2917
= 4468 4469
spec 86 1 1760
spec 85 290 4471
spec 4470 3456 4472
* 2732 3456
* 3937 3577
* 1 3577
= 4475 4476
spec 4423 1 4424
refl 4474
law 4479
subst 4477 2732 2553 4478 4480
= 1 4475
* 3937 1
* 288 59
= 4483 4484
spec 4436 1 4437
spec 4485 3456 4486
subst 4482 4474 4463 4487 4480
subst 4466 4474 4467 4481 4488
subst 4466 4467 3977 4473 4489
* 290 2553
* 290 4491
* 288 311
* 288 4493
= 4494 2917
= 4493 1
* 2553 290
spec 4470 290 4472
* 2732 290
* 3937 288
= 4500 2735
refl 4499
law 4502
subst 4501 2732 2553 4478 4503
= 1 4500
spec 4485 290 4486
subst 4505 4499 4491 4506 4503
subst 4496 4499 4497 4504 4507
subst 4496 4497 4462 4498 4508
refl 4492
law 4510
subst 4495 4491 4462 4509 4511
spec 4451 2553 4452
subst 4461 4492 4463 4512 4513
subst 4461 4463 3977 4490 4514
refl 4394
law 4516
subst 4460 4392 3977 4515 4517
subst 4398 4399 4346 4458 4518
* 3577 4026
+ 4395 4449
= 4520 4521
* 3688 8
* 3688 5
* 3688 1
+ 4524 4525
= 4523 4526
all 4527
spec 74 3456 1760
spec 4528 2553 4529
spec 4522 17 4530
subst 4391 4394 4346 4519 4531
refl 4388
law 4533
subst 4390 4382 4346 4532 4534
+ 1 4385
= 4386 4536
= 4384 1
* 51 2553
* 51 17
+ 4539 4540
* 51 311
+ 4542 218
= 4543 1
+ 2553 4540
+ 311 218
= 4546 4026
spec 56 17 1760
refl 4545
law 4549
subst 4547 4540 17 4548 4550
+ 1 218
= 4543 4552
spec 56 2553 1760
refl 4541
law 4555
subst 4553 4539 2553 4554 4556
subst 4544 4545 4340 4551 4557
* 51 4026
+ 4542 55
= 4559 4560
* 51 8
+ 234 55
= 4562 4563
all 4564
spec 74 51 1760
spec 4565 2553 4566
spec 4561 17 4567
subst 4538 4541 4340 4558 4568
refl 4383
law 4570
subst 4537 4381 4340 4569 4571
subst 4387 4388 4347 4535 4572
* 4342 1
+ 55 4449
= 4574 4575
spec 2408 3456 2409
spec 4576 4340 4577
subst 4345 4383 4347 4573 4578
subst 4345 4347 3995 4380 4579
* 4339 3915
* 4342 3938
= 4582 4574
+ 1 112
= 3938 4584
refl 3915
law 4586
subst 4585 2732 2553 4478 4587
refl 4581
law 4589
subst 4583 3915 4340 4588 4590
* 1 3938
= 3989 4592
+ 3577 1
+ 1 3577
= 4594 4595
spec 15 3456 1760
spec 4596 51 4597
refl 3920
law 4599
subst 4593 3457 4339 4598 4600
subst 4338 4581 4341 4591 4601
subst 4338 4341 3995 4580 4602
refl 4335
law 4604
subst 4337 3920 3995 4603 4605
+ 1 3989
= 3990 4607
= 3932 1
+ 3980 3981
+ 289 3873
+ 4610 4611
+ 3998 3999
+ 3873 3929
+ 4613 4614
= 4615 1
+ 3981 4611
+ 3980 4617
+ 3999 4614
+ 3998 4619
= 4620 4043
+ 3999 4118
+ 3873 4191
= 4622 4623
spec 4199 289 4200
spec 4624 3873 4625
refl 4618
law 4627
subst 4621 4617 3983 4626 4628
+ 4613 1
+ 3998 4191
= 4630 4631
spec 4329 3981 4330
spec 4632 4611 4633
subst 4616 4618 3984 4629 4634
+ 4610 3875
+ 4613 3931
= 4637 4630
= 3931 1
+ 3873 289
spec 4254 289 4255
= 3931 4122
= 3024 2920
spec 66 288 1760
spec 4643 17 4644
refl 3875
law 4646
subst 4642 3874 289 4645 4647
subst 4639 4640 4611 4641 4648
refl 4636
law 4650
subst 4638 3875 4611 4649 4651
+ 1 3931
= 3932 4653
= 3928 1
+ 3891 112
* 290 4656
+ 3923 127
* 288 4658
= 4659 1
* 290 3891
+ 4661 3177
* 288 3923
+ 4663 3193
= 4664 1
+ 3980 3177
+ 3998 3193
= 4667 4043
spec 4423 112 4424
refl 4666
law 4670
subst 4668 3177 3981 4669 4671
+ 1 3193
= 4664 4673
= 4663 1
* 4403 884
spec 4411 884 4418
* 3467 884
* 3575 891
= 4679 3027
refl 4678
law 4681
subst 4680 3467 4403 4425 4682
= 1 4679
spec 4432 884 4438
subst 4684 4678 4661 4685 4682
subst 4675 4678 4676 4683 4686
subst 4675 4676 3980 4677 4687
refl 4662
law 4689
subst 4674 4661 3980 4688 4690
subst 4665 4666 4610 4672 4691
+ 3923 1
* 288 4693
+ 4663 2917
= 4694 4695
* 884 8
+ 1210 3024
= 4697 4698
all 4699
spec 74 290 1760
spec 4700 3891 4701
spec 4696 112 4702
subst 4660 4662 4610 4692 4703
= 3928 2917
+ 1 127
= 128 4706
spec 15 112 1760
spec 4707 3891 4708
refl 3918
law 4710
subst 4705 3892 4656 4709 4711
subst 4655 4657 4610 4704 4712
refl 3919
law 4714
subst 4654 3918 4610 4713 4715
subst 4609 4636 4612 4652 4716
subst 4609 4612 3984 4635 4717
refl 3921
law 4719
subst 4608 3919 3984 4718 4720
subst 3992 4335 3996 4606 4721
subst 3992 3996 3988 4334 4722
subst 3991 3921 3988 4723 4720
+ 3978 3981
+ 3977 4725
+ 2553 4726
+ 3980 4611
+ 17 4728
+ 4727 4729
+ 4005 3999
+ 4004 4731
+ 311 4732
+ 3998 4614
+ 112 4734
+ 4733 4735
= 4736 1
+ 4726 4729
+ 2553 4738
+ 4732 4735
+ 311 4740
= 4741 4026
= 4740 1
+ 4725 4729
+ 3977 4744
+ 4731 4735
+ 4004 4746
= 4747 4033
= 4746 1
+ 17 3984
+ 3978 4750
+ 4005 113
+ 112 4041
= 4752 4753
* 127 3688
+ 4755 8
+ 4755 1
+ 5 4757
= 4756 4758
all 4759
spec 34 3978 1760
spec 4760 17 4761
spec 4754 3984 4762
+ 3981 4729
+ 3978 4764
+ 3999 4735
+ 4005 4766
= 4767 4041
= 4766 1
+ 3981 4728
+ 17 4770
+ 3999 4734
+ 112 4772
= 4773 113
= 4772 1
+ 3999 4043
= 4776 4631
spec 4199 3980 4200
spec 4777 4611 4778
subst 4775 4618 3984 4629 4779
refl 4771
law 4781
subst 4774 4770 3984 4780 4782
spec 4208 4728 4209
subst 4769 4771 4750 4783 4784
refl 4765
law 4786
subst 4768 4764 4750 4785 4787
+ 4731 1
= 4789 4192
+ 4755 5
+ 4791 1
= 4792 4756
all 4793
spec 23 3978 1760
spec 4794 3981 4795
spec 4790 4729 4796
subst 4749 4765 4751 4788 4797
subst 4749 4751 3986 4763 4798
refl 4745
law 4800
subst 4748 4744 3986 4799 4801
+ 4732 1
+ 4004 4789
= 4803 4804
* 884 3688
* 17 4806
+ 4807 5
+ 4808 1
+ 4807 8
= 4809 4810
all 4811
spec 23 3977 1760
spec 4812 4725 4813
spec 4805 4729 4814
subst 4743 4745 3987 4802 4815
refl 4739
law 4817
subst 4742 4738 3987 4816 4818
+ 4733 1
+ 311 4803
= 4820 4821
spec 4376 4726 4377
spec 4822 4729 4823
subst 4737 4739 3988 4819 4824
+ 4727 3956
+ 4733 3966
= 4827 4820
= 3966 1
+ 17 3980
+ 4611 4830
+ 112 3998
+ 4614 4832
= 4833 1
+ 3980 3873
+ 17 4835
+ 289 4836
+ 3998 3929
+ 112 4838
+ 3873 4839
= 4840 1
+ 289 4835
+ 17 4842
+ 3873 4838
+ 112 4844
= 4845 113
+ 3873 4043
+ 3998 4118
= 4847 4848
spec 4125 3980 4126
spec 4849 3873 4850
refl 4843
law 4852
subst 4846 4842 4728 4851 4853
spec 4134 4835 4135
subst 4841 4843 4729 4854 4855
+ 3873 4830
+ 289 4857
+ 3929 4832
+ 3873 4859
= 4860 4118
= 4859 1
+ 3873 3980
+ 17 4863
+ 3929 3998
+ 112 4865
= 4866 113
spec 4254 3980 4255
refl 4864
law 4869
subst 4867 4863 4835 4868 4870
spec 4262 3980 4269
subst 4862 4864 4836 4871 4872
refl 4858
law 4874
subst 4861 4857 4836 4873 4875
+ 4614 1
+ 3873 4122
= 4877 4878
spec 4314 3873 4315
spec 4879 4830 4880
subst 4834 4858 4837 4876 4881
subst 4834 4837 4729 4856 4882
+ 4611 3955
+ 4614 3965
= 4885 4877
= 3965 113
= 3964 1
* 3979 17
* 3997 112
= 4890 1
* 290 3464
* 288 3569
= 4893 2917
* 891 1
= 4895 3027
spec 66 884 1760
spec 4896 17 4897
refl 4892
law 4899
subst 4894 3464 3891 4898 4900
* 3997 1
* 288 4895
= 4902 4903
spec 4436 884 4437
spec 4904 17 4905
subst 4891 4892 4661 4901 4906
subst 4891 4661 3980 4688 4907
= 3964 1603
spec 4896 290 4897
refl 3954
law 4911
subst 4909 3953 3979 4910 4912
subst 4888 4889 3980 4908 4913
refl 3955
law 4915
subst 4887 3954 3980 4914 4916
refl 4884
law 4918
subst 4886 3955 4830 4917 4919
+ 1 3965
= 3966 4921
= 3962 1
+ 1 3930
= 3962 4924
spec 4896 112 4897
refl 3952
law 4927
subst 4925 3930 3873 4926 4928
subst 4923 3875 4640 4648 4929
subst 4923 4640 4611 4641 4930
refl 3956
law 4932
subst 4922 3952 4611 4931 4933
subst 4829 4884 4831 4920 4934
subst 4829 4831 4729 4883 4935
refl 4826
law 4937
subst 4828 3956 4729 4936 4938
+ 1 3966
= 3974 4940
= 3973 1
+ 4403 112
+ 4462 4943
+ 1 4944
* 290 4945
+ 4405 127
+ 4464 4947
+ 5 4948
* 288 4949
= 4950 1
* 290 4944
+ 2732 4952
* 288 4948
+ 3937 4954
= 4955 1
+ 2553 4952
+ 311 4954
= 4958 4026
= 4954 1
* 290 4943
+ 4463 4961
* 288 4947
+ 4465 4963
= 4964 1
+ 3977 4961
+ 4004 4963
= 4967 4033
= 4963 1
+ 4404 3177
+ 4406 3193
= 4971 1
+ 3978 3177
+ 4005 3193
= 4974 4041
refl 4973
law 4976
subst 4975 3177 3981 4669 4977
= 4971 4673
refl 4970
law 4980
subst 4979 4404 3978 4442 4981
subst 4972 4973 4725 4978 4982
+ 4405 1
* 288 4984
+ 4406 2917
= 4985 4986
spec 4700 4403 4701
spec 4987 112 4988
subst 4969 4970 4725 4983 4989
refl 4966
law 4991
subst 4968 4961 4725 4990 4992
+ 1 4963
= 4964 4994
refl 4962
law 4996
subst 4995 4463 3977 4490 4997
subst 4965 4966 4726 4993 4998
+ 4464 1
* 288 5000
+ 4465 2917
= 5001 5002
spec 4700 4462 4701
spec 5003 4943 5004
subst 4960 4962 4726 4999 5005
refl 4957
law 5007
subst 4959 4952 4726 5006 5008
+ 1 4954
= 4955 5010
refl 4953
law 5012
subst 5011 2732 2553 4478 5013
subst 4956 4957 4727 5009 5014
* 288 8
+ 3937 2917
= 5016 5017
spec 4700 1 4701
spec 5018 4944 5019
subst 4951 4953 4727 5015 5020
= 3973 2917
= 3972 1
+ 1 4462
+ 4943 5024
+ 5 4464
+ 4947 5026
= 5027 1
+ 4462 112
+ 1 5029
+ 4403 5030
+ 4464 127
+ 5 5032
+ 4405 5033
= 5034 1
+ 4403 5029
+ 1 5036
+ 4405 5032
+ 5 5038
= 5039 8
+ 4405 5000
+ 4464 4984
= 5041 5042
* 127 884
+ 5044 8
+ 5044 1
+ 5 5046
= 5045 5047
all 5048
spec 34 4403 1760
spec 5049 4462 5050
spec 5043 112 5051
refl 5037
law 5053
subst 5040 5036 4944 5052 5054
+ 4405 8
+ 5 4984
= 5056 5057
spec 5049 1 5050
spec 5058 5029 5059
subst 5035 5037 4945 5055 5060
+ 112 5024
+ 4403 5062
+ 127 5026
+ 4405 5064
= 5065 4984
= 5064 1
+ 112 4462
+ 1 5068
+ 127 4464
+ 5 5070
= 5071 8
spec 4707 4462 4708
refl 5069
law 5074
subst 5072 5068 5029 5073 5075
+ 278 8
+ 278 1
+ 5 5078
= 5077 5079
all 5080
spec 34 112 1760
spec 5081 1 5082
spec 4361 4462 5083
subst 5067 5069 5030 5076 5084
refl 5063
law 5086
subst 5066 5062 5030 5085 5087
+ 4947 1
+ 4405 128
= 5089 5090
+ 5044 5
+ 5092 1
= 5093 5045
all 5094
spec 23 4403 1760
spec 5095 112 5096
spec 5091 5024 5097
subst 5028 5063 5031 5088 5098
subst 5028 5031 4945 5061 5099
+ 4943 3458
+ 4947 3971
= 5102 5089
= 3971 1
* 4339 1
* 4342 5
= 5106 1
* 3456 1
+ 55 5108
* 3577 5
+ 234 5110
= 5111 1
+ 1 5108
+ 5 5110
= 5114 8
= 5110 1
* 290 2732
* 288 3937
= 5118 2917
refl 5117
law 5120
subst 5119 2732 2553 4478 5121
spec 4451 1 4452
subst 5116 5117 4491 5122 5123
subst 5116 4491 4462 4509 5124
refl 5113
law 5126
subst 5115 5108 4462 5125 5127
+ 1 5110
= 5111 5129
spec 56 1 1760
refl 5109
law 5132
subst 5130 55 1 5131 5133
subst 5112 5113 5024 5128 5134
spec 4576 1 4577
subst 5107 5109 5024 5135 5136
= 3971 64
refl 3458
law 5139
subst 5138 3457 4339 4598 5140
subst 5104 5105 5024 5137 5141
refl 5101
law 5143
subst 5103 3458 5024 5142 5144
+ 1 3971
= 3972 5146
= 3576 4706
refl 3468
law 5149
subst 5148 3467 4403 4425 5150
refl 3469
law 5152
subst 5147 3468 4943 5151 5153
subst 5023 5101 5025 5145 5154
subst 5023 5025 4945 5100 5155
refl 3969
law 5157
subst 5022 3469 4945 5156 5158
subst 4942 4946 4727 5021 5159
refl 3970
law 5161
subst 4941 3969 4727 5160 5162
subst 3975 4826 4730 4939 5163
subst 3975 4730 3988 4825 5164
subst 3975 3988 3921 4724 5165
+ 2917 3966
= 5167 3974
= 1 3960
refl 3466
law 5170
subst 5169 3466 3469 1760 5171
subst 5168 3469 3466 5172 5162
subst 3968 3970 3921 5166 5173
+ 3883 1603
+ 5175 3874
+ 5176 3939
= 5177 3967
+ 288 51
= 1 3836
refl 3688
law 5181
subst 5180 3688 5179 1760 5182
+ 884 51
* 5184 112
+ 3883 5185
+ 5186 3874
+ 5187 3939
= 5188 1
* 290 3979
* 1 5190
+ 3980 4728
+ 17 5192
+ 1557 5193
+ 5191 5194
+ 5191 5195
= 1 3967
+ 1557 3980
+ 5191 5198
+ 5191 5199
+ 5200 4729
* 288 3997
* 5 5202
+ 289 3998
+ 5203 5204
+ 5203 5205
+ 5206 4735
= 5207 1
+ 5199 4729
+ 5191 5209
+ 5205 4735
+ 5203 5211
+ 5203 1
= 5212 5213
= 5211 1
+ 5198 4729
+ 5191 5216
+ 5204 4735
+ 5203 5218
= 5219 5213
= 5218 1
+ 3980 4729
+ 1557 5222
+ 3998 4735
+ 289 5224
+ 289 1
= 5225 5226
spec 4061 4728 4062
refl 5223
law 5229
subst 5227 5222 5193 5228 5230
+ 5204 1
+ 289 4043
= 5232 5233
+ 3873 5
+ 5235 1
+ 3873 8
= 5236 5237
all 5238
spec 23 1557 1760
spec 5239 3980 5240
spec 5234 4729 5241
subst 5221 5223 5194 5231 5242
refl 5217
law 5244
subst 5220 5216 5194 5243 5245
+ 5205 1
+ 5203 5232
= 5247 5248
* 884 4046
* 17 5250
+ 5251 5
+ 5252 1
+ 5251 8
= 5253 5254
all 5255
spec 23 5191 1760
spec 5256 5198 5257
spec 5249 4729 5258
subst 5215 5217 5195 5246 5259
refl 5210
law 5261
subst 5214 5209 5195 5260 5262
+ 5206 1
+ 5203 5247
= 5264 5265
spec 5256 5199 5257
spec 5266 4729 5267
subst 5208 5210 5196 5263 5268
+ 5200 3956
+ 5206 3966
= 5271 5264
refl 5270
law 5273
subst 5272 3956 4729 4936 5274
= 3967 4940
= 3961 1
* 1 3979
+ 5 3891
+ 5278 5279
+ 5278 5280
* 290 5281
* 5 3997
+ 17 3923
+ 5283 5284
+ 5283 5285
* 288 5286
= 5287 1
* 290 5278
* 290 5280
+ 5289 5290
* 288 5283
* 288 5285
+ 5292 5293
= 5294 1
+ 5191 5290
+ 5203 5293
= 5297 5213
= 5293 1
* 290 5279
+ 5289 5300
* 288 5284
+ 5292 5302
= 5303 1
+ 5191 5300
+ 5203 5302
= 5306 5213
= 5302 1
+ 291 4661
+ 3874 4663
= 5310 1
+ 1557 4661
+ 289 4663
= 5313 5226
refl 5312
law 5315
subst 5314 4661 3980 4688 5316
+ 1 4663
= 5310 5318
spec 4423 5 4424
refl 5309
law 5321
subst 5319 291 1557 5320 5322
subst 5311 5312 5198 5317 5323
* 288 25
+ 3874 2917
= 5325 5326
spec 4700 5 4701
spec 5327 3891 5328
subst 5308 5309 5198 5324 5329
refl 5305
law 5331
subst 5307 5300 5198 5330 5332
+ 1 5302
= 5303 5334
= 5292 1
* 2553 3979
spec 4470 3979 4472
* 2732 3979
* 3937 3997
* 1 3997
= 5340 5341
refl 5339
law 5343
subst 5342 2732 2553 4478 5344
= 1 5340
spec 4485 3979 4486
subst 5346 5339 5289 5347 5344
subst 5336 5339 5337 5345 5348
subst 5336 5337 5191 5338 5349
refl 5301
law 5351
subst 5335 5289 5191 5350 5352
subst 5304 5305 5199 5333 5353
+ 5283 1
* 288 5355
+ 5292 2917
= 5356 5357
spec 4700 5278 4701
spec 5358 5279 5359
subst 5299 5301 5199 5354 5360
refl 5296
law 5362
subst 5298 5290 5199 5361 5363
+ 1 5293
= 5294 5365
refl 5291
law 5367
subst 5366 5289 5191 5350 5368
subst 5295 5296 5200 5364 5369
spec 5358 5280 5359
subst 5288 5291 5200 5370 5371
= 3961 2917
= 3960 1
+ 5278 5278
+ 5279 5375
+ 5283 5283
+ 5284 5377
= 5378 1
+ 5278 3891
+ 5278 5380
+ 5 5381
+ 5283 3923
+ 5283 5383
+ 17 5384
= 5385 1
+ 5 5380
+ 5278 5387
+ 17 5383
+ 5283 5389
= 5390 5355
+ 17 5355
+ 5283 25
= 5392 5393
+ 112 8
+ 5 113
= 5395 5396
all 5397
spec 34 5 1760
spec 5398 5278 5399
spec 5394 3891 5400
refl 5388
law 5402
subst 5391 5387 5280 5401 5403
spec 5394 5380 5400
subst 5386 5388 5281 5404 5405
+ 3891 5375
+ 5 5407
+ 3923 5377
+ 17 5409
= 5410 25
= 5409 1
+ 3891 5278
+ 5278 5413
+ 3923 5283
+ 5283 5415
= 5416 5355
+ 1 3923
= 4693 5418
spec 15 3891 1760
spec 5419 5278 5420
refl 5414
law 5422
subst 5417 5413 5380 5421 5423
+ 3923 5355
+ 5283 4693
= 5425 5426
+ 3897 8
+ 3897 1
+ 5 5429
= 5428 5430
all 5431
spec 34 3891 1760
spec 5432 5278 5433
spec 5427 5278 5434
subst 5412 5414 5381 5424 5435
refl 5408
law 5437
subst 5411 5407 5381 5436 5438
+ 5284 1
+ 17 4693
= 5440 5441
= 159 5395
all 5443
spec 23 5 1760
spec 5444 3891 5445
spec 5442 5375 5446
subst 5379 5408 5382 5439 5447
subst 5379 5382 5281 5406 5448
+ 5279 3453
+ 5284 3959
= 5451 5440
= 3959 1
+ 3979 3979
* 5454 1
+ 3997 3997
* 5456 5
= 5457 1
* 3979 1
+ 5459 5459
* 3997 5
+ 5461 5461
= 5462 1
+ 5278 5459
+ 5283 5461
= 5465 5355
= 5461 1
* 290 2920
* 288 1226
= 5469 1
* 2553 884
spec 4470 884 4472
* 2732 884
* 3937 891
= 5474 3027
refl 5473
law 5476
subst 5475 2732 2553 4478 5477
= 1 5474
spec 4485 884 4486
subst 5479 5473 5468 5480 5477
subst 5470 5473 5471 5478 5481
subst 5470 5471 5278 5472 5482
* 290 3024
* 288 892
= 5485 2917
spec 4896 1 4897
refl 5484
law 5488
subst 5486 3024 2920 5487 5489
spec 4904 1 4905
subst 5467 5484 5468 5490 5491
subst 5467 5468 5278 5483 5492
refl 5464
law 5494
subst 5466 5459 5278 5493 5495
+ 1 5461
= 5462 5497
refl 5460
law 5499
subst 5498 5459 5278 5493 5500
subst 5463 5464 5375 5496 5501
* 5456 1
+ 4902 4902
= 5503 5504
+ 4046 5
* 5506 1
* 4046 1
+ 5508 59
= 5507 5509
all 5510
spec 80 3979 1760
spec 5511 3979 5512
spec 5505 1 5513
subst 5458 5460 5375 5502 5514
= 3959 64
= 3572 1
+ 884 884
* 5518 290
+ 891 891
* 5520 288
= 5521 1
+ 3953 3953
+ 3963 3963
= 5524 1
+ 3979 3953
+ 3997 3963
+ 3997 1
= 5527 5528
refl 5526
law 5530
subst 5529 3953 3979 4910 5531
+ 1 3963
= 5524 5533
refl 5523
law 5535
subst 5534 3953 3979 4910 5536
subst 5525 5526 5454 5532 5537
* 5520 1
+ 4895 4895
= 5539 5540
+ 889 5
* 5542 1
* 889 1
+ 5544 59
= 5543 5545
all 5546
spec 80 884 1760
spec 5547 884 5548
spec 5541 290 5549
subst 5522 5523 5454 5538 5550
= 3572 2735
= 3571 1
* 2378 884
* 2378 891
= 5555 1
* 51 884
+ 5557 5557
* 51 891
+ 5559 5559
= 5560 1
+ 884 5557
+ 891 5559
+ 891 1
= 5563 5564
spec 56 884 1760
refl 5562
law 5567
subst 5565 5557 884 5566 5568
+ 1 5559
= 5560 5570
refl 5558
law 5572
subst 5571 5557 884 5566 5573
subst 5561 5562 5518 5569 5574
spec 2403 884 2410
subst 5556 5558 5518 5575 5576
= 3571 3027
refl 3451
law 5579
subst 5578 216 2378 2426 5580
subst 5553 5554 5518 5577 5581
refl 3452
law 5583
subst 5552 3451 5518 5582 5584
subst 5517 5519 5454 5551 5585
refl 3453
law 5587
subst 5516 3452 5454 5586 5588
subst 5453 5455 5375 5515 5589
refl 5450
law 5591
subst 5452 3453 5375 5590 5592
+ 1 3959
= 3960 5594
= 3958 1
spec 5419 5 5420
= 3958 42
refl 3465
law 5599
subst 5598 3464 3891 4898 5600
subst 5596 4372 5279 5597 5601
subst 5595 3465 5279 5602 5171
subst 5374 5450 5376 5593 5603
subst 5374 5376 5281 5449 5604
refl 3951
law 5606
subst 5373 3466 5281 5605 5607
subst 5277 5282 5200 5372 5608
refl 3957
law 5610
subst 5276 3951 5200 5609 5611
subst 3968 5270 5201 5275 5612
subst 3968 5201 5196 5269 5613
subst 5197 3957 5196 5614 5611
+ 17 4611
+ 1557 5616
+ 3980 3980
+ 5191 5618
+ 5191 5619
+ 5617 5620
+ 112 4614
+ 289 5622
+ 3998 3998
+ 5203 5624
+ 5203 5625
+ 5623 5626
= 5627 1
+ 5191 5193
+ 5191 5629
+ 1557 5630
+ 3998 4734
+ 112 5632
+ 5203 5633
+ 5203 5634
+ 289 5635
= 5636 1
+ 1557 5629
+ 5191 5638
+ 289 5634
+ 5203 5640
= 5641 5213
+ 289 5213
+ 5203 5226
= 5643 5644
+ 5 4118
= 5237 5646
all 5647
spec 34 1557 1760
spec 5648 5191 5649
spec 5645 5193 5650
refl 5639
law 5652
subst 5642 5638 5195 5651 5653
spec 5645 5629 5650
subst 5637 5639 5196 5654 5655
+ 5616 5620
+ 1557 5657
+ 5622 5626
+ 289 5659
= 5660 5226
= 5659 1
+ 5191 5192
+ 5191 5663
+ 17 5664
+ 5203 5632
+ 5203 5666
+ 112 5667
= 5668 1
+ 17 5663
+ 5191 5670
+ 112 5666
+ 5203 5672
= 5673 5213
+ 112 5213
+ 5203 113
= 5675 5676
spec 4362 5191 4363
spec 5677 5192 5678
refl 5671
law 5680
subst 5674 5670 5629 5679 5681
spec 5677 5663 5678
subst 5669 5671 5630 5682 5683
+ 4611 5620
+ 17 5685
+ 4614 5626
+ 112 5687
= 5688 113
= 5687 1
+ 3980 4835
+ 5191 5691
+ 5191 5692
+ 289 5693
+ 3998 4838
+ 5203 5695
+ 5203 5696
+ 3873 5697
= 5698 1
+ 289 5692
+ 5191 5700
+ 3873 5696
+ 5203 5702
= 5703 5213
= 5702 1
+ 289 5691
+ 5191 5706
+ 3873 5695
+ 5203 5708
= 5709 5213
= 5708 1
+ 3980 4842
+ 3998 4844
= 5713 4043
refl 5712
law 5715
subst 5714 4842 4728 4851 5716
spec 4849 4835 4850
subst 5711 5712 5192 5717 5718
refl 5707
law 5720
subst 5710 5706 5192 5719 5721
+ 3873 5213
+ 5203 4118
= 5723 5724
spec 4125 5191 4126
spec 5725 5691 5726
subst 5705 5707 5663 5722 5727
refl 5701
law 5729
subst 5704 5700 5663 5728 5730
spec 5725 5692 5726
subst 5699 5701 5664 5731 5732
+ 3873 5620
+ 289 5734
+ 3929 5626
+ 3873 5736
= 5737 4118
= 5736 1
+ 3873 5619
+ 5191 5740
+ 3929 5625
+ 5203 5742
= 5743 5213
= 5742 1
+ 3873 5618
+ 5191 5746
+ 3929 5624
+ 5203 5748
= 5749 5213
= 5748 1
+ 3980 4863
+ 3998 4865
= 5753 4043
refl 5752
law 5755
subst 5754 4863 4835 4868 5756
+ 3929 4043
+ 3998 4122
= 5758 5759
spec 4267 3980 4268
spec 5760 3980 5761
subst 5751 5752 5691 5757 5762
refl 5747
law 5764
subst 5750 5746 5691 5763 5765
+ 3929 5213
+ 5203 4122
= 5767 5768
spec 4267 5191 4268
spec 5769 5618 5770
subst 5745 5747 5692 5766 5771
refl 5741
law 5773
subst 5744 5740 5692 5772 5774
spec 5769 5619 5770
subst 5739 5741 5693 5775 5776
refl 5735
law 5778
subst 5738 5734 5693 5777 5779
spec 4879 5620 4880
subst 5690 5735 5694 5780 5781
subst 5690 5694 5664 5733 5782
refl 5686
law 5784
subst 5689 5685 5664 5783 5785
+ 5622 1
+ 112 4877
= 5787 5788
+ 127 5
+ 5790 1
= 5791 4359
all 5792
spec 23 17 1760
spec 5793 4611 5794
spec 5789 5620 5795
subst 5662 5686 5665 5786 5796
subst 5662 5665 5630 5684 5797
refl 5658
law 5799
subst 5661 5657 5630 5798 5800
+ 5623 1
+ 289 5787
= 5802 5803
spec 5239 5616 5240
spec 5804 5620 5805
subst 5628 5658 5631 5801 5806
subst 5628 5631 5196 5656 5807
+ 5617 3916
+ 5623 3939
= 5810 5802
= 3939 1
* 5454 4340
* 5456 4343
= 5814 1
+ 5191 3980
+ 5816 5816
+ 5203 3998
+ 5818 5818
= 5819 1
+ 3980 5816
+ 5191 5821
+ 3998 5818
+ 5203 5823
= 5824 5213
+ 3998 5213
+ 5203 4043
= 5826 5827
spec 4052 5191 4053
spec 5828 3980 5829
refl 5822
law 5831
subst 5825 5821 5619 5830 5832
+ 5818 1
= 5834 5827
spec 5256 3980 5257
spec 5835 5816 5836
subst 5820 5822 5620 5833 5837
* 3979 4340
+ 5839 5839
* 3997 4343
+ 5841 5841
= 5842 1
+ 5816 5839
+ 5818 5841
= 5845 5834
= 5841 1
* 3979 2553
+ 5848 4889
* 3997 311
+ 5850 4890
= 5851 1
+ 5191 4889
+ 5203 4890
= 5854 5213
refl 5853
law 5856
subst 5855 4889 3980 4908 5857
+ 1 4890
= 5851 5859
= 5850 1
* 884 2553
* 290 5862
* 891 311
* 288 5864
= 5865 2917
= 5864 1
* 1 3953
* 5 3963
= 5869 59
refl 5868
law 5871
subst 5870 3953 3979 4910 5872
* 2920 290
* 1226 1
* 5 4895
= 5875 5876
spec 85 884 4471
spec 5877 290 5878
* 3024 290
* 892 288
= 5881 2735
refl 5880
law 5883
subst 5882 3024 2920 5487 5884
= 1 5881
* 892 1
* 891 59
= 5887 5888
* 1875 1
* 889 59
= 5890 5891
all 5892
spec 86 884 1760
spec 5893 1 5894
spec 5889 290 5895
subst 5886 5880 5862 5896 5884
subst 5867 5880 5874 5885 5897
subst 5867 5874 5868 5879 5898
subst 5867 5868 5278 5873 5899
refl 5863
law 5901
subst 5866 5862 5278 5900 5902
spec 4904 2553 4905
subst 5861 5863 5289 5903 5904
subst 5861 5289 5191 5350 5905
refl 5849
law 5907
subst 5860 5848 5191 5906 5908
subst 5852 5853 5816 5858 5909
* 3997 4026
+ 5850 4902
= 5911 5912
* 4046 8
* 4046 5
+ 5915 5508
= 5914 5916
all 5917
spec 74 3979 1760
spec 5918 2553 5919
spec 5913 17 5920
subst 5847 5849 5816 5910 5921
refl 5844
law 5923
subst 5846 5839 5816 5922 5924
+ 1 5841
= 5842 5926
refl 5840
law 5928
subst 5927 5839 5816 5922 5929
subst 5843 5844 5817 5925 5930
spec 5505 4340 5513
subst 5815 5840 5817 5931 5932
subst 5815 5817 5620 5838 5933
* 5454 3915
* 5456 3938
= 5936 5503
refl 5935
law 5938
subst 5937 3915 4340 4588 5939
= 3939 4592
refl 3916
law 5942
subst 5941 3452 5454 5586 5943
subst 5812 5935 5813 5940 5944
subst 5812 5813 5620 5934 5945
refl 5809
law 5947
subst 5811 3916 5620 5946 5948
+ 1 3939
= 5188 5950
* 5179 17
+ 3930 5952
+ 5953 291
= 5187 1
+ 5616 1557
+ 5622 289
= 5957 1
+ 1557 4611
+ 17 5959
+ 112 5226
+ 289 113
= 5961 5962
spec 4362 1557 4363
spec 5963 4611 5964
+ 4611 1557
+ 17 5966
+ 4614 289
+ 112 5968
= 5969 113
= 5968 1
+ 1557 3873
+ 289 5972
+ 3873 5226
+ 289 4118
= 5974 5975
spec 4125 1557 4126
spec 5976 3873 5977
+ 3873 1557
+ 289 5979
+ 3929 289
+ 3873 5981
= 5982 4118
spec 4254 1557 4255
refl 5980
law 5985
subst 5983 5979 5972 5984 5986
spec 4879 1557 4880
subst 5971 5980 5973 5987 5988
subst 5971 5973 5959 5978 5989
refl 5967
law 5991
subst 5970 5966 5959 5990 5992
spec 5789 1557 5795
subst 5958 5967 5960 5993 5994
subst 5958 5960 5617 5965 5995
+ 5616 291
+ 5622 3874
= 5998 5787
refl 5997
law 6000
subst 5999 291 1557 5320 6001
+ 1 3874
= 5187 6003
= 5186 1
+ 17 289
+ 3873 6006
+ 112 3873
+ 3929 6008
= 6009 1
+ 17 4640
+ 3929 3873
+ 112 6012
= 6013 113
refl 6011
law 6015
subst 6014 4640 4611 4641 6016
spec 4262 289 4269
subst 6010 6011 5616 6017 6018
+ 3873 5952
+ 3929 5185
= 6021 4122
= 5185 1
+ 51 288
* 6024 17
+ 51 884
* 6026 112
= 6027 1
+ 4540 3874
+ 218 3930
= 6030 1
+ 17 3874
+ 112 3930
= 6033 113
refl 6032
law 6035
subst 6034 3874 289 4645 6036
= 6030 4924
refl 6029
law 6039
subst 6038 4540 17 4548 6040
subst 6031 6032 6006 6037 6041
* 6026 1
+ 55 3024
= 6043 6044
spec 2408 288 2409
spec 6045 17 6046
subst 6028 6029 6006 6042 6047
= 5185 1603
+ 884 1
+ 1 884
= 6050 6051
spec 15 288 1760
spec 6052 51 6053
refl 5952
law 6055
subst 6049 5179 6024 6054 6056
subst 6023 6025 6006 6048 6057
refl 6020
law 6059
subst 6022 5952 6006 6058 6060
+ 1 5185
= 5186 6062
refl 5953
law 6064
subst 6063 3930 3873 4926 6065
subst 6005 6020 6007 6061 6066
subst 6005 6007 5616 6019 6067
refl 5954
law 6069
subst 6004 5953 5616 6068 6070
subst 5955 5997 5956 6002 6071
subst 5955 5956 5617 5996 6072
+ 5954 3916
refl 6074
law 6075
subst 5951 5954 5617 6073 6076
subst 5189 5809 5621 5949 6077
subst 5189 5621 5196 5808 6078
subst 5189 5196 3957 5615 6079
subst 5178 5179 3688 5183 6080
subst 3950 3957 3921 5174 6081
* 17 3688
+ 6083 3873
+ 3980 6084
+ 3980 6085
+ 1557 6086
+ 5191 6087
+ 5191 6088
= 1 3949
+ 1557 6084
+ 6091 5620
* 112 3836
+ 6093 3929
+ 289 6094
+ 6095 5626
= 6096 1
+ 5191 6086
+ 5191 6098
+ 1557 6099
+ 3998 6094
+ 3998 6101
+ 5203 6102
+ 5203 6103
+ 289 6104
= 6105 1
+ 1557 6098
+ 5191 6107
+ 289 6103
+ 5203 6109
= 6110 5213
spec 5645 6086 5650
refl 6108
law 6113
subst 6111 6107 6088 6112 6114
spec 5645 6098 5650
subst 6106 6108 6089 6115 6116
+ 6084 5620
+ 1557 6118
+ 6094 5626
+ 289 6120
= 6121 5226
= 6120 1
+ 6083 5693
+ 6093 5697
= 6125 1
+ 6083 5692
+ 5191 6127
+ 6093 5696
+ 5203 6129
= 6130 5213
= 6129 1
+ 6083 5691
+ 5191 6133
+ 6093 5695
+ 5203 6135
= 6136 5213
= 6135 1
+ 6083 4835
+ 3980 6139
+ 6093 4838
+ 3998 6141
= 6142 4043
+ 6093 4043
+ 6093 1
+ 3998 6145
= 6144 6146
* 889 889
* 127 6148
+ 6149 8
+ 6149 1
+ 5 6151
= 6150 6152
all 6153
spec 34 6083 1760
spec 6154 3980 6155
spec 6147 3873 6156
refl 6140
law 6158
subst 6143 6139 6085 6157 6159
spec 6147 4835 6156
subst 6138 6140 6086 6160 6161
refl 6134
law 6163
subst 6137 6133 6086 6162 6164
+ 6093 5213
+ 5203 6145
= 6166 6167
spec 6154 5191 6155
spec 6168 5691 6169
subst 6132 6134 6098 6165 6170
refl 6128
law 6172
subst 6131 6127 6098 6171 6173
spec 6168 5692 6169
subst 6126 6128 6099 6174 6175
+ 6083 5734
+ 6093 5736
= 6178 6145
refl 6177
law 6180
subst 6179 5734 5693 5777 6181
+ 6094 1
+ 6093 4122
= 6183 6184
+ 6149 5
+ 6186 1
= 6187 6150
all 6188
spec 23 6083 1760
spec 6189 3873 6190
spec 6185 5620 6191
subst 6123 6177 6124 6182 6192
subst 6123 6124 6099 6176 6193
refl 6119
law 6195
subst 6122 6118 6099 6194 6196
+ 6095 1
+ 289 6183
= 6198 6199
spec 5239 6084 5240
spec 6200 5620 6201
subst 6097 6119 6100 6197 6202
subst 6097 6100 6089 6117 6203
+ 6091 3916
+ 6095 3939
= 6206 6198
refl 6205
law 6208
subst 6207 3916 5620 5946 6209
= 3949 5950
= 3948 1
+ 6084 1557
+ 6094 289
= 6214 1
+ 6083 5972
+ 6093 5226
+ 289 6145
= 6217 6218
spec 6154 1557 6155
spec 6219 3873 6220
+ 6083 5979
+ 6093 5981
= 6223 6145
refl 6222
law 6225
subst 6224 5979 5972 5984 6226
spec 6185 1557 6191
subst 6215 6222 6216 6227 6228
subst 6215 6216 6091 6221 6229
+ 6084 291
+ 6094 3874
= 6232 6183
refl 6231
law 6234
subst 6233 291 1557 5320 6235
= 3948 6003
= 3947 1
+ 3873 6083
spec 4254 6083 4255
+ 3873 3942
+ 3929 3946
= 6242 4122
= 3946 1
* 884 3891
* 891 3923
= 6246 1
* 3891 884
* 3923 1
* 112 4895
= 6249 6250
spec 4416 884 4417
spec 6251 884 6252
* 3464 884
* 3569 891
= 6255 3027
refl 6254
law 6257
subst 6256 3464 3891 4898 6258
= 1 6255
* 3569 1
* 891 386
= 6261 6262
spec 5893 17 5894
spec 6263 884 6264
subst 6260 6254 6245 6265 6258
subst 6247 6254 6248 6259 6266
subst 6247 6248 6083 6253 6267
* 884 3464
* 891 3569
= 6270 4895
refl 6269
law 6272
subst 6271 3464 3891 4898 6273
* 3836 1
* 891 4895
= 6275 6276
spec 5893 884 5894
spec 6277 17 6278
subst 6244 6269 6245 6274 6279
subst 6244 6245 6083 6268 6280
refl 6241
law 6282
subst 6243 3942 6083 6281 6283
+ 1 3946
= 3947 6285
refl 3943
law 6287
subst 6286 3930 3873 4926 6288
subst 6238 6241 6239 6284 6289
subst 6238 6239 6084 6240 6290
refl 3944
law 6292
subst 6237 3943 6084 6291 6293
subst 6212 6231 6213 6236 6294
subst 6212 6213 6091 6230 6295
refl 3945
law 6297
subst 6211 3944 6091 6296 6298
subst 3950 6205 6092 6210 6299
subst 3950 6092 6089 6204 6300
subst 6090 3945 6089 6301 6298
= 3940 5950
= 3926 1
+ 1 289
= 3926 6305
= 3925 1
* 884 4656
* 891 4658
= 6309 1
+ 6245 3930
+ 6246 3883
= 6312 1
+ 6083 3930
+ 6093 3883
= 6315 6145
refl 6314
law 6317
subst 6316 3930 3873 4926 6318
+ 1 3883
= 6312 6320
refl 6311
law 6322
subst 6321 6245 6083 6268 6323
subst 6313 6314 6084 6319 6324
* 891 4693
+ 6246 4895
= 6326 6327
* 889 8
+ 1875 5544
= 6329 6330
all 6331
spec 74 884 1760
spec 6332 3891 6333
spec 6328 112 6334
subst 6310 6311 6084 6325 6335
= 3925 4895
refl 3913
law 6338
subst 6337 3892 4656 4709 6339
subst 6307 6308 6084 6336 6340
refl 3914
law 6342
subst 6306 3913 6084 6341 6343
subst 6304 6213 6091 6230 6344
refl 3917
law 6346
subst 6303 3914 6091 6345 6347
subst 3941 6205 6092 6210 6348
subst 3941 6092 6089 6204 6349
subst 3941 6089 3945 6302 6350
subst 3941 3945 3921 6082 6351
mp 3922 3936 6352
intro 6353
subst 3908 1557 127 3912 6354
subst 3890 3892 278 3896 6355
subst 3872 3875 255 3879 6356
mp 3862 1760 6357
intro 6358
gen 6359
mp 3472 3852 6360
intro 6361
dne 6362
intro 6363
mp 3256 1760 1760
intro 6365
intro 6366
mp 3258 1760 6367
intro 6368
dne 6369
mp 3256 6364 6370
intro 6371
mp 3254 1760 1760
intro 6373
intro 6374
mp 3258 1760 6375
intro 6376
dne 6377
mp 3254 6372 6378
intro 6379
mp 3259 6380 1760
mp 3463 1760 6381
intro 6382
gen 6383
mp 3261 3448 6384
intro 6385
dne 6386
intro 6387
mp 2555 1760 1760
intro 6389
intro 6390
mp 2557 1760 6391
intro 6392
dne 6393
mp 2555 6388 6394
intro 6395
mp 2552 1760 1760
intro 6397
intro 6398
mp 2557 1760 6399
intro 6400
dne 6401
mp 2552 6396 6402
intro 6403
mp 2558 1760 1760
intro 6405
intro 6406
mp 2560 1760 6407
intro 6408
dne 6409
mp 2558 6404 6410
intro 6411
mp 2550 1760 1760
intro 6413
intro 6414
mp 2560 1760 6415
intro 6416
dne 6417
mp 2550 6412 6418
intro 6419
mp 2561 6420 1760
mp 3208 1760 6421
intro 6422
gen 6423
mp 2563 1760 6424
intro 6425
dne 6426
mp 3192 1760 6427
intro 6428
gen 6429
mp 2566 3176 6430
intro 6431
dne 6432
intro 6433
intro 6434
gen 6435
gen 6436
gen 6437
intro 6438
gen 6439
mp 1873 2468 6440
intro 6441
gen 6442
gen 6443
gen 6444
mp 1756 1767 6445
intro 6446
= 17 2375
imp 6448 89
imp 1730 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
= 169 288
imp 6455 89
all 6456
imp 6457 89
s 2916
+ 6459 1
= 6460 1100
imp 6461 89
all 6462
imp 6463 89
+ 1105 2916
= 127 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 472 6472
imp 6458 6473
all 6474
all 6475
= 250 953
imp 6477 89
all 6478
imp 6479 89
+ 958 112
= 17 6481
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 6480 6486
imp 6487 89
imp 6488 89
imp 6476 6489
imp 6490 89
imp 6491 89
imp 1090 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
* 1 278
= 112 6501
imp 6502 89
imp 6500 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
* 704 17
s 6509
= 7 6510
imp 6511 89
all 6512
imp 6513 89
* 1 6510
+ 6515 5
= 112 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6514 6521
imp 6522 89
imp 6523 89
all 6524
= 278 465
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 454 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
all 6535
spec 482 5 1760
spec 6536 1 6537
spec 480 112 6538
= 169 884
imp 6540 89
all 6541
imp 6542 89
imp 6543 3280
all 6544
all 6545
= 250 1644
imp 6547 89
all 6548
imp 6549 89
+ 1649 112
= 17 6551
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 6550 6556
imp 6557 89
imp 6558 89
imp 6546 6559
imp 6560 89
imp 6561 89
imp 1090 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
= 127 1508
imp 6571 89
imp 6570 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
spec 6575 1 1760
= 127 1083
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 1082 6583
imp 6584 89
= 255 465
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 454 6590
imp 6591 89
= 255 1692
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 1691 6597
imp 6598 89
imp 6592 6599
imp 1685 6600
all 6601
all 6602
= 169 1705
imp 6604 89
all 6605
imp 6606 89
+ 1710 17
= 127 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6607 6613
imp 6614 89
imp 6615 89
imp 6603 6616
imp 6617 89
imp 6618 89
imp 6585 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
spec 6498 17 1760
s 4540
= 217 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 51
= 112 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
* 1098 127
s 6640
= 1559 6641
imp 6642 89
all 6643
imp 6644 89
* 1 6641
+ 6646 1557
= 278 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6645 6652
imp 6653 89
imp 873 6654
imp 1556 6655
all 6656
all 6657
imp 6658 6524
imp 6659 89
imp 6660 89
imp 6639 6661
imp 6662 89
spec 6622 5 1760
mp 6639 1760 1760
= 169 935
imp 6666 89
all 6667
imp 6668 89
= 250 1627
imp 6670 89
all 6671
imp 6672 89
= 7 530
imp 6674 89
all 6675
imp 6676 89
* 1 530
+ 6678 5
= 255 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
* 295 278
s 6687
= 1687 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 311
= 255 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
imp 6686 6701
imp 6673 6702
= 169 1450
imp 6704 89
all 6705
imp 6706 89
* 1098 255
s 6708
= 6460 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 2916
= 262 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
imp 669 6722
imp 6707 6723
all 6724
spec 6725 5 1760
spec 6703 1 6726
+ 262 1
= 6728 935
imp 6729 89
all 6730
imp 6731 89
= 250 290
imp 6733 89
all 6734
imp 6735 89
+ 290 1
= 6737 5
imp 6738 89
all 6739
imp 6740 89
= 250 5
imp 6742 89
all 6743
imp 6744 89
imp 6741 6745
imp 6736 6746
= 703 17
imp 6748 89
all 6749
imp 6750 89
= 703 5
imp 6752 89
all 6753
imp 6754 89
imp 108 6755
imp 6751 6756
all 6757
spec 125 6 1760
spec 6758 255 6759
spec 6747 933 6760
mp 1556 6761 1760
spec 102 255 1760
mp 6732 6762 6763
mp 6669 6727 6764
mp 873 6765 1760
intro 6766
intro 6767
gen 6768
gen 6769
mp 6658 1760 6770
mp 6523 6771 1760
intro 6772
mp 6660 6665 6773
intro 6774
mp 6663 6664 6775
intro 6776
mp 6624 6625 6777
intro 6778
mp 6500 1760 6779
s 704
* 6781 17
s 6782
= 1309 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 1307
= 112 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
= 703 6783
imp 6797 89
all 6798
imp 6799 89
+ 6788 127
= 112 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6800 6806
imp 6807 89
* 1839 112
s 6809
= 951 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 278
= 127 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
= 7 6810
imp 6824 89
all 6825
imp 6826 89
+ 6815 5
= 127 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
= 127 1
imp 6835 6836
imp 6823 6837
* 1005 127
s 6839
= 169 6840
imp 6841 89
all 6842
imp 6843 89
* 1 6840
+ 6845 17
= 278 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6844 6851
imp 6852 89
= 7 6840
imp 6854 89
all 6855
imp 6856 89
+ 6845 5
= 278 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 104
imp 6853 6866
all 6867
= 169 530
imp 6869 89
all 6870
imp 6871 89
+ 6678 17
= 255 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6686 104
imp 6880 6881
all 6882
all 6883
= 262 605
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 604 6889
imp 6890 89
= 262 280
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 277 6896
imp 6897 89
imp 6898 104
imp 6891 6899
all 6900
all 6901
all 6902
spec 759 17 1760
spec 6903 5 6904
spec 6884 702 6905
spec 6868 112 6906
spec 6838 6501 6907
mp 6808 6908 1760
= 951 704
imp 6910 89
all 6911
imp 6912 89
= 934 933
imp 6914 89
all 6915
imp 6916 89
* 933 112
s 6918
= 7 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 5
= 127 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
= 1133 6810
imp 6933 89
all 6934
imp 6935 89
+ 6815 1131
= 127 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6936 6942
imp 6943 89
imp 6932 6944
imp 6917 6945
imp 6669 6655
all 6947
spec 6948 127 1760
spec 6946 1 6949
spec 92 702 1760
mp 6913 6950 6951
mp 6523 6952 1760
mp 6796 6909 6953
mp 6502 6780 6954
intro 6955
mp 6505 6578 6956
intro 6957
mp 6577 1760 6958
intro 6959
gen 6960
mp 6525 6539 6961
intro 6962
dne 6963
intro 6964
mp 1540 1760 1760
intro 6966
intro 6967
mp 1542 1760 6968
intro 6969
dne 6970
mp 1540 6965 6971
intro 6972
mp 1168 1760 1760
intro 6974
intro 6975
mp 1542 1760 6976
intro 6977
dne 6978
mp 1168 6973 6979
intro 6980
mp 1543 1760 1760
intro 6982
intro 6983
mp 1545 1760 6984
intro 6985
dne 6986
mp 1543 6981 6987
intro 6988
mp 1090 1760 1760
intro 6990
intro 6991
mp 1545 1760 6992
intro 6993
dne 6994
mp 1090 6989 6995
intro 6996
mp 1546 6997 1760
mp 6508 1760 6998
intro 6999
gen 7000
mp 1548 1760 7001
intro 7002
dne 7003
mp 6454 1760 7004
intro 7005
gen 7006
mp 1551 1760 7007
intro 7008
dne 7009
intro 7010
gen 7011
gen 7012
gen 7013
mp 1614 6447 7014
intro 7015
imp 2472 2096
all 7017
all 7018
all 7019
imp 7020 2530
imp 7021 89
imp 7022 89
imp 248 7023
imp 7024 89
imp 7025 89
imp 232 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
+ 1131 2349
= 127 7041
+ 5 3255
= 112 7043
imp 7044 89
imp 7042 7045
imp 7046 89
imp 7047 89
imp 7040 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 2634 2492
all 7057
all 7058
all 7059
imp 7060 2711
imp 7061 89
imp 7062 89
imp 248 7063
imp 7064 89
imp 7065 89
imp 232 7066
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
= 278 2551
= 127 2554
imp 7082 89
imp 7081 7083
imp 7084 89
imp 7085 89
imp 7080 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 2818 2673
all 7095
all 7096
all 7097
imp 7098 2895
imp 7099 89
imp 7100 89
imp 248 7101
imp 7102 89
imp 7103 89
imp 232 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
= 255 2733
= 278 2736
imp 7120 89
imp 7119 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 89
all 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 3590 2857
all 7133
all 7134
all 7135
= 934 3597
imp 7137 89
all 7138
imp 7139 89
+ 3602 255
= 127 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
= 951 3612
imp 7149 89
all 7150
imp 7151 89
+ 3617 278
= 17 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7152 7158
imp 7159 89
imp 7160 89
imp 7148 7161
imp 7162 89
imp 7163 89
imp 7136 7164
imp 7165 89
imp 7166 89
imp 248 7167
imp 7168 89
imp 7169 89
imp 232 7170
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
imp 7181 89
all 7182
imp 7183 89
= 262 2918
= 255 2921
imp 7186 89
imp 7185 7187
imp 7188 89
imp 7189 89
imp 7184 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
* 1627 127
s 7199
= 7 7200
imp 7201 89
all 7202
imp 7203 89
* 1 7200
+ 7205 5
= 278 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7204 7211
imp 7212 89
imp 7213 89
all 7214
= 7 527
imp 7216 89
all 7217
imp 7218 89
* 1 527
+ 7220 5
= 255 7221
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
imp 7219 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
= 262 465
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 454 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
all 7241
spec 482 112 1760
spec 7242 17 7243
spec 7231 255 7244
imp 3702 2999
all 7246
all 7247
all 7248
= 934 3729
imp 7250 89
all 7251
imp 7252 89
+ 3734 255
= 127 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7253 7259
imp 7260 89
= 951 3744
imp 7262 89
all 7263
imp 7264 89
+ 3749 278
= 17 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7265 7271
imp 7272 89
imp 7273 89
imp 7261 7274
imp 7275 89
imp 7276 89
imp 7249 7277
imp 7278 89
imp 7279 89
imp 248 7280
imp 7281 89
imp 7282 89
imp 232 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
all 7295
imp 7296 89
= 290 3025
= 262 3028
imp 7299 89
imp 7298 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
= 7 1452
imp 7312 89
all 7313
imp 7314 89
+ 1457 5
= 127 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 89
all 7324
imp 873 89
all 7326
imp 7327 89
imp 6592 89
all 7329
imp 7330 89
all 7331
spec 482 17 1760
spec 7332 5 7333
spec 7328 262 7334
= 250 2819
imp 7336 89
all 7337
imp 7338 89
imp 7339 3722
all 7340
all 7341
all 7342
s 2058
* 7344 112
s 7345
= 934 7346
imp 7347 89
all 7348
imp 7349 89
* 1 7346
+ 7351 255
= 127 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
imp 7350 7357
imp 7358 89
* 7344 5
s 7360
= 951 7361
imp 7362 89
all 7363
imp 7364 89
* 1 7361
+ 7366 278
= 17 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7365 7372
imp 7373 89
imp 7374 89
imp 7359 7375
imp 7376 89
imp 7377 89
imp 7343 7378
imp 7379 89
imp 7380 89
imp 248 7381
imp 7382 89
imp 7383 89
imp 232 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
+ 908 4895
= 288 7399
= 290 3153
imp 7401 89
imp 7400 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 3742 7274
imp 7414 89
imp 7415 89
imp 7249 7416
imp 7417 89
imp 7418 89
imp 248 7419
imp 7420 89
imp 7421 89
imp 232 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
+ 1209 3024
= 290 7437
+ 17 3027
= 262 7439
imp 7440 89
imp 7438 7441
imp 7442 89
imp 7443 89
imp 7436 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
spec 7411 5 1760
spec 7447 1 1760
= 288 225
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 223 7456
imp 7457 89
= 889 264
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 261 7463
imp 7464 89
= 889 2645
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 2644 7470
imp 7471 89
imp 7472 2669
imp 7473 89
imp 287 7474
imp 7465 7475
imp 2818 7476
all 7477
all 7478
all 7479
= 951 2863
imp 7481 89
all 7482
imp 7483 89
+ 2868 278
= 288 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7484 7490
imp 7491 89
= 703 2878
imp 7493 89
all 7494
imp 7495 89
+ 2883 127
= 17 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
imp 7504 89
imp 7492 7505
imp 7506 89
imp 7507 89
imp 7480 7508
imp 7509 89
imp 7510 89
imp 248 7511
imp 7512 89
imp 7513 89
imp 7458 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
spec 7182 278 1760
* 51 262
s 7527
= 217 7528
imp 7529 89
all 7530
imp 7531 89
* 1 7528
+ 7533 51
= 290 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7532 7539
imp 7540 89
* 249 884
s 7542
= 169 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 17
= 891 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
* 295 884
s 7557
= 2476 7558
imp 7559 89
all 7560
imp 7561 89
* 1 7558
+ 7563 2474
= 891 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7562 7569
imp 7570 89
imp 7571 2156
imp 7572 89
imp 287 7573
imp 7556 7574
imp 2634 7575
all 7576
all 7577
all 7578
* 1768 262
s 7580
= 703 7581
imp 7582 89
all 7583
imp 7584 89
* 1 7581
+ 7586 127
= 290 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7585 7592
imp 7593 89
imp 7594 3669
imp 7595 89
imp 7596 89
imp 7579 7597
imp 7598 89
imp 7599 89
imp 248 7600
imp 7601 89
imp 7602 89
imp 7541 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
spec 7523 127 1760
s 2384
= 217 7613
imp 7614 89
all 7615
imp 7616 89
* 1 7613
+ 7618 51
= 262 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7617 7624
imp 7625 89
= 278 241
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 239 7631
imp 7632 89
* 249 288
s 7634
= 169 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 17
= 884 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
= 290 280
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 277 7653
imp 7654 89
* 295 288
s 7656
= 2063 7657
imp 7658 89
all 7659
imp 7660 89
* 1 7657
+ 7662 2061
= 884 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7661 7668
imp 7669 89
= 290 2084
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 2083 7675
imp 7676 89
imp 7677 89
imp 7670 7678
imp 7679 89
imp 7655 7680
imp 7648 7681
imp 2472 7682
all 7683
all 7684
all 7685
* 991 255
s 7687
= 250 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 112
= 262 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
= 169 2513
imp 7702 89
all 7703
imp 7704 89
+ 2518 17
= 278 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7705 7711
imp 7712 89
imp 7713 89
imp 7701 7714
imp 7715 89
imp 7716 89
imp 7686 7717
imp 7718 89
imp 7719 89
imp 7633 7720
imp 7721 89
imp 7722 89
imp 7626 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
spec 7609 112 1760
s 2382
= 217 7730
imp 7731 89
all 7732
imp 7733 89
* 1 7730
+ 7735 51
= 255 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
imp 7734 7741
imp 7742 89
= 233 219
imp 7744 89
all 7745
imp 7746 89
+ 224 0
= 127 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7747 7753
imp 7754 89
* 249 290
s 7756
= 169 7757
imp 7758 89
all 7759
imp 7760 89
* 1 7757
+ 7762 17
= 288 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7761 7768
imp 7769 89
= 7 257
imp 7771 89
all 7772
imp 7773 89
+ 263 5
= 262 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7774 7780
imp 7781 89
* 295 290
s 7783
= 1412 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 1410
= 288 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
= 1428 297
imp 7798 89
all 7799
imp 7800 89
+ 302 1426
= 262 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7801 7807
imp 7808 89
imp 7809 89
imp 7797 7810
imp 7811 89
imp 7782 7812
imp 7770 7813
imp 1405 7814
all 7815
all 7816
all 7817
* 1450 278
s 7819
= 169 7820
imp 7821 89
all 7822
imp 7823 89
* 1 7820
+ 7825 17
= 255 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7824 7831
imp 7832 89
imp 7833 7324
imp 7834 89
imp 7835 89
imp 7818 7836
imp 7837 89
imp 7838 89
imp 7755 7839
imp 7840 89
imp 7841 89
imp 7743 7842
imp 7843 89
spec 7726 17 1760
mp 7743 1760 1760
mp 7755 1760 1760
= 703 2751
imp 7848 89
all 7849
imp 7850 89
* 702 288
s 7852
= 250 7853
imp 7854 89
all 7855
imp 7856 89
* 1 7853
+ 7858 112
= 884 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
imp 7857 7864
imp 7865 89
* 702 262
s 7867
= 7 7868
imp 7869 89
all 7870
imp 7871 89
* 1 7868
+ 7873 5
= 290 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7872 7879
imp 7880 89
* 112 2058
+ 7882 2060
s 7883
+ 7884 1
* 1172 288
s 7886
= 7885 7887
imp 7888 89
all 7889
imp 7890 89
* 1 7887
+ 7892 7883
= 884 7893
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 7891 7898
imp 7899 89
+ 112 2076
s 7901
+ 7902 1
* 1172 262
s 7904
= 7903 7905
imp 7906 89
all 7907
imp 7908 89
* 1 7905
+ 7910 7901
= 290 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7909 7916
imp 7917 89
imp 7918 89
imp 7900 7919
imp 7920 89
imp 7881 7921
imp 7866 7922
imp 7851 7923
= 951 3727
imp 7925 89
all 7926
imp 7927 89
* 704 884
s 7929
= 169 7930
imp 7931 89
all 7932
imp 7933 89
* 1 7930
+ 7935 17
= 891 7936
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
imp 7934 7941
imp 7942 89
* 704 290
s 7944
= 7 7945
imp 7946 89
all 7947
imp 7948 89
* 1 7945
+ 7950 5
= 288 7951
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 7949 7956
imp 7957 89
* 6781 884
s 7959
= 2476 7960
imp 7961 89
all 7962
imp 7963 89
* 1 7960
+ 7965 2474
= 891 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 7964 7971
imp 7972 89
* 6781 290
s 7974
= 2143 7975
imp 7976 89
all 7977
imp 7978 89
* 1 7975
+ 7980 2141
= 288 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7979 7986
imp 7987 89
imp 7988 89
imp 7973 7989
imp 7990 89
imp 7958 7991
imp 7943 7992
imp 7928 7993
all 7994
= 250 7344
imp 7996 89
all 7997
imp 7998 89
* 249 891
s 8000
= 169 8001
imp 8002 89
all 8003
imp 8004 89
* 1 8001
+ 8006 17
= 889 8007
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8005 8012
imp 8013 89
= 7 7635
imp 8015 89
all 8016
imp 8017 89
+ 7640 5
= 884 8019
imp 8020 89
all 8021
imp 8022 89
imp 8023 89
imp 8018 8024
imp 8025 89
* 295 891
s 8027
= 2640 8028
imp 8029 89
all 8030
imp 8031 89
* 1 8028
+ 8033 2638
= 889 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8032 8039
imp 8040 89
= 2656 7657
imp 8042 89
all 8043
imp 8044 89
+ 7662 2654
= 884 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8045 8051
imp 8052 89
imp 8053 89
imp 8041 8054
imp 8055 89
imp 8026 8056
imp 8014 8057
imp 7999 8058
all 8059
all 8060
spec 8061 17 1760
spec 7995 5 8062
spec 7924 1 8063
+ 889 1
= 8065 2567
imp 8066 89
all 8067
imp 8068 89
= 703 1408
imp 8070 89
all 8071
imp 8072 89
+ 1408 1
= 8074 5
imp 8075 89
all 8076
imp 8077 89
imp 8078 6755
imp 8073 8079
= 951 17
imp 8081 89
all 8082
imp 8083 89
= 951 5
imp 8085 89
all 8086
imp 8087 89
imp 108 8088
imp 8084 8089
all 8090
spec 125 168 1760
spec 8091 891 8092
spec 8080 1768 8093
mp 1405 8094 1760
spec 102 891 1760
mp 8069 8095 8096
mp 2571 8064 8097
mp 7770 8098 1760
mp 7782 8099 1760
intro 8100
intro 8101
intro 8102
gen 8103
gen 8104
gen 8105
mp 7818 1760 8106
mp 7833 1760 1760
mp 7323 8108 1760
intro 8109
mp 7835 8107 8110
intro 8111
mp 7838 7847 8112
intro 8113
mp 7841 7846 8114
intro 8115
mp 7844 7845 8116
intro 8117
mp 7728 7729 8118
intro 8119
mp 7611 7612 8120
intro 8121
mp 7525 7526 8122
intro 8123
mp 7184 1760 8124
* 2576 278
s 8126
= 1213 8127
imp 8128 89
all 8129
imp 8130 89
* 1 8127
+ 8132 1211
= 255 8133
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 8131 8138
imp 8139 89
= 2018 8127
imp 8141 89
all 8142
imp 8143 89
+ 8132 290
= 255 8145
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
imp 8144 8150
imp 8151 89
* 2760 255
s 8153
= 3595 8154
imp 8155 89
all 8156
imp 8157 89
* 1 8154
+ 8159 288
= 262 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8158 8165
imp 8166 89
= 7 8154
imp 8168 89
all 8169
imp 8170 89
+ 8159 5
= 262 8172
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 8171 8177
imp 8178 89
= 290 1
imp 8179 8180
imp 8167 8181
s 1768
* 8183 262
s 8184
= 169 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 17
= 290 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
= 7 8185
imp 8199 89
all 8200
imp 8201 89
+ 8190 5
= 290 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8202 8208
imp 8209 89
imp 8210 104
imp 8198 8211
all 8212
= 7 7757
imp 8214 89
all 8215
imp 8216 89
+ 7762 5
= 288 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8217 8223
imp 8224 89
imp 8225 104
imp 7770 8226
all 8227
all 8228
= 884 605
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 604 8234
imp 8235 89
= 884 280
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 277 8241
imp 8242 89
imp 8243 104
imp 8236 8244
all 8245
all 8246
all 8247
spec 759 278 1760
spec 8248 127 8249
spec 8229 1627 8250
spec 8213 262 8251
spec 8182 2918 8252
mp 8152 8253 1760
= 1229 2578
imp 8255 89
all 8256
imp 8257 89
+ 2583 1227
= 127 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 89
imp 8140 8267
= 3595 1450
imp 8269 89
all 8270
imp 8271 89
+ 991 1
= 8273 991
imp 8274 89
all 8275
imp 8276 89
* 991 127
s 8278
= 7 8279
imp 8280 89
all 8281
imp 8282 89
* 1 8279
+ 8284 5
= 278 8285
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 8283 8290
imp 8291 89
* 112 889
+ 8293 892
s 8294
+ 8295 1
= 8296 8154
imp 8297 89
all 8298
imp 8299 89
+ 8159 8294
= 262 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
+ 112 908
s 8309
+ 8310 1
* 2760 127
s 8312
= 8311 8313
imp 8314 89
all 8315
imp 8316 89
* 1 8313
+ 8318 8309
= 278 8319
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 8317 8324
imp 8325 89
imp 8326 89
imp 8308 8327
imp 8328 89
imp 8292 8329
imp 7701 8330
imp 8277 8331
+ 1768 1
= 8333 1768
imp 8334 89
all 8335
imp 8336 89
= 169 7581
imp 8338 89
all 8339
imp 8340 89
+ 7586 17
= 290 8342
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 8341 8347
imp 8348 89
* 1768 278
s 8350
= 7 8351
imp 8352 89
all 8353
imp 8354 89
* 1 8351
+ 8356 5
= 255 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8355 8362
imp 8363 89
= 1878 8185
imp 8365 89
all 8366
imp 8367 89
+ 8190 1876
= 290 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8368 8374
imp 8375 89
* 8183 278
s 8377
= 1894 8378
imp 8379 89
all 8380
imp 8381 89
* 1 8378
+ 8383 1892
= 255 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8382 8389
imp 8390 89
imp 8391 89
imp 8376 8392
imp 8393 89
imp 8364 8394
imp 8349 8395
imp 8337 8396
all 8397
imp 2571 7814
all 8399
all 8400
spec 8401 290 1760
spec 8398 5 8402
spec 8332 1 8403
spec 92 1627 1760
mp 8272 8404 8405
mp 7833 8406 1760
mp 7323 8407 1760
mp 8140 1760 1760
intro 8409
intro 8410
mp 8268 8408 8411
intro 8412
dne 8413
mp 8140 8254 8414
mp 7185 1760 8415
= 1626 2578
imp 8417 89
all 8418
imp 8419 89
+ 2583 262
= 127 8421
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
imp 8420 8426
imp 8427 89
= 2018 8313
imp 8429 89
all 8430
imp 8431 89
+ 8318 290
= 278 8433
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 8432 8438
imp 8439 89
= 7 8313
imp 8441 89
all 8442
imp 8443 89
+ 8318 5
= 278 8445
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
imp 8444 8450
imp 8451 89
= 262 1
imp 8452 8453
imp 8440 8454
= 169 8378
imp 8456 89
all 8457
imp 8458 89
+ 8383 17
= 255 8460
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 8459 8465
imp 8466 89
= 7 8378
imp 8468 89
all 8469
imp 8470 89
+ 8383 5
= 255 8472
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 8471 8477
imp 8478 89
imp 8479 104
imp 8467 8480
all 8481
imp 7782 104
imp 271 8483
all 8484
all 8485
= 290 605
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 604 8491
imp 8492 89
imp 7655 104
imp 8493 8494
all 8495
all 8496
all 8497
spec 759 112 1760
spec 8498 17 8499
spec 8486 1627 8500
spec 8482 255 8501
spec 8455 2921 8502
mp 8428 8503 1760
mp 8266 1760 1760
intro 8505
intro 8506
mp 8268 8408 8507
intro 8508
dne 8509
mp 8266 8504 8510
mp 7186 8416 8511
intro 8512
mp 7189 8125 8513
intro 8514
mp 7192 7451 8515
intro 8516
mp 7449 7450 8517
intro 8518
mp 7413 1760 8519
intro 8520
gen 8521
mp 7325 7335 8522
intro 8523
dne 8524
mp 7311 1760 8525
intro 8526
gen 8527
mp 7215 7245 8528
intro 8529
dne 8530
intro 8531
mp 1377 1760 1760
intro 8533
intro 8534
mp 1379 1760 8535
intro 8536
dne 8537
mp 1377 8532 8538
intro 8539
mp 1365 1760 1760
intro 8541
intro 8542
mp 1379 1760 8543
intro 8544
dne 8545
mp 1365 8540 8546
intro 8547
mp 1380 1760 1760
intro 8549
intro 8550
mp 1382 1760 8551
intro 8552
dne 8553
mp 1380 8548 8554
intro 8555
mp 999 1760 1760
intro 8557
intro 8558
mp 1382 1760 8559
intro 8560
dne 8561
mp 999 8556 8562
intro 8563
mp 1383 1760 1760
intro 8565
intro 8566
mp 1385 1760 8567
intro 8568
dne 8569
mp 1383 8564 8570
intro 8571
mp 248 1760 1760
intro 8573
intro 8574
mp 1385 1760 8575
intro 8576
dne 8577
mp 248 8572 8578
intro 8579
mp 1386 1760 1760
intro 8581
intro 8582
mp 1388 1760 8583
intro 8584
dne 8585
mp 1386 8580 8586
intro 8587
mp 232 1760 1760
intro 8589
intro 8590
mp 1388 1760 8591
intro 8592
dne 8593
mp 232 8588 8594
intro 8595
mp 1389 8596 1760
mp 7198 1760 8597
intro 8598
gen 8599
mp 1391 1760 8600
intro 8601
dne 8602
mp 7132 1760 8603
intro 8604
gen 8605
mp 1394 1760 8606
intro 8607
dne 8608
mp 7094 1760 8609
intro 8610
gen 8611
mp 1397 1760 8612
intro 8613
dne 8614
mp 7056 1760 8615
intro 8616
gen 8617
mp 1400 1760 8618
intro 8619
dne 8620
intro 8621
gen 8622
gen 8623
gen 8624
gen 8625
gen 8626
mp 1528 7016 8627
intro 8628
= 703 6626
imp 8630 89
all 8631
imp 8632 89
+ 6631 127
= 112 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8633 8639
imp 8640 89
= 7 6626
imp 8642 89
all 8643
imp 8644 89
+ 6631 5
= 112 8646
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
imp 8645 8651
imp 8652 89
= 112 1
imp 8653 8654
imp 8641 8655
= 169 219
imp 8657 89
all 8658
imp 8659 89
+ 224 17
= 127 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8660 8666
imp 8667 89
= 7 219
imp 8669 89
all 8670
imp 8671 89
+ 224 5
= 127 8673
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
imp 8672 8678
imp 8679 89
imp 8680 104
imp 8668 8681
all 8682
= 255 605
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 604 8688
imp 8689 89
= 255 280
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 277 8695
imp 8696 89
imp 8697 104
imp 8690 8698
all 8699
all 8700
all 8701
spec 759 5 1760
spec 8702 1 8703
spec 757 0 8704
spec 8683 17 8705
spec 8656 51 8706
mp 1337 8707 1760
mp 1090 8708 1760
intro 8709
mp 1337 1760 1760
intro 8711
intro 8712
mp 1339 1760 8713
intro 8714
dne 8715
mp 1337 8710 8716
intro 8717
mp 1325 1760 1760
intro 8719
intro 8720
mp 1339 1760 8721
intro 8722
dne 8723
mp 1325 8718 8724
intro 8725
mp 1340 1760 1760
intro 8727
intro 8728
mp 1342 1760 8729
intro 8730
dne 8731
mp 1340 8726 8732
intro 8733
mp 1342 1760 6992
intro 8735
dne 8736
mp 1090 8734 8737
intro 8738
mp 1343 8739 1760
mp 2010 1760 8740
intro 8741
gen 8742
mp 1345 1760 8743
intro 8744
dne 8745
mp 1299 1760 8746
intro 8747
gen 8748
mp 1348 1760 8749
intro 8750
dne 8751
intro 8752
gen 8753
gen 8754
mp 1353 8629 8755
intro 8756
imp 2013 89
= 17 0
imp 8759 89
imp 2054 8760
imp 8761 89
= 127 51
= 112 0
imp 8764 89
imp 8763 8765
imp 8766 89
= 278 51
= 127 0
imp 8769 89
imp 8768 8770
imp 8771 89
* 51 127
s 8773
= 1626 8774
imp 8775 89
all 8776
imp 8777 89
* 1 8774
+ 8779 262
= 278 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8778 8785
imp 8786 89
= 7 8774
imp 8788 89
all 8789
imp 8790 89
+ 8779 5
= 278 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8791 8797
imp 8798 89
= 255 1
imp 8799 8800
imp 8787 8801
= 169 7730
imp 8803 89
all 8804
imp 8805 89
+ 7735 17
= 255 8807
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
imp 8806 8812
imp 8813 89
= 7 7730
imp 8815 89
all 8816
imp 8817 89
+ 7735 5
= 255 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8818 8824
imp 8825 89
imp 8826 104
imp 8814 8827
all 8828
spec 8486 0 8500
spec 8829 278 8830
spec 8802 51 8831
mp 1262 8832 1760
mp 232 8833 1760
mp 8768 1760 8834
= 934 6626
imp 8836 89
all 8837
imp 8838 89
+ 6631 255
= 112 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8839 8845
imp 8846 89
= 278 1
imp 8653 8848
imp 8847 8849
spec 8683 127 8705
spec 8850 0 8851
mp 1274 8852 1760
mp 248 8853 1760
mp 8769 8835 8854
intro 8855
intro 8856
mp 1274 1760 1760
intro 8858
intro 8859
mp 1276 1760 8860
intro 8861
dne 8862
mp 1274 8857 8863
intro 8864
mp 1262 1760 1760
intro 8866
intro 8867
mp 1276 1760 8868
intro 8869
dne 8870
mp 1262 8865 8871
intro 8872
mp 1277 1760 1760
intro 8874
intro 8875
mp 1279 1760 8876
intro 8877
dne 8878
mp 1277 8873 8879
intro 8880
mp 1250 1760 1760
intro 8882
intro 8883
mp 1279 1760 8884
intro 8885
dne 8886
mp 1250 8881 8887
intro 8888
mp 1280 1760 1760
intro 8890
intro 8891
mp 1282 1760 8892
intro 8893
dne 8894
mp 1280 8889 8895
intro 8896
mp 1282 1760 8575
intro 8898
dne 8899
mp 248 8897 8900
intro 8901
mp 1283 1760 1760
intro 8903
intro 8904
mp 1285 1760 8905
intro 8906
dne 8907
mp 1283 8902 8908
intro 8909
mp 1285 1760 8591
intro 8911
dne 8912
mp 232 8910 8913
intro 8914
mp 1286 8915 1760
mp 8772 1760 8916
intro 8917
gen 8918
mp 1288 1760 8919
intro 8920
dne 8921
mp 8767 1760 8922
intro 8923
gen 8924
mp 1291 1760 8925
intro 8926
dne 8927
mp 8762 1760 8928
intro 8929
gen 8930
mp 1294 1760 8931
intro 8932
dne 8933
mp 8758 1760 8934
intro 8935
gen 8936
mp 1297 1760 8937
intro 8938
dne 8939
intro 8940
gen 8941
gen 8942
gen 8943
gen 8944
mp 1306 8757 8945
intro 8946
imp 1552 89
all 8948
imp 8949 89
imp 1206 8950
all 8951
imp 1349 89
all 8953
imp 8954 89
ind 1206
spec 8953 51 1760
spec 1129 1 1760
mp 1129 8957 8958
intro 8959
mp 8955 8956 8960
imp 6669 1572
all 8962
all 8963
* 6781 5
s 8965
= 250 8966
imp 8967 89
all 8968
imp 8969 89
* 1 8966
+ 8971 112
= 17 8972
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
imp 8970 8977
imp 8978 89
imp 8979 89
imp 8964 8980
imp 8981 89
imp 8982 89
imp 1090 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
* 1 17
spec 8992 8995 1760
* 112 255
s 8997
+ 8998 1
= 8999 8966
imp 9000 89
all 9001
imp 9002 89
+ 8971 8997
= 17 9004
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 9003 9009
imp 9010 89
imp 9011 89
imp 8964 9012
imp 9013 89
imp 9014 89
imp 1090 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
all 9021
imp 9022 89
imp 1602 9023
imp 811 1700
all 9025
all 9026
imp 9027 1150
imp 9028 89
imp 9029 89
imp 1090 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 1165 1700
all 9039
all 9040
* 112 262
s 9042
+ 9043 1
= 9044 1174
imp 9045 89
all 9046
imp 9047 89
+ 1179 9042
= 17 9049
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
imp 9048 9054
imp 9055 89
imp 9056 89
imp 9041 9057
imp 9058 89
imp 9059 89
imp 1090 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
all 9066
imp 9067 89
imp 9038 9068
all 9069
spec 1202 17 1760
spec 9070 5 9071
spec 9024 1 9072
mp 1161 9073 1760
mp 1199 8996 9074
intro 9075
mp 8994 1760 9076
intro 9077
gen 9078
mp 1205 1760 9079
intro 9080
dne 9081
intro 9082
gen 9083
mp 8952 8961 9084
gen 9085
mp 1208 8947 9086
intro 9087
s 2345
+ 9089 1
= 9090 8966
imp 9091 89
all 9092
imp 9093 89
+ 8971 2345
= 17 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9094 9100
imp 9101 89
imp 9102 89
imp 8964 9103
imp 9104 89
imp 9105 89
imp 1090 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 89
all 9112
imp 9113 89
* 278 262
s 9115
+ 9116 1
= 9117 1841
imp 9118 89
all 9119
imp 9120 89
+ 1846 9115
= 17 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 9121 9127
imp 9128 89
imp 9129 89
imp 1838 9130
imp 9131 89
imp 9132 89
imp 1090 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 7228 472
imp 1835 9142
all 9143
all 9144
imp 9145 89
imp 9129 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
= 250 1026
imp 9154 89
all 9155
imp 9156 89
+ 1031 112
= 17 9158
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
imp 9157 9163
imp 9164 89
imp 669 472
imp 6707 9166
all 9167
all 9168
imp 9169 89
imp 9165 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
* 17 127
= 288 819
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
imp 817 9184
imp 9185 89
imp 9186 472
imp 811 9187
all 9188
all 9189
imp 9190 89
imp 807 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
all 9199
all 9200
spec 842 5 1760
spec 9201 1 9202
spec 840 249 9203
spec 9178 9179 9204
imp 6707 6473
all 9206
all 9207
* 255 290
s 9209
+ 9210 1
= 9211 1026
imp 9212 89
all 9213
imp 9214 89
+ 1031 9209
= 17 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
imp 9223 89
imp 9208 9224
imp 9225 89
imp 9226 89
imp 1090 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
* 262 288
s 9236
+ 9237 1
= 9238 1794
imp 9239 89
all 9240
imp 9241 89
+ 1799 9236
= 17 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
imp 9250 89
imp 3283 9251
imp 9252 89
imp 9253 89
imp 1090 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
= 112 1083
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 1082 9267
imp 9268 89
= 278 6465
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 6464 9274
imp 9275 89
imp 6532 9276
imp 6707 9277
all 9278
all 9279
= 112 9216
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9215 9285
imp 9286 89
imp 9287 89
imp 9280 9288
imp 9289 89
imp 9290 89
imp 9269 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
spec 9260 5 1760
spec 9294 1 1760
= 233 933
imp 9299 89
all 9300
imp 9301 89
= 233 935
imp 9303 89
all 9304
imp 9305 89
imp 8799 8653
imp 9306 9307
spec 9144 0 1760
spec 9308 51 9309
spec 368 278 1760
mp 9302 9310 9311
mp 232 9312 1760
mp 1090 1760 9313
= 5 262
imp 9315 89
* 1098 278
s 9317
= 1687 9318
imp 9319 89
all 9320
imp 9321 89
* 1 9318
+ 9323 311
= 255 9324
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 9322 9329
imp 9330 89
+ 1098 1
= 9332 1627
imp 9333 89
all 9334
imp 9335 89
+ 295 1
= 9337 1450
imp 9338 89
all 9339
imp 9340 89
= 7 297
imp 9342 89
all 9343
imp 9344 89
+ 302 5
= 262 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
= 7 316
imp 9354 89
all 9355
imp 9356 89
+ 321 5
= 278 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9357 9363
imp 9364 89
imp 9353 9365
imp 9341 9366
imp 826 7228
imp 3265 9368
all 9369
spec 9370 6 1760
spec 9367 2553 9371
= 9337 6
imp 9373 89
all 9374
imp 9375 89
imp 6745 9376
spec 175 6 1760
spec 9377 262 9378
mp 1685 9379 1760
mp 9336 9372 9380
= 250 288
imp 9382 89
all 9383
imp 9384 89
= 6460 297
imp 9386 89
all 9387
imp 9388 89
+ 302 2916
= 262 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9389 9395
imp 9396 89
imp 7782 9397
imp 9385 9398
* 1098 262
s 9400
= 3267 9401
imp 9402 89
all 9403
imp 9404 89
* 1 9401
+ 9406 1226
= 290 9407
imp 9408 89
all 9409
imp 9410 89
imp 9411 89
imp 9405 9412
imp 9413 89
imp 826 9414
imp 6543 9415
all 9416
spec 9417 5 1760
spec 9399 1 9418
mp 1685 9419 1760
all 9370
imp 3311 859
all 9422
all 9423
= 250 1450
imp 9425 89
all 9426
imp 9427 89
imp 287 7782
imp 9428 9429
imp 9424 9430
= 169 2567
imp 9432 89
all 9433
imp 9434 89
* 168 288
s 9436
= 7 9437
imp 9438 89
all 9439
imp 9440 89
* 1 9437
+ 9442 5
= 884 9443
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 9441 9448
imp 9449 89
imp 9450 826
imp 9435 9451
all 9452
all 9453
imp 7228 826
imp 3265 9455
imp 9454 9456
all 9457
* 168 884
s 9459
= 7 9460
imp 9461 89
all 9462
imp 9463 89
* 1 9460
+ 9465 5
= 891 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9464 9471
imp 9472 89
imp 9473 858
imp 654 9474
all 9475
all 9476
imp 669 858
imp 866 9478
imp 9477 9479
all 9480
all 9481
* 168 891
s 9483
= 7 9484
imp 9485 89
all 9486
imp 9487 89
* 1 9484
+ 9489 5
= 889 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9488 9495
imp 9496 89
= 884 662
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 660 9502
imp 9503 89
imp 9497 9504
imp 654 9505
all 9506
all 9507
= 290 772
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 770 9513
imp 9514 89
imp 9515 9450
imp 866 9516
imp 9508 9517
all 9518
all 9519
all 9520
* 168 889
s 9522
= 7 9523
imp 9524 89
all 9525
imp 9526 89
* 1 9523
+ 9528 5
= 1408 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9527 9534
imp 9535 89
imp 9536 669
imp 654 9537
all 9538
all 9539
imp 873 9473
imp 866 9541
imp 9540 9542
all 9543
all 9544
all 9545
all 9546
= 1406 851
imp 9548 89
all 9549
imp 9550 89
imp 9551 89
imp 849 9552
imp 9553 89
imp 9554 669
imp 654 9555
all 9556
all 9557
= 889 662
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
imp 660 9563
imp 9564 89
imp 873 9565
imp 866 9566
imp 9558 9567
all 9568
all 9569
all 9570
all 9571
all 9572
spec 882 278 1760
spec 9573 127 9574
spec 9547 112 9575
spec 9521 17 9576
spec 9482 935 9577
spec 9458 5 9578
spec 9431 1 9579
mp 9421 9580 1760
mp 1835 9581 1760
mp 472 9582 1760
mp 7228 9420 9583
mp 9331 9381 9584
intro 9585
= 25 290
imp 9587 89
all 9588
imp 9589 89
= 17 1
imp 9591 89
imp 9592 6745
imp 121 9593
spec 210 5 1760
spec 9594 262 9595
= 250 6
imp 9597 89
all 9598
imp 9599 89
imp 9600 121
spec 400 5 1760
spec 9601 262 9602
mp 1835 9603 1760
mp 9590 9596 9604
mp 9316 9605 1760
mp 1685 9586 9606
mp 1699 1760 9607
intro 9608
s 3891
+ 9610 1
s 6
* 9612 127
s 9613
= 9611 9614
imp 9615 89
all 9616
imp 9617 89
* 1 9614
+ 9619 3891
= 278 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 9618 9625
imp 9626 89
subst 2212 5 262 1760 2220
* 2576 127
s 9629
= 6460 9630
imp 9631 89
all 9632
imp 9633 89
* 1 9630
+ 9635 2916
= 278 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9634 9641
imp 9642 89
= 7 1629
imp 9644 89
all 9645
imp 9646 89
+ 1634 5
= 127 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9647 9653
imp 9654 89
* 1450 127
s 9656
= 2018 9657
imp 9658 89
all 9659
imp 9660 89
* 1 9657
+ 9662 290
= 278 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9661 9668
imp 9669 89
= 7 9657
imp 9671 89
all 9672
imp 9673 89
+ 9662 5
= 278 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9674 9680
imp 9681 89
imp 9682 8453
imp 9670 9683
* 991 278
s 9685
= 169 9686
imp 9687 89
all 9688
imp 9689 89
* 1 9686
+ 9691 17
= 255 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9690 9697
imp 9698 89
= 7 9686
imp 9700 89
all 9701
imp 9702 89
+ 9691 5
= 255 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9703 9709
imp 9710 89
imp 9711 104
imp 9699 9712
all 9713
spec 8486 262 8500
spec 9714 255 9715
spec 9684 1 9716
* 1627 278
s 9718
= 1626 9719
imp 9720 89
all 9721
imp 9722 89
* 1 9719
+ 9724 262
= 255 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9723 9730
imp 9731 89
= 2018 1627
imp 9733 89
all 9734
imp 9735 89
* 1450 255
s 9737
= 7 9738
imp 9739 89
all 9740
imp 9741 89
* 1 9738
+ 9743 5
= 262 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 9742 9749
imp 9750 89
imp 9751 9682
imp 8272 9752
spec 9370 262 1760
spec 9753 255 9754
spec 92 935 1760
mp 9736 9755 9756
mp 9732 9757 1760
mp 1642 9717 9758
= 169 571
imp 9760 89
all 9761
imp 9762 89
* 1 571
+ 9764 17
= 278 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
subst 9772 5 262 1760 1760
mp 9655 9759 9773
subst 9643 255 1 9774 1760
subst 9627 262 5 9628 9775
mp 1699 1760 9776
intro 9777
mp 9316 9609 9778
intro 9779
dne 9780
intro 9781
intro 9782
gen 9783
gen 9784
mp 1838 1760 9785
mp 9129 9786 1760
intro 9787
mp 9132 9314 9788
intro 9789
mp 9135 9298 9790
intro 9791
mp 9296 9297 9792
intro 9793
intro 9794
mp 9145 1760 1760
intro 9796
intro 9797
mp 9147 1760 9798
intro 9799
dne 9800
mp 9145 9795 9801
intro 9802
mp 9129 1760 1760
intro 9804
intro 9805
mp 9147 1760 9806
intro 9807
dne 9808
mp 9129 9803 9809
intro 9810
mp 9148 9811 1760
mp 9262 1760 9812
intro 9813
gen 9814
mp 9150 1760 9815
intro 9816
dne 9817
mp 9235 1760 9818
intro 9819
gen 9820
mp 9153 9205 9821
intro 9822
dne 9823
intro 9824
mp 807 1760 1760
intro 9826
intro 9827
mp 1151 1760 9828
intro 9829
dne 9830
mp 807 9825 9831
intro 9832
mp 1149 1760 1760
intro 9834
intro 9835
mp 1151 1760 9836
intro 9837
dne 9838
mp 1149 9833 9839
intro 9840
mp 1152 1760 1760
intro 9842
intro 9843
mp 1154 1760 9844
intro 9845
dne 9846
mp 1152 9841 9847
intro 9848
mp 1154 1760 6992
intro 9850
dne 9851
mp 1090 9849 9852
intro 9853
mp 1155 9854 1760
mp 9141 1760 9855
intro 9856
gen 9857
mp 1157 1760 9858
intro 9859
dne 9860
mp 9114 1760 9861
intro 9862
gen 9863
mp 1160 1760 9864
intro 9865
dne 9866
intro 9867
gen 9868
gen 9869
gen 9870
mp 1203 9088 9871
intro 9872
= 51 1083
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 1082 9878
imp 9879 89
= 51 465
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 454 9885
imp 9886 89
* 5 127
s 9888
+ 9889 1
= 9890 1100
imp 9891 89
all 9892
imp 9893 89
+ 1105 9888
= 51 9895
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
imp 9894 9900
imp 9901 89
imp 9887 9902
imp 1094 9903
all 9904
all 9905
imp 9880 89
imp 9906 9907
imp 9908 89
imp 9909 89
imp 9880 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
spec 1127 51 1760
* 51 51
s 9917
= 217 9918
imp 9919 89
all 9920
imp 9921 89
* 1 9918
+ 9923 51
= 51 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
imp 9922 9929
imp 9930 89
* 168 51
s 9932
= 7 9933
imp 9934 89
all 9935
imp 9936 89
* 1 9933
+ 9938 5
= 51 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
* 5 112
s 9947
+ 9948 1
* 1098 51
s 9950
= 9949 9951
imp 9952 89
all 9953
imp 9954 89
* 1 9951
+ 9956 9947
= 51 9957
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
imp 9955 9962
imp 9963 89
imp 9946 9964
imp 1094 9965
all 9966
all 9967
imp 9931 89
imp 9968 9969
imp 9970 89
imp 9971 89
imp 9931 9972
imp 9973 89
spec 9913 51 1760
+ 216 0
= 9976 9918
spec 9920 0 1760
= 9976 1
= 1 9918
= 9918 1
= 9918 193
spec 56 51 1760
refl 9918
law 9984
subst 9982 9917 51 9983 9985
subst 9981 216 2378 2426 9986
subst 9980 9918 2378 9987 9985
+ 2378 0
add0 2378
law 9990
+ 1 0
= 9976 9992
refl 9976
law 9994
subst 9993 216 2378 2426 9995
subst 9979 9989 2378 9991 9996
subst 9979 2378 9918 9988 9997
mp 9977 9978 9998
intro 9999
mp 9922 1760 10000
* 0 9918
+ 10002 51
= 51 10003
spec 9926 0 1760
= 1 10003
= 10003 1
= 10003 2311
= 10002 1
* 0 2378
spec 49 2378 1760
= 10002 48
refl 10002
law 10013
subst 10012 9918 2378 9987 10014
subst 10009 10010 0 10011 10015
refl 10003
law 10017
subst 10008 10002 0 10016 10018
subst 10007 2309 51 2310 10019
subst 10006 10003 51 10020 10018
mp 10004 10005 10021
intro 10022
mp 9928 10001 10023
intro 10024
mp 9931 1760 10025
= 169 17
imp 10027 89
all 10028
imp 10029 89
spec 181 5 1760
= 2 17
imp 10032 89
all 10033
imp 10034 89
imp 97 6745
imp 254 10036
spec 6758 0 6759
spec 10037 5 10038
mp 1094 10039 1760
spec 97 5 1760
mp 10035 10040 10041
mp 10030 10031 10042
intro 10043
dne 10044
intro 10045
intro 10046
gen 10047
gen 10048
mp 9968 1760 10049
mp 9931 10050 10025
intro 10051
mp 9971 10026 10052
intro 10053
mp 9974 9975 10054
intro 10055
mp 9915 9916 10056
intro 10057
gen 10058
mp 1130 9873 10059
intro 10060
imp 1401 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 1075 10067
all 10068
imp 1298 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
ind 1075
+ 3891 3937
s 10077
+ 10078 1
= 10079 297
imp 10080 89
all 10081
imp 10082 89
+ 302 10077
= 262 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10083 10089
imp 10090 89
+ 17 2916
s 10092
+ 10093 1
= 10094 316
imp 10095 89
all 10096
imp 10097 89
+ 321 10092
= 278 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10098 10104
imp 10105 89
imp 10106 89
imp 10091 10107
imp 10108 89
imp 287 10109
imp 271 10110
imp 254 10111
all 10112
all 10113
all 10114
imp 232 1275
imp 10116 89
imp 10117 89
imp 10115 10118
imp 10119 89
imp 10120 89
imp 248 10121
imp 10122 89
imp 10123 89
imp 232 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
spec 10073 51 1760
spec 10139 0 1760
+ 3891 291
s 10144
+ 10145 1
= 10146 297
imp 10147 89
all 10148
imp 10149 89
+ 302 10144
= 262 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10150 10156
imp 10157 89
imp 10158 10107
imp 10159 89
imp 287 10160
imp 271 10161
imp 254 10162
all 10163
all 10164
all 10165
imp 10166 342
imp 10167 89
imp 10168 89
imp 248 10169
imp 10170 89
imp 10171 89
imp 232 10172
imp 10173 89
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
all 10184
imp 10185 89
spec 363 5 1760
spec 10186 1 10187
mp 362 10143 10188
intro 10189
mp 10141 10142 10190
intro 10191
mp 10075 10076 10192
imp 1772 1911
all 10194
all 10195
all 10196
= 934 1779
imp 10198 89
all 10199
imp 10200 89
+ 1784 255
= 127 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
imp 10209 3296
imp 10210 89
imp 10211 89
imp 10197 10212
imp 10213 89
imp 10214 89
imp 248 10215
imp 10216 89
imp 10217 89
imp 232 10218
imp 10219 89
imp 10220 89
all 10221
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
imp 2571 1445
all 10239
all 10240
all 10241
= 934 2578
imp 10243 89
all 10244
imp 10245 89
+ 2583 255
= 127 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10246 10252
imp 10253 89
imp 10254 2607
imp 10255 89
imp 10256 89
imp 10242 10257
imp 10258 89
imp 10259 89
imp 248 10260
imp 10261 89
imp 10262 89
imp 232 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
* 262 884
+ 10284 3856
s 10285
+ 10286 1
= 10287 1779
imp 10288 89
all 10289
imp 10290 89
+ 1784 10285
= 127 10292
imp 10293 89
all 10294
imp 10295 89
imp 10296 89
imp 10291 10297
imp 10298 89
imp 10299 3296
imp 10300 89
imp 10301 89
imp 10197 10302
imp 10303 89
imp 10304 89
imp 248 10305
imp 10306 89
imp 10307 89
imp 232 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
+ 9888 386
spec 10281 10326 1760
+ 5 2375
spec 10323 10328 1760
imp 1621 1911
all 10330
all 10331
all 10332
= 951 1644
imp 10334 89
all 10335
imp 10336 89
+ 1649 278
= 17 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
imp 10345 89
imp 1642 10346
imp 10347 89
imp 10348 89
imp 10333 10349
imp 10350 89
imp 10351 89
imp 248 10352
imp 10353 89
imp 10354 89
imp 232 10355
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
imp 10366 89
all 10367
imp 10368 89
* 288 278
+ 10284 10370
s 10371
+ 10372 1
= 10373 1779
imp 10374 89
all 10375
imp 10376 89
+ 1784 10371
= 127 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
+ 262 4194
s 10386
+ 10387 1
= 10388 1794
imp 10389 89
all 10390
imp 10391 89
+ 1799 10386
= 17 10393
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
imp 10392 10398
imp 10399 89
imp 10400 89
imp 10385 10401
imp 10402 89
imp 10403 89
imp 10197 10404
imp 10405 89
imp 10406 89
imp 248 10407
imp 10408 89
imp 10409 89
imp 232 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10369 10424
* 255 891
+ 10426 3449
s 10427
+ 10428 1
= 10429 2578
imp 10430 89
all 10431
imp 10432 89
+ 2583 10427
= 127 10434
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 10433 10439
imp 10440 89
* 278 891
+ 255 10442
s 10443
+ 10444 1
= 10445 2593
imp 10446 89
all 10447
imp 10448 89
+ 2598 10443
= 17 10450
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
imp 10449 10455
imp 10456 89
imp 10457 89
imp 10441 10458
imp 10459 89
imp 10460 89
imp 10242 10461
imp 10462 89
imp 10463 89
imp 248 10464
imp 10465 89
imp 10466 89
imp 232 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 1504 10481
all 10482
imp 888 2096
all 10484
all 10485
all 10486
imp 10487 970
imp 10488 89
imp 10489 89
imp 248 10490
imp 10491 89
imp 10492 89
imp 232 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
all 10505
imp 10506 89
imp 995 2096
all 10508
all 10509
all 10510
* 255 889
* 891 278
+ 10512 10513
s 10514
+ 10515 1
= 10516 1007
imp 10517 89
all 10518
imp 10519 89
+ 1012 10514
= 127 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10520 10526
imp 10527 89
+ 255 3882
s 10529
+ 10530 1
= 10531 1026
imp 10532 89
all 10533
imp 10534 89
+ 1031 10529
= 17 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 10535 10541
imp 10542 89
imp 10543 89
imp 10528 10544
imp 10545 89
imp 10546 89
imp 10511 10547
imp 10548 89
imp 10549 89
imp 248 10550
imp 10551 89
imp 10552 89
imp 232 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10507 10567
all 10568
all 10569
+ 2124 892
s 10571
+ 10572 1
= 10573 297
imp 10574 89
all 10575
imp 10576 89
+ 302 10571
= 262 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10577 10583
imp 10584 89
imp 10585 2156
imp 10586 89
imp 287 10587
imp 271 10588
imp 888 10589
all 10590
all 10591
all 10592
imp 10593 970
imp 10594 89
imp 10595 89
imp 248 10596
imp 10597 89
imp 10598 89
imp 232 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
all 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 995 10589
all 10614
all 10615
all 10616
* 255 1408
+ 10618 1001
s 10619
+ 10620 1
= 10621 1007
imp 10622 89
all 10623
imp 10624 89
+ 1012 10619
= 127 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10625 10631
imp 10632 89
* 278 1408
+ 255 10634
s 10635
+ 10636 1
= 10637 1026
imp 10638 89
all 10639
imp 10640 89
+ 1031 10635
= 17 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10641 10647
imp 10648 89
imp 10649 89
imp 10633 10650
imp 10651 89
imp 10652 89
imp 10617 10653
imp 10654 89
imp 10655 89
imp 248 10656
imp 10657 89
imp 10658 89
imp 232 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
all 10671
imp 10672 89
imp 10613 10673
all 10674
all 10675
all 10676
spec 1068 127 1760
spec 10677 112 10678
spec 10570 17 10679
spec 10483 5 10680
spec 10425 1 10681
mp 990 10682 1760
mp 1063 10329 10683
intro 10684
mp 10325 10327 10685
intro 10686
mp 10283 1760 10687
intro 10688
gen 10689
mp 1071 1760 10690
intro 10691
dne 10692
mp 10238 1760 10693
intro 10694
gen 10695
mp 1074 1760 10696
intro 10697
dne 10698
intro 10699
gen 10700
mp 10069 10193 10701
gen 10702
gen 10703
mp 1078 10061 10704
intro 10705
* 255 884
+ 262 10707
s 10708
+ 10709 1
= 10710 1794
imp 10711 89
all 10712
imp 10713 89
+ 1799 10708
= 17 10715
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 10714 10720
imp 10721 89
imp 10722 89
imp 10299 10723
imp 10724 89
imp 10725 89
imp 10197 10726
imp 10727 89
imp 10728 89
imp 248 10729
imp 10730 89
imp 10731 89
imp 232 10732
imp 10733 89
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
all 10738
imp 10739 89
imp 10740 89
all 10741
imp 10742 89
imp 10743 89
all 10744
imp 10745 89
* 290 891
+ 10747 3866
s 10748
+ 10749 1
= 10750 2578
imp 10751 89
all 10752
imp 10753 89
+ 2583 10748
= 127 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10754 10760
imp 10761 89
* 262 891
+ 290 10763
s 10764
+ 10765 1
= 10766 2593
imp 10767 89
all 10768
imp 10769 89
+ 2598 10764
= 17 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
imp 10770 10776
imp 10777 89
imp 10778 89
imp 10762 10779
imp 10780 89
imp 10781 89
imp 10242 10782
imp 10783 89
imp 10784 89
imp 248 10785
imp 10786 89
imp 10787 89
imp 232 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
imp 2755 2096
all 10803
all 10804
all 10805
* 288 889
* 891 290
+ 10807 10808
s 10809
+ 10810 1
= 10811 2762
imp 10812 89
all 10813
imp 10814 89
+ 2767 10809
= 127 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10815 10821
imp 10822 89
* 290 889
+ 288 10824
s 10825
+ 10826 1
= 10827 2777
imp 10828 89
all 10829
imp 10830 89
+ 2782 10825
= 17 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10831 10837
imp 10838 89
imp 10839 89
imp 10823 10840
imp 10841 89
imp 10842 89
imp 10806 10843
imp 10844 89
imp 10845 89
imp 248 10846
imp 10847 89
imp 10848 89
imp 232 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
= 250 3727
imp 10864 89
all 10865
imp 10866 89
imp 10867 2492
all 10868
all 10869
all 10870
* 884 1408
* 889 288
+ 10872 10873
s 10874
+ 10875 1
* 8183 112
s 10877
= 10876 10878
imp 10879 89
all 10880
imp 10881 89
* 1 10878
+ 10883 10874
= 127 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10882 10889
imp 10890 89
* 288 1408
+ 884 10892
s 10893
+ 10894 1
* 8183 5
s 10896
= 10895 10897
imp 10898 89
all 10899
imp 10900 89
* 1 10897
+ 10902 10893
= 17 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10901 10908
imp 10909 89
imp 10910 89
imp 10891 10911
imp 10912 89
imp 10913 89
imp 10871 10914
imp 10915 89
imp 10916 89
imp 248 10917
imp 10918 89
imp 10919 89
imp 232 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
all 10929
imp 10930 89
imp 10931 89
all 10932
imp 10933 89
= 10750 2593
imp 10935 89
all 10936
imp 10937 89
+ 2598 10748
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10938 10944
imp 10945 89
imp 3311 827
all 10947
all 10948
imp 10949 89
imp 10946 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
all 10956
= 250 2777
imp 10958 89
all 10959
imp 10960 89
+ 2782 112
= 17 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 10961 10967
imp 10968 89
imp 858 472
imp 9435 10970
all 10971
all 10972
imp 10973 89
imp 10969 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
* 278 290
+ 10983 3199
imp 9450 472
imp 811 10985
all 10986
all 10987
imp 10988 89
imp 807 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
all 10997
= 891 819
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 817 11003
imp 11004 89
imp 11005 472
imp 811 11006
all 11007
all 11008
imp 11009 89
imp 807 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
all 11018
all 11019
spec 842 112 1760
spec 11020 17 11021
spec 10998 933 11022
spec 10982 10984 11023
imp 7999 2673
all 11025
all 11026
all 11027
* 891 1406
* 1408 884
+ 11029 11030
s 11031
+ 11032 1
s 2567
* 11034 112
s 11035
= 11033 11036
imp 11037 89
all 11038
imp 11039 89
* 1 11036
+ 11041 11031
= 127 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11040 11047
imp 11048 89
* 884 1406
+ 891 11050
s 11051
+ 11052 1
* 11034 5
s 11054
= 11053 11055
imp 11056 89
all 11057
imp 11058 89
* 1 11055
+ 11060 11051
= 17 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11059 11066
imp 11067 89
imp 11068 89
imp 11049 11069
imp 11070 89
imp 11071 89
imp 11028 11072
imp 11073 89
imp 11074 89
imp 248 11075
imp 11076 89
imp 11077 89
imp 232 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
s 2123
= 250 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 2857
all 11098
all 11099
all 11100
* 889 2058
* 1406 891
+ 11102 11103
s 11104
+ 11105 1
s 2751
* 11107 112
s 11108
= 11106 11109
imp 11110 89
all 11111
imp 11112 89
* 1 11109
+ 11114 11104
= 127 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
* 891 2058
+ 889 11123
s 11124
+ 11125 1
* 11107 5
s 11127
= 11126 11128
imp 11129 89
all 11130
imp 11131 89
* 1 11128
+ 11133 11124
= 17 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11132 11139
imp 11140 89
imp 11141 89
imp 11122 11142
imp 11143 89
imp 11144 89
imp 11101 11145
imp 11146 89
imp 11147 89
imp 248 11148
imp 11149 89
imp 11150 89
imp 232 11151
imp 11152 89
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
= 169 2751
imp 11166 89
all 11167
imp 11168 89
imp 11169 827
all 11170
all 11171
imp 11172 89
imp 10910 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
= 250 11055
imp 11181 89
all 11182
imp 11183 89
+ 11060 112
= 17 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11184 11190
imp 11191 89
= 169 3727
imp 11193 89
all 11194
imp 11195 89
imp 11196 10970
all 11197
all 11198
imp 11199 89
imp 11192 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
all 11206
imp 11207 89
spec 10998 1627 11022
spec 11208 10708 11209
s 2635
= 250 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 2999
all 11216
all 11217
all 11218
* 1408 2123
* 2058 889
+ 11220 11221
s 11222
+ 11223 1
s 3727
* 11225 112
s 11226
= 11224 11227
imp 11228 89
all 11229
imp 11230 89
* 1 11227
+ 11232 11222
= 127 11233
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
imp 11231 11238
imp 11239 89
* 889 2123
+ 1408 11241
s 11242
+ 11243 1
* 11225 5
s 11245
= 11244 11246
imp 11247 89
all 11248
imp 11249 89
* 1 11246
+ 11251 11242
= 17 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11250 11257
imp 11258 89
imp 11259 89
imp 11240 11260
imp 11261 89
imp 11262 89
imp 11219 11263
imp 11264 89
imp 11265 89
imp 248 11266
imp 11267 89
imp 11268 89
imp 232 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
s 2819
= 250 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 3722
all 11289
all 11290
all 11291
* 1406 2635
* 2123 1408
+ 11293 11294
s 11295
+ 11296 1
s 7344
* 11298 112
s 11299
= 11297 11300
imp 11301 89
all 11302
imp 11303 89
* 1 11300
+ 11305 11295
= 127 11306
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 11304 11311
imp 11312 89
* 1408 2635
+ 1406 11314
s 11315
+ 11316 1
* 11298 5
s 11318
= 11317 11319
imp 11320 89
all 11321
imp 11322 89
* 1 11319
+ 11324 11315
= 17 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11323 11330
imp 11331 89
imp 11332 89
imp 11313 11333
imp 11334 89
imp 11335 89
imp 11292 11336
imp 11337 89
imp 11338 89
imp 248 11339
imp 11340 89
imp 11341 89
imp 232 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
= 262 225
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 223 11361
imp 11362 89
= 884 264
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 261 11368
imp 11369 89
= 884 2971
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 2970 11375
imp 11376 89
imp 11377 2995
imp 11378 89
imp 287 11379
imp 11370 11380
imp 11215 11381
all 11382
all 11383
all 11384
= 262 11233
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11231 11390
imp 11391 89
imp 11392 11260
imp 11393 89
imp 11394 89
imp 11385 11395
imp 11396 89
imp 11397 89
imp 248 11398
imp 11399 89
imp 11400 89
imp 11363 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
all 11410
imp 11411 89
spec 11354 112 1760
= 2824 7784
imp 11414 89
all 11415
imp 11416 89
+ 7789 2822
= 288 11418
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 11417 11423
imp 11424 89
imp 11425 2853
imp 11426 89
imp 287 11427
imp 7770 11428
imp 11097 11429
all 11430
all 11431
all 11432
* 11107 278
s 11434
= 11106 11435
imp 11436 89
all 11437
imp 11438 89
* 1 11435
+ 11440 11104
= 255 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 11439 11446
imp 11447 89
imp 11448 11142
imp 11449 89
imp 11450 89
imp 11433 11451
imp 11452 89
imp 11453 89
imp 248 11454
imp 11455 89
imp 11456 89
imp 7743 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
all 11463
imp 11464 89
spec 11410 17 1760
= 217 8774
imp 11467 89
all 11468
imp 11469 89
+ 8779 51
= 278 11471
imp 11472 89
all 11473
imp 11474 89
imp 11475 89
imp 11470 11476
imp 11477 89
= 112 241
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 239 11483
imp 11484 89
* 249 262
s 11486
= 169 11487
imp 11488 89
all 11489
imp 11490 89
* 1 11487
+ 11492 17
= 290 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 11491 11498
imp 11499 89
* 295 262
s 11501
= 2640 11502
imp 11503 89
all 11504
imp 11505 89
* 1 11502
+ 11507 2638
= 290 11508
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
imp 11506 11513
imp 11514 89
= 255 2661
imp 11516 89
all 11517
imp 11518 89
imp 11519 89
imp 2660 11520
imp 11521 89
imp 11522 89
imp 11515 11523
imp 11524 89
imp 8697 11525
imp 11500 11526
imp 7999 11527
all 11528
all 11529
all 11530
* 11034 127
s 11532
= 11033 11533
imp 11534 89
all 11535
imp 11536 89
* 1 11533
+ 11538 11031
= 278 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11537 11544
imp 11545 89
= 112 11061
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11059 11551
imp 11552 89
imp 11553 89
imp 11546 11554
imp 11555 89
imp 11556 89
imp 11531 11557
imp 11558 89
imp 11559 89
imp 11485 11560
imp 11561 89
imp 11562 89
imp 11478 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
spec 11463 5 1760
spec 11566 1 1760
= 233 1768
imp 11571 89
all 11572
imp 11573 89
= 233 2567
imp 11575 89
all 11576
imp 11577 89
* 51 290
s 11579
= 7 11580
imp 11581 89
all 11582
imp 11583 89
* 1 11580
+ 11585 5
= 288 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
imp 11584 11591
imp 11592 89
imp 11593 8799
imp 11578 11594
imp 9450 7228
imp 11169 11596
all 11597
spec 11598 0 1760
spec 11595 51 11599
spec 368 884 1760
mp 11574 11600 11601
mp 7541 11602 1760
mp 232 1760 11603
= 233 7730
imp 11605 89
all 11606
imp 11607 89
+ 7735 0
= 255 11609
imp 11610 89
all 11611
imp 11612 89
imp 11613 89
imp 11608 11614
imp 11615 89
= 7 7613
imp 11617 89
all 11618
imp 11619 89
+ 7618 5
= 262 11621
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
imp 11620 11626
imp 11627 89
imp 11628 8653
imp 11578 11629
spec 11171 0 1760
spec 11630 0 11631
mp 11574 11632 11601
mp 11616 11633 1760
mp 248 1760 11634
= 17 1408
imp 11636 89
= 9337 3727
imp 11638 89
all 11639
imp 11640 89
+ 1172 1
= 11642 7344
imp 11643 89
all 11644
imp 11645 89
* 1172 891
s 11647
= 7 11648
imp 11649 89
all 11650
imp 11651 89
* 1 11648
+ 11653 5
= 889 11654
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11652 11659
imp 11660 89
= 7 7905
imp 11662 89
all 11663
imp 11664 89
+ 7910 5
= 290 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11665 11671
imp 11672 89
imp 11661 11673
imp 11646 11674
* 1406 1
+ 2076 11676
= 169 11093
imp 11678 89
all 11679
imp 11680 89
imp 9536 858
imp 11681 11682
all 11683
spec 11684 168 1760
spec 11675 11677 11685
= 11642 6
imp 11687 89
all 11688
imp 11689 89
imp 6755 11690
spec 175 168 1760
spec 11691 1408 11692
mp 2634 11693 1760
mp 11641 11686 11694
= 2143 7784
imp 11696 89
all 11697
imp 11698 89
+ 7789 2141
= 288 11700
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
imp 11707 89
imp 7571 11708
= 703 2058
imp 11710 89
all 11711
imp 11712 89
* 702 891
s 11714
= 250 11715
imp 11716 89
all 11717
imp 11718 89
* 1 11715
+ 11720 112
= 889 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11719 11726
imp 11727 89
= 7 7853
imp 11729 89
all 11730
imp 11731 89
+ 7858 5
= 884 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 11732 11738
imp 11739 89
* 112 2635
+ 11741 2637
s 11742
+ 11743 1
= 11744 11648
imp 11745 89
all 11746
imp 11747 89
+ 11653 11742
= 889 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11748 11754
imp 11755 89
+ 112 2653
s 11757
+ 11758 1
= 11759 7887
imp 11760 89
all 11761
imp 11762 89
+ 7892 11757
= 884 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 11763 11769
imp 11770 89
imp 11771 89
imp 11756 11772
imp 11773 89
imp 11740 11774
imp 11728 11775
imp 11713 11776
= 951 2123
imp 11778 89
all 11779
imp 11780 89
* 704 889
s 11782
= 169 11783
imp 11784 89
all 11785
imp 11786 89
* 1 11783
+ 11788 17
= 1408 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11787 11794
imp 11795 89
= 7 7930
imp 11797 89
all 11798
imp 11799 89
+ 7935 5
= 891 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11800 11806
imp 11807 89
* 6781 889
s 11809
= 2824 11810
imp 11811 89
all 11812
imp 11813 89
* 1 11810
+ 11815 2822
= 1408 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11814 11821
imp 11822 89
= 2840 7960
imp 11824 89
all 11825
imp 11826 89
+ 7965 2838
= 891 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 11827 11833
imp 11834 89
imp 11835 89
imp 11823 11836
imp 11837 89
imp 11808 11838
imp 11796 11839
imp 11781 11840
all 11841
* 249 1408
s 11843
= 169 11844
imp 11845 89
all 11846
imp 11847 89
* 1 11844
+ 11849 17
= 1406 11850
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 11848 11855
imp 11856 89
= 7 8001
imp 11858 89
all 11859
imp 11860 89
+ 8006 5
= 889 11862
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 11861 11867
imp 11868 89
* 295 1408
s 11870
= 2966 11871
imp 11872 89
all 11873
imp 11874 89
* 1 11871
+ 11876 2964
= 1406 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11875 11882
imp 11883 89
= 2982 8028
imp 11885 89
all 11886
imp 11887 89
+ 8033 2980
= 889 11889
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 11888 11894
imp 11895 89
imp 11896 89
imp 11884 11897
imp 11898 89
imp 11869 11899
imp 11857 11900
imp 3702 11901
all 11902
all 11903
spec 11904 17 1760
spec 11842 5 11905
spec 11777 1 11906
mp 2634 11907 1760
all 11684
= 169 11211
imp 11910 89
all 11911
imp 11912 89
* 168 1408
s 11914
= 7 11915
imp 11916 89
all 11917
imp 11918 89
* 1 11915
+ 11920 5
= 1406 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11919 11926
imp 11927 89
imp 11928 9450
imp 11913 11929
all 11930
all 11931
= 703 7344
imp 11933 89
all 11934
imp 11935 89
= 7 11715
imp 11937 89
all 11938
imp 11939 89
+ 11720 5
= 889 11941
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 11940 11946
imp 11947 89
imp 7881 11948
imp 11936 11949
imp 11932 11950
= 169 11284
imp 11952 89
all 11953
imp 11954 89
* 168 1406
s 11956
= 7 11957
imp 11958 89
all 11959
imp 11960 89
* 1 11957
+ 11962 5
= 2058 11963
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 11961 11968
imp 11969 89
imp 11970 9473
imp 11955 11971
all 11972
all 11973
imp 858 9536
imp 11681 11975
imp 11974 11976
all 11977
* 168 2058
s 11979
= 7 11980
imp 11981 89
all 11982
imp 11983 89
* 1 11980
+ 11985 5
= 2123 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11984 11991
imp 11992 89
imp 11993 9497
imp 654 11994
all 11995
all 11996
imp 9450 11928
imp 866 11998
imp 11997 11999
all 12000
all 12001
* 168 2123
s 12003
= 7 12004
imp 12005 89
all 12006
imp 12007 89
* 1 12004
+ 12009 5
= 2635 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12008 12015
imp 12016 89
= 1408 662
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 660 12022
imp 12023 89
imp 12017 12024
imp 654 12025
all 12026
all 12027
= 891 772
imp 12029 89
all 12030
imp 12031 89
imp 12032 89
imp 770 12033
imp 12034 89
imp 12035 11970
imp 866 12036
imp 12028 12037
all 12038
all 12039
all 12040
* 168 2635
s 12042
= 7 12043
imp 12044 89
all 12045
imp 12046 89
* 1 12043
+ 12048 5
= 2819 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12047 12054
imp 12055 89
imp 12056 669
imp 654 12057
all 12058
all 12059
imp 873 11993
imp 866 12061
imp 12060 12062
all 12063
all 12064
all 12065
all 12066
= 2961 851
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 849 12072
imp 12073 89
imp 12074 669
imp 654 12075
all 12076
all 12077
= 2635 662
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 660 12083
imp 12084 89
imp 873 12085
imp 866 12086
imp 12078 12087
all 12088
all 12089
all 12090
all 12091
all 12092
spec 882 884 1760
spec 12093 288 12094
spec 12067 255 12095
spec 12041 278 12096
spec 12002 2751 12097
spec 11978 17 12098
spec 11951 5 12099
mp 11909 12100 1760
mp 10867 12101 1760
mp 271 12102 1760
mp 7556 11908 12103
imp 9473 669
imp 11681 12105
all 12106
all 12107
imp 9497 826
imp 11913 12109
all 12110
all 12111
* 702 278
s 12113
= 7 12114
imp 12115 89
all 12116
imp 12117 89
* 1 12114
+ 12119 5
= 255 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12118 12125
imp 12126 89
imp 12127 11740
imp 11936 12128
imp 12112 12129
imp 11955 11682
all 12131
all 12132
imp 669 9473
imp 11681 12134
imp 12133 12135
all 12136
imp 654 11929
all 12138
all 12139
imp 826 9497
imp 866 12141
imp 12140 12142
all 12143
all 12144
= 891 662
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 660 12150
imp 12151 89
imp 11970 12152
imp 654 12153
all 12154
all 12155
= 288 772
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 770 12161
imp 12162 89
imp 12163 9536
imp 866 12164
imp 12156 12165
all 12166
all 12167
all 12168
imp 11993 669
imp 654 12170
all 12171
all 12172
imp 873 11928
imp 866 12174
imp 12173 12175
all 12176
all 12177
all 12178
all 12179
= 2635 851
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 849 12185
imp 12186 89
imp 12187 669
imp 654 12188
all 12189
all 12190
= 2058 662
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 660 12196
imp 12197 89
imp 873 12198
imp 866 12199
imp 12191 12200
all 12201
all 12202
all 12203
all 12204
all 12205
spec 882 290 1760
spec 12206 262 12207
spec 12180 127 12208
spec 12169 112 12209
spec 12145 2751 12210
spec 12137 17 12211
spec 12130 1 12212
mp 12108 12213 1760
mp 10867 12214 1760
mp 287 12215 1760
mp 8225 12104 12216
mp 7571 1760 1760
intro 12218
intro 12219
mp 11709 12217 12220
intro 12221
dne 12222
mp 7571 11695 12223
mp 2488 1760 12224
= 7 7887
imp 12226 89
all 12227
imp 12228 89
+ 7892 5
= 884 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
* 1172 278
s 12238
= 7 12239
imp 12240 89
all 12241
imp 12242 89
* 1 12239
+ 12244 5
= 255 12245
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
imp 12243 12250
imp 12251 89
imp 12237 12252
imp 11646 12253
* 1 2058
+ 5 12255
spec 12107 168 1760
spec 12254 12256 12257
mp 11641 12258 11694
mp 11707 1760 1760
intro 12260
intro 12261
mp 11709 12217 12262
intro 12263
dne 12264
mp 11707 12259 12265
mp 2155 12225 12266
intro 12267
intro 12268
= 113 1406
imp 12270 89
all 12271
imp 12272 89
imp 8654 89
imp 12274 6755
imp 764 12275
spec 210 17 1760
spec 12276 1408 12277
= 703 6
imp 12279 89
all 12280
imp 12281 89
imp 12282 764
spec 400 17 1760
spec 12283 1408 12284
mp 10867 12285 1760
mp 12273 12278 12286
mp 11637 12287 1760
mp 2634 12269 12288
mp 2490 1760 12289
intro 12290
* 2123 17
+ 11741 12292
s 12293
+ 12294 1
* 9612 262
s 12296
= 12295 12297
imp 12298 89
all 12299
imp 12300 89
* 1 12297
+ 12302 12293
= 290 12303
imp 12304 89
all 12305
imp 12306 89
imp 12307 89
imp 12301 12308
imp 12309 89
+ 112 2636
s 12311
+ 12312 1
* 9612 278
s 12314
= 12313 12315
imp 12316 89
all 12317
imp 12318 89
* 1 12315
+ 12320 12311
= 255 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 12319 12326
imp 12327 89
imp 12328 89
imp 12310 12329
imp 12330 89
subst 2009 17 1408 1760 2200
+ 2653 12292
s 12333
+ 12334 1
* 11298 262
s 12336
= 12335 12337
imp 12338 89
all 12339
imp 12340 89
* 1 12337
+ 12342 12333
= 290 12343
imp 12344 89
all 12345
imp 12346 89
imp 12347 89
imp 12341 12348
imp 12349 89
+ 5 2636
s 12351
+ 12352 1
* 11298 278
s 12354
= 12353 12355
imp 12356 89
all 12357
imp 12358 89
* 1 12355
+ 12360 12351
= 255 12361
imp 12362 89
all 12363
imp 12364 89
imp 12365 89
imp 12359 12366
imp 12367 89
imp 12368 89
imp 12350 12369
imp 12370 89
* 3727 255
s 12372
= 169 12373
imp 12374 89
all 12375
imp 12376 89
* 1 12373
+ 12378 17
= 262 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 89
imp 12377 12384
imp 12385 89
+ 2751 1
= 12387 12373
imp 12388 89
all 12389
imp 12390 89
+ 12378 1408
= 262 12392
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 12391 12397
imp 12398 89
+ 3727 1
* 7344 262
s 12401
= 12400 12402
imp 12403 89
all 12404
imp 12405 89
* 1 12402
+ 12407 1406
= 290 12408
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 12406 12413
imp 12414 89
= 7 12402
imp 12416 89
all 12417
imp 12418 89
+ 12407 5
= 290 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12419 12425
imp 12426 89
= 1408 1
imp 12427 12428
imp 12415 12429
* 11093 290
s 12431
= 169 12432
imp 12433 89
all 12434
imp 12435 89
* 1 12432
+ 12437 17
= 288 12438
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 12436 12443
imp 12444 89
= 7 12432
imp 12446 89
all 12447
imp 12448 89
+ 12437 5
= 288 12450
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 12449 12455
imp 12456 89
imp 12457 104
imp 12445 12458
all 12459
imp 8026 104
imp 7648 12461
all 12462
all 12463
= 891 605
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 604 12469
imp 12470 89
= 891 280
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 277 12476
imp 12477 89
imp 12478 104
imp 12471 12479
all 12480
all 12481
all 12482
spec 759 255 1760
spec 12483 278 12484
spec 12464 1408 12485
spec 12460 889 12486
spec 12430 5 12487
* 3727 884
s 12489
= 12387 12490
imp 12491 89
all 12492
imp 12493 89
* 1 12490
+ 12495 1408
= 891 12496
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
imp 12494 12501
imp 12502 89
= 12400 3727
imp 12504 89
all 12505
imp 12506 89
+ 7344 1
= 12508 7344
imp 12509 89
all 12510
imp 12511 89
* 7344 891
s 12513
= 7 12514
imp 12515 89
all 12516
imp 12517 89
* 1 12514
+ 12519 5
= 889 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 12518 12525
imp 12526 89
imp 12527 12427
imp 12512 12528
spec 11684 1408 1760
spec 12529 889 12530
spec 92 2751 1760
mp 12507 12531 12532
mp 12503 12533 1760
mp 12399 12488 12534
* 6 262
s 12536
= 250 12537
imp 12538 89
all 12539
imp 12540 89
* 1 12537
+ 12542 112
= 290 12543
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
imp 12541 12548
imp 12549 89
subst 12550 17 1408 1760 1760
mp 12386 12535 12551
+ 11293 2637
s 12553
+ 12554 1
= 12555 12337
imp 12556 89
all 12557
imp 12558 89
+ 12342 12553
= 290 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12559 12565
imp 12566 89
+ 1406 2653
s 12568
+ 12569 1
= 12570 12355
imp 12571 89
all 12572
imp 12573 89
+ 12360 12568
= 255 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12574 12580
imp 12581 89
imp 12582 89
imp 12567 12583
imp 12584 89
* 3727 127
s 12586
= 7 12587
imp 12588 89
all 12589
imp 12590 89
* 1 12587
+ 12592 5
= 278 12593
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
imp 12591 12598
imp 12599 89
+ 2567 1
= 12601 12587
imp 12602 89
all 12603
imp 12604 89
+ 12592 889
= 278 12606
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 12605 12611
imp 12612 89
* 7344 278
s 12614
= 12387 12615
imp 12616 89
all 12617
imp 12618 89
* 1 12615
+ 12620 1408
= 255 12621
imp 12622 89
all 12623
imp 12624 89
imp 12625 89
imp 12619 12626
imp 12627 89
= 7 12615
imp 12629 89
all 12630
imp 12631 89
+ 12620 5
= 255 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 12632 12638
imp 12639 89
= 889 1
imp 12640 12641
imp 12628 12642
* 11093 255
s 12644
= 169 12645
imp 12646 89
all 12647
imp 12648 89
* 1 12645
+ 12650 17
= 262 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 12649 12656
imp 12657 89
= 7 12645
imp 12659 89
all 12660
imp 12661 89
+ 12650 5
= 262 12663
imp 12664 89
all 12665
imp 12666 89
imp 12667 89
imp 12662 12668
imp 12669 89
imp 12670 104
imp 12658 12671
all 12672
= 7 11487
imp 12674 89
all 12675
imp 12676 89
+ 11492 5
= 290 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12677 12683
imp 12684 89
imp 12685 104
imp 11500 12686
all 12687
all 12688
= 288 605
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 604 12694
imp 12695 89
= 288 280
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 277 12701
imp 12702 89
imp 12703 104
imp 12696 12704
all 12705
all 12706
all 12707
spec 759 127 1760
spec 12708 112 12709
spec 12689 1408 12710
spec 12673 891 12711
spec 12643 1 12712
* 3727 290
s 12714
= 12601 12715
imp 12716 89
all 12717
imp 12718 89
* 1 12715
+ 12720 889
= 288 12721
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
imp 12719 12726
imp 12727 89
* 7344 288
s 12729
= 7 12730
imp 12731 89
all 12732
imp 12733 89
* 1 12730
+ 12735 5
= 884 12736
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 12734 12741
imp 12742 89
imp 12743 12640
imp 12512 12744
spec 12107 1408 1760
spec 12745 891 12746
mp 12507 12747 12532
mp 12728 12748 1760
mp 12613 12713 12749
* 6 278
s 12751
= 169 12752
imp 12753 89
all 12754
imp 12755 89
* 1 12752
+ 12757 17
= 255 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
subst 12765 17 1408 1760 1760
mp 12600 12750 12766
* 11225 127
s 12768
= 11244 12769
imp 12770 89
all 12771
imp 12772 89
* 1 12769
+ 12774 11242
= 278 12775
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 12773 12780
imp 12781 89
* 11225 255
s 12783
= 11224 12784
imp 12785 89
all 12786
imp 12787 89
* 1 12784
+ 12789 11222
= 262 12790
imp 12791 89
all 12792
imp 12793 89
imp 12794 89
imp 12788 12795
imp 12796 89
mp 12797 1760 1760
mp 12782 12798 1760
intro 12799
subst 12585 891 1 12767 12800
subst 12371 889 5 12552 12801
subst 12331 1408 17 12332 12802
mp 2490 1760 12803
intro 12804
mp 11637 12291 12805
intro 12806
dne 12807
intro 12808
intro 12809
intro 12810
gen 12811
gen 12812
gen 12813
mp 10871 1760 12814
mp 10891 1760 1760
mp 10910 12816 1760
intro 12817
mp 10913 12815 12818
intro 12819
mp 10916 11635 12820
intro 12821
mp 10919 11604 12822
intro 12823
mp 10922 11570 12824
intro 12825
mp 11568 11569 12826
intro 12827
mp 11465 11466 12828
intro 12829
mp 11412 11413 12830
intro 12831
intro 12832
mp 11172 1760 1760
intro 12834
intro 12835
mp 11174 1760 12836
intro 12837
dne 12838
mp 11172 12833 12839
intro 12840
mp 10910 1760 1760
intro 12842
intro 12843
mp 11174 1760 12844
intro 12845
dne 12846
mp 10910 12841 12847
intro 12848
mp 11175 12849 1760
mp 11356 1760 12850
intro 12851
gen 12852
mp 11177 1760 12853
intro 12854
dne 12855
mp 11283 1760 12856
intro 12857
gen 12858
mp 11180 11210 12859
intro 12860
dne 12861
intro 12862
mp 10949 1760 1760
intro 12864
intro 12865
mp 10951 1760 12866
intro 12867
dne 12868
mp 10949 12863 12869
intro 12870
mp 10946 1760 1760
intro 12872
intro 12873
mp 10951 1760 12874
intro 12875
dne 12876
mp 10946 12871 12877
intro 12878
mp 10952 12879 1760
mp 11165 1760 12880
intro 12881
gen 12882
mp 10954 1760 12883
intro 12884
dne 12885
mp 11092 1760 12886
intro 12887
gen 12888
mp 10957 11024 12889
intro 12890
dne 12891
intro 12892
mp 966 1760 1760
intro 12894
intro 12895
mp 968 1760 12896
intro 12897
dne 12898
mp 966 12893 12899
intro 12900
mp 950 1760 1760
intro 12902
intro 12903
mp 968 1760 12904
intro 12905
dne 12906
mp 950 12901 12907
intro 12908
mp 969 1760 1760
intro 12910
intro 12911
mp 971 1760 12912
intro 12913
dne 12914
mp 969 12909 12915
intro 12916
mp 932 1760 1760
intro 12918
intro 12919
mp 971 1760 12920
intro 12921
dne 12922
mp 932 12917 12923
intro 12924
mp 972 1760 1760
intro 12926
intro 12927
mp 974 1760 12928
intro 12929
dne 12930
mp 972 12925 12931
intro 12932
mp 974 1760 8575
intro 12934
dne 12935
mp 248 12933 12936
intro 12937
mp 975 1760 1760
intro 12939
intro 12940
mp 977 1760 12941
intro 12942
dne 12943
mp 975 12938 12944
intro 12945
mp 977 1760 8591
intro 12947
dne 12948
mp 232 12946 12949
intro 12950
mp 978 12951 1760
mp 10934 1760 12952
intro 12953
gen 12954
mp 980 1760 12955
intro 12956
dne 12957
mp 10863 1760 12958
intro 12959
gen 12960
mp 983 1760 12961
intro 12962
dne 12963
mp 10802 1760 12964
intro 12965
gen 12966
mp 986 1760 12967
intro 12968
dne 12969
mp 10746 1760 12970
intro 12971
gen 12972
mp 989 1760 12973
intro 12974
dne 12975
intro 12976
gen 12977
gen 12978
gen 12979
gen 12980
gen 12981
mp 1069 10706 12982
intro 12983
imp 12685 89
all 12985
imp 858 89
all 12987
imp 12988 89
= 884 465
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 454 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
all 12999
spec 482 255 1760
spec 13000 278 13001
spec 12989 5 13002
* 702 290
s 13004
= 7 13005
imp 13006 89
all 13007
imp 13008 89
* 1 13005
+ 13010 5
= 288 13011
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 13009 13016
imp 13017 89
* 702 255
s 13019
= 169 13020
imp 13021 89
all 13022
imp 13023 89
* 1 13020
+ 13025 17
= 262 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13024 13031
imp 13032 89
= 7 13020
imp 13034 89
all 13035
imp 13036 89
+ 13025 5
= 262 13038
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
imp 13037 13043
imp 13044 89
imp 13045 104
imp 13033 13046
* 704 262
s 13048
= 169 13049
imp 13050 89
all 13051
imp 13052 89
* 1 13049
+ 13054 17
= 290 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13053 13060
imp 13061 89
= 7 13049
imp 13063 89
all 13064
imp 13065 89
+ 13054 5
= 290 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13066 13072
imp 13073 89
imp 13074 104
imp 13062 13075
all 13076
spec 8229 17 8250
spec 13077 1 13078
spec 13047 5 13079
= 250 127
imp 13081 89
all 13082
imp 13083 89
= 703 278
imp 13085 89
all 13086
imp 13087 89
imp 13018 13045
imp 13088 13089
imp 811 9451
all 13091
spec 13092 17 1760
spec 13090 1 13093
mp 13084 13094 1760
mp 12685 13095 1760
mp 6686 13080 13096
mp 6880 13097 1760
subst 13018 1 5 13098 1760
mp 11500 1760 13099
intro 13100
gen 13101
mp 12986 13003 13102
intro 13103
dne 13104
intro 13105
intro 13106
intro 13107
gen 13108
gen 13109
gen 13110
gen 13111
gen 13112
gen 13113
gen 13114
mp 883 12984 13115
intro 13116
imp 510 416
imp 377 13118
all 13119
+ 278 17
+ 13121 1
= 13122 5
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 13120 13127
imp 13128 89
imp 13129 89
imp 377 13130
imp 13131 89
imp 13132 89
all 13133
+ 255 112
+ 13135 1
= 13136 5
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 419 13141
imp 13142 89
imp 13143 89
imp 377 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
spec 429 113 1760
spec 13149 5 13150
= 703 1577
imp 13152 89
all 13153
imp 13154 89
+ 1582 127
= 17 13156
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 13155 13161
imp 13162 89
imp 1556 10970
all 13164
all 13165
imp 13166 89
imp 13163 13167
imp 13168 89
imp 13169 89
all 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 826 779
imp 811 13176
all 13177
all 13178
imp 13179 89
all 13180
= 5078 5
imp 13182 89
all 13183
imp 13184 89
= 8 278
imp 13186 89
all 13187
imp 13188 89
imp 13189 416
imp 377 13190
all 13191
= 2389 5
imp 13193 89
all 13194
imp 13195 89
imp 858 779
imp 1556 13197
all 13198
all 13199
imp 13200 89
all 13201
imp 13202 89
imp 13196 13203
imp 13192 13204
imp 377 13205
= 6728 5
imp 13207 89
all 13208
imp 13209 89
imp 9450 779
imp 654 13211
all 13212
all 13213
imp 13214 89
all 13215
imp 13216 89
imp 13210 13217
imp 419 13218
imp 377 13219
all 13220
imp 12152 779
imp 654 13222
all 13223
all 13224
imp 13225 89
all 13226
imp 13227 89
imp 6741 13228
imp 419 13229
imp 377 13230
all 13231
all 13232
spec 792 127 1760
spec 13233 112 13234
spec 13221 17 13235
spec 13206 1 13236
mp 377 13237 1760
mp 13120 13238 1760
= 5078 13121
imp 13240 89
all 13241
imp 13242 89
= 2389 13135
imp 13244 89
all 13245
imp 13246 89
imp 13140 13196
imp 13247 13248
= 6728 17
imp 13250 89
all 13251
imp 13252 89
imp 108 13210
imp 13253 13254
all 13255
spec 125 127 1760
spec 13256 5790 13257
spec 13249 1 13258
= 5790 5790
spec 13241 5 1760
refl 5790
law 13262
mp 13260 13261 13263
intro 13264
mp 13243 13259 13265
mp 13126 13266 1760
mp 13185 13239 13267
= 951 1705
imp 13269 89
all 13270
imp 13271 89
+ 1710 278
= 17 13273
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 13272 13278
imp 13279 89
imp 1685 10985
all 13281
all 13282
imp 13283 89
imp 13280 13284
imp 13285 89
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
all 13290
imp 13291 89
* 704 112
s 13293
= 703 13294
imp 13295 89
all 13296
imp 13297 89
* 1 13294
+ 13299 127
= 5 13300
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
imp 13298 13305
imp 13306 89
= 127 7221
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
imp 7219 13312
imp 13313 89
= 112 7221
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 7219 13319
imp 13320 89
imp 13314 13321
imp 1556 13322
all 13323
all 13324
imp 13325 89
imp 13307 13326
imp 13327 89
imp 13328 89
all 13329
imp 13189 562
imp 377 13331
all 13332
= 8 255
imp 13334 89
all 13335
imp 13336 89
imp 13337 640
imp 377 13338
all 13339
* 933 127
s 13341
= 169 13342
imp 13343 89
all 13344
imp 13345 89
* 1 13342
+ 13347 17
= 5 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 13346 13353
imp 13354 89
= 278 662
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 660 13360
imp 13361 89
imp 13362 676
imp 1685 13363
all 13364
all 13365
imp 13366 89
imp 13355 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 412 13372
imp 13340 13373
imp 636 13374
imp 412 514
imp 377 13376
all 13377
= 5 6873
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 6872 13383
imp 13384 89
= 255 819
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 817 13390
imp 13391 89
= 112 819
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 817 13397
imp 13398 89
imp 13392 13399
imp 654 13400
all 13401
all 13402
imp 13403 89
imp 13385 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 510 13409
imp 13378 13410
imp 506 13411
all 13412
spec 692 1 1760
spec 691 5 13414
spec 13413 112 13415
spec 13375 17 13416
mp 373 13417 1760
mp 13333 13418 1760
= 13136 17
imp 13420 89
all 13421
imp 13422 89
= 113 13135
imp 13424 89
all 13425
imp 13426 89
+ 262 127
= 128 13428
imp 13429 89
all 13430
imp 13431 89
+ 13428 1
= 13433 5
imp 13434 89
all 13435
imp 13436 89
imp 13437 764
imp 13432 13438
= 5078 17
imp 13440 89
all 13441
imp 13442 89
imp 108 13185
imp 13443 13444
all 13445
spec 125 17 1760
spec 13446 13121 13447
spec 13439 5 13448
+ 17 278
= 13450 13121
spec 13425 278 1760
= 113 4584
spec 15 17 1760
spec 13453 278 13454
mp 13451 13452 13455
intro 13456
mp 13427 13449 13457
mp 13423 13458 1760
mp 117 13419 13459
= 934 953
imp 13461 89
all 13462
imp 13463 89
+ 958 255
= 17 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13464 13470
imp 13471 89
imp 9473 472
imp 6458 13473
all 13474
all 13475
imp 13476 89
imp 13472 13477
imp 13478 89
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
spec 13483 1 1760
imp 858 13321
imp 1556 13487
all 13488
all 13489
imp 13490 89
imp 13307 13491
imp 13492 89
spec 13287 17 1760
mp 13307 1760 1760
= 278 7775
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 7774 13500
imp 13501 89
= 127 7775
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 7774 13507
imp 13508 89
imp 13502 13509
imp 6736 13510
= 278 819
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 817 13516
imp 13517 89
imp 13392 13518
imp 6458 13519
all 13520
spec 13521 5 1760
spec 13511 1 13522
mp 1556 13523 1760
imp 8026 13502
imp 6736 13525
imp 9473 13392
imp 6458 13527
all 13528
spec 13529 5 1760
spec 13526 1 13530
mp 1556 13531 1760
mp 858 13532 1760
mp 13314 13524 13533
intro 13534
intro 13535
gen 13536
gen 13537
mp 13490 13495 13538
intro 13539
mp 13493 13494 13540
intro 13541
mp 13289 13486 13542
intro 13543
intro 13544
mp 13325 1760 1760
intro 13546
intro 13547
mp 13327 1760 13548
intro 13549
dne 13550
mp 13325 13545 13551
intro 13552
intro 13495
intro 13554
mp 13327 1760 13555
intro 13556
dne 13557
mp 13307 13553 13558
intro 13559
mp 13328 13560 1760
mp 13485 1760 13561
intro 13562
gen 13563
mp 13330 13460 13564
intro 13565
dne 13566
mp 13292 1760 13567
intro 13568
gen 13569
mp 13181 13268 13570
intro 13571
dne 13572
intro 13573
mp 13126 1760 1760
intro 13575
intro 13576
mp 13128 1760 13577
intro 13578
dne 13579
mp 13126 13574 13580
intro 13581
mp 13120 1760 1760
intro 13583
intro 13584
mp 13128 1760 13585
intro 13586
dne 13587
mp 13120 13582 13588
intro 13589
mp 13129 1760 1760
intro 13591
intro 13592
mp 13131 1760 13593
intro 13594
dne 13595
mp 13129 13590 13596
intro 13597
mp 377 1760 1760
intro 13599
intro 13600
mp 13131 1760 13601
intro 13602
dne 13603
mp 377 13598 13604
intro 13605
mp 13132 13606 1760
mp 13175 1760 13607
intro 13608
gen 13609
mp 13134 13151 13610
intro 13611
dne 13612
gen 13613
gen 13614
gen 13615
gen 13616
mp 843 13117 13617
intro 13618
= 169 127
imp 13620 89
all 13621
imp 13622 89
imp 826 13321
imp 13623 13624
all 13625
all 13626
imp 13627 89
all 13628
imp 13629 89
imp 412 13630
all 13631
= 25 17
imp 13633 89
all 13634
imp 13635 89
spec 13631 5 1760
spec 92 5 1760
mp 13636 13637 13638
intro 13639
= 169 702
imp 13641 89
all 13642
imp 13643 89
imp 13644 13624
all 13645
all 13646
imp 13647 89
all 13648
imp 13649 89
imp 569 13650
imp 13631 13651
all 13652
imp 1094 780
all 13654
all 13655
imp 13656 89
all 13657
imp 13658 89
imp 10035 13659
ind 13631
= 0 465
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 454 13666
imp 13667 89
imp 7228 13668
imp 1094 13669
all 13670
all 13671
spec 13657 0 1760
mp 13672 13673 10049
intro 13674
intro 13675
mp 13660 13661 13676
mp 412 1760 1760
= 169 704
imp 13679 89
all 13680
imp 13681 89
imp 858 676
imp 13682 13683
all 13684
all 13685
imp 13686 89
all 13687
imp 13688 89
imp 7782 89
all 13690
imp 826 89
all 13692
imp 13693 89
= 288 465
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 454 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
all 13704
spec 482 278 1760
spec 13705 127 13706
spec 13694 5 13707
imp 9450 13399
imp 1165 13709
all 13710
all 13711
imp 13712 89
all 13713
imp 13714 89
= 169 12114
imp 13716 89
all 13717
imp 13718 89
+ 12119 17
= 5 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13719 13725
imp 13726 89
imp 13518 13399
imp 811 13728
all 13729
all 13730
imp 13731 89
imp 13727 13732
imp 13733 89
imp 13734 89
all 13735
= 233 278
imp 13737 89
all 13738
imp 13739 89
= 59 255
imp 13741 89
all 13742
imp 13743 89
imp 13189 13744
imp 377 13745
all 13746
* 704 255
s 13748
= 169 13749
imp 13750 89
all 13751
imp 13752 89
* 1 13749
+ 13754 17
= 5 13755
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 13753 13760
imp 13761 89
= 255 851
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 849 13767
imp 13768 89
= 112 851
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 849 13774
imp 13775 89
imp 13769 13776
imp 1556 13777
all 13778
all 13779
imp 13780 89
imp 13762 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13189 13786
imp 13747 13787
imp 13740 13788
= 233 255
imp 13790 89
all 13791
imp 13792 89
= 59 262
imp 13794 89
all 13795
imp 13796 89
imp 412 13797
imp 377 13798
all 13799
= 5 11493
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 11491 13805
imp 13806 89
= 262 9443
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 9441 13812
imp 13813 89
= 112 9443
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 9441 13819
imp 13820 89
imp 13814 13821
imp 654 13822
all 13823
all 13824
imp 13825 89
imp 13807 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
imp 13337 13831
imp 13800 13832
imp 13793 13833
all 13834
= 290 662
imp 13836 89
all 13837
imp 13838 89
imp 13839 89
imp 660 13840
imp 13841 89
imp 13842 676
imp 654 13843
all 13844
all 13845
imp 13846 89
imp 650 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 412 13852
imp 643 13853
imp 636 13854
all 13855
all 13856
spec 692 5 1760
spec 13857 112 13858
spec 13835 17 13859
spec 13789 1 13860
mp 506 13861 1760
= 8 262
imp 13863 89
all 13864
imp 13865 89
imp 13866 13744
imp 377 13867
spec 13868 1 1760
mp 377 13869 1760
= 128 255
imp 13871 89
all 13872
imp 13873 89
= 25 278
imp 13875 89
all 13876
imp 13877 89
imp 13185 108
imp 13878 13879
spec 125 1 1760
spec 124 112 13881
spec 13880 278 13882
mp 510 13883 1760
mp 13874 13884 1760
mp 13337 13870 13885
intro 13886
intro 13887
gen 13888
mp 517 13862 13889
= 6728 127
imp 13891 89
all 13892
imp 13893 89
imp 6741 108
imp 9590 13895
spec 124 255 13881
spec 13896 112 13897
= 8 290
imp 13899 89
all 13900
imp 13901 89
imp 7881 13902
= 8 288
imp 13904 89
all 13905
imp 13906 89
imp 858 13907
all 13908
= 8 884
imp 13910 89
all 13911
imp 13912 89
imp 12996 13913
all 13914
all 13915
spec 697 255 1760
spec 13916 278 13917
spec 13909 17 13918
spec 13903 1 13919
mp 7782 13920 1760
mp 13866 13898 13921
mp 13894 13922 1760
mp 510 13890 13923
imp 9473 13776
imp 6669 13925
all 13926
all 13927
imp 13928 89
all 13929
imp 13930 89
spec 13929 1 1760
= 5 278
imp 13933 89
= 250 262
imp 13935 89
all 13936
imp 13937 89
= 255 8218
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
imp 8217 13943
imp 13944 89
= 127 8218
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 8217 13950
imp 13951 89
imp 13945 13952
imp 13938 13953
= 278 9443
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 9441 13959
imp 13960 89
imp 13814 13961
imp 1685 13962
all 13963
spec 13964 5 1760
spec 13954 1 13965
mp 811 13966 1760
= 7 7543
imp 13968 89
all 13969
imp 13970 89
+ 7548 5
= 891 13972
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 13971 13977
imp 13978 89
imp 13979 13945
imp 13938 13980
imp 9497 13814
imp 1685 13982
all 13983
spec 13984 5 1760
spec 13981 1 13985
mp 811 13986 1760
mp 9450 13987 1760
mp 13518 13967 13988
intro 13989
= 25 255
imp 13991 89
all 13992
imp 13993 89
spec 9594 278 9595
spec 9601 278 9602
mp 1165 13996 1760
mp 13994 13995 13997
mp 13934 13998 1760
mp 811 13990 13999
mp 13399 1760 14000
intro 14001
* 6 290
s 14003
= 169 14004
imp 14005 89
all 14006
imp 14007 89
* 1 14004
+ 14009 17
= 127 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 14008 14015
imp 14016 89
subst 2212 5 278 1760 2220
* 933 288
s 14019
= 7 14020
imp 14021 89
all 14022
imp 14023 89
* 1 14020
+ 14025 5
= 884 14026
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 14024 14031
imp 14032 89
* 935 290
s 14034
= 7 14035
imp 14036 89
all 14037
imp 14038 89
* 1 14035
+ 14040 5
= 127 14041
imp 14042 89
all 14043
imp 14044 89
imp 14045 89
imp 14039 14046
imp 14047 89
= 703 14020
imp 14049 89
all 14050
imp 14051 89
+ 14025 127
= 884 14053
imp 14054 89
all 14055
imp 14056 89
imp 14057 89
imp 14052 14058
imp 14059 89
* 935 884
s 14061
= 951 14062
imp 14063 89
all 14064
imp 14065 89
* 1 14062
+ 14067 278
= 891 14068
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 14066 14073
imp 14074 89
= 7 14062
imp 14076 89
all 14077
imp 14078 89
+ 14067 5
= 891 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14079 14085
imp 14086 89
imp 14087 6836
imp 14075 14088
* 1627 891
s 14090
= 169 14091
imp 14092 89
all 14093
imp 14094 89
* 1 14091
+ 14096 17
= 889 14097
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
imp 14095 14102
imp 14103 89
= 7 14091
imp 14105 89
all 14106
imp 14107 89
+ 14096 5
= 889 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14108 14114
imp 14115 89
imp 14116 104
imp 14104 14117
all 14118
* 249 889
s 14120
= 169 14121
imp 14122 89
all 14123
imp 14124 89
* 1 14121
+ 14126 17
= 1408 14127
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14125 14132
imp 14133 89
= 7 14121
imp 14135 89
all 14136
imp 14137 89
+ 14126 5
= 1408 14139
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14138 14144
imp 14145 89
imp 14146 104
imp 14134 14147
all 14148
all 14149
= 1406 605
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
imp 604 14155
imp 14156 89
= 1406 280
imp 14158 89
all 14159
imp 14160 89
imp 14161 89
imp 277 14162
imp 14163 89
imp 14164 104
imp 14157 14165
all 14166
all 14167
all 14168
spec 759 288 1760
spec 14169 290 14170
spec 14150 278 14171
spec 14119 112 14172
spec 14089 1 14173
mp 14060 14174 1760
mp 14033 14175 1760
subst 14048 112 1 14176 1760
intro 14177
* 6 884
s 14179
= 169 14180
imp 14181 89
all 14182
imp 14183 89
* 1 14180
+ 14185 17
= 891 14186
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 14184 14191
imp 14192 89
subst 3893 278 5 14018 3895
subst 14193 5 278 14194 1760
mp 14033 14178 14195
subst 14017 278 5 14018 14196
mp 13399 1760 14197
intro 14198
mp 13934 14002 14199
intro 14200
dne 14201
intro 14202
intro 14203
gen 14204
gen 14205
mp 13712 13932 14206
intro 14207
intro 14208
mp 13731 1760 1760
intro 14210
intro 14211
mp 13733 1760 14212
intro 14213
dne 14214
mp 13731 14209 14215
intro 14216
mp 13727 1760 1760
intro 14218
intro 14219
mp 13733 1760 14220
intro 14221
dne 14222
mp 13727 14217 14223
intro 14224
mp 13734 14225 1760
mp 13931 1760 14226
intro 14227
gen 14228
mp 13736 13924 14229
intro 14230
dne 14231
mp 13715 1760 14232
intro 14233
gen 14234
mp 13691 13708 14235
intro 14236
dne 14237
mp 13689 1760 14238
intro 14239
gen 14240
mp 13629 13678 14241
intro 14242
dne 14243
intro 14244
= 25 168
imp 14246 89
all 14247
imp 14248 89
imp 186 108
imp 14249 14250
spec 124 193 13881
spec 14251 17 14252
spec 102 1 1760
mp 102 14253 14254
mp 569 14255 1760
mp 412 14245 14256
intro 14257
intro 14258
gen 14259
mp 13653 13677 14260
mp 13632 13640 14261
intro 14262
intro 14263
intro 14264
gen 14265
gen 14266
gen 14267
gen 14268
mp 793 13619 14269
intro 14270
+ 613 5
= 14272 278
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 277 14277
imp 14278 89
+ 613 17
= 14280 278
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 604 14285
imp 14286 89
= 250 12114
imp 14288 89
all 14289
imp 14290 89
* 12114 1
+ 14292 112
= 14293 255
imp 14294 89
all 14295
imp 14296 89
imp 14297 89
imp 14291 14298
imp 14299 89
+ 14292 5
= 14301 255
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
imp 12118 14306
imp 14307 89
imp 14308 9591
imp 14300 14309
* 13749 1
+ 14311 17
= 14312 262
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 13753 14317
imp 14318 89
= 7 13749
imp 14320 89
all 14321
imp 14322 89
+ 14311 5
= 14324 262
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
imp 14323 14329
imp 14330 89
imp 14331 104
imp 14319 14332
all 14333
= 728 290
imp 14335 89
all 14336
imp 14337 89
imp 14338 89
imp 727 14339
imp 14340 89
= 436 290
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 434 14346
imp 14347 89
imp 14348 104
imp 14341 14349
all 14350
all 14351
spec 747 127 1760
spec 14352 449 14353
spec 14334 5 14354
spec 14310 1 14355
imp 12127 14308
* 656 1
+ 14358 5
= 14359 262
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
imp 660 14364
imp 14365 89
imp 669 14366
all 14367
= 290 465
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 454 14373
imp 14374 89
= 456 290
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 454 14380
imp 14381 89
imp 14375 14382
all 14383
all 14384
spec 752 127 1760
spec 14385 112 14386
spec 14368 17 14387
spec 14357 5 14388
mp 612 14389 1760
mp 14287 14356 14390
spec 14357 1 14388
mp 287 14392 1760
mp 14279 14391 14393
intro 14394
intro 14395
gen 14396
gen 14397
gen 14398
gen 14399
gen 14400
mp 760 14271 14401
intro 14402
mp 454 1760 1760
intro 14404
intro 14405
mp 471 1760 14406
intro 14407
dne 14408
mp 454 1760 14409
mp 469 1760 1760
intro 14411
intro 14412
mp 471 1760 14413
intro 14414
dne 14415
spec 14282 1 1760
* 273 5
+ 14418 17
= 14419 1
subst 3909 127 465 1760 3911
= 14419 42
= 613 279
spec 66 450 1760
spec 14423 1 14424
refl 456
law 14426
subst 14422 455 464 14425 14427
subst 14420 465 127 14421 14428
mp 457 14417 14429
intro 14430
mp 14284 1760 14431
intro 14432
gen 14433
mp 468 14416 14434
intro 14435
dne 14436
mp 460 14410 14437
intro 14438
intro 14439
gen 14440
gen 14441
gen 14442
gen 14443
mp 753 14403 14444
intro 14445
imp 714 89
all 14447
= 112 17
+ 709 17
= 710 14450
= 4706 4584
= 127 112
imp 14452 14453
+ 1 278
= 14455 13
= 278 5
imp 14456 14457
all 14458
spec 46 112 1760
spec 14459 17 14460
spec 14454 709 14461
+ 6509 127
= 14463 1
* 704 1
+ 14465 112
+ 6509 112
= 14466 14467
imp 412 9591
imp 121 14469
spec 214 5 1760
spec 14470 1 14471
= 250 704
imp 14473 89
all 14474
imp 14475 89
= 703 933
imp 14477 89
all 14478
imp 14479 89
+ 1576 112
= 14481 255
+ 14465 127
= 14483 255
imp 14484 204
imp 14482 14485
imp 14480 14486
= 951 935
imp 14488 89
all 14489
imp 14490 89
+ 1704 127
= 14492 262
* 933 1
+ 14494 278
= 14495 262
imp 14496 204
imp 14493 14497
imp 14491 14498
all 14499
= 934 1627
imp 14501 89
all 14502
imp 14503 89
+ 952 278
= 14505 290
* 935 1
+ 14507 17
= 14508 290
imp 14509 204
imp 14506 14510
imp 14504 14511
all 14512
all 14513
= 703 1450
imp 14515 89
all 14516
imp 14517 89
+ 1643 112
= 14519 288
* 1627 1
+ 14521 17
= 14522 288
imp 14523 204
imp 14520 14524
imp 14518 14525
all 14526
all 14527
all 14528
= 710 884
= 713 884
imp 14531 204
imp 14530 14532
imp 708 14533
all 14534
all 14535
all 14536
all 14537
spec 722 278 1760
spec 14538 127 14539
spec 14529 17 14540
spec 14514 112 14541
spec 14500 1 14542
spec 14487 5 14543
mp 14476 14544 1760
mp 714 14545 1760
mp 711 14546 1760
mp 108 14472 14547
= 951 933
imp 14549 89
all 14550
imp 14551 89
= 14463 255
= 14466 255
imp 14554 412
imp 14553 14555
imp 14552 14556
= 934 935
imp 14558 89
all 14559
imp 14560 89
+ 1704 278
= 14562 262
+ 14494 127
= 14564 262
imp 14565 204
imp 14563 14566
imp 14561 14567
all 14568
= 1626 1627
imp 14570 89
all 14571
imp 14572 89
+ 952 255
= 14574 290
imp 14575 14510
imp 14573 14576
all 14577
all 14578
spec 14529 112 14540
spec 14579 17 14580
spec 14569 5 14581
spec 14557 1 14582
mp 708 14583 1760
mp 711 14584 1760
mp 714 14585 1760
mp 204 14548 14586
subst 2212 5 1 14587 2220
subst 2232 1 5 14588 2252
refl 14450
law 14590
subst 14468 5 1 14589 14591
= 1 14481
refl 713
law 14594
subst 14593 713 278 1760 14595
subst 8800 713 14450 14592 14596
subst 14464 278 14450 14597 1760
mp 14451 14462 14598
mp 14449 1760 14599
intro 14600
gen 14601
mp 14448 1760 14602
intro 14603
dne 14604
mp 37 1760 14605
intro 14606
gen 14607
mp 731 1760 14608
intro 14609
dne 14610
intro 14611
mp 739 1760 1760
intro 14613
intro 14614
mp 741 1760 14615
intro 14616
dne 14617
mp 739 14612 14618
intro 14619
mp 434 1760 1760
intro 14621
intro 14622
mp 741 1760 14623
intro 14624
dne 14625
mp 434 14620 14626
intro 14627
mp 742 14628 1760
intro 14629
mp 732 1760 1760
intro 14631
intro 14632
mp 734 1760 14633
intro 14634
dne 14635
mp 732 14630 14636
intro 14637
mp 727 1760 1760
intro 14639
intro 14640
mp 734 1760 14641
intro 14642
dne 14643
mp 727 14638 14644
intro 14645
mp 735 14646 1760
intro 14647
intro 14648
gen 14649
gen 14650
gen 14651
gen 14652
mp 748 14446 14653
intro 14654
s 14463
+ 14656 1
= 14657 14463
imp 14658 89
all 14659
imp 14660 89
spec 181 710 1760
+ 14481 1
= 14663 14463
imp 14664 89
all 14665
imp 14666 89
= 14657 14481
imp 14668 89
all 14669
imp 14670 89
+ 6918 278
s 14672
+ 14673 1
* 933 17
+ 14675 127
= 14674 14676
imp 14677 89
all 14678
imp 14679 89
+ 14676 1
= 14681 5
imp 14682 89
all 14683
imp 14684 89
= 14674 5
imp 14686 89
all 14687
imp 14688 89
imp 14685 14689
imp 14680 14690
* 935 127
+ 14692 255
s 14693
+ 14694 1
= 14695 17
imp 14696 89
all 14697
imp 14698 89
= 14695 5
imp 14700 89
all 14701
imp 14702 89
imp 108 14703
imp 14699 14704
all 14705
s 710
spec 125 14707 1760
spec 14706 713 14708
spec 14691 710 14709
+ 6509 704
+ 14711 1
= 14712 14481
imp 14713 89
all 14714
imp 14715 89
= 14657 14711
imp 14717 89
all 14718
imp 14719 89
+ 6918 933
= 14674 14721
imp 14722 89
all 14723
imp 14724 89
+ 14721 1
= 14726 5
imp 14727 89
all 14728
imp 14729 89
imp 14730 14689
imp 14725 14731
+ 709 702
spec 14706 14733 14708
spec 14732 713 14734
+ 6509 702
+ 14736 1
= 14737 14711
imp 14738 89
all 14739
imp 14740 89
= 14657 14736
imp 14742 89
all 14743
imp 14744 89
+ 6918 704
= 14674 14746
imp 14747 89
all 14748
imp 14749 89
+ 14746 1
= 14751 5
imp 14752 89
all 14753
imp 14754 89
imp 14755 14689
imp 14750 14756
+ 709 249
spec 14706 14758 14708
spec 14757 14733 14759
= 14707 14758
= 14656 1
imp 14762 14689
spec 110 14707 1760
spec 14763 14758 14764
= 1 14736
addS 709 112
law 14767
refl 14758
law 14769
subst 14766 14758 14707 14768 14770
mp 14761 14765 14771
mp 14745 14760 14772
+ 6509 1
= 14774 6509
imp 14775 89
all 14776
imp 14777 89
+ 6918 1
= 14779 6918
imp 14780 89
all 14781
imp 14782 89
+ 6918 5
= 14751 14784
imp 14785 89
all 14786
imp 14787 89
imp 8088 14788
imp 14783 14789
+ 14692 1
= 14791 14692
imp 14792 89
all 14793
imp 14794 89
+ 14692 17
+ 14796 1
+ 14692 5
= 14797 14798
imp 14799 89
all 14800
imp 14801 89
imp 108 14802
imp 14795 14803
all 14804
+ 9718 1
= 14806 112
imp 14807 89
all 14808
imp 14809 89
+ 9718 17
+ 14811 1
= 14812 135
imp 14813 89
all 14814
imp 14815 89
imp 108 14816
imp 14810 14817
all 14818
all 14819
spec 144 709 1760
spec 14820 709 14821
spec 14805 249 14822
spec 14790 702 14823
spec 92 709 1760
mp 14778 14824 14825
mp 708 14826 1760
mp 14741 14773 14827
mp 14720 14735 14828
+ 1576 1
= 14830 14481
imp 14831 89
all 14832
imp 14833 89
= 14712 1576
imp 14835 89
all 14836
imp 14837 89
= 14726 14675
imp 14839 89
all 14840
imp 14841 89
+ 14675 1
= 14843 5
imp 14844 89
all 14845
imp 14846 89
imp 14847 14730
imp 14842 14848
+ 14692 935
+ 14850 1
= 14851 17
imp 14852 89
all 14853
imp 14854 89
= 14851 5
imp 14856 89
all 14857
imp 14858 89
imp 108 14859
imp 14855 14860
all 14861
spec 125 14733 1760
spec 14862 712 14863
spec 14849 713 14864
* 704 168
+ 14866 1
= 14867 1576
imp 14868 89
all 14869
imp 14870 89
= 14712 14866
imp 14872 89
all 14873
imp 14874 89
* 933 249
= 14726 14876
imp 14877 89
all 14878
imp 14879 89
+ 14876 1
= 14881 5
imp 14882 89
all 14883
imp 14884 89
imp 14885 14730
imp 14880 14886
* 702 6
spec 14862 14888 14863
spec 14887 712 14889
= 14733 14888
= 14711 1
imp 14892 14730
spec 110 14733 1760
spec 14893 14888 14894
= 1 14866
mulS 702 5
law 14897
refl 14888
law 14899
subst 14896 14888 14733 14898 14900
mp 14891 14895 14901
mp 14875 14890 14902
= 14881 1704
imp 14904 89
all 14905
imp 14906 89
imp 6745 14907
imp 6917 14908
= 1626 935
imp 14910 89
all 14911
imp 14912 89
* 935 17
+ 14914 1
= 14915 952
imp 14916 89
all 14917
imp 14918 89
imp 108 14919
imp 14913 14920
all 14921
= 2018 112
imp 14923 89
all 14924
imp 14925 89
* 1627 17
+ 14927 1
= 14928 148
imp 14929 89
all 14930
imp 14931 89
imp 108 14932
imp 14926 14933
all 14934
all 14935
spec 157 702 1760
spec 14936 702 14937
spec 14922 6 14938
spec 14909 1 14939
mp 6913 14940 6951
mp 186 14941 1760
mp 14871 14903 14942
mp 14838 14865 14943
= 713 713
spec 14832 17 1760
mp 14945 14946 14595
intro 14947
mp 14834 14944 14948
mp 14716 14829 14949
mp 14671 14710 14950
= 713 710
= 14481 1
imp 14953 14685
spec 110 713 1760
spec 14954 710 14955
= 1 14463
refl 710
law 14958
subst 14957 710 278 1760 14959
subst 14953 278 710 14960 1760
mp 14952 14956 14961
mp 14667 14951 14962
mp 14661 14662 14963
intro 14964
imp 204 89
spec 700 1 1760
spec 699 5 14967
mp 14966 14968 1760
mp 186 14965 14969
intro 14970
dne 14971
intro 14972
intro 14973
intro 14974
gen 14975
gen 14976
gen 14977
gen 14978
gen 14979
gen 14980
mp 723 14655 14981
intro 14982
imp 2232 89
spec 210 1 1760
spec 209 5 14985
imp 420 412
spec 206 5 1760
spec 14987 1 14988
mp 200 14989 1760
mp 204 14986 14990
imp 9591 121
spec 110 5 1760
spec 14992 1 14993
subst 2232 1 5 1760 2252
mp 104 14994 14995
mp 108 1760 14996
intro 14997
mp 14984 14991 14998
intro 14999
gen 15000
gen 15001
mp 701 14983 15002
intro 15003
+ 5 464
= 15005 127
spec 13876 464 1760
* 5 273
+ 17 15008
= 15009 1
= 25 42
spec 15 5 1760
spec 15011 464 15012
subst 15010 465 127 14421 15013
mp 15006 15007 15014
intro 15015
mp 13878 1760 15016
intro 15017
gen 15018
mp 468 14416 15019
intro 15020
dne 15021
intro 15022
gen 15023
gen 15024
gen 15025
gen 15026
mp 698 15004 15027
intro 15028
= 7 127
imp 15030 89
all 15031
imp 15032 89
* 12752 1
* 12114 17
s 15035
= 15034 15036
imp 15037 89
all 15038
imp 15039 89
imp 15033 15040
all 15041
imp 15042 89
all 15043
imp 204 514
imp 377 15045
all 15046
* 6 255
s 15048
* 15049 1
* 257 17
s 15051
= 15050 15052
imp 15053 89
all 15054
imp 15055 89
imp 569 15056
all 15057
imp 15058 89
all 15059
imp 15060 89
imp 15047 15061
imp 506 15062
spec 586 17 1760
spec 15063 5 15064
mp 636 15065 1760
mp 643 15066 1760
+ 12119 112
= 5 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 14291 15073
imp 15074 89
imp 826 13399
imp 811 15076
all 15077
all 15078
imp 15079 89
imp 15075 15080
imp 15081 89
imp 15082 89
all 15083
imp 15084 89
s 14418
* 272 278
+ 15087 17
* 15086 15088
+ 278 15089
= 15090 605
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 604 15095
imp 15096 89
* 13749 112
s 15098
* 13748 262
+ 15100 127
* 15099 15101
+ 262 15102
= 15103 662
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
imp 660 15108
imp 15109 89
imp 669 15110
imp 654 15111
all 15112
all 15113
imp 15114 89
imp 15097 15115
imp 15116 89
s 455
* 449 127
+ 15119 5
* 15118 15120
+ 127 15121
spec 15083 15122 1760
= 25 272
imp 15124 89
all 15125
imp 15126 89
imp 121 9600
spec 175 5 1760
spec 15128 449 15129
= 128 272
imp 15131 89
all 15132
imp 15133 89
= 25 127
imp 15135 89
all 15136
imp 15137 89
= 113 278
imp 15139 89
all 15140
imp 15141 89
imp 13185 121
imp 15142 15143
= 128 17
imp 15145 89
all 15146
imp 15147 89
imp 108 764
imp 15148 15149
all 15150
spec 125 5 1760
spec 15151 112 15152
spec 15144 449 15153
mp 15138 15154 1760
+ 8773 1
= 15156 272
imp 15157 89
all 15158
imp 15159 89
= 128 8773
imp 15161 89
all 15162
imp 15163 89
= 5078 2382
imp 15165 89
all 15166
imp 15167 89
+ 2382 1
= 15169 5
imp 15170 89
all 15171
imp 15172 89
imp 15173 13185
imp 15168 15174
= 2389 17
imp 15176 89
all 15177
imp 15178 89
imp 108 13196
imp 15179 15180
all 15181
spec 125 112 1760
spec 15182 218 15183
spec 15175 449 15184
= 112 218
imp 6836 13185
spec 110 112 1760
spec 15187 218 15188
= 1 8773
spec 56 112 1760
refl 218
law 15192
subst 15190 218 112 15191 15193
mp 15186 15189 15194
mp 15164 15185 15195
= 128 127
imp 15197 89
all 15198
imp 15199 89
= 233 249
imp 15201 89
all 15202
imp 15203 89
= 233 702
imp 15205 89
all 15206
imp 15207 89
= 15169 709
imp 15209 89
all 15210
imp 15211 89
imp 13185 15212
imp 15208 15213
= 233 704
imp 15215 89
all 15216
imp 15217 89
+ 4540 1
= 15219 1576
imp 15220 89
all 15221
imp 15222 89
imp 108 15223
imp 15218 15224
all 15225
= 15219 148
imp 15227 89
all 15228
imp 15229 89
imp 108 15230
imp 636 15231
all 15232
all 15233
spec 157 51 1760
spec 15234 168 15235
spec 15226 112 15236
spec 15214 112 15237
spec 368 17 1760
mp 15204 15238 15239
spec 92 112 1760
mp 15200 15240 15241
mp 15160 15196 15242
mp 15134 15155 15243
mp 15127 15130 15244
mp 604 1760 15245
* 1 15120
+ 15247 127
* 15248 450
+ 15249 5
= 15122 15250
spec 15092 15248 1760
s 613
* 15253 15088
+ 278 15254
* 1 15088
+ 15256 278
* 15257 273
+ 15258 17
= 15255 15259
s 14292
* 12113 255
+ 15262 5
* 15261 15263
+ 255 15264
* 1 15263
+ 15266 255
* 15267 12114
+ 15268 5
= 15265 15269
all 15270
s 14311
* 13748 17
+ 15273 5
* 15272 15274
+ 17 15275
* 1 15274
+ 15277 17
* 15278 13749
+ 15279 5
= 15276 15280
all 15281
all 15282
spec 599 449 1760
spec 15283 127 15284
spec 15271 5 15285
spec 15260 1 15286
mp 15251 15252 15287
intro 15288
mp 15094 15246 15289
intro 15290
mp 15097 1760 15291
= 14358 15102
imp 15293 89
all 15294
imp 15295 89
* 11487 1
= 15297 5
imp 15298 89
all 15299
imp 15300 89
+ 290 5
= 15302 11493
imp 15303 89
all 15304
imp 15305 89
imp 15306 89
imp 11491 15307
imp 15308 89
imp 15301 15309
imp 11500 15310
+ 15262 112
* 15036 15312
= 169 13005
imp 15314 89
all 15315
imp 15316 89
+ 13010 17
= 288 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15317 15323
imp 15324 89
* 13005 1
= 15326 5
imp 15327 89
all 15328
imp 15329 89
+ 288 5
= 15331 15318
imp 15332 89
all 15333
imp 15334 89
imp 15335 89
imp 15317 15336
imp 15337 89
imp 15330 15338
imp 15325 15339
all 15340
* 7635 1
= 15342 5
imp 15343 89
all 15344
imp 15345 89
+ 884 5
= 15347 7641
imp 15348 89
all 15349
imp 15350 89
imp 15351 89
imp 7639 15352
imp 15353 89
imp 15346 15354
imp 7648 15355
all 15356
all 15357
+ 891 5
= 15359 605
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 604 15364
imp 15365 89
imp 617 15366
imp 12471 15367
all 15368
all 15369
all 15370
spec 631 255 1760
spec 15371 278 15372
spec 15358 5 15373
spec 15341 1 15374
spec 15311 15313 15375
mp 669 15376 1760
= 14358 15099
imp 15378 89
all 15379
imp 15380 89
* 933 262
s 15382
* 15383 127
s 15384
= 15297 15385
imp 15386 89
all 15387
imp 15388 89
* 15385 5
= 15297 15390
imp 15391 89
all 15392
imp 15393 89
imp 15389 15394
= 15326 17
imp 15396 89
all 15397
imp 15398 89
= 15326 69
imp 15400 89
all 15401
imp 15402 89
imp 15399 15403
all 15404
spec 397 12752 1760
spec 15405 15036 15406
spec 15395 15312 15407
= 7 255
imp 15409 89
all 15410
imp 15411 89
* 12537 1
= 15413 15385
imp 15414 89
all 15415
imp 15416 89
imp 15412 15417
spec 15418 5 1760
mp 654 15419 1760
mp 15381 15408 15420
mp 15296 15377 15421
intro 15422
intro 15423
gen 15424
gen 15425
mp 15114 15292 15426
intro 15427
mp 15117 15123 15428
intro 15429
mp 15085 1760 15430
intro 15431
gen 15432
mp 15044 15067 15433
intro 15434
dne 15435
intro 15436
intro 15437
intro 15438
gen 15439
gen 15440
gen 15441
gen 15442
mp 693 15029 15443
intro 15444
mp 604 1760 1760
intro 15446
intro 15447
mp 611 1760 15448
intro 15449
dne 15450
mp 604 1760 15451
mp 609 1760 1760
intro 15453
intro 15454
mp 611 1760 15455
intro 15456
dne 15457
+ 255 17
= 15459 15068
imp 15460 89
all 15461
imp 15462 89
= 14292 17
imp 15464 89
all 15465
+ 262 112
+ 13754 127
= 15467 15468
imp 15469 89
all 15470
imp 15471 89
* 8 12114
+ 15473 112
= 15459 15474
spec 15470 8 1760
* 18 13749
+ 15477 127
= 4584 15478
* 5 12114
+ 15480 112
subst 3876 255 15481 1760 3878
* 17 13749
+ 15483 127
+ 15484 1
= 15485 15478
* 13749 5
= 1 15487
refl 14292
law 15489
subst 15488 14292 17 1760 15490
subst 2009 17 14292 15491 2200
+ 15484 15487
= 15493 1
* 127 278
* 1 15495
* 5 15495
+ 1095 112
+ 15497 15498
+ 5 15499
+ 6501 15500
+ 15496 15501
+ 1 15502
= 1 15478
= 15478 1
+ 15497 1095
+ 5 15506
+ 6501 15507
+ 15496 15508
+ 1 15509
+ 15510 112
* 278 255
* 5 15512
* 17 15512
* 17 255
+ 15514 15515
+ 17 15516
+ 1307 15517
+ 15513 15518
+ 5 15519
+ 15520 127
= 15521 1
+ 15509 112
+ 1 15523
+ 15519 127
+ 5 15525
= 15526 8
= 15525 1
+ 15508 112
+ 15496 15529
+ 15518 127
+ 15513 15531
+ 15513 1
= 15532 15533
= 15531 1
+ 15507 112
+ 6501 15536
+ 15517 127
+ 1307 15538
+ 1307 1
= 15539 15540
= 15538 1
+ 15506 112
+ 5 15543
+ 15516 127
+ 17 15545
= 15546 25
+ 15516 1
+ 15515 1
+ 15514 15549
= 15548 15550
* 255 262
* 112 15552
+ 15553 5
+ 15554 1
+ 15553 8
= 15555 15556
all 15557
spec 23 15497 1760
spec 15558 1095 15559
spec 15551 112 15560
refl 15544
law 15562
subst 15547 15543 15499 15561 15563
+ 15517 1
+ 17 15548
= 15565 15566
spec 5444 15506 5445
spec 15567 112 15568
subst 15542 15544 15500 15564 15569
refl 15537
law 15571
subst 15541 15536 15500 15570 15572
+ 15518 1
+ 1307 15565
= 15574 15575
* 17 262
+ 15577 5
+ 15578 1
+ 15577 8
= 15579 15580
all 15581
spec 23 6501 1760
spec 15582 15507 15583
spec 15576 112 15584
subst 15535 15537 15501 15573 15585
refl 15530
law 15587
subst 15534 15529 15501 15586 15588
+ 15519 1
+ 15513 15574
= 15590 15591
* 17 15552
+ 15593 5
+ 15594 1
+ 15593 8
= 15595 15596
all 15597
spec 23 15496 1760
spec 15598 15508 15599
spec 15592 112 15600
subst 15528 15530 15502 15589 15601
refl 15524
law 15603
subst 15527 15523 15502 15602 15604
+ 15520 1
+ 5 15590
= 15606 15607
spec 23 1 1760
spec 22 15509 15609
spec 15608 112 15610
subst 15522 15524 15503 15605 15611
= 15478 4706
= 15477 1
+ 15495 278
+ 51 15615
* 13 15616
+ 5 17
+ 15512 255
+ 51 15619
* 15618 15620
= 15621 1
+ 15496 6501
+ 1 15623
+ 15624 15507
+ 15513 1307
+ 5 15626
+ 15627 15517
= 15628 1
+ 15623 15507
+ 1 15630
+ 15626 15517
+ 5 15632
= 15633 8
+ 15626 1
+ 15513 15540
= 15635 15636
spec 15598 6501 15599
spec 15637 15507 15638
refl 15631
law 15640
subst 15634 15630 15509 15639 15641
+ 15627 1
+ 5 15635
= 15643 15644
spec 22 15623 15609
spec 15645 15507 15646
subst 15629 15631 15510 15642 15647
* 1 15616
* 5 15616
+ 15649 15650
* 5 15620
* 17 15620
+ 15652 15653
= 15654 1
+ 15624 15650
+ 15627 15653
= 15657 15643
= 15653 1
* 5 51
* 5 15615
+ 15660 15661
* 17 51
* 17 15619
+ 15663 15664
= 15665 1
+ 5 15661
+ 17 15664
= 15668 25
+ 15512 1
* 17 15670
+ 15514 70
= 15671 15672
* 112 8
+ 148 386
= 15674 15675
all 15676
spec 74 5 1760
spec 15677 15495 15678
spec 15673 278 15679
refl 15667
law 15681
subst 15669 15661 15506 15680 15682
+ 1 15664
= 15665 15684
spec 53 5 1760
refl 15662
law 15687
subst 15685 15660 5 15686 15688
subst 15666 15667 15507 15683 15689
* 17 233
+ 15663 70
= 15691 15692
spec 15677 51 15678
spec 15693 15615 15694
subst 15659 15662 15507 15690 15695
refl 15656
law 15697
subst 15658 15650 15507 15696 15698
+ 1 15653
= 15654 15700
= 15652 1
* 1 15615
+ 52 15703
* 5 15619
+ 15660 15705
= 15706 1
+ 1 15703
+ 5 15705
= 15709 8
* 5 15670
+ 15513 59
= 15711 15712
spec 74 1 1760
spec 73 15495 15714
spec 15713 278 15715
refl 15708
law 15717
subst 15710 15703 15623 15716 15718
+ 1 15705
= 15706 15720
spec 53 1 1760
refl 15704
law 15723
subst 15721 52 1 15722 15724
subst 15707 15708 15624 15719 15725
* 5 233
+ 15660 59
= 15727 15728
spec 73 51 15714
spec 15729 15615 15730
subst 15702 15704 15624 15726 15731
refl 15651
law 15733
subst 15701 15649 15624 15732 15734
subst 15655 15656 15625 15699 15735
* 15618 1
+ 59 70
= 15737 15738
spec 80 1 1760
spec 79 5 15740
spec 15739 15616 15741
subst 15622 15651 15625 15736 15742
subst 15622 15625 15510 15648 15743
* 13 12114
* 15618 13749
= 15746 15737
= 13749 1
+ 15615 51
+ 15619 51
= 15750 1
+ 51 278
+ 15495 15752
+ 15512 233
+ 51 15670
= 15754 15755
+ 15552 8
+ 15552 1
+ 5 15758
= 15757 15759
all 15760
spec 34 15495 1760
spec 15761 51 15762
spec 15756 278 15763
+ 278 51
+ 15495 15765
+ 255 51
+ 15512 15767
= 15768 15670
+ 1 255
= 2389 15770
spec 15 278 1760
spec 15771 51 15772
refl 15766
law 15774
subst 15769 15765 15752 15773 15775
+ 15619 1
+ 15512 2389
= 15777 15778
+ 15552 5
+ 15780 1
= 15781 15757
all 15782
spec 23 15495 1760
spec 15783 278 15784
spec 15779 51 15785
subst 15751 15766 15753 15776 15786
subst 15751 15753 15616 15764 15787
s 15615
= 1 15750
+ 15615 0
s 15791
+ 15619 0
s 15793
= 15794 193
add0 15615
law 15796
refl 15792
law 15798
subst 15795 15791 15615 15797 15799
addS 15615 0
law 15801
subst 15751 15792 15789 15800 15802
refl 15749
law 15804
subst 15790 15749 15789 15803 15805
= 13749 193
= 13748 1
+ 51 127
* 15809 278
* 15752 255
= 15811 1
+ 278 15495
spec 15771 15495 15772
+ 2382 15495
+ 2384 15512
+ 1 15512
= 15816 15817
refl 15815
law 15819
subst 15818 2382 278 2391 15820
* 15752 1
+ 55 1505
= 15822 15823
spec 2408 127 2409
spec 15824 278 15825
subst 15812 15815 15813 15821 15826
subst 15812 15813 15615 15814 15827
= 13748 1508
= 704 1
+ 127 51
= 5078 14455
spec 15 127 1760
spec 15832 51 15833
= 1 15765
= 15765 1
+ 127 0
s 15837
+ 278 0
s 15839
= 15840 193
add0 127
law 15842
refl 15838
law 15844
subst 15841 15837 127 15843 15845
addS 127 0
law 15847
subst 15836 15838 702 15846 15848
refl 15831
law 15850
subst 15835 15831 702 15849 15851
subst 15830 15831 15809 15834 15852
refl 12113
law 15854
subst 15829 702 15809 15853 15855
subst 15808 15810 15615 15828 15856
refl 12114
law 15858
subst 15807 12113 15615 15857 15859
subst 15748 15789 15749 15806 15860
subst 15748 15749 15616 15788 15861
refl 15745
law 15863
subst 15747 12114 15616 15862 15864
= 15477 13754
spec 15011 1 15012
refl 15473
law 15868
subst 15866 8 13 15867 15869
subst 15614 15745 15617 15865 15870
subst 15614 15617 15510 15744 15871
refl 15474
law 15873
subst 15613 15473 15510 15872 15874
subst 15505 15511 15503 15612 15875
subst 15504 15474 15503 15876 15874
+ 15500 15624
+ 15515 127
+ 15514 15879
+ 17 15880
+ 15881 15627
= 15882 1
+ 6501 15499
+ 15496 15884
+ 1 15885
+ 5 15886
+ 1307 15880
+ 15513 15888
+ 5 15889
+ 17 15890
= 15891 1
+ 5 15885
+ 1 15893
+ 17 15889
+ 5 15895
= 15896 8
= 15895 1
+ 5 15884
+ 15496 15899
+ 17 15888
+ 15513 15901
= 15902 15533
+ 17 15540
+ 1307 25
= 15904 15905
spec 5398 6501 5399
spec 15906 15499 15907
refl 15900
law 15909
subst 15903 15899 15501 15908 15910
+ 17 15533
+ 15513 25
= 15912 15913
spec 5398 15496 5399
spec 15914 15884 15915
subst 15898 15900 15502 15911 15916
refl 15894
law 15918
subst 15897 15893 15502 15917 15919
spec 5398 1 5399
spec 32 15885 15921
subst 15892 15894 15503 15920 15922
+ 15499 15624
+ 5 15924
+ 15880 15627
+ 17 15926
= 15927 25
= 15926 1
+ 6501 15498
+ 15496 15930
+ 1 15931
+ 15497 15932
+ 1307 15879
+ 15513 15934
+ 5 15935
+ 15514 15936
= 15937 1
+ 15497 15931
+ 1 15939
+ 15514 15935
+ 5 15941
= 15942 8
= 15941 1
+ 15497 15930
+ 15496 15945
+ 15514 15934
+ 15513 15947
= 15948 15533
+ 15514 15540
+ 15514 1
+ 1307 15951
= 15950 15952
+ 15553 1
+ 5 15954
= 15556 15955
all 15956
spec 34 15497 1760
spec 15957 6501 15958
spec 15953 15498 15959
refl 15946
law 15961
subst 15949 15945 15884 15960 15962
+ 15514 15533
+ 15513 15951
= 15964 15965
spec 15957 15496 15958
spec 15966 15930 15967
subst 15944 15946 15885 15963 15968
refl 15940
law 15970
subst 15943 15939 15885 15969 15971
+ 15514 8
+ 5 15951
= 15973 15974
spec 15957 1 15958
spec 15975 15931 15976
subst 15938 15940 15886 15972 15977
+ 15498 15624
+ 15497 15979
+ 15879 15627
+ 15514 15981
= 15982 15951
= 15981 1
+ 6501 112
+ 15496 15985
+ 1 15986
+ 1095 15987
+ 1307 127
+ 15513 15989
+ 5 15990
+ 15515 15991
= 15992 1
+ 1095 15986
+ 1 15994
+ 15515 15990
+ 5 15996
= 15997 8
= 15996 1
+ 1095 15985
+ 15496 16000
+ 15515 15989
+ 15513 16002
= 16003 15533
+ 15515 15540
+ 1307 15549
= 16005 16006
+ 9042 8
+ 9042 1
+ 5 16009
= 16008 16010
all 16011
spec 34 1095 1760
spec 16012 6501 16013
spec 16007 112 16014
refl 16001
law 16016
subst 16004 16000 15930 16015 16017
+ 15515 15533
+ 15513 15549
= 16019 16020
spec 16012 15496 16013
spec 16021 15985 16022
subst 15999 16001 15931 16018 16023
refl 15995
law 16025
subst 15998 15994 15931 16024 16026
+ 15515 8
+ 5 15549
= 16028 16029
spec 16012 1 16013
spec 16030 15986 16031
subst 15993 15995 15932 16027 16032
+ 112 15624
+ 1095 16034
+ 127 15627
+ 15515 16036
= 16037 15549
= 16036 1
+ 112 15623
+ 1 16040
+ 127 15626
+ 5 16042
= 16043 8
= 16042 1
+ 112 6501
+ 15496 16046
+ 127 1307
+ 15513 16048
= 16049 15533
spec 4707 6501 4708
refl 16047
law 16052
subst 16050 16046 15985 16051 16053
+ 127 15533
+ 15513 128
= 16055 16056
spec 5081 15496 5082
spec 16057 6501 16058
subst 16045 16047 15986 16054 16059
refl 16041
law 16061
subst 16044 16040 15986 16060 16062
spec 4361 15623 5083
subst 16039 16041 15987 16063 16064
refl 16035
law 16066
subst 16038 16034 15987 16065 16067
+ 15879 1
+ 15515 128
= 16069 16070
+ 9042 5
+ 16072 1
= 16073 16008
all 16074
spec 23 1095 1760
spec 16075 112 16076
spec 16071 15624 16077
subst 15984 16035 15988 16068 16078
subst 15984 15988 15932 16033 16079
refl 15980
law 16081
subst 15983 15979 15932 16080 16082
+ 15880 1
+ 15514 16069
= 16084 16085
spec 15558 15498 15559
spec 16086 15624 16087
subst 15929 15980 15933 16083 16088
subst 15929 15933 15886 15978 16089
refl 15925
law 16091
subst 15928 15924 15886 16090 16092
+ 15881 1
+ 17 16084
= 16094 16095
spec 5444 15499 5445
spec 16096 15624 16097
subst 15883 15925 15887 16093 16098
subst 15883 15887 15503 15923 16099
+ 15500 14292
+ 15881 15487
= 16102 16094
= 15487 1
* 15616 1
* 15620 5
= 16106 1
* 15615 1
+ 55 16108
* 15619 5
+ 234 16110
= 16111 1
+ 1 16108
+ 5 16110
= 16114 8
= 16110 1
* 15495 1
+ 16117 1505
* 15512 5
* 255 5
+ 16119 16120
= 16121 1
+ 15496 1505
+ 15513 16120
= 16124 15533
spec 2350 1 2351
refl 16123
law 16127
subst 16125 1505 6501 16126 16128
+ 1 16120
= 16121 16130
= 16119 1
* 127 6501
* 278 1307
= 16134 1
* 2375 278
* 1095 1
* 5 1505
= 16137 16138
spec 85 127 4471
spec 16139 278 16140
* 127 1
* 16142 278
* 2205 255
= 16144 1508
= 1505 6501
spec 66 127 1760
spec 16146 1 16147
refl 16143
law 16149
subst 16145 16142 2375 16148 16150
= 1 16144
* 2205 1
* 278 59
= 16153 16154
* 16120 1
* 255 59
= 16156 16157
all 16158
spec 86 127 1760
spec 16159 1 16160
spec 16155 278 16161
subst 16152 16143 16133 16162 16150
subst 16135 16143 16136 16151 16163
subst 16135 16136 15496 16141 16164
* 127 1505
* 278 16120
= 16167 1505
refl 16166
law 16169
subst 16168 1505 6501 16126 16170
* 15512 1
* 278 2349
= 16172 16173
spec 16159 278 16160
spec 16174 1 16175
subst 16132 16166 16133 16171 16176
subst 16132 16133 15496 16165 16177
refl 16118
law 16179
subst 16131 16117 15496 16178 16180
subst 16122 16123 15623 16129 16181
* 15619 1
+ 16172 2349
= 16183 16184
* 15780 1
* 15552 1
+ 16187 59
= 16186 16188
all 16189
spec 80 15495 1760
spec 16190 278 16191
spec 16185 1 16192
subst 16116 16118 15623 16182 16193
refl 16113
law 16195
subst 16115 16108 15623 16194 16196
+ 1 16110
= 16111 16198
refl 16109
law 16200
subst 16199 55 1 5131 16201
subst 16112 16113 15624 16197 16202
* 15620 1
+ 55 16183
= 16204 16205
spec 2408 15615 2409
spec 16206 1 16207
subst 16107 16109 15624 16203 16208
= 15487 64
subst 16210 12114 15616 15862 15490
subst 16104 16105 15624 16209 16211
refl 16101
law 16213
subst 16103 14292 15624 16212 16214
+ 1 15487
= 15493 16216
= 15484 1
= 15484 4706
= 15483 1
= 15483 70
refl 15480
law 16222
subst 16221 12114 15616 15862 16223
subst 16220 15650 15507 15696 16224
refl 15481
law 16226
subst 16219 15480 15507 16225 16227
subst 16218 15536 15500 15570 16228
+ 15481 14292
refl 16230
law 16231
subst 16217 15481 15500 16229 16232
subst 15494 16101 15878 16215 16233
subst 15494 15878 15503 16100 16234
subst 15494 15503 15474 15877 16235
subst 15486 14292 17 15492 16236
subst 15479 15481 255 15482 16237
mp 15475 15476 16238
intro 16239
mp 15472 1760 16240
intro 16241
gen 16242
mp 15466 1760 16243
intro 16244
dne 16245
mp 15463 1760 16246
intro 16247
gen 16248
mp 608 15458 16249
intro 16250
dne 16251
mp 622 15452 16252
intro 16253
intro 16254
intro 16255
gen 16256
gen 16257
gen 16258
gen 16259
gen 16260
mp 632 15445 16261
intro 16262
* 127 112
+ 16264 17
* 794 16265
+ 112 16266
= 16267 1
* 1 9947
* 17 112
* 1 16270
* 17 2260
* 1 16272
+ 17 16270
+ 5 16274
+ 16273 16275
+ 16271 16276
+ 16269 16277
+ 64 16278
* 5 16265
+ 16280 112
* 16281 702
+ 16282 17
= 1 16283
= 16283 1
+ 16273 16274
+ 16271 16286
+ 16269 16287
+ 64 16288
+ 16289 5
* 5 17
* 5 9179
* 112 127
* 5 16293
* 112 1985
* 5 16295
+ 112 16293
+ 16296 16297
+ 16294 16298
+ 16292 16299
+ 16291 16300
+ 16301 17
= 16302 1
+ 16288 5
+ 64 16304
+ 16300 17
+ 16291 16306
+ 16291 1
= 16307 16308
= 16306 1
+ 16287 5
+ 16269 16311
+ 16299 17
+ 16292 16313
+ 16292 1
= 16314 16315
= 16313 1
+ 16286 5
+ 16271 16318
+ 16298 17
+ 16294 16320
+ 16294 1
= 16321 16322
= 16320 1
+ 16274 5
+ 16273 16325
+ 16297 17
+ 16296 16327
+ 16296 1
= 16328 16329
= 16327 1
+ 5 16270
+ 17 16332
+ 112 25
+ 17 113
= 16334 16335
spec 4362 5 4363
spec 16336 16270 16337
+ 16270 5
+ 17 16339
+ 16293 17
+ 112 16341
= 16342 113
+ 16293 1
+ 1 16293
= 16344 16345
spec 15 16270 1760
spec 16346 5 16347
refl 16340
law 16349
subst 16343 16339 16332 16348 16350
+ 16297 1
+ 112 16344
= 16352 16353
spec 5793 16270 5794
spec 16354 5 16355
subst 16331 16340 16333 16351 16356
subst 16331 16333 16275 16338 16357
refl 16326
law 16359
subst 16330 16325 16275 16358 16360
+ 16298 1
+ 16296 16352
= 16362 16363
* 127 1739
* 17 16365
+ 16366 5
+ 16367 1
+ 16366 8
= 16368 16369
all 16370
spec 23 16273 1760
spec 16371 16274 16372
spec 16364 5 16373
subst 16324 16326 16276 16361 16374
refl 16319
law 16376
subst 16323 16318 16276 16375 16377
+ 16299 1
+ 16294 16362
= 16379 16380
* 17 15495
+ 16382 5
+ 16383 1
+ 16382 8
= 16384 16385
all 16386
spec 23 16271 1760
spec 16387 16286 16388
spec 16381 5 16389
subst 16317 16319 16277 16378 16390
refl 16312
law 16392
subst 16316 16311 16277 16391 16393
+ 16300 1
+ 16292 16379
= 16395 16396
* 17 1169
+ 16398 5
+ 16399 1
+ 16398 8
= 16400 16401
all 16402
spec 23 16269 1760
spec 16403 16287 16404
spec 16397 5 16405
subst 16310 16312 16278 16394 16406
refl 16305
law 16408
subst 16309 16304 16278 16407 16409
+ 16301 1
+ 16291 16395
= 16411 16412
+ 16339 1
+ 16270 8
= 16414 16415
all 16416
spec 23 64 1760
spec 16417 16288 16418
spec 16413 5 16419
subst 16303 16305 16279 16410 16420
= 16283 42
= 16282 1
+ 16271 17
+ 64 16424
+ 51 112
* 16425 16426
+ 16294 112
+ 16291 16428
* 16429 15809
= 16430 1
+ 64 16269
+ 16432 16287
+ 16291 16292
+ 16434 1
+ 16291 16315
= 16435 16436
spec 16417 16269 16418
spec 16437 16287 16438
* 64 16426
* 16424 16426
+ 16440 16441
* 16291 15809
* 16428 15809
+ 16443 16444
= 16445 1
+ 16432 16441
+ 16434 16444
= 16448 16435
= 16444 1
+ 16271 16273
+ 16451 16274
+ 16294 16296
+ 16453 1
+ 16294 16329
= 16454 16455
spec 16387 16273 16388
spec 16456 16274 16457
* 16271 16426
* 17 16426
+ 16459 16460
* 16294 15809
* 112 15809
+ 16462 16463
= 16464 1
+ 16451 16460
+ 16453 16463
= 16467 16454
= 16463 1
+ 15663 16270
* 112 51
+ 16471 16293
= 16472 16345
spec 53 17 1760
refl 16470
law 16475
subst 16473 15663 17 16474 16476
* 112 233
+ 16471 386
= 16478 16479
* 127 8
+ 4412 16142
= 16481 16482
all 16483
spec 74 17 1760
spec 16484 51 16485
spec 16480 112 16486
subst 16469 16470 16274 16477 16487
refl 16466
law 16489
subst 16468 16460 16274 16488 16490
+ 1 16463
= 16464 16492
= 16462 1
* 16271 51
* 16271 112
+ 16495 16496
* 16294 51
* 16294 127
+ 16498 16499
= 16500 1
+ 16271 16496
+ 16294 16499
= 16503 16322
= 16499 1
* 16270 112
* 1 16506
* 16293 127
* 5 16508
= 16509 59
* 16293 1
* 112 16142
= 16511 16512
spec 4416 112 4417
spec 16513 112 16514
refl 16507
law 16516
subst 16510 16506 16272 16515 16517
* 16294 1
* 5 16511
= 16519 16520
spec 85 16270 4471
spec 16521 112 16522
subst 16505 16507 16273 16518 16523
refl 16502
law 16525
subst 16504 16496 16273 16524 16526
+ 1 16499
= 16500 16528
spec 53 16271 1760
refl 16497
law 16531
subst 16529 16495 16271 16530 16532
subst 16501 16502 16451 16527 16533
* 16294 233
+ 16498 16519
= 16535 16536
* 16382 8
* 16382 5
* 16382 1
+ 16539 16540
= 16538 16541
all 16542
spec 74 16271 1760
spec 16543 51 16544
spec 16537 112 16545
subst 16494 16497 16451 16534 16546
refl 16461
law 16548
subst 16493 16459 16451 16547 16549
subst 16465 16466 16452 16491 16550
* 16428 1
+ 16519 386
= 16552 16553
* 16383 1
+ 16540 59
= 16555 16556
all 16557
spec 80 16271 1760
spec 16558 17 16559
spec 16554 16426 16560
subst 16450 16461 16452 16551 16561
subst 16450 16452 16287 16458 16562
refl 16447
law 16564
subst 16449 16441 16287 16563 16565
+ 1 16444
= 16445 16567
= 16443 1
* 64 51
* 64 112
+ 16570 16571
* 16291 51
* 16291 127
+ 16573 16574
= 16575 1
+ 64 16571
+ 16291 16574
= 16578 16308
* 16291 1
* 5 70
= 16580 16581
spec 85 5 4471
spec 16582 112 16583
refl 16577
law 16585
subst 16579 16571 16269 16584 16586
+ 1 16574
= 16575 16588
spec 53 64 1760
refl 16572
law 16591
subst 16589 16570 64 16590 16592
subst 16576 16577 16432 16587 16593
* 16291 233
+ 16573 16580
= 16595 16596
* 16270 8
* 16270 5
* 16270 1
+ 16599 16600
= 16598 16601
all 16602
spec 74 64 1760
spec 16603 51 16604
spec 16597 112 16605
subst 16569 16572 16432 16594 16606
refl 16442
law 16608
subst 16568 16440 16432 16607 16609
subst 16446 16447 16433 16566 16610
* 16429 1
+ 16580 16552
= 16612 16613
* 16339 1
+ 16600 59
= 16615 16616
all 16617
spec 80 64 1760
spec 16618 16424 16619
spec 16614 16426 16620
subst 16431 16442 16433 16611 16621
subst 16431 16433 16289 16439 16622
* 16425 249
* 16429 702
= 16625 16612
= 702 1
+ 112 51
spec 4707 51 4708
= 1 15831
= 15831 1
+ 112 0
s 16632
= 15838 193
add0 112
law 16635
refl 16633
law 16637
subst 16634 16632 112 16636 16638
addS 112 0
law 16640
subst 16631 16633 249 16639 16641
refl 16628
law 16643
subst 16630 16628 249 16642 16644
subst 16627 16628 16426 16629 16645
refl 16624
law 16647
subst 16626 249 16426 16646 16648
* 1 702
= 16282 16650
= 16281 1
+ 64 16271
+ 16653 17
+ 16291 16294
+ 16655 1
+ 16291 16322
= 16656 16657
spec 16417 16271 16418
spec 16658 17 16659
= 16281 4584
= 16280 1
* 1 16332
* 5 25
+ 16291 59
= 16664 16665
spec 73 5 15714
spec 16666 16270 16667
= 16280 59
= 16265 1
= 16265 42
= 16142 2375
spec 66 112 1760
spec 16672 17 16673
refl 589
law 16675
subst 16671 495 16270 16674 16676
subst 16670 16339 16332 16348 16677
refl 592
law 16679
subst 16669 589 16332 16678 16680
subst 16662 16663 16653 16668 16681
refl 593
law 16683
subst 16661 592 16653 16682 16684
subst 16652 16654 16425 16660 16685
refl 594
law 16687
subst 16651 593 16425 16686 16688
subst 16423 16624 16427 16649 16689
subst 16423 16427 16289 16623 16690
refl 595
law 16692
subst 16422 594 16289 16691 16693
subst 16285 16290 16279 16421 16694
subst 16284 595 16279 16695 16693
+ 16273 16332
+ 16271 16697
+ 16269 16698
+ 64 16699
+ 17 16700
+ 17 16293
+ 16296 16702
+ 16294 16703
+ 16292 16704
+ 16291 16705
+ 112 16706
= 16707 1
+ 17 16699
+ 64 16709
+ 112 16705
+ 16291 16711
= 16712 16308
= 16711 1
+ 17 16698
+ 16269 16715
+ 112 16704
+ 16292 16717
= 16718 16315
= 16717 1
+ 17 16697
+ 16271 16721
+ 112 16703
+ 16294 16723
= 16724 16322
= 16723 1
+ 16273 16333
+ 112 16702
+ 16296 16728
= 16729 16329
refl 16727
law 16731
subst 16730 16333 16275 16338 16732
+ 112 16329
+ 16296 113
= 16734 16735
spec 4362 16273 4363
spec 16736 16332 16737
subst 16726 16727 16276 16733 16738
refl 16722
law 16740
subst 16725 16721 16276 16739 16741
+ 112 16322
+ 16294 113
= 16743 16744
spec 4362 16271 4363
spec 16745 16697 16746
subst 16720 16722 16277 16742 16747
refl 16716
law 16749
subst 16719 16715 16277 16748 16750
+ 112 16315
+ 16292 113
= 16752 16753
spec 4362 16269 4363
spec 16754 16698 16755
subst 16714 16716 16278 16751 16756
refl 16710
law 16758
subst 16713 16709 16278 16757 16759
+ 112 16308
+ 16291 113
= 16761 16762
spec 4362 64 4363
spec 16763 16699 16764
subst 16708 16710 16279 16760 16765
= 16267 113
= 16266 1
+ 1 1603
+ 51 16769
* 16770 16332
+ 5 9888
+ 51 16772
* 16773 16702
= 16774 1
+ 16269 16451
+ 64 16776
+ 16332 16777
+ 16292 16453
+ 16291 16779
+ 16702 16780
= 16781 1
+ 16273 16270
+ 16271 16783
+ 16269 16784
+ 64 16785
+ 5 16786
+ 16296 16293
+ 16294 16788
+ 16292 16789
+ 16291 16790
+ 17 16791
= 16792 1
+ 5 16785
+ 64 16794
+ 17 16790
+ 16291 16796
= 16797 16308
= 16796 1
+ 5 16784
+ 16269 16800
+ 17 16789
+ 16292 16802
= 16803 16315
= 16802 1
+ 5 16783
+ 16271 16806
+ 17 16788
+ 16294 16808
= 16809 16322
+ 17 16329
+ 16296 25
= 16811 16812
spec 5398 16273 5399
spec 16813 16270 16814
refl 16807
law 16816
subst 16810 16806 16697 16815 16817
+ 17 16322
+ 16294 25
= 16819 16820
spec 5398 16271 5399
spec 16821 16783 16822
subst 16805 16807 16698 16818 16823
refl 16801
law 16825
subst 16804 16800 16698 16824 16826
+ 17 16315
+ 16292 25
= 16828 16829
spec 5398 16269 5399
spec 16830 16784 16831
subst 16799 16801 16699 16827 16832
refl 16795
law 16834
subst 16798 16794 16699 16833 16835
+ 17 16308
+ 16291 25
= 16837 16838
spec 5398 64 5399
spec 16839 16785 16840
subst 16793 16795 16700 16836 16841
+ 16270 16777
+ 5 16843
+ 16293 16780
+ 17 16845
= 16846 25
= 16845 1
+ 16270 16776
+ 64 16849
+ 16293 16779
+ 16291 16851
= 16852 16308
= 16851 1
+ 16270 16451
+ 16269 16855
+ 16293 16453
+ 16292 16857
= 16858 16315
= 16857 1
+ 16270 16273
+ 16271 16861
+ 16293 16296
+ 16294 16863
= 16864 16322
spec 16346 16273 16347
refl 16862
law 16867
subst 16865 16861 16783 16866 16868
+ 16293 16322
+ 16294 16344
= 16870 16871
+ 15495 8
+ 15495 1
+ 5 16874
= 16873 16875
all 16876
spec 34 16270 1760
spec 16877 16271 16878
spec 16872 16273 16879
subst 16860 16862 16784 16869 16880
refl 16856
law 16882
subst 16859 16855 16784 16881 16883
+ 16293 16315
+ 16292 16344
= 16885 16886
spec 16877 16269 16878
spec 16887 16451 16888
subst 16854 16856 16785 16884 16889
refl 16850
law 16891
subst 16853 16849 16785 16890 16892
+ 16293 16308
+ 16291 16344
= 16894 16895
spec 16877 64 16878
spec 16896 16776 16897
subst 16848 16850 16786 16893 16898
refl 16844
law 16900
subst 16847 16843 16786 16899 16901
+ 16702 1
+ 17 16344
= 16903 16904
spec 5444 16270 5445
spec 16905 16777 16906
subst 16782 16844 16787 16902 16907
subst 16782 16787 16700 16842 16908
* 51 16332
* 16769 16332
+ 16910 16911
* 51 16702
* 16772 16702
+ 16913 16914
= 16915 1
+ 16332 16911
+ 16702 16914
= 16918 16903
= 16914 1
+ 16269 16273
+ 16653 16921
+ 16292 16296
+ 16655 16923
= 16924 1
+ 16271 16921
+ 64 16926
+ 16294 16923
+ 16291 16928
= 16929 16308
+ 16294 16315
+ 16292 16322
= 16931 16932
+ 16382 1
+ 5 16934
= 16385 16935
all 16936
spec 34 16271 1760
spec 16937 16269 16938
spec 16933 16273 16939
refl 16927
law 16941
subst 16930 16926 16776 16940 16942
spec 16658 16921 16659
subst 16925 16927 16777 16943 16944
* 1603 16332
+ 16663 16946
* 5 16702
* 9888 16702
+ 16948 16949
= 16950 1
+ 16653 16946
+ 16655 16949
= 16953 16656
= 16949 1
* 1603 5
* 1603 16270
+ 16956 16957
* 9888 17
* 9888 16293
+ 16959 16960
= 16961 1
+ 16269 16957
+ 16292 16960
= 16964 16315
= 16960 1
* 112 16270
* 1 16967
* 127 16293
* 5 16969
= 16970 59
= 16969 1
* 495 112
* 16264 127
= 16974 2375
refl 16973
law 16976
subst 16975 495 16270 16674 16977
= 1 16974
* 16264 1
* 127 386
= 16980 16981
all 16155
spec 86 112 1760
spec 16983 17 16984
spec 16982 112 16985
subst 16979 16973 16967 16986 16977
subst 16972 16973 16506 16978 16987
subst 16972 16506 16272 16515 16988
refl 16968
law 16990
subst 16971 16967 16272 16989 16991
* 9888 1
* 5 16142
= 16993 16994
spec 85 112 4471
spec 16995 16270 16996
subst 16966 16968 16273 16992 16997
refl 16963
law 16999
subst 16965 16957 16273 16998 17000
+ 1 16960
= 16961 17002
= 16959 1
* 1 148
* 5 146
= 17006 59
spec 16672 5 16673
refl 17005
law 17009
subst 17007 148 9947 17008 17010
spec 16995 5 16996
subst 17004 17005 16269 17011 17012
refl 16958
law 17014
subst 17003 16956 16269 17013 17015
subst 16962 16963 16921 17001 17016
* 9888 25
+ 16959 16993
= 17018 17019
* 17 278
* 17021 8
* 17021 5
* 17021 1
+ 17023 17024
= 17022 17025
all 17026
spec 74 1603 1760
spec 17027 5 17028
spec 17020 16270 17029
subst 16955 16958 16921 17017 17030
refl 16952
law 17032
subst 16954 16946 16921 17031 17033
+ 1 16949
= 16950 17035
refl 16947
law 17037
subst 17036 16663 16653 16668 17038
subst 16951 16952 16922 17034 17039
* 16772 1
+ 59 16993
= 17041 17042
spec 79 1603 15740
spec 17043 16332 17044
subst 16920 16947 16922 17040 17045
subst 16920 16922 16777 16945 17046
refl 16917
law 17048
subst 16919 16911 16777 17047 17049
+ 1 16914
= 16915 17051
= 16913 1
* 51 16270
+ 234 17054
* 51 16293
+ 4540 17056
= 17057 1
+ 5 17054
+ 17 17056
= 17060 25
spec 56 16270 1760
refl 17059
law 17063
subst 17061 17054 16270 17062 17064
+ 1 17056
= 17057 17066
spec 56 5 1760
refl 17055
law 17069
subst 17067 234 5 17068 17070
subst 17058 17059 16332 17065 17071
* 51 25
+ 4540 55
= 17073 17074
spec 4565 5 4566
spec 17075 16270 17076
subst 17053 17055 16332 17072 17077
refl 16912
law 17079
subst 17052 16910 16332 17078 17080
subst 16916 16917 16778 17050 17081
* 16773 1
+ 55 17041
= 17083 17084
spec 2408 16769 2409
spec 17085 16332 17086
subst 16775 16912 16778 17082 17087
subst 16775 16778 16700 16909 17088
* 16770 589
* 16773 16265
= 17091 17083
refl 17090
law 17093
subst 17092 589 16332 16678 17094
* 1 16265
= 16266 17096
= 794 1
+ 16769 51
+ 16772 51
= 17100 1
+ 51 1603
+ 1 17102
+ 5 233
+ 51 8
= 17104 17105
spec 34 1 1760
spec 33 51 17107
spec 17106 1603 17108
+ 1603 51
+ 1 17110
+ 9888 51
+ 5 17112
= 17113 8
+ 9888 1
+ 1 9888
= 17115 17116
spec 15 1603 1760
spec 17117 51 17118
refl 17111
law 17120
subst 17114 17110 17102 17119 17121
+ 16772 1
+ 5 17115
= 17123 17124
spec 22 1603 15609
spec 17125 51 17126
subst 17101 17111 17103 17122 17127
subst 17101 17103 16770 17109 17128
s 16769
= 1 17100
+ 16769 0
s 17132
+ 16772 0
s 17134
= 17135 193
add0 16769
law 17137
refl 17133
law 17139
subst 17136 17132 16769 17138 17140
addS 16769 0
law 17142
subst 17101 17133 17130 17141 17143
refl 17099
law 17145
subst 17131 17099 17130 17144 17146
= 794 193
= 709 1
* 16426 1
* 15809 5
= 17151 1
+ 55 386
+ 234 4412
= 17154 1
+ 1 386
+ 5 4412
= 17157 8
spec 16672 1 16673
refl 17156
law 17160
subst 17158 386 1603 17159 17161
+ 1 4412
= 17154 17163
refl 17153
law 17165
subst 17164 55 1 5131 17166
subst 17155 17156 16769 17162 17167
* 15809 1
+ 55 16142
= 17169 17170
spec 2408 112 2409
spec 17171 1 17172
subst 17152 17153 16769 17168 17173
= 709 64
refl 435
law 17176
subst 17175 249 16426 16646 17177
subst 17149 17150 16769 17174 17178
refl 588
law 17180
subst 17148 435 16769 17179 17181
subst 17098 17130 17099 17147 17182
subst 17098 17099 16770 17129 17183
refl 590
law 17185
subst 17097 588 16770 17184 17186
subst 16768 17090 16771 17095 17187
subst 16768 16771 16700 17089 17188
refl 591
law 17190
subst 16767 590 16700 17189 17191
subst 16268 16701 16279 16766 17192
subst 16268 16279 595 16696 17193
gen 17194
gen 17195
gen 17196
gen 17197
mp 600 16263 17198
intro 17199
imp 569 15040
all 17201
imp 17202 89
all 17203
imp 17204 89
imp 204 17205
all 17206
spec 17206 1 1760
spec 92 1 1760
mp 92 17208 17209
intro 17210
imp 434 15040
all 17212
imp 17213 89
all 17214
imp 17215 89
imp 525 17216
imp 17206 17217
all 17218
= 7 0
imp 17220 89
all 17221
imp 17222 89
imp 17223 578
all 17224
imp 17225 89
all 17226
imp 17227 89
imp 97 17228
ind 17206
* 6 112
s 17231
* 17232 1
* 450 0
s 17234
= 17233 17235
imp 17236 89
all 17237
imp 17238 89
imp 17223 17239
all 17240
spec 17226 0 1760
spec 181 1 1760
imp 97 186
imp 1094 17244
= 250 17
imp 17246 89
all 17247
imp 17248 89
imp 108 6745
imp 17249 17250
all 17251
spec 125 193 1760
spec 17252 0 17253
spec 17245 1 17254
mp 17223 17255 1760
spec 97 1 1760
mp 97 17256 17257
mp 180 17243 17258
intro 17259
dne 17260
intro 17261
gen 17262
mp 17241 17242 17263
intro 17264
intro 17265
mp 17229 17230 17266
spec 14251 5 14252
mp 102 17268 14254
mp 525 17269 1760
mp 204 1760 17270
= 7 702
imp 17272 89
all 17273
imp 17274 89
* 13749 17
s 17276
= 15050 17277
imp 17278 89
all 17279
imp 17280 89
imp 17275 17281
all 17282
imp 17283 89
all 17284
imp 17285 89
* 530 5
= 17287 15261
imp 17288 89
all 17289
imp 17290 89
imp 17291 89
all 17292
= 113 112
imp 17294 89
all 17295
imp 17296 89
* 656 5
= 17298 15272
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
all 17303
imp 17304 89
imp 15033 17305
imp 15200 17306
imp 13747 17307
imp 13740 17308
imp 13337 13797
imp 377 17310
all 17311
* 813 5
s 15297
= 17313 17314
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 525 17321
imp 13878 17322
imp 17312 17323
imp 13793 17324
all 17325
= 233 262
imp 17327 89
all 17328
imp 17329 89
= 59 290
imp 17331 89
all 17332
imp 17333 89
imp 510 17334
imp 377 17335
all 17336
* 845 5
* 7757 1
s 17339
= 17338 17340
imp 17341 89
all 17342
imp 17343 89
imp 17344 89
all 17345
imp 17346 89
imp 525 17347
imp 521 17348
imp 17337 17349
imp 17330 17350
all 17351
all 17352
spec 546 112 1760
spec 17353 17 17354
spec 17326 17 17355
spec 17309 5 17356
mp 506 17357 1760
mp 517 17358 1760
spec 92 17 1760
mp 17297 17359 17360
mp 866 17361 1760
= 7 704
imp 17363 89
all 17364
imp 17365 89
* 15383 17
s 17367
= 15413 17368
imp 17369 89
all 17370
imp 17371 89
imp 17366 17372
all 17373
imp 17374 89
all 17375
imp 17376 89
= 7 933
imp 17378 89
all 17379
imp 17380 89
* 14004 1
* 14035 17
s 17383
= 17382 17384
imp 17385 89
all 17386
imp 17387 89
imp 17381 17388
all 17389
imp 17390 89
all 17391
imp 17392 89
* 127 17368
+ 17394 17
* 15383 17395
s 17396
= 15413 17397
imp 17398 89
all 17399
imp 17400 89
imp 17366 17401
all 17402
* 17 15261
+ 17404 1
spec 17391 17405 1760
* 845 1
= 17407 5
imp 17408 89
all 17409
imp 17410 89
s 15487
* 15099 17412
* 112 17412
+ 17414 5
* 13749 17415
s 17416
= 1 17397
* 15383 1
s 17419
* 127 17420
+ 17421 1
* 15383 17422
s 17423
* 15385 17420
= 17424 17425
* 14035 1
s 17427
* 5 17428
+ 17429 1
* 14035 17430
s 17431
* 14035 5
s 17433
* 17434 17428
= 17432 17435
all 17436
spec 557 13749 1760
spec 17437 112 17438
spec 17426 5 17439
refl 17417
law 17441
subst 17418 17417 17413 17440 17442
= 1 127
imp 17444 89
* 15385 17368
= 15413 17446
imp 17447 89
all 17448
imp 17449 89
* 14035 278
s 17451
= 17407 17452
imp 17453 89
all 17454
imp 17455 89
* 17452 5
= 17407 17457
imp 17458 89
all 17459
imp 17460 89
imp 17456 17461
= 15342 17
imp 17463 89
all 17464
imp 17465 89
= 15342 69
imp 17467 89
all 17468
imp 17469 89
imp 17466 17470
all 17471
* 193 255
s 17473
spec 397 17474 1760
spec 17472 15099 17475
spec 17462 17412 17476
= 7 278
imp 17478 89
all 17479
imp 17480 89
= 17382 17452
imp 17482 89
all 17483
imp 17484 89
imp 15412 17485
spec 17486 1 1760
spec 209 127 14985
spec 400 1 1760
spec 399 127 17489
mp 17366 17490 1760
mp 13189 17488 17491
mp 17445 17492 1760
mp 17481 17487 17493
mp 15417 17477 17494
mp 17450 1760 17495
intro 17496
* 14035 112
s 17498
* 17452 17499
= 17382 17500
imp 17501 89
all 17502
imp 17503 89
subst 2232 1 127 1760 2252
* 933 290
s 17506
* 17507 1
= 17508 5
imp 17509 89
all 17510
imp 17511 89
* 17412 15099
= 1 17446
* 15385 1
* 1 15385
= 17515 17516
spec 66 15099 1760
spec 17517 17412 17518
refl 17413
law 17520
subst 17514 17413 17513 17519 17521
* 13049 1
= 17523 17368
imp 17524 89
all 17525
imp 17526 89
= 17508 17499
imp 17528 89
all 17529
imp 17530 89
* 17499 5
= 17508 17532
imp 17533 89
all 17534
imp 17535 89
imp 17531 17536
* 935 288
s 17538
* 17539 1
= 17540 17
imp 17541 89
all 17542
imp 17543 89
= 17540 69
imp 17545 89
all 17546
imp 17547 89
imp 17544 17548
all 17549
spec 397 13020 1760
spec 17550 17412 17551
spec 17537 15099 17552
* 13020 17
= 17554 17412
spec 17525 17 1760
mp 17555 17556 1760
intro 17557
mp 17527 17553 17558
subst 17512 17513 17413 17522 17559
subst 17504 127 1 17505 17560
mp 17450 1760 17561
intro 17562
mp 17445 17497 17563
intro 17564
dne 17565
subst 17411 17413 17417 17443 17566
intro 17567
gen 17568
mp 17403 17406 17569
intro 17570
mp 17393 1760 17571
intro 17572
gen 17573
mp 17290 1760 17574
intro 17575
dne 17576
mp 17377 1760 17577
intro 17578
gen 17579
mp 17293 17362 17580
intro 17581
dne 17582
mp 17286 1760 17583
intro 17584
gen 17585
mp 17204 17271 17586
intro 17587
dne 17588
intro 17589
intro 17590
gen 17591
mp 17219 17267 17592
mp 17207 17211 17593
intro 17594
intro 17595
gen 17596
gen 17597
mp 587 17200 17598
intro 17599
s 148
* 17 17601
+ 17602 5
* 112 17603
s 17604
= 17605 1
* 5 1615
* 1 17607
+ 8995 16291
+ 17608 17609
+ 51 17610
s 495
* 17612 17601
= 1 17613
= 17613 1
+ 51 16291
+ 51 8995
* 17616 17617
+ 51 16270
+ 51 9947
* 17619 17620
= 17621 1
+ 17608 16291
+ 17617 17623
* 5 16272
+ 17625 16270
+ 17620 17626
= 17627 1
+ 8995 17623
+ 51 17629
+ 9947 17626
+ 51 17631
= 17632 233
+ 17625 1
+ 9947 17634
+ 9947 1
+ 17625 17636
= 17635 17637
+ 9179 8
+ 9179 1
+ 5 17640
= 17639 17641
all 17642
spec 34 8995 1760
spec 17643 17608 17644
spec 17638 16291 17645
refl 17630
law 17647
subst 17633 17629 17610 17646 17648
+ 17620 1
+ 51 17636
= 17650 17651
+ 2404 1
= 17653 17105
all 17654
spec 23 51 1760
spec 17655 8995 17656
spec 17652 17623 17657
subst 17628 17630 17611 17649 17658
* 51 17617
* 16291 17617
+ 17660 17661
* 51 17620
* 16270 17620
+ 17663 17664
= 17665 1
+ 17617 17661
+ 17620 17664
= 17668 17650
= 17664 1
+ 16291 17608
+ 16270 1
+ 1 16270
= 17672 17673
spec 15 16291 1760
spec 17674 17608 17675
* 16291 8995
+ 16573 17677
* 16270 51
* 16270 9947
+ 17679 17680
= 17681 1
+ 16291 17677
+ 16270 17680
= 17684 17672
= 17680 1
* 1 1615
* 5 17687
* 5 2260
* 17 17689
= 17690 1
* 64 1615
spec 16582 1615 16583
* 59 1615
* 69 2260
* 1 2260
= 17695 17696
= 70 8995
spec 66 5 1760
spec 17698 1 17699
refl 17694
law 17701
subst 17697 59 64 17700 17702
= 1 17695
* 148 1
* 112 59
= 17705 17706
all 17707
spec 86 5 1760
spec 17708 1 17709
spec 84 1615 17710
subst 17704 17694 17688 17711 17702
subst 17691 17694 17692 17703 17712
subst 17691 17692 17608 17693 17713
* 17 8995
* 5 17715
* 112 9947
* 17 17717
= 17718 70
= 17717 1
* 8995 17
* 9947 1
* 5 386
= 17722 17723
spec 85 17 4471
spec 17724 17 17725
* 70 17
* 148 112
= 17728 1603
= 386 1603
spec 66 17 1760
spec 17730 1 17731
refl 17727
law 17733
subst 17729 70 8995 17732 17734
= 1 17728
spec 4416 1 4417
spec 17707 17 17737
subst 17736 17727 17715 17738 17734
subst 17720 17727 17721 17735 17739
subst 17720 17721 17687 17726 17740
refl 17716
law 17742
subst 17719 17715 17687 17741 17743
* 17 386
= 16600 17745
spec 17708 17 17709
spec 17746 8995 17747
subst 17686 17716 17688 17744 17748
subst 17686 17688 17608 17714 17749
refl 17683
law 17751
subst 17685 17677 17608 17750 17752
+ 1 17680
= 17681 17754
spec 53 16291 1760
refl 17678
law 17757
subst 17755 16573 16291 17756 17758
subst 17682 17683 17671 17753 17759
* 16270 233
+ 17679 16600
= 17761 17762
* 16293 8
* 16293 5
+ 17765 16511
= 17764 17766
all 17767
spec 74 16291 1760
spec 17768 51 17769
spec 17763 8995 17770
subst 17670 17678 17671 17760 17771
subst 17670 17671 17623 17676 17772
refl 17667
law 17774
subst 17669 17661 17623 17773 17775
+ 1 17664
= 17665 17777
= 17663 1
* 51 8995
+ 9917 17780
* 51 9947
+ 9917 17782
= 17783 1
+ 51 17780
+ 51 17782
= 17786 233
spec 56 8995 1760
refl 17785
law 17789
subst 17787 17780 8995 17788 17790
+ 1 17782
= 17783 17792
refl 17781
law 17794
subst 17793 9917 51 9983 17795
subst 17784 17785 17617 17791 17796
* 51 233
+ 9917 55
= 17798 17799
spec 4565 51 4566
spec 17800 8995 17801
subst 17779 17781 17617 17797 17802
refl 17662
law 17804
subst 17778 17660 17617 17803 17805
subst 17666 17667 17624 17776 17806
* 17619 1
+ 55 16600
= 17808 17809
spec 2408 16291 2409
spec 17810 17617 17811
subst 17622 17662 17624 17807 17812
subst 17622 17624 17611 17659 17813
* 17616 548
* 17619 17601
= 17816 17808
= 17601 1
+ 8995 51
+ 1 9947
= 17636 17820
spec 15 8995 1760
spec 17821 51 17822
s 8995
+ 9947 51
= 1 17825
= 17825 1
+ 8995 0
s 17828
+ 9947 0
s 17830
= 17831 193
add0 8995
law 17833
refl 17829
law 17835
subst 17832 17828 8995 17834 17836
addS 8995 0
law 17838
subst 17827 17829 17824 17837 17839
refl 17819
law 17841
subst 17826 17819 17824 17840 17842
= 17601 193
refl 548
law 17845
subst 17844 70 8995 17732 17846
subst 17818 17824 17819 17843 17847
subst 17818 17819 17617 17823 17848
refl 17815
law 17850
subst 17817 548 17617 17849 17851
* 1 17601
= 17613 17853
= 17612 1
+ 16291 51
spec 17674 51 17675
s 16291
+ 16270 51
= 1 17859
= 17859 1
+ 16291 0
s 17862
+ 16270 0
s 17864
= 17865 193
add0 16291
law 17867
refl 17863
law 17869
subst 17866 17862 16291 17868 17870
addS 16291 0
law 17872
subst 17861 17863 17858 17871 17873
refl 17856
law 17875
subst 17860 17856 17858 17874 17876
= 17612 193
spec 17730 5 17731
refl 553
law 17880
subst 17878 69 16291 17879 17881
subst 17855 17858 17856 17877 17882
subst 17855 17856 17616 17857 17883
refl 554
law 17885
subst 17854 553 17616 17884 17886
subst 17615 17815 17618 17852 17887
subst 17615 17618 17611 17814 17888
subst 17614 554 17611 17889 17886
+ 17610 51
+ 9947 16270
+ 17625 17892
+ 17893 51
= 17894 1
+ 51 17609
+ 17608 17896
+ 17625 233
+ 51 17634
= 17898 17899
* 17 16295
+ 17901 8
+ 17901 1
+ 5 17903
= 17902 17904
all 17905
spec 34 17608 1760
spec 17906 51 17907
spec 17900 17609 17908
+ 17609 51
+ 17608 17910
+ 17892 51
+ 17625 17912
= 17913 17634
= 17912 1
+ 8995 17616
+ 9947 233
= 17917 17651
spec 17643 51 17644
spec 17918 16291 17919
+ 8995 17856
+ 9947 17859
= 17922 17636
refl 17921
law 17924
subst 17923 17856 17616 17857 17925
+ 17892 1
+ 9947 17672
= 17927 17928
+ 9179 5
+ 17930 1
= 17931 17639
all 17932
spec 23 8995 1760
spec 17933 16291 17934
spec 17929 51 17935
subst 17915 17921 17916 17926 17936
subst 17915 17916 17896 17920 17937
refl 17911
law 17939
subst 17914 17910 17896 17938 17940
+ 17893 1
+ 17625 17927
= 17942 17943
+ 17901 5
+ 17945 1
= 17946 17902
all 17947
spec 23 17608 1760
spec 17948 17609 17949
spec 17944 51 17950
subst 17895 17911 17897 17941 17951
subst 17895 17897 17611 17909 17952
s 17610
= 1 17894
+ 17610 0
s 17956
+ 17893 0
s 17958
= 17959 193
add0 17610
law 17961
refl 17957
law 17963
subst 17960 17956 17610 17962 17964
addS 17610 0
law 17966
subst 17895 17957 17954 17965 17967
refl 17891
law 17969
subst 17955 17891 17954 17968 17970
= 17605 193
= 17604 1
* 1 16291
+ 17974 5
+ 1 17975
* 17 17976
* 5 16270
+ 17978 17
+ 5 17979
* 112 17980
= 17981 1
* 17 17975
+ 70 17983
* 112 17979
+ 148 17985
= 17986 1
+ 8995 17983
+ 9947 17985
= 17989 17636
= 17985 1
* 17 17974
+ 17992 69
* 112 17978
+ 17994 495
= 17995 1
+ 17608 69
+ 17625 495
= 17998 17634
refl 17997
law 18000
subst 17999 69 16291 17879 18001
+ 1 495
= 17995 18003
= 17994 1
* 17 16291
* 1 18006
* 5 16967
= 18008 59
= 16967 1
* 16291 17
spec 17746 17 17747
* 69 17
= 16973 1603
refl 18013
law 18015
subst 18014 69 16291 17879 18016
= 1 16973
* 495 1
* 112 70
= 18019 18020
spec 4416 5 4417
spec 18021 17 18022
subst 18018 18013 18006 18023 18016
subst 18010 18013 18011 18017 18024
subst 18010 18011 17607 18012 18025
refl 18007
law 18027
subst 18009 18006 17607 18026 18028
* 8995 16291
spec 17724 16291 17725
* 70 16291
* 148 16270
= 18033 16271
refl 18032
law 18035
subst 18034 70 8995 17732 18036
= 1 18033
spec 17707 16291 17737
subst 18038 18032 17992 18039 18036
subst 18005 18032 18030 18037 18040
subst 18005 18030 18007 18031 18041
subst 18005 18007 17608 18029 18042
refl 17993
law 18044
subst 18004 17992 17608 18043 18045
subst 17996 17997 17623 18002 18046
+ 17978 1
* 112 18048
+ 17994 386
= 18049 18050
spec 16484 17974 16485
spec 18051 5 18052
subst 17991 17993 17623 18047 18053
refl 17988
law 18055
subst 17990 17983 17623 18054 18056
+ 1 17985
= 17986 18058
refl 17984
law 18060
subst 18059 70 8995 17732 18061
subst 17987 17988 17629 18057 18062
spec 16484 1 16485
spec 15676 17975 18064
subst 17982 17984 17629 18063 18065
subst 17982 17629 17610 17646 18066
= 17604 386
= 17603 1
+ 17975 1
+ 17979 5
= 18071 1
+ 17974 13
+ 17978 8
+ 5 18048
= 18074 18075
* 17 16293
+ 18077 8
+ 18077 1
+ 5 18079
= 18078 18080
all 18081
spec 34 17974 1760
spec 18082 1 18083
spec 18076 5 18084
+ 17974 8
+ 17978 18
= 18087 18048
refl 18086
law 18089
subst 18088 8 13 15867 18090
+ 17979 1
+ 17978 25
= 18092 18093
+ 18077 5
+ 18095 1
= 18096 18078
all 18097
spec 23 17974 1760
spec 18098 5 18099
spec 18094 1 18100
subst 18072 18086 18073 18091 18101
subst 18072 18073 17976 18085 18102
= 17603 13
= 17602 1
* 5 17617
* 17 17620
= 18107 1
+ 5 17974
spec 15011 17974 15012
* 5 8995
+ 15660 18111
* 17 9947
+ 15663 18113
= 18114 1
+ 5 18111
+ 17 18113
= 18117 25
= 18113 1
* 64 17
spec 16582 17 16583
* 59 17
* 69 112
= 18123 1603
refl 18122
law 18125
subst 18124 59 64 17700 18126
= 1 18123
spec 84 17 17710
subst 18128 18122 18111 18129 18126
subst 18119 18122 18120 18127 18130
subst 18119 18120 17974 18121 18131
refl 18116
law 18133
subst 18118 18111 17974 18132 18134
+ 1 18113
= 18114 18136
refl 18112
law 18138
subst 18137 15660 5 15686 18139
subst 18115 18116 18109 18135 18140
spec 15693 8995 15694
subst 18108 18112 18109 18141 18142
subst 18108 18109 17975 18110 18143
= 17602 70
refl 549
law 18146
subst 18145 548 17617 17849 18147
subst 18105 18106 17975 18144 18148
refl 550
law 18150
subst 18104 549 17975 18149 18151
subst 18069 18070 17976 18103 18152
refl 551
law 18154
subst 18068 550 17976 18153 18155
subst 17973 17977 17610 18067 18156
refl 552
law 18158
subst 17972 551 17610 18157 18159
subst 17606 17954 17891 17971 18160
subst 17606 17891 17611 17953 18161
subst 17606 17611 554 17890 18162
gen 18163
gen 18164
gen 18165
mp 558 17600 18166
intro 18167
* 257 5
* 13020 1
s 18170
= 18169 18171
imp 18172 89
all 18173
imp 18174 89
imp 18175 89
all 18176
imp 18177 89
= 58 278
imp 18179 89
all 18180
spec 13746 193 1760
spec 368 1 1760
mp 368 18182 18183
= 113 127
imp 18185 89
all 18186
imp 18187 89
imp 764 186
imp 13623 18189
spec 17252 17 17253
spec 18190 112 18191
+ 193 5
= 18193 17
spec 567 5 1760
+ 6 17
= 18196 1
+ 51 13
+ 168 5
= 1 18199
= 18199 1
+ 51 17
+ 18202 5
= 18203 1
+ 51 18
= 18205 233
refl 17105
law 18207
subst 18206 8 13 15867 18208
+ 18202 1
+ 51 25
= 18210 18211
spec 17655 5 17656
spec 18212 1 18213
subst 18204 17105 18198 18209 18214
= 18199 13
= 168 1
spec 15011 51 15012
+ 17 51
= 1 18219
= 18219 1
+ 5 0
s 18222
+ 17 0
s 18224
= 18225 193
add0 5
law 18227
refl 18223
law 18229
subst 18226 18222 5 18228 18230
addS 5 0
law 18232
subst 18221 18223 6 18231 18233
refl 1616
law 18235
subst 18220 1616 6 18234 18236
subst 18217 1616 2404 18218 18237
refl 7
law 18239
subst 18216 6 2404 18238 18240
subst 18201 17653 18198 18215 18241
subst 18200 7 18198 18242 18240
+ 233 5
spec 17655 1 17656
spec 17654 5 18245
= 18196 42
= 6 1
spec 15 1 1760
spec 14 51 18249
= 1 1616
= 1616 1
s 9992
= 18223 193
add0 1
law 18255
refl 18253
law 18257
subst 18254 9992 1 18256 18258
addS 1 0
law 18260
subst 18252 18253 193 18259 18261
refl 2311
law 18263
subst 18251 2311 193 18262 18264
subst 18248 2311 233 18250 18265
refl 18193
law 18267
subst 18247 193 233 18266 18268
subst 18197 18244 18198 18246 18269
subst 18197 18198 7 18243 18270
subst 18197 7 17 1760 18271
mp 18194 18195 18272
intro 18273
mp 569 18192 18274
mp 18188 18275 1760
mp 15033 18184 18276
* 7868 5
s 17523
= 18278 18279
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
* 257 1
* 256 256
* 256 18288
s 18289
= 18287 18290
imp 18291 89
all 18292
= 233 256
imp 18294 89
all 18295
imp 18296 89
spec 493 526 1760
= 233 709
imp 18299 89
all 18300
imp 18301 89
imp 377 18302
imp 15208 18303
spec 384 168 1760
spec 18304 278 18305
mp 15204 18306 15239
mp 13793 18307 1760
mp 18297 18298 18308
* 7945 5
s 17508
= 18310 18311
imp 18312 89
all 18313
imp 18314 89
imp 18315 89
all 18316
imp 18317 89
* 702 17
* 702 7867
* 18319 18320
+ 18321 5
* 7868 18322
= 18323 18279
imp 18324 89
all 18325
imp 18326 89
* 249 5
* 249 256
* 18328 18329
+ 18330 1
spec 18316 18331 1760
* 257 18331
* 13020 18330
s 18334
= 18333 18335
spec 18325 18330 1760
= 18323 1
* 257 18330
+ 18339 18287
* 7868 18321
+ 18341 18278
= 18342 1
+ 18339 18290
* 7867 7867
* 7867 18345
s 18346
+ 18341 18347
= 18348 1
* 655 18330
s 18350
+ 18339 18351
* 11486 18321
s 18353
+ 18341 18354
= 18355 1
+ 257 655
* 18357 18330
s 18358
+ 7868 11486
* 18360 18321
s 18361
* 1 18321
s 18363
= 18362 18364
= 1 13049
= 13049 1
+ 249 168
* 18368 255
s 18369
+ 702 249
* 18371 262
s 18372
= 18373 1
+ 256 655
s 18375
= 1 18360
+ 7868 1
+ 7867 1
s 18379
= 18378 18380
spec 11 256 1760
spec 18381 655 18382
refl 18357
law 18384
subst 18377 18357 18376 18383 18385
= 18373 193
* 18371 1
+ 712 435
= 18388 18389
+ 704 5
* 18391 1
+ 14465 59
= 18392 18393
all 18394
spec 80 249 1760
spec 18395 168 18396
spec 18390 255 18397
refl 18370
law 18399
subst 18387 18369 18375 18398 18400
subst 18374 18376 18357 18386 18401
s 3255
= 13049 18403
+ 249 17
s 18405
= 1 18371
addS 249 17
law 18408
refl 18368
law 18410
subst 18407 18368 18406 18409 18411
= 704 193
+ 702 112
= 1 18414
refl 18405
law 18416
subst 18415 18405 127 1760 18417
refl 702
law 18419
subst 18413 127 18405 18418 18420
subst 15830 18406 18368 18412 18421
refl 13020
law 18423
subst 18404 702 18368 18422 18424
subst 18367 18370 18357 18402 18425
subst 18366 13020 18357 18426 18424
refl 18359
law 18428
subst 18365 18357 13020 18427 18429
+ 18339 18350
s 18431
+ 18341 18353
s 18433
= 18434 193
= 1 18361
* 18360 1
* 7868 1
* 11486 1
+ 18438 18439
= 18437 18440
+ 7945 5
* 18442 1
* 7945 1
+ 18444 59
= 18443 18445
all 18446
spec 80 257 1760
spec 18447 655 18448
spec 18441 18330 18449
refl 18358
law 18451
subst 18436 18358 18431 18450 18452
refl 18432
law 18454
subst 18435 18431 18358 18453 18455
addS 18339 18350
law 18457
subst 18356 18432 18359 18456 18458
subst 18356 18359 18335 18430 18459
+ 18341 193
= 18348 18461
= 1 18353
= 18353 1
* 168 18328
* 255 18329
* 18465 18466
* 262 18320
* 1 18468
= 18469 18346
* 249 18319
= 1 18471
= 18471 1
* 168 5
* 249 18474
* 249 17
* 702 18476
= 18477 712
refl 18475
law 18479
subst 18478 18474 255 1760 18480
+ 17978 9947
+ 16291 18482
+ 5 18483
= 1 18477
= 18477 1
+ 5 16291
* 16426 18487
* 15809 16274
= 18489 1
+ 18487 18482
+ 16274 1
+ 17 17672
= 18492 18493
spec 5444 16291 5445
spec 18494 18482 18495
* 51 18487
* 112 18487
+ 18497 18498
* 51 16274
* 127 16274
+ 18500 18501
= 18502 1
+ 18487 18498
+ 16274 18501
= 18505 18492
= 18501 1
+ 9947 17978
+ 1 9179
= 17640 18509
spec 15 9947 1760
spec 18510 17978 18511
* 112 16291
+ 148 18513
* 127 16270
+ 146 18515
= 18516 1
+ 9947 18513
+ 9179 18515
= 18519 17640
= 18515 1
* 5 495
* 17 16264
= 18523 70
refl 18522
law 18525
subst 18524 495 16270 16674 18526
* 9947 17
* 9179 1
* 17 16142
= 18529 18530
spec 17708 112 17709
spec 18531 17 18532
* 148 17
* 146 112
= 18535 1603
refl 18534
law 18537
subst 18536 148 9947 17008 18538
= 1 18535
* 146 1
* 127 70
= 18541 18542
spec 16983 5 16984
spec 18543 17 18544
subst 18540 18534 18513 18545 18538
subst 18521 18534 18528 18539 18546
subst 18521 18528 18522 18533 18547
subst 18521 18522 17978 18527 18548
refl 18518
law 18550
subst 18520 18513 17978 18549 18551
+ 1 18515
= 18516 18553
refl 18514
law 18555
subst 18554 148 9947 17008 18556
subst 18517 18518 18508 18552 18557
* 127 25
+ 146 16142
= 18559 18560
* 278 8
+ 2205 1505
= 18562 18563
all 18564
spec 74 112 1760
spec 18565 5 18566
spec 18561 16291 18567
subst 18507 18514 18508 18558 18568
subst 18507 18508 18482 18512 18569
refl 18504
law 18571
subst 18506 18498 18482 18570 18572
+ 1 18501
= 18502 18574
= 18500 1
* 51 16291
+ 234 18577
+ 4540 17054
= 18579 1
+ 5 18577
+ 17 17054
= 18582 25
spec 56 16291 1760
refl 18581
law 18585
subst 18583 18577 16291 18584 18586
+ 1 17054
= 18579 18588
refl 18578
law 18590
subst 18589 234 5 17068 18591
subst 18580 18581 18487 18587 18592
spec 17075 16291 17076
subst 18576 18578 18487 18593 18594
refl 18499
law 18596
subst 18575 18497 18487 18595 18597
subst 18503 18504 18491 18573 18598
spec 17171 18487 17172
subst 18490 18499 18491 18599 18600
subst 18490 18491 18484 18496 18601
* 16426 18474
* 15809 18476
= 18604 17169
= 18476 1
* 18202 5
* 16426 17
= 18608 1
+ 234 69
+ 4540 495
= 18611 1
+ 5 69
+ 17 495
= 18614 25
refl 18613
law 18616
subst 18615 69 16291 17879 18617
= 18611 18003
refl 18610
law 18620
subst 18619 234 5 17068 18621
subst 18612 18613 18487 18618 18622
= 17150 17153
spec 2408 17 2409
spec 18624 5 18625
subst 18609 18610 18487 18623 18626
= 18476 8995
= 249 1
spec 13453 51 13454
= 1 16628
= 16628 1
= 16633 193
add0 17
law 18634
refl 18225
law 18636
subst 18633 18224 17 18635 18637
addS 17 0
law 18639
subst 18632 18225 168 18638 18640
refl 18219
law 18642
subst 18631 18219 168 18641 18643
subst 18629 18219 18202 18630 18644
refl 18474
law 18646
subst 18628 168 18202 18645 18647
subst 18606 18607 18487 18627 18648
refl 18603
law 18650
subst 18605 18474 18487 18649 18651
* 1 18476
= 18477 18653
subst 18654 249 16426 16646 18480
subst 18486 18603 18488 18652 18655
subst 18486 18488 18484 18602 18656
subst 18485 18475 18484 18657 18480
+ 5 9947
* 18202 18659
+ 17 9179
* 16426 18661
= 18662 1
+ 16291 17978
+ 18659 18664
+ 16270 18077
+ 18661 18666
= 18667 1
+ 9947 18664
+ 5 18669
+ 9179 18666
+ 17 18671
= 18672 25
= 18671 1
+ 16291 18508
+ 9179 18077
+ 16270 18676
= 18677 17672
refl 18675
law 18679
subst 18678 18508 18482 18512 18680
+ 9179 17672
+ 16270 17640
= 18682 18683
+ 1169 8
+ 1169 1
+ 5 18686
= 18685 18687
all 18688
spec 34 9947 1760
spec 18689 16291 18690
spec 18684 17978 18691
subst 18674 18675 18483 18681 18692
refl 18670
law 18694
subst 18673 18669 18483 18693 18695
+ 18661 1
+ 17 17640
= 18697 18698
spec 5444 9947 5445
spec 18699 18664 18700
subst 18668 18670 18484 18696 18701
* 51 18659
* 17 18659
+ 18703 18704
* 51 18661
* 112 18661
+ 18706 18707
= 18708 1
+ 18659 18704
+ 18661 18707
= 18711 18697
= 18707 1
+ 69 18113
* 112 9179
+ 495 18715
= 18716 1
+ 16291 18113
+ 16270 18715
= 18719 17672
= 18715 1
* 16291 112
spec 17746 112 17747
* 495 127
= 18724 2375
refl 18123
law 18726
subst 18725 69 16291 17879 18727
= 1 18724
spec 18021 112 18022
subst 18729 18123 18113 18730 18727
subst 18721 18123 18722 18728 18731
subst 18721 18722 17978 18723 18732
refl 18718
law 18734
subst 18720 18113 17978 18733 18735
+ 1 18715
= 18716 18737
refl 18714
law 18739
subst 18738 69 16291 17879 18740
subst 18717 18718 18664 18736 18741
* 112 25
+ 495 386
= 18743 18744
spec 16484 5 16485
spec 18745 9947 18746
subst 18713 18714 18664 18742 18747
refl 18710
law 18749
subst 18712 18704 18664 18748 18750
+ 1 18707
= 18708 18752
= 18706 1
+ 234 17782
* 51 9179
+ 4540 18756
= 18757 1
+ 5 17782
+ 17 18756
= 18760 25
spec 56 9947 1760
refl 18759
law 18763
subst 18761 17782 9947 18762 18764
+ 1 18756
= 18757 18766
refl 18755
law 18768
subst 18767 234 5 17068 18769
subst 18758 18759 18659 18765 18770
spec 17075 9947 17076
subst 18754 18755 18659 18771 18772
refl 18705
law 18774
subst 18753 18703 18659 18773 18775
subst 18709 18710 18665 18751 18776
spec 18624 18659 18625
subst 18663 18705 18665 18777 18778
subst 18663 18665 18484 18702 18779
* 18202 18328
* 16426 18319
= 18782 17150
= 18319 1
* 16426 5
* 15809 17
= 18786 1
+ 234 148
+ 4540 146
= 18789 1
+ 5 148
+ 17 146
= 18792 25
refl 18791
law 18794
subst 18793 148 9947 17008 18795
+ 1 146
= 18789 18797
refl 18788
law 18799
subst 18798 234 5 17068 18800
subst 18790 18791 18659 18796 18801
spec 17171 5 17172
subst 18787 18788 18659 18802 18803
= 18319 8995
refl 18328
law 18806
subst 18805 249 16426 16646 18807
subst 18784 18785 18659 18804 18808
refl 18781
law 18810
subst 18783 18328 18659 18809 18811
* 1 18319
= 18471 18813
refl 18465
law 18815
subst 18814 168 18202 18645 18816
subst 18473 18781 18660 18812 18817
subst 18473 18660 18484 18780 18818
subst 18473 18484 18475 18658 18819
subst 18473 18475 256 18481 18820
subst 18472 18465 256 18821 18816
* 7867 1
= 18823 18346
= 1 18468
= 18468 1
* 255 249
* 18827 256
* 262 702
* 18829 7867
* 1 7867
= 18830 18831
= 2367 3255
spec 66 255 1760
spec 18833 249 18834
refl 18828
law 18836
subst 18832 18827 256 18835 18837
= 1 18830
* 18829 1
* 262 712
= 18840 18841
* 291 1
* 290 59
= 18843 18844
all 18845
spec 86 255 1760
spec 18846 249 18847
spec 18842 256 18848
subst 18839 18828 18466 18849 18837
subst 18826 18828 18288 18838 18850
refl 18466
law 18852
subst 18825 18466 18288 18851 18853
refl 18289
law 18855
subst 18824 18288 18466 18854 18856
subst 18470 256 18465 18822 18857
* 18319 1
* 11486 18859
* 18471 2367
= 18860 18861
* 13004 59
* 709 2732
= 18863 18864
all 18865
* 6509 59
* 1576 70
= 18867 18868
all 18869
all 18870
spec 501 168 1760
spec 18871 255 18872
spec 18866 18328 18873
spec 18862 18329 18874
subst 18464 18467 18289 18858 18875
refl 18350
law 18877
subst 18463 18350 18289 18876 18878
refl 18344
law 18880
subst 18462 18289 18350 18879 18881
subst 18349 18352 18335 18460 18882
+ 18341 1
= 18342 18884
refl 18340
law 18886
subst 18885 18287 18290 1760 18887
subst 18343 18344 18335 18883 18888
+ 18321 1
* 7868 18890
+ 18341 18438
= 18891 18892
* 7945 8
+ 18310 18444
= 18894 18895
all 18896
spec 74 257 1760
spec 18897 18330 18898
spec 18893 1 18899
subst 18338 18340 18335 18889 18900
mp 18336 18337 18901
intro 18902
mp 18327 18332 18903
intro 18904
mp 18318 1760 18905
intro 18906
gen 18907
mp 18293 18309 18908
intro 18909
dne 18910
mp 18286 1760 18911
intro 18912
gen 18913
mp 18181 18277 18914
intro 18915
dne 18916
mp 18178 1760 18917
intro 18918
gen 18919
mp 524 1760 18920
intro 18921
dne 18922
intro 18923
intro 18924
intro 18925
intro 18926
gen 18927
gen 18928
gen 18929
gen 18930
mp 547 18168 18931
intro 18932
* 16264 69
= 18934 1
* 112 83
* 112 69
* 127 18937
= 18938 1
* 112 16581
* 146 148
= 1 18941
spec 18543 70 18544
refl 497
law 18944
subst 18942 497 18940 18943 18945
= 18938 16142
= 18937 1
* 17 148
= 1 18949
= 18949 1
= 18949 70
refl 16581
law 18953
subst 18952 70 8995 17732 18954
subst 18951 18111 17974 18132 18955
subst 18950 16581 17974 18956 18954
* 17 64
= 18513 1
* 1 69
= 18522 59
refl 18960
law 18962
subst 18961 69 16291 17879 18963
* 8995 5
spec 17724 5 17725
* 70 5
= 18534 8995
refl 18967
law 18969
subst 18968 70 8995 17732 18970
= 1 18534
spec 17707 5 17737
subst 18972 18967 18958 18973 18970
subst 18959 18967 18965 18971 18974
subst 18959 18965 18960 18966 18975
subst 18959 18960 17974 18964 18976
= 18937 386
refl 83
law 18979
subst 18978 59 64 17700 18980
subst 18948 18958 17974 18977 18981
subst 18948 17974 16581 18957 18982
refl 18936
law 18984
subst 18947 83 16581 18983 18985
subst 18939 18940 497 18946 18986
spec 16982 59 16985
subst 18935 18936 497 18987 18988
gen 18989
gen 18990
gen 18991
gen 18992
mp 502 18933 18993
intro 18994
spec 484 1 1760
mp 377 18996 1760
* 168 1
* 17 1615
s 18999
= 18998 19000
imp 19001 89
all 19002
imp 19003 89
s 59
* 6 19005
= 19006 488
spec 19002 19005 1760
s 64
* 193 19009
* 1 1
* 1 19011
s 19012
= 19010 19013
subst 2212 5 193 1760 2220
* 6 5
s 19016
* 9612 19017
= 19018 1
+ 19011 19012
+ 19011 19020
+ 19011 19021
+ 1 19022
+ 1 19023
+ 1 19024
+ 51 19025
+ 51 19026
* 193 193
* 193 19028
s 19029
* 6 6
* 6 19031
s 19032
= 1 19033
= 19033 1
+ 19026 51
+ 486 487
+ 486 19037
+ 486 19038
+ 5 19039
+ 5 19040
+ 5 19041
+ 51 19042
+ 19043 51
= 19044 1
+ 19025 51
+ 51 19046
+ 19042 51
+ 51 19048
= 19049 233
= 19048 1
+ 51 19024
+ 1 19052
spec 17106 19024 17108
+ 19024 51
+ 1 19055
+ 19041 51
+ 5 19057
= 19058 8
= 19057 1
+ 51 19023
+ 1 19061
spec 17106 19023 17108
+ 19023 51
+ 1 19064
+ 19040 51
+ 5 19066
= 19067 8
= 19066 1
+ 51 19022
+ 1 19070
spec 17106 19022 17108
+ 19022 51
+ 1 19073
+ 19039 51
+ 5 19075
= 19076 8
= 19075 1
+ 51 19021
+ 19011 19079
+ 486 233
+ 486 1
+ 51 19082
= 19081 19083
+ 1615 8
+ 1615 1
+ 5 19086
= 19085 19087
all 19088
spec 34 19011 1760
spec 19089 51 19090
spec 19084 19021 19091
+ 19021 51
+ 19011 19093
+ 19038 51
+ 486 19095
= 19096 19082
= 19095 1
+ 51 19020
+ 19011 19099
spec 19084 19020 19091
+ 19020 51
+ 19011 19102
+ 19037 51
+ 486 19104
= 19105 19082
= 19104 1
+ 51 19012
+ 19011 19108
spec 19084 19012 19091
+ 19012 51
+ 19011 19111
+ 487 51
+ 486 19113
= 19114 19082
+ 487 1
+ 1 487
= 19116 19117
spec 15 19012 1760
spec 19118 51 19119
refl 19112
law 19121
subst 19115 19111 19108 19120 19122
+ 19037 1
+ 486 19116
= 19124 19125
+ 1615 5
+ 19127 1
= 19128 19085
all 19129
spec 23 19011 1760
spec 19130 19012 19131
spec 19126 51 19132
subst 19107 19112 19109 19123 19133
subst 19107 19109 19099 19110 19134
refl 19103
law 19136
subst 19106 19102 19099 19135 19137
+ 19038 1
+ 486 19124
= 19139 19140
spec 19130 19020 19131
spec 19141 51 19142
subst 19098 19103 19100 19138 19143
subst 19098 19100 19079 19101 19144
refl 19094
law 19146
subst 19097 19093 19079 19145 19147
+ 19039 1
+ 486 19139
= 19149 19150
spec 19130 19021 19131
spec 19151 51 19152
subst 19078 19094 19080 19148 19153
subst 19078 19080 19070 19092 19154
refl 19074
law 19156
subst 19077 19073 19070 19155 19157
+ 19040 1
+ 5 19149
= 19159 19160
spec 22 19022 15609
spec 19161 51 19162
subst 19069 19074 19071 19158 19163
subst 19069 19071 19061 19072 19164
refl 19065
law 19166
subst 19068 19064 19061 19165 19167
+ 19041 1
+ 5 19159
= 19169 19170
spec 22 19023 15609
spec 19171 51 19172
subst 19060 19065 19062 19168 19173
subst 19060 19062 19052 19063 19174
refl 19056
law 19176
subst 19059 19055 19052 19175 19177
+ 19042 1
+ 5 19169
= 19179 19180
spec 22 19024 15609
spec 19181 51 19182
subst 19051 19056 19053 19178 19183
subst 19051 19053 19026 19054 19184
refl 19047
law 19186
subst 19050 19046 19026 19185 19187
+ 19043 1
+ 51 19179
= 19189 19190
spec 17655 19025 17656
spec 19191 51 19192
subst 19045 19047 19027 19188 19193
s 19026
= 1 19044
+ 19026 0
s 19197
+ 19043 0
s 19199
= 19200 193
add0 19026
law 19202
refl 19198
law 19204
subst 19201 19197 19026 19203 19205
addS 19026 0
law 19207
subst 19045 19198 19195 19206 19208
refl 19036
law 19210
subst 19196 19036 19195 19209 19211
= 19033 193
= 19032 1
+ 1 19011
+ 1 19215
+ 51 19216
* 233 19217
+ 5 486
+ 5 19219
+ 51 19220
* 2404 19221
= 19222 1
+ 1 19021
+ 19217 19224
+ 5 19038
+ 19221 19226
= 19227 1
+ 19216 19224
+ 51 19229
+ 19220 19226
+ 51 19231
= 19232 233
= 19231 1
+ 19215 19224
+ 1 19235
+ 19219 19226
+ 5 19237
= 19238 8
= 19237 1
+ 19011 19224
+ 1 19241
+ 486 19226
+ 5 19243
= 19244 8
+ 486 8
+ 5 19082
= 19246 19247
spec 19089 1 19090
spec 19248 19021 19249
refl 19242
law 19251
subst 19245 19241 19023 19250 19252
+ 19219 1
= 19254 19247
spec 22 19011 15609
spec 19255 19224 19256
subst 19240 19242 19024 19253 19257
refl 19236
law 19259
subst 19239 19235 19024 19258 19260
+ 19220 1
+ 5 19254
= 19262 19263
spec 22 19215 15609
spec 19264 19224 19265
subst 19234 19236 19025 19261 19266
refl 19230
law 19268
subst 19233 19229 19025 19267 19269
+ 19221 1
+ 51 19262
= 19271 19272
spec 17655 19216 17656
spec 19273 19224 19274
subst 19228 19230 19026 19270 19275
* 51 19217
* 1 19217
+ 19277 19278
* 51 19221
* 5 19221
+ 19280 19281
= 19282 1
+ 19217 19278
+ 19221 19281
= 19285 19271
= 19281 1
* 1 19216
+ 52 19288
* 5 19220
+ 15660 19290
= 19291 1
+ 1 19288
+ 5 19290
= 19294 8
= 19290 1
* 1 19215
+ 19011 19297
* 5 19219
+ 486 19299
= 19300 19082
* 5 8
+ 486 59
= 19302 19303
spec 73 1 15714
spec 19304 19011 19305
refl 19298
law 19307
subst 19301 19297 19020 19306 19308
spec 19304 19215 19305
subst 19296 19298 19021 19309 19310
refl 19293
law 19312
subst 19295 19288 19021 19311 19313
+ 1 19290
= 19291 19315
refl 19289
law 19317
subst 19316 52 1 15722 19318
subst 19292 19293 19224 19314 19319
spec 15729 19216 15730
subst 19287 19289 19224 19320 19321
refl 19284
law 19323
subst 19286 19278 19224 19322 19324
+ 1 19281
= 19282 19326
= 19280 1
* 51 19216
+ 9917 19329
* 51 19220
+ 9917 19331
= 19332 1
+ 51 19329
+ 51 19331
= 19335 233
= 19331 1
* 51 19215
+ 55 19338
* 51 19219
+ 234 19340
= 19341 1
+ 1 19338
+ 5 19340
= 19344 8
= 19340 1
* 51 19011
+ 55 19347
* 51 486
+ 234 19349
= 19350 1
+ 1 19347
+ 5 19349
= 19353 8
spec 56 19011 1760
refl 19352
law 19356
subst 19354 19347 19011 19355 19357
+ 1 19349
= 19350 19359
refl 19348
law 19361
subst 19360 55 1 5131 19362
subst 19351 19352 19215 19358 19363
spec 4565 1 4566
spec 4564 19011 19365
subst 19346 19348 19215 19364 19366
refl 19343
law 19368
subst 19345 19338 19215 19367 19369
+ 1 19340
= 19341 19371
refl 19339
law 19373
subst 19372 55 1 5131 19374
subst 19342 19343 19216 19370 19375
spec 4564 19215 19365
subst 19337 19339 19216 19376 19377
refl 19334
law 19379
subst 19336 19329 19216 19378 19380
+ 1 19331
= 19332 19382
refl 19330
law 19384
subst 19383 9917 51 9983 19385
subst 19333 19334 19217 19381 19386
spec 17800 19216 17801
subst 19328 19330 19217 19387 19388
refl 19279
law 19390
subst 19327 19277 19217 19389 19391
subst 19283 19284 19225 19325 19392
spec 2408 1 2409
spec 2407 19217 19394
subst 19223 19279 19225 19393 19395
subst 19223 19225 19026 19276 19396
* 233 19028
* 2404 19031
= 19399 2405
= 19031 1
* 233 233
* 2404 2404
= 19403 1
+ 233 19215
spec 17654 19215 18245
* 1 233
+ 17798 19407
* 51 2404
* 5 2404
+ 19409 19410
= 19411 1
+ 233 19407
+ 2404 19410
= 19414 17653
= 19410 1
+ 52 19011
+ 15660 486
+ 1 486
= 19418 19419
refl 19417
law 19421
subst 19420 52 1 15722 19422
spec 15729 1 15730
subst 19416 19417 19215 19423 19424
refl 19413
law 19426
subst 19415 19407 19215 19425 19427
+ 1 19410
= 19411 19429
= 19409 1
+ 9917 234
= 19432 1
+ 51 55
+ 51 234
= 19435 233
refl 19434
law 19437
subst 19436 55 1 5131 19438
+ 1 234
= 19432 19440
refl 17799
law 19442
subst 19441 9917 51 9983 19443
subst 19433 19434 233 19439 19444
spec 17800 1 17801
subst 19431 17799 233 19445 19446
refl 19408
law 19448
subst 19430 17798 233 19447 19449
subst 19412 19413 19405 19428 19450
spec 2407 233 19394
subst 19404 19408 19405 19451 19452
subst 19404 19405 19217 19406 19453
* 233 193
* 2404 6
= 19456 2405
refl 19455
law 19458
subst 19457 193 233 18266 19459
* 1 6
= 19031 19461
refl 19028
law 19463
subst 19462 193 233 18266 19464
subst 19401 19455 19402 19460 19465
subst 19401 19402 19217 19454 19466
refl 19398
law 19468
subst 19400 19028 19217 19467 19469
* 1 19031
= 19032 19471
refl 19029
law 19473
subst 19472 193 233 18266 19474
subst 19214 19398 19218 19470 19475
subst 19214 19218 19026 19397 19476
refl 19030
law 19478
subst 19213 19029 19026 19477 19479
subst 19035 19195 19036 19212 19480
subst 19035 19036 19027 19194 19481
subst 19034 19030 19027 19482 19479
+ 51 233
+ 51 19215
* 19484 19485
+ 51 2404
+ 51 19219
* 19487 19488
= 19489 1
+ 1 19224
+ 51 19491
+ 19485 19492
+ 5 19226
+ 51 19494
+ 19488 19495
= 19496 1
+ 19215 19492
+ 51 19498
+ 19219 19495
+ 51 19500
= 19501 233
= 19500 1
+ 19011 19492
+ 1 19504
+ 486 19495
+ 5 19506
= 19507 8
= 19506 1
+ 19011 19491
+ 51 19510
+ 486 19494
+ 51 19512
= 19513 233
= 19512 1
spec 19248 19224 19249
subst 19515 19242 19024 19253 19516
refl 19511
law 19518
subst 19514 19510 19024 19517 19519
spec 19084 19491 19091
subst 19509 19511 19052 19520 19521
refl 19505
law 19523
subst 19508 19504 19052 19522 19524
spec 19255 19492 19256
subst 19503 19505 19053 19525 19526
subst 19503 19053 19026 19054 19527
refl 19499
law 19529
subst 19502 19498 19026 19528 19530
+ 19488 1
+ 51 19254
= 19532 19533
spec 17655 19215 17656
spec 19534 19492 19535
subst 19497 19499 19027 19531 19536
* 51 19485
* 233 19485
+ 19538 19539
* 51 19488
* 2404 19488
+ 19541 19542
= 19543 1
+ 19485 19539
+ 19488 19542
= 19546 19532
= 19542 1
+ 1 19020
+ 19485 19549
+ 5 19037
+ 19488 19551
= 19552 1
+ 19215 19549
+ 51 19554
+ 19219 19551
+ 51 19556
= 19557 233
= 19556 1
+ 19011 19549
+ 1 19560
+ 486 19551
+ 5 19562
= 19563 8
spec 19248 19020 19249
refl 19561
law 19566
subst 19564 19560 19224 19565 19567
spec 19255 19549 19256
subst 19559 19561 19491 19568 19569
refl 19555
law 19571
subst 19558 19554 19491 19570 19572
spec 19534 19549 19535
subst 19553 19555 19492 19573 19574
* 1 19485
+ 19538 19576
* 5 19488
+ 19541 19578
= 19579 1
+ 19485 19576
+ 19488 19578
= 19582 19532
= 19578 1
+ 52 19297
+ 15660 19299
= 19586 1
+ 1 19297
+ 5 19299
= 19589 8
refl 19588
law 19591
subst 19590 19297 19020 19306 19592
+ 1 19299
= 19586 19594
refl 19585
law 19596
subst 19595 52 1 15722 19597
subst 19587 19588 19549 19593 19598
spec 15729 19215 15730
subst 19584 19585 19549 19599 19600
refl 19581
law 19602
subst 19583 19576 19549 19601 19603
+ 1 19578
= 19579 19605
= 19541 1
+ 9917 19338
+ 9917 19340
= 19609 1
+ 51 19338
+ 51 19340
= 19612 233
refl 19611
law 19614
subst 19613 19338 19215 19367 19615
= 19609 19371
refl 19608
law 19618
subst 19617 9917 51 9983 19619
subst 19610 19611 19485 19616 19620
spec 17800 19215 17801
subst 19607 19608 19485 19621 19622
refl 19577
law 19624
subst 19606 19538 19485 19623 19625
subst 19580 19581 19550 19604 19626
spec 2407 19485 19394
subst 19548 19577 19550 19627 19628
subst 19548 19550 19492 19575 19629
refl 19545
law 19631
subst 19547 19539 19492 19630 19632
+ 1 19542
= 19543 19634
refl 19540
law 19636
subst 19635 19538 19485 19623 19637
subst 19544 19545 19493 19633 19638
* 19487 1
+ 55 2405
= 19640 19641
spec 2408 233 2409
spec 19642 19485 19643
subst 19490 19540 19493 19639 19644
subst 19490 19493 19027 19537 19645
* 193 1
s 19647
* 19484 19648
* 19487 19017
= 19650 19640
= 19017 1
+ 19215 51
+ 19219 51
= 19654 1
+ 51 19011
+ 1 19656
spec 17106 19011 17108
+ 19011 51
+ 1 19659
+ 486 51
+ 5 19661
= 19662 8
= 19082 19419
spec 15 19011 1760
spec 19664 51 19665
refl 19660
law 19667
subst 19663 19659 19656 19666 19668
spec 19255 51 19256
subst 19655 19660 19657 19669 19670
subst 19655 19657 19485 19658 19671
s 19215
= 1 19654
+ 19215 0
s 19675
+ 19219 0
s 19677
= 19678 193
add0 19215
law 19680
refl 19676
law 19682
subst 19679 19675 19215 19681 19683
addS 19215 0
law 19685
subst 19655 19676 19673 19684 19686
refl 19653
law 19688
subst 19674 19653 19673 19687 19689
= 19017 193
= 19016 1
* 233 1
* 2404 5
= 19694 1
+ 55 19011
+ 234 486
= 19697 19419
refl 19696
law 19699
subst 19698 55 1 5131 19700
spec 2407 1 19394
subst 19695 19696 19215 19701 19702
= 19016 64
refl 19647
law 19705
subst 19704 193 233 18266 19706
subst 19692 19693 19215 19703 19707
refl 19648
law 19709
subst 19691 19647 19215 19708 19710
subst 19652 19673 19653 19690 19711
subst 19652 19653 19485 19672 19712
refl 19649
law 19714
subst 19651 19648 19485 19713 19715
* 1 19017
= 19018 19717
s 193
= 9612 1
+ 233 51
+ 2404 51
= 19722 1
+ 51 2311
+ 51 1616
= 19725 233
refl 19724
law 19727
subst 19726 2311 233 18250 19728
spec 17654 51 18245
subst 19723 19724 19484 19729 19730
s 233
= 1 19722
+ 233 0
s 19734
+ 2404 0
s 19736
= 19737 193
add0 233
law 19739
refl 19735
law 19741
subst 19738 19734 233 19740 19742
addS 233 0
law 19744
subst 19723 19735 19732 19743 19745
refl 19721
law 19747
subst 19733 19721 19732 19746 19748
= 9612 193
refl 19719
law 19751
subst 19750 193 233 18266 19752
subst 19720 19732 19721 19749 19753
subst 19720 19721 19484 19731 19754
* 19719 19648
refl 19756
law 19757
subst 19718 19719 19484 19755 19758
subst 19019 19649 19486 19716 19759
subst 19019 19486 19027 19646 19760
subst 19019 19027 19030 19483 19761
subst 19014 193 5 19015 19762
mp 19007 19008 19763
intro 19764
mp 19004 1760 19765
intro 19766
gen 19767
mp 196 18997 19768
intro 19769
dne 19770
intro 19771
gen 19772
mp 494 18995 19773
intro 19774
spec 198 1 1760
= 0 1
imp 19777 89
imp 377 19778
spec 189 0 1760
spec 19779 1 19780
mp 377 19781 1760
subst 2232 1 0 1760 2252
mp 19777 19782 19783
intro 19784
mp 192 19776 19785
intro 19786
gen 19787
mp 485 19775 19788
intro 19789
imp 463 89
all 19791
= 14272 17
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 277 19797
imp 19798 89
imp 19799 89
all 19800
imp 19801 89
* 193 5
spec 447 19803 1760
spec 19802 17 19804
imp 287 89
all 19806
imp 19807 89
spec 19806 1 1760
imp 14279 287
* 527 1
+ 19811 5
= 19812 255
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 7219 19817
imp 19818 89
imp 19819 7228
all 19820
= 456 262
imp 19822 89
all 19823
imp 19824 89
imp 19825 89
imp 454 19826
imp 19827 89
imp 19828 7238
all 19829
all 19830
spec 476 112 1760
spec 19831 17 19832
spec 19821 5 19833
spec 19810 1 19834
mp 463 19835 1760
mp 472 19809 19836
intro 19837
mp 19808 1760 19838
intro 19839
gen 19840
mp 19792 19805 19841
intro 19842
dne 19843
gen 19844
gen 19845
gen 19846
mp 483 19790 19847
intro 19848
mp 462 1760 14406
intro 19850
dne 19851
mp 454 1760 19852
mp 460 1760 1760
intro 19854
intro 19855
mp 462 1760 19856
intro 19857
dne 19858
spec 607 1 1760
= 1 14419
subst 19861 456 127 1760 14427
subst 8848 456 465 14428 19862
mp 466 19860 19863
intro 19864
mp 609 1760 19865
intro 19866
gen 19867
mp 459 19859 19868
intro 19869
dne 19870
mp 469 19853 19871
intro 19872
intro 19873
gen 19874
gen 19875
gen 19876
gen 19877
mp 477 19849 19878
intro 19879
= 436 168
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
imp 434 19885
imp 19886 89
imp 19887 89
all 19888
imp 19889 89
imp 446 19890
all 19891
= 7 168
imp 19893 89
all 19894
imp 19895 89
+ 18998 5
= 19897 0
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 19896 19902
imp 19903 89
imp 19904 89
all 19905
imp 19906 89
ind 446
+ 58 0
= 19909 0
imp 19910 89
all 19911
imp 19912 89
imp 19913 89
imp 368 19914
imp 19915 89
spec 19905 0 1760
mp 368 1760 18183
* 193 0
+ 19919 0
= 19920 0
spec 19911 0 1760
* 6 0
+ 19923 0
= 19924 1
mul0 193
law 19926
add0 19919
law 19928
subst 19925 19919 0 19927 19929
mp 19921 19922 19930
intro 19931
mp 19913 19918 19932
intro 19933
mp 19916 19917 19934
intro 19935
mp 19907 19908 19936
+ 712 5
= 19938 249
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
imp 17275 19943
imp 19944 89
imp 19945 89
all 19946
imp 19947 89
mp 440 1760 1760
intro 19949
intro 19950
mp 442 1760 19951
intro 19952
dne 19953
+ 14465 5
= 19955 702
imp 19956 89
all 19957
imp 19958 89
imp 19959 89
imp 17366 19960
imp 19961 89
imp 19962 89
all 19963
imp 19964 89
= 6 249
imp 19966 89
= 9332 702
imp 19968 89
all 19969
imp 19970 89
+ 712 168
= 19972 249
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
imp 19971 19977
imp 19978 89
spec 19963 6 1760
imp 18217 89
= 9337 5
imp 19982 89
all 19983
imp 19984 89
imp 19981 19985
imp 6745 19986
spec 210 6 1760
spec 19987 249 19988
mp 13644 19989 1760
mp 19967 19990 1760
mp 19971 1760 19991
+ 435 6
= 19993 168
spec 19974 1 1760
+ 709 168
= 19996 1
s 436
s 14450
= 19999 193
refl 19998
law 20001
subst 20000 436 17 1760 20002
addS 435 5
law 20004
subst 19997 19998 168 20003 20005
mp 19994 19995 20006
intro 20007
mp 19976 19992 20008
intro 20009
mp 19979 19980 20010
intro 20011
mp 19965 1760 20012
intro 20013
+ 712 0
= 20015 249
imp 20016 89
all 20017
imp 20018 89
imp 20019 89
imp 15208 20020
imp 20021 89
spec 19963 0 1760
spec 368 112 1760
mp 15208 1760 20024
* 249 193
+ 20026 0
= 20027 168
spec 20017 193 1760
+ 14888 0
= 20030 1
+ 435 249
= 14733 1
+ 64 1
+ 64 168
= 20034 20035
= 1 702
= 1 168
refl 6
law 20039
subst 20038 6 249 1760 20040
refl 249
law 20042
subst 20037 249 6 20041 20043
+ 58 6
refl 20045
law 20046
subst 20036 6 249 20044 20047
subst 20033 19993 168 20006 20048
mulS 249 1
law 20050
add0 20026
law 20052
subst 20031 20026 20032 20051 20053
subst 20031 20032 168 20049 20054
mp 20028 20029 20055
intro 20056
mp 20019 20025 20057
intro 20058
mp 20022 20023 20059
intro 20060
mp 19965 1760 20061
intro 20062
mp 19967 20014 20063
intro 20064
dne 20065
mp 19965 1760 20066
intro 20067
gen 20068
mp 439 19954 20069
intro 20070
dne 20071
intro 20072
mp 442 1760 14623
intro 20074
dne 20075
mp 434 20073 20076
mp 19948 1760 20077
intro 20078
gen 20079
mp 445 1760 20080
intro 20081
dne 20082
intro 20083
gen 20084
mp 19892 19937 20085
gen 20086
mp 448 19880 20087
intro 20088
= 8 249
imp 20090 89
all 20091
imp 20092 89
imp 20093 416
imp 377 20094
all 20095
imp 20096 420
imp 20097 89
imp 20098 89
imp 377 20099
imp 20100 89
imp 20101 89
all 20102
imp 20103 89
imp 428 20104
all 20105
= 8 0
imp 20107 89
all 20108
imp 20109 89
imp 20110 416
imp 377 20111
all 20112
imp 20113 200
imp 20114 89
imp 20115 89
imp 377 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
ind 428
= 59 168
imp 20123 89
all 20124
imp 20125 89
imp 20110 20126
imp 377 20127
all 20128
imp 102 89
imp 20129 20130
imp 20131 89
imp 20132 89
imp 368 20133
imp 20134 89
spec 20119 193 1760
= 233 0
imp 20137 89
all 20138
imp 20139 89
spec 181 0 1760
imp 108 377
imp 373 20142
all 20143
spec 125 51 1760
spec 20144 1 20145
spec 20143 0 20146
mp 377 20147 1760
mp 20110 20148 1760
mp 20140 20141 20149
intro 20150
dne 20151
intro 20152
intro 20153
gen 20154
mp 20129 1760 20155
mp 102 20156 14254
intro 20157
mp 20132 19918 20158
intro 20159
mp 20135 20136 20160
intro 20161
mp 20121 20122 20162
= 8 702
imp 20164 89
all 20165
imp 20166 89
imp 20167 416
imp 377 20168
all 20169
imp 764 89
imp 20170 20171
imp 20172 89
imp 20173 89
imp 377 20174
imp 20175 89
imp 20176 89
all 20177
imp 20178 89
* 5 168
= 233 20180
imp 20181 89
all 20182
imp 20183 89
* 17 249
= 59 20185
imp 20186 89
all 20187
imp 20188 89
imp 20093 20189
imp 377 20190
all 20191
= 113 20180
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 20192 20197
imp 20198 89
imp 20199 89
imp 20184 20200
imp 20201 89
spec 20177 19461 1760
= 233 168
imp 20204 89
all 20205
imp 20206 89
spec 384 1 1760
spec 383 6 20208
mp 377 20209 1760
spec 368 5 1760
mp 20207 20210 20211
mp 20184 1760 20212
imp 20038 89
= 70 112
imp 20215 89
all 20216
imp 20217 89
= 70 148
imp 20219 89
all 20220
imp 20221 89
imp 20218 20222
spec 397 1 1760
spec 396 5 20224
spec 20223 168 20225
imp 510 562
imp 377 20227
spec 20228 1 1760
mp 377 20229 1760
spec 399 17 17489
spec 209 168 14985
mp 20093 20232 1760
mp 20214 20233 1760
mp 434 20231 20234
mp 412 20230 20235
mp 416 20226 20236
mp 20189 1760 20237
intro 20238
= 64 20180
spec 20187 5 1760
= 8995 20185
subst 2232 1 168 1760 2252
* 1 249
= 435 20244
spec 66 168 1760
spec 20245 5 20246
subst 20242 168 1 20243 20247
mp 20240 20241 20248
intro 20249
mp 20189 1760 20250
intro 20251
mp 20214 20239 20252
intro 20253
dne 20254
intro 20255
intro 20256
gen 20257
mp 20192 1760 20258
= 8 20180
imp 20260 89
all 20261
imp 20262 89
spec 13446 1 13447
spec 15150 19461 20264
mp 121 20265 1760
spec 407 1 1760
spec 406 6 20267
mp 20207 20268 20211
mp 20263 20266 20269
mp 20196 20259 20270
intro 20271
mp 20199 20213 20272
intro 20273
mp 20202 20203 20274
intro 20275
intro 20276
mp 121 1760 1760
intro 20278
intro 20279
mp 421 1760 20280
intro 20281
dne 20282
mp 121 20277 20283
intro 20284
mp 419 1760 1760
intro 20286
intro 20287
mp 421 1760 20288
intro 20289
dne 20290
mp 419 20285 20291
intro 20292
mp 422 1760 1760
intro 20294
intro 20295
mp 424 1760 20296
intro 20297
dne 20298
mp 422 20293 20299
intro 20300
mp 424 1760 13601
intro 20302
dne 20303
mp 377 20301 20304
intro 20305
mp 425 20306 1760
mp 20179 1760 20307
intro 20308
gen 20309
mp 427 1760 20310
intro 20311
dne 20312
intro 20313
gen 20314
mp 20106 20163 20315
gen 20316
mp 430 20089 20317
intro 20318
+ 15663 1
= 20320 69
imp 20321 89
all 20322
imp 20323 89
= 25 15663
imp 20325 89
all 20326
imp 20327 89
= 113 16471
imp 20329 89
all 20330
imp 20331 89
+ 16471 1
= 20333 5
imp 20334 89
all 20335
imp 20336 89
imp 20337 121
imp 20332 20338
spec 15151 15660 15152
spec 20339 59 20340
= 5 15660
spec 14992 15660 14993
= 1 15663
refl 15660
law 20345
subst 20344 15660 5 15686 20346
mp 20342 20343 20347
mp 20328 20341 20348
= 20333 148
imp 20350 89
all 20351
imp 20352 89
imp 377 20353
imp 17297 20354
= 147 4412
imp 20356 89
all 20357
imp 20358 89
imp 108 20359
imp 15200 20360
all 20361
= 5078 112
imp 20363 89
all 20364
imp 20365 89
+ 1737 1
= 20367 148
imp 20368 89
all 20369
imp 20370 89
imp 108 20371
imp 20366 20372
all 20373
all 20374
spec 157 5 1760
spec 20375 5 20376
spec 20362 51 20377
spec 20355 1 20378
mp 13636 20379 13638
mp 377 20380 1760
mp 20324 20349 20381
intro 20382
gen 20383
gen 20384
mp 408 20319 20385
intro 20386
+ 18219 1
= 20388 1616
imp 20389 89
all 20390
imp 20391 89
= 5791 18
imp 20393 89
all 20394
imp 20395 89
imp 20396 15148
all 20397
spec 166 5 1760
spec 20398 1 20399
spec 164 51 20400
= 169 1616
imp 20402 89
all 20403
imp 20404 89
= 20388 168
imp 20406 89
all 20407
imp 20408 89
+ 16628 1
= 20410 249
imp 20411 89
all 20412
imp 20413 89
= 20410 5
imp 20415 89
all 20416
imp 20417 89
imp 6745 20418
imp 20414 20419
+ 15831 1
= 20421 17
imp 20422 89
all 20423
imp 20424 89
= 20421 5
imp 20426 89
all 20427
imp 20428 89
imp 108 20429
imp 20425 20430
all 20431
spec 125 1616 1760
spec 20432 6 20433
spec 20420 2311 20434
= 1616 6
imp 18221 20418
spec 110 1616 1760
spec 20437 6 20438
subst 20038 6 2404 18238 20040
subst 18221 2404 6 20440 18218
mp 20436 20439 20441
mp 20409 20435 20442
= 7 1616
imp 20444 89
all 20445
imp 20446 89
= 250 168
imp 20448 89
all 20449
imp 20450 89
imp 186 6745
imp 20451 20452
spec 6758 193 6759
spec 20453 2311 20454
mp 173 20455 1760
= 193 2311
imp 18248 186
spec 110 193 1760
spec 20458 2311 20459
subst 18251 2311 233 18250 18264
subst 18248 233 2311 20461 18266
mp 20457 20460 20462
mp 20447 20456 20463
mp 20405 20443 20464
mp 20392 20401 20465
intro 20466
gen 20467
gen 20468
mp 401 20387 20469
intro 20470
= 16142 495
imp 20472 89
all 20473
imp 20474 89
* 112 64
= 20476 69
spec 20473 64 1760
* 127 16291
= 20479 1
* 386 5
* 4412 17
= 20482 8995
refl 20481
law 20484
subst 20483 386 17 1760 20485
= 1 20482
spec 16983 1 16984
spec 4415 5 20488
subst 20487 20481 20476 20489 20485
subst 20480 20481 69 20486 20490
mp 20477 20478 20491
intro 20492
mp 20475 1760 20493
intro 20494
gen 20495
mp 389 1760 20496
intro 20497
dne 20498
intro 20499
gen 20500
gen 20501
gen 20502
mp 398 20471 20503
intro 20504
+ 9917 1
= 20506 69
imp 20507 89
all 20508
imp 20509 89
= 233 9917
imp 20511 89
all 20512
imp 20513 89
= 20506 5
imp 20515 89
all 20516
imp 20517 89
imp 20518 377
imp 20514 20519
spec 20144 9917 20145
spec 20520 59 20521
= 51 9917
= 51 1
imp 20524 377
spec 110 51 1760
spec 20525 9917 20526
= 1 9917
refl 9917
law 20529
subst 20528 9917 51 9983 20530
mp 20523 20527 20531
mp 20514 20522 20532
= 20506 148
imp 20534 89
all 20535
imp 20536 89
imp 377 20537
imp 636 20538
= 15219 4412
imp 20540 89
all 20541
imp 20542 89
imp 108 20543
imp 506 20544
all 20545
spec 15234 5 15235
spec 20546 51 20547
spec 20539 1 20548
mp 373 20549 1760
mp 377 20550 1760
mp 20510 20533 20551
intro 20552
intro 20553
gen 20554
gen 20555
mp 385 20505 20556
intro 20557
imp 97 368
spec 175 0 1760
spec 20559 1 20560
mp 97 20561 17257
gen 20562
mp 369 20558 20563
intro 20564
= 51 225
imp 20566 89
all 20567
imp 20568 89
imp 20569 89
imp 223 20570
imp 20571 89
= 51 264
imp 20573 89
all 20574
imp 20575 89
imp 20576 89
imp 261 20577
imp 20578 89
+ 4403 2202
s 20580
+ 20581 1
= 20582 297
imp 20583 89
all 20584
imp 20585 89
+ 302 20580
= 51 20587
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
imp 20586 20592
imp 20593 89
+ 17 1557
s 20595
+ 20596 1
= 20597 316
imp 20598 89
all 20599
imp 20600 89
+ 321 20595
= 278 20602
imp 20603 89
all 20604
imp 20605 89
imp 20606 89
imp 20601 20607
imp 20608 89
imp 20609 89
imp 20594 20610
imp 20611 89
imp 287 20612
imp 20579 20613
imp 254 20614
all 20615
all 20616
all 20617
imp 20572 339
imp 20619 89
imp 20620 89
imp 20618 20621
imp 20622 89
imp 20623 89
imp 248 20624
imp 20625 89
imp 20626 89
imp 20572 20627
imp 20628 89
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
all 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
spec 360 51 1760
* 249 51
s 20640
= 169 20641
imp 20642 89
all 20643
imp 20644 89
* 1 20641
+ 20646 17
= 51 20647
imp 20648 89
all 20649
imp 20650 89
imp 20651 89
imp 20645 20652
imp 20653 89
+ 15577 16120
s 20655
+ 20656 1
* 295 51
s 20658
= 20657 20659
imp 20660 89
all 20661
imp 20662 89
* 1 20659
+ 20664 20655
= 51 20665
imp 20666 89
all 20667
imp 20668 89
imp 20669 89
imp 20663 20670
imp 20671 89
+ 17 1131
s 20673
+ 20674 1
= 20675 316
imp 20676 89
all 20677
imp 20678 89
+ 321 20673
= 278 20680
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 20679 20685
imp 20686 89
imp 20687 89
imp 20672 20688
imp 20689 89
imp 287 20690
imp 20654 20691
imp 254 20692
all 20693
all 20694
all 20695
imp 9931 339
imp 20697 89
imp 20698 89
imp 20696 20699
imp 20700 89
imp 20701 89
imp 248 20702
imp 20703 89
imp 20704 89
imp 9931 20705
imp 20706 89
imp 20707 89
all 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
spec 20636 51 1760
= 0 241
imp 20715 89
all 20716
imp 20717 89
imp 20718 89
imp 239 20719
imp 20720 89
= 0 280
imp 20722 89
all 20723
imp 20724 89
imp 20725 89
imp 277 20726
imp 20727 89
+ 15515 2205
s 20729
+ 20730 1
= 20731 20659
imp 20732 89
all 20733
imp 20734 89
+ 20664 20729
= 51 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20735 20741
imp 20742 89
+ 17 1307
s 20744
+ 20745 1
= 20746 316
imp 20747 89
all 20748
imp 20749 89
+ 321 20744
= 0 20751
imp 20752 89
all 20753
imp 20754 89
imp 20755 89
imp 20750 20756
imp 20757 89
imp 20758 89
imp 20743 20759
imp 20760 89
imp 20728 20761
imp 20654 20762
imp 254 20763
all 20764
all 20765
all 20766
imp 20721 89
imp 9931 20768
imp 20769 89
imp 20770 89
imp 20767 20771
imp 20772 89
imp 20773 89
imp 20721 20774
imp 20775 89
imp 20776 89
imp 9931 20777
imp 20778 89
imp 20779 89
all 20780
imp 20781 89
spec 20711 0 1760
= 233 9918
imp 20784 89
all 20785
imp 20786 89
+ 9923 0
= 0 20788
imp 20789 89
all 20790
imp 20791 89
imp 20792 89
imp 20787 20793
imp 20794 89
= 7 20641
imp 20796 89
all 20797
imp 20798 89
+ 20646 5
= 0 20800
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
imp 20799 20805
imp 20806 89
+ 17021 4412
s 20808
+ 20809 1
= 20810 20659
imp 20811 89
all 20812
imp 20813 89
+ 20664 20808
= 51 20815
imp 20816 89
all 20817
imp 20818 89
imp 20819 89
imp 20814 20820
imp 20821 89
+ 17 1095
s 20823
+ 20824 1
= 20825 20659
imp 20826 89
all 20827
imp 20828 89
+ 20664 20823
= 0 20830
imp 20831 89
all 20832
imp 20833 89
imp 20834 89
imp 20829 20835
imp 20836 89
imp 20837 89
imp 20822 20838
imp 20839 89
imp 20807 20840
imp 20654 20841
imp 254 20842
all 20843
all 20844
all 20845
imp 20795 89
imp 9931 20847
imp 20848 89
imp 20849 89
imp 20846 20850
imp 20851 89
imp 20852 89
imp 20795 20853
imp 20854 89
imp 20855 89
imp 9931 20856
imp 20857 89
spec 20780 51 1760
= 2378 9918
spec 20785 51 1760
mp 20860 20861 9988
intro 20862
mp 20787 1760 20863
+ 10002 0
= 0 20865
spec 20790 0 1760
= 1 20865
= 20865 1
+ 0 0
add0 0
law 20871
= 20865 9992
refl 20865
law 20874
subst 20873 10002 0 10016 20875
subst 20869 20870 0 20872 20876
subst 20868 20865 0 20877 20875
mp 20866 20867 20878
intro 20879
mp 20792 20864 20880
intro 20881
mp 20795 1760 20882
= 250 112
imp 20884 89
all 20885
imp 20886 89
spec 181 17 1760
= 2 112
imp 20889 89
all 20890
imp 20891 89
= 703 0
imp 20893 89
all 20894
imp 20895 89
imp 97 6755
imp 20896 20897
spec 8091 0 8092
spec 20898 17 20899
mp 254 20900 1760
spec 97 17 1760
mp 20892 20901 20902
mp 20887 20888 20903
intro 20904
dne 20905
intro 20906
intro 20907
intro 20908
gen 20909
gen 20910
gen 20911
mp 20846 1760 20912
mp 20795 10026 20882
intro 20914
mp 20849 20913 20915
intro 20916
mp 20852 20883 20917
intro 20918
mp 20855 10026 20919
intro 20920
mp 20858 20859 20921
intro 20922
mp 20782 20783 20923
intro 20924
mp 20713 20714 20925
intro 20926
mp 20638 20639 20927
intro 20928
gen 20929
gen 20930
mp 364 20565 20931
intro 20932
spec 6758 1 6759
spec 17251 5 20934
spec 9594 1 9595
mp 108 20936 1760
mp 187 20937 1760
mp 186 20935 20938
mp 204 20939 1760
mp 10030 10031 20940
intro 20941
dne 20942
intro 20943
intro 20944
gen 20945
gen 20946
mp 215 20933 20947
intro 20948
mp 192 19776 1760
= 703 112
imp 20951 89
all 20952
imp 20953 89
spec 20952 1 1760
+ 702 5
= 20956 1
= 1 133
refl 135
law 20959
subst 20958 135 17 1760 20960
subst 2009 17 135 20961 2200
= 20956 128
+ 51 4584
+ 112 193
+ 127 6
= 1 20966
= 20966 1
+ 112 233
+ 127 2404
= 20970 1
+ 51 113
+ 51 5790
= 20973 233
spec 4707 1 4708
refl 20972
law 20976
subst 20974 113 4584 20975 20977
+ 127 233
+ 51 128
= 20979 20980
spec 5081 51 5082
spec 20981 1 20982
subst 20971 20972 20964 20978 20983
= 20966 128
refl 20965
law 20986
subst 20985 193 233 18266 20987
subst 20968 20969 20964 20984 20988
subst 20967 20965 20964 20989 20987
+ 16426 1
+ 15809 5
= 20992 1
+ 15809 1
= 20994 20980
spec 17655 112 17656
spec 20995 1 20996
subst 20993 20972 20964 20978 20997
= 20956 13
refl 250
law 21000
subst 20999 249 16426 16646 21001
subst 20957 20991 20964 20998 21002
subst 20957 20964 20965 20990 21003
subst 20963 193 5 19015 21004
subst 20957 135 17 20962 21005
mp 17246 20955 21006
intro 21007
mp 20954 1760 21008
intro 21009
gen 21010
mp 196 20950 21011
intro 21012
dne 21013
mp 17249 1760 21014
intro 21015
= 112 113
= 1 16632
refl 18224
law 21019
subst 21018 18224 17 18635 21020
subst 21017 0 1 19783 21021
subst 8654 25 5 1760 21022
mp 37 1760 21023
intro 21024
dne 21025
mp 17249 1760 21026
intro 21027
mp 192 21016 21028
intro 21029
dne 21030
mp 17249 1760 21031
intro 21032
gen 21033
mp 107 1760 21034
intro 21035
dne 21036
intro 21037
intro 21038
gen 21039
gen 21040
mp 211 20949 21041
intro 21042
imp 186 89
= 8 168
imp 21045 89
all 21046
imp 21047 89
imp 21044 21048
all 21049
imp 206 21050
all 21051
imp 97 89
imp 21053 20110
all 21054
ind 206
mp 97 1760 17257
intro 21057
dne 21058
intro 21059
gen 21060
mp 21055 21056 21061
= 25 249
imp 21063 89
all 21064
imp 21065 89
spec 175 1 1760
spec 174 17 21067
imp 20171 510
spec 21069 1 1760
imp 764 12282
spec 175 17 1760
spec 21071 1 21072
mp 121 21073 1760
subst 6755 193 5 19015 21074
mp 17249 1760 21075
intro 21076
mp 420 21070 21077
mp 412 21068 21078
subst 20167 193 5 19015 21079
mp 21066 1760 21080
intro 21081
gen 21082
mp 196 20950 21083
intro 21084
dne 21085
mp 21048 1760 21086
intro 21087
spec 97 6 1760
subst 20093 0 1 19783 21089
mp 21048 1760 21090
intro 21091
mp 192 21088 21092
intro 21093
dne 21094
intro 21095
gen 21096
intro 21097
gen 21098
mp 21052 21062 21099
mp 207 21043 21100
intro 21101
= 193 0
imp 21103 89
= 6 193
imp 21105 89
all 21106
imp 21107 89
imp 21104 21108
imp 198 21109
all 21110
= 0 0
imp 21112 89
= 0 193
imp 21114 89
all 21115
imp 21116 89
imp 21113 21117
ind 198
refl 0
law 21120
mp 21112 1760 21121
intro 21122
dne 21123
intro 21124
mp 21118 21119 21125
= 193 193
spec 21106 1 1760
refl 193
law 21129
mp 21127 21128 21130
intro 21131
intro 21132
intro 21133
gen 21134
mp 21111 21126 21135
mp 199 21102 21136
intro 21137
mp 186 20935 1760
spec 110 1 1760
spec 109 5 21140
subst 2212 5 1 1760 2220
mp 2232 21141 21142
mp 204 21139 21143
mp 10030 10031 21144
intro 21145
intro 21146
gen 21147
gen 21148
mp 190 21138 21149
intro 21150
nz 1
law 21152
+ 5 193
= 21154 18222
+ 1 6
= 21156 9992
= 6 0
imp 21157 21158
+ 1 168
= 21160 13
= 168 5
imp 21161 21162
all 21163
spec 46 193 1760
spec 21164 0 21165
spec 21159 5 21166
+ 17 6
= 21168 1
= 1 18224
refl 18222
law 21171
subst 21170 18222 5 18228 21172
subst 18201 5 18222 21173 1760
+ 17 2404
= 21175 1
+ 17 233
= 21177 18211
spec 5398 51 5399
spec 21178 1 21179
subst 21176 17105 18198 18209 21180
= 21168 25
refl 21154
law 21183
subst 21182 193 233 18266 21184
subst 21169 17104 18198 21181 21185
subst 21169 18198 7 18243 21186
subst 21169 7 18222 21174 21187
mp 21155 21167 21188
mp 21103 21153 21189
mp 89 1760 21190
intro 21191
gen 21192
mp 179 1760 21193
intro 21194
dne 21195
intro 21196
gen 21197
mp 182 21151 21198
intro 21199
spec 20449 1 1760
+ 249 5
= 21202 193
= 1 135
refl 25
law 21205
subst 21204 25 5 1760 21206
subst 2212 5 25 21207 2220
= 21202 1
+ 51 42
s 25
s 135
= 1 21212
= 21212 1
+ 42 51
+ 5 112
+ 21216 51
= 21217 1
+ 1 18202
spec 17106 17 17108
+ 1 18219
+ 5 16628
= 21222 8
refl 21221
law 21224
subst 21223 18219 18202 18630 21225
+ 21216 1
= 21227 5396
spec 22 17 15609
spec 21228 51 21229
subst 21218 21221 21219 21226 21230
subst 21218 21219 21210 21220 21231
s 42
= 1 21217
+ 42 0
s 21235
+ 21216 0
s 21237
= 21238 193
add0 42
law 21240
refl 21236
law 21242
subst 21239 21235 42 21241 21243
addS 42 0
law 21245
subst 21218 21236 21233 21244 21246
refl 21215
law 21248
subst 21234 21215 21233 21247 21249
= 21212 193
spec 13453 1 13454
refl 21211
law 21253
subst 21251 25 42 21252 21254
subst 21214 21233 21215 21250 21255
subst 21214 21215 21210 21232 21256
subst 21213 21211 21210 21257 21254
+ 16426 5
= 21259 1
+ 51 135
= 21261 233
refl 18211
law 21263
subst 21262 25 42 21252 21264
= 20991 20972
spec 17655 17 17656
spec 21266 1 21267
subst 21260 18211 21210 21265 21268
= 21202 13
refl 169
law 21271
subst 21270 168 18202 18645 21272
subst 21209 18210 21210 21269 21273
subst 21209 21210 21211 21258 21274
subst 21203 25 5 21208 21275
mp 170 21201 21276
intro 21277
mp 20451 1760 21278
intro 21279
gen 21280
mp 107 1760 21281
intro 21282
dne 21283
intro 21284
gen 21285
gen 21286
mp 176 21200 21287
intro 21288
spec 130 1 1760
+ 113 5
= 21291 18
= 5791 113
= 5790 112
imp 21293 21294
= 13122 8
= 13121 5
imp 21296 21297
all 21298
spec 40 113 1760
spec 21299 17 21300
spec 21295 5 21301
+ 5790 17
= 21303 1
+ 1 21216
+ 133 5
= 1 21306
= 21306 1
+ 17 127
+ 21309 5
= 21310 1
+ 5 4584
spec 32 112 15921
+ 17 5790
= 21314 25
refl 5396
law 21316
subst 21315 113 4584 20975 21317
+ 21309 1
+ 17 128
= 21319 21320
spec 5444 112 5445
spec 21321 1 21322
subst 21311 5396 21312 21318 21323
subst 21311 21312 21305 21313 21324
= 21306 13
spec 4707 5 4708
refl 159
law 21328
subst 21326 135 21216 21327 21329
subst 21308 21227 21305 21325 21330
subst 21307 159 21305 21331 21329
+ 4584 5
+ 5 127
+ 21334 17
= 21335 1
+ 1 135
+ 5 133
= 21338 8
refl 21337
law 21340
subst 21339 135 21216 21327 21341
+ 21334 1
= 21343 4360
spec 22 112 15609
spec 21344 5 21345
subst 21336 21337 21305 21342 21346
= 21303 42
refl 21291
law 21349
subst 21348 113 4584 20975 21350
subst 21304 21333 21305 21347 21351
subst 21304 21305 159 21332 21352
subst 21304 159 18 1760 21353
mp 21292 21302 21354
mp 114 21290 21355
intro 21356
mp 132 1760 21357
intro 21358
gen 21359
mp 162 1760 21360
intro 21361
dne 21362
intro 21363
gen 21364
gen 21365
gen 21366
mp 167 21289 21367
intro 21368
+ 2002 1
= 21370 146
imp 21371 89
all 21372
imp 21373 89
+ 2341 1
= 21375 2002
imp 21376 89
all 21377
imp 21378 89
+ 9947 16142
+ 2002 21380
= 21381 146
spec 21377 21380 1760
+ 9179 64
+ 2341 21384
= 21385 1603
= 1 15459
refl 618
law 21388
subst 21387 618 127 1760 21389
subst 3909 127 618 21390 3911
* 15459 5
+ 9179 21392
+ 2341 21393
* 15459 1
= 21394 21395
= 1 5790
refl 113
law 21398
subst 21397 113 17 1760 21399
subst 2009 17 113 21400 2200
= 21394 1
+ 9947 1169
+ 6501 21403
+ 64 21404
* 618 113
* 15459 5790
= 1 21407
= 21407 1
+ 5 278
* 21410 4584
+ 17 255
* 21412 21334
= 21413 1
+ 64 9947
+ 6501 1169
+ 21415 21416
+ 16291 9179
+ 1307 2345
+ 21418 21419
= 21420 1
+ 9947 21416
+ 64 21422
+ 9179 21419
+ 16291 21424
= 21425 16308
+ 9179 15540
+ 1307 17640
= 21427 21428
spec 18689 6501 18690
spec 21429 1169 21430
refl 21423
law 21432
subst 21426 21422 21404 21431 21433
+ 21418 1
+ 16291 17640
= 21435 21436
spec 16417 9947 16418
spec 21437 21416 21438
subst 21421 21423 21405 21434 21439
* 5 4584
* 278 4584
+ 21441 21442
* 17 21334
* 255 21334
+ 21444 21445
= 21446 1
+ 21415 21442
+ 21418 21445
= 21449 21435
= 21445 1
+ 1505 2002
+ 16120 2341
= 21453 1
+ 6501 2002
+ 1307 2341
= 21456 15540
refl 21455
law 21458
subst 21457 2002 1169 2352 21459
= 21453 2356
refl 21452
law 21462
subst 21461 1505 6501 16126 21463
subst 21454 21455 21416 21460 21464
* 255 8
+ 16120 2349
= 21466 21467
* 262 8
+ 2202 2367
= 21469 21470
all 21471
spec 74 278 1760
spec 21472 1 21473
spec 21468 112 21474
subst 21451 21452 21416 21465 21475
refl 21448
law 21477
subst 21450 21442 21416 21476 21478
+ 1 21445
= 21446 21480
= 21444 1
+ 59 9947
+ 69 9179
= 21484 18509
refl 21483
law 21486
subst 21485 59 64 17700 21487
spec 15677 1 15678
spec 72 112 21489
subst 21482 21483 21415 21488 21490
refl 21443
law 21492
subst 21481 21441 21415 21491 21493
subst 21447 21448 21417 21479 21494
* 21412 1
+ 70 2349
= 21496 21497
* 135 1
+ 386 59
= 21499 21500
all 21501
spec 80 5 1760
spec 21502 278 21503
spec 21498 4584 21504
subst 21414 21443 21417 21495 21505
subst 21414 21417 21405 21440 21506
* 21410 113
* 21412 5790
= 21509 21496
refl 21508
law 21511
subst 21510 113 4584 20975 21512
* 1 5790
= 21407 21514
spec 15771 5 15772
refl 21406
law 21517
subst 21515 618 21410 21516 21518
subst 21409 21508 21411 21513 21519
subst 21409 21411 21405 21507 21520
subst 21408 21406 21405 21521 21518
+ 6501 9947
+ 64 21523
+ 1169 21524
+ 1307 9179
+ 16291 21526
+ 2345 21527
= 21528 1
+ 1169 21523
+ 64 21530
+ 2345 21526
+ 16291 21532
= 21533 16308
= 21532 1
+ 1169 9947
+ 6501 21536
+ 2345 9179
+ 1307 21538
= 21539 15540
+ 1 2345
= 2347 21541
spec 15 1169 1760
spec 21542 9947 21543
refl 21537
law 21545
subst 21540 21536 21403 21544 21546
+ 2345 15540
+ 1307 2347
= 21548 21549
+ 9115 8
+ 9115 1
+ 5 21552
= 21551 21553
all 21554
spec 34 1169 1760
spec 21555 6501 21556
spec 21550 9947 21557
subst 21535 21537 21404 21547 21558
refl 21531
law 21560
subst 21534 21530 21404 21559 21561
+ 2345 16308
+ 16291 2347
= 21563 21564
spec 21555 64 21556
spec 21565 21523 21566
subst 21529 21531 21405 21562 21567
* 618 1
+ 9947 21569
+ 1169 21570
+ 2345 21393
= 21572 2347
= 21393 1
+ 64 6501
+ 9947 21575
+ 16291 1307
+ 9179 21577
= 21578 1
+ 9947 6501
+ 64 21580
+ 9179 1307
+ 16291 21582
= 21583 16308
spec 18510 6501 18511
refl 21581
law 21586
subst 21584 21580 21523 21585 21587
+ 9179 16308
= 21589 21436
spec 18689 64 18690
spec 21590 6501 21591
subst 21579 21581 21524 21588 21592
= 21393 17640
= 21392 1
* 21410 1
* 21412 5
= 21597 1
+ 59 1505
+ 69 16120
= 21600 1
+ 64 1505
+ 16291 16120
= 21603 16308
refl 21602
law 21605
subst 21604 1505 6501 16126 21606
= 21600 16130
refl 21599
law 21609
subst 21608 59 64 17700 21610
subst 21601 21602 21575 21607 21611
spec 21498 1 21504
subst 21598 21599 21575 21612 21613
= 21392 64
refl 21569
law 21616
subst 21615 618 21410 21516 21617
subst 21595 21596 21575 21614 21618
refl 21570
law 21620
subst 21594 21569 21575 21619 21621
subst 21574 21576 21524 21593 21622
refl 21571
law 21624
subst 21573 21570 21524 21623 21625
+ 1 21393
= 21394 21627
+ 2002 21570
refl 21629
law 21630
subst 21628 2002 1169 2352 21631
subst 21402 21571 21525 21626 21632
subst 21402 21525 21405 21568 21633
subst 21402 21405 21406 21522 21634
subst 21396 113 17 21401 21635
subst 21386 618 127 21391 21636
mp 21382 21383 21637
intro 21638
mp 21379 1760 21639
intro 21640
gen 21641
mp 116 1760 21642
intro 21643
dne 21644
mp 21374 1760 21645
intro 21646
gen 21647
mp 131 1760 21648
intro 21649
dne 21650
intro 21651
intro 21652
gen 21653
gen 21654
gen 21655
gen 21656
mp 158 21369 21657
intro 21658
+ 278 112
+ 21660 1
= 21661 133
imp 21662 89
all 21663
imp 21664 89
+ 255 127
+ 21666 1
= 21667 21660
imp 21668 89
all 21669
imp 21670 89
+ 21660 8
= 21672 133
spec 21669 8 1760
+ 21666 18
= 21675 4584
+ 15459 1
= 21675 21677
= 21675 1
+ 112 278
+ 5 21680
+ 1 21681
+ 618 113
+ 15459 5790
= 1 21684
= 21684 1
+ 21410 4584
+ 21412 21334
= 21688 1
+ 1 21680
+ 5 21690
spec 32 21680 15921
+ 278 4584
+ 5 21693
+ 255 21334
+ 17 21695
= 21696 25
= 21695 1
+ 1 21660
+ 5 21666
= 21700 8
spec 15771 112 15772
refl 21699
law 21703
subst 21701 21660 21680 21702 21704
+ 255 8
+ 5 2389
= 21706 21707
+ 262 8
+ 5 6728
= 21709 21710
all 21711
spec 34 278 1760
spec 21712 1 21713
spec 21708 112 21714
subst 21698 21699 21690 21705 21715
refl 21694
law 21717
subst 21697 21693 21690 21716 21718
+ 21412 1
+ 17 2389
= 21720 21721
spec 5444 278 5445
spec 21722 4584 21723
subst 21689 21694 21691 21719 21724
subst 21689 21691 21682 21692 21725
+ 21410 113
+ 21412 5790
= 21728 21720
refl 21727
law 21730
subst 21729 113 4584 20975 21731
+ 1 5790
= 21684 21733
refl 21683
law 21735
subst 21734 618 21410 21516 21736
subst 21686 21727 21687 21732 21737
subst 21686 21687 21682 21726 21738
subst 21685 21683 21682 21739 21736
+ 21680 13
+ 127 255
+ 21742 15618
= 21743 1
+ 1 21410
+ 112 21745
+ 5 21412
+ 127 21747
= 21748 1
+ 112 21410
+ 1 21750
+ 127 21412
+ 5 21752
= 21753 8
+ 127 25
= 21755 21320
spec 5081 5 5082
spec 21756 278 21757
refl 21751
law 21759
subst 21754 21750 21681 21758 21760
spec 4361 21410 5083
subst 21749 21751 21682 21761 21762
+ 278 13
+ 112 21764
+ 255 15618
+ 127 21766
= 21767 128
= 21766 1
+ 1 618
+ 5 15459
= 21771 8
refl 21770
law 21773
subst 21772 618 21410 21516 21774
spec 21708 5 21714
subst 21769 21770 21745 21775 21776
refl 21765
law 21778
subst 21768 21764 21745 21777 21779
+ 21742 1
+ 127 2389
= 21781 21782
+ 618 1
= 21784 5077
all 21785
spec 23 112 1760
spec 21786 278 21787
spec 21783 13 21788
subst 21744 21765 21746 21780 21789
subst 21744 21746 21682 21763 21790
+ 21680 8
+ 21742 18
= 21793 21781
refl 21792
law 21795
subst 21794 8 13 15867 21796
+ 1 18
= 21675 21798
refl 21672
law 21800
subst 21799 21660 21680 21702 21801
subst 21679 21792 21741 21797 21802
subst 21679 21741 21682 21791 21803
subst 21679 21682 21683 21740 21804
subst 21678 113 17 21401 21805
subst 21676 618 127 21391 21806
mp 21673 21674 21807
intro 21808
mp 21671 1760 21809
intro 21810
gen 21811
mp 116 1760 21812
intro 21813
dne 21814
mp 21665 1760 21815
intro 21816
gen 21817
mp 131 1760 21818
intro 21819
dne 21820
intro 21821
intro 21822
gen 21823
gen 21824
gen 21825
gen 21826
mp 145 21659 21827
intro 21828
= 4359 17
spec 20364 8 1760
+ 278 18
= 21832 1
= 21832 13
= 1 13121
subst 21835 5790 112 1760 13263
refl 112
law 21837
subst 17444 112 5790 21836 21838
+ 1 21334
+ 13121 5
= 1 21841
= 21841 1
+ 13450 5
= 21844 1
+ 5 4706
spec 32 127 15921
+ 17 618
= 21848 25
spec 15832 1 15833
refl 4360
law 21851
subst 21849 128 4706 21850 21852
+ 13450 1
+ 17 5078
= 21854 21855
spec 5444 127 5445
spec 21856 1 21857
subst 21845 4360 21846 21853 21858
subst 21845 21846 21840 21847 21859
= 21841 13
spec 15832 5 15833
refl 5791
law 21863
subst 21861 5790 21334 21862 21864
subst 21843 21343 21840 21860 21865
subst 21842 5791 21840 21866 21864
+ 127 13
+ 278 15618
= 21869 1
+ 5 13121
= 21871 8
refl 21733
law 21873
subst 21872 5790 21334 21862 21874
all 21708
spec 34 127 1760
spec 21876 1 21877
spec 5080 5 21878
subst 21870 21733 21840 21875 21879
= 21832 5078
refl 4359
law 21882
subst 21881 8 13 15867 21883
subst 21833 21868 21840 21880 21884
subst 21833 21840 5791 21867 21885
subst 21834 5790 112 21839 21886
subst 21833 113 17 21401 21887
mp 21830 21831 21888
intro 21889
mp 20366 1760 21890
intro 21891
gen 21892
mp 116 1760 21893
intro 21894
dne 21895
mp 15148 1760 21896
intro 21897
gen 21898
mp 116 1760 21899
intro 21900
dne 21901
intro 21902
intro 21903
gen 21904
gen 21905
gen 21906
mp 126 21829 21907
intro 21908
= 18222 1
spec 106 0 1760
= 18224 1
subst 21912 5 1 1760 18228
mp 21910 21911 21913
intro 21914
intro 21915
gen 21916
gen 21917
mp 111 21909 21918
intro 21919
= 2311 193
spec 100 51 1760
= 1 6
subst 21923 193 233 18266 21130
subst 18252 233 193 21924 18250
mp 21921 21922 21925
intro 21926
gen 21927
mp 103 21920 21928
intro 21929
spec 95 1 1760
spec 3 1 1760
mp 3 21931 21932
intro 21933
gen 21934
mp 98 21930 21935
intro 21936
= 9992 1
spec 90 0 1760
mp 21938 21939 18256
intro 21940
gen 21941
mp 93 21937 21942
intro 21943
* 69 193
* 5 193
* 17 21946
= 21945 21947
imp 84 21948
all 21949
* 59 0
* 5 2292
= 21951 21952
ind 84
* 69 0
= 21955 1
* 5 0
* 17 0
= 21958 70
= 1 21957
mul0 1
law 21961
refl 2292
law 21963
subst 21960 2292 0 21962 21964
refl 21957
law 21966
subst 21959 0 2292 21965 21967
= 1 21958
mul0 5
law 21970
subst 21969 21957 0 21971 21967
subst 19777 21957 21952 21968 21972
mul0 59
law 21974
subst 21956 0 21952 21973 21975
mp 21953 21954 21976
* 495 6
= 21978 1
+ 82 69
* 495 5
+ 21981 495
= 21982 1
+ 83 69
+ 18937 495
= 21985 1
+ 59 5
* 17 21987
+ 69 17
* 112 21989
= 21990 386
* 17 6
= 1 21992
mulS 5 1
law 21994
refl 21946
law 21996
subst 21993 21946 21987 21995 21997
refl 21988
law 21999
subst 21991 21987 21946 21998 22000
= 1 21990
+ 69 1
* 112 22003
+ 18937 386
= 22004 22005
spec 16484 59 16485
spec 22006 5 22007
subst 22002 21988 21984 22008 22000
subst 21986 21988 21947 22001 22009
= 21982 18003
refl 21980
law 22012
subst 22011 82 83 1760 22013
subst 21983 21984 21947 22010 22014
mulS 69 1
law 22016
subst 21979 21980 21947 22015 22017
intro 22018
gen 22019
mp 21950 21977 22020
gen 22021
gen 22022
mp 87 21944 22023
intro 22024
+ 112 17
* 22026 5
= 22027 1
* 1 18
* 5 22026
= 22030 1
+ 8995 64
+ 9947 16291
= 22033 1
+ 70 64
+ 148 16291
+ 148 1
= 22036 22037
spec 66 1 1760
spec 65 5 22039
refl 22035
law 22041
subst 22038 64 59 22040 22042
+ 1 16291
= 22033 22044
spec 65 17 22039
refl 22032
law 22047
subst 22045 8995 70 22046 22048
subst 22034 22035 77 22043 22049
* 5 113
+ 9947 59
= 22051 22052
spec 73 17 15714
spec 22053 5 22054
subst 22031 22032 77 22050 22055
* 22026 1
* 1 22026
= 22057 22058
spec 66 18 1760
spec 22059 1 22060
subst 22028 22029 77 22056 22061
gen 22062
gen 22063
gen 22064
mp 81 22025 22065
intro 22066
* 17 21154
* 17 193
+ 69 22069
= 22068 22070
imp 72 22071
all 22072
* 5 9992
+ 59 21957
= 22074 22075
ind 72
* 17 18222
= 22078 1
= 69 1
+ 59 0
+ 69 0
= 22082 22003
refl 22081
law 22084
subst 22083 0 21957 21972 22085
= 1 22082
add0 59
law 22088
subst 22087 22081 59 22089 22085
subst 22080 22081 22075 22086 22090
= 22078 70
refl 22074
law 22093
subst 22092 9992 1 18256 22094
subst 22079 59 22075 22091 22095
mp 22076 22077 22096
* 112 21168
= 22098 1
* 17 9
s 18
* 112 22101
= 22102 1
+ 68 17
* 112 18
+ 22105 112
= 22106 1
+ 71 17
+ 495 148
+ 22109 112
= 22110 1
+ 70 17
+ 69 22112
+ 148 112
+ 495 22114
+ 495 1
= 22115 22116
* 112 6
= 1 22118
mulS 17 1
law 22120
refl 22069
law 22122
subst 22119 22069 22112 22121 22123
refl 22113
law 22125
subst 22117 22112 22069 22124 22126
+ 22109 1
+ 495 22037
= 22128 22129
+ 16264 5
+ 22131 1
+ 16264 8
= 22132 22133
all 22134
spec 23 69 1760
spec 22135 70 22136
spec 22130 17 22137
subst 22111 22113 22070 22127 22138
= 22106 4584
refl 22104
law 22141
subst 22140 68 71 1760 22142
subst 22107 22108 22070 22139 22143
mulS 17 8
law 22145
subst 22103 22104 22070 22144 22146
= 22098 386
addS 5 1
law 22149
refl 22068
law 22151
subst 22148 21154 9 22150 22152
subst 22099 22100 22070 22147 22153
intro 22154
gen 22155
mp 22073 22097 22156
gen 22157
gen 22158
mp 75 22067 22159
intro 22160
= 21946 19803
imp 65 22162
all 22163
= 2292 48
ind 65
= 21957 1
* 0 5
= 1 22168
spec 49 1 1760
refl 48
law 22171
subst 22169 48 0 22170 22172
subst 22167 0 48 22173 21962
mp 22165 22166 22174
= 21992 1
= 21989 1
+ 64 5
* 6 17
= 1 22179
spec 62 1 1760
spec 61 5 22181
refl 19803
law 22183
subst 22180 19803 22178 22182 22184
= 21989 42
refl 21987
law 22187
subst 22186 59 64 1760 22188
subst 22177 22178 19803 22185 22189
subst 22176 21987 19803 22190 21995
intro 22191
gen 22192
mp 22164 22175 22193
gen 22194
mp 67 22161 22195
intro 22196
* 6 193
+ 21946 193
= 22198 22199
imp 61 22200
all 22201
+ 2292 0
= 19919 22203
ind 61
= 19923 1
+ 21957 0
= 1 22207
add0 2292
law 22209
refl 22203
law 22211
subst 22208 22203 2292 22210 22212
subst 19777 2292 22203 22213 21965
subst 22206 0 22203 22214 19927
mp 22204 22205 22215
* 168 6
= 22217 1
+ 18474 168
= 22219 1
+ 60 6
+ 69 5
+ 22222 168
= 22223 1
+ 60 5
s 22225
+ 22222 17
s 22227
= 22228 1
+ 21987 1
s 22230
+ 21989 5
s 22232
= 22233 1
+ 21987 193
+ 21989 6
= 22236 21156
refl 22235
law 22238
subst 22237 21987 21946 21998 22239
= 1 22236
addS 21987 1
law 22242
subst 22241 22235 22231 22243 22239
subst 22234 22235 22199 22240 22244
= 22228 193
+ 22222 1
+ 22003 5
= 22247 22248
+ 589 1
+ 22116 5
= 22250 22251
all 22252
spec 29 59 1760
spec 22253 1 22254
spec 22249 5 22255
refl 22226
law 22257
subst 22246 22225 22230 22256 22258
subst 22229 22231 22199 22245 22259
addS 60 5
law 22261
subst 22224 22226 22199 22260 22262
= 22219 21160
subst 22264 58 60 1760 20047
subst 22220 22221 22199 22263 22265
mulS 6 1
law 22267
subst 22218 20045 22199 22266 22268
intro 22269
gen 22270
mp 22202 22216 22271
gen 22272
mp 63 22197 22273
intro 22274
* 51 193
= 22276 193
imp 56 22277
all 22278
* 51 0
= 22280 0
ind 56
mul0 51
law 22283
mp 22281 22282 22284
* 51 6
= 22286 1
+ 55 51
+ 234 51
= 22289 1
+ 55 0
s 22291
+ 234 0
s 22293
= 22294 1
s 55
= 235 193
refl 22296
law 22298
subst 22297 55 1 1760 22299
= 22294 193
add0 55
law 22302
refl 22292
law 22304
subst 22301 22291 55 22303 22305
subst 22295 22296 193 22300 22306
addS 55 0
law 22308
subst 22290 22292 193 22307 22309
mulS 51 1
law 22311
subst 22287 22288 193 22310 22312
intro 22313
gen 22314
mp 22279 22285 22315
mp 57 22275 22316
intro 22317
= 15660 1
+ 2292 1
+ 21957 5
= 22321 1
= 22321 13
refl 22320
law 22324
subst 22323 2292 0 21962 22325
subst 22322 2 1 21932 22326
mulS 1 0
law 22328
subst 22319 22320 1 22327 22329
gen 22330
mp 54 22318 22331
intro 22332
* 0 193
= 22334 0
imp 49 22335
all 22336
* 0 0
= 22338 0
ind 49
mul0 0
law 22341
mp 22339 22340 22342
* 0 6
= 22344 1
+ 48 0
+ 22168 0
= 22347 1
add0 48
law 22349
subst 22348 48 0 1760 22350
mulS 0 1
law 22352
subst 22345 22346 0 22351 22353
intro 22354
gen 22355
mp 22337 22343 22356
mp 50 22333 22357
intro 22358
= 113 25
imp 22360 14449
= 128 8
= 127 5
imp 22362 22363
all 22364
spec 40 17 1760
spec 22365 5 22366
spec 22361 1 22367
= 135 1
= 21216 1
spec 14 5 18249
subst 22370 13 8 22371 1760
subst 22369 42 8 22372 21252
mp 36 22368 22373
intro 22374
gen 22375
gen 22376
gen 22377
mp 47 22359 22378
intro 22379
+ 17 193
= 22381 21154
imp 22382 37
imp 38 22383
all 22384
= 18222 9992
imp 22386 104
ind 38
subst 21912 9992 1 18256 1760
subst 9591 18222 1 22389 21173
intro 22390
mp 22387 22388 22391
= 21211 9
inj 25 8
law 22394
+ 112 6
= 22396 1
subst 22397 21154 9 22150 1760
= 1 22396
addS 17 1
law 22400
refl 22381
law 22402
subst 22399 22381 21211 22401 22403
subst 21214 22381 9 22398 22404
mp 22393 22395 22405
mp 36 1760 22406
intro 22407
intro 22408
gen 22409
mp 22385 22392 22410
gen 22411
gen 22412
mp 41 22380 22413
intro 22414
+ 112 18
= 22416 1
+ 22026 5
= 22418 1
+ 15618 1
+ 17 112
+ 22421 1
= 22422 16335
spec 5444 17 5445
spec 22423 1 22424
= 22418 13
spec 13453 5 13454
refl 19
law 22428
subst 22426 18 15618 22427 22429
subst 22419 22420 31 22425 22430
= 1 22418
+ 22026 1
= 22433 16334
spec 5793 5 5794
spec 22434 1 22435
subst 22432 19 20 22436 22429
subst 22417 19 31 22431 22437
gen 22438
gen 22439
gen 22440
mp 35 22415 22441
intro 22442
+ 17 13
+ 135 17
= 1 22445
spec 5793 1 5794
spec 5443 5 22447
refl 26
law 22449
subst 22446 26 22444 22448 22450
= 22416 113
refl 20
law 22453
subst 22452 8 13 15867 22454
subst 22417 22444 26 22451 22455
subst 22419 20 26 22456 22436
gen 22457
gen 22458
gen 22459
mp 30 22443 22460
intro 22461
+ 18 193
+ 17 21154
= 22463 22464
imp 21 22465
all 22466
+ 8 0
+ 5 9992
= 22468 22469
ind 21
+ 18 0
= 22472 1
= 18 25
= 1 18222
refl 9992
law 22476
subst 22475 9992 1 18256 22477
refl 8
law 22479
subst 22474 1 9992 22478 22480
add0 8
law 22482
subst 22473 8 22469 22481 22483
mp 22470 22471 22484
+ 22026 6
= 22486 1
s 19
s 22418
= 22489 1
s 20
s 22416
= 22492 1
+ 17 9
+ 112 22101
= 22495 113
= 1 21168
subst 22497 21154 9 22150 21184
refl 22494
law 22499
subst 22496 9 21154 22498 22500
= 1 22495
addS 17 8
law 22503
subst 22502 22494 22491 22504 22500
subst 22493 22494 22464 22501 22505
= 22489 193
refl 22488
law 22508
subst 22507 19 20 1760 22509
subst 22490 22491 22464 22506 22510
addS 18 1
law 22512
subst 22487 22488 22464 22511 22513
intro 22514
gen 22515
mp 22467 22485 22516
gen 22517
gen 22518
mp 24 22462 22519
intro 22520
= 21154 18193
imp 14 22522
all 22523
= 9992 2
ind 14
+ 0 5
= 1 22527
refl 2
law 22529
subst 22528 2 1 21932 22530
subst 21910 1 2 22531 18256
mp 22525 22526 22532
= 22101 1
s 13
= 1 18196
spec 11 1 1760
spec 10 5 22537
subst 22536 18193 22535 22538 18268
= 22101 193
refl 9
law 22541
subst 22540 8 13 1760 22542
subst 22534 22535 18193 22539 22543
subst 21169 9 18193 22544 22150
intro 22545
gen 22546
mp 22524 22533 22547
gen 22548
mp 16 22521 22549
intro 22550
+ 6 193
s 21154
= 22552 22553
imp 10 22554
all 22555
+ 193 0
= 22557 18253
ind 10
+ 6 0
= 22560 1
subst 21105 1 9992 22478 21130
add0 193
law 22563
subst 22561 193 18253 22562 22564
mp 22558 22559 22565
+ 168 6
= 22567 1
s 7
s 18199
= 22570 1
s 9
s 22101
= 22573 193
refl 22572
law 22575
subst 22574 9 21154 22498 22576
= 22570 193
refl 22569
law 22579
subst 22578 7 9 1760 22580
subst 22571 22572 22553 22577 22581
addS 6 1
law 22583
subst 22568 22569 22553 22582 22584
intro 22585
gen 22586
mp 22556 22566 22587
gen 22588
mp 12 22551 22589
intro 22590
+ 0 193
= 22592 193
imp 3 22593
all 22594
= 20870 0
ind 3
mp 22596 22597 20872
+ 0 6
= 22599 1
s 2
s 22527
= 22602 193
refl 22601
law 22604
subst 22603 2 1 1760 22605
addS 0 1
law 22607
subst 22600 22601 193 22606 22608
intro 22609
gen 22610
mp 22595 22598 22611
mp 4 22591 22612"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n3) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((((n0 * n5) + n6) + ((((Nat.succ (Nat.succ 0)) * n0) * n2) * n7)) = (((n2 * n5) + n4) + (((n2 * n2) + (Nat.succ 0)) * n7))) → False)) → False))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 * n0) = (n1 + (Nat.succ 0))) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n3) * n8))) + n4)))) ∧ ((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ n3) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n3) * n10))) + n5)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) → (∃ n7 : Nat, ((((n0 * n5) + n6) + ((((Nat.succ (Nat.succ 0)) * n0) * n2) * n7)) = (((n2 * n5) + n4) + (((n2 * n2) + (Nat.succ 0)) * n7)))))))))))))))) :=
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
