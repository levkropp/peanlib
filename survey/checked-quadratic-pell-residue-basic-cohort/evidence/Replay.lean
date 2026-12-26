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
v n13
= 4 204
imp 205 9
all 206
imp 207 9
s 87
+ 209 3
= 210 43
imp 211 9
all 212
imp 213 9
s 43
+ 215 3
v n9
= 216 217
imp 218 9
all 219
imp 220 9
v n18
= 42 222
imp 223 9
all 224
imp 225 9
v n20
* 31 227
v n19
* 229 24
+ 228 230
s 231
+ 232 3
= 233 94
imp 234 9
all 235
imp 236 9
+ 99 231
= 57 238
imp 239 9
all 240
imp 241 9
imp 242 9
imp 237 243
imp 244 9
* 24 227
+ 31 246
s 247
+ 248 3
= 249 113
imp 250 9
all 251
imp 252 9
+ 118 247
= 75 254
imp 255 9
all 256
imp 257 9
imp 258 9
imp 253 259
imp 260 9
imp 261 9
imp 245 262
imp 263 9
imp 84 264
imp 66 265
imp 226 266
all 267
all 268
all 269
s 85
+ 271 3
v n15
s 273
* 274 5
s 275
= 272 276
imp 277 9
all 278
imp 279 9
* 3 276
+ 281 85
= 13 282
imp 283 9
all 284
imp 285 9
imp 286 9
imp 280 287
imp 288 9
* 274 24
s 290
= 210 291
imp 292 9
all 293
imp 294 9
* 3 291
+ 296 87
= 31 297
imp 298 9
all 299
imp 300 9
imp 301 9
imp 295 302
imp 303 9
imp 304 9
imp 289 305
imp 306 9
imp 307 9
imp 270 308
imp 309 9
imp 310 9
imp 40 311
imp 312 9
imp 313 9
imp 22 314
imp 315 9
imp 316 9
all 317
imp 318 9
imp 319 9
all 320
imp 321 9
imp 322 9
all 323
imp 324 9
imp 325 9
all 326
imp 327 9
v n17
= 42 329
imp 330 9
all 331
imp 332 9
imp 333 266
all 334
all 335
all 336
v n14
s 338
* 339 5
s 340
= 216 341
imp 342 9
all 343
imp 344 9
* 3 341
+ 346 43
= 13 347
imp 348 9
all 349
imp 350 9
imp 351 9
imp 345 352
imp 353 9
s 217
+ 355 3
* 339 24
s 357
= 356 358
imp 359 9
all 360
imp 361 9
* 3 358
+ 363 217
= 31 364
imp 365 9
all 366
imp 367 9
imp 368 9
imp 362 369
imp 370 9
imp 371 9
imp 354 372
imp 373 9
imp 374 9
imp 337 375
imp 376 9
imp 377 9
imp 40 378
imp 379 9
imp 380 9
imp 22 381
imp 382 9
imp 383 9
all 384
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
v n16
= 42 396
imp 397 9
all 398
imp 399 9
imp 400 266
all 401
all 402
all 403
v n8
s 405
+ 406 3
s 204
* 408 5
s 409
= 407 410
imp 411 9
all 412
imp 413 9
* 3 410
+ 415 405
= 13 416
imp 417 9
all 418
imp 419 9
imp 420 9
imp 414 421
imp 422 9
+ 138 3
* 408 24
s 425
= 424 426
imp 427 9
all 428
imp 429 9
* 3 426
+ 431 57
= 31 432
imp 433 9
all 434
imp 435 9
imp 436 9
imp 430 437
imp 438 9
imp 439 9
imp 423 440
imp 441 9
imp 442 9
imp 404 443
imp 444 9
imp 445 9
imp 40 446
imp 447 9
imp 448 9
imp 22 449
imp 450 9
imp 451 9
all 452
imp 453 9
imp 454 9
all 455
imp 456 9
imp 457 9
all 458
imp 459 9
imp 460 9
all 461
imp 462 9
= 5 0
= 24 57
imp 464 465
= 23 13
imp 467 9
all 468
imp 469 9
= 49 13
imp 471 9
all 472
imp 473 9
* 13 3
+ 475 31
= 476 405
imp 477 9
all 478
imp 479 9
imp 480 9
imp 474 481
imp 482 9
imp 470 483
imp 484 9
imp 466 485
imp 486 9
= 3 75
imp 464 488
= 68 13
imp 490 9
all 491
imp 492 9
+ 475 24
= 494 50
imp 495 9
all 496
imp 497 9
imp 498 9
imp 493 499
imp 500 9
imp 470 501
imp 502 9
imp 489 503
imp 504 9
= 49 24
imp 506 9
all 507
imp 508 9
imp 505 509
imp 487 510
imp 463 511
imp 395 512
imp 328 513
imp 221 514
imp 214 515
imp 208 516
all 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
all 525
all 526
all 527
all 528
all 529
= 4 57
imp 531 9
all 532
imp 533 9
* 50 50
+ 75 1
= 535 536
= 42 85
imp 538 9
all 539
imp 540 9
* 31 338
* 204 24
+ 542 543
s 544
+ 545 3
= 546 94
imp 547 9
all 548
imp 549 9
+ 99 544
= 57 551
imp 552 9
all 553
imp 554 9
imp 555 9
imp 550 556
imp 557 9
* 24 338
+ 31 559
s 560
+ 561 3
= 562 113
imp 563 9
all 564
imp 565 9
+ 118 560
= 75 567
imp 568 9
all 569
imp 570 9
imp 571 9
imp 566 572
imp 573 9
imp 574 9
imp 558 575
imp 576 9
imp 84 577
imp 66 578
imp 541 579
all 580
all 581
all 582
* 355 5
s 584
= 407 585
imp 586 9
all 587
imp 588 9
* 3 585
+ 590 405
= 13 591
imp 592 9
all 593
imp 594 9
imp 595 9
imp 589 596
imp 597 9
* 355 24
s 599
= 424 600
imp 601 9
all 602
imp 603 9
* 3 600
+ 605 57
= 31 606
imp 607 9
all 608
imp 609 9
imp 610 9
imp 604 611
imp 612 9
imp 613 9
imp 598 614
imp 615 9
imp 616 9
imp 583 617
imp 618 9
imp 619 9
imp 40 620
imp 621 9
imp 622 9
imp 22 623
imp 624 9
imp 625 9
all 626
imp 627 9
imp 628 9
all 629
imp 630 9
imp 631 9
all 632
imp 633 9
imp 634 9
all 635
imp 636 9
= 42 271
imp 638 9
all 639
imp 640 9
imp 641 579
all 642
all 643
all 644
s 355
* 646 5
s 647
= 137 648
imp 649 9
all 650
imp 651 9
* 3 648
+ 653 50
= 13 654
imp 655 9
all 656
imp 657 9
imp 658 9
imp 652 659
imp 660 9
* 646 24
s 662
= 155 663
imp 664 9
all 665
imp 666 9
* 3 663
+ 668 75
= 31 669
imp 670 9
all 671
imp 672 9
imp 673 9
imp 667 674
imp 675 9
imp 676 9
imp 661 677
imp 678 9
imp 679 9
imp 645 680
imp 681 9
imp 682 9
imp 40 683
imp 684 9
imp 685 9
imp 22 686
imp 687 9
imp 688 9
all 689
imp 690 9
imp 691 9
all 692
imp 693 9
imp 694 9
all 695
imp 696 9
imp 697 9
all 698
imp 699 9
* 2 5
= 701 24
= 50 2
= 13 0
imp 704 9
imp 703 705
imp 706 9
imp 702 707
imp 700 708
imp 637 709
imp 537 710
imp 534 711
all 712
all 713
all 714
all 715
all 716
all 717
all 718
imp 719 9
imp 530 720
imp 721 9
imp 722 9
imp 203 723
imp 724 9"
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
= 70 5
imp 1084 89
all 1085
imp 1086 89
imp 197 113
imp 1087 1088
all 1089
all 1090
= 8 0
imp 1092 89
all 1093
imp 1094 89
imp 1095 196
all 1096
= 391 18
imp 1098 89
all 1099
imp 1100 89
= 391 5
imp 1102 89
all 1103
imp 1104 89
imp 1101 1105
imp 395 1106
all 1107
all 1108
all 1109
imp 1101 395
imp 1105 1111
all 1112
all 1113
all 1114
+ 17 153
+ 0 391
= 1116 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 1087
all 1125
all 1126
+ 17 132
* 283 5
+ 1128 1129
+ 17 117
* 283 1
+ 1131 1132
= 1130 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
+ 132 1129
+ 117 1132
= 1141 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1140 1149
all 1150
all 1151
all 1152
all 1153
* 132 5
+ 117 1155
* 132 1
+ 17 1157
= 1156 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
+ 17 1155
+ 117 1157
= 1166 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1165 1174
all 1175
all 1176
all 1177
imp 1149 1140
all 1179
all 1180
all 1181
all 1182
imp 1087 1124
all 1184
all 1185
+ 117 17
+ 1187 1157
= 1156 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 1105
imp 1105 1195
imp 1197 89
imp 1196 1198
imp 1199 89
all 1200
all 1201
all 1202
+ 1131 1
= 1204 5
imp 1205 89
all 1206
imp 1207 89
imp 191 1208
imp 1165 1209
all 1210
all 1211
all 1212
+ 5 117
= 174 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 113
imp 1165 1219
all 1220
all 1221
all 1222
imp 574 109
imp 871 1224
imp 1165 1225
all 1226
all 1227
all 1228
+ 117 1129
+ 17 1132
= 1230 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
= 1141 1231
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1238 1245
imp 1149 1246
all 1247
all 1248
all 1249
all 1250
+ 69 1
= 1252 117
imp 1253 89
imp 574 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 382 1262
all 1263
all 1264
= 17 0
= 5 0
imp 1266 1267
= 7 132
imp 1269 89
all 1270
imp 1271 89
+ 500 1
= 1273 132
imp 1274 89
imp 1272 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
imp 641 1280
imp 1281 89
imp 1268 1282
imp 1283 89
imp 1256 1284
all 1285
all 1286
all 1287
all 1288
imp 1267 196
imp 378 1259
imp 1291 89
imp 1290 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
all 1297
all 1298
= 255 283
imp 1300 89
all 1301
imp 1302 89
* 132 117
+ 1304 17
= 1305 283
imp 1306 89
imp 1303 1307
imp 1308 89
= 7 283
imp 1310 89
all 1311
imp 1312 89
+ 1155 1
= 1314 283
imp 1315 89
imp 1313 1316
imp 1317 89
= 117 5
= 17 1
imp 1320 89
imp 1319 1321
imp 1322 89
imp 1318 1323
imp 1309 1324
all 1325
all 1326
all 1327
all 1328
all 1329
all 1330
= 1 117
imp 1266 1332
+ 391 5
= 1334 132
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 574 1339
imp 1340 89
imp 641 1341
imp 1342 89
imp 1333 1343
imp 1344 89
imp 1345 1256
imp 1284 1346
imp 641 1347
all 1348
all 1349
all 1350
all 1351
imp 1345 1253
imp 1284 1353
all 1354
all 1355
all 1356
all 1357
= 1 17
imp 1267 1359
+ 70 5
= 1361 117
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 530 1366
imp 1367 89
imp 378 1368
imp 1369 89
imp 1360 1370
imp 1371 89
+ 132 391
= 1116 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1372 1380
all 1381
all 1382
all 1383
+ 132 69
+ 117 70
= 1385 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
imp 1267 1332
= 1361 132
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 530 1399
imp 1400 89
imp 378 1401
imp 1402 89
imp 1394 1403
imp 1404 89
imp 1405 1359
all 1406
imp 191 1407
imp 1393 1408
all 1409
all 1410
all 1411
+ 17 391
= 1116 1413
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
all 1420
all 1421
= 939 1012
imp 1423 89
all 1424
imp 1425 89
+ 1017 260
= 132 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1426 1432
imp 1433 89
= 956 1031
imp 1435 89
all 1436
imp 1437 89
+ 1036 283
= 17 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1438 1444
imp 1445 89
imp 1446 89
imp 1434 1447
imp 1448 89
imp 1449 89
imp 1004 1450
imp 1451 89
imp 1452 89
imp 253 1453
imp 1454 89
imp 1455 89
imp 237 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
= 255 894
imp 1471 89
all 1472
imp 1473 89
v n14
* 17 1475
v n13
* 1477 5
+ 1476 1478
s 1479
+ 1480 1
= 1481 302
imp 1482 89
all 1483
imp 1484 89
+ 307 1479
= 267 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1485 1491
imp 1492 89
* 5 1475
+ 17 1494
s 1495
+ 1496 1
= 1497 321
imp 1498 89
all 1499
imp 1500 89
+ 326 1495
= 283 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 1509 89
imp 1493 1510
imp 1511 89
imp 292 1512
imp 276 1513
imp 1474 1514
all 1515
all 1516
all 1517
s 293
* 1519 117
s 1520
= 939 1521
imp 1522 89
all 1523
imp 1524 89
* 1 1521
+ 1526 260
= 132 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
* 1519 5
s 1535
= 956 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 283
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 89
imp 1534 1550
imp 1551 89
imp 1552 89
imp 1518 1553
imp 1554 89
imp 1555 89
imp 253 1556
imp 1557 89
imp 1558 89
imp 237 1559
imp 1560 89
imp 1561 89
all 1562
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
* 5 260
+ 1574 1132
= 117 1575
* 1 260
+ 5 1577
= 17 1578
imp 1579 89
imp 1576 1580
imp 1581 89
imp 1582 89
imp 1573 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1470 1591
all 1592
all 1593
all 1594
all 1595
all 1596
* 17 896
* 889 5
+ 1598 1599
s 1600
+ 1601 1
= 1602 302
imp 1603 89
all 1604
imp 1605 89
+ 307 1600
= 267 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
* 5 896
+ 17 1615
s 1616
+ 1617 1
= 1618 321
imp 1619 89
all 1620
imp 1621 89
+ 326 1616
= 283 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1622 1628
imp 1629 89
imp 1630 89
imp 1614 1631
imp 1632 89
imp 292 1633
imp 276 1634
imp 259 1635
all 1636
all 1637
all 1638
= 939 224
imp 1640 89
all 1641
imp 1642 89
+ 229 260
= 132 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1643 1649
imp 1650 89
= 956 240
imp 1652 89
all 1653
imp 1654 89
+ 245 283
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1655 1661
imp 1662 89
imp 1663 89
imp 1651 1664
imp 1665 89
imp 1666 89
imp 1639 1667
imp 1668 89
imp 1669 89
imp 253 1670
imp 1671 89
imp 1672 89
imp 237 1673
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
imp 1684 89
all 1685
imp 1686 89
= 5 51
imp 1688 197
imp 1689 89
imp 1687 1690
all 1691
all 1692
all 1693
all 1694
= 222 17
imp 1696 89
all 1697
imp 1698 89
imp 995 378
all 1700
all 1701
all 1702
imp 1699 1703
all 1704
all 1705
= 222 283
imp 1707 89
all 1708
imp 1709 89
* 17 283
+ 1711 1155
= 174 1712
imp 1713 89
all 1714
imp 1715 89
* 5 283
+ 17 1717
= 7 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
imp 995 1725
imp 1710 1726
all 1727
all 1728
all 1729
all 1730
all 1731
s 295
+ 1733 1
= 1734 1521
imp 1735 89
all 1736
imp 1737 89
+ 1526 295
= 132 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1738 1744
imp 1745 89
+ 940 1
= 1747 1536
imp 1748 89
all 1749
imp 1750 89
+ 1541 267
= 17 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1758 89
imp 1759 89
imp 1746 1760
imp 1761 89
imp 1762 89
imp 1518 1763
imp 1764 89
imp 1765 89
imp 253 1766
imp 1767 89
imp 1768 89
imp 237 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1573 1323
imp 1783 1784
all 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1791
= 956 260
imp 1793 89
all 1794
imp 1795 89
v n15
* 17 1797
* 1475 5
+ 1798 1799
s 1800
+ 1801 1
= 1802 302
imp 1803 89
all 1804
imp 1805 89
+ 307 1800
= 267 1807
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1806 1812
imp 1813 89
* 5 1797
+ 17 1815
s 1816
+ 1817 1
= 1818 321
imp 1819 89
all 1820
imp 1821 89
+ 326 1816
= 283 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1822 1828
imp 1829 89
imp 1830 89
imp 1814 1831
imp 1832 89
imp 292 1833
imp 276 1834
imp 1474 1835
all 1836
all 1837
all 1838
imp 1839 1763
imp 1840 89
imp 1841 89
imp 253 1842
imp 1843 89
imp 1844 89
imp 237 1845
imp 1846 89
imp 1847 89
all 1848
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
= 255 1477
imp 1860 89
all 1861
imp 1862 89
imp 1863 1835
all 1864
all 1865
all 1866
* 996 117
s 1868
= 939 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 260
= 132 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
* 996 5
s 1883
= 956 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 283
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 89
imp 1882 1898
imp 1899 89
imp 1900 89
imp 1867 1901
imp 1902 89
imp 1903 89
imp 253 1904
imp 1905 89
imp 1906 89
imp 237 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
= 708 17
imp 1922 89
all 1923
imp 1924 89
= 255 5
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1925 1930
imp 1931 89
imp 1921 1932
imp 1859 1933
imp 1796 1934
all 1935
all 1936
all 1937
all 1938
all 1939
all 1940
imp 1699 1941
all 1942
all 1943
= 222 1477
imp 1945 89
all 1946
imp 1947 89
s 896
+ 1949 1
= 1950 889
imp 1951 89
all 1952
imp 1953 89
+ 996 1
= 1955 293
imp 1956 89
all 1957
imp 1958 89
v n18
= 255 1960
imp 1961 89
all 1962
imp 1963 89
v n20
* 17 1965
v n19
* 1967 5
+ 1966 1968
s 1969
+ 1970 1
= 1971 302
imp 1972 89
all 1973
imp 1974 89
+ 307 1969
= 267 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1975 1981
imp 1982 89
* 5 1965
+ 17 1984
s 1985
+ 1986 1
= 1987 321
imp 1988 89
all 1989
imp 1990 89
+ 326 1985
= 283 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1983 2000
imp 2001 89
imp 292 2002
imp 276 2003
imp 1964 2004
all 2005
all 2006
all 2007
s 894
+ 2009 1
s 1797
* 2011 117
s 2012
= 2010 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 894
= 132 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
* 2011 5
s 2027
= 1950 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 896
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
imp 2041 89
imp 2026 2042
imp 2043 89
imp 2044 89
imp 2008 2045
imp 2046 89
imp 2047 89
imp 253 2048
imp 2049 89
imp 2050 89
imp 237 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
v n17
= 255 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 2004
all 2071
all 2072
all 2073
s 1475
* 2075 117
s 2076
= 1955 2077
imp 2078 89
all 2079
imp 2080 89
* 1 2077
+ 2082 889
= 132 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2081 2088
imp 2089 89
+ 1519 1
* 2075 5
s 2092
= 2091 2093
imp 2094 89
all 2095
imp 2096 89
* 1 2093
+ 2098 293
= 17 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
imp 2106 89
imp 2090 2107
imp 2108 89
imp 2109 89
imp 2074 2110
imp 2111 89
imp 2112 89
imp 253 2113
imp 2114 89
imp 2115 89
imp 237 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
v n16
= 255 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 2004
all 2136
all 2137
all 2138
s 1477
* 2140 117
s 2141
= 1734 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 295
= 132 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
* 2140 5
s 2156
= 1747 2157
imp 2158 89
all 2159
imp 2160 89
* 1 2157
+ 2162 267
= 17 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2161 2168
imp 2169 89
imp 2170 89
imp 2155 2171
imp 2172 89
imp 2173 89
imp 2139 2174
imp 2175 89
imp 2176 89
imp 253 2177
imp 2178 89
imp 2179 89
imp 237 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
= 117 0
= 5 267
imp 2195 2196
= 174 132
imp 2198 89
all 2199
imp 2200 89
+ 1157 17
= 2202 295
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2201 2207
imp 2208 89
imp 511 2209
imp 2210 89
imp 2197 2211
imp 2212 89
= 1 283
imp 2195 2214
+ 1157 5
= 2216 260
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 1272 2221
imp 2222 89
imp 511 2223
imp 2224 89
imp 2215 2225
imp 2226 89
imp 2227 191
imp 2213 2228
imp 2194 2229
imp 2130 2230
imp 2065 2231
imp 1959 2232
imp 1954 2233
imp 1948 2234
all 2235
all 2236
all 2237
all 2238
all 2239
all 2240
all 2241
all 2242
all 2243
all 2244
all 2245
all 2246
all 2247
= 255 2009
imp 2249 89
all 2250
imp 2251 89
imp 2252 1514
all 2253
all 2254
all 2255
s 1519
* 2257 117
s 2258
= 939 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 260
= 132 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
* 2257 5
s 2273
= 956 2274
imp 2275 89
all 2276
imp 2277 89
* 1 2274
+ 2279 283
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2278 2285
imp 2286 89
imp 2287 89
imp 2272 2288
imp 2289 89
imp 2290 89
imp 2256 2291
imp 2292 89
imp 2293 89
imp 253 2294
imp 2295 89
imp 2296 89
imp 237 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
* 117 260
* 283 17
+ 2312 2313
= 5 2314
* 17 260
+ 117 2316
= 1 2317
imp 2318 89
imp 2315 2319
imp 2320 89
imp 2311 2321
imp 1783 2322
all 2323
all 2324
all 2325
all 2326
all 2327
all 2328
all 2329
imp 995 126
all 2331
all 2332
all 2333
imp 1699 2334
all 2335
all 2336
= 222 267
imp 2338 89
all 2339
imp 2340 89
* 260 260
+ 283 51
= 2342 2343
* 221 117
= 2345 5
= 260 221
= 132 0
imp 2348 89
imp 2347 2349
imp 2350 89
imp 2346 2351
imp 2311 2352
imp 1783 2353
imp 2344 2354
imp 2341 2355
all 2356
all 2357
all 2358
all 2359
all 2360
all 2361
all 2362
imp 2363 89
imp 2248 2364
imp 2365 89
hyp
mp 1083 2367 2367
mp 2248 2367 2367
mp 2363 2369 2367
intro 2370
mp 2366 2368 2371
intro 2372
intro 2373
* 221 132
s 2375
+ 2376 1
= 2377 2375
imp 2378 89
all 2379
imp 2380 89
spec 186 2345 2367
= 25 2375
imp 2383 89
all 2384
imp 2385 89
= 2377 17
imp 2387 89
all 2388
imp 2389 89
* 221 283
s 2391
+ 2392 1
= 2393 117
imp 2394 89
all 2395
imp 2396 89
= 2393 5
imp 2398 89
all 2399
imp 2400 89
imp 126 2401
imp 2397 2402
* 221 260
s 2404
+ 2405 1
= 2406 17
imp 2407 89
all 2408
imp 2409 89
= 2406 5
imp 2411 89
all 2412
imp 2413 89
imp 113 2414
imp 2410 2415
all 2416
s 2345
spec 130 2418 2367
spec 2417 5 2419
spec 2403 2345 2420
= 2091 1869
imp 2422 89
all 2423
imp 2424 89
+ 1874 293
= 132 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2425 2431
imp 2432 89
= 1734 1884
imp 2434 89
all 2435
imp 2436 89
+ 1889 295
= 17 2438
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
imp 2437 2443
imp 2444 89
imp 2445 89
imp 2433 2446
imp 2447 89
imp 2448 89
imp 1867 2449
imp 2450 89
imp 2451 89
imp 253 2452
imp 2453 89
imp 2454 89
imp 237 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
= 255 2140
imp 2470 89
all 2471
imp 2472 89
imp 2473 1835
all 2474
all 2475
all 2476
s 996
* 2478 117
s 2479
= 1747 2480
imp 2481 89
all 2482
imp 2483 89
* 1 2480
+ 2485 267
= 132 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2484 2491
imp 2492 89
* 2478 5
s 2494
= 956 2495
imp 2496 89
all 2497
imp 2498 89
* 1 2495
+ 2500 283
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 2508 89
imp 2493 2509
imp 2510 89
imp 2511 89
imp 2477 2512
imp 2513 89
imp 2514 89
imp 253 2515
imp 2516 89
imp 2517 89
imp 237 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
* 132 267
* 260 117
+ 2533 2534
= 17 2535
* 117 267
+ 132 2537
= 1 2538
imp 2539 89
imp 2536 2540
imp 2541 89
imp 2532 2542
imp 2469 2543
= 255 1475
imp 2545 89
all 2546
imp 2547 89
* 17 2131
* 1797 5
+ 2549 2550
s 2551
+ 2552 1
= 2553 302
imp 2554 89
all 2555
imp 2556 89
+ 307 2551
= 267 2558
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
imp 2557 2563
imp 2564 89
* 5 2131
+ 17 2566
s 2567
+ 2568 1
= 2569 321
imp 2570 89
all 2571
imp 2572 89
+ 326 2567
= 283 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2573 2579
imp 2580 89
imp 2581 89
imp 2565 2582
imp 2583 89
imp 292 2584
imp 276 2585
imp 2548 2586
all 2587
all 2588
all 2589
* 1949 117
s 2591
= 1955 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 889
= 132 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
* 1949 5
s 2606
= 2091 2607
imp 2608 89
all 2609
imp 2610 89
* 1 2607
+ 2612 293
= 17 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
imp 2620 89
imp 2605 2621
imp 2622 89
imp 2623 89
imp 2590 2624
imp 2625 89
imp 2626 89
imp 253 2627
imp 2628 89
imp 2629 89
imp 237 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
= 255 2075
imp 2645 89
all 2646
imp 2647 89
imp 2648 2586
all 2649
all 2650
all 2651
s 1949
* 2653 117
s 2654
= 939 2655
imp 2656 89
all 2657
imp 2658 89
* 1 2655
+ 2660 260
= 132 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 2659 2666
imp 2667 89
* 2653 5
s 2669
= 956 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 283
= 17 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
imp 2683 89
imp 2668 2684
imp 2685 89
imp 2686 89
imp 2652 2687
imp 2688 89
imp 2689 89
imp 253 2690
imp 2691 89
imp 2692 89
imp 237 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
* 283 295
* 267 132
+ 2708 2709
= 5 2710
* 132 295
+ 283 2712
= 1 2713
imp 2714 89
imp 2711 2715
imp 2716 89
imp 2707 2717
imp 2644 2718
all 2719
= 255 1797
imp 2721 89
all 2722
imp 2723 89
* 17 2066
* 2131 5
+ 2725 2726
s 2727
+ 2728 1
= 2729 302
imp 2730 89
all 2731
imp 2732 89
+ 307 2727
= 267 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
* 5 2066
+ 17 2742
s 2743
+ 2744 1
= 2745 321
imp 2746 89
all 2747
imp 2748 89
+ 326 2743
= 283 2750
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 2749 2755
imp 2756 89
imp 2757 89
imp 2741 2758
imp 2759 89
imp 292 2760
imp 276 2761
imp 2724 2762
all 2763
all 2764
all 2765
* 2009 117
s 2767
= 1950 2768
imp 2769 89
all 2770
imp 2771 89
* 1 2768
+ 2773 896
= 132 2774
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
imp 2772 2779
imp 2780 89
* 2009 5
s 2782
= 1747 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 267
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
imp 2796 89
imp 2781 2797
imp 2798 89
imp 2799 89
imp 2766 2800
imp 2801 89
imp 2802 89
imp 253 2803
imp 2804 89
imp 2805 89
imp 237 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
= 255 2011
imp 2821 89
all 2822
imp 2823 89
imp 2824 2762
all 2825
all 2826
all 2827
s 2009
* 2829 117
s 2830
= 939 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 260
= 132 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
* 2829 5
s 2845
= 956 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 283
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
imp 2859 89
imp 2844 2860
imp 2861 89
imp 2862 89
imp 2828 2863
imp 2864 89
imp 2865 89
imp 253 2866
imp 2867 89
imp 2868 89
imp 237 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
* 295 17
+ 1005 2884
= 5 2885
+ 260 294
= 1 2887
imp 2888 89
imp 2886 2889
imp 2890 89
imp 2883 2891
imp 2820 2892
all 2893
all 2894
* 17 1960
* 2066 5
+ 2896 2897
s 2898
+ 2899 1
= 2900 302
imp 2901 89
all 2902
imp 2903 89
+ 307 2898
= 267 2905
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
imp 2904 2910
imp 2911 89
* 5 1960
+ 17 2913
s 2914
+ 2915 1
= 2916 321
imp 2917 89
all 2918
imp 2919 89
+ 326 2914
= 283 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 2928 89
imp 2912 2929
imp 2930 89
imp 292 2931
imp 276 2932
imp 2135 2933
all 2934
all 2935
all 2936
imp 2937 2174
imp 2938 89
imp 2939 89
imp 253 2940
imp 2941 89
imp 2942 89
imp 237 2943
imp 2944 89
imp 2945 89
all 2946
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
s 2131
= 255 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 2933
all 2963
all 2964
all 2965
s 2140
* 2967 117
s 2968
= 939 2969
imp 2970 89
all 2971
imp 2972 89
* 1 2969
+ 2974 260
= 132 2975
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
imp 2973 2980
imp 2981 89
* 2967 5
s 2983
= 956 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 283
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2997 89
imp 2982 2998
imp 2999 89
imp 3000 89
imp 2966 3001
imp 3002 89
imp 3003 89
imp 253 3004
imp 3005 89
imp 3006 89
imp 237 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
* 117 889
* 293 17
+ 3022 3023
= 5 3024
* 17 889
+ 117 3026
= 1 3027
imp 3028 89
imp 3025 3029
imp 3030 89
imp 3021 3031
imp 2957 3032
all 3033
all 3034
all 3035
* 17 1967
* 1960 5
+ 3037 3038
s 3039
+ 3040 1
= 3041 302
imp 3042 89
all 3043
imp 3044 89
+ 307 3039
= 267 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
* 5 1967
+ 17 3054
s 3055
+ 3056 1
= 3057 321
imp 3058 89
all 3059
imp 3060 89
+ 326 3055
= 283 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3061 3067
imp 3068 89
imp 3069 89
imp 3053 3070
imp 3071 89
imp 292 3072
imp 276 3073
imp 1474 3074
all 3075
all 3076
all 3077
imp 3078 1763
imp 3079 89
imp 3080 89
imp 253 3081
imp 3082 89
imp 3083 89
imp 237 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 2252 3074
all 3099
all 3100
all 3101
imp 3102 2291
imp 3103 89
imp 3104 89
imp 253 3105
imp 3106 89
imp 3107 89
imp 237 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
* 117 896
* 889 17
+ 3123 3124
= 5 3125
+ 117 1598
= 1 3127
imp 3128 89
imp 3126 3129
imp 3130 89
imp 3122 3131
imp 3098 3132
all 3133
all 3134
all 3135
all 3136
+ 1966 1478
s 3138
+ 3139 1
= 3140 302
imp 3141 89
all 3142
imp 3143 89
+ 307 3138
= 267 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3144 3150
imp 3151 89
imp 3152 2000
imp 3153 89
imp 292 3154
imp 276 3155
imp 1474 3156
all 3157
all 3158
all 3159
imp 3160 1763
imp 3161 89
imp 3162 89
imp 253 3163
imp 3164 89
imp 3165 89
imp 237 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 2252 3156
all 3181
all 3182
all 3183
imp 3184 2291
imp 3185 89
imp 3186 89
imp 253 3187
imp 3188 89
imp 3189 89
imp 237 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
* 117 894
+ 3205 2313
= 5 3206
+ 117 895
= 1 3208
imp 3209 89
imp 3207 3210
imp 3211 89
imp 3204 3212
imp 3180 3213
all 3214
all 3215
all 3216
all 3217
all 3218
spec 2329 260 2367
spec 3219 283 3220
spec 3137 132 3221
spec 3036 117 3222
spec 2895 17 3223
spec 2720 5 3224
spec 2544 1 3225
mp 1783 3226 2367
mp 2311 3227 2367
mp 2315 2367 2367
intro 3229
intro 3230
mp 2320 3228 3231
intro 3232
dne 3233
refl 5
law 3235
subst 1359 5 2314 3234 3236
s 2533
+ 3238 1
= 3239 2535
imp 3240 89
all 3241
imp 3242 89
= 2377 3238
imp 3244 89
all 3245
imp 3246 89
s 2708
= 2393 3248
imp 3249 89
all 3250
imp 3251 89
+ 3248 1
= 3253 5
imp 3254 89
all 3255
imp 3256 89
imp 3257 2401
imp 3252 3258
s 2312
spec 2417 3260 2419
spec 3259 2314 3261
+ 2375 1
= 3263 2533
imp 3264 89
all 3265
imp 3266 89
+ 2391 1
= 3268 5
imp 3269 89
all 3270
imp 3271 89
= 2393 6
imp 3273 89
all 3274
imp 3275 89
imp 3272 3276
spec 180 2345 2367
spec 3277 2312 3278
= 3263 2375
imp 3280 89
all 3281
imp 3282 89
= 3268 2391
imp 3284 89
all 3285
imp 3286 89
imp 3272 3272
imp 3287 3288
+ 2404 1
= 3290 17
imp 3291 89
all 3292
imp 3293 89
= 3290 5
imp 3295 89
all 3296
imp 3297 89
imp 113 3298
imp 3294 3299
all 3300
spec 130 2345 2367
spec 3301 2345 3302
spec 3289 2312 3303
= 2345 2345
= 2375 1
imp 3306 3272
spec 115 2345 2367
spec 3307 2345 3308
refl 2345
law 3310
mp 3305 3309 3311
mp 3283 3304 3312
+ 2709 1
= 3314 2533
imp 3315 89
all 3316
imp 3317 89
= 3263 2709
imp 3319 89
all 3320
imp 3321 89
= 3268 1006
imp 3323 89
all 3324
imp 3325 89
+ 1006 1
= 3327 5
imp 3328 89
all 3329
imp 3330 89
imp 3331 3272
imp 3326 3332
spec 3301 2534 3302
spec 3333 2312 3334
= 133 132
imp 3336 89
all 3337
imp 3338 89
= 222 295
imp 3340 89
all 3341
imp 3342 89
+ 283 1
= 3344 5
imp 3345 89
all 3346
imp 3347 89
= 3268 296
imp 3349 89
all 3350
imp 3351 89
imp 3348 3352
imp 3343 3353
= 222 293
imp 3355 89
all 3356
imp 3357 89
* 221 17
+ 3359 1
* 293 5
= 3360 3361
imp 3362 89
all 3363
imp 3364 89
imp 113 3365
imp 3358 3366
all 3367
= 222 117
imp 3369 89
all 3370
imp 3371 89
= 3360 153
imp 3373 89
all 3374
imp 3375 89
imp 113 3376
imp 3372 3377
all 3378
all 3379
spec 162 221 2367
spec 3380 260 3381
spec 3368 117 3382
spec 3354 117 3383
mp 2341 3384 2367
spec 97 117 2367
mp 3339 3385 3386
mp 3322 3335 3387
= 2534 2312
= 2709 1
imp 3390 3331
spec 115 2534 2367
spec 3391 2312 3392
* 267 1
* 1 267
= 3394 3395
spec 66 260 2367
spec 3396 117 3397
mp 3389 3393 3398
mp 3318 3388 3399
mp 3267 3313 3400
mp 3267 3279 3401
mp 3247 3262 3402
+ 2533 51
+ 3404 1
= 3405 2535
imp 3406 89
all 3407
imp 3408 89
= 3239 3404
imp 3410 89
all 3411
imp 3412 89
+ 2708 51
= 3253 3414
imp 3415 89
all 3416
imp 3417 89
+ 3414 1
= 3419 5
imp 3420 89
all 3421
imp 3422 89
imp 3423 3257
imp 3418 3424
s 1005
+ 3426 1
= 3427 17
imp 3428 89
all 3429
imp 3430 89
= 3427 5
imp 3432 89
all 3433
imp 3434 89
imp 113 3435
imp 3431 3436
all 3437
+ 2312 51
spec 130 3260 2367
spec 3438 3439 3440
spec 3425 2314 3441
= 3260 3439
= 3238 1
imp 3444 3257
spec 115 3260 2367
spec 3445 3439 3446
+ 51 2312
= 1 3404
+ 2533 1
+ 1 2533
= 3450 3451
spec 15 2312 2367
spec 3452 51 3453
refl 3439
law 3455
subst 3449 3439 3448 3454 3456
= 3404 1
+ 2312 0
s 3459
+ 2533 0
s 3461
= 3462 198
add0 2312
law 3464
refl 3460
law 3466
subst 3463 3459 2312 3465 3467
addS 2312 0
law 3469
subst 3458 3460 3260 3468 3470
subst 3449 3439 3260 3471 3456
subst 3444 3439 3448 3454 3472
subst 3444 3448 3439 3457 3473
mp 3443 3447 3474
mp 3413 3442 3475
+ 2535 1
= 3477 2535
imp 3478 89
all 3479
imp 3480 89
= 3419 2710
imp 3482 89
all 3483
imp 3484 89
+ 2710 1
= 3486 5
imp 3487 89
all 3488
imp 3489 89
imp 3490 3423
imp 3485 3491
+ 1005 51
+ 3493 1
= 3494 17
imp 3495 89
all 3496
imp 3497 89
= 3494 5
imp 3499 89
all 3500
imp 3501 89
imp 113 3502
imp 3498 3503
all 3504
spec 130 3439 2367
spec 3505 2314 3506
spec 3492 2314 3507
= 238 2534
imp 3509 89
all 3510
imp 3511 89
= 3450 2533
imp 3513 89
all 3514
imp 3515 89
+ 2708 1
= 3517 2708
imp 3518 89
all 3519
imp 3520 89
+ 2708 5
= 3419 3522
imp 3523 89
all 3524
imp 3525 89
imp 382 3526
imp 3521 3527
+ 1005 1
= 3529 1005
imp 3530 89
all 3531
imp 3532 89
+ 1005 17
+ 3534 1
+ 1005 5
= 3535 3536
imp 3537 89
all 3538
imp 3539 89
imp 113 3540
imp 3533 3541
all 3542
* 267 889
+ 3544 1
= 3545 117
imp 3546 89
all 3547
imp 3548 89
+ 3544 17
+ 3550 1
= 3551 140
imp 3552 89
all 3553
imp 3554 89
imp 113 3555
imp 3549 3556
all 3557
all 3558
spec 149 2312 2367
spec 3559 2312 3560
spec 3543 51 3561
spec 3528 2313 3562
spec 97 2312 2367
mp 3516 3563 3564
= 238 260
imp 3566 89
all 3567
imp 3568 89
= 238 267
imp 3570 89
all 3571
imp 3572 89
* 267 5
= 238 3574
imp 3575 89
all 3576
imp 3577 89
imp 382 3578
imp 3573 3579
spec 389 283 2367
spec 3580 17 3581
+ 51 51
+ 3583 1
+ 260 51
= 3584 3585
imp 3586 89
all 3587
imp 3588 89
+ 51 5
+ 3590 1
+ 267 5
= 3591 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 3573
= 3591 18
imp 3598 89
all 3599
imp 3600 89
imp 3601 378
all 3602
spec 171 51 2367
spec 3603 283 3604
spec 3597 51 3605
= 222 3585
imp 3607 89
all 3608
imp 3609 89
= 3584 221
imp 3611 89
all 3612
imp 3613 89
= 222 5
imp 3615 89
all 3616
imp 3617 89
= 3584 5
imp 3619 89
all 3620
imp 3621 89
imp 3618 3622
imp 3614 3623
= 3584 17
imp 3625 89
all 3626
imp 3627 89
imp 113 3622
imp 3628 3629
all 3630
spec 130 3583 2367
spec 3631 221 3632
spec 3624 2343 3633
= 3583 221
= 3583 1
imp 3636 3622
spec 115 3583 2367
spec 3637 221 3638
= 1 221
= 1 3583
+ 51 0
s 3642
= 3643 198
add0 51
law 3645
refl 3643
law 3647
subst 3644 3642 51 3646 3648
addS 51 0
law 3650
subst 3636 3643 221 3649 3651
refl 3583
law 3653
subst 3641 3583 221 3652 3654
refl 221
law 3656
subst 3640 221 3583 3655 3657
mp 3635 3639 3658
mp 3614 3634 3659
* 267 267
+ 3661 1
= 3662 3585
imp 3663 89
all 3664
imp 3665 89
= 222 3661
imp 3667 89
all 3668
imp 3669 89
* 295 295
= 222 3671
imp 3672 89
all 3673
imp 3674 89
+ 3671 1
= 3676 5
imp 3677 89
all 3678
imp 3679 89
imp 3680 3618
imp 3675 3681
imp 113 3618
imp 1699 3683
all 3684
spec 130 221 2367
spec 3685 2342 3686
spec 3682 2343 3687
s 221
s 3689
+ 3690 1
= 3691 3661
imp 3692 89
all 3693
imp 3694 89
= 222 3690
imp 3696 89
all 3697
imp 3698 89
= 3691 5
imp 3700 89
all 3701
imp 3702 89
imp 3703 3618
imp 3699 3704
spec 3685 3690 3686
spec 3705 2342 3706
+ 221 221
= 3708 3690
spec 3697 221 2367
= 3708 1
+ 51 3583
+ 51 3712
= 1 3690
= 3690 1
+ 3712 51
= 3716 1
+ 3583 51
+ 51 3718
= 3719 238
+ 51 238
= 3584 3721
+ 51 8
= 3591 3723
all 3724
spec 23 51 2367
spec 3725 51 3726
spec 3722 51 3727
refl 3719
law 3729
subst 3720 3718 3712 3728 3730
+ 3712 1
+ 51 3584
= 3732 3733
spec 3725 3583 3726
spec 3734 51 3735
subst 3717 3719 3713 3731 3736
s 3712
= 1 3716
+ 3712 0
s 3740
= 3741 198
add0 3712
law 3743
refl 3741
law 3745
subst 3742 3740 3712 3744 3746
addS 3712 0
law 3748
subst 3717 3741 3738 3747 3749
refl 3716
law 3751
subst 3739 3716 3738 3750 3752
= 3690 198
= 3689 1
s 3583
= 1 3718
= 3718 1
+ 3583 0
s 3759
= 3760 198
add0 3583
law 3762
refl 3760
law 3764
subst 3761 3759 3583 3763 3765
addS 3583 0
law 3767
subst 3758 3760 3756 3766 3768
refl 3718
law 3770
subst 3757 3718 3756 3769 3771
= 3689 198
refl 3689
law 3774
subst 3773 221 3583 3655 3775
subst 3755 3756 3718 3772 3776
subst 3755 3718 3712 3728 3777
refl 3690
law 3779
subst 3754 3689 3712 3778 3780
subst 3715 3738 3716 3753 3781
subst 3715 3716 3713 3737 3782
subst 3714 3690 3713 3783 3780
+ 3583 3583
spec 3722 3583 3727
+ 3583 221
= 3787 3584
refl 3787
law 3789
subst 3788 221 3583 3655 3790
+ 1 221
= 3708 3792
refl 3708
law 3794
subst 3793 221 3583 3655 3795
subst 3711 3787 3785 3791 3796
subst 3711 3785 3713 3786 3797
subst 3711 3713 3690 3784 3798
mp 3709 3710 3799
intro 3800
mp 3699 3707 3801
* 221 221
+ 3803 1
= 3804 3661
imp 3805 89
all 3806
imp 3807 89
= 3691 3803
imp 3809 89
all 3810
imp 3811 89
= 3804 5
imp 3813 89
all 3814
imp 3815 89
imp 3816 3703
imp 3812 3817
= 3691 17
imp 3819 89
all 3820
imp 3821 89
imp 113 3703
imp 3822 3823
all 3824
spec 130 3690 2367
spec 3825 3803 3826
spec 3818 2342 3827
= 3690 3803
imp 3715 3703
spec 115 3690 2367
spec 3830 3803 3831
= 1 3803
= 3803 1
* 3583 3583
= 3835 1
* 51 3583
+ 3837 3837
= 3838 1
+ 3583 3837
= 3840 3584
= 3837 1
* 51 51
+ 3843 3843
= 3844 1
+ 51 3843
= 3846 238
spec 56 51 2367
refl 3846
law 3849
subst 3847 3843 51 3848 3850
+ 1 3843
= 3844 3852
refl 3844
law 3854
subst 3853 3843 51 3848 3855
subst 3845 3846 3583 3851 3856
* 51 238
+ 3843 55
= 3858 3859
* 51 8
+ 239 55
= 3861 3862
all 3863
spec 74 51 2367
spec 3864 51 3865
spec 3860 51 3866
subst 3842 3844 3583 3857 3867
refl 3840
law 3869
subst 3841 3837 3583 3868 3870
+ 1 3837
= 3838 3872
refl 3838
law 3874
subst 3873 3837 3583 3868 3875
subst 3839 3840 3785 3871 3876
* 3583 1
+ 55 55
= 3878 3879
* 3590 1
+ 55 59
= 3881 3882
all 3883
spec 80 51 2367
spec 3884 51 3885
spec 3880 3583 3886
subst 3836 3838 3785 3877 3887
subst 3836 3785 3713 3786 3888
* 3583 221
= 3890 3878
refl 3890
law 3892
subst 3891 221 3583 3655 3893
* 1 221
= 3803 3895
refl 3803
law 3897
subst 3896 221 3583 3655 3898
subst 3834 3890 3835 3894 3899
subst 3834 3835 3713 3889 3900
subst 3833 3803 3713 3901 3898
subst 3715 3713 3803 3902 3783
mp 3829 3832 3903
mp 3812 3828 3904
= 3662 3661
imp 3906 89
all 3907
imp 3908 89
= 3804 3671
imp 3910 89
all 3911
imp 3912 89
imp 3680 3816
imp 3913 3914
= 3804 17
imp 3916 89
all 3917
imp 3918 89
imp 113 3816
imp 3919 3920
all 3921
spec 130 3803 2367
spec 3922 2342 3923
spec 3915 2342 3924
= 3804 296
imp 3926 89
all 3927
imp 3928 89
imp 3618 3929
imp 3343 3930
spec 3368 221 3382
spec 3931 260 3932
mp 2341 3933 2367
mp 2341 3934 2367
mp 3808 3925 3935
= 2342 2342
= 3661 1
imp 3938 3680
spec 115 2342 2367
spec 3939 2342 3940
refl 2342
law 3942
mp 3937 3941 3943
mp 3909 3936 3944
mp 3808 3905 3945
mp 3695 3802 3946
mp 3670 3688 3947
spec 3939 2343 3940
mp 2344 3949 2367
mp 3666 3948 3950
mp 3610 3660 3951
mp 3589 3606 3952
mp 3569 3582 3953
= 3344 117
imp 3955 89
all 3956
imp 3957 89
= 238 283
imp 3959 89
all 3960
imp 3961 89
+ 260 1
= 3963 5
imp 3964 89
all 3965
imp 3966 89
imp 3967 382
imp 3569 3968
imp 113 382
imp 378 3970
all 3971
spec 130 51 2367
spec 3972 132 3973
spec 3969 17 3974
= 0 132
imp 3976 89
= 2 283
imp 3978 89
all 3979
imp 3980 89
= 0 1
imp 3982 89
imp 3983 382
imp 102 3984
spec 215 0 2367
spec 3985 132 3986
spec 102 132 2367
mp 3981 3987 3988
refl 0
law 3990
subst 196 0 132 2367 3991
mp 2348 2367 3992
intro 3993
mp 3977 3989 3994
mp 3962 3975 3995
imp 2433 1898
imp 3997 89
imp 3998 89
imp 1867 3999
imp 4000 89
imp 4001 89
imp 253 4002
imp 4003 89
imp 4004 89
imp 237 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 3967
= 939 2592
imp 4021 89
all 4022
imp 4023 89
+ 2597 260
= 132 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
= 956 2607
imp 4033 89
all 4034
imp 4035 89
+ 2612 283
= 17 4037
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 4036 4042
imp 4043 89
imp 4044 89
imp 4032 4045
imp 4046 89
imp 4047 89
imp 2590 4048
imp 4049 89
imp 4050 89
imp 253 4051
imp 4052 89
imp 4053 89
imp 237 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
+ 267 1
= 4069 5
imp 4070 89
all 4071
imp 4072 89
imp 4068 4073
all 4074
imp 893 2762
all 4076
all 4077
all 4078
imp 4079 975
imp 4080 89
imp 4081 89
imp 253 4082
imp 4083 89
imp 4084 89
imp 237 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 126
all 4100
all 4101
+ 2896 897
s 4103
+ 4104 1
= 4105 302
imp 4106 89
all 4107
imp 4108 89
+ 307 4103
= 267 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 2929
imp 4118 89
imp 292 4119
imp 276 4120
imp 893 4121
all 4122
all 4123
all 4124
imp 4125 975
imp 4126 89
imp 4127 89
imp 253 4128
imp 4129 89
imp 4130 89
imp 237 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 126
all 4146
all 4147
all 4148
imp 3343 4149
spec 2336 260 2367
spec 4150 283 4151
mp 2341 4152 2367
spec 4102 132 4153
spec 4075 117 4154
spec 4020 17 4155
mp 1783 4156 2367
mp 3958 3996 4157
mp 641 3954 4158
mp 3512 3565 4159
mp 3409 3508 4160
= 2314 2314
= 2535 1
imp 4163 3490
spec 115 2314 2367
spec 4164 2314 4165
refl 2314
law 4167
mp 4162 4166 4168
mp 3481 4161 4169
mp 3409 3476 4170
mp 3243 3403 4171
subst 2401 2314 5 3237 4172
mp 2390 2421 4173
= 5 2345
imp 1320 126
spec 115 5 2367
spec 4176 2345 4177
= 1 2375
subst 4179 2345 5 2367 3311
mp 4175 4178 4180
mp 2386 4174 4181
mp 2381 2382 4182
intro 4183
dne 4184
mp 2351 2367 4185
intro 4186
= 267 1
* 221 1
= 4189 221
= 1 132
= 117 51
imp 1266 89
imp 4192 4193
imp 259 1514
all 4195
all 4196
all 4197
= 1734 224
imp 4199 89
all 4200
imp 4201 89
+ 229 295
= 132 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
= 1747 240
imp 4211 89
all 4212
imp 4213 89
+ 245 267
= 17 4215
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
imp 4214 4220
imp 4221 89
imp 4222 89
imp 4210 4223
imp 4224 89
imp 4225 89
imp 4198 4226
imp 4227 89
imp 4228 89
imp 253 4229
imp 4230 89
imp 4231 89
imp 237 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 259 1835
all 4247
all 4248
all 4249
= 2091 224
imp 4251 89
all 4252
imp 4253 89
+ 229 293
= 132 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 1664
imp 4263 89
imp 4264 89
imp 4250 4265
imp 4266 89
imp 4267 89
imp 253 4268
imp 4269 89
imp 4270 89
imp 237 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
= 132 51
imp 4286 197
imp 4287 89
imp 4285 4288
imp 259 2586
all 4290
all 4291
all 4292
imp 4293 1667
imp 4294 89
imp 4295 89
imp 253 4296
imp 4297 89
imp 4298 89
imp 237 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 1690
all 4314
+ 2725 1599
s 4316
+ 4317 1
= 4318 302
imp 4319 89
all 4320
imp 4321 89
+ 307 4316
= 267 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4322 4328
imp 4329 89
imp 4330 2758
imp 4331 89
imp 292 4332
imp 276 4333
imp 259 4334
all 4335
all 4336
all 4337
imp 4338 1667
imp 4339 89
imp 4340 89
imp 253 4341
imp 4342 89
imp 4343 89
imp 237 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 1690
all 4359
all 4360
spec 1694 260 2367
spec 4361 283 4362
spec 4315 117 4363
spec 4289 17 4364
= 255 295
imp 4366 89
all 4367
imp 4368 89
imp 4369 1835
all 4370
all 4371
all 4372
* 709 117
s 4374
= 2091 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 293
= 132 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
* 709 5
s 4389
= 1734 4390
imp 4391 89
all 4392
imp 4393 89
* 1 4390
+ 4395 295
= 17 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
imp 4394 4401
imp 4402 89
imp 4403 89
imp 4388 4404
imp 4405 89
imp 4406 89
imp 4373 4407
imp 4408 89
imp 4409 89
imp 253 4410
imp 4411 89
imp 4412 89
imp 237 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
subst 4427 132 0 2367 2367
mp 4246 4365 4428
mp 4192 2367 2367
intro 4430
intro 4431
mp 4194 4429 4432
intro 4433
dne 4434
refl 117
law 4436
subst 4191 117 51 4435 4437
* 221 51
= 4439 1
* 3583 51
= 4441 1
spec 3880 51 3886
subst 4442 3844 3583 3857 4443
= 4439 52
refl 4439
law 4446
subst 4445 221 3583 3655 4447
subst 4440 4441 3583 4444 4448
subst 4440 3583 221 3658 4449
subst 4190 51 117 4438 4450
subst 1320 2345 221 4451 4180
subst 4163 5 221 4452 3237
+ 3395 2534
= 267 4454
* 51 267
* 260 1
+ 4456 4457
= 267 4458
mp 1266 2367 2367
intro 4460
intro 4461
mp 4194 4429 4462
intro 4463
dne 4464
refl 17
law 4466
subst 1332 17 0 4465 4467
* 260 0
+ 4456 4469
= 1 4470
* 51 260
* 283 0
+ 4472 4473
= 4470 1
+ 260 0
add0 260
law 4477
+ 260 4473
+ 267 4469
= 4480 4069
mul0 283
law 4482
refl 4479
law 4484
subst 4481 4473 0 4483 4485
+ 1 4469
= 4470 4487
spec 56 260 2367
refl 4474
law 4490
subst 4488 4472 260 4489 4491
subst 4475 4479 4476 4486 4492
subst 4475 4476 260 4478 4493
subst 4471 4474 260 4494 4491
subst 4459 0 17 4468 4495
subst 4455 51 117 4438 4496
subst 4188 2314 221 4453 4497
mp 2347 2367 4498
mp 2348 4499 2367
intro 4500
mp 2351 2367 4501
intro 4502
mp 2349 4187 4503
intro 4504
dne 4505
intro 4506
intro 4507
intro 4508
intro 4509
intro 4510
gen 4511
gen 4512
gen 4513
gen 4514
gen 4515
gen 4516
gen 4517
mp 2363 2374 4518
intro 4519
imp 1470 1929
all 4521
all 4522
imp 2333 4523
all 4524
imp 1687 102
all 4526
all 4527
ind 2333
spec 102 1 2367
intro 4530
gen 4531
gen 4532
mp 4528 4529 4533
= 255 1949
imp 4535 89
all 4536
imp 4537 89
* 17 1477
* 894 5
+ 4539 4540
s 4541
+ 4542 1
= 4543 302
imp 4544 89
all 4545
imp 4546 89
+ 307 4541
= 267 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4547 4553
imp 4554 89
* 5 1477
+ 17 4556
s 4557
+ 4558 1
= 4559 321
imp 4560 89
all 4561
imp 4562 89
+ 326 4557
= 283 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4563 4569
imp 4570 89
imp 4571 89
imp 4555 4572
imp 4573 89
imp 292 4574
imp 276 4575
imp 4538 4576
all 4577
all 4578
all 4579
s 1733
* 4581 117
s 4582
= 1747 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 267
= 132 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
* 4581 5
s 4597
= 956 4598
imp 4599 89
all 4600
imp 4601 89
* 1 4598
+ 4603 283
= 17 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4602 4609
imp 4610 89
imp 4611 89
imp 4596 4612
imp 4613 89
imp 4614 89
imp 4580 4615
imp 4616 89
imp 4617 89
imp 253 4618
imp 4619 89
imp 4620 89
imp 237 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
* 5 267
+ 4636 4457
= 132 4637
+ 5 3395
= 17 4639
imp 4640 89
imp 4638 4641
imp 4642 89
imp 4643 89
imp 1921 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4635 4652
* 5 295
+ 4654 3394
= 117 4655
* 1 295
+ 5 4657
= 17 4658
imp 4659 89
imp 4656 4660
imp 4661 89
imp 4662 89
imp 4068 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 2311 4671
all 4672
imp 1000 1835
all 4674
all 4675
all 4676
imp 4677 1450
imp 4678 89
imp 4679 89
imp 253 4680
imp 4681 89
imp 4682 89
imp 237 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 1474 2762
all 4698
all 4699
all 4700
imp 4701 1553
imp 4702 89
imp 4703 89
imp 253 4704
imp 4705 89
imp 4706 89
imp 237 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
* 295 1
+ 316 4722
= 117 4723
* 1 293
+ 5 4725
= 17 4726
imp 4727 89
imp 4724 4728
imp 4729 89
imp 4730 89
imp 4721 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4697 4739
all 4740
all 4741
+ 2549 897
s 4743
+ 4744 1
= 4745 302
imp 4746 89
all 4747
imp 4748 89
+ 307 4743
= 267 4750
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4749 4755
imp 4756 89
imp 4757 2582
imp 4758 89
imp 292 4759
imp 276 4760
imp 1000 4761
all 4762
all 4763
all 4764
imp 4765 1450
imp 4766 89
imp 4767 89
imp 253 4768
imp 4769 89
imp 4770 89
imp 237 4771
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
+ 2896 1478
s 4786
+ 4787 1
= 4788 302
imp 4789 89
all 4790
imp 4791 89
+ 307 4786
= 267 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
imp 4800 2929
imp 4801 89
imp 292 4802
imp 276 4803
imp 1474 4804
all 4805
all 4806
all 4807
imp 4808 1553
imp 4809 89
imp 4810 89
imp 253 4811
imp 4812 89
imp 4813 89
imp 237 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
* 5 889
+ 4829 1132
= 117 4830
* 1 889
+ 5 4832
= 17 4833
imp 4834 89
imp 4831 4835
imp 4836 89
imp 4837 89
imp 4828 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4785 4846
all 4847
all 4848
all 4849
spec 1596 132 2367
spec 4850 117 4851
spec 4742 17 4852
spec 4673 5 4853
spec 4653 1 4854
mp 1470 4855 2367
= 956 117
imp 4857 89
all 4858
imp 4859 89
= 939 5
imp 4861 89
all 4862
imp 4863 89
subst 1332 17 1578 2367 4467
+ 17 4636
= 7 4866
imp 4867 89
all 4868
imp 4869 89
= 956 6
imp 4871 89
all 4872
imp 4873 89
= 939 173
imp 4875 89
all 4876
imp 4877 89
imp 191 4864
imp 4878 4879
= 1747 17
imp 4881 89
all 4882
imp 4883 89
= 1747 5
imp 4885 89
all 4886
imp 4887 89
imp 113 4888
imp 4884 4889
all 4890
spec 130 707 2367
spec 4891 198 4892
spec 4880 1578 4893
= 939 6
imp 4895 89
all 4896
imp 4897 89
imp 3967 4898
spec 180 132 2367
spec 4899 1 4900
= 1747 1869
imp 4902 89
all 4903
imp 4904 89
+ 1874 267
= 132 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4905 4911
imp 4912 89
imp 4913 1898
imp 4914 89
imp 4915 89
imp 1867 4916
imp 4917 89
imp 4918 89
imp 253 4919
imp 4920 89
imp 4921 89
imp 237 4922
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
imp 4936 3967
spec 4075 5 2367
spec 4937 1 4938
mp 1573 4939 2367
mp 3348 4901 4940
mp 4874 4894 4941
* 17 267
* 260 5
+ 4943 4944
= 174 4945
imp 4946 89
all 4947
imp 4948 89
imp 4870 89
imp 4949 4950
* 117 295
+ 4952 3574
= 255 4953
imp 4954 89
all 4955
imp 4956 89
+ 117 4654
= 7 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4957 4963
imp 4964 89
imp 4936 4965
imp 3343 4966
= 174 297
imp 4968 89
all 4969
imp 4970 89
= 7 317
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4971 4976
imp 4977 89
imp 4068 4978
imp 3358 4979
all 4980
= 222 889
imp 4982 89
all 4983
imp 4984 89
+ 3026 3361
= 174 4986
imp 4987 89
all 4988
imp 4989 89
+ 17 4829
= 7 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4099 4998
imp 4985 4999
all 5000
all 5001
= 222 896
imp 5003 89
all 5004
imp 5005 89
+ 1598 1155
= 174 5007
imp 5008 89
all 5009
imp 5010 89
= 7 1616
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5011 5016
imp 5017 89
imp 4145 5018
imp 5006 5019
all 5020
all 5021
all 5022
spec 1731 260 2367
spec 5023 283 5024
spec 5002 132 5025
spec 4981 5 5026
spec 4967 1 5027
mp 2341 5028 2367
mp 1573 5029 2367
mp 4870 2367 2367
intro 5031
intro 5032
mp 4951 5030 5033
intro 5034
dne 5035
mp 4870 4942 5036
subst 4864 1578 17 4865 5037
intro 5038
mp 1579 2367 2367
intro 5040
intro 5041
mp 1581 2367 5042
intro 5043
dne 5044
mp 1579 5039 5045
intro 5046
mp 1576 2367 2367
intro 5048
intro 5049
mp 1581 2367 5050
intro 5051
dne 5052
mp 1576 5047 5053
intro 5054
mp 1582 2367 2367
intro 5056
intro 5057
mp 1584 2367 5058
intro 5059
dne 5060
mp 1582 5055 5061
intro 5062
mp 1573 2367 2367
intro 5064
intro 5065
mp 1584 2367 5066
intro 5067
dne 5068
mp 1573 5063 5069
intro 5070
mp 1585 5071 2367
mp 4860 2367 5072
intro 5073
gen 5074
mp 1587 2367 5075
intro 5076
dne 5077
mp 1925 2367 5078
intro 5079
gen 5080
mp 1590 4856 5081
intro 5082
dne 5083
intro 5084
gen 5085
gen 5086
intro 5087
gen 5088
mp 4525 4534 5089
intro 5090
gen 5091
gen 5092
mp 2337 4520 5093
intro 5094
= 939 2768
imp 5096 89
all 5097
imp 5098 89
+ 2773 260
= 132 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
= 956 2783
imp 5108 89
all 5109
imp 5110 89
+ 2788 283
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5111 5117
imp 5118 89
imp 5119 89
imp 5107 5120
imp 5121 89
imp 5122 89
imp 2766 5123
imp 5124 89
imp 5125 89
imp 253 5126
imp 5127 89
imp 5128 89
imp 237 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
= 132 4723
imp 5144 4728
imp 5145 89
imp 5146 89
imp 5143 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 2532 5155
= 939 2142
imp 5157 89
all 5158
imp 5159 89
+ 2147 260
= 132 5161
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
imp 5160 5166
imp 5167 89
= 956 2157
imp 5169 89
all 5170
imp 5171 89
+ 2162 283
= 17 5173
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 5172 5178
imp 5179 89
imp 5180 89
imp 5168 5181
imp 5182 89
imp 5183 89
imp 2937 5184
imp 5185 89
imp 5186 89
imp 253 5187
imp 5188 89
imp 5189 89
imp 237 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
* 293 1
+ 4829 5205
= 117 5206
imp 5207 4835
imp 5208 89
imp 5209 89
imp 5204 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 2707 5218
all 5219
imp 1000 2762
all 5221
all 5222
all 5223
imp 5224 1450
imp 5225 89
imp 5226 89
imp 253 5227
imp 5228 89
imp 5229 89
imp 237 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 3078 1553
imp 5245 89
imp 5246 89
imp 253 5247
imp 5248 89
imp 5249 89
imp 237 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
* 889 1
+ 1615 5265
= 117 5266
* 1 896
+ 5 5268
= 17 5269
imp 5270 89
imp 5267 5271
imp 5272 89
imp 5273 89
imp 5264 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5244 5282
all 5283
all 5284
imp 1000 4121
all 5286
all 5287
all 5288
imp 5289 1450
imp 5290 89
imp 5291 89
imp 253 5292
imp 5293 89
imp 5294 89
imp 237 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 3160 1553
imp 5310 89
imp 5311 89
imp 253 5312
imp 5313 89
imp 5314 89
imp 237 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
+ 913 1132
= 117 5330
* 1 894
+ 5 5332
= 17 5333
imp 5334 89
imp 5331 5335
imp 5336 89
imp 5337 89
imp 5329 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5309 5346
all 5347
all 5348
all 5349
spec 1596 260 2367
spec 5350 283 5351
spec 5285 132 5352
spec 5220 5 5353
spec 5156 1 5354
mp 2311 5355 2367
= 5 2538
imp 5357 89
imp 2536 5358
imp 5359 89
= 117 2710
= 17 2713
imp 5362 89
imp 5361 5363
imp 5364 89
= 132 1
+ 4725 296
= 5367 1007
= 5 283
imp 4191 89
imp 5369 5370
= 1747 2768
imp 5372 89
all 5373
imp 5374 89
+ 2773 267
= 132 5376
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 5375 5381
imp 5382 89
= 939 2783
imp 5384 89
all 5385
imp 5386 89
+ 2788 260
= 17 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5387 5393
imp 5394 89
imp 5395 89
imp 5383 5396
imp 5397 89
imp 5398 89
imp 2766 5399
imp 5400 89
imp 5401 89
imp 253 5402
imp 5403 89
imp 5404 89
imp 237 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 2781 5120
imp 5420 89
imp 5421 89
imp 2766 5422
imp 5423 89
imp 5424 89
imp 253 5425
imp 5426 89
imp 5427 89
imp 237 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
= 17 260
imp 5443 192
imp 5444 89
imp 5442 5445
imp 5419 5446
imp 5204 1323
imp 2957 5448
all 5449
imp 2070 3074
all 5451
all 5452
all 5453
= 2091 2077
imp 5455 89
all 5456
imp 5457 89
+ 2082 293
= 132 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
= 1747 2093
imp 5467 89
all 5468
imp 5469 89
+ 2098 267
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 5466 5479
imp 5480 89
imp 5481 89
imp 5454 5482
imp 5483 89
imp 5484 89
imp 253 5485
imp 5486 89
imp 5487 89
imp 237 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
= 939 2077
imp 5503 89
all 5504
imp 5505 89
+ 2082 260
= 132 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
= 956 2093
imp 5515 89
all 5516
imp 5517 89
+ 2098 283
= 17 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5518 5524
imp 5525 89
imp 5526 89
imp 5514 5527
imp 5528 89
imp 5529 89
imp 5454 5530
imp 5531 89
imp 5532 89
imp 253 5533
imp 5534 89
imp 5535 89
imp 237 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
= 132 5
imp 5551 1321
imp 5552 89
imp 5550 5553
imp 5502 5554
all 5555
all 5556
= 1734 2013
imp 5558 89
all 5559
imp 5560 89
+ 2018 295
= 132 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5561 5567
imp 5568 89
= 1747 2028
imp 5570 89
all 5571
imp 5572 89
+ 2033 267
= 17 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5573 5579
imp 5580 89
imp 5581 89
imp 5569 5582
imp 5583 89
imp 5584 89
imp 2008 5585
imp 5586 89
imp 5587 89
imp 253 5588
imp 5589 89
imp 5590 89
imp 237 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
= 939 2013
imp 5606 89
all 5607
imp 5608 89
+ 2018 260
= 132 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5609 5615
imp 5616 89
= 956 2028
imp 5618 89
all 5619
imp 5620 89
+ 2033 283
= 17 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
imp 5629 89
imp 5617 5630
imp 5631 89
imp 5632 89
imp 2008 5633
imp 5634 89
imp 5635 89
imp 253 5636
imp 5637 89
imp 5638 89
imp 237 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 1323
imp 5605 5654
all 5655
all 5656
all 5657
v n21
* 17 5659
* 1965 5
+ 5660 5661
s 5662
+ 5663 1
= 5664 302
imp 5665 89
all 5666
imp 5667 89
+ 307 5662
= 267 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5668 5674
imp 5675 89
* 5 5659
+ 17 5677
s 5678
+ 5679 1
= 5680 321
imp 5681 89
all 5682
imp 5683 89
+ 326 5678
= 283 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5684 5690
imp 5691 89
imp 5692 89
imp 5676 5693
imp 5694 89
imp 292 5695
imp 276 5696
imp 1474 5697
all 5698
all 5699
all 5700
imp 5701 1763
imp 5702 89
imp 5703 89
imp 253 5704
imp 5705 89
imp 5706 89
imp 237 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5701 1553
imp 5722 89
imp 5723 89
imp 253 5724
imp 5725 89
imp 5726 89
imp 237 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 1323
imp 5721 5742
all 5743
all 5744
all 5745
all 5746
v n22
* 17 5748
+ 5749 1478
s 5750
+ 5751 1
= 5752 302
imp 5753 89
all 5754
imp 5755 89
+ 307 5750
= 267 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
* 5 5748
+ 17 5765
s 5766
+ 5767 1
= 5768 321
imp 5769 89
all 5770
imp 5771 89
+ 326 5766
= 283 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5772 5778
imp 5779 89
imp 5780 89
imp 5764 5781
imp 5782 89
imp 292 5783
imp 276 5784
imp 1474 5785
all 5786
all 5787
all 5788
imp 5789 1763
imp 5790 89
imp 5791 89
imp 253 5792
imp 5793 89
imp 5794 89
imp 237 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5789 1553
imp 5810 89
imp 5811 89
imp 253 5812
imp 5813 89
imp 5814 89
imp 237 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 1323
imp 5809 5830
all 5831
all 5832
all 5833
all 5834
all 5835
spec 1791 295 2367
spec 5836 267 5837
spec 5747 260 5838
spec 5658 5 5839
spec 5557 1 5840
spec 5450 283 5841
spec 5447 132 5842
mp 4068 5843 2367
mp 2644 5844 2367
mp 5369 2367 2367
intro 5846
intro 5847
mp 5371 5845 5848
intro 5849
dne 5850
subst 1359 5 283 5851 3236
+ 1005 4722
= 5853 1007
= 1 5
mp 4191 2367 2367
intro 5856
intro 5857
mp 5371 5845 5858
intro 5859
dne 5860
refl 1
law 5862
subst 5855 1 132 5861 5863
refl 2710
law 5865
subst 5854 132 1 5864 5866
subst 5368 283 5 5852 5867
subst 5366 4655 2710 5868 2367
mp 5361 2367 5869
= 117 1
+ 1 316
= 5872 1027
+ 260 4725
= 5874 1027
refl 2713
law 5876
subst 5875 132 1 5864 5877
subst 5873 283 5 5852 5878
subst 5871 4658 2713 5879 2367
mp 5362 5870 5880
intro 5881
intro 5882
mp 4659 2367 2367
intro 5884
intro 5885
mp 4661 2367 5886
intro 5887
dne 5888
mp 4659 5883 5889
intro 5890
mp 4656 2367 2367
intro 5892
intro 5893
mp 4661 2367 5894
intro 5895
dne 5896
mp 4656 5891 5897
intro 5898
mp 4662 2367 2367
intro 5900
intro 5901
mp 4664 2367 5902
intro 5903
dne 5904
mp 4662 5899 5905
intro 5906
mp 4068 2367 2367
intro 5908
intro 5909
mp 4664 2367 5910
intro 5911
dne 5912
mp 4068 5907 5913
intro 5914
mp 4665 5915 2367
mp 5365 2367 5916
intro 5917
gen 5918
mp 4667 2367 5919
intro 5920
dne 5921
mp 5360 2367 5922
intro 5923
gen 5924
mp 4670 5356 5925
intro 5926
dne 5927
intro 5928
intro 5929
gen 5930
gen 5931
gen 5932
gen 5933
gen 5934
gen 5935
gen 5936
mp 2330 5095 5937
intro 5938
= 1 295
imp 2348 5940
+ 1132 5
= 5942 293
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 1313 5947
imp 5948 89
imp 3962 5949
imp 5950 89
imp 5941 5951
imp 5952 89
imp 5953 5940
= 1734 132
imp 5955 89
all 5956
imp 5957 89
+ 293 1129
+ 293 1132
= 5959 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
+ 889 69
+ 889 70
= 5968 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
= 2091 5
imp 5977 89
all 5978
imp 5979 89
= 1 293
imp 1267 5981
= 1361 889
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 530 5987
imp 5988 89
imp 378 5989
imp 5990 89
imp 5982 5991
imp 5992 89
imp 5993 5981
all 5994
imp 5980 5995
imp 5976 5996
+ 896 69
= 5998 1386
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
= 1 889
imp 1267 6006
= 1361 896
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 530 6012
imp 6013 89
imp 378 6014
imp 6015 89
imp 6007 6016
imp 6017 89
imp 6018 1359
all 6019
imp 191 6020
imp 6005 6021
all 6022
spec 1411 267 2367
spec 6023 267 6024
spec 5997 117 6025
+ 17 4944
+ 17 4457
= 6027 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
spec 1421 117 2367
spec 6035 267 6036
mp 5967 6026 6037
= 3963 132
imp 6039 89
all 6040
imp 6041 89
= 1734 260
imp 6043 89
all 6044
imp 6045 89
= 2091 267
imp 6047 89
all 6048
imp 6049 89
imp 4073 5980
imp 6050 6051
= 1955 17
imp 6053 89
all 6054
imp 6055 89
= 1955 5
imp 6057 89
all 6058
imp 6059 89
imp 113 6060
imp 6056 6061
all 6062
spec 130 940 2367
spec 6063 283 6064
spec 6052 117 6065
= 1747 283
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6046 6071
= 2010 896
imp 6073 89
all 6074
imp 6075 89
= 255 1967
imp 6077 89
all 6078
imp 6079 89
imp 6080 5697
all 6081
all 6082
all 6083
+ 2140 1
* 2958 117
s 6086
= 6085 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 1477
= 132 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
* 2958 5
s 6101
= 2010 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 894
= 17 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
imp 6115 89
imp 6100 6116
imp 6117 89
imp 6118 89
imp 6084 6119
imp 6120 89
imp 6121 89
imp 253 6122
imp 6123 89
imp 6124 89
imp 237 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 1964 5697
all 6140
all 6141
all 6142
= 1950 2013
imp 6144 89
all 6145
imp 6146 89
+ 2018 896
= 132 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6147 6153
imp 6154 89
imp 6155 5630
imp 6156 89
imp 6157 89
imp 6143 6158
imp 6159 89
imp 6160 89
imp 253 6161
imp 6162 89
imp 6163 89
imp 237 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
= 1734 5
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
imp 6050 6183
imp 6184 89
imp 6178 6185
imp 6139 6186
imp 6076 6187
= 6085 894
imp 6189 89
all 6190
imp 6191 89
= 255 1965
imp 6193 89
all 6194
imp 6195 89
* 5659 5
+ 5749 6197
s 6198
+ 6199 1
= 6200 302
imp 6201 89
all 6202
imp 6203 89
+ 307 6198
= 267 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 6212 5781
imp 6213 89
imp 292 6214
imp 276 6215
imp 6196 6216
all 6217
all 6218
all 6219
+ 2075 1
s 2066
* 6222 117
s 6223
= 6221 6224
imp 6225 89
all 6226
imp 6227 89
* 1 6224
+ 6229 1475
= 132 6230
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 6228 6235
imp 6236 89
* 6222 5
s 6238
= 6085 6239
imp 6240 89
all 6241
imp 6242 89
* 1 6239
+ 6244 1477
= 17 6245
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
imp 6243 6250
imp 6251 89
imp 6252 89
imp 6237 6253
imp 6254 89
imp 6255 89
imp 6220 6256
imp 6257 89
imp 6258 89
imp 253 6259
imp 6260 89
imp 6261 89
imp 237 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6080 6216
all 6277
all 6278
all 6279
= 939 6087
imp 6281 89
all 6282
imp 6283 89
+ 6092 260
= 132 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6284 6290
imp 6291 89
= 956 6102
imp 6293 89
all 6294
imp 6295 89
+ 6107 283
= 17 6297
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 6296 6302
imp 6303 89
imp 6304 89
imp 6292 6305
imp 6306 89
imp 6307 89
imp 6280 6308
imp 6309 89
imp 6310 89
imp 253 6311
imp 6312 89
imp 6313 89
imp 237 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 5980 89
imp 6056 6329
imp 6330 89
imp 6328 6331
imp 6276 6332
imp 6192 6333
all 6334
= 6221 1477
imp 6336 89
all 6337
imp 6338 89
= 255 5659
imp 6340 89
all 6341
imp 6342 89
v n23
* 17 6344
* 5748 5
+ 6345 6346
s 6347
+ 6348 1
= 6349 302
imp 6350 89
all 6351
imp 6352 89
+ 307 6347
= 267 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
* 5 6344
+ 17 6362
s 6363
+ 6364 1
= 6365 321
imp 6366 89
all 6367
imp 6368 89
+ 326 6363
= 283 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 6377 89
imp 6361 6378
imp 6379 89
imp 292 6380
imp 276 6381
imp 6343 6382
all 6383
all 6384
all 6385
+ 2011 1
s 1960
* 6388 117
s 6389
= 6387 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 1797
= 132 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
* 6388 5
s 6404
= 1747 6405
imp 6406 89
all 6407
imp 6408 89
* 1 6405
+ 6410 267
= 17 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6409 6416
imp 6417 89
imp 6418 89
imp 6403 6419
imp 6420 89
imp 6421 89
imp 6386 6422
imp 6423 89
imp 6424 89
imp 253 6425
imp 6426 89
imp 6427 89
imp 237 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6196 6382
all 6443
all 6444
all 6445
= 939 6224
imp 6447 89
all 6448
imp 6449 89
+ 6229 260
= 132 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6450 6456
imp 6457 89
= 956 6239
imp 6459 89
all 6460
imp 6461 89
+ 6244 283
= 17 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 6462 6468
imp 6469 89
imp 6470 89
imp 6458 6471
imp 6472 89
imp 6473 89
imp 6446 6474
imp 6475 89
imp 6476 89
imp 253 6477
imp 6478 89
imp 6479 89
imp 237 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
= 1950 17
imp 6495 89
all 6496
imp 6497 89
imp 6498 1930
imp 6499 89
imp 6494 6500
imp 6442 6501
imp 6339 6502
all 6503
all 6504
= 6387 1475
imp 6506 89
all 6507
imp 6508 89
= 255 5748
imp 6510 89
all 6511
imp 6512 89
v n24
* 17 6514
* 6344 5
+ 6515 6516
s 6517
+ 6518 1
= 6519 302
imp 6520 89
all 6521
imp 6522 89
+ 307 6517
= 267 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
* 5 6514
+ 17 6532
s 6533
+ 6534 1
= 6535 321
imp 6536 89
all 6537
imp 6538 89
+ 326 6533
= 283 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
imp 6531 6548
imp 6549 89
imp 292 6550
imp 276 6551
imp 6513 6552
all 6553
all 6554
all 6555
s 1967
* 6557 117
s 6558
= 1734 6559
imp 6560 89
all 6561
imp 6562 89
* 1 6559
+ 6564 295
= 132 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6563 6570
imp 6571 89
* 6557 5
s 6573
= 1747 6574
imp 6575 89
all 6576
imp 6577 89
* 1 6574
+ 6579 267
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 89
imp 6572 6588
imp 6589 89
imp 6590 89
imp 6556 6591
imp 6592 89
imp 6593 89
imp 253 6594
imp 6595 89
imp 6596 89
imp 237 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6343 6552
all 6612
all 6613
all 6614
= 939 6390
imp 6616 89
all 6617
imp 6618 89
+ 6395 260
= 132 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6619 6625
imp 6626 89
= 956 6405
imp 6628 89
all 6629
imp 6630 89
+ 6410 283
= 17 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6631 6637
imp 6638 89
imp 6639 89
imp 6627 6640
imp 6641 89
imp 6642 89
imp 6615 6643
imp 6644 89
imp 6645 89
imp 253 6646
imp 6647 89
imp 6648 89
imp 237 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 1932
imp 6611 6664
imp 6509 6665
all 6666
all 6667
all 6668
= 956 1797
imp 6670 89
all 6671
imp 6672 89
v n25
* 17 6674
* 6514 5
+ 6675 6676
s 6677
+ 6678 1
= 6679 302
imp 6680 89
all 6681
imp 6682 89
+ 307 6677
= 267 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
* 5 6674
+ 17 6692
s 6693
+ 6694 1
= 6695 321
imp 6696 89
all 6697
imp 6698 89
+ 326 6693
= 283 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
imp 6707 89
imp 6691 6708
imp 6709 89
imp 292 6710
imp 276 6711
imp 1474 6712
all 6713
all 6714
all 6715
imp 6716 1763
imp 6717 89
imp 6718 89
imp 253 6719
imp 6720 89
imp 6721 89
imp 237 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6513 6712
all 6737
all 6738
all 6739
= 939 6559
imp 6741 89
all 6742
imp 6743 89
+ 6564 260
= 132 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
= 956 6574
imp 6753 89
all 6754
imp 6755 89
+ 6579 283
= 17 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6756 6762
imp 6763 89
imp 6764 89
imp 6752 6765
imp 6766 89
imp 6767 89
imp 6740 6768
imp 6769 89
imp 6770 89
imp 253 6771
imp 6772 89
imp 6773 89
imp 237 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 1932
imp 6736 6789
imp 6673 6790
all 6791
all 6792
all 6793
all 6794
v n26
* 17 6796
* 6674 5
+ 6797 6798
s 6799
+ 6800 1
= 6801 302
imp 6802 89
all 6803
imp 6804 89
+ 307 6799
= 267 6806
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6805 6811
imp 6812 89
* 5 6796
+ 17 6814
s 6815
+ 6816 1
= 6817 321
imp 6818 89
all 6819
imp 6820 89
+ 326 6815
= 283 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6829 89
imp 6813 6830
imp 6831 89
imp 292 6832
imp 276 6833
imp 1474 6834
all 6835
all 6836
all 6837
imp 6838 1763
imp 6839 89
imp 6840 89
imp 253 6841
imp 6842 89
imp 6843 89
imp 237 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 1863 6834
all 6859
all 6860
all 6861
imp 6862 1901
imp 6863 89
imp 6864 89
imp 253 6865
imp 6866 89
imp 6867 89
imp 237 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 1932
imp 6858 6883
imp 1796 6884
all 6885
all 6886
all 6887
all 6888
all 6889
= 222 1475
imp 6891 89
all 6892
imp 6893 89
v n27
* 17 6895
+ 6896 1799
s 6897
+ 6898 1
= 6899 302
imp 6900 89
all 6901
imp 6902 89
+ 307 6897
= 267 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
* 5 6895
+ 17 6912
s 6913
+ 6914 1
= 6915 321
imp 6916 89
all 6917
imp 6918 89
+ 326 6913
= 283 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6919 6925
imp 6926 89
imp 6927 89
imp 6911 6928
imp 6929 89
imp 292 6930
imp 276 6931
imp 1474 6932
all 6933
all 6934
all 6935
imp 6936 1763
imp 6937 89
imp 6938 89
imp 253 6939
imp 6940 89
imp 6941 89
imp 237 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
imp 6953 89
all 6954
imp 6955 89
imp 1863 6932
all 6957
all 6958
all 6959
imp 6960 1901
imp 6961 89
imp 6962 89
imp 253 6963
imp 6964 89
imp 6965 89
imp 237 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 1932
imp 6956 6981
imp 1796 6982
all 6983
all 6984
all 6985
all 6986
all 6987
all 6988
imp 6894 6989
spec 1943 894 2367
spec 6990 896 6991
mp 1948 6992 2367
spec 6890 293 6993
spec 6795 889 6994
spec 6669 267 6995
spec 6505 260 6996
spec 6335 283 6997
spec 6188 132 6998
mp 1954 6999 2367
mp 2065 7000 2367
mp 2130 7001 2367
mp 6046 2367 2367
intro 7003
intro 7004
mp 6072 7002 7005
intro 7006
dne 7007
mp 6046 6066 7008
= 939 132
imp 7010 89
all 7011
imp 7012 89
= 3963 938
imp 7014 89
all 7015
imp 7016 89
= 4069 940
imp 7018 89
all 7019
imp 7020 89
imp 4888 4073
imp 7021 7022
+ 295 1
= 7024 17
imp 7025 89
all 7026
imp 7027 89
= 7024 5
imp 7029 89
all 7030
imp 7031 89
imp 113 7032
imp 7028 7033
all 7034
spec 130 283 2367
spec 7035 709 7036
spec 7023 117 7037
spec 107 283 2367
mp 7017 7038 7039
imp 4860 89
imp 7013 7041
= 1955 2028
imp 7043 89
all 7044
imp 7045 89
+ 2033 889
= 17 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7046 7052
imp 7053 89
imp 7054 89
imp 6155 7055
imp 7056 89
imp 7057 89
imp 6143 7058
imp 7059 89
imp 7060 89
imp 253 7061
imp 7062 89
imp 7063 89
imp 237 7064
imp 7065 89
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 2070 5697
all 7079
all 7080
all 7081
imp 5466 5527
imp 7083 89
imp 7084 89
imp 7082 7085
imp 7086 89
imp 7087 89
imp 253 7088
imp 7089 89
imp 7090 89
imp 237 7091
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
imp 7102 89
all 7103
imp 7104 89
imp 4864 89
imp 6070 7106
imp 7107 89
imp 7105 7108
imp 7078 7109
imp 1954 7110
= 2010 6087
imp 7112 89
all 7113
imp 7114 89
+ 6092 894
= 132 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7115 7121
imp 7122 89
= 1950 6102
imp 7124 89
all 7125
imp 7126 89
+ 6107 896
= 17 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7127 7133
imp 7134 89
imp 7135 89
imp 7123 7136
imp 7137 89
imp 7138 89
imp 6280 7139
imp 7140 89
imp 7141 89
imp 253 7142
imp 7143 89
imp 7144 89
imp 237 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 1964 6216
all 7160
all 7161
all 7162
imp 7163 5633
imp 7164 89
imp 7165 89
imp 253 7166
imp 7167 89
imp 7168 89
imp 237 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
= 1734 17
imp 7184 89
all 7185
imp 7186 89
imp 4888 89
imp 7187 7188
imp 7189 89
imp 7183 7190
imp 7159 7191
imp 6076 7192
all 7193
= 6085 6224
imp 7195 89
all 7196
imp 7197 89
+ 6229 1477
= 132 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7198 7204
imp 7205 89
= 1747 6239
imp 7207 89
all 7208
imp 7209 89
+ 6244 267
= 17 7211
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
imp 7210 7216
imp 7217 89
imp 7218 89
imp 7206 7219
imp 7220 89
imp 7221 89
imp 6446 7222
imp 7223 89
imp 7224 89
imp 253 7225
imp 7226 89
imp 7227 89
imp 237 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 6080 6382
all 7243
all 7244
all 7245
imp 7246 6308
imp 7247 89
imp 7248 89
imp 253 7249
imp 7250 89
imp 7251 89
imp 237 7252
imp 7253 89
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
= 2091 17
imp 7267 89
all 7268
imp 7269 89
imp 7270 1930
imp 7271 89
imp 7266 7272
imp 7242 7273
imp 6192 7274
all 7275
all 7276
= 1734 6390
imp 7278 89
all 7279
imp 7280 89
+ 6395 295
= 132 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7281 7287
imp 7288 89
imp 7289 6419
imp 7290 89
imp 7291 89
imp 6615 7292
imp 7293 89
imp 7294 89
imp 253 7295
imp 7296 89
imp 7297 89
imp 237 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 6196 6552
all 7313
all 7314
all 7315
imp 7316 6474
imp 7317 89
imp 7318 89
imp 253 7319
imp 7320 89
imp 7321 89
imp 237 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 1932
imp 7312 7337
imp 6339 7338
all 7339
all 7340
all 7341
= 956 1475
imp 7343 89
all 7344
imp 7345 89
imp 6343 6712
all 7347
all 7348
all 7349
imp 7350 6643
imp 7351 89
imp 7352 89
imp 253 7353
imp 7354 89
imp 7355 89
imp 237 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 1932
imp 6736 7371
imp 7346 7372
all 7373
all 7374
all 7375
all 7376
spec 6890 295 6993
spec 7377 293 7378
spec 7342 283 7379
spec 7277 132 7380
spec 7194 117 7381
spec 7111 17 7382
mp 1959 7383 2367
mp 2130 7384 2367
mp 2194 7385 2367
mp 7013 2367 2367
intro 7387
intro 7388
mp 7042 7386 7389
intro 7390
dne 7391
mp 7013 7040 7392
mp 6042 7009 7393
mp 5958 6038 7394
spec 5954 5 7395
mp 2213 7396 2367
subst 1359 5 267 7397 3236
= 1 260
imp 2348 7399
= 5942 267
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 1313 7405
imp 7406 89
imp 3962 7407
imp 7408 89
imp 7400 7409
imp 7410 89
imp 7411 7399
+ 267 1129
+ 267 1132
= 7413 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
+ 295 69
+ 295 70
= 7422 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
= 1 267
imp 1267 7431
= 1361 295
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 530 7437
imp 7438 89
imp 378 7439
imp 7440 89
imp 7432 7441
imp 7442 89
imp 7443 7431
all 7444
imp 4888 7445
imp 7430 7446
+ 293 69
= 7448 1386
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 1267 5940
= 1361 293
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 530 7461
imp 7462 89
imp 378 7463
imp 7464 89
imp 7456 7465
imp 7466 89
imp 7467 1359
all 7468
imp 191 7469
imp 7455 7470
all 7471
spec 1411 283 2367
spec 7472 283 7473
spec 7447 117 7474
spec 6035 283 6036
mp 7421 7475 7476
mp 7013 7477 7392
spec 7412 1 7478
mp 2227 7479 2367
subst 5855 1 283 7480 5863
subst 5980 283 1 7481 7008
subst 530 267 5 7398 7482
intro 7483
intro 7484
intro 7485
intro 7486
intro 7487
intro 7488
intro 7489
intro 7490
gen 7491
gen 7492
gen 7493
gen 7494
gen 7495
gen 7496
gen 7497
gen 7498
gen 7499
gen 7500
gen 7501
gen 7502
gen 7503
mp 2248 5939 7504
intro 7505
= 956 938
imp 7507 89
all 7508
imp 7509 89
= 939 2480
imp 7511 89
all 7512
imp 7513 89
+ 2485 260
= 132 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
imp 7522 2509
imp 7523 89
imp 7524 89
imp 2477 7525
imp 7526 89
imp 7527 89
imp 253 7528
imp 7529 89
imp 7530 89
imp 237 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 1932
imp 1859 7546
imp 7510 7547
all 7548
all 7549
all 7550
all 7551
all 7552
imp 1940 7553
all 7554
= 956 0
imp 7556 89
all 7557
imp 7558 89
imp 4198 1667
imp 7560 89
imp 7561 89
imp 253 7562
imp 7563 89
imp 7564 89
imp 237 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 1932
imp 1783 7580
imp 7559 7581
all 7582
all 7583
all 7584
all 7585
all 7586
ind 1940
= 956 283
imp 7589 89
all 7590
imp 7591 89
spec 186 132 2367
= 939 0
imp 7594 89
all 7595
imp 7596 89
imp 102 4864
imp 7597 7598
spec 4891 0 4892
spec 7599 132 7600
mp 7559 7601 2367
mp 3981 7602 3988
mp 7592 7593 7603
intro 7604
dne 7605
intro 7606
intro 7607
intro 7608
gen 7609
gen 7610
gen 7611
gen 7612
gen 7613
mp 7587 7588 7614
imp 5143 4731
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
= 1747 2655
imp 7623 89
all 7624
imp 7625 89
+ 2660 267
= 132 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 7634 2684
imp 7635 89
imp 7636 89
imp 2652 7637
imp 7638 89
imp 7639 89
imp 253 7640
imp 7641 89
imp 7642 89
imp 237 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
= 132 5206
imp 7658 4835
imp 7659 89
imp 7660 89
imp 5204 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 7657 7669
imp 5550 5274
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 2883 7678
all 7679
imp 1000 2933
all 7681
all 7682
all 7683
imp 7684 1450
imp 7685 89
imp 7686 89
imp 253 7687
imp 7688 89
imp 7689 89
imp 237 7690
imp 7691 89
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 1474 2004
all 7705
all 7706
all 7707
imp 7708 1553
imp 7709 89
imp 7710 89
imp 253 7711
imp 7712 89
imp 7713 89
imp 237 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
* 896 1
+ 913 7729
= 117 7730
imp 7731 5335
imp 7732 89
imp 7733 89
imp 7728 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 7704 7742
all 7743
all 7744
+ 3037 897
s 7746
+ 7747 1
= 7748 302
imp 7749 89
all 7750
imp 7751 89
+ 307 7746
= 267 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7752 7758
imp 7759 89
imp 7760 3070
imp 7761 89
imp 292 7762
imp 276 7763
imp 1000 7764
all 7765
all 7766
all 7767
imp 7768 1450
imp 7769 89
imp 7770 89
imp 253 7771
imp 7772 89
imp 7773 89
imp 237 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
+ 5660 1478
s 7789
+ 7790 1
= 7791 302
imp 7792 89
all 7793
imp 7794 89
+ 307 7789
= 267 7796
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
imp 7795 7801
imp 7802 89
imp 7803 5693
imp 7804 89
imp 292 7805
imp 276 7806
imp 1474 7807
all 7808
all 7809
all 7810
imp 7811 1553
imp 7812 89
imp 7813 89
imp 253 7814
imp 7815 89
imp 7816 89
imp 237 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
+ 4556 1132
= 117 7832
* 1 1477
+ 5 7834
= 17 7835
imp 7836 89
imp 7833 7837
imp 7838 89
imp 7839 89
imp 7831 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7788 7848
all 7849
all 7850
all 7851
spec 1596 267 2367
spec 7852 260 7853
spec 7745 283 7854
spec 7680 5 7855
spec 7670 1 7856
mp 7545 7857 2367
imp 1925 89
imp 4860 7859
imp 7860 89
imp 7042 89
= 260 267
imp 7863 89
subst 4191 117 4723 2367 4437
= 25 4986
imp 7866 89
all 7867
imp 7868 89
= 939 17
imp 7870 89
all 7871
imp 7872 89
= 1747 117
imp 7874 89
all 7875
imp 7876 89
imp 126 4888
imp 7877 7878
imp 113 6182
imp 7187 7880
all 7881
spec 130 709 2367
spec 7882 5 7883
spec 7879 4723 7884
= 956 5
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7873 7890
imp 2548 2762
all 7892
all 7893
all 7894
imp 7895 2624
imp 7896 89
imp 7897 89
imp 253 7898
imp 7899 89
imp 7900 89
imp 237 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
= 1747 295
imp 7916 89
all 7917
imp 7918 89
= 1734 293
imp 7920 89
all 7921
imp 7922 89
imp 2724 2933
all 7924
all 7925
all 7926
= 1955 2783
imp 7928 89
all 7929
imp 7930 89
+ 2788 889
= 17 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
imp 7939 89
imp 2781 7940
imp 7941 89
imp 7942 89
imp 7927 7943
imp 7944 89
imp 7945 89
imp 253 7946
imp 7947 89
imp 7948 89
imp 237 7949
imp 7950 89
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
= 1747 2142
imp 7964 89
all 7965
imp 7966 89
+ 2147 267
= 132 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7967 7973
imp 7974 89
imp 7975 5181
imp 7976 89
imp 7977 89
imp 2937 7978
imp 7979 89
imp 7980 89
imp 253 7981
imp 7982 89
imp 7983 89
imp 237 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
all 7996
imp 7997 89
imp 7877 7106
imp 7999 89
imp 7998 8000
imp 7963 8001
imp 7923 8002
= 2091 889
imp 8004 89
all 8005
imp 8006 89
imp 2135 3074
all 8008
all 8009
all 8010
= 2010 2142
imp 8012 89
all 8013
imp 8014 89
+ 2147 894
= 132 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8015 8021
imp 8022 89
= 1950 2157
imp 8024 89
all 8025
imp 8026 89
+ 2162 896
= 17 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8027 8033
imp 8034 89
imp 8035 89
imp 8023 8036
imp 8037 89
imp 8038 89
imp 8011 8039
imp 8040 89
imp 8041 89
imp 253 8042
imp 8043 89
imp 8044 89
imp 237 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 5550 7190
imp 8059 8060
imp 8007 8061
all 8062
= 1955 896
imp 8064 89
all 8065
imp 8066 89
= 6085 2077
imp 8068 89
all 8069
imp 8070 89
+ 2082 1477
= 132 8072
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
imp 8071 8077
imp 8078 89
imp 8079 5479
imp 8080 89
imp 8081 89
imp 2074 8082
imp 8083 89
imp 8084 89
imp 253 8085
imp 8086 89
imp 8087 89
imp 237 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 5653 7272
imp 8102 8103
imp 8067 8104
all 8105
all 8106
= 1950 894
imp 8108 89
all 8109
imp 8110 89
imp 6143 5585
imp 8112 89
imp 8113 89
imp 253 8114
imp 8115 89
imp 8116 89
imp 237 8117
imp 8118 89
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 6084 6308
imp 8132 89
imp 8133 89
imp 253 8134
imp 8135 89
imp 8136 89
imp 237 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
all 8149
imp 8150 89
imp 8151 1932
imp 8131 8152
imp 8111 8153
all 8154
all 8155
all 8156
= 956 1477
imp 8158 89
all 8159
imp 8160 89
imp 1474 6216
all 8162
all 8163
all 8164
imp 8165 1763
imp 8166 89
imp 8167 89
imp 253 8168
imp 8169 89
imp 8170 89
imp 237 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 6220 6474
imp 8186 89
imp 8187 89
imp 253 8188
imp 8189 89
imp 8190 89
imp 237 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
imp 8205 1932
imp 8185 8206
imp 8161 8207
all 8208
all 8209
all 8210
all 8211
spec 8212 260 2367
spec 8157 283 8213
spec 8107 132 8214
spec 8063 5 8215
spec 8003 1 8216
= 4069 295
imp 8218 89
all 8219
imp 8220 89
imp 4188 89
imp 8222 6182
imp 7032 8223
spec 215 260 2367
spec 8224 267 8225
= 1747 1733
imp 8227 89
all 8228
imp 8229 89
= 1734 6
imp 8231 89
all 8232
imp 8233 89
imp 8234 7032
spec 405 260 2367
spec 8235 267 8236
mp 8230 8237 2367
mp 8221 8226 8238
mp 7864 8239 2367
mp 7919 8217 8240
mp 7915 8241 2367
mp 5143 8242 2367
mp 7873 2367 2367
intro 8244
intro 8245
mp 7891 8243 8246
intro 8247
dne 8248
mp 7873 7885 8249
= 25 173
imp 8251 89
all 8252
imp 8253 89
= 118 254
imp 8255 89
all 8256
imp 8257 89
imp 1929 126
imp 8258 8259
= 133 17
imp 8261 89
all 8262
imp 8263 89
imp 113 769
imp 8264 8265
all 8266
spec 130 5 2367
spec 8267 6 8268
spec 8260 4723 8269
spec 107 5 2367
mp 8254 8270 8271
+ 3123 1599
= 255 8273
imp 8274 89
all 8275
imp 8276 89
+ 117 1615
= 7 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8277 8283
imp 8284 89
imp 7998 8285
imp 5006 8286
= 222 894
imp 8288 89
all 8289
imp 8290 89
= 174 898
imp 8292 89
all 8293
imp 8294 89
= 7 914
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8295 8300
imp 8301 89
imp 5550 8302
imp 8291 8303
all 8304
imp 893 2004
all 8306
all 8307
all 8308
imp 8309 975
imp 8310 89
imp 8311 89
imp 253 8312
imp 8313 89
imp 8314 89
imp 237 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
= 174 4541
imp 8330 89
all 8331
imp 8332 89
= 7 4557
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8333 8338
imp 8339 89
imp 8329 8340
imp 1948 8341
all 8342
all 8343
+ 5660 897
s 8345
+ 8346 1
= 8347 302
imp 8348 89
all 8349
imp 8350 89
+ 307 8345
= 267 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8359 5693
imp 8360 89
imp 292 8361
imp 276 8362
imp 893 8363
all 8364
all 8365
all 8366
imp 8367 975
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
+ 1476 1155
= 174 8388
imp 8389 89
all 8390
imp 8391 89
= 7 1495
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8392 8397
imp 8398 89
imp 8387 8399
imp 6894 8400
all 8401
all 8402
all 8403
spec 1731 293 2367
spec 8404 295 8405
spec 8344 267 8406
spec 8305 5 8407
spec 8287 1 8408
mp 4985 8409 2367
mp 5143 8410 2367
mp 4990 2367 2367
intro 8412
intro 8413
mp 4997 8411 8414
intro 8415
dne 8416
mp 4990 8272 8417
mp 7869 8250 8418
subst 4888 4723 117 7865 8419
mp 7013 2367 8420
subst 1332 17 4726 2367 4467
= 8 4991
imp 8423 89
all 8424
imp 8425 89
imp 113 4864
imp 7873 8427
spec 4891 1 4892
spec 8428 4726 8429
mp 7889 2367 2367
intro 8431
intro 8432
mp 7891 8243 8433
intro 8434
dne 8435
mp 7889 8430 8436
imp 191 113
imp 8254 8438
spec 130 1 2367
spec 129 198 8440
spec 8439 4726 8441
spec 107 1 2367
mp 107 8442 8443
mp 4995 2367 2367
intro 8445
intro 8446
mp 4997 8411 8447
intro 8448
dne 8449
mp 4995 8444 8450
mp 8426 8437 8451
subst 4864 4726 17 8422 8452
mp 4860 8421 8453
intro 8454
mp 7862 2367 8455
intro 8456
= 283 5
imp 5366 89
imp 8458 8459
= 1955 2768
imp 8461 89
all 8462
imp 8463 89
+ 2773 889
= 132 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8464 8470
imp 8471 89
= 2091 2783
imp 8473 89
all 8474
imp 8475 89
+ 2788 293
= 17 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8484 89
imp 8472 8485
imp 8486 89
imp 8487 89
imp 2766 8488
imp 8489 89
imp 8490 89
imp 253 8491
imp 8492 89
imp 8493 89
imp 237 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
= 1950 2142
imp 8509 89
all 8510
imp 8511 89
+ 2147 896
= 132 8513
imp 8514 89
all 8515
imp 8516 89
imp 8517 89
imp 8512 8518
imp 8519 89
= 1955 2157
imp 8521 89
all 8522
imp 8523 89
+ 2162 889
= 17 8525
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 8524 8530
imp 8531 89
imp 8532 89
imp 8520 8533
imp 8534 89
imp 8535 89
imp 2937 8536
imp 8537 89
imp 8538 89
imp 253 8539
imp 8540 89
imp 8541 89
imp 237 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
all 8551
imp 8552 89
imp 8553 89
all 8554
imp 8555 89
= 260 17
= 283 1
imp 8558 89
imp 8557 8559
imp 8560 89
imp 7998 8561
imp 8556 8562
= 2010 2077
imp 8564 89
all 8565
imp 8566 89
+ 2082 894
= 132 8568
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 8567 8573
imp 8574 89
= 1950 2093
imp 8576 89
all 8577
imp 8578 89
+ 2098 896
= 17 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8579 8585
imp 8586 89
imp 8587 89
imp 8575 8588
imp 8589 89
imp 8590 89
imp 5454 8591
imp 8592 89
imp 8593 89
imp 253 8594
imp 8595 89
imp 8596 89
imp 237 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
= 267 5
= 260 1
imp 8613 89
imp 8612 8614
imp 8615 89
imp 5550 8616
imp 8611 8617
all 8618
= 6085 2013
imp 8620 89
all 8621
imp 8622 89
+ 2018 1477
= 132 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8623 8629
imp 8630 89
imp 8631 5582
imp 8632 89
imp 8633 89
imp 2008 8634
imp 8635 89
imp 8636 89
imp 253 8637
imp 8638 89
imp 8639 89
imp 237 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
= 295 5
imp 8655 1321
imp 8656 89
imp 5653 8657
imp 8654 8658
all 8659
all 8660
= 1734 6087
imp 8662 89
all 8663
imp 8664 89
+ 6092 295
= 132 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8665 8671
imp 8672 89
= 1747 6102
imp 8674 89
all 8675
imp 8676 89
+ 6107 267
= 17 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8677 8683
imp 8684 89
imp 8685 89
imp 8673 8686
imp 8687 89
imp 8688 89
imp 6084 8689
imp 8690 89
imp 8691 89
imp 253 8692
imp 8693 89
imp 8694 89
imp 237 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 8151 1323
imp 8709 8710
all 8711
all 8712
all 8713
imp 8165 1553
imp 8715 89
imp 8716 89
imp 253 8717
imp 8718 89
imp 8719 89
imp 237 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 8733 89
imp 8734 1323
imp 8185 8735
all 8736
all 8737
all 8738
all 8739
+ 6345 1478
s 8741
+ 8742 1
= 8743 302
imp 8744 89
all 8745
imp 8746 89
+ 307 8741
= 267 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8747 8753
imp 8754 89
imp 8755 6378
imp 8756 89
imp 292 8757
imp 276 8758
imp 1474 8759
all 8760
all 8761
all 8762
imp 8763 1763
imp 8764 89
imp 8765 89
imp 253 8766
imp 8767 89
imp 8768 89
imp 237 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8763 1553
imp 8784 89
imp 8785 89
imp 253 8786
imp 8787 89
imp 8788 89
imp 237 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 1323
imp 8783 8804
all 8805
all 8806
all 8807
all 8808
all 8809
spec 1791 293 2367
spec 8810 295 8811
spec 8740 267 8812
spec 8714 283 8813
spec 8661 132 8814
spec 8619 5 8815
spec 8563 1 8816
imp 4369 2933
all 8818
all 8819
all 8820
= 1950 4375
imp 8822 89
all 8823
imp 8824 89
+ 4380 896
= 132 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8825 8831
imp 8832 89
= 1955 4390
imp 8834 89
all 8835
imp 8836 89
+ 4395 889
= 17 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8837 8843
imp 8844 89
imp 8845 89
imp 8833 8846
imp 8847 89
imp 8848 89
imp 8821 8849
imp 8850 89
imp 8851 89
imp 253 8852
imp 8853 89
imp 8854 89
imp 237 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
subst 8869 260 267 2367 2367
mp 8508 8817 8870
mp 5143 8871 2367
mp 8458 2367 2367
intro 8873
intro 8874
mp 8460 8872 8875
intro 8876
dne 8877
refl 283
law 8879
subst 7399 283 5 8878 8880
subst 1929 4723 117 7865 8417
subst 1313 5 283 8881 8882
mp 7013 2367 8883
mp 5366 2367 2367
intro 8885
intro 8886
mp 8460 8872 8887
intro 8888
dne 8889
refl 132
law 8891
subst 2214 132 1 8890 8892
subst 191 4726 17 8422 8450
subst 1272 1 132 8893 8894
mp 4860 8884 8895
intro 8896
mp 7862 2367 8897
intro 8898
mp 7864 8457 8899
intro 8900
dne 8901
intro 8902
mp 4727 2367 2367
intro 8904
intro 8905
mp 4729 2367 8906
intro 8907
dne 8908
mp 4727 8903 8909
intro 8910
mp 4724 2367 2367
intro 8912
intro 8913
mp 4729 2367 8914
intro 8915
dne 8916
mp 4724 8911 8917
intro 8918
mp 4730 2367 2367
intro 8920
intro 8921
mp 7616 2367 8922
intro 8923
dne 8924
mp 4730 8919 8925
intro 8926
mp 5143 2367 2367
intro 8928
intro 8929
mp 7616 2367 8930
intro 8931
dne 8932
mp 5143 8927 8933
intro 8934
mp 7617 8935 2367
mp 7862 2367 8936
intro 8937
gen 8938
mp 7619 2367 8939
intro 8940
dne 8941
mp 7861 2367 8942
intro 8943
gen 8944
mp 7622 7858 8945
intro 8946
dne 8947
intro 8948
intro 8949
intro 8950
gen 8951
gen 8952
gen 8953
gen 8954
gen 8955
intro 8956
gen 8957
mp 7555 7615 8958
intro 8959
gen 8960
gen 8961
mp 1944 7506 8962
intro 8963
= 1734 2259
imp 8965 89
all 8966
imp 8967 89
+ 2264 295
= 132 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8968 8974
imp 8975 89
= 1747 2274
imp 8977 89
all 8978
imp 8979 89
+ 2279 267
= 17 8981
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 8980 8986
imp 8987 89
imp 8988 89
imp 8976 8989
imp 8990 89
imp 8991 89
imp 2256 8992
imp 8993 89
imp 8994 89
imp 253 8995
imp 8996 89
imp 8997 89
imp 237 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
all 9010
imp 9011 89
imp 2311 1323
imp 9012 9013
all 9014
all 9015
all 9016
all 9017
imp 1789 9018
all 9019
imp 259 4576
all 9021
all 9022
all 9023
imp 9024 4226
imp 9025 89
imp 9026 89
imp 253 9027
imp 9028 89
imp 9029 89
imp 237 9030
imp 9031 89
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 9024 1667
imp 9045 89
imp 9046 89
imp 253 9047
imp 9048 89
imp 9049 89
imp 237 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
all 9062
imp 9063 89
imp 9064 1323
imp 9044 9065
all 9066
all 9067
all 9068
all 9069
ind 1789
= 1747 224
imp 9072 89
all 9073
imp 9074 89
+ 229 267
= 132 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9075 9081
imp 9082 89
imp 9083 1664
imp 9084 89
imp 9085 89
imp 4198 9086
imp 9087 89
imp 9088 89
imp 253 9089
imp 9090 89
imp 9091 89
imp 237 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
= 17 51
imp 9107 197
imp 9108 89
imp 9106 9109
imp 4250 1667
imp 9111 89
imp 9112 89
imp 253 9113
imp 9114 89
imp 9115 89
imp 237 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 1690
all 9131
+ 2549 1599
s 9133
+ 9134 1
= 9135 302
imp 9136 89
all 9137
imp 9138 89
+ 307 9133
= 267 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9139 9145
imp 9146 89
imp 9147 2582
imp 9148 89
imp 292 9149
imp 276 9150
imp 259 9151
all 9152
all 9153
all 9154
imp 9155 1667
imp 9156 89
imp 9157 89
imp 253 9158
imp 9159 89
imp 9160 89
imp 237 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9175 1690
all 9176
all 9177
spec 1694 283 2367
spec 9178 132 9179
spec 9132 5 9180
spec 9110 1 9181
mp 9064 9182 2367
mp 1688 2367 2367
intro 9184
intro 9185
mp 1689 9183 9186
intro 9187
dne 9188
subst 1359 5 51 9189 3236
imp 4198 4265
imp 9191 89
imp 9192 89
imp 253 9193
imp 9194 89
imp 9195 89
imp 237 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 4288
spec 9132 117 9180
spec 9211 17 9212
mp 9044 9213 2367
mp 4194 9214 4432
intro 9215
dne 9216
subst 5366 51 5 9190 9217
mp 1319 2367 9218
mp 196 2367 2367
intro 9220
intro 9221
mp 1689 9183 9222
intro 9223
dne 9224
subst 5855 1 0 9225 5863
mp 4194 9214 4462
intro 9227
dne 9228
subst 5871 0 1 9226 9229
mp 1320 9219 9230
intro 9231
intro 9232
intro 9233
gen 9234
gen 9235
gen 9236
gen 9237
mp 9070 9071 9238
= 283 4655
= 132 4658
imp 9241 89
imp 9240 9242
imp 9243 89
imp 9244 89
imp 4068 9245
imp 9246 89
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
all 9251
= 2091 2480
imp 9253 89
all 9254
imp 9255 89
+ 2485 293
= 132 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9256 9262
imp 9263 89
imp 9264 2509
imp 9265 89
imp 9266 89
imp 2477 9267
imp 9268 89
imp 9269 89
imp 253 9270
imp 9271 89
imp 9272 89
imp 237 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
= 260 4723
imp 9288 4728
imp 9289 89
imp 9290 89
imp 5143 9291
imp 9292 89
imp 9293 89
all 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 9287 9299
spec 5220 117 5353
spec 9300 17 9301
mp 9012 9302 2367
= 132 17
imp 1319 89
imp 9304 9305
imp 9306 89
= 283 117
imp 9304 89
imp 9308 9309
imp 9310 89
= 283 5206
= 132 4833
imp 9313 89
imp 9312 9314
imp 9315 89
imp 9316 89
imp 5204 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
= 1734 2655
imp 9325 89
all 9326
imp 9327 89
+ 2660 295
= 132 9329
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
imp 9328 9334
imp 9335 89
= 1747 2670
imp 9337 89
all 9338
imp 9339 89
+ 2675 267
= 17 9341
imp 9342 89
all 9343
imp 9344 89
imp 9345 89
imp 9340 9346
imp 9347 89
imp 9348 89
imp 9336 9349
imp 9350 89
imp 9351 89
imp 2652 9352
imp 9353 89
imp 9354 89
imp 253 9355
imp 9356 89
imp 9357 89
imp 237 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
= 2091 2831
imp 9373 89
all 9374
imp 9375 89
+ 2836 293
= 132 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9376 9382
imp 9383 89
imp 9384 2860
imp 9385 89
imp 9386 89
imp 2828 9387
imp 9388 89
imp 9389 89
imp 253 9390
imp 9391 89
imp 9392 89
imp 237 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
= 260 5266
imp 9408 5271
imp 9409 89
imp 9410 89
imp 5550 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
imp 9407 9419
imp 5653 7734
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 3021 9428
all 9429
imp 1000 3074
all 9431
all 9432
all 9433
imp 9434 1450
imp 9435 89
imp 9436 89
imp 253 9437
imp 9438 89
imp 9439 89
imp 237 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
* 894 1
+ 4556 9455
= 117 9456
imp 9457 7837
imp 9458 89
imp 9459 89
imp 5741 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
all 9466
imp 9467 89
imp 9454 9468
all 9469
all 9470
+ 1966 897
s 9472
+ 9473 1
= 9474 302
imp 9475 89
all 9476
imp 9477 89
+ 307 9472
= 267 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9478 9484
imp 9485 89
imp 9486 2000
imp 9487 89
imp 292 9488
imp 276 9489
imp 1000 9490
all 9491
all 9492
all 9493
imp 9494 1450
imp 9495 89
imp 9496 89
imp 253 9497
imp 9498 89
imp 9499 89
imp 237 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
+ 1494 1132
= 117 9515
* 1 1475
+ 5 9517
= 17 9518
imp 9519 89
imp 9516 9520
imp 9521 89
imp 9522 89
imp 5829 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9514 9531
all 9532
all 9533
all 9534
spec 1596 295 2367
spec 9535 267 9536
spec 9471 260 9537
spec 9430 117 9538
spec 9420 17 9539
mp 9372 9540 2367
= 260 132
imp 9308 89
imp 9542 9543
imp 9544 89
= 267 283
imp 9542 89
imp 9546 9547
imp 9548 89
= 295 1
* 132 896
* 889 117
+ 9551 9552
= 9553 1
subst 7399 283 5206 2367 8880
+ 5268 9552
= 9556 1600
= 1734 2093
imp 9558 89
all 9559
imp 9560 89
+ 2098 295
= 17 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9561 9567
imp 9568 89
imp 9569 89
imp 5466 9570
imp 9571 89
imp 9572 89
imp 5454 9573
imp 9574 89
imp 9575 89
imp 253 9576
imp 9577 89
imp 9578 89
imp 237 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
= 1747 2077
imp 9594 89
all 9595
imp 9596 89
+ 2082 267
= 132 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9597 9603
imp 9604 89
imp 9605 5527
imp 9606 89
imp 9607 89
imp 5454 9608
imp 9609 89
imp 9610 89
imp 253 9611
imp 9612 89
imp 9613 89
imp 237 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 5871 89
imp 9304 9629
imp 9630 89
imp 9628 9631
imp 9593 9632
= 1955 2013
imp 9634 89
all 9635
imp 9636 89
+ 2018 889
= 132 9638
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
imp 9637 9643
imp 9644 89
= 2091 2028
imp 9646 89
all 9647
imp 9648 89
+ 2033 293
= 17 9650
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 89
imp 9645 9658
imp 9659 89
imp 9660 89
imp 2008 9661
imp 9662 89
imp 9663 89
imp 253 9664
imp 9665 89
imp 9666 89
imp 237 9667
imp 9668 89
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 8460 89
imp 5653 9682
imp 9681 9683
all 9684
= 1950 6087
imp 9686 89
all 9687
imp 9688 89
+ 6092 896
= 132 9690
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 9689 9695
imp 9696 89
imp 9697 8686
imp 9698 89
imp 9699 89
imp 6084 9700
imp 9701 89
imp 9702 89
imp 253 9703
imp 9704 89
imp 9705 89
imp 237 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
= 260 5
imp 9721 1321
imp 9722 89
imp 8151 9723
imp 9720 9724
all 9725
all 9726
= 1734 6224
imp 9728 89
all 9729
imp 9730 89
+ 6229 295
= 132 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9731 9737
imp 9738 89
imp 9739 7219
imp 9740 89
imp 9741 89
imp 6220 9742
imp 9743 89
imp 9744 89
imp 253 9745
imp 9746 89
imp 9747 89
imp 237 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 8205 1323
imp 9762 9763
all 9764
all 9765
all 9766
spec 9767 117 2367
spec 9727 17 9768
spec 9685 5 9769
spec 9633 1 9770
mp 2957 9771 2367
mp 5204 9772 2367
mp 1319 2367 2367
intro 9774
intro 9775
mp 1322 9773 9776
intro 9777
dne 9778
subst 4191 117 5 9779 4437
+ 1598 5265
= 9781 1600
mp 1320 2367 2367
intro 9783
intro 9784
mp 1322 9773 9785
intro 9786
dne 9787
subst 1332 17 1 9788 4467
refl 5206
law 9790
subst 9782 1 17 9789 9791
subst 9557 5 117 9780 9792
subst 9554 5206 283 9555 9793
subst 9550 3024 283 9794 2367
mp 9546 2367 9795
+ 132 3123
= 9797 1
subst 2214 132 4833 2367 8892
+ 1 3123
= 9800 1616
+ 17 5268
= 9802 1616
refl 4833
law 9804
subst 9803 1 17 9789 9805
subst 9801 5 117 9780 9806
subst 9798 4833 132 9799 9807
subst 4188 3027 132 9808 2367
mp 9542 9796 9809
intro 9810
intro 9811
mp 9313 2367 2367
intro 9813
intro 9814
mp 9315 2367 9815
intro 9816
dne 9817
mp 9313 9812 9818
intro 9819
mp 9312 2367 2367
intro 9821
intro 9822
mp 9315 2367 9823
intro 9824
dne 9825
mp 9312 9820 9826
intro 9827
mp 9316 2367 2367
intro 9829
intro 9830
mp 9318 2367 9831
intro 9832
dne 9833
mp 9316 9828 9834
intro 9835
mp 5204 2367 2367
intro 9837
intro 9838
mp 9318 2367 9839
intro 9840
dne 9841
mp 5204 9836 9842
intro 9843
mp 9319 9844 2367
mp 9549 2367 9845
intro 9846
gen 9847
mp 9321 2367 9848
intro 9849
dne 9850
mp 9545 2367 9851
intro 9852
gen 9853
mp 9324 9541 9854
intro 9855
dne 9856
intro 9857
mp 9241 2367 2367
intro 9859
intro 9860
mp 9243 2367 9861
intro 9862
dne 9863
mp 9241 9858 9864
intro 9865
mp 9240 2367 2367
intro 9867
intro 9868
mp 9243 2367 9869
intro 9870
dne 9871
mp 9240 9866 9872
intro 9873
mp 9244 2367 2367
intro 9875
intro 9876
mp 9246 2367 9877
intro 9878
dne 9879
mp 9244 9874 9880
intro 9881
mp 9246 2367 5910
intro 9883
dne 9884
mp 4068 9882 9885
intro 9886
mp 9247 9887 2367
mp 9311 2367 9888
intro 9889
gen 9890
mp 9249 2367 9891
intro 9892
dne 9893
mp 9307 2367 9894
intro 9895
gen 9896
mp 9252 9303 9897
intro 9898
dne 9899
intro 9900
intro 9901
gen 9902
gen 9903
gen 9904
gen 9905
intro 9906
gen 9907
mp 9020 9239 9908
gen 9909
gen 9910
mp 1792 8964 9911
intro 9912
+ 17 17
+ 9914 1
= 9915 1712
imp 9916 89
all 9917
imp 9918 89
= 174 9914
imp 9920 89
all 9921
imp 9922 89
+ 117 117
= 255 9924
imp 9925 89
all 9926
imp 9927 89
+ 9924 1
= 9929 5
imp 9930 89
all 9931
imp 9932 89
imp 9933 1929
imp 9928 9934
* 5 132
+ 9936 391
= 708 5
imp 9938 89
all 9939
imp 9940 89
imp 113 9941
imp 1925 9942
all 9943
+ 5 5
spec 130 6 2367
spec 9944 9945 9946
spec 9935 9937 9947
+ 17 51
+ 9949 1
= 9950 9914
imp 9951 89
all 9952
imp 9953 89
= 174 9949
imp 9955 89
all 9956
imp 9957 89
+ 117 51
= 255 9959
imp 9960 89
all 9961
imp 9962 89
+ 9959 1
= 9964 5
imp 9965 89
all 9966
imp 9967 89
imp 9968 1929
imp 9963 9969
+ 5 51
spec 9944 9971 9946
spec 9970 9945 9972
= 6 9971
= 173 1
imp 9975 1929
spec 115 6 2367
spec 9976 9971 9977
= 1 9949
= 25 42
spec 15 5 2367
spec 9980 51 9981
refl 9971
law 9983
subst 9979 9971 3590 9982 9984
= 9949 1
+ 5 0
s 9987
+ 17 0
s 9989
= 9990 198
add0 5
law 9992
refl 9988
law 9994
subst 9991 9987 5 9993 9995
addS 5 0
law 9997
subst 9986 9988 6 9996 9998
subst 9979 9971 6 9999 9984
subst 9975 9971 3590 9982 10000
subst 9975 3590 9971 9985 10001
mp 9974 9978 10002
mp 9958 9973 10003
= 9915 9914
imp 10005 89
all 10006
imp 10007 89
= 9964 9924
imp 10009 89
all 10010
imp 10011 89
imp 9933 9968
imp 10012 10013
+ 132 51
+ 10015 1
= 10016 17
imp 10017 89
all 10018
imp 10019 89
= 10016 5
imp 10021 89
all 10022
imp 10023 89
imp 113 10024
imp 10020 10025
all 10026
spec 130 9971 2367
spec 10027 9945 10028
spec 10014 9945 10029
= 25 17
imp 10031 89
all 10032
imp 10033 89
= 118 117
imp 10035 89
all 10036
imp 10037 89
= 9964 140
imp 10039 89
all 10040
imp 10041 89
imp 382 10042
imp 10038 10043
+ 132 5
= 139 10045
imp 10046 89
all 10047
imp 10048 89
imp 113 10049
imp 3339 10050
all 10051
+ 283 17
+ 10053 1
= 10054 140
imp 10055 89
all 10056
imp 10057 89
imp 113 10058
imp 3958 10059
all 10060
all 10061
spec 149 5 2367
spec 10062 5 10063
spec 10052 51 10064
spec 10044 5 10065
spec 97 5 2367
mp 10034 10066 10067
= 255 896
imp 10069 89
all 10070
imp 10071 89
imp 10072 4576
all 10073
all 10074
all 10075
* 1733 117
s 10077
= 1747 10078
imp 10079 89
all 10080
imp 10081 89
* 1 10078
+ 10083 267
= 132 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10082 10089
imp 10090 89
* 1733 5
s 10092
= 956 10093
imp 10094 89
all 10095
imp 10096 89
* 1 10093
+ 10098 283
= 17 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10097 10104
imp 10105 89
imp 10106 89
imp 10091 10107
imp 10108 89
imp 10109 89
imp 10076 10110
imp 10111 89
imp 10112 89
imp 253 10113
imp 10114 89
imp 10115 89
imp 237 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
all 10122
imp 10123 89
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 10130 641
imp 1573 378
all 10132
imp 893 1835
all 10134
all 10135
all 10136
imp 10137 975
imp 10138 89
imp 10139 89
imp 253 10140
imp 10141 89
imp 10142 89
imp 237 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
all 10152
imp 10153 89
imp 10154 89
all 10155
imp 10156 89
imp 10157 378
all 10158
all 10159
= 222 260
imp 10161 89
all 10162
imp 10163 89
imp 893 4761
all 10165
all 10166
all 10167
imp 10168 975
imp 10169 89
imp 10170 89
imp 253 10171
imp 10172 89
imp 10173 89
imp 237 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 10185 89
all 10186
imp 10187 89
imp 10188 378
all 10189
all 10190
all 10191
imp 10164 10192
spec 1705 132 2367
spec 10193 117 10194
mp 1710 10195 2367
spec 10160 17 10196
spec 10133 5 10197
spec 10131 1 10198
mp 995 10199 2367
mp 378 10068 10200
mp 9954 10030 10201
= 9945 9945
= 9914 1
imp 10204 9933
spec 115 9945 2367
spec 10205 9945 10206
refl 9945
law 10208
mp 10203 10207 10209
mp 10008 10202 10210
mp 9954 10004 10211
mp 9923 9948 10212
+ 1711 1
= 10214 1712
imp 10215 89
all 10216
imp 10217 89
= 9915 1711
imp 10219 89
all 10220
imp 10221 89
= 9929 2312
imp 10223 89
all 10224
imp 10225 89
+ 2312 1
= 10227 5
imp 10228 89
all 10229
imp 10230 89
imp 10231 9933
imp 10226 10232
+ 132 132
+ 10234 1
= 10235 17
imp 10236 89
all 10237
imp 10238 89
= 10235 5
imp 10240 89
all 10241
imp 10242 89
imp 113 10243
imp 10239 10244
all 10245
spec 130 9945 2367
spec 10246 9936 10247
spec 10233 9937 10248
* 17 221
+ 10250 1
= 10251 1711
imp 10252 89
all 10253
imp 10254 89
= 9915 10250
imp 10256 89
all 10257
imp 10258 89
* 117 221
= 9929 10260
imp 10261 89
all 10262
imp 10263 89
+ 10260 1
= 10265 5
imp 10266 89
all 10267
imp 10268 89
imp 10269 9933
imp 10264 10270
* 5 221
spec 10246 10272 10247
spec 10271 9936 10273
= 9945 10272
spec 10205 10272 10206
= 1 10250
= 10250 1
* 5 3583
* 17 3583
= 10280 1
* 5 51
+ 10282 10282
* 17 51
+ 10284 10284
= 10285 1
+ 5 10282
+ 17 10284
= 10288 25
spec 53 5 2367
refl 10287
law 10291
subst 10289 10282 5 10290 10292
+ 1 10284
= 10285 10294
refl 10283
law 10296
subst 10295 10282 5 10290 10297
subst 10286 10287 9945 10293 10298
* 17 238
+ 10284 70
= 10300 10301
* 117 8
+ 153 391
= 10303 10304
all 10305
spec 74 5 2367
spec 10306 51 10307
spec 10302 51 10308
subst 10281 10283 9945 10299 10309
= 10250 70
refl 10272
law 10312
subst 10311 221 3583 3655 10313
subst 10278 10279 9945 10310 10314
subst 10277 10272 9945 10315 10313
mp 10275 10276 10316
mp 10259 10274 10317
= 10214 1711
imp 10319 89
all 10320
imp 10321 89
= 10265 2312
imp 10323 89
all 10324
imp 10325 89
imp 10231 10269
imp 10326 10327
* 132 221
+ 10329 1
= 10330 17
imp 10331 89
all 10332
imp 10333 89
= 10330 5
imp 10335 89
all 10336
imp 10337 89
imp 113 10338
imp 10334 10339
all 10340
spec 130 10272 2367
spec 10341 9936 10342
spec 10328 9936 10343
= 10265 153
imp 10345 89
all 10346
imp 10347 89
imp 3618 10348
imp 10038 10349
= 152 1155
imp 10351 89
all 10352
imp 10353 89
imp 113 10354
imp 3339 10355
all 10356
+ 2313 1
= 10358 153
imp 10359 89
all 10360
imp 10361 89
imp 113 10362
imp 3958 10363
all 10364
all 10365
spec 162 5 2367
spec 10366 5 10367
spec 10357 221 10368
spec 10350 132 10369
mp 10034 10370 10067
mp 1710 10371 2367
mp 10255 10344 10372
= 9936 9936
= 1711 1
imp 10375 10231
spec 115 9936 2367
spec 10376 9936 10377
refl 9936
law 10379
mp 10374 10378 10380
mp 10322 10373 10381
mp 10255 10318 10382
mp 10222 10249 10383
+ 1711 0
+ 10385 1
= 10386 1712
imp 10387 89
all 10388
imp 10389 89
= 10214 10385
imp 10391 89
all 10392
imp 10393 89
= 10227 3459
imp 10395 89
all 10396
imp 10397 89
+ 3459 1
= 10399 5
imp 10400 89
all 10401
imp 10402 89
imp 10403 10231
imp 10398 10404
= 3450 17
imp 10406 89
all 10407
imp 10408 89
= 3450 5
imp 10410 89
all 10411
imp 10412 89
imp 113 10413
imp 10409 10414
all 10415
+ 9936 0
spec 130 9936 2367
spec 10416 10417 10418
spec 10405 9937 10419
= 9936 10417
spec 10376 10417 10377
= 1 10385
add0 9936
law 10424
refl 10417
law 10426
subst 10423 10417 9936 10425 10427
mp 10421 10422 10428
mp 10394 10420 10429
+ 1712 1
= 10431 1712
imp 10432 89
all 10433
imp 10434 89
= 10399 2314
imp 10436 89
all 10437
imp 10438 89
+ 2314 1
= 10440 5
imp 10441 89
all 10442
imp 10443 89
imp 10444 10403
imp 10439 10445
+ 3461 1
= 10447 17
imp 10448 89
all 10449
imp 10450 89
= 10447 5
imp 10452 89
all 10453
imp 10454 89
imp 113 10455
imp 10451 10456
all 10457
spec 130 10417 2367
spec 10458 9937 10459
spec 10446 9937 10460
= 2 1155
imp 10462 89
all 10463
imp 10464 89
= 10227 2312
imp 10466 89
all 10467
imp 10468 89
+ 2312 5
= 10399 10470
imp 10471 89
all 10472
imp 10473 89
imp 102 10474
imp 10469 10475
+ 2533 17
+ 10477 1
+ 2533 5
= 10478 10479
imp 10480 89
all 10481
imp 10482 89
imp 113 10483
imp 3516 10484
all 10485
= 3517 117
imp 10487 89
all 10488
imp 10489 89
+ 2708 17
+ 10491 1
= 10492 140
imp 10493 89
all 10494
imp 10495 89
imp 113 10496
imp 10490 10497
all 10498
all 10499
spec 149 9936 2367
spec 10500 9936 10501
spec 10486 0 10502
spec 10476 391 10503
spec 97 9936 2367
mp 10322 10504 10505
spec 102 391 2367
mp 10465 10506 10507
mp 10390 10461 10508
= 9937 9937
= 1712 1
imp 10511 10444
spec 115 9937 2367
spec 10512 9937 10513
refl 9937
law 10515
mp 10510 10514 10516
mp 10435 10509 10517
mp 10390 10430 10518
mp 10218 10384 10519
mp 9919 10213 10520
mp 1716 2367 10521
= 3591 1718
imp 10523 89
all 10524
imp 10525 89
= 7 3590
imp 10527 89
all 10528
imp 10529 89
+ 51 17
= 174 10531
imp 10532 89
all 10533
imp 10534 89
+ 10531 1
= 10536 5
imp 10537 89
all 10538
imp 10539 89
imp 10540 191
imp 10535 10541
* 1 132
+ 5 10543
= 255 17
imp 10545 89
all 10546
imp 10547 89
imp 113 1929
imp 10548 10549
all 10550
spec 130 198 2367
spec 10551 238 10552
spec 10542 10544 10553
= 198 238
= 6 1
imp 10556 191
spec 115 198 2367
spec 10557 238 10558
+ 1 51
spec 15 1 2367
spec 14 51 10561
= 1 9971
= 9971 1
+ 1 0
s 10565
= 9988 198
add0 1
law 10568
refl 10566
law 10570
subst 10567 10565 1 10569 10571
addS 1 0
law 10573
subst 10564 10566 198 10572 10574
refl 10560
law 10576
subst 10563 10560 198 10575 10577
subst 10556 10560 238 10562 10578
mp 10555 10559 10579
mp 10530 10554 10580
+ 1718 1
= 10582 1718
imp 10583 89
all 10584
imp 10585 89
= 10536 2317
imp 10587 89
all 10588
imp 10589 89
+ 2317 1
= 10591 5
imp 10592 89
all 10593
imp 10594 89
imp 10595 10540
imp 10590 10596
+ 51 117
+ 10598 1
= 10599 17
imp 10600 89
all 10601
imp 10602 89
= 10599 5
imp 10604 89
all 10605
imp 10606 89
imp 113 10607
imp 10603 10608
all 10609
spec 130 238 2367
spec 10610 10544 10611
spec 10597 10544 10612
= 8 1717
imp 10614 89
all 10615
imp 10616 89
= 10536 140
imp 10618 89
all 10619
imp 10620 89
imp 113 10621
imp 641 10622
= 10536 10045
imp 10624 89
all 10625
imp 10626 89
imp 113 10627
imp 511 10628
all 10629
all 10623
all 10631
spec 149 51 2367
spec 10632 5 10633
spec 10630 1 10634
spec 10623 10543 10635
mp 378 10636 10200
+ 10282 1
= 10638 1717
imp 10639 89
all 10640
imp 10641 89
= 8 10282
imp 10643 89
all 10644
imp 10645 89
= 25 10284
imp 10647 89
all 10648
imp 10649 89
+ 10284 1
= 10651 5
imp 10652 89
all 10653
imp 10654 89
imp 10655 113
imp 10650 10656
spec 129 52 8440
spec 10657 10543 10658
= 1 52
spec 115 1 2367
spec 114 52 10661
= 1 10282
spec 53 1 2367
refl 52
law 10665
subst 10663 52 1 10664 10666
mp 10660 10662 10667
mp 10646 10659 10668
+ 1717 1
= 10670 1717
imp 10671 89
all 10672
imp 10673 89
= 10651 2316
imp 10675 89
all 10676
imp 10677 89
+ 2316 1
= 10679 5
imp 10680 89
all 10681
imp 10682 89
imp 10683 10655
imp 10678 10684
* 117 51
+ 10686 1
= 10687 17
imp 10688 89
all 10689
imp 10690 89
= 10687 5
imp 10692 89
all 10693
imp 10694 89
imp 113 10695
imp 10691 10696
all 10697
spec 130 52 2367
spec 10698 10543 10699
spec 10685 10543 10700
= 10651 69
imp 10702 89
all 10703
imp 10704 89
imp 382 10705
imp 10034 10706
= 1273 153
imp 10708 89
all 10709
imp 10710 89
imp 113 10711
imp 10038 10712
all 10713
spec 162 1 2367
spec 161 1 10715
spec 10714 51 10716
spec 10707 132 10717
spec 97 1 2367
mp 97 10718 10719
= 238 221
imp 10721 89
all 10722
imp 10723 89
imp 3618 382
imp 10724 10725
spec 3972 221 3973
spec 10726 132 10727
spec 107 51 2367
mp 10724 10728 10729
mp 1710 10730 2367
mp 3962 10720 10731
mp 10642 10701 10732
= 10543 10543
= 1717 1
imp 10735 10683
spec 115 10543 2367
spec 10736 10543 10737
refl 10543
law 10739
mp 10734 10738 10740
mp 10674 10733 10741
mp 10642 10669 10742
mp 10617 10637 10743
mp 10526 10613 10744
= 10544 10544
= 1718 1
imp 10747 10595
spec 115 10544 2367
spec 10748 10544 10749
refl 10544
law 10751
mp 10746 10750 10752
mp 10586 10745 10753
mp 10526 10581 10754
mp 1722 10522 10755
intro 10756
intro 10757
intro 10758
gen 10759
gen 10760
gen 10761
gen 10762
gen 10763
mp 1732 9913 10764
intro 10765
imp 1470 378
all 10767
all 10768
imp 1702 10769
all 10770
imp 1687 378
all 10772
all 10773
ind 1702
imp 259 933
all 10776
all 10777
all 10778
imp 10779 9086
imp 10780 89
imp 10781 89
imp 253 10782
imp 10783 89
imp 10784 89
imp 237 10785
imp 10786 89
imp 10787 89
all 10788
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
imp 10799 9109
imp 9064 1690
all 10801
+ 1476 1599
s 10803
+ 10804 1
= 10805 302
imp 10806 89
all 10807
imp 10808 89
+ 307 10803
= 267 10810
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 10809 10815
imp 10816 89
imp 10817 1510
imp 10818 89
imp 292 10819
imp 276 10820
imp 259 10821
all 10822
all 10823
all 10824
imp 10825 1667
imp 10826 89
imp 10827 89
imp 253 10828
imp 10829 89
imp 10830 89
imp 237 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10845 1690
all 10846
all 10847
spec 1694 117 2367
spec 10848 17 10849
spec 10802 5 10850
spec 10800 1 10851
mp 1687 10852 2367
mp 1689 10853 9186
intro 10854
dne 10855
subst 1359 5 51 10856 3236
spec 373 0 2367
subst 382 51 5 10857 10858
intro 10859
gen 10860
gen 10861
mp 10774 10775 10862
subst 4191 117 1575 2367 4437
+ 4943 1
= 10865 4945
imp 10866 89
all 10867
imp 10868 89
= 238 4943
imp 10870 89
all 10871
imp 10872 89
= 238 4952
imp 10874 89
all 10875
imp 10876 89
+ 4952 1
= 10878 5
imp 10879 89
all 10880
imp 10881 89
imp 10882 382
imp 10877 10883
spec 3972 1574 3973
spec 10884 1575 10885
= 238 153
imp 10887 89
all 10888
imp 10889 89
imp 382 10890
imp 641 10891
spec 389 5 2367
spec 10892 260 10893
imp 4936 641
imp 4068 378
all 10896
spec 10897 5 2367
spec 10895 1 10898
mp 1573 10899 2367
mp 378 10894 10900
= 238 51
imp 10902 89
all 10903
imp 10904 89
imp 382 382
imp 10905 10906
spec 3972 51 3973
spec 10907 260 10908
mp 10905 10909 10858
spec 10726 260 10727
mp 10724 10911 10729
mp 2341 10912 2367
mp 3573 10910 10913
mp 3573 10901 10914
mp 10873 10886 10915
+ 4943 0
+ 10917 1
= 10918 4945
imp 10919 89
all 10920
imp 10921 89
= 10865 10917
imp 10923 89
all 10924
imp 10925 89
+ 4952 0
= 10878 10927
imp 10928 89
all 10929
imp 10930 89
+ 10927 1
= 10932 5
imp 10933 89
all 10934
imp 10935 89
imp 10936 10882
imp 10931 10937
* 132 293
+ 10939 1
= 10940 17
imp 10941 89
all 10942
imp 10943 89
= 10940 5
imp 10945 89
all 10946
imp 10947 89
imp 113 10948
imp 10944 10949
all 10950
+ 1574 0
spec 130 1574 2367
spec 10951 10952 10953
spec 10938 1575 10954
= 1574 10952
= 4943 1
imp 10957 10882
spec 115 1574 2367
spec 10958 10952 10959
= 1 10917
add0 1574
law 10962
refl 10952
law 10964
subst 10961 10952 1574 10963 10965
mp 10956 10960 10966
mp 10926 10955 10967
+ 4945 1
= 10969 4945
imp 10970 89
all 10971
imp 10972 89
* 267 17
+ 4952 10974
= 10932 10975
imp 10976 89
all 10977
imp 10978 89
+ 10975 1
= 10980 5
imp 10981 89
all 10982
imp 10983 89
imp 10984 10936
imp 10979 10985
+ 10939 0
+ 10987 1
= 10988 17
imp 10989 89
all 10990
imp 10991 89
= 10988 5
imp 10993 89
all 10994
imp 10995 89
imp 113 10996
imp 10992 10997
all 10998
spec 130 10952 2367
spec 10999 1575 11000
spec 10986 1575 11001
= 2 4944
imp 11003 89
all 11004
imp 11005 89
= 10865 4943
imp 11007 89
all 11008
imp 11009 89
= 10878 4952
imp 11011 89
all 11012
imp 11013 89
+ 4952 5
= 10932 11015
imp 11016 89
all 11017
imp 11018 89
imp 102 11019
imp 11014 11020
= 10940 10939
imp 11022 89
all 11023
imp 11024 89
+ 10939 17
+ 11026 1
+ 10939 5
= 11027 11028
imp 11029 89
all 11030
imp 11031 89
imp 113 11032
imp 11025 11033
all 11034
* 283 889
+ 11036 1
= 11037 117
imp 11038 89
all 11039
imp 11040 89
+ 11036 17
+ 11042 1
= 11043 140
imp 11044 89
all 11045
imp 11046 89
imp 113 11047
imp 11041 11048
all 11049
all 11050
spec 149 1574 2367
spec 11051 1574 11052
spec 11035 0 11053
spec 11021 1132 11054
spec 97 1574 2367
mp 11010 11055 11056
spec 102 1132 2367
mp 11006 11057 11058
mp 10922 11002 11059
= 1575 1575
= 4945 1
imp 11062 10984
spec 115 1575 2367
spec 11063 1575 11064
refl 1575
law 11066
mp 11061 11065 11067
mp 10973 11060 11068
mp 10922 10968 11069
mp 10869 10916 11070
subst 382 1575 117 10864 11071
intro 11072
mp 1579 11073 5045
intro 11074
mp 1576 11075 5053
intro 11076
mp 1582 11077 5061
intro 11078
mp 1573 11079 5069
intro 11080
mp 1585 11081 2367
mp 511 2367 11082
intro 11083
gen 11084
mp 1587 2367 11085
intro 11086
dne 11087
mp 641 2367 11088
intro 11089
gen 11090
mp 1590 4856 11091
intro 11092
dne 11093
intro 11094
gen 11095
gen 11096
intro 11097
gen 11098
mp 10771 10863 11099
intro 11100
gen 11101
gen 11102
mp 1706 10766 11103
intro 11104
imp 1267 89
imp 9107 11106
imp 11107 89
imp 4194 89
imp 2195 89
imp 4286 11110
imp 11111 89
= 283 51
imp 11113 2349
imp 11114 89
* 51 132
s 11116
= 1747 11117
imp 11118 89
all 11119
imp 11120 89
* 1 11117
+ 11122 267
= 283 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11121 11128
imp 11129 89
= 7 11117
imp 11131 89
all 11132
imp 11133 89
+ 11122 5
= 283 11135
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
imp 11134 11140
imp 11141 89
imp 11142 8613
imp 11130 11143
* 51 283
s 11145
= 174 11146
imp 11147 89
all 11148
imp 11149 89
* 1 11146
+ 11151 17
= 260 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11150 11157
imp 11158 89
= 7 11146
imp 11160 89
all 11161
imp 11162 89
+ 11151 5
= 260 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 11171 109
imp 11159 11172
all 11173
= 7 262
imp 11175 89
all 11176
imp 11177 89
+ 268 5
= 267 11179
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
imp 11178 11184
imp 11185 89
imp 11186 109
imp 276 11187
all 11188
all 11189
= 295 610
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
imp 609 11195
imp 11196 89
= 295 285
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 282 11202
imp 11203 89
imp 11204 109
imp 11197 11205
all 11206
all 11207
all 11208
spec 764 117 2367
spec 11209 17 11210
spec 11190 0 11211
spec 11174 283 11212
spec 11144 51 11213
mp 1651 11214 2367
mp 237 11215 2367
mp 11113 2367 11216
* 51 17
s 11218
= 939 11219
imp 11220 89
all 11221
imp 11222 89
* 1 11219
+ 11224 260
= 117 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
= 7 11219
imp 11233 89
all 11234
imp 11235 89
+ 11224 5
= 117 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11236 11242
imp 11243 89
imp 11244 8558
imp 11232 11245
= 174 224
imp 11247 89
all 11248
imp 11249 89
+ 229 17
= 132 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11250 11256
imp 11257 89
= 7 224
imp 11259 89
all 11260
imp 11261 89
+ 229 5
= 132 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11262 11268
imp 11269 89
imp 11270 109
imp 11258 11271
all 11272
= 260 610
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 609 11278
imp 11279 89
= 260 285
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 282 11285
imp 11286 89
imp 11287 109
imp 11280 11288
all 11289
all 11290
all 11291
spec 764 5 2367
spec 11292 1 11293
spec 762 0 11294
spec 11273 132 11295
spec 11246 0 11296
mp 1663 11297 2367
mp 253 11298 2367
mp 2348 11217 11299
intro 11300
intro 11301
mp 1663 2367 2367
intro 11303
intro 11304
mp 1665 2367 11305
intro 11306
dne 11307
mp 1663 11302 11308
intro 11309
mp 1651 2367 2367
intro 11311
intro 11312
mp 1665 2367 11313
intro 11314
dne 11315
mp 1651 11310 11316
intro 11317
mp 1666 2367 2367
intro 11319
intro 11320
mp 1668 2367 11321
intro 11322
dne 11323
mp 1666 11318 11324
intro 11325
mp 1639 2367 2367
intro 11327
intro 11328
mp 1668 2367 11329
intro 11330
dne 11331
mp 1639 11326 11332
intro 11333
mp 1669 2367 2367
intro 11335
intro 11336
mp 1671 2367 11337
intro 11338
dne 11339
mp 1669 11334 11340
intro 11341
mp 253 2367 2367
intro 11343
intro 11344
mp 1671 2367 11345
intro 11346
dne 11347
mp 253 11342 11348
intro 11349
mp 1672 2367 2367
intro 11351
intro 11352
mp 1674 2367 11353
intro 11354
dne 11355
mp 1672 11350 11356
intro 11357
mp 237 2367 2367
intro 11359
intro 11360
mp 1674 2367 11361
intro 11362
dne 11363
mp 237 11358 11364
intro 11365
mp 1675 11366 2367
mp 11115 2367 11367
intro 11368
gen 11369
mp 1677 2367 11370
intro 11371
dne 11372
mp 11112 2367 11373
intro 11374
gen 11375
mp 1680 2367 11376
intro 11377
dne 11378
mp 11109 2367 11379
intro 11380
gen 11381
mp 1683 2367 11382
intro 11383
dne 11384
mp 11108 2367 11385
intro 11386
gen 11387
mp 1686 2367 11388
intro 11389
dne 11390
intro 11391
gen 11392
gen 11393
gen 11394
gen 11395
mp 1695 11105 11396
intro 11397
= 117 4639
imp 11399 89
imp 4638 11400
imp 11401 89
imp 11402 89
imp 1921 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 9252 89
= 283 4726
imp 11413 89
imp 9288 11414
imp 11415 89
imp 11416 89
imp 5143 11417
imp 11418 89
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
= 267 5206
= 260 4833
imp 11427 89
imp 11426 11428
imp 11429 89
imp 11430 89
imp 5204 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
* 1733 132
s 11440
= 7 11441
imp 11442 89
all 11443
imp 11444 89
* 1 11441
+ 11446 5
= 283 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 11445 11452
imp 11453 89
imp 11454 89
all 11455
= 7 532
imp 11457 89
all 11458
imp 11459 89
* 1 532
+ 11461 5
= 260 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11460 11467
imp 11468 89
imp 11469 89
all 11470
imp 11471 89
= 267 470
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 459 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
all 11482
spec 487 117 2367
spec 11483 17 11484
spec 11472 260 11485
= 295 5266
= 267 5269
imp 11488 89
imp 11487 11489
imp 11490 89
imp 11491 89
imp 5550 11492
imp 11493 89
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
= 7 1521
imp 11501 89
all 11502
imp 11503 89
+ 1526 5
= 132 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11504 11510
imp 11511 89
imp 11512 89
all 11513
imp 878 89
all 11515
imp 11516 89
= 260 470
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 459 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
all 11527
spec 487 17 2367
spec 11528 5 11529
spec 11517 267 11530
= 293 7730
= 295 5333
imp 11533 89
imp 11532 11534
imp 11535 89
imp 11536 89
imp 5653 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
= 295 9781
= 267 9802
imp 11547 89
imp 11546 11548
imp 11549 89
imp 11550 89
imp 9628 11551
imp 11552 89
imp 11553 89
all 11554
imp 11555 89
spec 11543 5 2367
spec 11554 1 2367
= 293 230
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 228 11563
imp 11564 89
= 894 269
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 266 11570
imp 11571 89
= 894 2734
imp 11573 89
all 11574
imp 11575 89
imp 11576 89
imp 2733 11577
imp 11578 89
imp 11579 2758
imp 11580 89
imp 292 11581
imp 11572 11582
imp 2724 11583
all 11584
all 11585
all 11586
= 956 2768
imp 11588 89
all 11589
imp 11590 89
+ 2773 283
= 293 11592
imp 11593 89
all 11594
imp 11595 89
imp 11596 89
imp 11591 11597
imp 11598 89
= 708 2783
imp 11600 89
all 11601
imp 11602 89
+ 2788 132
= 17 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11603 11609
imp 11610 89
imp 11611 89
imp 11599 11612
imp 11613 89
imp 11614 89
imp 11587 11615
imp 11616 89
imp 11617 89
imp 253 11618
imp 11619 89
imp 11620 89
imp 11565 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
spec 5202 283 2367
s 4456
= 222 11634
imp 11635 89
all 11636
imp 11637 89
* 1 11634
+ 11639 51
= 295 11640
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 11638 11645
imp 11646 89
* 254 889
s 11648
= 174 11649
imp 11650 89
all 11651
imp 11652 89
* 1 11649
+ 11654 17
= 896 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 11653 11660
imp 11661 89
* 300 889
s 11663
= 2553 11664
imp 11665 89
all 11666
imp 11667 89
* 1 11664
+ 11669 2551
= 896 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11668 11675
imp 11676 89
imp 11677 2582
imp 11678 89
imp 292 11679
imp 11662 11680
imp 2548 11681
all 11682
all 11683
all 11684
* 1949 267
s 11686
= 708 11687
imp 11688 89
all 11689
imp 11690 89
* 1 11687
+ 11692 132
= 295 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 11691 11698
imp 11699 89
= 255 2607
imp 11701 89
all 11702
imp 11703 89
+ 2612 117
= 17 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11704 11710
imp 11711 89
imp 11712 89
imp 11700 11713
imp 11714 89
imp 11715 89
imp 11685 11716
imp 11717 89
imp 11718 89
imp 253 11719
imp 11720 89
imp 11721 89
imp 11647 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
spec 11630 132 2367
s 4472
= 222 11732
imp 11733 89
all 11734
imp 11735 89
* 1 11732
+ 11737 51
= 267 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11736 11743
imp 11744 89
= 283 246
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 244 11750
imp 11751 89
* 254 293
s 11753
= 174 11754
imp 11755 89
all 11756
imp 11757 89
* 1 11754
+ 11759 17
= 889 11760
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
imp 11758 11765
imp 11766 89
* 300 293
s 11768
= 1802 11769
imp 11770 89
all 11771
imp 11772 89
* 1 11769
+ 11774 1800
= 889 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11773 11780
imp 11781 89
= 295 1823
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 1822 11787
imp 11788 89
imp 11789 89
imp 11782 11790
imp 11791 89
imp 11204 11792
imp 11767 11793
imp 1863 11794
all 11795
all 11796
all 11797
* 996 260
s 11799
= 255 11800
imp 11801 89
all 11802
imp 11803 89
* 1 11800
+ 11805 117
= 267 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11804 11811
imp 11812 89
= 174 1884
imp 11814 89
all 11815
imp 11816 89
+ 1889 17
= 283 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11817 11823
imp 11824 89
imp 11825 89
imp 11813 11826
imp 11827 89
imp 11828 89
imp 11798 11829
imp 11830 89
imp 11831 89
imp 11752 11832
imp 11833 89
imp 11834 89
imp 11745 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
spec 11728 117 2367
= 222 11146
imp 11842 89
all 11843
imp 11844 89
+ 11151 51
= 260 11846
imp 11847 89
all 11848
imp 11849 89
imp 11850 89
imp 11845 11851
imp 11852 89
= 238 224
imp 11854 89
all 11855
imp 11856 89
+ 229 0
= 132 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11857 11863
imp 11864 89
* 254 295
s 11866
= 174 11867
imp 11868 89
all 11869
imp 11870 89
* 1 11867
+ 11872 17
= 293 11873
imp 11874 89
all 11875
imp 11876 89
imp 11877 89
imp 11871 11878
imp 11879 89
* 300 295
s 11881
= 1481 11882
imp 11883 89
all 11884
imp 11885 89
* 1 11882
+ 11887 1479
= 293 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
imp 11886 11893
imp 11894 89
= 1497 302
imp 11896 89
all 11897
imp 11898 89
+ 307 1495
= 267 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 11907 89
imp 11895 11908
imp 11909 89
imp 11186 11910
imp 11880 11911
imp 1474 11912
all 11913
all 11914
all 11915
* 1519 283
s 11917
= 174 11918
imp 11919 89
all 11920
imp 11921 89
* 1 11918
+ 11923 17
= 260 11924
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 11922 11929
imp 11930 89
imp 11931 11513
imp 11932 89
imp 11933 89
imp 11916 11934
imp 11935 89
imp 11936 89
imp 11865 11937
imp 11938 89
imp 11939 89
imp 11853 11940
imp 11941 89
spec 11838 17 2367
mp 11853 2367 2367
mp 11865 2367 2367
= 708 2140
imp 11946 89
all 11947
imp 11948 89
* 707 293
s 11950
= 255 11951
imp 11952 89
all 11953
imp 11954 89
* 1 11951
+ 11956 117
= 889 11957
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 11955 11962
imp 11963 89
* 707 267
s 11965
= 7 11966
imp 11967 89
all 11968
imp 11969 89
* 1 11966
+ 11971 5
= 295 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11970 11977
imp 11978 89
* 117 1797
+ 11980 1799
s 11981
+ 11982 1
s 707
* 11984 293
s 11985
= 11983 11986
imp 11987 89
all 11988
imp 11989 89
* 1 11986
+ 11991 11981
= 889 11992
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
imp 11990 11997
imp 11998 89
+ 117 1815
s 12000
+ 12001 1
* 11984 267
s 12003
= 12002 12004
imp 12005 89
all 12006
imp 12007 89
* 1 12004
+ 12009 12000
= 295 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12008 12015
imp 12016 89
imp 12017 89
imp 11999 12018
imp 12019 89
imp 11979 12020
imp 11964 12021
imp 11949 12022
= 956 2075
imp 12024 89
all 12025
imp 12026 89
* 709 889
s 12028
= 174 12029
imp 12030 89
all 12031
imp 12032 89
* 1 12029
+ 12034 17
= 896 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12033 12040
imp 12041 89
* 709 295
s 12043
= 7 12044
imp 12045 89
all 12046
imp 12047 89
* 1 12044
+ 12049 5
= 293 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12048 12055
imp 12056 89
s 709
* 12058 889
s 12059
= 2553 12060
imp 12061 89
all 12062
imp 12063 89
* 1 12060
+ 12065 2551
= 896 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12064 12071
imp 12072 89
* 12058 295
s 12074
= 2569 12075
imp 12076 89
all 12077
imp 12078 89
* 1 12075
+ 12080 2567
= 293 12081
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 12079 12086
imp 12087 89
imp 12088 89
imp 12073 12089
imp 12090 89
imp 12057 12091
imp 12042 12092
imp 12027 12093
all 12094
* 254 896
s 12096
= 174 12097
imp 12098 89
all 12099
imp 12100 89
* 1 12097
+ 12102 17
= 894 12103
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 12101 12108
imp 12109 89
= 7 11754
imp 12111 89
all 12112
imp 12113 89
+ 11759 5
= 889 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12114 12120
imp 12121 89
* 300 896
s 12123
= 2729 12124
imp 12125 89
all 12126
imp 12127 89
* 1 12124
+ 12129 2727
= 894 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12128 12135
imp 12136 89
= 2745 11769
imp 12138 89
all 12139
imp 12140 89
+ 11774 2743
= 889 12142
imp 12143 89
all 12144
imp 12145 89
imp 12146 89
imp 12141 12147
imp 12148 89
imp 12149 89
imp 12137 12150
imp 12151 89
imp 12122 12152
imp 12110 12153
imp 2824 12154
all 12155
all 12156
spec 12157 17 2367
spec 12095 5 12158
spec 12023 1 12159
+ 894 1
= 12161 2009
imp 12162 89
all 12163
imp 12164 89
= 708 1477
imp 12166 89
all 12167
imp 12168 89
+ 1477 1
= 12170 5
imp 12171 89
all 12172
imp 12173 89
imp 12174 9941
imp 12169 12175
= 956 17
imp 12177 89
all 12178
imp 12179 89
imp 113 7889
imp 12180 12181
all 12182
spec 130 173 2367
spec 12183 896 12184
spec 12176 1949 12185
mp 1474 12186 2367
spec 107 896 2367
mp 12165 12187 12188
mp 2252 12160 12189
mp 11880 12190 2367
mp 11186 12191 2367
intro 12192
intro 12193
intro 12194
gen 12195
gen 12196
gen 12197
mp 11916 2367 12198
mp 11931 2367 2367
mp 11512 12200 2367
intro 12201
mp 11933 12199 12202
intro 12203
mp 11936 11945 12204
intro 12205
mp 11939 11944 12206
intro 12207
mp 11942 11943 12208
intro 12209
mp 11840 11841 12210
intro 12211
mp 11730 11731 12212
intro 12213
mp 11632 11633 12214
intro 12215
mp 5204 2367 12216
* 2257 283
s 12218
= 1602 12219
imp 12220 89
all 12221
imp 12222 89
* 1 12219
+ 12224 1600
= 260 12225
imp 12226 89
all 12227
imp 12228 89
imp 12229 89
imp 12223 12230
imp 12231 89
= 1734 12219
imp 12233 89
all 12234
imp 12235 89
+ 12224 295
= 260 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12236 12242
imp 12243 89
* 2478 260
s 12245
= 2091 12246
imp 12247 89
all 12248
imp 12249 89
* 1 12246
+ 12251 293
= 267 12252
imp 12253 89
all 12254
imp 12255 89
imp 12256 89
imp 12250 12257
imp 12258 89
= 7 12246
imp 12260 89
all 12261
imp 12262 89
+ 12251 5
= 267 12264
imp 12265 89
all 12266
imp 12267 89
imp 12268 89
imp 12263 12269
imp 12270 89
imp 12271 9550
imp 12259 12272
* 2653 267
s 12274
= 174 12275
imp 12276 89
all 12277
imp 12278 89
* 1 12275
+ 12280 17
= 295 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12279 12286
imp 12287 89
= 7 12275
imp 12289 89
all 12290
imp 12291 89
+ 12280 5
= 295 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 89
imp 12292 12298
imp 12299 89
imp 12300 109
imp 12288 12301
all 12302
= 7 11867
imp 12304 89
all 12305
imp 12306 89
+ 11872 5
= 293 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12307 12313
imp 12314 89
imp 12315 109
imp 11880 12316
all 12317
all 12318
= 889 610
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 609 12324
imp 12325 89
= 889 285
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
imp 282 12331
imp 12332 89
imp 12333 109
imp 12326 12334
all 12335
all 12336
all 12337
spec 764 283 2367
spec 12338 132 12339
spec 12319 1733 12340
spec 12303 267 12341
spec 12273 5206 12342
mp 12244 12343 2367
= 1618 2259
imp 12345 89
all 12346
imp 12347 89
+ 2264 1616
= 132 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
imp 12356 89
imp 12232 12357
= 2091 1519
imp 12359 89
all 12360
imp 12361 89
= 1955 996
imp 12363 89
all 12364
imp 12365 89
* 996 132
s 12367
= 7 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 5
= 283 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
+ 3205 897
s 12382
+ 12383 1
= 12384 12246
imp 12385 89
all 12386
imp 12387 89
+ 12251 12382
= 267 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12388 12394
imp 12395 89
+ 117 913
s 12397
+ 12398 1
* 2478 132
s 12400
= 12399 12401
imp 12402 89
all 12403
imp 12404 89
* 1 12401
+ 12406 12397
= 283 12407
imp 12408 89
all 12409
imp 12410 89
imp 12411 89
imp 12405 12412
imp 12413 89
imp 12414 89
imp 12396 12415
imp 12416 89
imp 12381 12417
imp 11813 12418
imp 12366 12419
= 1950 1949
imp 12421 89
all 12422
imp 12423 89
= 174 11687
imp 12425 89
all 12426
imp 12427 89
+ 11692 17
= 295 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12428 12434
imp 12435 89
* 1949 283
s 12437
= 7 12438
imp 12439 89
all 12440
imp 12441 89
* 1 12438
+ 12443 5
= 260 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12442 12449
imp 12450 89
= 4543 12275
imp 12452 89
all 12453
imp 12454 89
+ 12280 4541
= 295 12456
imp 12457 89
all 12458
imp 12459 89
imp 12460 89
imp 12455 12461
imp 12462 89
* 2653 283
s 12464
= 4559 12465
imp 12466 89
all 12467
imp 12468 89
* 1 12465
+ 12470 4557
= 260 12471
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 12469 12476
imp 12477 89
imp 12478 89
imp 12463 12479
imp 12480 89
imp 12451 12481
imp 12436 12482
imp 12424 12483
all 12484
imp 2252 11912
all 12486
all 12487
spec 12488 295 2367
spec 12485 5 12489
spec 12420 1 12490
spec 97 1733 2367
mp 12362 12491 12492
mp 11931 12493 2367
mp 11512 12494 2367
mp 12232 2367 2367
intro 12496
intro 12497
mp 12358 12495 12498
intro 12499
dne 12500
mp 12232 12344 12501
mp 11426 2367 12502
= 1747 2259
imp 12504 89
all 12505
imp 12506 89
+ 2264 267
= 132 12508
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
imp 12507 12513
imp 12514 89
= 1734 12401
imp 12516 89
all 12517
imp 12518 89
+ 12406 295
= 283 12520
imp 12521 89
all 12522
imp 12523 89
imp 12524 89
imp 12519 12525
imp 12526 89
= 7 12401
imp 12528 89
all 12529
imp 12530 89
+ 12406 5
= 283 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 12531 12537
imp 12538 89
imp 12539 4188
imp 12527 12540
= 174 12465
imp 12542 89
all 12543
imp 12544 89
+ 12470 17
= 260 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
imp 12545 12551
imp 12552 89
= 7 12465
imp 12554 89
all 12555
imp 12556 89
+ 12470 5
= 260 12558
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 12557 12563
imp 12564 89
imp 12565 109
imp 12553 12566
all 12567
spec 11190 1733 11211
spec 12568 260 12569
spec 12541 4833 12570
mp 12515 12571 2367
mp 12356 2367 2367
intro 12573
intro 12574
mp 12358 12495 12575
intro 12576
dne 12577
mp 12356 12572 12578
mp 11427 12503 12579
intro 12580
mp 11430 12217 12581
intro 12582
mp 11433 11558 12583
intro 12584
mp 11556 11557 12585
intro 12586
mp 11545 2367 12587
intro 12588
gen 12589
mp 11514 11531 12590
intro 12591
dne 12592
mp 11500 2367 12593
intro 12594
gen 12595
mp 11456 11486 12596
intro 12597
dne 12598
intro 12599
mp 1446 2367 2367
intro 12601
intro 12602
mp 1448 2367 12603
intro 12604
dne 12605
mp 1446 12600 12606
intro 12607
mp 1434 2367 2367
intro 12609
intro 12610
mp 1448 2367 12611
intro 12612
dne 12613
mp 1434 12608 12614
intro 12615
mp 1449 2367 2367
intro 12617
intro 12618
mp 1451 2367 12619
intro 12620
dne 12621
mp 1449 12616 12622
intro 12623
mp 1004 2367 2367
intro 12625
intro 12626
mp 1451 2367 12627
intro 12628
dne 12629
mp 1004 12624 12630
intro 12631
mp 1452 2367 2367
intro 12633
intro 12634
mp 1454 2367 12635
intro 12636
dne 12637
mp 1452 12632 12638
intro 12639
mp 1454 2367 11345
intro 12641
dne 12642
mp 253 12640 12643
intro 12644
mp 1455 2367 2367
intro 12646
intro 12647
mp 1457 2367 12648
intro 12649
dne 12650
mp 1455 12645 12651
intro 12652
mp 1457 2367 11361
intro 12654
dne 12655
mp 237 12653 12656
intro 12657
mp 1458 12658 2367
mp 11439 2367 12659
intro 12660
gen 12661
mp 1460 2367 12662
intro 12663
dne 12664
mp 11425 2367 12665
intro 12666
gen 12667
mp 1463 2367 12668
intro 12669
dne 12670
mp 11412 2367 12671
intro 12672
gen 12673
mp 1466 2367 12674
intro 12675
dne 12676
mp 11411 2367 12677
intro 12678
gen 12679
mp 1469 2367 12680
intro 12681
dne 12682
intro 12683
gen 12684
gen 12685
gen 12686
gen 12687
gen 12688
mp 1597 11398 12689
intro 12690
* 17 0
+ 5 12692
+ 5 70
= 12693 12694
imp 12695 89
all 12696
imp 12697 89
spec 1418 0 2367
* 5 0
+ 1 12700
= 12701 12701
spec 12696 0 2367
refl 12701
law 12704
mp 12702 12703 12705
intro 12706
mp 12698 12699 12707
intro 12708
gen 12709
gen 12710
mp 1422 12691 12711
intro 12712
imp 1272 109
imp 2201 12714
imp 1238 12715
all 12716
spec 1228 5 2367
spec 12717 1 12718
spec 1226 17 12719
+ 283 153
= 12721 1373
imp 12722 89
all 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
+ 283 391
= 1116 12729
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
all 12734
imp 12735 89
+ 260 1157
= 1156 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
+ 260 1155
= 12745 1158
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
all 12750
imp 12751 89
imp 12752 1165
imp 12744 12753
+ 132 4944
+ 117 4457
= 12755 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
all 12761
imp 12762 89
+ 117 4944
= 12764 6028
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
= 12755 6028
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12771 12778
imp 12763 12779
all 12780
all 12781
spec 1250 5 2367
spec 12782 1 12783
spec 1248 117 12784
spec 12754 17 12785
imp 1266 4191
= 1334 283
imp 12788 89
all 12789
imp 12790 89
imp 12791 89
imp 574 12792
imp 12793 89
imp 641 12794
imp 12795 89
imp 12787 12796
imp 12797 89
= 1166 12737
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
all 12803
imp 12804 89
imp 12798 12805
imp 1267 2214
= 1361 260
imp 12808 89
all 12809
imp 12810 89
imp 12811 89
imp 530 12812
imp 12813 89
imp 378 12814
imp 12815 89
imp 12807 12816
imp 12817 89
+ 267 391
= 1116 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
all 12824
imp 12825 89
imp 12818 12826
all 12827
spec 1383 117 2367
spec 12828 5 12829
spec 12806 1 12830
mp 1405 12831 2367
mp 12736 12786 12832
mp 12728 12833 2367
mp 1380 12720 12834
mp 1402 2367 2367
intro 12836
intro 12837
mp 1404 2367 12838
intro 12839
dne 12840
= 238 254
imp 12842 89
all 12843
imp 12844 89
= 238 707
imp 12846 89
all 12847
imp 12848 89
imp 9941 382
imp 12849 12850
spec 3972 173 3973
spec 12851 5 12852
= 2 117
imp 12854 89
all 12855
imp 12856 89
imp 102 373
spec 180 0 2367
spec 12858 17 12859
spec 102 17 2367
mp 12857 12860 12861
mp 12845 12853 12862
mp 10548 12863 2367
mp 378 12841 12864
mp 530 2367 2367
intro 12866
intro 12867
mp 1400 12865 12868
intro 12869
dne 12870
mp 530 12835 12871
mp 10548 12872 2367
intro 12873
gen 12874
intro 12875
intro 12876
gen 12877
gen 12878
gen 12879
mp 1412 12713 12880
intro 12881
imp 1266 196
+ 153 1
= 12884 132
imp 12885 89
imp 1272 12886
imp 12887 89
imp 12888 89
all 12889
imp 12890 89
imp 641 12891
imp 12892 89
imp 12883 12893
imp 12894 89
imp 12895 89
all 12896
= 1252 283
imp 12898 89
imp 574 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 378 12904
imp 12905 89
imp 1290 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
spec 1298 17 2367
spec 12911 5 12912
+ 283 1157
= 1156 12914
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
spec 12919 1 2367
+ 117 12692
= 12694 12923
spec 1375 0 2367
= 1116 1
+ 153 17
= 12927 1
* 117 0
+ 132 12929
= 1 12930
= 12930 1
+ 117 0
add0 117
law 12934
= 12930 133
mul0 17
law 12937
refl 12923
law 12939
subst 12936 12692 0 12938 12940
subst 12932 12933 117 12935 12941
subst 12931 12923 117 12942 12940
= 5 117
imp 1266 12944
+ 391 17
= 12946 132
imp 12947 89
all 12948
imp 12949 89
imp 12950 89
imp 871 12951
imp 12952 89
imp 641 12953
imp 12954 89
imp 12945 12955
imp 12956 89
imp 2195 1267
= 152 283
imp 12959 89
imp 1313 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 511 12965
imp 12966 89
imp 12958 12967
imp 12968 89
imp 2195 4191
= 2216 283
imp 12971 89
all 12972
imp 12973 89
imp 12974 89
imp 1272 12975
imp 12976 89
imp 511 12977
imp 12978 89
imp 12970 12979
imp 12980 89
imp 12981 12885
imp 12969 12982
imp 2348 1267
= 7 260
imp 12985 89
all 12986
imp 12987 89
= 10358 260
imp 12989 89
imp 12988 12990
imp 12991 89
imp 12992 89
all 12993
imp 12994 89
imp 3962 12995
imp 12996 89
imp 12984 12997
imp 12998 89
imp 2348 2214
= 5942 260
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 1313 13005
imp 13006 89
imp 3962 13007
imp 13008 89
imp 13000 13009
imp 13010 89
imp 13011 1315
imp 12999 13012
all 13013
= 1273 267
imp 13015 89
imp 1272 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 641 13021
imp 13022 89
imp 1268 13023
imp 13024 89
imp 1266 7399
= 1334 267
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 574 13031
imp 13032 89
imp 641 13033
imp 13034 89
imp 13026 13035
imp 13036 89
= 1252 260
imp 13037 13038
imp 13025 13039
all 13040
all 13041
spec 1357 117 2367
spec 13042 17 13043
spec 13014 1 13044
spec 12983 5 13045
mp 12895 13046 2367
mp 12957 13047 2367
subst 12928 117 12923 12943 13048
* 1 17
+ 13050 5
= 1 12927
= 12927 42
* 1 117
= 391 13054
spec 66 17 2367
spec 13055 1 13056
refl 1361
law 13058
subst 13053 70 13050 13057 13059
subst 13052 1361 13051 13060 13059
+ 5 13050
spec 9980 13050 9981
= 1116 25
refl 12694
law 13065
subst 13064 70 13050 13057 13066
subst 12926 13062 13051 13063 13067
subst 12926 13051 1361 13061 13068
subst 12926 1361 12923 13049 13069
mp 12924 12925 13070
intro 13071
mp 1377 12922 13072
intro 13073
mp 12921 2367 13074
intro 13075
gen 13076
mp 12897 12913 13077
intro 13078
dne 13079
intro 13080
gen 13081
gen 13082
gen 13083
mp 1384 12882 13084
intro 13085
imp 2195 1266
+ 1304 1
= 13088 283
imp 13089 89
imp 1313 13090
imp 13091 89
imp 13092 89
all 13093
imp 13094 89
imp 511 13095
imp 13096 89
imp 13087 13097
imp 13098 89
imp 12981 1277
imp 13099 13100
imp 511 13101
imp 13011 1318
imp 12999 13103
imp 3962 13104
all 13105
imp 13038 89
imp 574 13107
imp 13108 89
imp 13037 13109
imp 13025 13110
imp 641 13111
all 13112
all 13113
spec 1351 117 2367
spec 13114 17 13115
spec 13106 5 13116
spec 13102 1 13117
= 0 17
imp 13119 89
spec 3985 17 3986
mp 12857 13121 12861
subst 196 0 17 2367 3991
mp 1266 2367 13123
intro 13124
mp 13120 13122 13125
mp 641 13118 13126
mp 1284 13127 2367
mp 1345 13128 2367
mp 1253 2367 2367
intro 13130
intro 13131
mp 1255 13129 13132
intro 13133
dne 13134
mp 1253 2367 13135
intro 13136
= 594 1
mp 1333 2367 2367
intro 13139
intro 13140
mp 1344 2367 13141
intro 13142
dne 13143
mp 1266 13144 2367
spec 3 1 2367
= 594 13
= 500 1
* 0 5
spec 49 5 2367
= 500 13050
refl 69
law 13152
subst 13151 17 0 2367 13153
subst 13148 13149 0 13150 13154
refl 1252
law 13156
subst 13147 69 0 13155 13157
subst 13138 2 1 13146 13158
subst 13138 1 117 13145 13159
mp 1253 2367 13160
intro 13161
mp 4193 13137 13162
intro 13163
dne 13164
intro 13165
intro 13166
gen 13167
gen 13168
gen 13169
gen 13170
mp 1358 13086 13171
intro 13172
mp 1281 2367 2367
intro 13174
intro 13175
mp 1283 2367 13176
intro 13177
dne 13178
mp 641 13179 2367
= 594 132
imp 13181 89
imp 2201 13182
imp 13183 89
= 2202 283
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 2201 13189
imp 13190 89
imp 1303 13186
imp 13192 89
* 283 132
+ 13194 1
= 13195 260
imp 13196 89
imp 12988 13197
imp 13198 89
= 5 17
imp 13200 89
imp 5871 13201
+ 1304 5
= 13203 283
imp 13204 89
imp 659 13205
imp 13206 89
= 255 260
imp 13208 89
all 13209
imp 13210 89
+ 13194 17
= 13212 260
imp 13213 89
imp 13211 13214
imp 13215 89
+ 1129 1
= 13217 260
imp 13218 89
imp 12988 13219
imp 13220 89
imp 13221 5553
imp 13216 13222
= 708 267
imp 13224 89
all 13225
imp 13226 89
* 260 283
+ 13228 117
= 13229 267
imp 13230 89
imp 13227 13231
imp 13232 89
= 7 267
imp 13234 89
all 13235
imp 13236 89
+ 4944 1
= 13238 267
imp 13239 89
imp 13237 13240
imp 13241 89
imp 8458 9629
imp 13243 89
imp 13242 13244
imp 13233 13245
all 13246
* 267 260
+ 13248 17
= 13249 295
imp 13250 89
imp 4369 13251
imp 13252 89
= 7 295
imp 13254 89
all 13255
imp 13256 89
+ 3574 1
= 13258 295
imp 13259 89
imp 13257 13260
imp 13261 89
imp 13262 9723
imp 13253 13263
all 13264
all 13265
= 255 293
imp 13267 89
all 13268
imp 13269 89
* 295 117
+ 13271 17
= 13272 293
imp 13273 89
imp 13270 13274
imp 13275 89
= 7 293
imp 13277 89
all 13278
imp 13279 89
+ 296 1
= 13281 293
imp 13282 89
imp 13280 13283
imp 13284 89
imp 13285 1323
imp 13276 13286
all 13287
all 13288
all 13289
= 1305 889
imp 13291 89
imp 1303 13292
imp 13293 89
= 1314 889
imp 13295 89
imp 1313 13296
imp 13297 89
imp 13298 1323
imp 13294 13299
all 13300
all 13301
all 13302
all 13303
spec 1330 283 2367
spec 13304 132 13305
spec 13290 117 13306
spec 13266 5 13307
spec 13247 1 13308
spec 13223 17 13309
mp 13207 13310 2367
mp 13193 13311 2367
mp 13200 2367 2367
intro 13313
intro 13314
mp 13202 13312 13315
intro 13316
dne 13317
subst 13199 5 17 13318 2367
intro 13319
mp 1303 2367 2367
mp 13185 13321 2367
intro 13322
mp 13193 13320 13323
mp 1309 2367 13324
intro 13325
gen 13326
mp 13187 2367 13327
intro 13328
dne 13329
intro 13330
mp 13188 2367 2367
intro 13332
intro 13333
mp 13190 2367 13334
intro 13335
dne 13336
mp 13188 13331 13337
intro 13338
mp 2201 2367 2367
intro 13340
intro 13341
mp 13190 2367 13342
intro 13343
dne 13344
mp 2201 13339 13345
intro 13346
= 5 132
imp 2195 13348
imp 511 13191
imp 13350 89
imp 13349 13351
mp 13350 2367 2367
intro 13353
intro 13354
mp 13352 2367 13355
intro 13356
dne 13357
mp 511 13358 2367
mp 13191 13347 13359
intro 13360
mp 1274 2367 2367
intro 13362
intro 13363
mp 1276 2367 13364
intro 13365
dne 13366
mp 1274 13361 13367
intro 13368
mp 1272 2367 2367
intro 13370
intro 13371
mp 1276 2367 13372
intro 13373
dne 13374
mp 1272 13369 13375
intro 13376
mp 1277 13377 2367
mp 13184 2367 13378
intro 13379
gen 13380
mp 1279 13180 13381
intro 13382
dne 13383
intro 13384
intro 13385
intro 13386
gen 13387
gen 13388
gen 13389
gen 13390
mp 1352 13173 13391
intro 13392
= 283 198
imp 13394 89
all 13395
spec 489 132 2367
spec 12851 132 12852
mp 12845 13398 12862
intro 13321
intro 13400
mp 1308 2367 13401
intro 13402
dne 13403
mp 1303 13399 13404
mp 3962 13397 13405
= 708 6
imp 13407 89
all 13408
imp 13409 89
* 198 132
+ 13411 117
= 13412 260
imp 13413 89
imp 13410 13414
imp 13415 89
* 198 17
+ 13417 5
= 13418 260
imp 13419 89
imp 178 13420
imp 13421 89
= 118 283
imp 13423 89
all 13424
imp 13425 89
= 8 260
imp 13427 89
all 13428
imp 13429 89
imp 13430 8558
imp 3967 13431
spec 219 132 2367
spec 13432 17 13433
= 255 173
imp 13435 89
all 13436
imp 13437 89
* 6 117
+ 13439 17
= 13440 267
+ 58 132
= 13442 267
imp 13443 515
imp 13441 13444
imp 13438 13445
= 708 254
imp 13447 89
all 13448
imp 13449 89
* 173 5
+ 13451 117
= 13452 295
* 173 1
+ 13454 283
= 13455 295
imp 13456 209
imp 13453 13457
imp 13450 13458
all 13459
= 956 707
imp 13461 89
all 13462
imp 13463 89
* 254 5
+ 13465 132
= 13466 293
= 733 293
imp 13468 209
imp 13467 13469
imp 13464 13470
all 13471
all 13472
= 715 889
= 718 889
imp 13475 209
imp 13474 13476
imp 713 13477
all 13478
all 13479
all 13480
= 715 896
= 718 896
imp 13483 209
imp 13482 13484
imp 713 13485
all 13486
all 13487
all 13488
all 13489
spec 727 260 2367
spec 13490 1 13491
spec 13481 5 13492
spec 13473 117 13493
spec 13460 17 13494
spec 13446 132 13495
mp 178 13496 2367
mp 13419 13497 2367
mp 13413 13498 2367
mp 3958 13434 13499
= 956 173
imp 13501 89
all 13502
imp 13503 89
* 6 283
+ 13505 132
= 13506 267
+ 58 17
= 13508 267
imp 13509 13430
imp 13507 13510
imp 13504 13511
= 939 254
imp 13513 89
all 13514
imp 13515 89
+ 13451 283
= 13517 295
+ 13454 117
= 13519 295
imp 13520 209
imp 13518 13521
imp 13516 13522
all 13523
= 1747 707
imp 13525 89
all 13526
imp 13527 89
+ 13465 260
= 13529 293
imp 13530 13469
imp 13528 13531
all 13532
all 13533
spec 13481 117 13492
spec 13534 5 13535
spec 13524 132 13536
spec 13512 17 13537
mp 13410 13538 2367
mp 13413 13539 2367
mp 13419 13540 2367
mp 13426 13500 13541
mp 9304 2367 13542
+ 13411 5
= 13412 13544
+ 1 132
= 13546 42
imp 13547 9304
+ 1 283
= 13549 13
imp 13550 8458
all 13551
spec 46 117 2367
spec 13552 5 13553
spec 13548 13411 13554
= 13506 1
= 13440 13508
subst 2214 132 17 13542 8892
refl 13418
law 13559
subst 13557 17 132 13558 13560
= 1 13440
subst 13562 13418 260 2367 13560
subst 4188 13418 13544 13561 13563
subst 13556 260 13544 13564 2367
mp 13545 13555 13565
mp 1319 13543 13566
intro 13567
intro 13568
mp 13419 2367 2367
intro 13570
intro 13571
mp 13421 2367 13572
intro 13573
dne 13574
mp 13419 13569 13575
intro 13576
mp 178 2367 2367
intro 13578
intro 13579
mp 13421 2367 13580
intro 13581
dne 13582
mp 178 13577 13583
intro 13584
+ 13054 17
= 13586 267
imp 13587 89
imp 1929 13588
imp 13589 89
subst 13590 283 198 2367 2367
mp 13422 13585 13591
intro 13592
mp 13413 2367 2367
intro 13594
intro 13595
mp 13415 2367 13596
intro 13597
dne 13598
mp 13413 13593 13599
intro 13600
mp 13410 2367 2367
intro 13602
intro 13603
mp 13415 2367 13604
intro 13605
dne 13606
mp 13410 13601 13607
intro 13608
* 1 283
+ 13610 132
= 13611 267
imp 13612 89
imp 7889 13613
imp 13614 89
subst 13615 283 198 2367 2367
mp 13416 13609 13616
mp 9307 2367 13617
intro 13618
gen 13619
mp 13396 13406 13620
intro 13621
dne 13622
intro 13623
intro 13624
gen 13625
gen 13626
gen 13627
gen 13628
gen 13629
gen 13630
mp 1331 13393 13631
intro 13632
= 1252 132
imp 13634 89
imp 574 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 382 13643
spec 1264 5 2367
spec 13644 1 13645
spec 3985 1 3986
mp 102 13647 4530
subst 196 0 1 2367 3991
mp 196 2367 13649
intro 13650
mp 3983 13648 13651
mp 382 13646 13652
imp 12897 89
imp 2195 196
imp 1318 89
all 13656
imp 13657 89
imp 511 13658
imp 13659 89
imp 13655 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
spec 13663 5 2367
imp 1277 13099
imp 1318 12999
all 13668
imp 13109 13025
all 13670
all 13671
spec 1288 117 2367
spec 13672 17 13673
spec 13669 5 13674
spec 13667 1 13675
mp 1256 13676 2367
mp 1284 13666 13677
intro 13678
mp 13665 2367 13679
intro 13680
gen 13681
mp 1258 2367 13682
intro 13683
dne 13684
mp 13654 2367 13685
intro 13686
gen 13687
mp 1261 13653 13688
intro 13689
dne 13690
mp 1297 2367 13691
intro 13692
= 0 0
imp 196 13694
+ 12700 1
= 13696 17
imp 13697 89
imp 530 13698
imp 13699 89
imp 13700 89
all 13701
imp 13702 89
imp 382 13703
imp 13704 89
imp 13695 13705
imp 13706 89
spec 1295 0 2367
intro 3991
mp 13695 2367 13709
imp 382 3983
spec 194 0 2367
spec 13711 1 13712
mp 382 13713 2367
subst 5855 1 0 2367 5863
mp 3982 13714 13715
intro 13716
dne 13717
intro 13718
mp 13704 13710 13719
intro 13720
mp 13707 13708 13721
intro 13722
mp 1297 2367 13723
intro 13724
mp 197 13693 13725
intro 13726
dne 13727
gen 13728
gen 13729
mp 1299 13633 13730
intro 13731
spec 13711 17 13712
= 238 173
imp 13734 89
all 13735
imp 13736 89
imp 191 382
imp 13737 13738
spec 3972 198 3973
spec 13739 17 13740
spec 12858 1 12859
mp 102 13742 4530
mp 373 13741 13743
mp 574 2367 2367
intro 13745
intro 13746
mp 1255 2367 13747
intro 13748
dne 13749
mp 574 13744 13750
mp 641 13733 13751
subst 1332 17 0 2367 4467
mp 13119 13752 13753
intro 13754
dne 13755
intro 13756
mp 1268 2367 13757
spec 1278 1 2367
mp 1256 13759 2367
intro 13760
intro 13761
mp 1281 13758 13762
intro 13763
intro 13764
gen 13765
gen 13766
gen 13767
gen 13768
mp 1289 13732 13769
intro 13770
spec 489 1 2367
mp 382 13772 2367
imp 12891 89
all 13774
imp 13775 89
imp 12904 89
all 13777
imp 13778 89
subst 1359 5 198 2367 3236
= 7 173
imp 13781 89
all 13782
imp 13783 89
+ 13454 5
= 13785 132
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13784 13790
imp 13791 89
imp 13792 89
all 13793
spec 452 1 2367
spec 451 17 13795
= 7 707
imp 13797 89
all 13798
imp 13799 89
+ 13465 1
= 13801 283
imp 13802 89
imp 13800 13803
imp 13804 89
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
all 13809
imp 13810 89
= 7 709
imp 13812 89
all 13813
imp 13814 89
+ 714 1
= 13816 260
imp 13817 89
imp 13815 13818
imp 13819 89
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
spec 13824 1 2367
imp 732 13787
imp 13828 89
spec 13806 5 2367
mp 732 2367 2367
mp 13786 13831 2367
intro 13832
mp 13829 13830 13833
intro 13834
mp 13808 13827 13835
intro 13836
mp 13826 2367 13837
intro 13838
gen 13839
mp 13788 2367 13840
intro 13841
dne 13842
intro 13843
mp 13789 2367 2367
intro 13845
intro 13846
mp 13791 2367 13847
intro 13848
dne 13849
mp 13789 13844 13850
intro 13851
mp 13784 2367 2367
intro 13853
intro 13854
mp 13791 2367 13855
intro 13856
dne 13857
mp 13784 13852 13858
intro 13859
mp 13792 13860 2367
mp 13811 2367 13861
intro 13862
gen 13863
mp 13794 13796 13864
intro 13865
dne 13866
subst 13779 198 5 13780 13867
mp 13776 2367 13868
intro 13869
gen 13870
mp 201 13773 13871
intro 13872
dne 13873
intro 13874
gen 13875
gen 13876
mp 1265 13771 13877
intro 13878
+ 283 4944
= 13880 12756
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
all 13885
imp 13886 89
+ 260 3574
+ 132 3394
= 13888 13889
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
+ 283 3574
= 13897 13889
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
+ 267 296
+ 283 4722
= 13904 13905
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
all 13910
imp 13911 89
+ 295 3361
+ 260 5205
= 13913 13914
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
all 13919
imp 13920 89
* 295 138
+ 267 13922
= 13923 13905
imp 13924 89
all 13925
imp 13926 89
spec 13919 140 2367
* 267 140
+ 260 13929
* 267 25
+ 132 13931
= 13930 13932
spec 13925 25 2367
= 13923 1
* 267 117
+ 260 13936
+ 13937 3574
* 295 132
+ 267 13939
+ 13940 2884
= 13941 1
+ 283 10974
+ 13943 3574
+ 260 13271
+ 13945 2884
= 13946 1
+ 13897 10974
+ 260 2884
+ 13949 13271
= 13950 1
+ 13889 10974
+ 283 296
+ 13953 13271
= 13954 1
+ 4943 132
+ 3395 13956
* 295 140
+ 283 13958
= 1 13959
= 13959 1
+ 3395 4943
+ 132 13962
+ 4654 4952
+ 283 13964
= 13965 1
+ 132 4943
+ 3395 13967
+ 283 4952
+ 4654 13969
+ 4654 1
= 13970 13971
= 3344 13549
spec 15 132 2367
spec 13973 4943 13974
refl 13968
law 13976
subst 13972 13967 13956 13975 13977
+ 283 13971
+ 4654 3344
= 13979 13980
+ 260 8
+ 5 3963
= 13982 13983
all 13984
spec 34 132 2367
spec 13985 3395 13986
spec 13981 4943 13987
subst 13966 13968 13957 13978 13988
= 13959 3344
= 13958 1
* 267 42
* 295 1214
= 13993 1
+ 3394 10974
+ 296 13271
= 13996 1
+ 3395 10974
+ 4654 13271
= 13999 13971
= 4722 4657
spec 66 267 2367
spec 14001 17 14002
refl 13998
law 14004
subst 14000 10974 4943 14003 14005
+ 1 13271
= 13996 14007
spec 14001 1 14002
refl 13995
law 14010
subst 14008 3394 3395 14009 14011
subst 13997 13998 13962 14006 14012
* 295 8
+ 296 4722
= 14014 14015
* 293 8
+ 3361 5205
= 14017 14018
all 14019
spec 74 267 2367
spec 14020 1 14021
spec 14016 17 14022
subst 13994 13995 13962 14013 14023
= 13958 4722
+ 1 117
= 118 14026
spec 15 17 2367
spec 14027 1 14028
refl 13931
law 14030
subst 14025 25 42 14029 14031
subst 13991 13992 13962 14024 14032
refl 13932
law 14034
subst 13990 13931 13962 14033 14035
subst 13961 13963 13957 13989 14036
subst 13960 13932 13957 14037 14035
+ 3395 132
+ 14039 4943
+ 4654 283
+ 14041 4952
= 14042 1
+ 14041 1
= 14044 13980
+ 294 5
+ 14046 1
+ 294 8
= 14047 14048
all 14049
spec 23 3395 2367
spec 14050 132 14051
spec 14045 4943 14052
subst 14043 13968 13957 13978 14053
+ 14039 10974
+ 14041 13271
= 14056 14044
refl 14055
law 14058
subst 14057 10974 4943 14003 14059
= 13954 14007
= 13953 1
+ 132 3395
spec 13973 3395 13974
= 13953 3344
refl 13889
law 14066
subst 14065 3394 3395 14009 14067
subst 14062 14063 14039 14064 14068
refl 13952
law 14070
subst 14061 13889 14039 14069 14071
subst 13955 14055 14040 14060 14072
subst 13955 14040 13957 14054 14073
subst 13955 13957 13932 14038 14074
= 13950 14007
refl 13948
law 14077
subst 14076 13897 13889 2367 14078
subst 13951 13952 13932 14075 14079
+ 4943 283
+ 4636 14081
= 1 13950
+ 4636 283
+ 14084 4943
* 17 295
+ 14086 260
+ 14087 4952
= 14088 1
+ 283 4943
+ 4636 14090
+ 260 4952
+ 14086 14092
+ 14086 1
= 14093 14094
+ 1 260
= 3963 14096
spec 15 283 2367
spec 14097 4943 14098
refl 14091
law 14100
subst 14095 14090 14081 14099 14101
+ 14087 1
+ 14086 3963
= 14103 14104
* 117 293
+ 14106 5
+ 14107 1
+ 14106 8
= 14108 14109
all 14110
spec 23 4636 2367
spec 14111 283 14112
spec 14105 4943 14113
subst 14089 14091 14082 14102 14114
+ 14084 10974
+ 14087 13271
= 14117 14103
refl 14116
law 14119
subst 14118 10974 4943 14003 14120
= 13949 1
+ 283 4636
spec 14097 4636 14098
= 13949 3963
spec 14001 5 14002
refl 13897
law 14127
subst 14125 3574 4636 14126 14128
subst 14122 14123 14084 14124 14129
subst 14076 13897 14084 14130 14078
subst 13951 14116 14085 14121 14131
subst 13951 14085 14082 14115 14132
subst 14083 13948 14082 14133 14078
+ 14081 4636
+ 4952 260
+ 14136 14086
= 14137 1
+ 4943 14084
+ 4952 14094
+ 14086 10878
= 14140 14141
+ 10939 8
+ 5 10940
= 14143 14144
all 14145
spec 34 4943 2367
spec 14146 4636 14147
spec 14142 283 14148
+ 4943 14123
+ 260 14086
+ 4952 14151
= 14152 10878
refl 14150
law 14154
subst 14153 14123 14084 14124 14155
+ 14136 1
+ 4952 3963
= 14157 14158
+ 11028 1
= 14160 14143
all 14161
spec 23 4943 2367
spec 14162 283 14163
spec 14159 4636 14164
subst 14138 14150 14139 14156 14165
subst 14138 14139 14082 14149 14166
+ 14081 3574
+ 14136 2884
= 14169 14157
refl 14168
law 14171
subst 14170 3574 4636 14126 14172
+ 1 2884
= 13946 14174
= 13945 1
= 13945 3963
refl 13943
law 14178
subst 14177 10974 4943 14003 14179
subst 14176 14090 14081 14099 14180
refl 13944
law 14182
subst 14175 13943 14081 14181 14183
subst 13947 14168 14135 14173 14184
subst 13947 14135 14082 14167 14185
subst 13947 14082 13948 14134 14186
subst 13947 13948 13932 14080 14187
= 13941 14174
refl 13938
law 14190
subst 14189 13937 13943 2367 14191
subst 13942 13944 13932 14188 14192
+ 2537 260
+ 4636 14194
= 1 13941
+ 14194 4636
+ 2712 267
+ 14198 14086
= 14199 1
+ 4636 260
+ 2537 14201
+ 2712 14094
+ 2712 1
+ 14086 14204
= 14203 14205
+ 1026 8
+ 1026 1
+ 5 14208
= 14207 14209
all 14210
spec 34 2537 2367
spec 14211 4636 14212
spec 14206 260 14213
+ 260 4636
+ 2537 14215
+ 267 14086
+ 2712 14217
= 14218 14204
+ 1 267
= 4069 14220
spec 15 260 2367
spec 14221 4636 14222
refl 14216
law 14224
subst 14219 14215 14201 14223 14225
+ 14198 1
+ 2712 4069
= 14227 14228
+ 1026 5
+ 14230 1
= 14231 14207
all 14232
spec 23 2537 2367
spec 14233 260 14234
spec 14229 4636 14235
subst 14200 14216 14202 14226 14236
subst 14200 14202 14195 14214 14237
+ 14194 3574
+ 14198 2884
= 14240 14227
refl 14239
law 14242
subst 14241 3574 4636 14126 14243
= 13940 1
+ 260 2537
spec 14221 2537 14222
= 13940 4069
spec 14001 117 14002
refl 13937
law 14250
subst 14248 13936 2537 14249 14251
subst 14245 14246 14194 14247 14252
subst 14189 13937 14194 14253 14191
subst 13942 14239 14197 14244 14254
subst 13942 14197 14195 14238 14255
subst 14196 13938 14195 14256 14191
+ 4636 2537
+ 260 14258
+ 14086 2712
+ 267 14260
= 14261 1
+ 4636 14246
+ 267 2712
+ 14086 14264
= 14265 14094
refl 14263
law 14267
subst 14266 14246 14194 14247 14268
+ 267 14094
+ 14086 4069
= 14270 14271
+ 295 8
+ 5 7024
= 14273 14274
all 14275
spec 34 260 2367
spec 14276 4636 14277
spec 14272 2537 14278
subst 14262 14263 14195 14269 14279
= 13923 4069
= 13922 1
* 267 1214
* 295 1128
= 14284 1
+ 3574 13936
+ 2884 13939
= 14287 1
+ 4636 13936
+ 14086 13939
= 14290 14094
refl 14289
law 14292
subst 14291 13936 2537 14249 14293
+ 1 13939
= 14287 14295
refl 14286
law 14297
subst 14296 3574 4636 14126 14298
subst 14288 14289 14258 14294 14299
* 295 25
+ 2884 4722
= 14301 14302
spec 14020 5 14021
spec 14303 117 14304
subst 14285 14286 14258 14300 14305
= 13922 4722
= 133 13546
spec 15 117 2367
spec 14308 5 14309
refl 13929
law 14311
subst 14307 140 1214 14310 14312
subst 14282 14283 14258 14306 14313
refl 13930
law 14315
subst 14281 13929 14258 14314 14316
subst 13935 14259 14195 14280 14317
subst 13935 14195 13938 14257 14318
subst 13935 13938 13932 14193 14319
mp 13933 13934 14320
intro 14321
mp 13927 13928 14322
intro 14323
mp 13921 2367 14324
intro 14325
gen 14326
mp 13900 2367 14327
intro 14328
dne 14329
mp 13912 2367 14330
intro 14331
gen 14332
mp 13903 2367 14333
intro 14334
dne 14335
mp 13896 2367 14336
intro 14337
gen 14338
mp 1145 2367 14339
intro 14340
dne 14341
mp 13887 2367 14342
intro 14343
gen 14344
mp 1148 2367 14345
intro 14346
dne 14347
intro 14348
intro 14349
gen 14350
gen 14351
gen 14352
gen 14353
mp 1251 13879 14354
intro 14355
imp 417 1320
imp 126 14357
spec 219 5 2367
spec 14358 1 14359
+ 5 132
= 255 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 126
imp 1245 14366
+ 5 283
= 174 14368
imp 14369 89
all 14370
imp 14371 89
imp 14372 113
imp 12771 14373
all 14374
spec 1222 17 2367
spec 14375 5 14376
spec 14367 1 14377
mp 1165 14378 2367
= 118 1214
imp 14380 89
all 14381
imp 14382 89
= 255 132
imp 14384 89
all 14385
imp 14386 89
imp 769 1929
imp 14387 14388
spec 9944 17 9946
spec 14389 42 14390
mp 871 14391 2367
spec 14381 1 2367
mp 9980 14393 14029
intro 14394
mp 14383 14392 14395
mp 1218 14379 14396
mp 113 14360 14397
= 7 1131
imp 14399 89
all 14400
imp 14401 89
= 174 14361
imp 14403 89
all 14404
imp 14405 89
imp 14406 113
imp 1238 14407
spec 14375 1 14376
spec 14408 5 14409
+ 17 1129
+ 132 1132
= 14411 14412
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
imp 1245 14419
= 6027 12756
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 12771 14427
all 14428
spec 1177 17 2367
spec 14429 5 14430
spec 14420 1 14431
mp 1165 14432 2367
mp 1174 14410 14433
= 118 1131
imp 14435 89
all 14436
imp 14437 89
imp 769 191
imp 2201 14439
+ 5 17
spec 10551 17 10552
spec 14440 14441 14442
mp 574 14443 2367
= 18 14441
spec 14436 5 2367
spec 14027 5 14028
mp 14445 14446 14447
intro 14448
mp 14438 14444 14449
mp 14402 14434 14450
mp 209 14398 14451
intro 14452
intro 14453
intro 14454
gen 14455
gen 14456
gen 14457
mp 1229 14356 14458
intro 14459
= 174 17
imp 14461 89
all 14462
imp 14463 89
spec 186 5 2367
+ 1214 1
= 14466 17
imp 14467 89
all 14468
imp 14469 89
= 255 1128
imp 14471 89
all 14472
imp 14473 89
+ 1128 1
= 14475 5
imp 14476 89
all 14477
imp 14478 89
imp 14479 1929
imp 14474 14480
spec 9944 42 9946
spec 14481 5 14482
mp 1218 14483 2367
imp 191 14479
imp 1238 14485
+ 17 283
+ 14487 1
= 14488 5
imp 14489 89
all 14490
imp 14491 89
imp 191 14492
imp 12771 14493
all 14494
spec 1212 17 2367
spec 14495 1 14496
spec 14486 5 14497
mp 1174 14498 14433
imp 425 574
spec 705 5 2367
spec 14500 1 14501
mp 205 14502 2367
mp 530 14499 14503
mp 14470 14484 14504
mp 14464 14465 14505
intro 14506
dne 14507
intro 14508
intro 14509
gen 14510
gen 14511
gen 14512
mp 1223 14460 14513
intro 14514
spec 8260 1 8269
mp 8254 14516 8271
mp 191 14517 2367
+ 117 132
+ 14519 1
= 14520 17
imp 14521 89
all 14522
imp 14523 89
= 164 17
imp 14525 89
all 14526
imp 14527 89
= 14520 140
imp 14529 89
all 14530
imp 14531 89
+ 132 283
+ 14533 1
= 14534 138
imp 14535 89
all 14536
imp 14537 89
= 139 5
imp 14539 89
all 14540
imp 14541 89
= 14534 5
imp 14543 89
all 14544
imp 14545 89
imp 14542 14546
imp 14538 14547
+ 283 260
+ 14549 1
= 14550 17
imp 14551 89
all 14552
imp 14553 89
= 14550 5
imp 14555 89
all 14556
imp 14557 89
imp 113 14558
imp 14554 14559
all 14560
spec 130 1131 2367
spec 14561 25 14562
spec 14548 5 14563
= 14534 10045
imp 14565 89
all 14566
imp 14567 89
imp 3348 14568
imp 3339 14569
= 3344 283
imp 14571 89
all 14572
imp 14573 89
= 10054 623
imp 14575 89
all 14576
imp 14577 89
imp 113 14578
imp 14574 14579
all 14580
= 3963 117
imp 14582 89
all 14583
imp 14584 89
+ 260 17
+ 14586 1
= 14587 140
imp 14588 89
all 14589
imp 14590 89
imp 113 14591
imp 14585 14592
all 14593
all 14594
spec 149 17 2367
spec 14595 17 14596
spec 14581 117 14597
spec 14570 1 14598
spec 97 17 2367
mp 10038 14599 14600
= 1157 5
imp 14602 89
all 14603
imp 14604 89
= 1132 5
imp 14606 89
all 14607
imp 14608 89
imp 197 3348
imp 14609 14610
spec 1090 117 2367
spec 14611 1 14612
+ 138 1132
= 1141 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 14605
imp 14605 14621
imp 14623 89
imp 14622 14624
+ 10053 4457
= 13880 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 14609
imp 14609 14633
imp 14635 89
imp 14634 14636
imp 14637 89
+ 117 3574
+ 1187 3394
= 14639 14640
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
all 14645
imp 14646 89
= 4457 5
imp 14648 89
all 14649
imp 14650 89
imp 14647 14651
imp 14651 14647
imp 14653 89
imp 14652 14654
imp 14655 89
all 14656
spec 1202 117 2367
spec 14657 17 14658
spec 14638 1 14659
mp 14622 2367 2367
intro 14661
intro 14662
mp 14625 14660 14663
intro 14664
dne 14665
= 13880 6028
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
= 1 140
refl 25
law 14675
subst 14674 25 5 2367 14676
subst 14673 5 25 14677 2367
mp 14621 14666 14678
mp 14605 14613 14679
mp 197 14680 2367
mp 769 14601 14681
mp 14532 14564 14682
= 140 1
imp 14684 14542
spec 115 25 2367
spec 14685 5 14686
mp 110 14687 2367
mp 14528 14683 14688
intro 14689
imp 9941 9629
spec 194 17 2367
spec 14691 5 14692
mp 10548 14693 2367
= 12933 1
= 12933 118
refl 9989
law 14697
subst 14696 0 1 13715 14698
subst 14695 25 5 2367 14699
= 1 12933
add0 17
law 14702
subst 14701 9989 17 14703 14698
subst 5871 9989 5 14700 14704
mp 37 14694 14705
intro 14706
mp 197 14690 14707
mp 14524 2367 14708
intro 14709
gen 14710
mp 112 14518 14711
intro 14712
dne 14713
intro 14714
intro 14715
gen 14716
gen 14717
gen 14718
mp 1213 14515 14719
intro 14720
+ 0 1157
= 1166 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
all 14727
imp 14728 89
+ 0 1132
= 14411 14730
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14737 14605
spec 1126 17 2367
spec 14738 1 14739
+ 1187 1155
+ 12933 1157
= 14741 14742
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
+ 1131 1129
+ 9989 1132
= 14750 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
all 14756
imp 14757 89
= 1230 14730
imp 14759 89
all 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14758 14765
+ 1128 4944
+ 1131 4457
= 14767 14768
imp 14769 89
all 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
imp 14775 12763
all 14776
+ 1128 3574
+ 1131 3394
= 14778 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
all 14784
imp 14785 89
+ 132 3574
+ 117 3394
= 14787 14788
imp 14789 89
all 14790
imp 14791 89
imp 14792 89
all 14793
imp 14794 89
imp 14786 14795
all 14796
all 14797
spec 1153 17 2367
spec 14798 1 14799
spec 14777 0 14800
spec 14766 5 14801
+ 132 117
+ 14803 1129
= 14804 1231
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
= 1 9989
refl 9987
law 14813
subst 14812 9987 5 9993 14814
refl 8
law 14816
spec 14420 8 14431
mp 1195 14818 2367
subst 14419 8 8 14817 14819
subst 14811 5 9987 14815 14820
mp 14749 14802 14821
mp 14729 14740 14822
intro 14823
mp 1196 2367 14824
= 14741 1167
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
+ 14803 1132
= 14411 14833
imp 14834 89
all 14835
imp 14836 89
imp 14837 89
all 14838
imp 14839 89
imp 14811 14840
spec 14429 8 14430
spec 14841 5 14842
+ 132 0
+ 14844 1132
= 14411 14845
imp 14846 89
all 14847
imp 14848 89
imp 14849 89
all 14850
imp 14851 89
imp 14765 14758
imp 12763 14775
all 14854
imp 14795 14786
all 14856
all 14857
spec 1182 17 2367
spec 14858 1 14859
spec 14855 0 14860
spec 14853 5 14861
imp 14605 14737
spec 1185 17 2367
spec 14863 1 14864
mp 1105 14865 2367
mp 14729 14862 14866
subst 14852 8 8 14817 14867
subst 14811 9987 5 9993 14868
mp 14832 14843 14869
intro 14870
mp 1197 14825 14871
intro 14872
gen 14873
gen 14874
gen 14875
mp 1203 14721 14876
intro 14877
= 1156 14722
imp 14879 89
all 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
+ 17 12929
= 14886 1117
imp 14887 89
all 14888
imp 14889 89
spec 14883 0 2367
+ 0 70
= 12693 14892
spec 14888 1 2367
= 14886 1
= 153 1
+ 0 153
= 1 14897
= 14897 1
+ 0 13050
spec 3 13050 2367
= 14897 2
refl 14892
law 14903
subst 14902 70 13050 13057 14904
subst 14899 14900 13050 14901 14905
subst 14898 14892 13050 14906 14904
subst 14896 13050 14892 14907 13057
= 1 153
refl 70
law 14910
subst 14909 70 5 2367 14911
subst 1320 70 14892 14908 14912
= 14886 25
refl 12693
law 14915
subst 14914 12692 0 12938 14916
subst 14895 9987 5 9993 14917
subst 14895 5 14892 14913 14918
mp 14893 14894 14919
intro 14920
mp 14890 14891 14921
intro 14922
mp 14885 2367 14923
intro 14924
gen 14925
mp 1086 2367 14926
intro 14927
dne 14928
intro 14929
gen 14930
gen 14931
mp 1186 14878 14932
intro 14933
+ 117 283
+ 14935 4944
+ 14519 4457
= 14936 14937
imp 14938 89
all 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
+ 132 260
+ 14945 3574
+ 14533 3394
= 14946 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
* 260 17
+ 14935 14955
= 14956 14937
imp 14957 89
all 14958
imp 14959 89
spec 14952 5 2367
spec 14958 1 2367
= 14956 1
+ 17 1141
+ 283 14955
+ 117 14965
= 14966 1
+ 17 1142
+ 117 12755
= 14969 1
+ 13610 1131
+ 14519 4944
= 1 14972
= 14972 1
+ 1131 13610
+ 14519 1574
= 14976 1
+ 13610 117
+ 17 14978
+ 1574 1
+ 117 14980
+ 1574 118
= 14981 14982
+ 132 8
+ 5 133
= 14984 14985
all 14986
spec 34 17 2367
spec 14987 13610 14988
spec 14983 117 14989
+ 117 13610
+ 17 14991
+ 132 1574
+ 117 14993
= 14994 118
spec 14308 13610 14309
refl 14992
law 14997
subst 14995 14991 14978 14996 14998
+ 117 133
= 14520 15000
+ 10045 1
= 15002 14984
all 15003
spec 23 17 2367
spec 15004 117 15005
spec 15001 13610 15006
subst 14977 14992 14979 14999 15007
subst 14977 14979 14971 14990 15008
= 14972 14520
= 4457 1577
spec 66 283 2367
spec 15011 1 15012
refl 1133
law 15014
subst 15010 1132 13610 15013 15015
subst 14974 14975 14971 15009 15016
subst 14973 1133 14971 15017 15015
= 14969 118
= 12755 1
= 12755 133
refl 1142
law 15022
subst 15021 1132 13610 15013 15023
subst 15020 14991 14978 14996 15024
refl 14968
law 15026
subst 15019 1142 14978 15025 15027
subst 14970 14979 14971 14990 15028
subst 14970 14971 1133 15018 15029
= 14966 118
refl 14964
law 15032
subst 15031 1141 1142 2367 15033
subst 14967 14968 1133 15030 15034
+ 1717 1128
= 1 14966
+ 1717 132
+ 17 15038
+ 117 10679
+ 2316 118
= 15040 15041
spec 14987 1717 14988
spec 15042 132 15043
= 14965 1
+ 132 1717
spec 13973 1717 13974
= 14965 3344
spec 15011 5 15012
refl 1141
law 15050
subst 15048 1129 1717 15049 15051
subst 15045 15046 15038 15047 15052
subst 15031 1141 15038 15053 15033
subst 14967 15039 15036 15044 15054
subst 15037 14964 15036 15055 15033
+ 1128 1717
+ 14935 2316
= 15058 1
+ 17 15046
+ 283 2316
+ 117 15061
= 15062 118
refl 15060
law 15064
subst 15063 15046 15038 15047 15065
+ 14935 1
+ 117 3344
= 15067 15068
spec 15004 132 15005
spec 15069 1717 15070
subst 15059 15060 15039 15066 15071
subst 15059 15039 15036 15044 15072
= 14956 15067
refl 1130
law 15075
subst 15074 1129 1717 15049 15076
subst 14963 15057 15036 15073 15077
subst 14963 15036 14964 15056 15078
subst 14963 14964 1133 15035 15079
mp 1134 14962 15080
intro 15081
mp 14960 14961 15082
intro 15083
mp 14954 2367 15084
intro 15085
gen 15086
mp 1145 2367 15087
intro 15088
dne 15089
mp 14944 2367 15090
intro 15091
gen 15092
mp 1148 2367 15093
intro 15094
dne 15095
intro 15096
gen 15097
gen 15098
gen 15099
gen 15100
mp 1183 14934 15101
intro 15102
= 1230 14412
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
all 15108
imp 15109 89
+ 283 4457
= 12755 15111
imp 15112 89
all 15113
imp 15114 89
imp 15115 89
all 15116
imp 15117 89
spec 15116 1 2367
= 1158 1156
spec 15105 5 2367
+ 132 2313
= 1 15122
refl 1156
law 15124
subst 15123 1156 1158 2367 15125
mp 15120 15121 15126
intro 15127
mp 15107 15119 15128
intro 15129
mp 15118 2367 15130
intro 15131
gen 15132
mp 1161 2367 15133
intro 15134
dne 15135
mp 15110 2367 15136
intro 15137
gen 15138
mp 1164 2367 15139
intro 15140
dne 15141
intro 15142
gen 15143
gen 15144
gen 15145
mp 1178 15103 15146
intro 15147
+ 132 4457
= 13880 15149
imp 15150 89
all 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
+ 283 3394
= 13888 15157
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
= 14965 15149
imp 15165 89
all 15166
imp 15167 89
spec 15162 5 2367
spec 15166 1 2367
= 14964 14968
+ 1 14965
+ 1 12755
= 15172 15173
= 14965 12755
imp 15174 15175
+ 1 13937
= 15177 13
= 13937 5
imp 15178 15179
all 15180
spec 46 1141 2367
spec 15181 1142 15182
spec 15176 17 15183
= 1 14969
subst 15185 14968 14971 15029 15027
subst 14974 14971 14968 15186 15017
subst 14963 1133 14968 15187 2367
= 1 14956
subst 15189 1130 15036 15078 15076
subst 14967 15036 1130 15190 15055
subst 14967 1130 14968 15188 15191
mp 15171 15184 15192
mp 1143 15170 15193
intro 15194
mp 15168 15169 15195
intro 15196
mp 15164 2367 15197
intro 15198
gen 15199
mp 1136 2367 15200
intro 15201
dne 15202
mp 15156 2367 15203
intro 15204
gen 15205
mp 1139 2367 15206
intro 15207
dne 15208
intro 15209
gen 15210
gen 15211
gen 15212
gen 15213
mp 1154 15148 15214
intro 15215
= 1157 117
imp 15217 89
all 15218
imp 15219 89
+ 117 151
= 1157 15221
imp 15222 89
all 15223
imp 15224 89
= 1157 151
imp 15226 89
all 15227
imp 15228 89
= 1132 10045
imp 15230 89
all 15231
imp 15232 89
= 1132 132
imp 15234 89
all 15235
imp 15236 89
imp 15233 15237
imp 14609 15238
= 4457 18
imp 15240 89
all 15241
imp 15242 89
= 4457 17
imp 15244 89
all 15245
imp 15246 89
imp 15243 15247
imp 14651 15248
all 15249
spec 1114 117 2367
spec 15250 17 15251
spec 15239 153 15252
= 153 153
spec 15227 5 2367
refl 153
law 15256
mp 15254 15255 15257
intro 15258
mp 15229 15253 15259
= 391 1116
spec 15223 1 2367
= 1155 1
= 1 15221
refl 1116
law 15265
subst 15264 1116 1117 2367 15266
+ 0 1155
= 1 15268
= 15268 1
+ 0 13054
spec 3 13054 2367
= 15268 2
= 1157 10543
spec 66 117 2367
spec 15274 1 15275
refl 1117
law 15277
subst 15273 391 13054 15276 15278
subst 15270 15271 13054 15272 15279
subst 15269 1117 13054 15280 15278
subst 15263 13054 1117 15281 15276
subst 15263 1117 1116 15267 15282
mp 15261 15262 15283
intro 15284
mp 15225 15260 15285
mp 15220 2367 15286
intro 15287
gen 15288
mp 1120 2367 15289
intro 15290
dne 15291
mp 395 2367 15292
intro 15293
gen 15294
mp 1123 2367 15295
intro 15296
dne 15297
intro 15298
gen 15299
gen 15300
mp 1127 15216 15301
intro 15302
= 391 14441
imp 15304 89
all 15305
imp 15306 89
= 1157 17
imp 15308 89
all 15309
imp 15310 89
= 1157 18
imp 15312 89
all 15313
imp 15314 89
imp 15315 14605
imp 15311 15316
= 1132 17
imp 15318 89
all 15319
imp 15320 89
= 1132 18
imp 15322 89
all 15323
imp 15324 89
imp 15325 14609
imp 15321 15326
all 15327
spec 1109 17 2367
spec 15328 1 15329
spec 15317 5 15330
mp 1105 15331 2367
spec 9980 1 9981
subst 14605 8 13 15333 2367
mp 15307 15332 15334
intro 15335
intro 15336
gen 15337
gen 15338
gen 15339
mp 1115 15303 15340
intro 15341
= 1157 1187
imp 15343 89
all 15344
= 1132 117
imp 15346 89
all 15347
imp 15348 89
+ 14803 1
= 15350 132
imp 15351 89
all 15352
imp 15353 89
spec 92 132 2367
subst 14651 0 17 13753 15355
intro 15356
= 118 0
imp 15358 89
all 15359
imp 15360 89
spec 1096 17 2367
+ 0 132
= 14520 15363
imp 15364 89
all 15365
imp 15366 89
+ 0 5
= 15002 15368
imp 15369 89
all 15370
imp 15371 89
= 133 0
imp 15373 89
all 15374
imp 15375 89
imp 15372 15376
+ 623 1
= 15378 18
imp 15379 89
all 15380
imp 15381 89
= 3344 17
imp 15383 89
all 15384
imp 15385 89
imp 15382 15386
all 15387
spec 171 17 2367
spec 15388 0 15389
spec 15377 117 15390
= 15350 15363
imp 15392 89
all 15393
imp 15394 89
= 14520 14803
imp 15396 89
all 15397
imp 15398 89
+ 283 132
= 14534 15400
imp 15401 89
all 15402
imp 15403 89
+ 15400 1
= 15405 5
imp 15406 89
all 15407
imp 15408 89
imp 15409 14546
imp 15404 15410
+ 0 117
spec 14561 1187 14562
spec 15411 15412 15413
= 1131 1187
= 14519 1
imp 15416 14546
spec 115 1131 2367
spec 15417 1187 15418
= 1 14803
spec 14308 17 14309
refl 1187
law 15422
subst 15420 1187 1131 15421 15423
mp 15415 15419 15424
mp 15399 15414 15425
= 133 15363
imp 15427 89
all 15428
imp 15429 89
= 15405 283
imp 15431 89
all 15432
imp 15433 89
imp 3348 15409
imp 15434 15435
+ 260 283
+ 15437 1
= 15438 17
imp 15439 89
all 15440
imp 15441 89
= 15438 5
imp 15443 89
all 15444
imp 15445 89
imp 113 15446
imp 15442 15447
all 15448
spec 130 1187 2367
spec 15449 117 15450
spec 15436 15412 15451
mp 15354 15452 2367
= 117 15412
imp 5366 3348
spec 115 117 2367
spec 15455 15412 15456
= 1 15363
spec 3 117 2367
refl 15412
law 15460
subst 15458 15412 117 15459 15461
mp 15454 15457 15462
mp 15430 15453 15463
mp 15395 15426 15464
mp 15367 15391 15465
mp 15361 15362 15466
mp 1266 15357 15467
intro 15468
= 13217 132
imp 15470 89
all 15471
imp 15472 89
= 15350 1129
imp 15474 89
all 15475
imp 15476 89
= 15405 14955
imp 15478 89
all 15479
imp 15480 89
+ 14955 1
= 15482 5
imp 15483 89
all 15484
imp 15485 89
imp 15486 15409
imp 15481 15487
spec 15449 1157 15450
spec 15488 117 15489
= 1187 1157
= 14803 1
imp 15492 15409
spec 115 1187 2367
spec 15493 1157 15494
= 1 1129
refl 1157
law 15497
subst 15496 1157 1187 2367 15498
mp 15491 15495 15499
mp 15477 15490 15500
= 10358 132
imp 15502 89
all 15503
imp 15504 89
= 13217 2313
imp 15506 89
all 15507
imp 15508 89
= 15482 2534
imp 15510 89
all 15511
imp 15512 89
+ 2534 1
= 15514 5
imp 15515 89
all 15516
imp 15517 89
imp 15518 15486
imp 15513 15519
+ 13936 1
= 15521 17
imp 15522 89
all 15523
imp 15524 89
= 15521 5
imp 15526 89
all 15527
imp 15528 89
imp 113 15529
imp 15525 15530
all 15531
spec 130 1157 2367
spec 15532 1155 15533
spec 15520 117 15534
= 3963 260
imp 15536 89
all 15537
imp 15538 89
= 15482 4944
imp 15540 89
all 15541
imp 15542 89
imp 113 15543
imp 15539 15544
= 4069 267
imp 15546 89
all 15547
imp 15548 89
+ 10974 1
= 15550 3574
imp 15551 89
all 15552
imp 15553 89
imp 113 15554
imp 15549 15555
all 15556
= 7024 117
imp 15558 89
all 15559
imp 15560 89
+ 2884 1
= 15562 153
imp 15563 89
all 15564
imp 15565 89
imp 113 15566
imp 15561 15567
all 15568
all 15569
spec 162 132 2367
spec 15570 132 15571
spec 15557 1 15572
spec 15545 5 15573
spec 97 132 2367
mp 14574 15574 15575
imp 425 417
spec 211 5 2367
spec 15577 1 15578
mp 205 15579 2367
mp 209 15576 15580
mp 15509 15535 15581
= 1155 117
= 2313 1
imp 15584 15518
spec 115 1155 2367
spec 15585 117 15586
mp 15583 15587 2367
mp 15505 15582 15588
mp 15473 15501 15589
mp 15354 15469 15590
mp 15349 2367 15591
intro 15592
= 4457 132
imp 15594 89
all 15595
imp 15596 89
spec 15595 1 2367
= 14412 14803
+ 1 4944
= 15600 13546
= 4944 132
imp 15601 15602
+ 1 10974
= 15604 13
= 10974 5
imp 15605 15606
all 15607
spec 46 1132 2367
spec 15608 117 15609
spec 15603 132 15610
= 13880 1
+ 2313 1132
+ 2534 4944
= 15614 1
* 283 25
* 260 140
= 15617 1
= 15617 4457
refl 15616
law 15620
subst 15619 25 5 2367 15621
subst 15618 1129 14803 2367 15622
= 1 15617
* 260 118
+ 2534 4457
= 15625 15626
* 267 8
+ 3574 3394
= 15628 15629
all 15630
spec 74 283 2367
spec 15631 17 15632
spec 15627 1 15633
subst 15624 15616 15613 15634 15621
subst 15615 15616 14803 15623 15635
= 13880 15600
= 1 2534
refl 2313
law 15639
subst 15638 2313 132 2367 15640
refl 14412
law 15642
subst 15637 132 2313 15641 15643
subst 15612 15613 14803 15636 15644
mp 15599 15611 15645
mp 15346 15598 15646
intro 15647
mp 15597 2367 15648
intro 15649
gen 15650
mp 112 2367 15651
intro 15652
dne 15653
mp 15349 2367 15654
intro 15655
mp 205 15593 15656
intro 15657
dne 15658
mp 15349 2367 15659
intro 15660
gen 15661
mp 15345 2367 15662
intro 15663
dne 15664
mp 15311 2367 15665
intro 15666
gen 15667
mp 394 2367 15668
intro 15669
dne 15670
intro 15671
intro 15672
gen 15673
gen 15674
gen 15675
mp 1110 15342 15676
intro 15677
spec 219 1 2367
spec 218 0 15679
mp 1095 15680 2367
mp 102 15681 4530
intro 15682
gen 15683
mp 1097 15678 15684
intro 15685
= 12884 17
imp 15687 89
all 15688
imp 15689 89
= 118 153
imp 15691 89
all 15692
imp 15693 89
= 133 151
imp 15695 89
all 15696
imp 15697 89
= 152 5
imp 15699 89
all 15700
imp 15701 89
imp 15702 769
imp 15698 15703
imp 113 3348
imp 15386 15705
all 15706
spec 130 17 2367
spec 15707 70 15708
spec 15704 5 15709
= 133 1155
imp 15711 89
all 15712
imp 15713 89
imp 382 15714
spec 412 17 2367
spec 15715 1 15716
mp 382 15717 13652
mp 15694 15710 15718
imp 14896 15702
spec 115 70 2367
spec 15720 5 15721
mp 1084 15722 2367
mp 15690 15719 15723
intro 15724
= 153 391
subst 15726 1 0 2367 14911
subst 14896 12692 0 12938 15727
subst 1320 70 0 15728 14912
mp 1267 2367 15729
intro 15730
mp 197 15725 15731
mp 122 2367 15732
intro 15733
gen 15734
mp 1086 2367 15735
intro 15736
dne 15737
intro 15738
intro 15739
gen 15740
gen 15741
mp 1091 15686 15742
intro 15743
imp 1470 89
all 15745
imp 15746 89
imp 15747 89
all 15748
imp 15749 89
imp 1080 15750
all 15751
imp 1687 89
all 15753
imp 15754 89
imp 15755 89
all 15756
imp 15757 89
ind 1080
s 4986
+ 15760 1
= 15761 302
imp 15762 89
all 15763
imp 15764 89
+ 307 4986
= 267 15766
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
imp 15765 15771
imp 15772 89
s 4991
+ 15774 1
= 15775 321
imp 15776 89
all 15777
imp 15778 89
+ 326 4991
= 283 15780
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 15779 15785
imp 15786 89
imp 15787 89
imp 15773 15788
imp 15789 89
imp 292 15790
imp 276 15791
imp 259 15792
all 15793
all 15794
all 15795
imp 237 1664
imp 15797 89
imp 15798 89
imp 15796 15799
imp 15800 89
imp 15801 89
imp 253 15802
imp 15803 89
imp 15804 89
imp 237 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
all 15811
imp 15812 89
imp 15813 89
all 15814
imp 15815 89
imp 15816 89
all 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
spec 15756 51 2367
spec 15820 0 2367
+ 3026 296
s 15825
+ 15826 1
= 15827 302
imp 15828 89
all 15829
imp 15830 89
+ 307 15825
= 267 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15831 15837
imp 15838 89
imp 15839 15788
imp 15840 89
imp 292 15841
imp 276 15842
imp 259 15843
all 15844
all 15845
all 15846
imp 15847 347
imp 15848 89
imp 15849 89
imp 253 15850
imp 15851 89
imp 15852 89
imp 237 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
all 15865
imp 15866 89
spec 368 5 2367
spec 15867 1 15868
mp 367 15824 15869
intro 15870
mp 15822 15823 15871
intro 15872
mp 15758 15759 15873
= 939 4583
imp 15875 89
all 15876
imp 15877 89
+ 4588 260
= 132 15879
imp 15880 89
all 15881
imp 15882 89
imp 15883 89
imp 15878 15884
imp 15885 89
imp 15886 4612
imp 15887 89
imp 15888 89
imp 4580 15889
imp 15890 89
imp 15891 89
imp 253 15892
imp 15893 89
imp 15894 89
imp 237 15895
imp 15896 89
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
all 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 2311 89
all 15916
imp 15917 89
imp 15918 89
all 15919
imp 15920 89
* 293 260
+ 3544 15922
s 15923
+ 15924 1
= 15925 4583
imp 15926 89
all 15927
imp 15928 89
+ 4588 15923
= 132 15930
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 15929 15935
imp 15936 89
imp 15937 4612
imp 15938 89
imp 15939 89
imp 4580 15940
imp 15941 89
imp 15942 89
imp 253 15943
imp 15944 89
imp 15945 89
imp 237 15946
imp 15947 89
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 15957 89
all 15958
imp 15959 89
imp 15960 89
all 15961
imp 15962 89
spec 15919 9937 2367
spec 15961 10544 2367
* 293 283
+ 3544 15966
s 15967
+ 15968 1
= 15969 4583
imp 15970 89
all 15971
imp 15972 89
+ 4588 15967
= 132 15974
imp 15975 89
all 15976
imp 15977 89
imp 15978 89
imp 15973 15979
imp 15980 89
+ 267 11036
s 15982
+ 15983 1
= 15984 4598
imp 15985 89
all 15986
imp 15987 89
+ 4603 15982
= 17 15989
imp 15990 89
all 15991
imp 15992 89
imp 15993 89
imp 15988 15994
imp 15995 89
imp 15996 89
imp 15981 15997
imp 15998 89
imp 15999 89
imp 4580 16000
imp 16001 89
imp 16002 89
imp 253 16003
imp 16004 89
imp 16005 89
imp 237 16006
imp 16007 89
imp 16008 89
all 16009
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 10130 16020
* 260 896
* 889 283
+ 16022 16023
s 16024
+ 16025 1
= 16026 2259
imp 16027 89
all 16028
imp 16029 89
+ 2264 16024
= 132 16031
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
imp 16030 16036
imp 16037 89
* 283 896
+ 260 16039
s 16040
+ 16041 1
= 16042 2274
imp 16043 89
all 16044
imp 16045 89
+ 2279 16040
= 17 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 16046 16052
imp 16053 89
imp 16054 89
imp 16038 16055
imp 16056 89
imp 16057 89
imp 2256 16058
imp 16059 89
imp 16060 89
imp 253 16061
imp 16062 89
imp 16063 89
imp 237 16064
imp 16065 89
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
all 16076
imp 16077 89
imp 1573 16078
all 16079
* 260 894
* 896 283
+ 16081 16082
s 16083
+ 16084 1
= 16085 1012
imp 16086 89
all 16087
imp 16088 89
+ 1017 16083
= 132 16090
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
imp 16089 16095
imp 16096 89
* 283 894
+ 260 16098
s 16099
+ 16100 1
= 16101 1031
imp 16102 89
all 16103
imp 16104 89
+ 1036 16099
= 17 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 16105 16111
imp 16112 89
imp 16113 89
imp 16097 16114
imp 16115 89
imp 16116 89
imp 4677 16117
imp 16118 89
imp 16119 89
imp 253 16120
imp 16121 89
imp 16122 89
imp 237 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
imp 10157 16137
all 16138
all 16139
* 260 1477
+ 16141 1006
s 16142
+ 16143 1
= 16144 1012
imp 16145 89
all 16146
imp 16147 89
+ 1017 16142
= 132 16149
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 16148 16154
imp 16155 89
* 283 1477
+ 260 16157
s 16158
+ 16159 1
= 16160 1031
imp 16161 89
all 16162
imp 16163 89
+ 1036 16158
= 17 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
imp 16164 16170
imp 16171 89
imp 16172 89
imp 16156 16173
imp 16174 89
imp 16175 89
imp 4765 16176
imp 16177 89
imp 16178 89
imp 253 16179
imp 16180 89
imp 16181 89
imp 237 16182
imp 16183 89
imp 16184 89
all 16185
imp 16186 89
imp 16187 89
all 16188
imp 16189 89
imp 16190 89
all 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
imp 10188 16196
all 16197
all 16198
all 16199
spec 1073 132 2367
spec 16200 117 16201
spec 16140 17 16202
spec 16080 5 16203
spec 16021 1 16204
mp 995 16205 2367
mp 1068 15965 16206
intro 16207
mp 15963 15964 16208
intro 16209
mp 15921 2367 16210
intro 16211
gen 16212
mp 1076 2367 16213
intro 16214
dne 16215
mp 15915 2367 16216
intro 16217
gen 16218
mp 1079 2367 16219
intro 16220
dne 16221
intro 16222
gen 16223
mp 15752 15874 16224
gen 16225
gen 16226
mp 1083 15744 16227
intro 16228
* 260 889
+ 267 16230
s 16231
+ 16232 1
= 16233 4598
imp 16234 89
all 16235
imp 16236 89
+ 4603 16231
= 17 16238
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
imp 16237 16243
imp 16244 89
imp 16245 89
imp 15937 16246
imp 16247 89
imp 16248 89
imp 4580 16249
imp 16250 89
imp 16251 89
imp 253 16252
imp 16253 89
imp 16254 89
imp 237 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
all 16267
imp 16268 89
* 295 896
* 889 267
+ 16270 16271
s 16272
+ 16273 1
= 16274 2259
imp 16275 89
all 16276
imp 16277 89
+ 2264 16272
= 132 16279
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
imp 16278 16284
imp 16285 89
* 267 896
+ 295 16287
s 16288
+ 16289 1
= 16290 2274
imp 16291 89
all 16292
imp 16293 89
+ 2279 16288
= 17 16295
imp 16296 89
all 16297
imp 16298 89
imp 16299 89
imp 16294 16300
imp 16301 89
imp 16302 89
imp 16286 16303
imp 16304 89
imp 16305 89
imp 2256 16306
imp 16307 89
imp 16308 89
imp 253 16309
imp 16310 89
imp 16311 89
imp 237 16312
imp 16313 89
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 16323 89
all 16324
imp 16325 89
* 293 894
* 896 295
+ 16327 16328
s 16329
+ 16330 1
= 16331 2480
imp 16332 89
all 16333
imp 16334 89
+ 2485 16329
= 132 16336
imp 16337 89
all 16338
imp 16339 89
imp 16340 89
imp 16335 16341
imp 16342 89
* 295 894
+ 293 16344
s 16345
+ 16346 1
= 16347 2495
imp 16348 89
all 16349
imp 16350 89
+ 2500 16345
= 17 16352
imp 16353 89
all 16354
imp 16355 89
imp 16356 89
imp 16351 16357
imp 16358 89
imp 16359 89
imp 16343 16360
imp 16361 89
imp 16362 89
imp 2477 16363
imp 16364 89
imp 16365 89
imp 253 16366
imp 16367 89
imp 16368 89
imp 237 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
* 889 1477
* 894 293
+ 16384 16385
s 16386
+ 16387 1
= 16388 2655
imp 16389 89
all 16390
imp 16391 89
+ 2660 16386
= 132 16393
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 16392 16398
imp 16399 89
* 293 1477
+ 889 16401
s 16402
+ 16403 1
= 16404 2670
imp 16405 89
all 16406
imp 16407 89
+ 2675 16402
= 17 16409
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 16408 16414
imp 16415 89
imp 16416 89
imp 16400 16417
imp 16418 89
imp 16419 89
imp 2652 16420
imp 16421 89
imp 16422 89
imp 253 16423
imp 16424 89
imp 16425 89
imp 237 16426
imp 16427 89
imp 16428 89
all 16429
imp 16430 89
imp 16431 89
all 16432
imp 16433 89
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
all 16438
imp 16439 89
= 16274 2274
imp 16441 89
all 16442
imp 16443 89
+ 2279 16272
= 17 16445
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 16444 16450
imp 16451 89
= 174 1949
imp 16453 89
all 16454
imp 16455 89
imp 16456 832
all 16457
all 16458
imp 16459 89
imp 16452 16460
imp 16461 89
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
all 16466
= 255 2495
imp 16468 89
all 16469
imp 16470 89
+ 2500 117
= 17 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16471 16477
imp 16478 89
= 174 2009
imp 16480 89
all 16481
imp 16482 89
imp 863 477
imp 16483 16484
all 16485
all 16486
imp 16487 89
imp 16479 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
all 16494
imp 16495 89
* 173 293
s 16497
= 7 16498
imp 16499 89
all 16500
imp 16501 89
* 1 16498
+ 16503 5
= 889 16504
imp 16505 89
all 16506
imp 16507 89
imp 16508 89
imp 16502 16509
imp 16510 89
imp 16511 477
imp 816 16512
all 16513
all 16514
imp 16515 89
imp 812 16516
imp 16517 89
imp 16518 89
all 16519
imp 16520 89
imp 16521 89
all 16522
imp 16523 89
all 16524
= 896 824
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 822 16530
imp 16531 89
imp 16532 477
imp 816 16533
all 16534
all 16535
imp 16536 89
imp 812 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
all 16545
all 16546
spec 847 117 2367
spec 16547 17 16548
spec 16525 938 16549
spec 16496 2710 16550
* 896 1475
* 1477 889
+ 16552 16553
s 16554
+ 16555 1
= 16556 2831
imp 16557 89
all 16558
imp 16559 89
+ 2836 16554
= 132 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 16560 16566
imp 16567 89
* 889 1475
+ 896 16569
s 16570
+ 16571 1
= 16572 2846
imp 16573 89
all 16574
imp 16575 89
+ 2851 16570
= 17 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
imp 16576 16582
imp 16583 89
imp 16584 89
imp 16568 16585
imp 16586 89
imp 16587 89
imp 2828 16588
imp 16589 89
imp 16590 89
imp 253 16591
imp 16592 89
imp 16593 89
imp 237 16594
imp 16595 89
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
* 894 1797
* 1475 896
+ 16609 16610
s 16611
+ 16612 1
= 16613 2969
imp 16614 89
all 16615
imp 16616 89
+ 2974 16611
= 132 16618
imp 16619 89
all 16620
imp 16621 89
imp 16622 89
imp 16617 16623
imp 16624 89
* 896 1797
+ 894 16626
s 16627
+ 16628 1
= 16629 2984
imp 16630 89
all 16631
imp 16632 89
+ 2989 16627
= 17 16634
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 16633 16639
imp 16640 89
imp 16641 89
imp 16625 16642
imp 16643 89
imp 16644 89
imp 2966 16645
imp 16646 89
imp 16647 89
imp 253 16648
imp 16649 89
imp 16650 89
imp 237 16651
imp 16652 89
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
= 174 2140
imp 16666 89
all 16667
imp 16668 89
imp 16669 832
all 16670
all 16671
imp 16672 89
imp 16416 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
all 16679
= 255 2846
imp 16681 89
all 16682
imp 16683 89
+ 2851 117
= 17 16685
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 16684 16690
imp 16691 89
= 174 2075
imp 16693 89
all 16694
imp 16695 89
imp 16696 16484
all 16697
all 16698
imp 16699 89
imp 16692 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
spec 16525 1733 16549
spec 16708 16231 16709
= 255 6222
imp 16711 89
all 16712
imp 16713 89
imp 16714 3074
all 16715
all 16716
all 16717
* 1477 2131
* 1797 894
+ 16719 16720
s 16721
+ 16722 1
s 2075
* 16724 117
s 16725
= 16723 16726
imp 16727 89
all 16728
imp 16729 89
* 1 16726
+ 16731 16721
= 132 16732
imp 16733 89
all 16734
imp 16735 89
imp 16736 89
imp 16730 16737
imp 16738 89
* 894 2131
+ 1477 16740
s 16741
+ 16742 1
* 16724 5
s 16744
= 16743 16745
imp 16746 89
all 16747
imp 16748 89
* 1 16745
+ 16750 16741
= 17 16751
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 16749 16756
imp 16757 89
imp 16758 89
imp 16739 16759
imp 16760 89
imp 16761 89
imp 16718 16762
imp 16763 89
imp 16764 89
imp 253 16765
imp 16766 89
imp 16767 89
imp 237 16768
imp 16769 89
imp 16770 89
all 16771
imp 16772 89
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
imp 16779 89
all 16780
imp 16781 89
= 255 6388
imp 16783 89
all 16784
imp 16785 89
imp 16786 2004
all 16787
all 16788
all 16789
* 1475 2066
* 2131 1477
+ 16791 16792
s 16793
+ 16794 1
s 2011
* 16796 117
s 16797
= 16795 16798
imp 16799 89
all 16800
imp 16801 89
* 1 16798
+ 16803 16793
= 132 16804
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
imp 16802 16809
imp 16810 89
* 1477 2066
+ 1475 16812
s 16813
+ 16814 1
* 16796 5
s 16816
= 16815 16817
imp 16818 89
all 16819
imp 16820 89
* 1 16817
+ 16822 16813
= 17 16823
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 16821 16828
imp 16829 89
imp 16830 89
imp 16811 16831
imp 16832 89
imp 16833 89
imp 16790 16834
imp 16835 89
imp 16836 89
imp 253 16837
imp 16838 89
imp 16839 89
imp 237 16840
imp 16841 89
imp 16842 89
all 16843
imp 16844 89
imp 16845 89
all 16846
imp 16847 89
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
= 267 230
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 228 16859
imp 16860 89
= 889 269
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 266 16866
imp 16867 89
= 889 3046
imp 16869 89
all 16870
imp 16871 89
imp 16872 89
imp 3045 16873
imp 16874 89
imp 16875 3070
imp 16876 89
imp 292 16877
imp 16868 16878
imp 16714 16879
all 16880
all 16881
all 16882
= 267 16732
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
imp 16730 16888
imp 16889 89
imp 16890 16759
imp 16891 89
imp 16892 89
imp 16883 16893
imp 16894 89
imp 16895 89
imp 253 16896
imp 16897 89
imp 16898 89
imp 16861 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
spec 16852 117 2367
= 2900 11882
imp 16912 89
all 16913
imp 16914 89
+ 11887 2898
= 293 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16915 16921
imp 16922 89
imp 16923 2929
imp 16924 89
imp 292 16925
imp 11880 16926
imp 2962 16927
all 16928
all 16929
all 16930
* 2967 283
s 16932
= 16613 16933
imp 16934 89
all 16935
imp 16936 89
* 1 16933
+ 16938 16611
= 260 16939
imp 16940 89
all 16941
imp 16942 89
imp 16943 89
imp 16937 16944
imp 16945 89
imp 16946 16642
imp 16947 89
imp 16948 89
imp 16931 16949
imp 16950 89
imp 16951 89
imp 253 16952
imp 16953 89
imp 16954 89
imp 11853 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
imp 16960 89
all 16961
imp 16962 89
spec 16908 17 2367
= 222 11117
imp 16965 89
all 16966
imp 16967 89
+ 11122 51
= 283 16969
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
imp 16968 16974
imp 16975 89
= 117 246
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
imp 244 16981
imp 16982 89
* 254 267
s 16984
= 174 16985
imp 16986 89
all 16987
imp 16988 89
* 1 16985
+ 16990 17
= 295 16991
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
imp 16989 16996
imp 16997 89
* 300 267
s 16999
= 2729 17000
imp 17001 89
all 17002
imp 17003 89
* 1 17000
+ 17005 2727
= 295 17006
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
imp 17004 17011
imp 17012 89
= 260 2750
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 2749 17018
imp 17019 89
imp 17020 89
imp 17013 17021
imp 17022 89
imp 11287 17023
imp 16998 17024
imp 2824 17025
all 17026
all 17027
all 17028
* 2829 132
s 17030
= 16556 17031
imp 17032 89
all 17033
imp 17034 89
* 1 17031
+ 17036 16554
= 283 17037
imp 17038 89
all 17039
imp 17040 89
imp 17041 89
imp 17035 17042
imp 17043 89
= 117 16577
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
imp 16576 17049
imp 17050 89
imp 17051 89
imp 17044 17052
imp 17053 89
imp 17054 89
imp 17029 17055
imp 17056 89
imp 17057 89
imp 16983 17058
imp 17059 89
imp 17060 89
imp 16976 17061
imp 17062 89
imp 17063 89
all 17064
imp 17065 89
spec 16961 5 2367
spec 17064 1 2367
= 238 1949
imp 17069 89
all 17070
imp 17071 89
= 238 2009
imp 17073 89
all 17074
imp 17075 89
* 51 295
s 17077
= 7 17078
imp 17079 89
all 17080
imp 17081 89
* 1 17078
+ 17083 5
= 293 17084
imp 17085 89
all 17086
imp 17087 89
imp 17088 89
imp 17082 17089
imp 17090 89
imp 17091 11142
imp 17076 17092
imp 16511 11469
imp 16669 17094
all 17095
spec 17096 0 2367
spec 17093 51 17097
spec 373 889 2367
mp 17072 17098 17099
mp 11647 17100 2367
mp 237 2367 17101
= 238 11146
imp 17103 89
all 17104
imp 17105 89
+ 11151 0
= 260 17107
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 17106 17112
imp 17113 89
= 7 11732
imp 17115 89
all 17116
imp 17117 89
+ 11737 5
= 267 17119
imp 17120 89
all 17121
imp 17122 89
imp 17123 89
imp 17118 17124
imp 17125 89
imp 17126 11244
imp 17076 17127
spec 16671 0 2367
spec 17128 0 17129
mp 17072 17130 17099
mp 17114 17131 2367
mp 253 2367 17132
= 17 1477
imp 17134 89
+ 300 1
= 17136 2075
imp 17137 89
all 17138
imp 17139 89
+ 11984 1
= 17141 2011
imp 17142 89
all 17143
imp 17144 89
* 11984 896
s 17146
= 7 17147
imp 17148 89
all 17149
imp 17150 89
* 1 17147
+ 17152 5
= 894 17153
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
imp 17151 17158
imp 17159 89
= 7 12004
imp 17161 89
all 17162
imp 17163 89
+ 12009 5
= 295 17165
imp 17166 89
all 17167
imp 17168 89
imp 17169 89
imp 17164 17170
imp 17171 89
imp 17160 17172
imp 17145 17173
* 1475 1
+ 1815 17175
= 174 2958
imp 17177 89
all 17178
imp 17179 89
* 173 894
s 17181
= 7 17182
imp 17183 89
all 17184
imp 17185 89
* 1 17182
+ 17187 5
= 1477 17188
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
imp 17186 17193
imp 17194 89
imp 17195 863
imp 17180 17196
all 17197
spec 17198 173 2367
spec 17174 17176 17199
= 17141 6
imp 17201 89
all 17202
imp 17203 89
imp 9941 17204
spec 180 173 2367
spec 17205 1477 17206
mp 2548 17207 2367
mp 17140 17200 17208
= 2569 11882
imp 17210 89
all 17211
imp 17212 89
+ 11887 2567
= 293 17214
imp 17215 89
all 17216
imp 17217 89
imp 17218 89
imp 17213 17219
imp 17220 89
imp 17221 89
imp 11677 17222
= 708 1797
imp 17224 89
all 17225
imp 17226 89
* 707 896
s 17228
= 255 17229
imp 17230 89
all 17231
imp 17232 89
* 1 17229
+ 17234 117
= 894 17235
imp 17236 89
all 17237
imp 17238 89
imp 17239 89
imp 17233 17240
imp 17241 89
= 7 11951
imp 17243 89
all 17244
imp 17245 89
+ 11956 5
= 889 17247
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
imp 17246 17252
imp 17253 89
* 117 2066
+ 17255 2726
s 17256
+ 17257 1
= 17258 17147
imp 17259 89
all 17260
imp 17261 89
+ 17152 17256
= 894 17263
imp 17264 89
all 17265
imp 17266 89
imp 17267 89
imp 17262 17268
imp 17269 89
+ 117 2742
s 17271
+ 17272 1
= 17273 11986
imp 17274 89
all 17275
imp 17276 89
+ 11991 17271
= 889 17278
imp 17279 89
all 17280
imp 17281 89
imp 17282 89
imp 17277 17283
imp 17284 89
imp 17285 89
imp 17270 17286
imp 17287 89
imp 17254 17288
imp 17242 17289
imp 17227 17290
= 956 2131
imp 17292 89
all 17293
imp 17294 89
* 709 894
s 17296
= 174 17297
imp 17298 89
all 17299
imp 17300 89
* 1 17297
+ 17302 17
= 1477 17303
imp 17304 89
all 17305
imp 17306 89
imp 17307 89
imp 17301 17308
imp 17309 89
= 7 12029
imp 17311 89
all 17312
imp 17313 89
+ 12034 5
= 896 17315
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
imp 17314 17320
imp 17321 89
* 12058 894
s 17323
= 2900 17324
imp 17325 89
all 17326
imp 17327 89
* 1 17324
+ 17329 2898
= 1477 17330
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
imp 17328 17335
imp 17336 89
= 2916 12060
imp 17338 89
all 17339
imp 17340 89
+ 12065 2914
= 896 17342
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
imp 17341 17347
imp 17348 89
imp 17349 89
imp 17337 17350
imp 17351 89
imp 17322 17352
imp 17310 17353
imp 17295 17354
all 17355
* 254 1477
s 17357
= 174 17358
imp 17359 89
all 17360
imp 17361 89
* 1 17358
+ 17363 17
= 1475 17364
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
imp 17362 17369
imp 17370 89
= 7 12097
imp 17372 89
all 17373
imp 17374 89
+ 12102 5
= 894 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17375 17381
imp 17382 89
* 300 1477
s 17384
= 3041 17385
imp 17386 89
all 17387
imp 17388 89
* 1 17385
+ 17390 3039
= 1475 17391
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
imp 17389 17396
imp 17397 89
= 3057 12124
imp 17399 89
all 17400
imp 17401 89
+ 12129 3055
= 894 17403
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
imp 17402 17408
imp 17409 89
imp 17410 89
imp 17398 17411
imp 17412 89
imp 17383 17413
imp 17371 17414
imp 2070 17415
all 17416
all 17417
spec 17418 17 2367
spec 17356 5 17419
spec 17291 1 17420
mp 2548 17421 2367
all 17198
= 174 6222
imp 17424 89
all 17425
imp 17426 89
* 173 1477
s 17428
= 7 17429
imp 17430 89
all 17431
imp 17432 89
* 1 17429
+ 17434 5
= 1475 17435
imp 17436 89
all 17437
imp 17438 89
imp 17439 89
imp 17433 17440
imp 17441 89
imp 17442 16511
imp 17427 17443
all 17444
all 17445
= 708 2011
imp 17447 89
all 17448
imp 17449 89
= 7 17229
imp 17451 89
all 17452
imp 17453 89
+ 17234 5
= 894 17455
imp 17456 89
all 17457
imp 17458 89
imp 17459 89
imp 17454 17460
imp 17461 89
imp 11979 17462
imp 17450 17463
imp 17446 17464
= 174 6388
imp 17466 89
all 17467
imp 17468 89
* 173 1475
s 17470
= 7 17471
imp 17472 89
all 17473
imp 17474 89
* 1 17471
+ 17476 5
= 1797 17477
imp 17478 89
all 17479
imp 17480 89
imp 17481 89
imp 17475 17482
imp 17483 89
* 173 889
s 17485
= 7 17486
imp 17487 89
all 17488
imp 17489 89
* 1 17486
+ 17491 5
= 896 17492
imp 17493 89
all 17494
imp 17495 89
imp 17496 89
imp 17490 17497
imp 17498 89
imp 17484 17499
imp 17469 17500
all 17501
all 17502
imp 863 17195
imp 17180 17504
imp 17503 17505
all 17506
* 173 1797
s 17508
= 7 17509
imp 17510 89
all 17511
imp 17512 89
* 1 17509
+ 17514 5
= 2131 17515
imp 17516 89
all 17517
imp 17518 89
imp 17519 89
imp 17513 17520
imp 17521 89
* 173 896
s 17523
= 7 17524
imp 17525 89
all 17526
imp 17527 89
* 1 17524
+ 17529 5
= 894 17530
imp 17531 89
all 17532
imp 17533 89
imp 17534 89
imp 17528 17535
imp 17536 89
imp 17522 17537
imp 659 17538
all 17539
all 17540
imp 16511 17442
imp 871 17542
imp 17541 17543
all 17544
all 17545
* 173 2131
s 17547
= 7 17548
imp 17549 89
all 17550
imp 17551 89
* 1 17548
+ 17553 5
= 2066 17554
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 17552 17559
imp 17560 89
= 1477 667
imp 17562 89
all 17563
imp 17564 89
imp 17565 89
imp 665 17566
imp 17567 89
imp 17561 17568
imp 659 17569
all 17570
all 17571
= 896 777
imp 17573 89
all 17574
imp 17575 89
imp 17576 89
imp 775 17577
imp 17578 89
imp 17579 17484
imp 871 17580
imp 17572 17581
all 17582
all 17583
all 17584
* 173 2066
s 17586
= 7 17587
imp 17588 89
all 17589
imp 17590 89
* 1 17587
+ 17592 5
= 1960 17593
imp 17594 89
all 17595
imp 17596 89
imp 17597 89
imp 17591 17598
imp 17599 89
imp 17600 674
imp 659 17601
all 17602
all 17603
imp 878 17522
imp 871 17605
imp 17604 17606
all 17607
all 17608
all 17609
all 17610
= 1967 856
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
imp 854 17616
imp 17617 89
imp 17618 674
imp 659 17619
all 17620
all 17621
= 2066 667
imp 17623 89
all 17624
imp 17625 89
imp 17626 89
imp 665 17627
imp 17628 89
imp 878 17629
imp 871 17630
imp 17622 17631
all 17632
all 17633
all 17634
all 17635
all 17636
spec 887 889 2367
spec 17637 293 17638
spec 17611 260 17639
spec 17585 283 17640
spec 17546 2140 17641
spec 17507 17 17642
spec 17465 5 17643
mp 17423 17644 2367
mp 2648 17645 2367
mp 276 17646 2367
mp 11662 17422 17647
imp 17499 674
imp 17180 17649
all 17650
all 17651
imp 17537 831
imp 17427 17653
all 17654
all 17655
* 707 283
s 17657
= 7 17658
imp 17659 89
all 17660
imp 17661 89
* 1 17658
+ 17663 5
= 260 17664
imp 17665 89
all 17666
imp 17667 89
imp 17668 89
imp 17662 17669
imp 17670 89
imp 17671 17254
imp 17450 17672
imp 17656 17673
imp 17469 17196
all 17675
all 17676
imp 674 17499
imp 17180 17678
imp 17677 17679
all 17680
imp 659 17443
all 17682
all 17683
imp 831 17537
imp 871 17685
imp 17684 17686
all 17687
all 17688
= 896 667
imp 17690 89
all 17691
imp 17692 89
imp 17693 89
imp 665 17694
imp 17695 89
imp 17484 17696
imp 659 17697
all 17698
all 17699
= 293 777
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
imp 775 17705
imp 17706 89
imp 17707 17195
imp 871 17708
imp 17700 17709
all 17710
all 17711
all 17712
imp 17522 674
imp 659 17714
all 17715
all 17716
imp 878 17442
imp 871 17718
imp 17717 17719
all 17720
all 17721
all 17722
all 17723
= 2066 856
imp 17725 89
all 17726
imp 17727 89
imp 17728 89
imp 854 17729
imp 17730 89
imp 17731 674
imp 659 17732
all 17733
all 17734
= 1797 667
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 665 17740
imp 17741 89
imp 878 17742
imp 871 17743
imp 17735 17744
all 17745
all 17746
all 17747
all 17748
all 17749
spec 887 295 2367
spec 17750 267 17751
spec 17724 132 17752
spec 17713 117 17753
spec 17689 2140 17754
spec 17681 17 17755
spec 17674 1 17756
mp 17652 17757 2367
mp 2648 17758 2367
mp 292 17759 2367
mp 12315 17648 17760
mp 11677 2367 2367
intro 17762
intro 17763
mp 17223 17761 17764
intro 17765
dne 17766
mp 11677 17209 17767
mp 2565 2367 17768
= 7 11986
imp 17770 89
all 17771
imp 17772 89
+ 11991 5
= 889 17774
imp 17775 89
all 17776
imp 17777 89
imp 17778 89
imp 17773 17779
imp 17780 89
* 11984 283
s 17782
= 7 17783
imp 17784 89
all 17785
imp 17786 89
* 1 17783
+ 17788 5
= 260 17789
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 17787 17794
imp 17795 89
imp 17781 17796
imp 17145 17797
* 1 1797
+ 5 17799
spec 17651 173 2367
spec 17798 17800 17801
mp 17140 17802 17208
mp 17221 2367 2367
intro 17804
intro 17805
mp 17223 17761 17806
intro 17807
dne 17808
mp 17221 17803 17809
mp 2581 17769 17810
intro 17811
intro 17812
= 118 1475
imp 17814 89
all 17815
imp 17816 89
imp 9629 9941
imp 769 17818
spec 215 17 2367
spec 17819 1477 17820
imp 13410 769
spec 405 17 2367
spec 17822 1477 17823
mp 2648 17824 2367
mp 17817 17821 17825
mp 17135 17826 2367
mp 2548 17813 17827
mp 2584 2367 17828
intro 17829
* 2131 17
+ 17255 17831
s 17832
+ 17833 1
s 6
* 17835 267
s 17836
= 17834 17837
imp 17838 89
all 17839
imp 17840 89
* 1 17837
+ 17842 17832
= 295 17843
imp 17844 89
all 17845
imp 17846 89
imp 17847 89
imp 17841 17848
imp 17849 89
+ 117 2725
s 17851
+ 17852 1
* 17835 283
s 17854
= 17853 17855
imp 17856 89
all 17857
imp 17858 89
* 1 17855
+ 17860 17851
= 260 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17859 17866
imp 17867 89
imp 17868 89
imp 17850 17869
imp 17870 89
subst 1332 17 1477 2367 4467
+ 2742 17831
s 17873
+ 17874 1
* 16796 267
s 17876
= 17875 17877
imp 17878 89
all 17879
imp 17880 89
* 1 17877
+ 17882 17873
= 295 17883
imp 17884 89
all 17885
imp 17886 89
imp 17887 89
imp 17881 17888
imp 17889 89
+ 5 2725
s 17891
+ 17892 1
* 16796 283
s 17894
= 17893 17895
imp 17896 89
all 17897
imp 17898 89
* 1 17895
+ 17900 17891
= 260 17901
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
imp 17899 17906
imp 17907 89
imp 17908 89
imp 17890 17909
imp 17910 89
* 2075 260
s 17912
= 174 17913
imp 17914 89
all 17915
imp 17916 89
* 1 17913
+ 17918 17
= 267 17919
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 17917 17924
imp 17925 89
= 6085 17913
imp 17927 89
all 17928
imp 17929 89
+ 17918 1477
= 267 17931
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 17930 17936
imp 17937 89
* 2011 267
s 17939
= 6221 17940
imp 17941 89
all 17942
imp 17943 89
* 1 17940
+ 17945 1475
= 295 17946
imp 17947 89
all 17948
imp 17949 89
imp 17950 89
imp 17944 17951
imp 17952 89
= 7 17940
imp 17954 89
all 17955
imp 17956 89
+ 17945 5
= 295 17958
imp 17959 89
all 17960
imp 17961 89
imp 17962 89
imp 17957 17963
imp 17964 89
= 1477 1
imp 17965 17966
imp 17953 17967
* 2958 295
s 17969
= 174 17970
imp 17971 89
all 17972
imp 17973 89
* 1 17970
+ 17975 17
= 293 17976
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
imp 17974 17981
imp 17982 89
= 7 17970
imp 17984 89
all 17985
imp 17986 89
+ 17975 5
= 293 17988
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
imp 17987 17993
imp 17994 89
imp 17995 109
imp 17983 17996
all 17997
imp 12122 109
imp 11767 17999
all 18000
all 18001
= 896 610
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
imp 609 18007
imp 18008 89
= 896 285
imp 18010 89
all 18011
imp 18012 89
imp 18013 89
imp 282 18014
imp 18015 89
imp 18016 109
imp 18009 18017
all 18018
all 18019
all 18020
spec 764 260 2367
spec 18021 283 18022
spec 18002 1477 18023
spec 17998 894 18024
spec 17968 5 18025
* 2075 889
s 18027
= 6085 18028
imp 18029 89
all 18030
imp 18031 89
* 1 18028
+ 18033 1477
= 896 18034
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
imp 18032 18039
imp 18040 89
= 6221 2075
imp 18042 89
all 18043
imp 18044 89
= 6387 2011
imp 18046 89
all 18047
imp 18048 89
* 2011 896
s 18050
= 7 18051
imp 18052 89
all 18053
imp 18054 89
* 1 18051
+ 18056 5
= 894 18057
imp 18058 89
all 18059
imp 18060 89
imp 18061 89
imp 18055 18062
imp 18063 89
imp 18064 17965
imp 18049 18065
spec 17198 1477 2367
spec 18066 894 18067
spec 97 2140 2367
mp 18045 18068 18069
mp 18041 18070 2367
mp 17938 18026 18071
* 6 267
s 18073
= 255 18074
imp 18075 89
all 18076
imp 18077 89
* 1 18074
+ 18079 117
= 295 18080
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 18078 18085
imp 18086 89
subst 18087 17 1477 2367 2367
mp 17926 18072 18088
+ 16791 2726
s 18090
+ 18091 1
= 18092 17877
imp 18093 89
all 18094
imp 18095 89
+ 17882 18090
= 295 18097
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 18096 18102
imp 18103 89
+ 1475 2742
s 18105
+ 18106 1
= 18107 17895
imp 18108 89
all 18109
imp 18110 89
+ 17900 18105
= 260 18112
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 18111 18117
imp 18118 89
imp 18119 89
imp 18104 18120
imp 18121 89
* 2075 132
s 18123
= 7 18124
imp 18125 89
all 18126
imp 18127 89
* 1 18124
+ 18129 5
= 283 18130
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
imp 18128 18135
imp 18136 89
= 2010 18124
imp 18138 89
all 18139
imp 18140 89
+ 18129 894
= 283 18142
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
imp 18141 18147
imp 18148 89
* 2011 283
s 18150
= 6085 18151
imp 18152 89
all 18153
imp 18154 89
* 1 18151
+ 18156 1477
= 260 18157
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
imp 18155 18162
imp 18163 89
= 7 18151
imp 18165 89
all 18166
imp 18167 89
+ 18156 5
= 260 18169
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 18168 18174
imp 18175 89
= 894 1
imp 18176 18177
imp 18164 18178
* 2958 260
s 18180
= 174 18181
imp 18182 89
all 18183
imp 18184 89
* 1 18181
+ 18186 17
= 267 18187
imp 18188 89
all 18189
imp 18190 89
imp 18191 89
imp 18185 18192
imp 18193 89
= 7 18181
imp 18195 89
all 18196
imp 18197 89
+ 18186 5
= 267 18199
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 18198 18204
imp 18205 89
imp 18206 109
imp 18194 18207
all 18208
= 7 16985
imp 18210 89
all 18211
imp 18212 89
+ 16990 5
= 295 18214
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
imp 18213 18219
imp 18220 89
imp 18221 109
imp 16998 18222
all 18223
all 18224
= 293 610
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
imp 609 18230
imp 18231 89
= 293 285
imp 18233 89
all 18234
imp 18235 89
imp 18236 89
imp 282 18237
imp 18238 89
imp 18239 109
imp 18232 18240
all 18241
all 18242
all 18243
spec 764 132 2367
spec 18244 117 18245
spec 18225 1477 18246
spec 18209 896 18247
spec 18179 1 18248
* 2075 295
s 18250
= 2010 18251
imp 18252 89
all 18253
imp 18254 89
* 1 18251
+ 18256 894
= 293 18257
imp 18258 89
all 18259
imp 18260 89
imp 18261 89
imp 18255 18262
imp 18263 89
* 2011 293
s 18265
= 7 18266
imp 18267 89
all 18268
imp 18269 89
* 1 18266
+ 18271 5
= 889 18272
imp 18273 89
all 18274
imp 18275 89
imp 18276 89
imp 18270 18277
imp 18278 89
imp 18279 18176
imp 18049 18280
spec 17651 1477 2367
spec 18281 896 18282
mp 18045 18283 18069
mp 18264 18284 2367
mp 18149 18249 18285
s 13505
= 174 18287
imp 18288 89
all 18289
imp 18290 89
* 1 18287
+ 18292 17
= 260 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18291 18298
imp 18299 89
subst 18300 17 1477 2367 2367
mp 18137 18286 18301
* 16724 132
s 18303
= 16743 18304
imp 18305 89
all 18306
imp 18307 89
* 1 18304
+ 18309 16741
= 283 18310
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 18308 18315
imp 18316 89
* 16724 260
s 18318
= 16723 18319
imp 18320 89
all 18321
imp 18322 89
* 1 18319
+ 18324 16721
= 267 18325
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
imp 18323 18330
imp 18331 89
mp 18332 2367 2367
mp 18317 18333 2367
intro 18334
subst 18122 896 1 18302 18335
subst 17911 894 5 18089 18336
subst 17871 1477 17 17872 18337
mp 2584 2367 18338
intro 18339
mp 17135 17830 18340
intro 18341
dne 18342
intro 18343
intro 18344
intro 18345
gen 18346
gen 18347
gen 18348
mp 2652 2367 18349
mp 16400 2367 2367
mp 16416 18351 2367
intro 18352
mp 16419 18350 18353
intro 18354
mp 16422 17133 18355
intro 18356
mp 16425 17102 18357
intro 18358
mp 16428 17068 18359
intro 18360
mp 17066 17067 18361
intro 18362
mp 16963 16964 18363
intro 18364
mp 16910 16911 18365
intro 18366
intro 18367
mp 16672 2367 2367
intro 18369
intro 18370
mp 16674 2367 18371
intro 18372
dne 18373
mp 16672 18368 18374
intro 18375
mp 16416 2367 2367
intro 18377
intro 18378
mp 16674 2367 18379
intro 18380
dne 18381
mp 16416 18376 18382
intro 18383
mp 16675 18384 2367
mp 16854 2367 18385
intro 18386
gen 18387
mp 16677 2367 18388
intro 18389
dne 18390
mp 16782 2367 18391
intro 18392
gen 18393
mp 16680 16710 18394
intro 18395
dne 18396
intro 18397
mp 16459 2367 2367
intro 18399
intro 18400
mp 16461 2367 18401
intro 18402
dne 18403
mp 16459 18398 18404
intro 18405
mp 16452 2367 2367
intro 18407
intro 18408
mp 16461 2367 18409
intro 18410
dne 18411
mp 16452 18406 18412
intro 18413
mp 16462 18414 2367
mp 16665 2367 18415
intro 18416
gen 18417
mp 16464 2367 18418
intro 18419
dne 18420
mp 16608 2367 18421
intro 18422
gen 18423
mp 16467 16551 18424
intro 18425
dne 18426
intro 18427
mp 971 2367 2367
intro 18429
intro 18430
mp 973 2367 18431
intro 18432
dne 18433
mp 971 18428 18434
intro 18435
mp 955 2367 2367
intro 18437
intro 18438
mp 973 2367 18439
intro 18440
dne 18441
mp 955 18436 18442
intro 18443
mp 974 2367 2367
intro 18445
intro 18446
mp 976 2367 18447
intro 18448
dne 18449
mp 974 18444 18450
intro 18451
mp 937 2367 2367
intro 18453
intro 18454
mp 976 2367 18455
intro 18456
dne 18457
mp 937 18452 18458
intro 18459
mp 977 2367 2367
intro 18461
intro 18462
mp 979 2367 18463
intro 18464
dne 18465
mp 977 18460 18466
intro 18467
mp 979 2367 11345
intro 18469
dne 18470
mp 253 18468 18471
intro 18472
mp 980 2367 2367
intro 18474
intro 18475
mp 982 2367 18476
intro 18477
dne 18478
mp 980 18473 18479
intro 18480
mp 982 2367 11361
intro 18482
dne 18483
mp 237 18481 18484
intro 18485
mp 983 18486 2367
mp 16440 2367 18487
intro 18488
gen 18489
mp 985 2367 18490
intro 18491
dne 18492
mp 16383 2367 18493
intro 18494
gen 18495
mp 988 2367 18496
intro 18497
dne 18498
mp 16326 2367 18499
intro 18500
gen 18501
mp 991 2367 18502
intro 18503
dne 18504
mp 16269 2367 18505
intro 18506
gen 18507
mp 994 2367 18508
intro 18509
dne 18510
intro 18511
gen 18512
gen 18513
gen 18514
gen 18515
gen 18516
mp 1074 16229 18517
intro 18518
imp 18221 89
all 18520
imp 863 89
all 18522
imp 18523 89
= 889 470
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
imp 459 18529
imp 18530 89
imp 18531 89
all 18532
imp 18533 89
all 18534
spec 487 260 2367
spec 18535 283 18536
spec 18524 5 18537
* 707 295
s 18539
= 7 18540
imp 18541 89
all 18542
imp 18543 89
* 1 18540
+ 18545 5
= 293 18546
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
imp 18544 18551
imp 18552 89
= 174 535
imp 18554 89
all 18555
imp 18556 89
* 1 535
+ 18558 17
= 260 18559
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
imp 18557 18564
imp 18565 89
= 7 535
imp 18567 89
all 18568
imp 18569 89
+ 18558 5
= 260 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 18570 18576
imp 18577 89
* 707 260
s 18579
= 174 18580
imp 18581 89
all 18582
imp 18583 89
* 1 18580
+ 18585 17
= 267 18586
imp 18587 89
all 18588
imp 18589 89
imp 18590 89
imp 18584 18591
imp 18592 89
= 7 18580
imp 18594 89
all 18595
imp 18596 89
+ 18585 5
= 267 18598
imp 18599 89
all 18600
imp 18601 89
imp 18602 89
imp 18597 18603
imp 18604 89
imp 18605 109
imp 18593 18606
* 709 267
s 18608
= 174 18609
imp 18610 89
all 18611
imp 18612 89
* 1 18609
+ 18614 17
= 295 18615
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 18613 18620
imp 18621 89
= 7 18609
imp 18623 89
all 18624
imp 18625 89
+ 18614 5
= 295 18627
imp 18628 89
all 18629
imp 18630 89
imp 18631 89
imp 18626 18632
imp 18633 89
imp 18634 109
imp 18622 18635
all 18636
spec 12319 17 12340
spec 18637 1 18638
spec 18607 5 18639
= 708 283
imp 18641 89
all 18642
imp 18643 89
imp 18553 18605
imp 18644 18645
imp 16511 831
imp 816 18647
all 18648
spec 18649 17 2367
spec 18646 1 18650
mp 14387 18651 2367
mp 18221 18652 2367
mp 18578 18640 18653
mp 18566 18654 2367
subst 18553 1 5 18655 2367
mp 16998 2367 18656
intro 18657
gen 18658
mp 18521 18538 18659
intro 18660
dne 18661
intro 18662
intro 18663
intro 18664
gen 18665
gen 18666
gen 18667
gen 18668
gen 18669
gen 18670
gen 18671
mp 888 18519 18672
intro 18673
imp 515 421
imp 382 18675
all 18676
= 10054 5
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
imp 18677 18682
imp 18683 89
imp 18684 89
imp 382 18685
imp 18686 89
imp 18687 89
all 18688
+ 260 117
+ 18690 1
= 18691 5
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 424 18696
imp 18697 89
imp 18698 89
imp 382 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
spec 434 118 2367
spec 18704 5 18705
= 708 4390
imp 18707 89
all 18708
imp 18709 89
+ 4395 132
= 17 18711
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 18710 18716
imp 18717 89
= 174 267
imp 18719 89
all 18720
imp 18721 89
imp 18722 16484
all 18723
all 18724
imp 18725 89
imp 18718 18726
imp 18727 89
imp 18728 89
all 18729
imp 18730 89
imp 18731 89
all 18732
imp 18733 89
imp 831 784
imp 816 18735
all 18736
all 18737
imp 18738 89
all 18739
= 8 283
imp 18741 89
all 18742
imp 18743 89
imp 18744 421
imp 382 18745
all 18746
imp 863 784
imp 18722 18748
all 18749
all 18750
imp 18751 89
all 18752
imp 18753 89
imp 3967 18754
imp 18747 18755
imp 382 18756
imp 16511 784
imp 659 18758
all 18759
all 18760
imp 18761 89
all 18762
imp 18763 89
imp 4073 18764
imp 424 18765
imp 382 18766
all 18767
imp 17696 784
imp 659 18769
all 18770
all 18771
imp 18772 89
all 18773
imp 18774 89
imp 7032 18775
imp 424 18776
imp 382 18777
all 18778
all 18779
spec 797 132 2367
spec 18780 117 18781
spec 18768 17 18782
spec 18757 1 18783
mp 382 18784 2367
mp 18677 18785 2367
= 3344 10053
imp 18787 89
all 18788
imp 18789 89
= 3963 18690
imp 18791 89
all 18792
imp 18793 89
imp 18695 3967
imp 18794 18795
= 4069 17
imp 18797 89
all 18798
imp 18799 89
imp 113 4073
imp 18800 18801
all 18802
spec 130 132 2367
spec 18803 10045 18804
spec 18796 1 18805
= 10045 10045
spec 18788 5 2367
refl 10045
law 18809
mp 18807 18808 18810
intro 18811
mp 18790 18806 18812
mp 18681 18813 2367
mp 3348 18786 18814
* 938 5
s 18816
= 956 18817
imp 18818 89
all 18819
imp 18820 89
* 1 18817
+ 18822 283
= 17 18823
imp 18824 89
all 18825
imp 18826 89
imp 18827 89
imp 18821 18828
imp 18829 89
= 174 295
imp 18831 89
all 18832
imp 18833 89
imp 18834 16512
all 18835
all 18836
imp 18837 89
imp 18830 18838
imp 18839 89
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
= 708 4375
imp 18847 89
all 18848
imp 18849 89
+ 4380 132
= 5 18851
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
imp 18850 18856
imp 18857 89
= 132 11462
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 11460 18863
imp 18864 89
= 117 11462
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 11460 18870
imp 18871 89
imp 18865 18872
imp 18722 18873
all 18874
all 18875
imp 18876 89
imp 18858 18877
imp 18878 89
imp 18879 89
all 18880
imp 18744 567
imp 382 18882
all 18883
imp 13430 645
imp 382 18885
all 18886
* 938 132
s 18888
= 174 18889
imp 18890 89
all 18891
imp 18892 89
* 1 18889
+ 18894 17
= 5 18895
imp 18896 89
all 18897
imp 18898 89
imp 18899 89
imp 18893 18900
imp 18901 89
= 283 667
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 665 18907
imp 18908 89
imp 18909 681
imp 18834 18910
all 18911
all 18912
imp 18913 89
imp 18902 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
imp 417 18919
imp 18887 18920
imp 641 18921
imp 417 519
imp 382 18923
all 18924
= 5 18559
imp 18926 89
all 18927
imp 18928 89
imp 18929 89
imp 18557 18930
imp 18931 89
= 260 824
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
imp 822 18937
imp 18938 89
= 117 824
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 822 18944
imp 18945 89
imp 18939 18946
imp 659 18947
all 18948
all 18949
imp 18950 89
imp 18932 18951
imp 18952 89
imp 18953 89
all 18954
imp 18955 89
imp 515 18956
imp 18925 18957
imp 511 18958
all 18959
spec 697 1 2367
spec 696 5 18961
spec 18960 117 18962
spec 18922 17 18963
mp 378 18964 2367
mp 18884 18965 2367
= 18691 17
imp 18967 89
all 18968
imp 18969 89
= 118 18690
imp 18971 89
all 18972
imp 18973 89
+ 267 132
= 133 18975
imp 18976 89
all 18977
imp 18978 89
+ 18975 1
= 18980 5
imp 18981 89
all 18982
imp 18983 89
imp 18984 769
imp 18979 18985
spec 15707 10053 15708
spec 18986 5 18987
= 14487 10053
spec 18972 283 2367
spec 14027 283 14028
mp 18989 18990 18991
intro 18992
mp 18974 18988 18993
mp 18970 18994 2367
mp 122 18966 18995
= 939 958
imp 18997 89
all 18998
imp 18999 89
+ 963 260
= 17 19001
imp 19002 89
all 19003
imp 19004 89
imp 19005 89
imp 19000 19006
imp 19007 89
= 174 293
imp 19009 89
all 19010
imp 19011 89
imp 17499 477
imp 19012 19013
all 19014
all 19015
imp 19016 89
imp 19008 19017
imp 19018 89
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
all 19023
imp 19024 89
spec 19023 1 2367
imp 863 18872
imp 18722 19027
all 19028
all 19029
imp 19030 89
imp 18858 19031
imp 19032 89
spec 18841 17 2367
mp 18858 2367 2367
= 283 11179
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
imp 11178 19040
imp 19041 89
= 132 11179
imp 19043 89
all 19044
imp 19045 89
imp 19046 89
imp 11178 19047
imp 19048 89
imp 19042 19049
imp 4369 19050
= 283 824
imp 19052 89
all 19053
imp 19054 89
imp 19055 89
imp 822 19056
imp 19057 89
imp 18939 19058
imp 19012 19059
all 19060
spec 19061 5 2367
spec 19051 1 19062
mp 18722 19063 2367
imp 12122 19042
imp 4369 19065
imp 17499 18939
imp 19012 19067
all 19068
spec 19069 5 2367
spec 19066 1 19070
mp 18722 19071 2367
mp 863 19072 2367
mp 18865 19064 19073
intro 19074
intro 19075
gen 19076
gen 19077
mp 19030 19035 19078
intro 19079
mp 19033 19034 19080
intro 19081
mp 18843 19026 19082
intro 19083
intro 19084
mp 18876 2367 2367
intro 19086
intro 19087
mp 18878 2367 19088
intro 19089
dne 19090
mp 18876 19085 19091
intro 19092
intro 19035
intro 19094
mp 18878 2367 19095
intro 19096
dne 19097
mp 18858 19093 19098
intro 19099
mp 18879 19100 2367
mp 19025 2367 19101
intro 19102
gen 19103
mp 18881 18996 19104
intro 19105
dne 19106
mp 18846 2367 19107
intro 19108
gen 19109
mp 18740 18815 19110
intro 19111
dne 19112
intro 19113
mp 18681 2367 2367
intro 19115
intro 19116
mp 18683 2367 19117
intro 19118
dne 19119
mp 18681 19114 19120
intro 19121
mp 18677 2367 2367
intro 19123
intro 19124
mp 18683 2367 19125
intro 19126
dne 19127
mp 18677 19122 19128
intro 19129
mp 18684 2367 2367
intro 19131
intro 19132
mp 18686 2367 19133
intro 19134
dne 19135
mp 18684 19130 19136
intro 19137
mp 382 2367 2367
intro 19139
intro 19140
mp 18686 2367 19141
intro 19142
dne 19143
mp 382 19138 19144
intro 19145
mp 18687 19146 2367
mp 18734 2367 19147
intro 19148
gen 19149
mp 18689 18706 19150
intro 19151
dne 19152
gen 19153
gen 19154
gen 19155
gen 19156
mp 848 18674 19157
intro 19158
imp 831 18872
imp 2201 19160
all 19161
all 19162
imp 19163 89
all 19164
imp 19165 89
imp 417 19166
all 19167
spec 19167 5 2367
mp 10034 19169 10067
intro 19170
= 174 707
imp 19172 89
all 19173
imp 19174 89
imp 19175 19160
all 19176
all 19177
imp 19178 89
all 19179
imp 19180 89
imp 574 19181
imp 19167 19182
all 19183
= 2 17
imp 19185 89
all 19186
imp 19187 89
= 174 0
imp 19189 89
all 19190
imp 19191 89
imp 19192 785
all 19193
all 19194
imp 19195 89
all 19196
imp 19197 89
imp 19188 19198
ind 19167
= 0 470
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 459 19205
imp 19206 89
imp 11469 19207
imp 19192 19208
all 19209
all 19210
spec 19196 0 2367
imp 102 1929
imp 259 19213
spec 9944 0 9946
spec 19214 5 19215
mp 19192 19216 2367
spec 102 5 2367
mp 19188 19217 19218
mp 14464 14465 19219
intro 19220
dne 19221
intro 19222
intro 19223
gen 19224
gen 19225
mp 19211 19212 19226
intro 19227
intro 19228
mp 19199 19200 19229
mp 417 2367 2367
= 174 709
imp 19232 89
all 19233
imp 19234 89
imp 863 681
imp 19235 19236
all 19237
all 19238
imp 19239 89
all 19240
imp 19241 89
imp 11186 89
all 19243
imp 831 89
all 19245
imp 19246 89
= 293 470
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
imp 459 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
all 19257
spec 487 283 2367
spec 19258 132 19259
spec 19247 5 19260
= 174 938
imp 19262 89
all 19263
imp 19264 89
imp 16511 18946
imp 19265 19266
all 19267
all 19268
imp 19269 89
all 19270
imp 19271 89
= 174 17658
imp 19273 89
all 19274
imp 19275 89
+ 17663 17
= 5 19277
imp 19278 89
all 19279
imp 19280 89
imp 19281 89
imp 19276 19282
imp 19283 89
imp 19058 18946
imp 816 19285
all 19286
all 19287
imp 19288 89
imp 19284 19289
imp 19290 89
imp 19291 89
all 19292
= 59 260
imp 19294 89
all 19295
imp 19296 89
imp 18744 19297
imp 382 19298
all 19299
* 709 260
s 19301
= 174 19302
imp 19303 89
all 19304
imp 19305 89
* 1 19302
+ 19307 17
= 5 19308
imp 19309 89
all 19310
imp 19311 89
imp 19312 89
imp 19306 19313
imp 19314 89
= 260 856
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
imp 854 19320
imp 19321 89
= 117 856
imp 19323 89
all 19324
imp 19325 89
imp 19326 89
imp 854 19327
imp 19328 89
imp 19322 19329
imp 18722 19330
all 19331
all 19332
imp 19333 89
imp 19315 19334
imp 19335 89
imp 19336 89
all 19337
imp 19338 89
imp 18744 19339
imp 19300 19340
imp 3962 19341
= 59 267
imp 19343 89
all 19344
imp 19345 89
imp 417 19346
imp 382 19347
all 19348
= 5 16991
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 16989 19354
imp 19355 89
= 267 16504
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
imp 16502 19361
imp 19362 89
= 117 16504
imp 19364 89
all 19365
imp 19366 89
imp 19367 89
imp 16502 19368
imp 19369 89
imp 19363 19370
imp 659 19371
all 19372
all 19373
imp 19374 89
imp 19356 19375
imp 19376 89
imp 19377 89
all 19378
imp 19379 89
imp 13430 19380
imp 19349 19381
imp 3569 19382
all 19383
= 295 667
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
imp 665 19389
imp 19390 89
imp 19391 681
imp 659 19392
all 19393
all 19394
imp 19395 89
imp 655 19396
imp 19397 89
imp 19398 89
all 19399
imp 19400 89
imp 417 19401
imp 648 19402
imp 641 19403
all 19404
all 19405
spec 697 5 2367
spec 19406 117 19407
spec 19384 17 19408
spec 19342 1 19409
mp 511 19410 2367
= 8 267
imp 19412 89
all 19413
imp 19414 89
imp 19415 19297
imp 382 19416
spec 19417 1 2367
mp 382 19418 2367
= 133 260
imp 19420 89
all 19421
imp 19422 89
= 25 283
imp 19424 89
all 19425
imp 19426 89
imp 3348 113
imp 19427 19428
spec 129 117 8440
spec 19429 283 19430
mp 515 19431 2367
mp 19423 19432 2367
mp 13430 19419 19433
intro 19434
intro 19435
gen 19436
mp 522 19411 19437
= 4069 132
imp 19439 89
all 19440
imp 19441 89
= 25 295
imp 19443 89
all 19444
imp 19445 89
imp 7032 113
imp 19446 19447
spec 129 260 8440
spec 19448 117 19449
= 8 295
imp 19451 89
all 19452
imp 19453 89
imp 11979 19454
= 8 293
imp 19456 89
all 19457
imp 19458 89
imp 863 19459
all 19460
= 8 889
imp 19462 89
all 19463
imp 19464 89
imp 18531 19465
all 19466
all 19467
spec 702 260 2367
spec 19468 283 19469
spec 19461 17 19470
spec 19455 1 19471
mp 11186 19472 2367
mp 19415 19450 19473
mp 19442 19474 2367
mp 515 19438 19475
= 174 940
imp 19477 89
all 19478
imp 19479 89
imp 17499 19329
imp 19480 19481
all 19482
all 19483
imp 19484 89
all 19485
imp 19486 89
spec 19485 1 2367
imp 5369 89
= 255 267
imp 19490 89
all 19491
imp 19492 89
= 260 12308
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
imp 12307 19498
imp 19499 89
= 132 12308
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 12307 19505
imp 19506 89
imp 19500 19507
imp 19493 19508
= 283 16504
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
imp 16502 19514
imp 19515 89
imp 19363 19516
imp 18834 19517
all 19518
spec 19519 5 2367
spec 19509 1 19520
mp 816 19521 2367
= 7 11649
imp 19523 89
all 19524
imp 19525 89
+ 11654 5
= 896 19527
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
imp 19526 19532
imp 19533 89
imp 19534 19500
imp 19493 19535
imp 17537 19363
imp 18834 19537
all 19538
spec 19539 5 2367
spec 19536 1 19540
mp 816 19541 2367
mp 16511 19542 2367
mp 19058 19522 19543
intro 19544
= 25 260
imp 19546 89
all 19547
imp 19548 89
imp 1321 1929
imp 126 19550
spec 215 5 2367
spec 19551 283 19552
= 255 6
imp 19554 89
all 19555
imp 19556 89
imp 19557 126
spec 405 5 2367
spec 19558 283 19559
mp 19265 19560 2367
mp 19549 19553 19561
mp 19489 19562 2367
mp 816 19545 19563
mp 18946 2367 19564
intro 19565
* 6 295
s 19567
= 174 19568
imp 19569 89
all 19570
imp 19571 89
* 1 19568
+ 19573 17
= 132 19574
imp 19575 89
all 19576
imp 19577 89
imp 19578 89
imp 19572 19579
imp 19580 89
subst 1359 5 283 2367 3236
* 938 293
s 19583
= 7 19584
imp 19585 89
all 19586
imp 19587 89
* 1 19584
+ 19589 5
= 889 19590
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
imp 19588 19595
imp 19596 89
* 940 295
s 19598
= 7 19599
imp 19600 89
all 19601
imp 19602 89
* 1 19599
+ 19604 5
= 132 19605
imp 19606 89
all 19607
imp 19608 89
imp 19609 89
imp 19603 19610
imp 19611 89
= 708 19584
imp 19613 89
all 19614
imp 19615 89
+ 19589 132
= 889 19617
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
imp 19616 19622
imp 19623 89
* 940 889
s 19625
= 956 19626
imp 19627 89
all 19628
imp 19629 89
* 1 19626
+ 19631 283
= 896 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19630 19637
imp 19638 89
= 7 19626
imp 19640 89
all 19641
imp 19642 89
+ 19631 5
= 896 19644
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
imp 19643 19649
imp 19650 89
imp 19651 5366
imp 19639 19652
* 1733 896
s 19654
= 174 19655
imp 19656 89
all 19657
imp 19658 89
* 1 19655
+ 19660 17
= 894 19661
imp 19662 89
all 19663
imp 19664 89
imp 19665 89
imp 19659 19666
imp 19667 89
= 7 19655
imp 19669 89
all 19670
imp 19671 89
+ 19660 5
= 894 19673
imp 19674 89
all 19675
imp 19676 89
imp 19677 89
imp 19672 19678
imp 19679 89
imp 19680 109
imp 19668 19681
all 19682
* 254 894
s 19684
= 174 19685
imp 19686 89
all 19687
imp 19688 89
* 1 19685
+ 19690 17
= 1477 19691
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19689 19696
imp 19697 89
= 7 19685
imp 19699 89
all 19700
imp 19701 89
+ 19690 5
= 1477 19703
imp 19704 89
all 19705
imp 19706 89
imp 19707 89
imp 19702 19708
imp 19709 89
imp 19710 109
imp 19698 19711
all 19712
all 19713
= 1475 610
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
imp 609 19719
imp 19720 89
= 1475 285
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
imp 282 19726
imp 19727 89
imp 19728 109
imp 19721 19729
all 19730
all 19731
all 19732
spec 764 293 2367
spec 19733 295 19734
spec 19714 283 19735
spec 19683 117 19736
spec 19653 1 19737
mp 19624 19738 2367
mp 19597 19739 2367
subst 19612 117 1 19740 2367
intro 19741
* 6 889
s 19743
= 174 19744
imp 19745 89
all 19746
imp 19747 89
* 1 19744
+ 19749 17
= 896 19750
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
imp 19748 19755
imp 19756 89
subst 7399 283 5 19582 8880
subst 19757 5 283 19758 2367
mp 19597 19742 19759
subst 19581 283 5 19582 19760
mp 18946 2367 19761
intro 19762
mp 19489 19566 19763
intro 19764
dne 19765
intro 19766
intro 19767
gen 19768
gen 19769
mp 19269 19488 19770
intro 19771
intro 19772
mp 19288 2367 2367
intro 19774
intro 19775
mp 19290 2367 19776
intro 19777
dne 19778
mp 19288 19773 19779
intro 19780
mp 19284 2367 2367
intro 19782
intro 19783
mp 19290 2367 19784
intro 19785
dne 19786
mp 19284 19781 19787
intro 19788
mp 19291 19789 2367
mp 19487 2367 19790
intro 19791
gen 19792
mp 19293 19476 19793
intro 19794
dne 19795
mp 19272 2367 19796
intro 19797
gen 19798
mp 19244 19261 19799
intro 19800
dne 19801
mp 19242 2367 19802
intro 19803
gen 19804
mp 19165 19231 19805
intro 19806
dne 19807
intro 19808
spec 8439 17 8441
mp 107 19810 8443
mp 574 19811 2367
mp 417 19809 19812
intro 19813
intro 19814
gen 19815
mp 19184 19230 19816
mp 19168 19171 19817
intro 19818
intro 19819
intro 19820
gen 19821
gen 19822
gen 19823
gen 19824
mp 798 19159 19825
intro 19826
+ 618 5
= 19828 283
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 282 19833
imp 19834 89
+ 618 17
= 19836 283
imp 19837 89
all 19838
imp 19839 89
imp 19840 89
imp 609 19841
imp 19842 89
= 255 17658
imp 19844 89
all 19845
imp 19846 89
* 17658 1
+ 19848 117
= 19849 260
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 19847 19854
imp 19855 89
+ 19848 5
= 19857 260
imp 19858 89
all 19859
imp 19860 89
imp 19861 89
imp 17662 19862
imp 19863 89
imp 19864 1320
imp 19856 19865
* 19302 1
+ 19867 17
= 19868 267
imp 19869 89
all 19870
imp 19871 89
imp 19872 89
imp 19306 19873
imp 19874 89
= 7 19302
imp 19876 89
all 19877
imp 19878 89
+ 19867 5
= 19880 267
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
imp 19879 19885
imp 19886 89
imp 19887 109
imp 19875 19888
all 19889
= 733 295
imp 19891 89
all 19892
imp 19893 89
imp 19894 89
imp 732 19895
imp 19896 89
= 441 295
imp 19898 89
all 19899
imp 19900 89
imp 19901 89
imp 439 19902
imp 19903 89
imp 19904 109
imp 19897 19905
all 19906
all 19907
spec 752 132 2367
spec 19908 454 19909
spec 19890 5 19910
spec 19866 1 19911
imp 17671 19864
* 661 1
+ 19914 5
= 19915 267
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
imp 665 19920
imp 19921 89
imp 674 19922
all 19923
= 295 470
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
imp 459 19929
imp 19930 89
= 461 295
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
imp 459 19936
imp 19937 89
imp 19931 19938
all 19939
all 19940
spec 757 132 2367
spec 19941 117 19942
spec 19924 17 19943
spec 19913 5 19944
mp 617 19945 2367
mp 19843 19912 19946
spec 19913 1 19944
mp 292 19948 2367
mp 19835 19947 19949
intro 19950
intro 19951
gen 19952
gen 19953
gen 19954
gen 19955
gen 19956
mp 765 19827 19957
intro 19958
mp 459 2367 2367
intro 19960
intro 19961
mp 476 2367 19962
intro 19963
dne 19964
mp 459 2367 19965
mp 474 2367 2367
intro 19967
intro 19968
mp 476 2367 19969
intro 19970
dne 19971
spec 19838 1 2367
* 278 5
+ 19974 17
= 19975 1
subst 2214 132 470 2367 8892
= 19975 42
= 618 284
spec 66 455 2367
spec 19979 1 19980
refl 461
law 19982
subst 19978 460 469 19981 19983
subst 19976 470 132 19977 19984
mp 462 19973 19985
intro 19986
mp 19840 2367 19987
intro 19988
gen 19989
mp 473 19972 19990
intro 19991
dne 19992
mp 465 19966 19993
intro 19994
intro 19995
gen 19996
gen 19997
gen 19998
gen 19999
mp 758 19959 20000
intro 20001
imp 719 89
all 20003
= 117 17
+ 714 17
= 715 20006
= 13546 14026
= 132 117
imp 20008 20009
spec 13552 17 13553
spec 20010 714 20011
* 709 17
+ 20013 132
= 20014 1
* 709 1
+ 20016 117
+ 20013 117
= 20017 20018
= 255 709
imp 20020 89
all 20021
imp 20022 89
= 708 938
imp 20024 89
all 20025
imp 20026 89
+ 4389 117
= 20028 260
+ 20016 132
= 20030 260
imp 20031 209
imp 20029 20032
imp 20027 20033
= 956 940
imp 20035 89
all 20036
imp 20037 89
+ 18816 132
= 20039 267
* 938 1
+ 20041 283
= 20042 267
imp 20043 209
imp 20040 20044
imp 20038 20045
all 20046
= 939 1733
imp 20048 89
all 20049
imp 20050 89
+ 957 283
= 20052 295
* 940 1
+ 20054 17
= 20055 295
imp 20056 209
imp 20053 20057
imp 20051 20058
all 20059
all 20060
= 708 1519
imp 20062 89
all 20063
imp 20064 89
+ 10092 117
= 20066 293
* 1733 1
+ 20068 17
= 20069 293
imp 20070 209
imp 20067 20071
imp 20065 20072
all 20073
all 20074
all 20075
all 13481
spec 727 283 2367
spec 20077 132 20078
spec 20076 17 20079
spec 20061 117 20080
spec 20047 1 20081
spec 20034 5 20082
mp 20023 20083 2367
mp 719 20084 2367
mp 716 20085 2367
mp 113 14360 20086
= 20014 260
= 20017 260
imp 20089 417
imp 20088 20090
imp 7510 20091
= 939 940
imp 20093 89
all 20094
imp 20095 89
+ 18816 283
= 20097 267
+ 20041 132
= 20099 267
imp 20100 209
imp 20098 20101
imp 20096 20102
all 20103
+ 957 260
= 20105 295
imp 20106 20057
imp 8230 20107
all 20108
all 20109
spec 20076 117 20079
spec 20110 17 20111
spec 20104 5 20112
spec 20092 1 20113
mp 713 20114 2367
mp 716 20115 2367
mp 719 20116 2367
mp 209 20087 20117
subst 1359 5 1 20118 3236
subst 5855 1 5 20119 5863
refl 20006
law 20121
subst 20019 5 1 20120 20122
= 1 20028
refl 718
law 20125
subst 20124 718 283 2367 20126
subst 8613 718 20006 20123 20127
subst 20015 283 20006 20128 2367
mp 20007 20012 20129
mp 20005 2367 20130
intro 20131
gen 20132
mp 20004 2367 20133
intro 20134
dne 20135
mp 37 2367 20136
intro 20137
gen 20138
mp 736 2367 20139
intro 20140
dne 20141
intro 20142
mp 744 2367 2367
intro 20144
intro 20145
mp 746 2367 20146
intro 20147
dne 20148
mp 744 20143 20149
intro 20150
mp 439 2367 2367
intro 20152
intro 20153
mp 746 2367 20154
intro 20155
dne 20156
mp 439 20151 20157
intro 20158
mp 747 20159 2367
intro 20160
mp 737 2367 2367
intro 20162
intro 20163
mp 739 2367 20164
intro 20165
dne 20166
mp 737 20161 20167
intro 20168
intro 13831
intro 20170
mp 739 2367 20171
intro 20172
dne 20173
mp 732 20169 20174
intro 20175
mp 740 20176 2367
intro 20177
intro 20178
gen 20179
gen 20180
gen 20181
gen 20182
mp 753 20002 20183
intro 20184
s 20014
+ 20186 1
= 20187 20014
imp 20188 89
all 20189
imp 20190 89
spec 186 715 2367
+ 20028 1
= 20193 20014
imp 20194 89
all 20195
imp 20196 89
= 20187 20028
imp 20198 89
all 20199
imp 20200 89
* 938 117
+ 20202 283
s 20203
+ 20204 1
* 938 17
+ 20206 132
= 20205 20207
imp 20208 89
all 20209
imp 20210 89
+ 20207 1
= 20212 5
imp 20213 89
all 20214
imp 20215 89
= 20205 5
imp 20217 89
all 20218
imp 20219 89
imp 20216 20220
imp 20211 20221
* 940 132
+ 20223 260
s 20224
+ 20225 1
= 20226 17
imp 20227 89
all 20228
imp 20229 89
= 20226 5
imp 20231 89
all 20232
imp 20233 89
imp 113 20234
imp 20230 20235
all 20236
s 715
spec 130 20238 2367
spec 20237 718 20239
spec 20222 715 20240
+ 20013 709
+ 20242 1
= 20243 20028
imp 20244 89
all 20245
imp 20246 89
= 20187 20242
imp 20248 89
all 20249
imp 20250 89
+ 20202 938
= 20205 20252
imp 20253 89
all 20254
imp 20255 89
+ 20252 1
= 20257 5
imp 20258 89
all 20259
imp 20260 89
imp 20261 20220
imp 20256 20262
+ 714 707
spec 20237 20264 20239
spec 20263 718 20265
+ 20013 707
+ 20267 1
= 20268 20242
imp 20269 89
all 20270
imp 20271 89
= 20187 20267
imp 20273 89
all 20274
imp 20275 89
+ 20202 709
= 20205 20277
imp 20278 89
all 20279
imp 20280 89
+ 20277 1
= 20282 5
imp 20283 89
all 20284
imp 20285 89
imp 20286 20220
imp 20281 20287
+ 714 254
spec 20237 20289 20239
spec 20288 20264 20290
= 20238 20289
= 20186 1
imp 20293 20220
spec 115 20238 2367
spec 20294 20289 20295
= 1 20267
addS 714 117
law 20298
refl 20289
law 20300
subst 20297 20289 20238 20299 20301
mp 20292 20296 20302
mp 20276 20291 20303
+ 20013 1
= 20305 20013
imp 20306 89
all 20307
imp 20308 89
+ 20202 1
= 20310 20202
imp 20311 89
all 20312
imp 20313 89
+ 20202 5
= 20282 20315
imp 20316 89
all 20317
imp 20318 89
imp 7889 20319
imp 20314 20320
+ 20223 1
= 20322 20223
imp 20323 89
all 20324
imp 20325 89
+ 20223 17
+ 20327 1
+ 20223 5
= 20328 20329
imp 20330 89
all 20331
imp 20332 89
imp 113 20333
imp 20326 20334
all 20335
* 1733 283
+ 20337 1
= 20338 117
imp 20339 89
all 20340
imp 20341 89
+ 20337 17
+ 20343 1
= 20344 140
imp 20345 89
all 20346
imp 20347 89
imp 113 20348
imp 20342 20349
all 20350
all 20351
spec 149 714 2367
spec 20352 714 20353
spec 20336 254 20354
spec 20321 707 20355
spec 97 714 2367
mp 20309 20356 20357
mp 713 20358 2367
mp 20272 20304 20359
mp 20251 20266 20360
+ 4389 1
= 20362 20028
imp 20363 89
all 20364
imp 20365 89
= 20243 4389
imp 20367 89
all 20368
imp 20369 89
= 20257 20206
imp 20371 89
all 20372
imp 20373 89
+ 20206 1
= 20375 5
imp 20376 89
all 20377
imp 20378 89
imp 20379 20261
imp 20374 20380
+ 20223 940
+ 20382 1
= 20383 17
imp 20384 89
all 20385
imp 20386 89
= 20383 5
imp 20388 89
all 20389
imp 20390 89
imp 113 20391
imp 20387 20392
all 20393
spec 130 20264 2367
spec 20394 717 20395
spec 20381 718 20396
* 709 173
+ 20398 1
= 20399 4389
imp 20400 89
all 20401
imp 20402 89
= 20243 20398
imp 20404 89
all 20405
imp 20406 89
* 938 254
= 20257 20408
imp 20409 89
all 20410
imp 20411 89
+ 20408 1
= 20413 5
imp 20414 89
all 20415
imp 20416 89
imp 20417 20261
imp 20412 20418
* 707 6
spec 20394 20420 20395
spec 20419 717 20421
= 20264 20420
= 20242 1
imp 20424 20261
spec 115 20264 2367
spec 20425 20420 20426
= 1 20398
mulS 707 5
law 20429
refl 20420
law 20431
subst 20428 20420 20264 20430 20432
mp 20423 20427 20433
mp 20407 20422 20434
= 956 709
imp 20436 89
all 20437
imp 20438 89
= 939 938
imp 20440 89
all 20441
imp 20442 89
= 20413 18816
imp 20444 89
all 20445
imp 20446 89
imp 1929 20447
imp 20443 20448
= 1747 940
imp 20450 89
all 20451
imp 20452 89
* 940 17
+ 20454 1
= 20455 957
imp 20456 89
all 20457
imp 20458 89
imp 113 20459
imp 20453 20460
all 20461
= 1734 117
imp 20463 89
all 20464
imp 20465 89
* 1733 17
+ 20467 1
= 20468 153
imp 20469 89
all 20470
imp 20471 89
imp 113 20472
imp 20466 20473
all 20474
all 20475
spec 162 707 2367
spec 20476 707 20477
spec 20462 6 20478
spec 20449 1 20479
spec 97 707 2367
mp 20439 20480 20481
mp 191 20482 2367
mp 20403 20435 20483
mp 20370 20397 20484
= 718 718
spec 20364 17 2367
mp 20486 20487 20126
intro 20488
mp 20366 20485 20489
mp 20247 20361 20490
mp 20201 20241 20491
= 718 715
= 20028 1
imp 20494 20216
spec 115 718 2367
spec 20495 715 20496
= 1 20014
refl 715
law 20499
subst 20498 715 283 2367 20500
subst 20494 283 715 20501 2367
mp 20493 20497 20502
mp 20197 20492 20503
mp 20191 20192 20504
intro 20505
imp 209 89
spec 705 1 2367
spec 704 5 20508
mp 20507 20509 2367
mp 191 20506 20510
intro 20511
dne 20512
intro 20513
intro 20514
intro 20515
gen 20516
gen 20517
gen 20518
gen 20519
gen 20520
gen 20521
mp 728 20185 20522
intro 20523
imp 5855 89
spec 215 1 2367
spec 214 5 20526
mp 209 20527 15580
spec 4176 1 4177
subst 5855 1 5 2367 5863
mp 109 20529 20530
mp 113 2367 20531
intro 20532
mp 20525 20528 20533
intro 20534
gen 20535
gen 20536
mp 706 20524 20537
intro 20538
+ 5 469
= 20540 132
spec 19425 469 2367
* 5 278
+ 17 20543
= 20544 1
spec 9980 469 9981
subst 20545 470 132 19977 20546
mp 20541 20542 20547
intro 20548
mp 19427 2367 20549
intro 20550
gen 20551
mp 473 19972 20552
intro 20553
dne 20554
intro 20555
gen 20556
gen 20557
gen 20558
gen 20559
mp 703 20539 20560
intro 20561
* 18287 1
* 17658 17
s 20564
= 20563 20565
imp 20566 89
all 20567
imp 20568 89
imp 1272 20569
all 20570
imp 20571 89
all 20572
imp 209 519
imp 382 20574
all 20575
* 6 260
s 20577
* 20578 1
* 262 17
s 20580
= 20579 20581
imp 20582 89
all 20583
imp 20584 89
imp 574 20585
all 20586
imp 20587 89
all 20588
imp 20589 89
imp 20576 20590
imp 511 20591
spec 591 17 2367
spec 20592 5 20593
mp 641 20594 2367
mp 648 20595 2367
+ 17663 117
= 5 20597
imp 20598 89
all 20599
imp 20600 89
imp 20601 89
imp 19847 20602
imp 20603 89
imp 831 18946
imp 816 20605
all 20606
all 20607
imp 20608 89
imp 20604 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
s 19974
* 277 283
+ 20616 17
* 20615 20617
+ 283 20618
= 20619 610
imp 20620 89
all 20621
imp 20622 89
imp 20623 89
imp 609 20624
imp 20625 89
* 19302 117
s 20627
* 19301 267
+ 20629 132
* 20628 20630
+ 267 20631
= 20632 667
imp 20633 89
all 20634
imp 20635 89
imp 20636 89
imp 665 20637
imp 20638 89
imp 674 20639
imp 659 20640
all 20641
all 20642
imp 20643 89
imp 20626 20644
imp 20645 89
s 460
* 454 132
+ 20648 5
* 20647 20649
+ 132 20650
spec 20612 20651 2367
= 25 277
imp 20653 89
all 20654
imp 20655 89
imp 126 19557
spec 180 5 2367
spec 20657 454 20658
= 133 277
imp 20660 89
all 20661
imp 20662 89
= 25 132
imp 20664 89
all 20665
imp 20666 89
imp 3348 126
imp 13426 20668
spec 8267 117 8268
spec 20669 454 20670
mp 20667 20671 2367
+ 11116 1
= 20673 277
imp 20674 89
all 20675
imp 20676 89
= 133 11116
imp 20678 89
all 20679
imp 20680 89
= 3344 11145
imp 20682 89
all 20683
imp 20684 89
+ 11145 1
= 20686 5
imp 20687 89
all 20688
imp 20689 89
imp 20690 3348
imp 20685 20691
= 3963 17
imp 20693 89
all 20694
imp 20695 89
imp 113 3967
imp 20696 20697
all 20698
spec 130 117 2367
spec 20699 223 20700
spec 20692 454 20701
= 117 223
spec 15455 223 15456
= 1 11116
spec 56 117 2367
refl 223
law 20707
subst 20705 223 117 20706 20708
mp 20703 20704 20709
mp 20681 20702 20710
= 20686 714
imp 20712 89
all 20713
imp 20714 89
imp 3348 20715
imp 12849 20716
= 238 709
imp 20718 89
all 20719
imp 20720 89
+ 11218 1
= 20722 4389
imp 20723 89
all 20724
imp 20725 89
imp 113 20726
imp 20721 20727
all 20728
= 20722 153
imp 20730 89
all 20731
imp 20732 89
imp 113 20733
imp 641 20734
all 20735
all 20736
spec 162 51 2367
spec 20737 173 20738
spec 20729 117 20739
spec 20717 117 20740
spec 373 17 2367
mp 12845 20741 20742
mp 3339 20743 3386
mp 20677 20711 20744
mp 20663 20672 20745
mp 20656 20659 20746
mp 609 2367 20747
* 1 20649
+ 20749 132
* 20750 455
+ 20751 5
= 20651 20752
spec 20621 20750 2367
s 618
* 20755 20617
+ 283 20756
* 1 20617
+ 20758 283
* 20759 278
+ 20760 17
= 20757 20761
s 19848
* 17657 260
+ 20764 5
* 20763 20765
+ 260 20766
* 1 20765
+ 20768 260
* 20769 17658
+ 20770 5
= 20767 20771
all 20772
s 19867
* 19301 17
+ 20775 5
* 20774 20776
+ 17 20777
* 1 20776
+ 20779 17
* 20780 19302
+ 20781 5
= 20778 20782
all 20783
all 20784
spec 604 454 2367
spec 20785 132 20786
spec 20773 5 20787
spec 20762 1 20788
mp 20753 20754 20789
intro 20790
mp 20623 20748 20791
intro 20792
mp 20626 2367 20793
= 19914 20631
imp 20795 89
all 20796
imp 20797 89
* 16985 1
= 20799 5
imp 20800 89
all 20801
imp 20802 89
+ 295 5
= 20804 16991
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
imp 16989 20809
imp 20810 89
imp 20803 20811
imp 16998 20812
+ 20764 117
* 20565 20814
= 174 18540
imp 20816 89
all 20817
imp 20818 89
+ 18545 17
= 293 20820
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
imp 20819 20825
imp 20826 89
* 18540 1
= 20828 5
imp 20829 89
all 20830
imp 20831 89
+ 293 5
= 20833 20820
imp 20834 89
all 20835
imp 20836 89
imp 20837 89
imp 20819 20838
imp 20839 89
imp 20832 20840
imp 20827 20841
all 20842
* 11754 1
= 20844 5
imp 20845 89
all 20846
imp 20847 89
+ 889 5
= 20849 11760
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 11758 20854
imp 20855 89
imp 20848 20856
imp 11767 20857
all 20858
all 20859
+ 896 5
= 20861 610
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 609 20866
imp 20867 89
imp 622 20868
imp 18009 20869
all 20870
all 20871
all 20872
spec 636 260 2367
spec 20873 283 20874
spec 20860 5 20875
spec 20843 1 20876
spec 20813 20815 20877
mp 674 20878 2367
= 19914 20628
imp 20880 89
all 20881
imp 20882 89
* 938 267
s 20884
* 20885 132
s 20886
= 20799 20887
imp 20888 89
all 20889
imp 20890 89
* 20887 5
= 20799 20892
imp 20893 89
all 20894
imp 20895 89
imp 20891 20896
= 20828 17
imp 20898 89
all 20899
imp 20900 89
= 20828 69
imp 20902 89
all 20903
imp 20904 89
imp 20901 20905
all 20906
spec 402 18287 2367
spec 20907 20565 20908
spec 20897 20814 20909
* 18074 1
= 20911 20887
imp 20912 89
all 20913
imp 20914 89
imp 12988 20915
spec 20916 5 2367
mp 659 20917 2367
mp 20883 20910 20918
mp 20798 20879 20919
intro 20920
intro 20921
gen 20922
gen 20923
mp 20643 20794 20924
intro 20925
mp 20646 20652 20926
intro 20927
mp 20614 2367 20928
intro 20929
gen 20930
mp 20573 20596 20931
intro 20932
dne 20933
intro 20934
intro 20935
intro 20936
gen 20937
gen 20938
gen 20939
gen 20940
mp 698 20562 20941
intro 20942
mp 609 2367 2367
intro 20944
intro 20945
mp 616 2367 20946
intro 20947
dne 20948
mp 609 2367 20949
mp 614 2367 2367
intro 20951
intro 20952
mp 616 2367 20953
intro 20954
dne 20955
= 14586 20597
imp 20957 89
all 20958
imp 20959 89
= 19848 17
imp 20961 89
all 20962
+ 267 117
+ 19307 132
= 20964 20965
imp 20966 89
all 20967
imp 20968 89
* 8 17658
+ 20970 117
= 14586 20971
spec 20967 8 2367
* 18 19302
+ 20974 132
= 14026 20975
* 5 17658
+ 20977 117
refl 260
law 20979
subst 7431 260 20978 2367 20980
* 17 19302
+ 20982 132
+ 20983 1
= 20984 20975
* 19302 5
= 1 20986
refl 19848
law 20988
subst 20987 19848 17 2367 20989
subst 1332 17 19848 20990 4467
+ 20983 20986
= 20992 1
* 132 283
* 1 20994
* 5 20994
+ 1717 117
+ 20996 20997
+ 5 20998
+ 13610 20999
+ 20995 21000
+ 1 21001
= 1 20975
= 20975 1
+ 20996 1717
+ 5 21005
+ 13610 21006
+ 20995 21007
+ 1 21008
+ 21009 117
* 283 260
* 5 21011
* 17 21011
+ 21013 2316
+ 17 21014
+ 1574 21015
+ 21012 21016
+ 5 21017
+ 21018 132
= 21019 1
+ 21008 117
+ 1 21021
+ 21017 132
+ 5 21023
= 21024 8
= 21023 1
+ 21007 117
+ 20995 21027
+ 21016 132
+ 21012 21029
+ 21012 1
= 21030 21031
= 21029 1
+ 21006 117
+ 13610 21034
+ 21015 132
+ 1574 21036
= 21037 14980
= 21036 1
+ 21005 117
+ 5 21040
+ 21014 132
+ 17 21042
= 21043 25
+ 21014 1
+ 21013 10679
= 21045 21046
* 260 267
* 117 21048
+ 21049 5
+ 21050 1
+ 21049 8
= 21051 21052
all 21053
spec 23 20996 2367
spec 21054 1717 21055
spec 21047 117 21056
refl 21041
law 21058
subst 21044 21040 20998 21057 21059
+ 21015 1
+ 17 21045
= 21061 21062
+ 117 8
= 164 21064
all 21065
spec 23 5 2367
spec 21066 21005 21067
spec 21063 117 21068
subst 21039 21041 20999 21060 21069
refl 21035
law 21071
subst 21038 21034 20999 21070 21072
+ 21016 1
+ 1574 21061
= 21074 21075
+ 4943 5
+ 21077 1
+ 4943 8
= 21078 21079
all 21080
spec 23 13610 2367
spec 21081 21006 21082
spec 21076 117 21083
subst 21033 21035 21000 21073 21084
refl 21028
law 21086
subst 21032 21027 21000 21085 21087
+ 21017 1
+ 21012 21074
= 21089 21090
* 17 21048
+ 21092 5
+ 21093 1
+ 21092 8
= 21094 21095
all 21096
spec 23 20995 2367
spec 21097 21007 21098
spec 21091 117 21099
subst 21026 21028 21001 21088 21100
refl 21022
law 21102
subst 21025 21021 21001 21101 21103
+ 21018 1
+ 5 21089
= 21105 21106
spec 23 1 2367
spec 22 21008 21108
spec 21107 117 21109
subst 21020 21022 21002 21104 21110
= 20975 13546
= 20974 1
+ 20994 283
+ 51 21114
* 13 21115
+ 21011 260
+ 51 21117
* 14441 21118
= 21119 1
+ 20995 13610
+ 1 21121
+ 21122 21006
+ 21012 1574
+ 5 21124
+ 21125 21015
= 21126 1
+ 21121 21006
+ 1 21128
+ 21124 21015
+ 5 21130
= 21131 8
+ 21124 1
+ 21012 14980
= 21133 21134
spec 21097 13610 21098
spec 21135 21006 21136
refl 21129
law 21138
subst 21132 21128 21008 21137 21139
+ 21125 1
+ 5 21133
= 21141 21142
spec 22 21121 21108
spec 21143 21006 21144
subst 21127 21129 21009 21140 21145
* 1 21115
* 5 21115
+ 21147 21148
* 5 21118
* 17 21118
+ 21150 21151
= 21152 1
+ 21122 21148
+ 21125 21151
= 21155 21141
= 21151 1
* 5 21114
+ 10282 21158
* 17 21117
+ 10284 21160
= 21161 1
+ 5 21158
+ 17 21160
= 21164 25
+ 21011 1
* 17 21166
+ 21013 70
= 21167 21168
spec 10306 20994 10307
spec 21169 283 21170
refl 21163
law 21172
subst 21165 21158 21005 21171 21173
+ 1 21160
= 21161 21175
refl 21159
law 21177
subst 21176 10282 5 10290 21178
subst 21162 21163 21006 21174 21179
spec 10302 21114 10308
subst 21157 21159 21006 21180 21181
refl 21154
law 21183
subst 21156 21148 21006 21182 21184
+ 1 21151
= 21152 21186
= 21150 1
* 1 21114
+ 52 21189
* 5 21117
+ 10282 21191
= 21192 1
+ 1 21189
+ 5 21191
= 21195 8
* 5 21166
+ 21012 59
= 21197 21198
spec 74 1 2367
spec 73 20994 21200
spec 21199 283 21201
refl 21194
law 21203
subst 21196 21189 21121 21202 21204
+ 1 21191
= 21192 21206
refl 21190
law 21208
subst 21207 52 1 10664 21209
subst 21193 21194 21122 21205 21210
* 5 238
+ 10282 59
= 21212 21213
spec 73 51 21200
spec 21214 21114 21215
subst 21188 21190 21122 21211 21216
refl 21149
law 21218
subst 21187 21147 21122 21217 21219
subst 21153 21154 21123 21185 21220
* 14441 1
+ 59 70
= 21222 21223
spec 80 1 2367
spec 79 5 21225
spec 21224 21115 21226
subst 21120 21149 21123 21221 21227
subst 21120 21123 21009 21146 21228
* 13 17658
* 14441 19302
= 21231 21222
= 19302 1
+ 21114 51
+ 21117 51
= 21235 1
+ 51 283
+ 20994 21237
+ 21011 238
+ 51 21166
= 21239 21240
+ 21048 8
+ 21048 1
+ 5 21243
= 21242 21244
all 21245
spec 34 20994 2367
spec 21246 51 21247
spec 21241 283 21248
+ 20994 2343
+ 21011 3585
= 21251 21166
spec 14097 51 14098
refl 21250
law 21254
subst 21252 2343 21237 21253 21255
+ 21117 1
+ 21011 3963
= 21257 21258
+ 21048 5
+ 21260 1
= 21261 21242
all 21262
spec 23 20994 2367
spec 21263 283 21264
spec 21259 51 21265
subst 21236 21250 21238 21256 21266
subst 21236 21238 21115 21249 21267
s 21114
= 1 21235
+ 21114 0
s 21271
+ 21117 0
s 21273
= 21274 198
add0 21114
law 21276
refl 21272
law 21278
subst 21275 21271 21114 21277 21279
addS 21114 0
law 21281
subst 21236 21272 21269 21280 21282
refl 21234
law 21284
subst 21270 21234 21269 21283 21285
= 19302 198
= 19301 1
+ 51 132
* 21289 283
* 21237 260
= 21291 1
+ 283 20994
spec 14097 20994 14098
+ 11145 20994
+ 4472 21011
+ 1 21011
= 21296 21297
spec 56 283 2367
refl 21295
law 21300
subst 21298 11145 283 21299 21301
* 21237 1
+ 55 1132
= 21303 21304
spec 3884 132 3885
spec 21305 283 21306
subst 21292 21295 21293 21302 21307
subst 21292 21293 21114 21294 21308
= 19301 1577
= 709 1
spec 13973 51 13974
= 1 2343
= 2343 1
s 14844
+ 283 0
s 21316
= 21317 198
add0 132
law 21319
refl 21315
law 21321
subst 21318 14844 132 21320 21322
addS 132 0
law 21324
subst 21314 21315 707 21323 21325
refl 10015
law 21327
subst 21313 10015 707 21326 21328
subst 21311 10015 21289 21312 21329
refl 17657
law 21331
subst 21310 707 21289 21330 21332
subst 21288 21290 21114 21309 21333
refl 17658
law 21335
subst 21287 17657 21114 21334 21336
subst 21233 21269 21234 21286 21337
subst 21233 21234 21115 21268 21338
refl 21230
law 21340
subst 21232 17658 21115 21339 21341
= 20974 19307
refl 20970
law 21344
subst 21343 8 13 15333 21345
subst 21113 21230 21116 21342 21346
subst 21113 21116 21009 21229 21347
refl 20971
law 21349
subst 21112 20970 21009 21348 21350
subst 21004 21010 21002 21111 21351
subst 21003 20971 21002 21352 21350
+ 20999 21122
+ 2316 132
+ 21013 21355
+ 17 21356
+ 21357 21125
= 21358 1
+ 13610 20998
+ 20995 21360
+ 1 21361
+ 5 21362
+ 1574 21356
+ 21012 21364
+ 5 21365
+ 17 21366
= 21367 1
+ 5 21361
+ 1 21369
+ 17 21365
+ 5 21371
= 21372 8
= 21371 1
+ 5 21360
+ 20995 21375
+ 17 21364
+ 21012 21377
= 21378 21031
+ 17 14980
+ 1574 25
= 21380 21381
+ 5 118
= 21064 21383
all 21384
spec 34 5 2367
spec 21385 13610 21386
spec 21382 20998 21387
refl 21376
law 21389
subst 21379 21375 21000 21388 21390
+ 17 21031
+ 21012 25
= 21392 21393
spec 21385 20995 21386
spec 21394 21360 21395
subst 21374 21376 21001 21391 21396
refl 21370
law 21398
subst 21373 21369 21001 21397 21399
spec 21385 1 21386
spec 32 21361 21401
subst 21368 21370 21002 21400 21402
+ 20998 21122
+ 5 21404
+ 21356 21125
+ 17 21406
= 21407 25
= 21406 1
+ 13610 20997
+ 20995 21410
+ 1 21411
+ 20996 21412
+ 1574 21355
+ 21012 21414
+ 5 21415
+ 21013 21416
= 21417 1
+ 20996 21411
+ 1 21419
+ 21013 21415
+ 5 21421
= 21422 8
= 21421 1
+ 20996 21410
+ 20995 21425
+ 21013 21414
+ 21012 21427
= 21428 21031
+ 21013 14980
+ 21013 1
+ 1574 21431
= 21430 21432
+ 21049 1
+ 5 21434
= 21052 21435
all 21436
spec 34 20996 2367
spec 21437 13610 21438
spec 21433 20997 21439
refl 21426
law 21441
subst 21429 21425 21360 21440 21442
+ 21013 21031
+ 21012 21431
= 21444 21445
spec 21437 20995 21438
spec 21446 21410 21447
subst 21424 21426 21361 21443 21448
refl 21420
law 21450
subst 21423 21419 21361 21449 21451
+ 21013 8
+ 5 21431
= 21453 21454
spec 21437 1 21438
spec 21455 21411 21456
subst 21418 21420 21362 21452 21457
+ 20997 21122
+ 20996 21459
+ 21355 21125
+ 21013 21461
= 21462 21431
= 21461 1
+ 20995 14978
+ 1 21465
+ 1717 21466
+ 1574 132
+ 21012 21468
+ 5 21469
+ 2316 21470
= 21471 1
+ 1717 21465
+ 1 21473
+ 2316 21469
+ 5 21475
= 21476 8
= 21475 1
+ 1717 14978
+ 20995 21479
+ 2316 21468
+ 21012 21481
= 21482 21031
+ 2316 14980
+ 1574 10679
= 21484 21485
+ 2537 8
+ 2537 1
+ 5 21488
= 21487 21489
all 21490
spec 34 1717 2367
spec 21491 13610 21492
spec 21486 117 21493
refl 21480
law 21495
subst 21483 21479 21410 21494 21496
+ 2316 21031
+ 21012 10679
= 21498 21499
spec 21491 20995 21492
spec 21500 14978 21501
subst 21478 21480 21411 21497 21502
refl 21474
law 21504
subst 21477 21473 21411 21503 21505
+ 2316 8
+ 5 10679
= 21507 21508
spec 21491 1 21492
spec 21509 21465 21510
subst 21472 21474 21412 21506 21511
+ 117 21122
+ 1717 21513
+ 132 21125
+ 2316 21515
= 21516 10679
= 21515 1
+ 117 21121
+ 1 21519
+ 132 21124
+ 5 21521
= 21522 8
= 21521 1
+ 20995 14991
+ 21012 14993
= 21526 21031
refl 21525
law 21528
subst 21527 14991 14978 14996 21529
+ 132 21031
+ 21012 133
= 21531 21532
+ 283 8
+ 5 3344
= 21534 21535
all 21536
spec 34 117 2367
spec 21537 20995 21538
spec 21533 13610 21539
subst 21524 21525 21465 21530 21540
refl 21520
law 21542
subst 21523 21519 21465 21541 21543
spec 21537 1 21538
spec 14986 21121 21545
subst 21518 21520 21466 21544 21546
refl 21514
law 21548
subst 21517 21513 21466 21547 21549
+ 21355 1
+ 2316 133
= 21551 21552
+ 2537 5
+ 21554 1
= 21555 21487
all 21556
spec 23 1717 2367
spec 21557 117 21558
spec 21553 21122 21559
subst 21464 21514 21467 21550 21560
subst 21464 21467 21412 21512 21561
refl 21460
law 21563
subst 21463 21459 21412 21562 21564
+ 21356 1
+ 21013 21551
= 21566 21567
spec 21054 20997 21055
spec 21568 21122 21569
subst 21409 21460 21413 21565 21570
subst 21409 21413 21362 21458 21571
refl 21405
law 21573
subst 21408 21404 21362 21572 21574
+ 21357 1
+ 17 21566
= 21576 21577
spec 21066 20998 21067
spec 21578 21122 21579
subst 21359 21405 21363 21575 21580
subst 21359 21363 21002 21403 21581
+ 20999 19848
+ 21357 20986
= 21584 21576
= 20986 1
* 21115 1
* 21118 5
= 21588 1
* 21114 1
+ 55 21590
* 21117 5
+ 239 21592
= 21593 1
+ 1 21590
+ 5 21592
= 21596 8
= 21592 1
* 20994 1
+ 21599 1132
* 21011 5
+ 21601 4944
= 21602 1
+ 20995 1132
+ 21012 4944
= 21605 21031
refl 21604
law 21607
subst 21606 1132 13610 15013 21608
= 21602 15600
= 21601 1
* 132 13610
* 283 1574
= 21613 1
* 10543 283
* 1717 1
* 5 1132
= 21616 21617
spec 86 1 2367
spec 85 132 21619
spec 21618 283 21620
* 1157 283
* 1129 260
= 21623 1577
= 1132 13610
spec 66 132 2367
spec 21625 1 21626
refl 21622
law 21628
subst 21624 1157 10543 21627 21629
= 1 21623
* 1129 1
* 283 59
= 21632 21633
* 4944 1
* 260 59
= 21635 21636
all 21637
spec 86 132 2367
spec 21638 1 21639
spec 21634 283 21640
subst 21631 21622 21612 21641 21629
subst 21614 21622 21615 21630 21642
subst 21614 21615 20995 21621 21643
* 132 1132
* 283 4944
= 21646 1132
refl 21645
law 21648
subst 21647 1132 13610 15013 21649
* 21011 1
* 283 4457
= 21651 21652
spec 21638 283 21639
spec 21653 1 21654
subst 21611 21645 21612 21650 21655
subst 21611 21612 20995 21644 21656
refl 21600
law 21658
subst 21610 21599 20995 21657 21659
subst 21603 21604 21121 21609 21660
* 21117 1
+ 21651 4457
= 21662 21663
* 21260 1
* 21048 1
+ 21666 59
= 21665 21667
all 21668
spec 80 20994 2367
spec 21669 283 21670
spec 21664 1 21671
subst 21598 21600 21121 21661 21672
refl 21595
law 21674
subst 21597 21590 21121 21673 21675
+ 1 21592
= 21593 21677
spec 56 1 2367
refl 21591
law 21680
subst 21678 55 1 21679 21681
subst 21594 21595 21122 21676 21682
* 21118 1
+ 55 21662
= 21684 21685
spec 3884 21114 3885
spec 21686 1 21687
subst 21589 21591 21122 21683 21688
= 20986 64
subst 21690 17658 21115 21339 20989
subst 21586 21587 21122 21689 21691
refl 21583
law 21693
subst 21585 19848 21122 21692 21694
+ 1 20986
= 20992 21696
= 20983 1
= 20983 13546
= 20982 1
= 20982 70
refl 20977
law 21702
subst 21701 17658 21115 21339 21703
subst 21700 21148 21006 21182 21704
refl 20978
law 21706
subst 21699 20977 21006 21705 21707
subst 21698 21034 20999 21070 21708
+ 20978 19848
refl 21710
law 21711
subst 21697 20978 20999 21709 21712
subst 20993 21583 21354 21695 21713
subst 20993 21354 21002 21582 21714
subst 20993 21002 20971 21353 21715
subst 20985 19848 17 20991 21716
subst 20976 20978 260 20981 21717
mp 20972 20973 21718
intro 21719
mp 20969 2367 21720
intro 21721
gen 21722
mp 20963 2367 21723
intro 21724
dne 21725
mp 20960 2367 21726
intro 21727
gen 21728
mp 613 20956 21729
intro 21730
dne 21731
mp 627 20950 21732
intro 21733
intro 21734
intro 21735
gen 21736
gen 21737
gen 21738
gen 21739
gen 21740
mp 637 20943 21741
intro 21742
* 799 1305
+ 117 21744
= 21745 1
* 5 117
* 1 21747
* 17 117
* 1 21749
* 117 117
* 17 21751
* 1 21752
+ 17 21749
+ 5 21754
+ 21753 21755
+ 21750 21756
+ 21748 21757
+ 64 21758
* 5 1305
+ 21760 117
* 21761 707
+ 21762 17
= 1 21763
= 21763 1
+ 21753 21754
+ 21750 21766
+ 21748 21767
+ 64 21768
+ 21769 5
* 5 17
* 17 132
* 5 21772
* 117 132
* 5 21774
* 132 132
* 117 21776
* 5 21777
+ 117 21774
+ 21778 21779
+ 21775 21780
+ 21773 21781
+ 21771 21782
+ 21783 17
= 21784 1
+ 21768 5
+ 64 21786
+ 21782 17
+ 21771 21788
+ 21771 1
= 21789 21790
= 21788 1
+ 21767 5
+ 21748 21793
+ 21781 17
+ 21773 21795
+ 21773 1
= 21796 21797
= 21795 1
+ 21766 5
+ 21750 21800
+ 21780 17
+ 21775 21802
+ 21775 1
= 21803 21804
= 21802 1
+ 21754 5
+ 21753 21807
+ 21779 17
+ 21778 21809
+ 21778 1
= 21810 21811
= 21809 1
+ 5 21749
+ 17 21814
+ 117 25
+ 17 118
= 21816 21817
spec 14987 5 14988
spec 21818 21749 21819
+ 21749 5
+ 17 21821
+ 21774 17
+ 117 21823
= 21824 118
+ 21774 1
+ 1 21774
= 21826 21827
spec 15 21749 2367
spec 21828 5 21829
refl 21822
law 21831
subst 21825 21821 21814 21830 21832
+ 21779 1
+ 117 21826
= 21834 21835
spec 15004 21749 15005
spec 21836 5 21837
subst 21813 21822 21815 21833 21838
subst 21813 21815 21755 21820 21839
refl 21808
law 21841
subst 21812 21807 21755 21840 21842
+ 21780 1
+ 21778 21834
= 21844 21845
* 283 283
* 132 21847
* 17 21848
+ 21849 5
+ 21850 1
+ 21849 8
= 21851 21852
all 21853
spec 23 21753 2367
spec 21854 21754 21855
spec 21846 5 21856
subst 21806 21808 21756 21843 21857
refl 21801
law 21859
subst 21805 21800 21756 21858 21860
+ 21781 1
+ 21775 21844
= 21862 21863
* 17 20994
+ 21865 5
+ 21866 1
+ 21865 8
= 21867 21868
all 21869
spec 23 21750 2367
spec 21870 21766 21871
spec 21864 5 21872
subst 21799 21801 21757 21861 21873
refl 21794
law 21875
subst 21798 21793 21757 21874 21876
+ 21782 1
+ 21773 21862
= 21878 21879
* 117 283
* 17 21881
+ 21882 5
+ 21883 1
+ 21882 8
= 21884 21885
all 21886
spec 23 21748 2367
spec 21887 21767 21888
spec 21880 5 21889
subst 21792 21794 21758 21877 21890
refl 21787
law 21892
subst 21791 21786 21758 21891 21893
+ 21783 1
+ 21771 21878
= 21895 21896
+ 21821 1
+ 21749 8
= 21898 21899
all 21900
spec 23 64 2367
spec 21901 21768 21902
spec 21897 5 21903
subst 21785 21787 21759 21894 21904
= 21763 42
= 21762 1
+ 21750 17
+ 64 21908
* 21909 10598
+ 21775 117
+ 21771 21911
* 21912 21289
= 21913 1
+ 64 21748
+ 21915 21767
+ 21771 21773
+ 21917 1
+ 21771 21797
= 21918 21919
spec 21901 21748 21902
spec 21920 21767 21921
* 64 10598
* 21908 10598
+ 21923 21924
* 21771 21289
* 21911 21289
+ 21926 21927
= 21928 1
+ 21915 21924
+ 21917 21927
= 21931 21918
= 21927 1
+ 21750 21753
+ 21934 21754
+ 21775 21778
+ 21936 1
+ 21775 21811
= 21937 21938
spec 21870 21753 21871
spec 21939 21754 21940
* 21750 10598
* 17 10598
+ 21942 21943
* 21775 21289
* 117 21289
+ 21945 21946
= 21947 1
+ 21934 21943
+ 21936 21946
= 21950 21937
= 21946 1
+ 10284 21749
+ 10686 21774
= 21954 21827
spec 53 17 2367
refl 21953
law 21957
subst 21955 10284 17 21956 21958
* 117 238
+ 10686 391
= 21960 21961
* 132 8
+ 1155 1157
= 21963 21964
all 21965
spec 74 17 2367
spec 21966 51 21967
spec 21962 117 21968
subst 21952 21953 21754 21959 21969
refl 21949
law 21971
subst 21951 21943 21754 21970 21972
+ 1 21946
= 21947 21974
= 21945 1
* 21750 51
* 21750 117
+ 21977 21978
* 21775 51
* 21775 132
+ 21980 21981
= 21982 1
+ 21750 21978
+ 21775 21981
= 21985 21804
= 21981 1
* 21749 117
* 1 21988
* 21774 132
* 5 21990
= 21991 59
* 21774 1
* 117 1157
= 21993 21994
* 1155 1
* 132 59
= 21996 21997
all 21998
spec 86 17 2367
spec 21999 117 22000
spec 21995 117 22001
refl 21989
law 22003
subst 21992 21988 21752 22002 22004
* 21775 1
* 5 21993
= 22006 22007
spec 85 21749 21619
spec 22008 117 22009
subst 21987 21989 21753 22005 22010
refl 21984
law 22012
subst 21986 21978 21753 22011 22013
+ 1 21981
= 21982 22015
spec 53 21750 2367
refl 21979
law 22018
subst 22016 21977 21750 22017 22019
subst 21983 21984 21934 22014 22020
* 21775 238
+ 21980 22006
= 22022 22023
* 21865 8
* 21865 5
* 21865 1
+ 22026 22027
= 22025 22028
all 22029
spec 74 21750 2367
spec 22030 51 22031
spec 22024 117 22032
subst 21976 21979 21934 22021 22033
refl 21944
law 22035
subst 21975 21942 21934 22034 22036
subst 21948 21949 21935 21973 22037
* 21911 1
+ 22006 391
= 22039 22040
* 21866 1
+ 22027 59
= 22042 22043
all 22044
spec 80 21750 2367
spec 22045 17 22046
spec 22041 10598 22047
subst 21933 21944 21935 22038 22048
subst 21933 21935 21767 21941 22049
refl 21930
law 22051
subst 21932 21924 21767 22050 22052
+ 1 21927
= 21928 22054
= 21926 1
* 64 51
* 64 117
+ 22057 22058
* 21771 51
* 21771 132
+ 22060 22061
= 22062 1
+ 64 22058
+ 21771 22061
= 22065 21790
* 21771 1
* 5 70
= 22067 22068
spec 85 5 21619
spec 22069 117 22070
refl 22064
law 22072
subst 22066 22058 21748 22071 22073
+ 1 22061
= 22062 22075
spec 53 64 2367
refl 22059
law 22078
subst 22076 22057 64 22077 22079
subst 22063 22064 21915 22074 22080
* 21771 238
+ 22060 22067
= 22082 22083
* 21749 8
* 21749 5
* 21749 1
+ 22086 22087
= 22085 22088
all 22089
spec 74 64 2367
spec 22090 51 22091
spec 22084 117 22092
subst 22056 22059 21915 22081 22093
refl 21925
law 22095
subst 22055 21923 21915 22094 22096
subst 21929 21930 21916 22053 22097
* 21912 1
+ 22067 22039
= 22099 22100
* 21821 1
+ 22087 59
= 22102 22103
all 22104
spec 80 64 2367
spec 22105 21908 22106
spec 22101 10598 22107
subst 21914 21925 21916 22098 22108
subst 21914 21916 21769 21922 22109
* 21909 254
* 21912 707
= 22112 22099
= 707 1
spec 14308 51 14309
= 1 10015
= 10015 1
s 12933
= 21315 198
refl 22118
law 22120
subst 22119 12933 117 12935 22121
addS 117 0
law 22123
subst 22117 22118 254 22122 22124
refl 9959
law 22126
subst 22116 9959 254 22125 22127
subst 22114 9959 10598 22115 22128
refl 22111
law 22130
subst 22113 254 10598 22129 22131
* 1 707
= 21762 22133
= 21761 1
+ 64 21750
+ 22136 17
+ 21771 21775
+ 22138 1
+ 21771 21804
= 22139 22140
spec 21901 21750 21902
spec 22141 17 22142
= 21761 14026
= 21760 1
* 1 21814
* 5 25
+ 21771 59
= 22147 22148
spec 73 5 21200
spec 22149 21749 22150
= 21760 59
= 1305 1
= 1305 42
spec 15274 17 15275
refl 594
law 22156
subst 22154 500 21749 22155 22157
subst 22153 21821 21814 21830 22158
refl 597
law 22160
subst 22152 594 21814 22159 22161
subst 22145 22146 22136 22151 22162
refl 598
law 22164
subst 22144 597 22136 22163 22165
subst 22135 22137 21909 22143 22166
refl 599
law 22168
subst 22134 598 21909 22167 22169
subst 21907 22111 21910 22132 22170
subst 21907 21910 21769 22110 22171
refl 600
law 22173
subst 21906 599 21769 22172 22174
subst 21765 21770 21759 21905 22175
subst 21764 600 21759 22176 22174
+ 21753 21814
+ 21750 22178
+ 21748 22179
+ 64 22180
+ 17 22181
+ 17 21774
+ 21778 22183
+ 21775 22184
+ 21773 22185
+ 21771 22186
+ 117 22187
= 22188 1
+ 17 22180
+ 64 22190
+ 117 22186
+ 21771 22192
= 22193 21790
= 22192 1
+ 17 22179
+ 21748 22196
+ 117 22185
+ 21773 22198
= 22199 21797
= 22198 1
+ 17 22178
+ 21750 22202
+ 117 22184
+ 21775 22204
= 22205 21804
= 22204 1
+ 21753 21815
+ 117 22183
+ 21778 22209
= 22210 21811
refl 22208
law 22212
subst 22211 21815 21755 21820 22213
+ 117 21811
+ 21778 118
= 22215 22216
spec 14987 21753 14988
spec 22217 21814 22218
subst 22207 22208 21756 22214 22219
refl 22203
law 22221
subst 22206 22202 21756 22220 22222
+ 117 21804
+ 21775 118
= 22224 22225
spec 14987 21750 14988
spec 22226 22178 22227
subst 22201 22203 21757 22223 22228
refl 22197
law 22230
subst 22200 22196 21757 22229 22231
+ 117 21797
+ 21773 118
= 22233 22234
spec 14987 21748 14988
spec 22235 22179 22236
subst 22195 22197 21758 22232 22237
refl 22191
law 22239
subst 22194 22190 21758 22238 22240
+ 117 21790
+ 21771 118
= 22242 22243
spec 14987 64 14988
spec 22244 22180 22245
subst 22189 22191 21759 22241 22246
= 21745 118
= 21744 1
+ 1 13054
+ 51 22250
* 22251 21814
+ 5 9936
+ 51 22253
* 22254 22183
= 22255 1
+ 21748 21934
+ 64 22257
+ 21814 22258
+ 21773 21936
+ 21771 22260
+ 22183 22261
= 22262 1
+ 21753 21749
+ 21750 22264
+ 21748 22265
+ 64 22266
+ 5 22267
+ 21778 21774
+ 21775 22269
+ 21773 22270
+ 21771 22271
+ 17 22272
= 22273 1
+ 5 22266
+ 64 22275
+ 17 22271
+ 21771 22277
= 22278 21790
= 22277 1
+ 5 22265
+ 21748 22281
+ 17 22270
+ 21773 22283
= 22284 21797
= 22283 1
+ 5 22264
+ 21750 22287
+ 17 22269
+ 21775 22289
= 22290 21804
+ 17 21811
+ 21778 25
= 22292 22293
spec 21385 21753 21386
spec 22294 21749 22295
refl 22288
law 22297
subst 22291 22287 22178 22296 22298
+ 17 21804
+ 21775 25
= 22300 22301
spec 21385 21750 21386
spec 22302 22264 22303
subst 22286 22288 22179 22299 22304
refl 22282
law 22306
subst 22285 22281 22179 22305 22307
+ 17 21797
+ 21773 25
= 22309 22310
spec 21385 21748 21386
spec 22311 22265 22312
subst 22280 22282 22180 22308 22313
refl 22276
law 22315
subst 22279 22275 22180 22314 22316
+ 17 21790
+ 21771 25
= 22318 22319
spec 21385 64 21386
spec 22320 22266 22321
subst 22274 22276 22181 22317 22322
+ 21749 22258
+ 5 22324
+ 21774 22261
+ 17 22326
= 22327 25
= 22326 1
+ 21749 22257
+ 64 22330
+ 21774 22260
+ 21771 22332
= 22333 21790
= 22332 1
+ 21749 21934
+ 21748 22336
+ 21774 21936
+ 21773 22338
= 22339 21797
= 22338 1
+ 21749 21753
+ 21750 22342
+ 21774 21778
+ 21775 22344
= 22345 21804
spec 21828 21753 21829
refl 22343
law 22348
subst 22346 22342 22264 22347 22349
+ 21774 21804
+ 21775 21826
= 22351 22352
+ 20994 8
+ 20994 1
+ 5 22355
= 22354 22356
all 22357
spec 34 21749 2367
spec 22358 21750 22359
spec 22353 21753 22360
subst 22341 22343 22265 22350 22361
refl 22337
law 22363
subst 22340 22336 22265 22362 22364
+ 21774 21797
+ 21773 21826
= 22366 22367
spec 22358 21748 22359
spec 22368 21934 22369
subst 22335 22337 22266 22365 22370
refl 22331
law 22372
subst 22334 22330 22266 22371 22373
+ 21774 21790
+ 21771 21826
= 22375 22376
spec 22358 64 22359
spec 22377 22257 22378
subst 22329 22331 22267 22374 22379
refl 22325
law 22381
subst 22328 22324 22267 22380 22382
+ 22183 1
+ 17 21826
= 22384 22385
spec 21066 21749 21067
spec 22386 22258 22387
subst 22263 22325 22268 22383 22388
subst 22263 22268 22181 22323 22389
* 51 21814
* 22250 21814
+ 22391 22392
* 51 22183
* 22253 22183
+ 22394 22395
= 22396 1
+ 21814 22392
+ 22183 22395
= 22399 22384
= 22395 1
+ 21748 21753
+ 22136 22402
+ 21773 21778
+ 22138 22404
= 22405 1
+ 21750 22402
+ 64 22407
+ 21775 22404
+ 21771 22409
= 22410 21790
+ 21775 21797
+ 21773 21804
= 22412 22413
+ 21865 1
+ 5 22415
= 21868 22416
all 22417
spec 34 21750 2367
spec 22418 21748 22419
spec 22414 21753 22420
refl 22408
law 22422
subst 22411 22407 22257 22421 22423
spec 22141 22402 22142
subst 22406 22408 22258 22424 22425
* 13054 21814
+ 22146 22427
* 5 22183
* 9936 22183
+ 22429 22430
= 22431 1
+ 22136 22427
+ 22138 22430
= 22434 22139
= 22430 1
* 13054 5
* 13054 21749
+ 22437 22438
* 9936 17
* 9936 21774
+ 22440 22441
= 22442 1
+ 21748 22438
+ 21773 22441
= 22445 21797
= 22441 1
* 117 21749
* 1 22448
* 132 21774
* 5 22450
= 22451 59
= 22450 1
* 500 117
* 1304 132
= 22455 10543
refl 22454
law 22457
subst 22456 500 21749 22155 22458
= 1 22455
* 1304 1
* 132 391
= 22461 22462
all 21634
spec 86 117 2367
spec 22464 17 22465
spec 22463 117 22466
subst 22460 22454 22448 22467 22458
subst 22453 22454 21988 22459 22468
subst 22453 21988 21752 22002 22469
refl 22449
law 22471
subst 22452 22448 21752 22470 22472
* 9936 1
* 5 1157
= 22474 22475
spec 85 117 21619
spec 22476 21749 22477
subst 22447 22449 21753 22473 22478
refl 22444
law 22480
subst 22446 22438 21753 22479 22481
+ 1 22441
= 22442 22483
= 22440 1
* 1 153
* 5 151
= 22487 59
spec 15274 5 15275
refl 22486
law 22490
subst 22488 153 21747 22489 22491
spec 22476 5 22477
subst 22485 22486 21748 22492 22493
refl 22439
law 22495
subst 22484 22437 21748 22494 22496
subst 22443 22444 22402 22482 22497
* 9936 25
+ 22440 22474
= 22499 22500
* 1711 8
* 1711 5
* 1711 1
+ 22503 22504
= 22502 22505
all 22506
spec 74 13054 2367
spec 22507 5 22508
spec 22501 21749 22509
subst 22436 22439 22402 22498 22510
refl 22433
law 22512
subst 22435 22427 22402 22511 22513
+ 1 22430
= 22431 22515
refl 22428
law 22517
subst 22516 22146 22136 22151 22518
subst 22432 22433 22403 22514 22519
* 22253 1
+ 59 22474
= 22521 22522
spec 79 13054 21225
spec 22523 21814 22524
subst 22401 22428 22403 22520 22525
subst 22401 22403 22258 22426 22526
refl 22398
law 22528
subst 22400 22392 22258 22527 22529
+ 1 22395
= 22396 22531
= 22394 1
* 51 21749
+ 239 22534
* 51 21774
+ 11218 22536
= 22537 1
+ 5 22534
+ 17 22536
= 22540 25
spec 56 21749 2367
refl 22539
law 22543
subst 22541 22534 21749 22542 22544
+ 1 22536
= 22537 22546
spec 56 5 2367
refl 22535
law 22549
subst 22547 239 5 22548 22550
subst 22538 22539 21814 22545 22551
* 51 25
+ 11218 55
= 22553 22554
spec 3864 5 3865
spec 22555 21749 22556
subst 22533 22535 21814 22552 22557
refl 22393
law 22559
subst 22532 22391 21814 22558 22560
subst 22397 22398 22259 22530 22561
* 22254 1
+ 55 22521
= 22563 22564
spec 3884 22250 3885
spec 22565 21814 22566
subst 22256 22393 22259 22562 22567
subst 22256 22259 22181 22390 22568
* 22251 594
* 22254 1305
= 22571 22563
refl 22570
law 22573
subst 22572 594 21814 22159 22574
* 1 1305
= 21744 22576
= 799 1
+ 22250 51
+ 22253 51
= 22580 1
+ 51 13054
+ 1 22582
+ 5 238
= 22584 3723
spec 34 1 2367
spec 33 51 22586
spec 22585 13054 22587
+ 13054 51
+ 1 22589
+ 9936 51
+ 5 22591
= 22592 8
+ 9936 1
+ 1 9936
= 22594 22595
spec 15 13054 2367
spec 22596 51 22597
refl 22590
law 22599
subst 22593 22589 22582 22598 22600
+ 22253 1
+ 5 22594
= 22602 22603
spec 22 13054 21108
spec 22604 51 22605
subst 22581 22590 22583 22601 22606
subst 22581 22583 22251 22588 22607
s 22250
= 1 22580
+ 22250 0
s 22611
+ 22253 0
s 22613
= 22614 198
add0 22250
law 22616
refl 22612
law 22618
subst 22615 22611 22250 22617 22619
addS 22250 0
law 22621
subst 22581 22612 22609 22620 22622
refl 22579
law 22624
subst 22610 22579 22609 22623 22625
= 799 198
= 714 1
* 10598 1
* 21289 5
= 22630 1
+ 55 391
+ 239 1155
= 22633 1
+ 1 391
+ 5 1155
= 22636 8
refl 22635
law 22638
subst 22637 391 13054 15276 22639
+ 1 1155
= 22633 22641
refl 22632
law 22643
subst 22642 55 1 21679 22644
subst 22634 22635 22250 22640 22645
* 21289 1
+ 55 1157
= 22647 22648
spec 3884 117 3885
spec 22649 1 22650
subst 22631 22632 22250 22646 22651
= 714 64
refl 440
law 22654
subst 22653 254 10598 22129 22655
subst 22628 22629 22250 22652 22656
refl 593
law 22658
subst 22627 440 22250 22657 22659
subst 22578 22609 22579 22626 22660
subst 22578 22579 22251 22608 22661
refl 595
law 22663
subst 22577 593 22251 22662 22664
subst 22249 22570 22252 22575 22665
subst 22249 22252 22181 22569 22666
refl 596
law 22668
subst 22248 595 22181 22667 22669
subst 21746 22182 21759 22247 22670
subst 21746 21759 600 22177 22671
gen 22672
gen 22673
gen 22674
gen 22675
mp 605 21743 22676
intro 22677
imp 574 20569
all 22679
imp 22680 89
all 22681
imp 22682 89
imp 209 22683
all 22684
spec 22684 1 2367
mp 97 22686 10719
intro 22687
imp 439 20569
all 22689
imp 22690 89
all 22691
imp 22692 89
imp 530 22693
imp 22684 22694
all 22695
= 7 0
imp 22697 89
all 22698
imp 22699 89
imp 22700 583
all 22701
imp 22702 89
all 22703
imp 22704 89
imp 102 22705
ind 22684
s 13439
* 22708 1
* 455 0
s 22710
= 22709 22711
imp 22712 89
all 22713
imp 22714 89
imp 22700 22715
all 22716
spec 22703 0 2367
spec 186 1 2367
imp 102 191
imp 19192 22720
spec 10551 0 10552
spec 22721 1 22722
mp 22700 22723 2367
mp 102 22724 4530
mp 185 22719 22725
intro 22726
dne 22727
intro 22728
gen 22729
mp 22717 22718 22730
intro 22731
intro 22732
mp 22706 22707 22733
spec 8439 5 8441
mp 107 22735 8443
mp 530 22736 2367
mp 209 2367 22737
* 19302 17
s 22739
= 20579 22740
imp 22741 89
all 22742
imp 22743 89
imp 13800 22744
all 22745
imp 22746 89
all 22747
imp 22748 89
* 535 5
= 22750 20763
imp 22751 89
all 22752
imp 22753 89
imp 22754 89
all 22755
* 661 5
= 22757 20774
imp 22758 89
all 22759
imp 22760 89
imp 22761 89
all 22762
imp 22763 89
imp 1272 22764
imp 3339 22765
imp 19300 22766
imp 3962 22767
imp 13430 19346
imp 382 22769
all 22770
* 818 5
s 20799
= 22772 22773
imp 22774 89
all 22775
imp 22776 89
imp 22777 89
all 22778
imp 22779 89
imp 530 22780
imp 19427 22781
imp 22771 22782
imp 3569 22783
all 22784
= 59 295
imp 22786 89
all 22787
imp 22788 89
imp 515 22789
imp 382 22790
all 22791
* 850 5
* 11867 1
s 22794
= 22793 22795
imp 22796 89
all 22797
imp 22798 89
imp 22799 89
all 22800
imp 22801 89
imp 530 22802
imp 526 22803
imp 22792 22804
imp 3573 22805
all 22806
all 22807
spec 551 117 2367
spec 22808 17 22809
spec 22785 17 22810
spec 22768 5 22811
mp 511 22812 2367
mp 522 22813 2367
mp 10038 22814 14600
mp 871 22815 2367
* 20885 17
s 22817
= 20911 22818
imp 22819 89
all 22820
imp 22821 89
imp 13815 22822
all 22823
imp 22824 89
all 22825
imp 22826 89
= 7 938
imp 22828 89
all 22829
imp 22830 89
* 19568 1
* 19599 17
s 22833
= 22832 22834
imp 22835 89
all 22836
imp 22837 89
imp 22831 22838
all 22839
imp 22840 89
all 22841
imp 22842 89
* 132 22818
+ 22844 17
* 20885 22845
s 22846
= 20911 22847
imp 22848 89
all 22849
imp 22850 89
imp 13815 22851
all 22852
* 17 20763
+ 22854 1
spec 22841 22855 2367
* 850 1
= 22857 5
imp 22858 89
all 22859
imp 22860 89
s 20986
* 20628 22862
* 117 22862
+ 22864 5
* 19302 22865
s 22866
= 1 22847
* 20885 1
s 22869
* 132 22870
+ 22871 1
* 20885 22872
s 22873
* 20887 22870
= 22874 22875
* 19599 1
s 22877
* 5 22878
+ 22879 1
* 19599 22880
s 22881
* 19599 5
s 22883
* 22884 22878
= 22882 22885
all 22886
spec 562 19302 2367
spec 22887 117 22888
spec 22876 5 22889
refl 22867
law 22891
subst 22868 22867 22863 22890 22892
* 20887 22818
= 20911 22894
imp 22895 89
all 22896
imp 22897 89
* 19599 283
s 22899
= 22857 22900
imp 22901 89
all 22902
imp 22903 89
* 22900 5
= 22857 22905
imp 22906 89
all 22907
imp 22908 89
imp 22904 22909
= 20844 17
imp 22911 89
all 22912
imp 22913 89
= 20844 69
imp 22915 89
all 22916
imp 22917 89
imp 22914 22918
all 22919
* 198 260
s 22921
spec 402 22922 2367
spec 22920 20628 22923
spec 22910 22862 22924
= 22832 22900
imp 22926 89
all 22927
imp 22928 89
imp 12988 22929
spec 22930 1 2367
spec 214 132 20526
spec 405 1 2367
spec 404 132 22933
mp 13815 22934 2367
mp 18744 22932 22935
mp 5370 22936 2367
mp 1313 22931 22937
mp 20915 22925 22938
mp 22898 2367 22939
intro 22940
* 19599 117
s 22942
* 22900 22943
= 22832 22944
imp 22945 89
all 22946
imp 22947 89
subst 5855 1 132 2367 5863
* 938 295
s 22950
* 22951 1
= 22952 5
imp 22953 89
all 22954
imp 22955 89
* 22862 20628
= 1 22894
* 20887 1
* 1 20887
= 22959 22960
spec 66 20628 2367
spec 22961 22862 22962
refl 22863
law 22964
subst 22958 22863 22957 22963 22965
* 18609 1
= 22967 22818
imp 22968 89
all 22969
imp 22970 89
= 22952 22943
imp 22972 89
all 22973
imp 22974 89
* 22943 5
= 22952 22976
imp 22977 89
all 22978
imp 22979 89
imp 22975 22980
* 940 293
s 22982
* 22983 1
= 22984 17
imp 22985 89
all 22986
imp 22987 89
= 22984 69
imp 22989 89
all 22990
imp 22991 89
imp 22988 22992
all 22993
spec 402 18580 2367
spec 22994 22862 22995
spec 22981 20628 22996
* 18580 17
= 22998 22862
spec 22969 17 2367
mp 22999 23000 2367
intro 23001
mp 22971 22997 23002
subst 22956 22957 22863 22966 23003
subst 22948 132 1 22949 23004
mp 22898 2367 23005
intro 23006
mp 5370 22941 23007
intro 23008
dne 23009
subst 22861 22863 22867 22893 23010
intro 23011
gen 23012
mp 22853 22856 23013
intro 23014
mp 22843 2367 23015
intro 23016
gen 23017
mp 22753 2367 23018
intro 23019
dne 23020
mp 22827 2367 23021
intro 23022
gen 23023
mp 22756 22816 23024
intro 23025
dne 23026
mp 22749 2367 23027
intro 23028
gen 23029
mp 22682 22738 23030
intro 23031
dne 23032
intro 23033
intro 23034
gen 23035
mp 22696 22734 23036
mp 22685 22688 23037
intro 23038
intro 23039
gen 23040
gen 23041
mp 592 22678 23042
intro 23043
s 153
* 17 23045
+ 23046 5
* 117 23047
s 23048
= 23049 1
* 17 17
* 5 23051
* 1 23052
+ 13050 21771
+ 23053 23054
+ 51 23055
s 500
* 23057 23045
= 1 23058
= 23058 1
+ 51 21771
+ 51 13050
* 23061 23062
+ 51 21749
+ 51 21747
* 23064 23065
= 23066 1
+ 23053 21771
+ 23062 23068
* 5 21752
+ 23070 21749
+ 23065 23071
= 23072 1
+ 13050 23068
+ 51 23074
+ 21747 23071
+ 51 23076
= 23077 238
+ 23070 1
+ 21747 23079
+ 21747 1
+ 23070 23081
= 23080 23082
+ 21772 8
+ 21772 1
+ 5 23085
= 23084 23086
all 23087
spec 34 13050 2367
spec 23088 23053 23089
spec 23083 21771 23090
refl 23075
law 23092
subst 23078 23074 23055 23091 23093
+ 23065 1
+ 51 23081
= 23095 23096
spec 3725 13050 3726
spec 23097 23068 23098
subst 23073 23075 23056 23094 23099
* 51 23062
* 21771 23062
+ 23101 23102
* 51 23065
* 21749 23065
+ 23104 23105
= 23106 1
+ 23062 23102
+ 23065 23105
= 23109 23095
= 23105 1
+ 21771 23053
+ 21749 1
+ 1 21749
= 23113 23114
spec 15 21771 2367
spec 23115 23053 23116
* 21771 13050
+ 22060 23118
* 21749 51
* 21749 21747
+ 23120 23121
= 23122 1
+ 21771 23118
+ 21749 23121
= 23125 23113
= 23121 1
* 1 23051
* 5 23128
* 5 21751
* 17 23130
= 23131 1
* 64 23051
spec 22069 23051 22070
* 59 23051
* 69 21751
* 1 21751
= 23136 23137
= 70 13050
spec 66 5 2367
spec 23139 1 23140
refl 23135
law 23142
subst 23138 59 64 23141 23143
= 1 23136
* 153 1
* 117 59
= 23146 23147
all 23148
spec 86 5 2367
spec 23149 1 23150
spec 84 23051 23151
subst 23145 23135 23129 23152 23143
subst 23132 23135 23133 23144 23153
subst 23132 23133 23053 23134 23154
* 17 13050
* 5 23156
* 117 21747
* 17 23158
= 23159 70
= 23158 1
* 13050 17
* 21747 1
* 5 391
= 23163 23164
spec 85 17 21619
spec 23165 17 23166
* 70 17
* 153 117
= 23169 13054
refl 23168
law 23171
subst 23170 70 13050 13057 23172
= 1 23169
spec 21999 1 22000
spec 23148 17 23175
subst 23174 23168 23156 23176 23172
subst 23161 23168 23162 23173 23177
subst 23161 23162 23128 23167 23178
refl 23157
law 23180
subst 23160 23156 23128 23179 23181
* 17 391
= 22087 23183
spec 23149 17 23150
spec 23184 13050 23185
subst 23127 23157 23129 23182 23186
subst 23127 23129 23053 23155 23187
refl 23124
law 23189
subst 23126 23118 23053 23188 23190
+ 1 23121
= 23122 23192
spec 53 21771 2367
refl 23119
law 23195
subst 23193 22060 21771 23194 23196
subst 23123 23124 23112 23191 23197
* 21749 238
+ 23120 22087
= 23199 23200
* 21774 8
* 21774 5
+ 23203 21993
= 23202 23204
all 23205
spec 74 21771 2367
spec 23206 51 23207
spec 23201 13050 23208
subst 23111 23119 23112 23198 23209
subst 23111 23112 23068 23117 23210
refl 23108
law 23212
subst 23110 23102 23068 23211 23213
+ 1 23105
= 23106 23215
= 23104 1
* 51 13050
+ 3843 23218
* 51 21747
+ 3843 23220
= 23221 1
+ 51 23218
+ 51 23220
= 23224 238
spec 56 13050 2367
refl 23223
law 23227
subst 23225 23218 13050 23226 23228
+ 1 23220
= 23221 23230
refl 23219
law 23232
subst 23231 3843 51 3848 23233
subst 23222 23223 23062 23229 23234
spec 3860 13050 3866
subst 23217 23219 23062 23235 23236
refl 23103
law 23238
subst 23216 23101 23062 23237 23239
subst 23107 23108 23069 23214 23240
* 23064 1
+ 55 22087
= 23242 23243
spec 3884 21771 3885
spec 23244 23062 23245
subst 23067 23103 23069 23241 23246
subst 23067 23069 23056 23100 23247
* 23061 553
* 23064 23045
= 23250 23242
= 23045 1
+ 13050 51
+ 1 21747
= 23081 23254
spec 15 13050 2367
spec 23255 51 23256
s 13050
+ 21747 51
= 1 23259
= 23259 1
+ 13050 0
s 23262
+ 21747 0
s 23264
= 23265 198
add0 13050
law 23267
refl 23263
law 23269
subst 23266 23262 13050 23268 23270
addS 13050 0
law 23272
subst 23261 23263 23258 23271 23273
refl 23253
law 23275
subst 23260 23253 23258 23274 23276
= 23045 198
refl 553
law 23279
subst 23278 70 13050 13057 23280
subst 23252 23258 23253 23277 23281
subst 23252 23253 23062 23257 23282
refl 23249
law 23284
subst 23251 553 23062 23283 23285
* 1 23045
= 23058 23287
= 23057 1
+ 21771 51
spec 23115 51 23116
s 21771
+ 21749 51
= 1 23293
= 23293 1
+ 21771 0
s 23296
+ 21749 0
s 23298
= 23299 198
add0 21771
law 23301
refl 23297
law 23303
subst 23300 23296 21771 23302 23304
addS 21771 0
law 23306
subst 23295 23297 23292 23305 23307
refl 23290
law 23309
subst 23294 23290 23292 23308 23310
= 23057 198
spec 13055 5 13056
refl 558
law 23314
subst 23312 69 21771 23313 23315
subst 23289 23292 23290 23311 23316
subst 23289 23290 23061 23291 23317
refl 559
law 23319
subst 23288 558 23061 23318 23320
subst 23060 23249 23063 23286 23321
subst 23060 23063 23056 23248 23322
subst 23059 559 23056 23323 23320
+ 23055 51
+ 21747 21749
+ 23070 23326
+ 23327 51
= 23328 1
+ 51 23054
+ 23053 23330
+ 23070 238
+ 51 23079
= 23332 23333
* 17 21777
+ 23335 8
+ 23335 1
+ 5 23337
= 23336 23338
all 23339
spec 34 23053 2367
spec 23340 51 23341
spec 23334 23054 23342
+ 23054 51
+ 23053 23344
+ 23326 51
+ 23070 23346
= 23347 23079
= 23346 1
+ 13050 23061
+ 21747 238
= 23351 23096
spec 23088 51 23089
spec 23352 21771 23353
+ 13050 23290
+ 21747 23293
= 23356 23081
refl 23355
law 23358
subst 23357 23290 23061 23291 23359
+ 23326 1
+ 21747 23113
= 23361 23362
+ 21772 5
+ 23364 1
= 23365 23084
all 23366
spec 23 13050 2367
spec 23367 21771 23368
spec 23363 51 23369
subst 23349 23355 23350 23360 23370
subst 23349 23350 23330 23354 23371
refl 23345
law 23373
subst 23348 23344 23330 23372 23374
+ 23327 1
+ 23070 23361
= 23376 23377
+ 23335 5
+ 23379 1
= 23380 23336
all 23381
spec 23 23053 2367
spec 23382 23054 23383
spec 23378 51 23384
subst 23329 23345 23331 23375 23385
subst 23329 23331 23056 23343 23386
s 23055
= 1 23328
+ 23055 0
s 23390
+ 23327 0
s 23392
= 23393 198
add0 23055
law 23395
refl 23391
law 23397
subst 23394 23390 23055 23396 23398
addS 23055 0
law 23400
subst 23329 23391 23388 23399 23401
refl 23325
law 23403
subst 23389 23325 23388 23402 23404
= 23049 198
= 23048 1
* 1 21771
+ 23408 5
+ 1 23409
* 17 23410
* 5 21749
+ 23412 17
+ 5 23413
* 117 23414
= 23415 1
* 17 23409
+ 70 23417
* 117 23413
+ 153 23419
= 23420 1
+ 13050 23417
+ 21747 23419
= 23423 23081
= 23419 1
* 17 23408
+ 23426 69
* 117 23412
+ 23428 500
= 23429 1
+ 23053 69
+ 23070 500
= 23432 23079
refl 23431
law 23434
subst 23433 69 21771 23313 23435
+ 1 500
= 23429 23437
= 23428 1
* 17 21771
* 1 23440
* 5 22448
= 23442 59
= 22448 1
* 21771 17
spec 23184 17 23185
* 69 17
= 22454 13054
refl 23447
law 23449
subst 23448 69 21771 23313 23450
= 1 22454
* 500 1
* 117 70
= 23453 23454
spec 21999 5 22000
spec 23455 17 23456
subst 23452 23447 23440 23457 23450
subst 23444 23447 23445 23451 23458
subst 23444 23445 23052 23446 23459
refl 23441
law 23461
subst 23443 23440 23052 23460 23462
* 13050 21771
spec 23165 21771 23166
* 70 21771
* 153 21749
= 23467 21750
refl 23466
law 23469
subst 23468 70 13050 13057 23470
= 1 23467
spec 23148 21771 23175
subst 23472 23466 23426 23473 23470
subst 23439 23466 23464 23471 23474
subst 23439 23464 23441 23465 23475
subst 23439 23441 23053 23463 23476
refl 23427
law 23478
subst 23438 23426 23053 23477 23479
subst 23430 23431 23068 23436 23480
+ 23412 1
* 117 23482
+ 23428 391
= 23483 23484
spec 21966 23408 21967
spec 23485 5 23486
subst 23425 23427 23068 23481 23487
refl 23422
law 23489
subst 23424 23417 23068 23488 23490
+ 1 23419
= 23420 23492
refl 23418
law 23494
subst 23493 70 13050 13057 23495
subst 23421 23422 23074 23491 23496
spec 21966 1 21967
spec 10305 23409 23498
subst 23416 23418 23074 23497 23499
subst 23416 23074 23055 23091 23500
= 23048 391
= 23047 1
+ 23409 1
+ 23413 5
= 23505 1
+ 23408 13
+ 23412 8
+ 5 23482
= 23508 23509
* 17 21774
+ 23511 8
+ 23511 1
+ 5 23513
= 23512 23514
all 23515
spec 34 23408 2367
spec 23516 1 23517
spec 23510 5 23518
+ 23408 8
+ 23412 18
= 23521 23482
refl 23520
law 23523
subst 23522 8 13 15333 23524
+ 23413 1
+ 23412 25
= 23526 23527
+ 23511 5
+ 23529 1
= 23530 23512
all 23531
spec 23 23408 2367
spec 23532 5 23533
spec 23528 1 23534
subst 23506 23520 23507 23525 23535
subst 23506 23507 23410 23519 23536
= 23047 13
= 23046 1
* 5 23062
* 17 23065
= 23541 1
+ 5 23408
spec 9980 23408 9981
* 5 13050
+ 10282 23545
* 17 21747
+ 10284 23547
= 23548 1
+ 5 23545
+ 17 23547
= 23551 25
= 23547 1
* 64 17
spec 22069 17 22070
* 59 17
* 69 117
= 23557 13054
refl 23556
law 23559
subst 23558 59 64 23141 23560
= 1 23557
spec 84 17 23151
subst 23562 23556 23545 23563 23560
subst 23553 23556 23554 23561 23564
subst 23553 23554 23408 23555 23565
refl 23550
law 23567
subst 23552 23545 23408 23566 23568
+ 1 23547
= 23548 23570
refl 23546
law 23572
subst 23571 10282 5 10290 23573
subst 23549 23550 23543 23569 23574
spec 10302 13050 10308
subst 23542 23546 23543 23575 23576
subst 23542 23543 23409 23544 23577
= 23046 70
refl 554
law 23580
subst 23579 553 23062 23283 23581
subst 23539 23540 23409 23578 23582
refl 555
law 23584
subst 23538 554 23409 23583 23585
subst 23503 23504 23410 23537 23586
refl 556
law 23588
subst 23502 555 23410 23587 23589
subst 23407 23411 23055 23501 23590
refl 557
law 23592
subst 23406 556 23055 23591 23593
subst 23050 23388 23325 23405 23594
subst 23050 23325 23056 23387 23595
subst 23050 23056 559 23324 23596
gen 23597
gen 23598
gen 23599
mp 563 23044 23600
intro 23601
* 262 5
* 18580 1
s 23604
= 23603 23605
imp 23606 89
all 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
= 58 283
imp 23613 89
all 23614
spec 19299 198 2367
spec 373 1 2367
mp 373 23616 23617
= 118 132
imp 23619 89
all 23620
imp 23621 89
spec 14440 117 14442
+ 198 5
= 23624 17
spec 572 5 2367
+ 6 17
= 23627 1
+ 51 13
+ 173 5
= 1 23630
= 23630 1
+ 10531 5
= 23633 1
+ 51 18
= 23635 238
refl 3723
law 23637
subst 23636 8 13 15333 23638
+ 51 25
= 10536 23640
spec 3725 5 3726
spec 23641 1 23642
subst 23634 3723 23629 23639 23643
= 23630 13
refl 7
law 23646
subst 23645 6 3590 10001 23647
subst 23632 3591 23629 23644 23648
subst 23631 7 23629 23649 23647
+ 238 5
spec 3725 1 3726
spec 3724 5 23652
= 23627 42
refl 23624
law 23655
subst 23654 198 238 10579 23656
subst 23628 23651 23629 23653 23657
subst 23628 23629 7 23650 23658
subst 23628 7 17 2367 23659
mp 23625 23626 23660
intro 23661
mp 574 23623 23662
mp 23622 23663 2367
mp 1272 23618 23664
* 11966 5
s 22967
= 23666 23667
imp 23668 89
all 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
* 262 1
* 261 261
* 261 23676
s 23677
= 23675 23678
imp 23679 89
all 23680
= 238 261
imp 23682 89
all 23683
imp 23684 89
spec 498 531 2367
= 238 714
imp 23687 89
all 23688
imp 23689 89
imp 382 23690
imp 12849 23691
spec 389 173 2367
spec 23692 283 23693
mp 12845 23694 20742
mp 3569 23695 2367
mp 23685 23686 23696
* 12044 5
s 22952
= 23698 23699
imp 23700 89
all 23701
imp 23702 89
imp 23703 89
all 23704
imp 23705 89
* 707 17
* 707 11965
* 23707 23708
+ 23709 5
* 11966 23710
= 23711 23667
imp 23712 89
all 23713
imp 23714 89
* 254 261
* 13465 23716
+ 23717 1
spec 23704 23718 2367
* 262 23718
* 18580 23717
s 23721
= 23720 23722
spec 23713 23717 2367
= 23711 1
* 262 23717
+ 23726 23675
* 11966 23709
+ 23728 23666
= 23729 1
+ 23726 23678
* 11965 11965
* 11965 23732
s 23733
+ 23728 23734
= 23735 1
* 660 23717
s 23737
+ 23726 23738
* 16984 23709
s 23740
+ 23728 23741
= 23742 1
+ 262 660
* 23744 23717
s 23745
+ 11966 16984
* 23747 23709
s 23748
* 1 23709
s 23750
= 23749 23751
= 1 18609
= 18609 1
+ 254 173
* 23755 260
s 23756
+ 707 254
* 23758 267
s 23759
= 23760 1
+ 261 660
s 23762
= 1 23747
+ 11966 1
+ 11965 1
s 23766
= 23765 23767
spec 11 261 2367
spec 23768 660 23769
refl 23744
law 23771
subst 23764 23744 23763 23770 23772
= 23760 198
* 23758 1
+ 717 440
= 23775 23776
+ 709 5
* 23778 1
+ 20016 59
= 23779 23780
all 23781
spec 80 254 2367
spec 23782 173 23783
spec 23777 260 23784
refl 23757
law 23786
subst 23774 23756 23762 23785 23787
subst 23761 23763 23744 23773 23788
s 3395
= 18609 23790
+ 254 17
s 23792
= 1 23758
addS 254 17
law 23795
refl 23755
law 23797
subst 23794 23755 23793 23796 23798
= 709 198
+ 707 117
= 1 23801
refl 23792
law 23803
subst 23802 23792 132 2367 23804
refl 707
law 23806
subst 23800 132 23792 23805 23807
subst 21311 23793 23755 23799 23808
refl 18580
law 23810
subst 23791 707 23755 23809 23811
subst 23754 23757 23744 23789 23812
subst 23753 18580 23744 23813 23811
refl 23746
law 23815
subst 23752 23744 18580 23814 23816
+ 23726 23737
s 23818
+ 23728 23740
s 23820
= 23821 198
= 1 23748
* 23747 1
* 11966 1
* 16984 1
+ 23825 23826
= 23824 23827
+ 12044 5
* 23829 1
* 12044 1
+ 23831 59
= 23830 23832
all 23833
spec 80 262 2367
spec 23834 660 23835
spec 23828 23717 23836
refl 23745
law 23838
subst 23823 23745 23818 23837 23839
refl 23819
law 23841
subst 23822 23818 23745 23840 23842
addS 23726 23737
law 23844
subst 23743 23819 23746 23843 23845
subst 23743 23746 23722 23817 23846
+ 23728 198
= 23735 23848
= 1 23740
= 23740 1
* 173 13465
* 260 23716
* 23852 23853
* 267 23708
* 1 23855
= 23856 23733
* 254 23707
= 1 23858
= 23858 1
* 254 13451
* 254 17
* 707 23862
= 23863 717
refl 23861
law 23865
subst 23864 13451 260 2367 23866
+ 23412 21747
+ 21771 23868
+ 5 23869
= 1 23863
= 23863 1
+ 5 21771
* 10598 23873
* 21289 21754
= 23875 1
+ 23873 23868
+ 21754 1
+ 17 23113
= 23878 23879
spec 21066 21771 21067
spec 23880 23868 23881
* 51 23873
* 117 23873
+ 23883 23884
* 51 21754
* 132 21754
+ 23886 23887
= 23888 1
+ 23873 23884
+ 21754 23887
= 23891 23878
= 23887 1
+ 21747 23412
+ 1 21772
= 23085 23895
spec 15 21747 2367
spec 23896 23412 23897
* 117 21771
+ 153 23899
* 132 21749
+ 151 23901
= 23902 1
+ 21747 23899
+ 21772 23901
= 23905 23085
= 23901 1
* 5 500
* 17 1304
= 23909 70
refl 23908
law 23911
subst 23910 500 21749 22155 23912
* 21747 17
* 21772 1
* 17 1157
= 23915 23916
spec 23149 117 23150
spec 23917 17 23918
* 153 17
* 151 117
= 23921 13054
refl 23920
law 23923
subst 23922 153 21747 22489 23924
= 1 23921
* 151 1
* 132 70
= 23927 23928
spec 22464 5 22465
spec 23929 17 23930
subst 23926 23920 23899 23931 23924
subst 23907 23920 23914 23925 23932
subst 23907 23914 23908 23919 23933
subst 23907 23908 23412 23913 23934
refl 23904
law 23936
subst 23906 23899 23412 23935 23937
+ 1 23901
= 23902 23939
refl 23900
law 23941
subst 23940 153 21747 22489 23942
subst 23903 23904 23894 23938 23943
* 132 25
+ 151 1157
= 23945 23946
* 283 8
+ 1129 1132
= 23948 23949
all 23950
spec 74 117 2367
spec 23951 5 23952
spec 23947 21771 23953
subst 23893 23900 23894 23944 23954
subst 23893 23894 23868 23898 23955
refl 23890
law 23957
subst 23892 23884 23868 23956 23958
+ 1 23887
= 23888 23960
= 23886 1
* 51 21771
+ 239 23963
+ 11218 22534
= 23965 1
+ 5 23963
+ 17 22534
= 23968 25
spec 56 21771 2367
refl 23967
law 23971
subst 23969 23963 21771 23970 23972
+ 1 22534
= 23965 23974
refl 23964
law 23976
subst 23975 239 5 22548 23977
subst 23966 23967 23873 23973 23978
spec 22555 21771 22556
subst 23962 23964 23873 23979 23980
refl 23885
law 23982
subst 23961 23883 23873 23981 23983
subst 23889 23890 23877 23959 23984
spec 22649 23873 22650
subst 23876 23885 23877 23985 23986
subst 23876 23877 23870 23882 23987
* 10598 13451
* 21289 23862
= 23990 22647
= 23862 1
* 10531 5
* 10598 17
= 23994 1
+ 239 69
+ 11218 500
= 23997 1
+ 5 69
+ 17 500
= 24000 25
refl 23999
law 24002
subst 24001 69 21771 23313 24003
= 23997 23437
refl 23996
law 24006
subst 24005 239 5 22548 24007
subst 23998 23999 23873 24004 24008
= 22629 22632
spec 3884 17 3885
spec 24010 5 24011
subst 23995 23996 23873 24009 24012
= 23862 13050
= 254 1
spec 14027 51 14028
= 1 9959
= 9959 1
= 22118 198
refl 9990
law 24020
subst 24019 9989 17 14703 24021
addS 17 0
law 24023
subst 24018 9990 173 24022 24024
refl 9949
law 24026
subst 24017 9949 173 24025 24027
subst 24015 9949 10531 24016 24028
refl 13451
law 24030
subst 24014 173 10531 24029 24031
subst 23992 23993 23873 24013 24032
refl 23989
law 24034
subst 23991 13451 23873 24033 24035
* 1 23862
= 23863 24037
subst 24038 254 10598 22129 23866
subst 23872 23989 23874 24036 24039
subst 23872 23874 23870 23988 24040
subst 23871 23861 23870 24041 23866
+ 5 21747
* 10531 24043
+ 17 21772
* 10598 24045
= 24046 1
+ 21771 23412
+ 24043 24048
+ 21749 23511
+ 24045 24050
= 24051 1
+ 21747 24048
+ 5 24053
+ 21772 24050
+ 17 24055
= 24056 25
= 24055 1
+ 21771 23894
+ 21772 23511
+ 21749 24060
= 24061 23113
refl 24059
law 24063
subst 24062 23894 23868 23898 24064
+ 21772 23113
+ 21749 23085
= 24066 24067
+ 21881 8
+ 21881 1
+ 5 24070
= 24069 24071
all 24072
spec 34 21747 2367
spec 24073 21771 24074
spec 24068 23412 24075
subst 24058 24059 23869 24065 24076
refl 24054
law 24078
subst 24057 24053 23869 24077 24079
+ 24045 1
+ 17 23085
= 24081 24082
spec 21066 21747 21067
spec 24083 24048 24084
subst 24052 24054 23870 24080 24085
* 51 24043
* 17 24043
+ 24087 24088
* 51 24045
* 117 24045
+ 24090 24091
= 24092 1
+ 24043 24088
+ 24045 24091
= 24095 24081
= 24091 1
+ 69 23547
* 117 21772
+ 500 24099
= 24100 1
+ 21771 23547
+ 21749 24099
= 24103 23113
= 24099 1
* 21771 117
spec 23184 117 23185
* 500 132
= 24108 10543
refl 23557
law 24110
subst 24109 69 21771 23313 24111
= 1 24108
spec 23455 117 23456
subst 24113 23557 23547 24114 24111
subst 24105 23557 24106 24112 24115
subst 24105 24106 23412 24107 24116
refl 24102
law 24118
subst 24104 23547 23412 24117 24119
+ 1 24099
= 24100 24121
refl 24098
law 24123
subst 24122 69 21771 23313 24124
subst 24101 24102 24048 24120 24125
* 117 25
+ 500 391
= 24127 24128
spec 21966 5 21967
spec 24129 21747 24130
subst 24097 24098 24048 24126 24131
refl 24094
law 24133
subst 24096 24088 24048 24132 24134
+ 1 24091
= 24092 24136
= 24090 1
+ 239 23220
* 51 21772
+ 11218 24140
= 24141 1
+ 5 23220
+ 17 24140
= 24144 25
spec 56 21747 2367
refl 24143
law 24147
subst 24145 23220 21747 24146 24148
+ 1 24140
= 24141 24150
refl 24139
law 24152
subst 24151 239 5 22548 24153
subst 24142 24143 24043 24149 24154
spec 22555 21747 22556
subst 24138 24139 24043 24155 24156
refl 24089
law 24158
subst 24137 24087 24043 24157 24159
subst 24093 24094 24049 24135 24160
spec 24010 24043 24011
subst 24047 24089 24049 24161 24162
subst 24047 24049 23870 24086 24163
* 10531 13465
* 10598 23707
= 24166 22629
= 23707 1
* 10598 5
* 21289 17
= 24170 1
+ 239 153
+ 11218 151
= 24173 1
+ 5 153
+ 17 151
= 24176 25
refl 24175
law 24178
subst 24177 153 21747 22489 24179
+ 1 151
= 24173 24181
refl 24172
law 24183
subst 24182 239 5 22548 24184
subst 24174 24175 24043 24180 24185
spec 22649 5 22650
subst 24171 24172 24043 24186 24187
= 23707 13050
refl 13465
law 24190
subst 24189 254 10598 22129 24191
subst 24168 24169 24043 24188 24192
refl 24165
law 24194
subst 24167 13465 24043 24193 24195
* 1 23707
= 23858 24197
refl 23852
law 24199
subst 24198 173 10531 24029 24200
subst 23860 24165 24044 24196 24201
subst 23860 24044 23870 24164 24202
subst 23860 23870 23861 24042 24203
subst 23860 23861 261 23867 24204
subst 23859 23852 261 24205 24200
* 11965 1
= 24207 23733
= 1 23855
= 23855 1
* 260 254
* 24211 261
* 267 707
* 24213 11965
* 1 11965
= 24214 24215
spec 3396 254 3397
refl 24212
law 24218
subst 24216 24211 261 24217 24219
= 1 24214
* 24213 1
* 267 717
= 24222 24223
* 296 1
* 295 59
= 24225 24226
all 24227
spec 86 260 2367
spec 24228 254 24229
spec 24224 261 24230
subst 24221 24212 23853 24231 24219
subst 24210 24212 23676 24220 24232
refl 23853
law 24234
subst 24209 23853 23676 24233 24235
refl 23677
law 24237
subst 24208 23676 23853 24236 24238
subst 23857 261 23852 24206 24239
* 23707 1
* 16984 24241
* 23858 3394
= 24242 24243
* 18539 59
* 714 4722
= 24245 24246
all 24247
* 20013 59
* 4389 70
= 24249 24250
all 24251
all 24252
spec 506 173 2367
spec 24253 260 24254
spec 24248 13465 24255
spec 24244 23716 24256
subst 23851 23854 23677 24240 24257
refl 23737
law 24259
subst 23850 23737 23677 24258 24260
refl 23731
law 24262
subst 23849 23677 23737 24261 24263
subst 23736 23739 23722 23847 24264
+ 23728 1
= 23729 24266
refl 23727
law 24268
subst 24267 23675 23678 2367 24269
subst 23730 23731 23722 24265 24270
+ 23709 1
* 11966 24272
+ 23728 23825
= 24273 24274
* 12044 8
+ 23698 23831
= 24276 24277
all 24278
spec 74 262 2367
spec 24279 23717 24280
spec 24275 1 24281
subst 23725 23727 23722 24271 24282
mp 23723 23724 24283
intro 24284
mp 23715 23719 24285
intro 24286
mp 23706 2367 24287
intro 24288
gen 24289
mp 23681 23697 24290
intro 24291
dne 24292
mp 23674 2367 24293
intro 24294
gen 24295
mp 23615 23665 24296
intro 24297
dne 24298
mp 23612 2367 24299
intro 24300
gen 24301
mp 529 2367 24302
intro 24303
dne 24304
intro 24305
intro 24306
intro 24307
intro 24308
gen 24309
gen 24310
gen 24311
gen 24312
mp 552 23602 24313
intro 24314
* 1304 69
= 24316 1
* 117 83
* 117 69
* 132 24319
= 24320 1
* 117 22068
* 151 153
= 1 24323
spec 23929 70 23930
refl 502
law 24326
subst 24324 502 24322 24325 24327
= 24320 1157
= 24319 1
* 17 153
= 1 24331
= 24331 1
= 24331 70
refl 22068
law 24335
subst 24334 70 13050 13057 24336
subst 24333 23545 23408 23566 24337
subst 24332 22068 23408 24338 24336
* 17 64
= 23899 1
* 1 69
= 23908 59
refl 24342
law 24344
subst 24343 69 21771 23313 24345
* 13050 5
spec 23165 5 23166
* 70 5
= 23920 13050
refl 24349
law 24351
subst 24350 70 13050 13057 24352
= 1 23920
spec 23148 5 23175
subst 24354 24349 24340 24355 24352
subst 24341 24349 24347 24353 24356
subst 24341 24347 24342 24348 24357
subst 24341 24342 23408 24346 24358
= 24319 391
refl 83
law 24361
subst 24360 59 64 23141 24362
subst 24330 24340 23408 24359 24363
subst 24330 23408 22068 24339 24364
refl 24318
law 24366
subst 24329 83 22068 24365 24367
subst 24321 24322 502 24328 24368
spec 22463 59 22466
subst 24317 24318 502 24369 24370
gen 24371
gen 24372
gen 24373
gen 24374
mp 507 24315 24375
intro 24376
* 17 23051
s 24378
= 13454 24379
imp 24380 89
all 24381
imp 24382 89
s 59
* 6 24384
= 24385 493
spec 24381 24384 2367
s 64
* 198 24388
* 1 1
* 1 24390
s 24391
= 24389 24392
* 6 5
s 24394
* 17835 24395
= 24396 1
+ 24390 24391
+ 24390 24398
+ 24390 24399
+ 1 24400
+ 1 24401
+ 1 24402
+ 51 24403
+ 51 24404
* 198 198
* 198 24406
s 24407
* 6 6
* 6 24409
s 24410
= 1 24411
= 24411 1
+ 24404 51
+ 491 492
+ 491 24415
+ 491 24416
+ 5 24417
+ 5 24418
+ 5 24419
+ 51 24420
+ 24421 51
= 24422 1
+ 24403 51
+ 51 24424
+ 24420 51
+ 51 24426
= 24427 238
= 24426 1
+ 51 24402
+ 1 24430
spec 22585 24402 22587
+ 24402 51
+ 1 24433
+ 24419 51
+ 5 24435
= 24436 8
= 24435 1
+ 51 24401
+ 1 24439
spec 22585 24401 22587
+ 24401 51
+ 1 24442
+ 24418 51
+ 5 24444
= 24445 8
= 24444 1
+ 51 24400
+ 1 24448
spec 22585 24400 22587
+ 24400 51
+ 1 24451
+ 24417 51
+ 5 24453
= 24454 8
= 24453 1
+ 51 24399
+ 24390 24457
+ 491 238
+ 491 1
+ 51 24460
= 24459 24461
+ 23051 8
+ 23051 1
+ 5 24464
= 24463 24465
all 24466
spec 34 24390 2367
spec 24467 51 24468
spec 24462 24399 24469
+ 24399 51
+ 24390 24471
+ 24416 51
+ 491 24473
= 24474 24460
= 24473 1
+ 51 24398
+ 24390 24477
spec 24462 24398 24469
+ 24398 51
+ 24390 24480
+ 24415 51
+ 491 24482
= 24483 24460
= 24482 1
+ 51 24391
+ 24390 24486
spec 24462 24391 24469
+ 24391 51
+ 24390 24489
+ 492 51
+ 491 24491
= 24492 24460
+ 492 1
+ 1 492
= 24494 24495
spec 15 24391 2367
spec 24496 51 24497
refl 24490
law 24499
subst 24493 24489 24486 24498 24500
+ 24415 1
+ 491 24494
= 24502 24503
+ 23051 5
+ 24505 1
= 24506 24463
all 24507
spec 23 24390 2367
spec 24508 24391 24509
spec 24504 51 24510
subst 24485 24490 24487 24501 24511
subst 24485 24487 24477 24488 24512
refl 24481
law 24514
subst 24484 24480 24477 24513 24515
+ 24416 1
+ 491 24502
= 24517 24518
spec 24508 24398 24509
spec 24519 51 24520
subst 24476 24481 24478 24516 24521
subst 24476 24478 24457 24479 24522
refl 24472
law 24524
subst 24475 24471 24457 24523 24525
+ 24417 1
+ 491 24517
= 24527 24528
spec 24508 24399 24509
spec 24529 51 24530
subst 24456 24472 24458 24526 24531
subst 24456 24458 24448 24470 24532
refl 24452
law 24534
subst 24455 24451 24448 24533 24535
+ 24418 1
+ 5 24527
= 24537 24538
spec 22 24400 21108
spec 24539 51 24540
subst 24447 24452 24449 24536 24541
subst 24447 24449 24439 24450 24542
refl 24443
law 24544
subst 24446 24442 24439 24543 24545
+ 24419 1
+ 5 24537
= 24547 24548
spec 22 24401 21108
spec 24549 51 24550
subst 24438 24443 24440 24546 24551
subst 24438 24440 24430 24441 24552
refl 24434
law 24554
subst 24437 24433 24430 24553 24555
+ 24420 1
+ 5 24547
= 24557 24558
spec 22 24402 21108
spec 24559 51 24560
subst 24429 24434 24431 24556 24561
subst 24429 24431 24404 24432 24562
refl 24425
law 24564
subst 24428 24424 24404 24563 24565
+ 24421 1
+ 51 24557
= 24567 24568
spec 3725 24403 3726
spec 24569 51 24570
subst 24423 24425 24405 24566 24571
s 24404
= 1 24422
+ 24404 0
s 24575
+ 24421 0
s 24577
= 24578 198
add0 24404
law 24580
refl 24576
law 24582
subst 24579 24575 24404 24581 24583
addS 24404 0
law 24585
subst 24423 24576 24573 24584 24586
refl 24414
law 24588
subst 24574 24414 24573 24587 24589
= 24411 198
= 24410 1
+ 1 24390
+ 1 24593
+ 51 24594
* 238 24595
+ 5 491
+ 5 24597
+ 51 24598
* 3590 24599
= 24600 1
+ 1 24399
+ 24595 24602
+ 5 24416
+ 24599 24604
= 24605 1
+ 24594 24602
+ 51 24607
+ 24598 24604
+ 51 24609
= 24610 238
= 24609 1
+ 24593 24602
+ 1 24613
+ 24597 24604
+ 5 24615
= 24616 8
= 24615 1
+ 24390 24602
+ 1 24619
+ 491 24604
+ 5 24621
= 24622 8
+ 491 8
+ 5 24460
= 24624 24625
spec 24467 1 24468
spec 24626 24399 24627
refl 24620
law 24629
subst 24623 24619 24401 24628 24630
+ 24597 1
= 24632 24625
spec 22 24390 21108
spec 24633 24602 24634
subst 24618 24620 24402 24631 24635
refl 24614
law 24637
subst 24617 24613 24402 24636 24638
+ 24598 1
+ 5 24632
= 24640 24641
spec 22 24593 21108
spec 24642 24602 24643
subst 24612 24614 24403 24639 24644
refl 24608
law 24646
subst 24611 24607 24403 24645 24647
+ 24599 1
+ 51 24640
= 24649 24650
spec 3725 24594 3726
spec 24651 24602 24652
subst 24606 24608 24404 24648 24653
* 51 24595
* 1 24595
+ 24655 24656
* 51 24599
* 5 24599
+ 24658 24659
= 24660 1
+ 24595 24656
+ 24599 24659
= 24663 24649
= 24659 1
* 1 24594
+ 52 24666
* 5 24598
+ 10282 24668
= 24669 1
+ 1 24666
+ 5 24668
= 24672 8
= 24668 1
* 1 24593
+ 24390 24675
* 5 24597
+ 491 24677
= 24678 24460
* 5 8
+ 491 59
= 24680 24681
spec 73 1 21200
spec 24682 24390 24683
refl 24676
law 24685
subst 24679 24675 24398 24684 24686
spec 24682 24593 24683
subst 24674 24676 24399 24687 24688
refl 24671
law 24690
subst 24673 24666 24399 24689 24691
+ 1 24668
= 24669 24693
refl 24667
law 24695
subst 24694 52 1 10664 24696
subst 24670 24671 24602 24692 24697
spec 21214 24594 21215
subst 24665 24667 24602 24698 24699
refl 24662
law 24701
subst 24664 24656 24602 24700 24702
+ 1 24659
= 24660 24704
= 24658 1
* 51 24594
+ 3843 24707
* 51 24598
+ 3843 24709
= 24710 1
+ 51 24707
+ 51 24709
= 24713 238
= 24709 1
* 51 24593
+ 55 24716
* 51 24597
+ 239 24718
= 24719 1
+ 1 24716
+ 5 24718
= 24722 8
= 24718 1
* 51 24390
+ 55 24725
* 51 491
+ 239 24727
= 24728 1
+ 1 24725
+ 5 24727
= 24731 8
spec 56 24390 2367
refl 24730
law 24734
subst 24732 24725 24390 24733 24735
+ 1 24727
= 24728 24737
refl 24726
law 24739
subst 24738 55 1 21679 24740
subst 24729 24730 24593 24736 24741
spec 3864 1 3865
spec 3863 24390 24743
subst 24724 24726 24593 24742 24744
refl 24721
law 24746
subst 24723 24716 24593 24745 24747
+ 1 24718
= 24719 24749
refl 24717
law 24751
subst 24750 55 1 21679 24752
subst 24720 24721 24594 24748 24753
spec 3863 24593 24743
subst 24715 24717 24594 24754 24755
refl 24712
law 24757
subst 24714 24707 24594 24756 24758
+ 1 24709
= 24710 24760
refl 24708
law 24762
subst 24761 3843 51 3848 24763
subst 24711 24712 24595 24759 24764
spec 3860 24594 3866
subst 24706 24708 24595 24765 24766
refl 24657
law 24768
subst 24705 24655 24595 24767 24769
subst 24661 24662 24603 24703 24770
spec 3884 1 3885
spec 3883 24595 24772
subst 24601 24657 24603 24771 24773
subst 24601 24603 24404 24654 24774
* 238 24406
* 3590 24409
= 24777 3881
= 24409 1
* 238 238
* 3590 3590
= 24781 1
+ 238 24593
spec 3724 24593 23652
* 1 238
+ 3858 24785
* 51 3590
* 5 3590
+ 24787 24788
= 24789 1
+ 238 24785
+ 3590 24788
= 24792 3591
= 24788 1
+ 52 24390
+ 10282 491
+ 1 491
= 24796 24797
refl 24795
law 24799
subst 24798 52 1 10664 24800
spec 21214 1 21215
subst 24794 24795 24593 24801 24802
refl 24791
law 24804
subst 24793 24785 24593 24803 24805
+ 1 24788
= 24789 24807
= 24787 1
+ 3843 239
= 24810 1
+ 51 55
+ 51 239
= 24813 238
refl 24812
law 24815
subst 24814 55 1 21679 24816
+ 1 239
= 24810 24818
refl 3859
law 24820
subst 24819 3843 51 3848 24821
subst 24811 24812 238 24817 24822
spec 3860 1 3866
subst 24809 3859 238 24823 24824
refl 24786
law 24826
subst 24808 3858 238 24825 24827
subst 24790 24791 24783 24806 24828
spec 3883 238 24772
subst 24782 24786 24783 24829 24830
subst 24782 24783 24595 24784 24831
* 238 198
* 3590 6
= 24834 3881
refl 24833
law 24836
subst 24835 198 238 10579 24837
* 1 6
= 24409 24839
refl 24406
law 24841
subst 24840 198 238 10579 24842
subst 24779 24833 24780 24838 24843
subst 24779 24780 24595 24832 24844
refl 24776
law 24846
subst 24778 24406 24595 24845 24847
* 1 24409
= 24410 24849
refl 24407
law 24851
subst 24850 198 238 10579 24852
subst 24592 24776 24596 24848 24853
subst 24592 24596 24404 24775 24854
refl 24408
law 24856
subst 24591 24407 24404 24855 24857
subst 24413 24573 24414 24590 24858
subst 24413 24414 24405 24572 24859
subst 24412 24408 24405 24860 24857
+ 51 24593
* 3721 24862
+ 51 3590
+ 51 24597
* 24864 24865
= 24866 1
+ 1 24602
+ 51 24868
+ 24862 24869
+ 5 24604
+ 51 24871
+ 24865 24872
= 24873 1
+ 24593 24869
+ 51 24875
+ 24597 24872
+ 51 24877
= 24878 238
= 24877 1
+ 24390 24869
+ 1 24881
+ 491 24872
+ 5 24883
= 24884 8
= 24883 1
+ 24390 24868
+ 51 24887
+ 491 24871
+ 51 24889
= 24890 238
= 24889 1
spec 24626 24602 24627
subst 24892 24620 24402 24631 24893
refl 24888
law 24895
subst 24891 24887 24402 24894 24896
spec 24462 24868 24469
subst 24886 24888 24430 24897 24898
refl 24882
law 24900
subst 24885 24881 24430 24899 24901
spec 24633 24869 24634
subst 24880 24882 24431 24902 24903
subst 24880 24431 24404 24432 24904
refl 24876
law 24906
subst 24879 24875 24404 24905 24907
+ 24865 1
+ 51 24632
= 24909 24910
spec 3725 24593 3726
spec 24911 24869 24912
subst 24874 24876 24405 24908 24913
* 51 24862
* 238 24862
+ 24915 24916
* 51 24865
* 3590 24865
+ 24918 24919
= 24920 1
+ 24862 24916
+ 24865 24919
= 24923 24909
= 24919 1
+ 1 24398
+ 24862 24926
+ 5 24415
+ 24865 24928
= 24929 1
+ 24593 24926
+ 51 24931
+ 24597 24928
+ 51 24933
= 24934 238
= 24933 1
+ 24390 24926
+ 1 24937
+ 491 24928
+ 5 24939
= 24940 8
spec 24626 24398 24627
refl 24938
law 24943
subst 24941 24937 24602 24942 24944
spec 24633 24926 24634
subst 24936 24938 24868 24945 24946
refl 24932
law 24948
subst 24935 24931 24868 24947 24949
spec 24911 24926 24912
subst 24930 24932 24869 24950 24951
* 1 24862
+ 24915 24953
* 5 24865
+ 24918 24955
= 24956 1
+ 24862 24953
+ 24865 24955
= 24959 24909
= 24955 1
+ 52 24675
+ 10282 24677
= 24963 1
+ 1 24675
+ 5 24677
= 24966 8
refl 24965
law 24968
subst 24967 24675 24398 24684 24969
+ 1 24677
= 24963 24971
refl 24962
law 24973
subst 24972 52 1 10664 24974
subst 24964 24965 24926 24970 24975
spec 21214 24593 21215
subst 24961 24962 24926 24976 24977
refl 24958
law 24979
subst 24960 24953 24926 24978 24980
+ 1 24955
= 24956 24982
= 24918 1
+ 3843 24716
+ 3843 24718
= 24986 1
+ 51 24716
+ 51 24718
= 24989 238
refl 24988
law 24991
subst 24990 24716 24593 24745 24992
= 24986 24749
refl 24985
law 24995
subst 24994 3843 51 3848 24996
subst 24987 24988 24862 24993 24997
spec 3860 24593 3866
subst 24984 24985 24862 24998 24999
refl 24954
law 25001
subst 24983 24915 24862 25000 25002
subst 24957 24958 24927 24981 25003
spec 3883 24862 24772
subst 24925 24954 24927 25004 25005
subst 24925 24927 24869 24952 25006
refl 24922
law 25008
subst 24924 24916 24869 25007 25009
+ 1 24919
= 24920 25011
refl 24917
law 25013
subst 25012 24915 24862 25000 25014
subst 24921 24922 24870 25010 25015
* 24864 1
+ 55 3881
= 25017 25018
spec 3884 238 3885
spec 25019 24862 25020
subst 24867 24917 24870 25016 25021
subst 24867 24870 24405 24914 25022
* 198 1
s 25024
* 3721 25025
* 24864 24395
= 25027 25017
= 24395 1
+ 24593 51
+ 24597 51
= 25031 1
+ 51 24390
+ 1 25033
spec 22585 24390 22587
+ 24390 51
+ 1 25036
+ 491 51
+ 5 25038
= 25039 8
= 24460 24797
spec 15 24390 2367
spec 25041 51 25042
refl 25037
law 25044
subst 25040 25036 25033 25043 25045
spec 24633 51 24634
subst 25032 25037 25034 25046 25047
subst 25032 25034 24862 25035 25048
s 24593
= 1 25031
+ 24593 0
s 25052
+ 24597 0
s 25054
= 25055 198
add0 24593
law 25057
refl 25053
law 25059
subst 25056 25052 24593 25058 25060
addS 24593 0
law 25062
subst 25032 25053 25050 25061 25063
refl 25030
law 25065
subst 25051 25030 25050 25064 25066
= 24395 198
= 24394 1
* 238 1
* 3590 5
= 25071 1
+ 55 24390
+ 239 491
= 25074 24797
refl 25073
law 25076
subst 25075 55 1 21679 25077
spec 3883 1 24772
subst 25072 25073 24593 25078 25079
= 24394 64
refl 25024
law 25082
subst 25081 198 238 10579 25083
subst 25069 25070 24593 25080 25084
refl 25025
law 25086
subst 25068 25024 24593 25085 25087
subst 25029 25050 25030 25067 25088
subst 25029 25030 24862 25049 25089
refl 25026
law 25091
subst 25028 25025 24862 25090 25092
* 1 24395
= 24396 25094
s 198
= 17835 1
+ 238 51
+ 3590 51
= 25099 1
+ 51 10560
+ 51 9971
= 25102 238
refl 25101
law 25104
subst 25103 10560 238 10562 25105
spec 3724 51 23652
subst 25100 25101 3721 25106 25107
s 238
= 1 25099
+ 238 0
s 25111
+ 3590 0
s 25113
= 25114 198
add0 238
law 25116
refl 25112
law 25118
subst 25115 25111 238 25117 25119
addS 238 0
law 25121
subst 25100 25112 25109 25120 25122
refl 25098
law 25124
subst 25110 25098 25109 25123 25125
= 17835 198
refl 25096
law 25128
subst 25127 198 238 10579 25129
subst 25097 25109 25098 25126 25130
subst 25097 25098 3721 25108 25131
* 25096 25025
refl 25133
law 25134
subst 25095 25096 3721 25132 25135
subst 24397 25026 24863 25093 25136
subst 24397 24863 24405 25023 25137
subst 24397 24405 24408 24861 25138
subst 24393 198 5 13780 25139
mp 24386 24387 25140
intro 25141
mp 24383 2367 25142
intro 25143
gen 25144
mp 201 13773 25145
intro 25146
dne 25147
intro 25148
gen 25149
mp 499 24377 25150
intro 25151
spec 203 1 2367
mp 197 25153 13717
intro 25154
gen 25155
mp 490 25152 25156
intro 25157
imp 468 89
all 25159
= 19828 17
imp 25161 89
all 25162
imp 25163 89
imp 25164 89
imp 282 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
* 198 5
spec 452 25171 2367
spec 25170 17 25172
imp 292 89
all 25174
imp 25175 89
spec 25174 1 2367
imp 19835 292
* 532 1
+ 25179 5
= 25180 260
imp 25181 89
all 25182
imp 25183 89
imp 25184 89
imp 11460 25185
imp 25186 89
imp 25187 11469
all 25188
= 461 267
imp 25190 89
all 25191
imp 25192 89
imp 25193 89
imp 459 25194
imp 25195 89
imp 25196 11479
all 25197
all 25198
spec 481 117 2367
spec 25199 17 25200
spec 25189 5 25201
spec 25178 1 25202
mp 468 25203 2367
mp 477 25177 25204
intro 25205
mp 25176 2367 25206
intro 25207
gen 25208
mp 25160 25173 25209
intro 25210
dne 25211
gen 25212
gen 25213
gen 25214
mp 488 25158 25215
intro 25216
mp 467 2367 19962
intro 25218
dne 25219
mp 459 2367 25220
mp 465 2367 2367
intro 25222
intro 25223
mp 467 2367 25224
intro 25225
dne 25226
spec 612 1 2367
= 1 19975
subst 25229 461 132 2367 19983
subst 8558 461 470 19984 25230
mp 471 25228 25231
intro 25232
mp 614 2367 25233
intro 25234
gen 25235
mp 464 25227 25236
intro 25237
dne 25238
mp 474 25221 25239
intro 25240
intro 25241
gen 25242
gen 25243
gen 25244
gen 25245
mp 482 25217 25246
intro 25247
= 441 173
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 439 25253
imp 25254 89
imp 25255 89
all 25256
imp 25257 89
imp 451 25258
all 25259
= 13785 0
imp 25261 89
all 25262
imp 25263 89
imp 25264 89
imp 13784 25265
imp 25266 89
imp 25267 89
all 25268
imp 25269 89
ind 451
+ 58 0
= 25272 0
imp 25273 89
all 25274
imp 25275 89
imp 25276 89
imp 373 25277
imp 25278 89
spec 25268 0 2367
mp 373 2367 23617
* 198 0
+ 25282 0
= 25283 0
spec 25274 0 2367
* 6 0
+ 25286 0
= 25287 1
mul0 198
law 25289
add0 25282
law 25291
subst 25288 25282 0 25290 25292
mp 25284 25285 25293
intro 25294
mp 25276 25281 25295
intro 25296
mp 25279 25280 25297
intro 25298
mp 25270 25271 25299
+ 717 5
= 25301 254
imp 25302 89
all 25303
imp 25304 89
imp 25305 89
imp 13800 25306
imp 25307 89
imp 25308 89
all 25309
imp 25310 89
mp 445 2367 2367
intro 25312
intro 25313
mp 447 2367 25314
intro 25315
dne 25316
+ 20016 5
= 25318 707
imp 25319 89
all 25320
imp 25321 89
imp 25322 89
imp 13815 25323
imp 25324 89
imp 25325 89
all 25326
imp 25327 89
= 6 254
imp 25329 89
s 173
+ 25331 1
= 25332 707
imp 25333 89
all 25334
imp 25335 89
+ 717 173
= 25337 254
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
imp 25336 25342
imp 25343 89
spec 25326 6 2367
imp 9975 89
= 17136 5
imp 25347 89
all 25348
imp 25349 89
imp 25346 25350
imp 1929 25351
spec 215 6 2367
spec 25352 254 25353
mp 19175 25354 2367
mp 25330 25355 2367
mp 25336 2367 25356
+ 440 6
= 25358 173
spec 25339 1 2367
+ 714 173
= 25361 1
s 441
s 20006
= 25364 198
refl 25363
law 25366
subst 25365 441 17 2367 25367
addS 440 5
law 25369
subst 25362 25363 173 25368 25370
mp 25359 25360 25371
intro 25372
mp 25341 25357 25373
intro 25374
mp 25344 25345 25375
intro 25376
mp 25328 2367 25377
intro 25378
+ 717 0
= 25380 254
imp 25381 89
all 25382
imp 25383 89
imp 25384 89
imp 12849 25385
imp 25386 89
spec 25326 0 2367
spec 373 117 2367
mp 12849 2367 25389
* 254 198
+ 25391 0
= 25392 173
spec 25382 198 2367
+ 20420 0
= 25395 1
+ 440 254
= 20264 1
+ 64 1
+ 64 173
= 25399 25400
= 1 707
= 1 173
refl 6
law 25404
subst 25403 6 254 2367 25405
refl 254
law 25407
subst 25402 254 6 25406 25408
+ 58 6
refl 25410
law 25411
subst 25401 6 254 25409 25412
subst 25398 25358 173 25371 25413
mulS 254 1
law 25415
add0 25391
law 25417
subst 25396 25391 25397 25416 25418
subst 25396 25397 173 25414 25419
mp 25393 25394 25420
intro 25421
mp 25384 25390 25422
intro 25423
mp 25387 25388 25424
intro 25425
mp 25328 2367 25426
intro 25427
mp 25330 25379 25428
intro 25429
dne 25430
mp 25328 2367 25431
intro 25432
gen 25433
mp 444 25317 25434
intro 25435
dne 25436
intro 25437
mp 447 2367 20154
intro 25439
dne 25440
mp 439 25438 25441
mp 25311 2367 25442
intro 25443
gen 25444
mp 450 2367 25445
intro 25446
dne 25447
intro 25448
gen 25449
mp 25260 25300 25450
gen 25451
mp 453 25248 25452
intro 25453
= 8 254
imp 25455 89
all 25456
imp 25457 89
imp 25458 421
imp 382 25459
all 25460
imp 25461 425
imp 25462 89
imp 25463 89
imp 382 25464
imp 25465 89
imp 25466 89
all 25467
imp 25468 89
imp 433 25469
all 25470
imp 1095 421
imp 382 25472
all 25473
imp 25474 205
imp 25475 89
imp 25476 89
imp 382 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
ind 433
= 59 173
imp 25484 89
all 25485
imp 25486 89
imp 1095 25487
imp 382 25488
all 25489
imp 107 89
imp 25490 25491
imp 25492 89
imp 25493 89
imp 373 25494
imp 25495 89
spec 25480 198 2367
= 238 0
imp 25498 89
all 25499
imp 25500 89
spec 186 0 2367
spec 3972 1 3973
spec 3971 0 25503
mp 382 25504 2367
mp 1095 25505 2367
mp 25501 25502 25506
intro 25507
dne 25508
intro 25509
intro 25510
gen 25511
mp 25490 2367 25512
mp 107 25513 8443
intro 25514
mp 25493 25281 25515
intro 25516
mp 25496 25497 25517
intro 25518
mp 25482 25483 25519
= 8 707
imp 25521 89
all 25522
imp 25523 89
imp 25524 421
imp 382 25525
all 25526
imp 769 89
imp 25527 25528
imp 25529 89
imp 25530 89
imp 382 25531
imp 25532 89
imp 25533 89
all 25534
imp 25535 89
* 5 173
= 238 25537
imp 25538 89
all 25539
imp 25540 89
* 17 254
= 59 25542
imp 25543 89
all 25544
imp 25545 89
imp 25458 25546
imp 382 25547
all 25548
= 118 25537
imp 25550 89
all 25551
imp 25552 89
imp 25553 89
imp 25549 25554
imp 25555 89
imp 25556 89
imp 25541 25557
imp 25558 89
spec 25534 24839 2367
spec 389 1 2367
spec 388 6 25561
mp 382 25562 2367
spec 373 5 2367
mp 13737 25563 25564
mp 25541 2367 25565
imp 25403 89
= 70 117
imp 25568 89
all 25569
imp 25570 89
= 70 153
imp 25572 89
all 25573
imp 25574 89
imp 25571 25575
spec 402 1 2367
spec 401 5 25577
spec 25576 173 25578
imp 515 567
imp 382 25580
spec 25581 1 2367
mp 382 25582 2367
spec 404 17 22933
spec 214 173 20526
mp 25458 25585 2367
mp 25567 25586 2367
mp 439 25584 25587
mp 417 25583 25588
mp 421 25579 25589
mp 25546 2367 25590
intro 25591
= 64 25537
spec 25544 5 2367
= 13050 25542
subst 5855 1 173 2367 5863
* 1 254
= 440 25597
spec 66 173 2367
spec 25598 5 25599
subst 25595 173 1 25596 25600
mp 25593 25594 25601
intro 25602
mp 25546 2367 25603
intro 25604
mp 25567 25592 25605
intro 25606
dne 25607
intro 25608
intro 25609
gen 25610
mp 25549 2367 25611
= 8 25537
imp 25613 89
all 25614
imp 25615 89
spec 15707 1 15708
spec 8266 24839 25617
mp 126 25618 2367
spec 412 1 2367
spec 411 6 25620
mp 13737 25621 25564
mp 25616 25619 25622
mp 25553 25612 25623
intro 25624
mp 25556 25566 25625
intro 25626
mp 25559 25560 25627
intro 25628
intro 25629
mp 126 2367 2367
intro 25631
intro 25632
mp 426 2367 25633
intro 25634
dne 25635
mp 126 25630 25636
intro 25637
mp 424 2367 2367
intro 25639
intro 25640
mp 426 2367 25641
intro 25642
dne 25643
mp 424 25638 25644
intro 25645
mp 427 2367 2367
intro 25647
intro 25648
mp 429 2367 25649
intro 25650
dne 25651
mp 427 25646 25652
intro 25653
mp 429 2367 19141
intro 25655
dne 25656
mp 382 25654 25657
intro 25658
mp 430 25659 2367
mp 25536 2367 25660
intro 25661
gen 25662
mp 432 2367 25663
intro 25664
dne 25665
intro 25666
gen 25667
mp 25471 25520 25668
gen 25669
mp 435 25454 25670
intro 25671
= 118 10686
imp 25673 89
all 25674
imp 25675 89
imp 10695 126
imp 25676 25677
spec 8267 10282 8268
spec 25678 59 25679
= 5 10282
spec 4176 10282 4177
= 1 10284
refl 10282
law 25684
subst 25683 10282 5 10290 25685
mp 25681 25682 25686
mp 10650 25680 25687
= 10687 153
imp 25689 89
all 25690
imp 25691 89
imp 382 25692
imp 10038 25693
spec 10357 51 10368
spec 25694 1 25695
mp 10034 25696 10067
mp 382 25697 2367
mp 10705 25688 25698
intro 25699
gen 25700
gen 25701
mp 413 25672 25702
intro 25703
= 9950 9971
imp 25705 89
all 25706
imp 25707 89
= 15002 18
imp 25709 89
all 25710
imp 25711 89
imp 25712 8264
all 25713
spec 171 5 2367
spec 25714 1 25715
spec 169 51 25716
= 174 9971
imp 25718 89
all 25719
imp 25720 89
= 9950 173
imp 25722 89
all 25723
imp 25724 89
= 9964 254
imp 25726 89
all 25727
imp 25728 89
imp 1929 9968
imp 25729 25730
spec 10027 6 10028
spec 25731 10560 25732
= 9971 6
imp 9986 9968
spec 115 9971 2367
spec 25735 6 25736
subst 25403 6 3590 10001 25405
subst 9986 3590 6 25738 9982
mp 25734 25737 25739
mp 25725 25733 25740
= 7 9971
imp 25742 89
all 25743
imp 25744 89
imp 191 1929
imp 13438 25746
spec 9944 198 9946
spec 25747 10560 25748
mp 178 25749 2367
= 198 10560
spec 10557 10560 10558
subst 10563 10560 238 10562 10577
subst 10556 238 10560 25753 10579
mp 25751 25752 25754
mp 25745 25750 25755
mp 25721 25741 25756
mp 25708 25717 25757
intro 25758
gen 25759
gen 25760
mp 406 25704 25761
intro 25762
= 1157 500
imp 25764 89
all 25765
imp 25766 89
* 117 64
= 25768 69
spec 25765 64 2367
* 132 21771
= 25771 1
* 391 5
* 1155 17
= 25774 13050
refl 25773
law 25776
subst 25775 391 17 2367 25777
= 1 25774
spec 22464 1 22465
spec 21998 5 25780
subst 25779 25773 25768 25781 25777
subst 25772 25773 69 25778 25782
mp 25769 25770 25783
intro 25784
mp 25767 2367 25785
intro 25786
gen 25787
mp 394 2367 25788
intro 25789
dne 25790
intro 25791
gen 25792
gen 25793
gen 25794
mp 403 25763 25795
intro 25796
+ 3843 1
= 25798 69
imp 25799 89
all 25800
imp 25801 89
= 238 3843
imp 25803 89
all 25804
imp 25805 89
= 25798 5
imp 25807 89
all 25808
imp 25809 89
imp 25810 382
imp 25806 25811
spec 3972 3843 3973
spec 25812 59 25813
= 51 3843
= 51 1
imp 25816 382
spec 115 51 2367
spec 25817 3843 25818
= 1 3843
refl 3843
law 25821
subst 25820 3843 51 3848 25822
mp 25815 25819 25823
mp 25806 25814 25824
= 25798 153
imp 25826 89
all 25827
imp 25828 89
imp 382 25829
imp 641 25830
= 20722 1155
imp 25832 89
all 25833
imp 25834 89
imp 113 25835
imp 511 25836
all 25837
spec 20737 5 20738
spec 25838 51 25839
spec 25831 1 25840
mp 378 25841 2367
mp 382 25842 2367
mp 25802 25825 25843
intro 25844
intro 25845
gen 25846
gen 25847
mp 390 25797 25848
intro 25849
gen 13743
mp 374 25850 25851
intro 25852
= 51 230
imp 25854 89
all 25855
imp 25856 89
imp 25857 89
imp 228 25858
imp 25859 89
= 51 269
imp 25861 89
all 25862
imp 25863 89
imp 25864 89
imp 266 25865
imp 25866 89
+ 14086 3574
s 25868
+ 25869 1
= 25870 302
imp 25871 89
all 25872
imp 25873 89
+ 307 25868
= 51 25875
imp 25876 89
all 25877
imp 25878 89
imp 25879 89
imp 25874 25880
imp 25881 89
+ 17 4654
s 25883
+ 25884 1
= 25885 321
imp 25886 89
all 25887
imp 25888 89
+ 326 25883
= 283 25890
imp 25891 89
all 25892
imp 25893 89
imp 25894 89
imp 25889 25895
imp 25896 89
imp 25897 89
imp 25882 25898
imp 25899 89
imp 292 25900
imp 25867 25901
imp 259 25902
all 25903
all 25904
all 25905
imp 25860 344
imp 25907 89
imp 25908 89
imp 25906 25909
imp 25910 89
imp 25911 89
imp 253 25912
imp 25913 89
imp 25914 89
imp 25860 25915
imp 25916 89
imp 25917 89
all 25918
imp 25919 89
imp 25920 89
all 25921
imp 25922 89
imp 25923 89
all 25924
imp 25925 89
spec 365 51 2367
s 3843
= 222 25928
imp 25929 89
all 25930
imp 25931 89
* 1 25928
+ 25933 51
= 51 25934
imp 25935 89
all 25936
imp 25937 89
imp 25938 89
imp 25932 25939
imp 25940 89
* 254 51
s 25942
= 174 25943
imp 25944 89
all 25945
imp 25946 89
* 1 25943
+ 25948 17
= 51 25949
imp 25950 89
all 25951
imp 25952 89
imp 25953 89
imp 25947 25954
imp 25955 89
s 4945
+ 25957 1
* 300 51
s 25959
= 25958 25960
imp 25961 89
all 25962
imp 25963 89
* 1 25960
+ 25965 4945
= 51 25966
imp 25967 89
all 25968
imp 25969 89
imp 25970 89
imp 25964 25971
imp 25972 89
s 4866
+ 25974 1
= 25975 321
imp 25976 89
all 25977
imp 25978 89
+ 326 4866
= 283 25980
imp 25981 89
all 25982
imp 25983 89
imp 25984 89
imp 25979 25985
imp 25986 89
imp 25987 89
imp 25973 25988
imp 25989 89
imp 292 25990
imp 25956 25991
imp 259 25992
all 25993
all 25994
all 25995
imp 25941 344
imp 25997 89
imp 25998 89
imp 25996 25999
imp 26000 89
imp 26001 89
imp 253 26002
imp 26003 89
imp 26004 89
imp 25941 26005
imp 26006 89
imp 26007 89
all 26008
imp 26009 89
imp 26010 89
all 26011
imp 26012 89
spec 25924 51 2367
= 0 246
imp 26015 89
all 26016
imp 26017 89
imp 26018 89
imp 244 26019
imp 26020 89
= 0 285
imp 26022 89
all 26023
imp 26024 89
imp 26025 89
imp 282 26026
imp 26027 89
+ 2316 1129
s 26029
+ 26030 1
= 26031 25960
imp 26032 89
all 26033
imp 26034 89
+ 25965 26029
= 51 26036
imp 26037 89
all 26038
imp 26039 89
imp 26040 89
imp 26035 26041
imp 26042 89
+ 17 1574
s 26044
+ 26045 1
= 26046 321
imp 26047 89
all 26048
imp 26049 89
+ 326 26044
= 0 26051
imp 26052 89
all 26053
imp 26054 89
imp 26055 89
imp 26050 26056
imp 26057 89
imp 26058 89
imp 26043 26059
imp 26060 89
imp 26028 26061
imp 25956 26062
imp 259 26063
all 26064
all 26065
all 26066
imp 26021 89
imp 25941 26068
imp 26069 89
imp 26070 89
imp 26067 26071
imp 26072 89
imp 26073 89
imp 26021 26074
imp 26075 89
imp 26076 89
imp 25941 26077
imp 26078 89
imp 26079 89
all 26080
imp 26081 89
spec 26011 0 2367
= 238 25928
imp 26084 89
all 26085
imp 26086 89
+ 25933 0
= 0 26088
imp 26089 89
all 26090
imp 26091 89
imp 26092 89
imp 26087 26093
imp 26094 89
= 7 25943
imp 26096 89
all 26097
imp 26098 89
+ 25948 5
= 0 26100
imp 26101 89
all 26102
imp 26103 89
imp 26104 89
imp 26099 26105
imp 26106 89
s 1712
+ 26108 1
= 26109 25960
imp 26110 89
all 26111
imp 26112 89
+ 25965 1712
= 51 26114
imp 26115 89
all 26116
imp 26117 89
imp 26118 89
imp 26113 26119
imp 26120 89
s 1718
+ 26122 1
= 26123 25960
imp 26124 89
all 26125
imp 26126 89
+ 25965 1718
= 0 26128
imp 26129 89
all 26130
imp 26131 89
imp 26132 89
imp 26127 26133
imp 26134 89
imp 26135 89
imp 26121 26136
imp 26137 89
imp 26107 26138
imp 25956 26139
imp 259 26140
all 26141
all 26142
all 26143
imp 26095 89
imp 25941 26145
imp 26146 89
imp 26147 89
imp 26144 26148
imp 26149 89
imp 26150 89
imp 26095 26151
imp 26152 89
imp 26153 89
imp 25941 26154
imp 26155 89
spec 26080 51 2367
+ 221 0
= 26158 25928
spec 25930 0 2367
= 26158 1
= 1 25928
= 25928 1
= 25928 198
refl 25928
law 26165
subst 26164 3843 51 3848 26166
subst 26163 221 3583 3655 26167
subst 26162 25928 3583 26168 26166
= 26158 10565
refl 26158
law 26171
subst 26170 221 3583 3655 26172
subst 26161 3759 3583 3763 26173
subst 26161 3583 25928 26169 26174
mp 26159 26160 26175
intro 26176
mp 25932 2367 26177
* 0 25928
+ 26179 51
= 51 26180
spec 25936 0 2367
= 1 26180
= 26180 1
+ 0 51
spec 3 51 2367
= 26180 10560
= 26179 1
* 0 3583
spec 49 3583 2367
= 26179 48
refl 26179
law 26192
subst 26191 25928 3583 26168 26193
subst 26188 26189 0 26190 26194
refl 26180
law 26196
subst 26187 26179 0 26195 26197
subst 26184 26185 51 26186 26198
subst 26183 26180 51 26199 26197
mp 26181 26182 26200
intro 26201
mp 25938 26178 26202
intro 26203
mp 25941 2367 26204
= 3583 25928
spec 26085 51 2367
mp 26206 26207 26169
intro 26208
mp 26087 2367 26209
+ 26179 0
= 0 26211
spec 26090 0 2367
= 1 26211
= 26211 1
+ 0 0
add0 0
law 26217
= 26211 10565
refl 26211
law 26220
subst 26219 26179 0 26195 26221
subst 26215 26216 0 26218 26222
subst 26214 26211 0 26223 26221
mp 26212 26213 26224
intro 26225
mp 26092 26210 26226
intro 26227
mp 26095 2367 26228
= 255 117
imp 26230 89
all 26231
imp 26232 89
spec 186 17 2367
= 708 0
imp 26235 89
all 26236
imp 26237 89
imp 102 9941
imp 26238 26239
spec 12183 0 12184
spec 26240 17 26241
mp 259 26242 2367
mp 12857 26243 12861
mp 26233 26234 26244
intro 26245
dne 26246
intro 26247
intro 26248
intro 26249
gen 26250
gen 26251
gen 26252
mp 26144 2367 26253
mp 26095 26205 26228
intro 26255
mp 26147 26254 26256
intro 26257
mp 26150 26229 26258
intro 26259
mp 26153 26205 26260
intro 26261
mp 26156 26157 26262
intro 26263
mp 26082 26083 26264
intro 26265
mp 26013 26014 26266
intro 26267
mp 25926 25927 26268
intro 26269
gen 26270
gen 26271
mp 369 25853 26272
intro 26273
spec 9944 1 9946
spec 10550 5 26275
spec 19551 1 19552
mp 113 26277 2367
mp 192 26278 2367
mp 191 26276 26279
mp 209 26280 2367
mp 14464 14465 26281
intro 26282
dne 26283
intro 26284
intro 26285
gen 26286
gen 26287
mp 220 26274 26288
intro 26289
mp 197 25153 2367
= 708 117
imp 26292 89
all 26293
imp 26294 89
spec 26293 1 2367
+ 707 5
= 26297 1
= 1 138
refl 140
law 26300
subst 26299 140 17 2367 26301
subst 1332 17 140 26302 4467
= 26297 133
+ 51 14026
+ 117 198
+ 132 6
= 1 26307
= 26307 1
+ 117 238
+ 132 3590
= 26311 1
+ 51 118
+ 51 10045
= 26314 238
spec 14308 1 14309
refl 26313
law 26317
subst 26315 118 14026 26316 26318
+ 132 238
+ 51 133
= 26320 26321
spec 21537 51 21538
spec 26322 1 26323
subst 26312 26313 26305 26319 26324
= 26307 133
refl 26306
law 26327
subst 26326 198 238 10579 26328
subst 26309 26310 26305 26325 26329
subst 26308 26306 26305 26330 26328
+ 21289 5
= 26332 1
+ 21289 1
= 26334 26321
spec 3725 117 3726
spec 26335 1 26336
subst 26333 26313 26305 26319 26337
= 26297 13
refl 255
law 26340
subst 26339 254 10598 22129 26341
subst 26298 10599 26305 26338 26342
subst 26298 26305 26306 26331 26343
subst 26304 198 5 13780 26344
subst 26298 140 17 26303 26345
mp 10545 26296 26346
intro 26347
mp 26295 2367 26348
intro 26349
gen 26350
mp 201 26291 26351
intro 26352
dne 26353
mp 10548 2367 26354
intro 26355
= 117 118
subst 26357 0 1 13715 14704
subst 5871 25 5 2367 26358
mp 37 2367 26359
intro 26360
dne 26361
mp 10548 2367 26362
intro 26363
mp 197 26356 26364
intro 26365
dne 26366
mp 10548 2367 26367
intro 26368
gen 26369
mp 112 2367 26370
intro 26371
dne 26372
intro 26373
intro 26374
gen 26375
gen 26376
mp 216 26290 26377
intro 26378
imp 191 89
= 8 173
imp 26381 89
all 26382
imp 26383 89
imp 26380 26384
all 26385
imp 211 26386
all 26387
imp 102 89
imp 26389 1095
all 26390
ind 211
mp 102 2367 4530
intro 26393
dne 26394
intro 26395
gen 26396
mp 26391 26392 26397
= 25 254
imp 26399 89
all 26400
imp 26401 89
spec 180 1 2367
spec 179 17 26403
imp 25528 515
spec 26405 1 2367
imp 769 13410
spec 180 17 2367
spec 26407 1 26408
mp 126 26409 2367
subst 9941 198 5 13780 26410
mp 10548 2367 26411
intro 26412
mp 425 26406 26413
mp 417 26404 26414
subst 25524 198 5 13780 26415
mp 26402 2367 26416
intro 26417
gen 26418
mp 201 26291 26419
intro 26420
dne 26421
mp 26384 2367 26422
intro 26423
spec 102 6 2367
subst 25458 0 1 13715 26425
mp 26384 2367 26426
intro 26427
mp 197 26424 26428
intro 26429
dne 26430
intro 26431
gen 26432
intro 26433
gen 26434
mp 26388 26398 26435
mp 212 26379 26436
intro 26437
= 198 0
imp 26439 89
= 6 198
imp 26441 89
all 26442
imp 26443 89
imp 26440 26444
imp 203 26445
all 26446
imp 13694 89
= 0 198
imp 26449 89
all 26450
imp 26451 89
imp 26448 26452
ind 203
mp 13694 2367 3991
intro 26455
dne 26456
intro 26457
mp 26453 26454 26458
= 198 198
spec 26442 1 2367
refl 198
law 26462
mp 26460 26461 26463
intro 26464
intro 26465
intro 26466
gen 26467
mp 26447 26459 26468
mp 204 26438 26469
intro 26470
mp 191 26276 2367
spec 114 5 10661
subst 1359 5 1 2367 3236
mp 5855 26473 26474
mp 209 26472 26475
mp 14464 14465 26476
intro 26477
intro 26478
gen 26479
gen 26480
mp 195 26471 26481
intro 26482
nz 1
law 26484
+ 5 198
= 26486 9987
+ 1 6
= 26488 10565
= 6 0
imp 26489 26490
+ 1 173
= 26492 13
= 173 5
imp 26493 26494
all 26495
spec 46 198 2367
spec 26496 0 26497
spec 26491 5 26498
+ 17 6
= 26500 1
subst 23632 5 9987 14815 2367
+ 17 3590
= 26503 1
+ 17 238
= 26505 23640
spec 21385 51 21386
spec 26506 1 26507
subst 26504 3723 23629 23639 26508
= 26500 25
refl 26486
law 26511
subst 26510 198 238 10579 26512
subst 26501 22584 23629 26509 26513
subst 26501 23629 7 23650 26514
subst 26501 7 9987 26502 26515
mp 26487 26499 26516
mp 26439 26485 26517
mp 89 2367 26518
intro 26519
gen 26520
mp 184 2367 26521
intro 26522
dne 26523
intro 26524
gen 26525
mp 187 26483 26526
intro 26527
spec 13436 1 2367
+ 254 5
= 26530 198
subst 1359 5 25 14677 3236
= 26530 1
+ 51 42
s 25
s 140
= 1 26536
= 26536 1
+ 42 51
+ 1214 51
= 26540 1
+ 1 10531
spec 22585 17 22587
+ 1 9949
+ 5 9959
= 26545 8
refl 26544
law 26547
subst 26546 9949 10531 24016 26548
= 14466 21383
spec 22 17 21108
spec 26550 51 26551
subst 26541 26544 26542 26549 26552
subst 26541 26542 26534 26543 26553
s 42
= 1 26540
+ 42 0
s 26557
+ 1214 0
s 26559
= 26560 198
add0 42
law 26562
refl 26558
law 26564
subst 26561 26557 42 26563 26565
addS 42 0
law 26567
subst 26541 26558 26555 26566 26568
refl 26539
law 26570
subst 26556 26539 26555 26569 26571
= 26536 198
refl 26535
law 26574
subst 26573 25 42 14029 26575
subst 26538 26555 26539 26572 26576
subst 26538 26539 26534 26554 26577
subst 26537 26535 26534 26578 26575
+ 10598 5
= 26580 1
+ 51 140
= 26582 238
refl 23640
law 26584
subst 26583 25 42 14029 26585
= 10599 26313
spec 3725 17 3726
spec 26587 1 26588
subst 26581 23640 26534 26586 26589
= 26530 13
refl 174
law 26592
subst 26591 173 10531 24029 26593
subst 26533 10536 26534 26590 26594
subst 26533 26534 26535 26579 26595
subst 26531 25 5 26532 26596
mp 175 26529 26597
intro 26598
mp 13438 2367 26599
intro 26600
gen 26601
mp 112 2367 26602
intro 26603
dne 26604
intro 26605
gen 26606
gen 26607
mp 181 26528 26608
intro 26609
spec 135 1 2367
+ 118 5
= 26612 18
= 15002 118
= 10045 117
imp 26614 26615
= 10054 8
= 10053 5
imp 26617 26618
all 26619
spec 40 118 2367
spec 26620 17 26621
spec 26616 5 26622
+ 10045 17
= 26624 1
+ 1 1214
+ 138 5
= 1 26627
= 26627 1
+ 1128 5
= 26630 1
+ 5 14026
spec 32 117 21401
+ 17 10045
= 26634 25
refl 21383
law 26636
subst 26635 118 14026 26316 26637
+ 17 133
= 14475 26639
spec 21066 117 21067
spec 26640 1 26641
subst 26631 21383 26632 26638 26642
subst 26631 26632 26626 26633 26643
= 26627 13
refl 164
law 26646
subst 26645 140 1214 14310 26647
subst 26629 14466 26626 26644 26648
subst 26628 164 26626 26649 26647
+ 14026 5
+ 14361 17
= 26652 1
+ 1 140
+ 5 138
= 26655 8
refl 26654
law 26657
subst 26656 140 1214 14310 26658
+ 14361 1
= 26660 14985
spec 22 117 21108
spec 26661 5 26662
subst 26653 26654 26626 26659 26663
= 26624 42
refl 26612
law 26666
subst 26665 118 14026 26316 26667
subst 26625 26651 26626 26664 26668
subst 26625 26626 164 26650 26669
subst 26625 164 18 2367 26670
mp 26613 26623 26671
mp 119 26611 26672
intro 26673
mp 137 2367 26674
intro 26675
gen 26676
mp 167 2367 26677
intro 26678
dne 26679
intro 26680
gen 26681
gen 26682
gen 26683
mp 172 26610 26684
intro 26685
* 283 117
+ 26687 1
= 26688 151
imp 26689 89
all 26690
imp 26691 89
* 260 132
+ 26693 1
= 26694 26687
imp 26695 89
all 26696
imp 26697 89
+ 21747 1157
+ 26687 26699
= 26700 151
spec 26696 26699 2367
+ 21772 64
+ 26693 26703
= 26704 13054
= 1 14586
refl 623
law 26707
subst 26706 623 132 2367 26708
subst 2214 132 623 26709 8892
* 14586 5
+ 21772 26711
+ 26693 26712
* 14586 1
= 26713 26714
= 1 10045
refl 118
law 26717
subst 26716 118 17 2367 26718
subst 1332 17 118 26719 4467
= 26713 1
+ 21747 21881
+ 13610 26722
+ 64 26723
* 623 118
* 14586 10045
= 1 26726
= 26726 1
* 14368 14026
+ 17 260
* 26730 14361
= 26731 1
+ 64 21747
+ 13610 21881
+ 26733 26734
+ 21771 21772
* 132 260
+ 1574 26737
+ 26736 26738
= 26739 1
+ 21747 26734
+ 64 26741
+ 21772 26738
+ 21771 26743
= 26744 21790
+ 21772 14980
+ 1574 23085
= 26746 26747
spec 24073 13610 24074
spec 26748 21881 26749
refl 26742
law 26751
subst 26745 26741 26723 26750 26752
+ 26736 1
+ 21771 23085
= 26754 26755
spec 21901 21747 21902
spec 26756 26734 26757
subst 26740 26742 26724 26753 26758
* 5 14026
* 283 14026
+ 26760 26761
* 17 14361
* 260 14361
+ 26763 26764
= 26765 1
+ 26733 26761
+ 26736 26764
= 26768 26754
= 26764 1
+ 1132 26687
+ 4944 26693
= 26772 1
+ 13610 26687
+ 1574 26693
= 26775 14980
spec 15011 117 15012
refl 26774
law 26778
subst 26776 26687 21881 26777 26779
+ 1 26693
= 26772 26781
refl 26771
law 26783
subst 26782 1132 13610 15013 26784
subst 26773 26774 26734 26780 26785
* 260 8
+ 4944 4457
= 26787 26788
spec 15631 1 15632
spec 26789 117 26790
subst 26770 26771 26734 26786 26791
refl 26767
law 26793
subst 26769 26761 26734 26792 26794
+ 1 26764
= 26765 26796
= 26763 1
+ 59 21747
+ 69 21772
= 26800 23895
refl 26799
law 26802
subst 26801 59 64 23141 26803
spec 10306 1 10307
spec 72 117 26805
subst 26798 26799 26733 26804 26806
refl 26762
law 26808
subst 26797 26760 26733 26807 26809
subst 26766 26767 26735 26795 26810
* 26730 1
+ 70 4457
= 26812 26813
* 140 1
+ 391 59
= 26815 26816
all 26817
spec 80 5 2367
spec 26818 283 26819
spec 26814 14026 26820
subst 26732 26762 26735 26811 26821
subst 26732 26735 26724 26759 26822
* 14368 118
* 26730 10045
= 26825 26812
refl 26824
law 26827
subst 26826 118 14026 26316 26828
* 1 10045
= 26726 26830
spec 14097 5 14098
refl 26725
law 26833
subst 26831 623 14368 26832 26834
subst 26728 26824 26729 26829 26835
subst 26728 26729 26724 26823 26836
subst 26727 26725 26724 26837 26834
+ 13610 21747
+ 64 26839
+ 21881 26840
+ 1574 21772
+ 21771 26842
+ 26737 26843
= 26844 1
+ 21881 26839
+ 64 26846
+ 26737 26842
+ 21771 26848
= 26849 21790
= 26848 1
+ 21881 21747
+ 13610 26852
+ 26737 21772
+ 1574 26854
= 26855 14980
+ 26737 1
+ 1 26737
= 26857 26858
spec 15 21881 2367
spec 26859 21747 26860
refl 26853
law 26862
subst 26856 26852 26722 26861 26863
+ 26737 14980
+ 1574 26857
= 26865 26866
* 283 267
+ 26868 8
+ 26868 1
+ 5 26870
= 26869 26871
all 26872
spec 34 21881 2367
spec 26873 13610 26874
spec 26867 21747 26875
subst 26851 26853 26723 26864 26876
refl 26847
law 26878
subst 26850 26846 26723 26877 26879
+ 26737 21790
+ 21771 26857
= 26881 26882
spec 26873 64 26874
spec 26883 26839 26884
subst 26845 26847 26724 26880 26885
* 623 1
+ 21747 26887
+ 21881 26888
+ 26737 26712
= 26890 26857
= 26712 1
+ 64 13610
+ 21747 26893
+ 21771 1574
+ 21772 26895
= 26896 1
+ 21747 13610
+ 64 26898
+ 21772 1574
+ 21771 26900
= 26901 21790
spec 23896 13610 23897
refl 26899
law 26904
subst 26902 26898 26839 26903 26905
+ 21772 21790
= 26907 26755
spec 24073 64 24074
spec 26908 13610 26909
subst 26897 26899 26840 26906 26910
= 26712 23085
= 26711 1
* 14368 1
* 26730 5
= 26915 1
+ 59 1132
+ 69 4944
= 26918 1
+ 64 1132
+ 21771 4944
= 26921 21790
refl 26920
law 26923
subst 26922 1132 13610 15013 26924
= 26918 15600
refl 26917
law 26927
subst 26926 59 64 23141 26928
subst 26919 26920 26893 26925 26929
spec 26814 1 26820
subst 26916 26917 26893 26930 26931
= 26711 64
refl 26887
law 26934
subst 26933 623 14368 26832 26935
subst 26913 26914 26893 26932 26936
refl 26888
law 26938
subst 26912 26887 26893 26937 26939
subst 26892 26894 26840 26911 26940
refl 26889
law 26942
subst 26891 26888 26840 26941 26943
+ 1 26712
= 26713 26945
+ 26687 26888
refl 26947
law 26948
subst 26946 26687 21881 26777 26949
subst 26721 26889 26841 26944 26950
subst 26721 26841 26724 26886 26951
subst 26721 26724 26725 26838 26952
subst 26715 118 17 26720 26953
subst 26705 623 132 26710 26954
mp 26701 26702 26955
intro 26956
mp 26698 2367 26957
intro 26958
gen 26959
mp 121 2367 26960
intro 26961
dne 26962
mp 26692 2367 26963
intro 26964
gen 26965
mp 136 2367 26966
intro 26967
dne 26968
intro 26969
intro 26970
gen 26971
gen 26972
gen 26973
gen 26974
mp 163 26686 26975
intro 26976
+ 283 117
+ 26978 1
= 26979 138
imp 26980 89
all 26981
imp 26982 89
+ 260 132
+ 26984 1
= 26985 26978
imp 26986 89
all 26987
imp 26988 89
+ 26978 8
= 26990 138
spec 26987 8 2367
+ 26984 18
= 26993 14026
= 26993 14587
= 26993 1
+ 5 14935
+ 1 26997
+ 623 118
+ 14586 10045
= 1 27000
= 27000 1
+ 14368 14026
+ 26730 14361
= 27004 1
+ 1 14935
+ 5 27006
spec 32 14935 21401
+ 283 14026
+ 5 27009
+ 260 14361
+ 17 27011
= 27012 25
= 27011 1
+ 1 26978
+ 5 26984
= 27016 8
spec 14097 117 14098
refl 27015
law 27019
subst 27017 26978 14935 27018 27020
+ 267 8
+ 5 4069
= 27022 27023
all 27024
spec 34 283 2367
spec 27025 1 27026
spec 13984 117 27027
subst 27014 27015 27006 27021 27028
refl 27010
law 27030
subst 27013 27009 27006 27029 27031
+ 26730 1
+ 17 3963
= 27033 27034
spec 21066 283 21067
spec 27035 14026 27036
subst 27005 27010 27007 27032 27037
subst 27005 27007 26998 27008 27038
+ 14368 118
+ 26730 10045
= 27041 27033
refl 27040
law 27043
subst 27042 118 14026 26316 27044
+ 1 10045
= 27000 27046
refl 26999
law 27048
subst 27047 623 14368 26832 27049
subst 27002 27040 27003 27045 27050
subst 27002 27003 26998 27039 27051
subst 27001 26999 26998 27052 27049
+ 14935 13
+ 14945 14441
= 27055 1
+ 1 14368
+ 117 27057
+ 5 26730
+ 132 27059
= 27060 1
+ 117 14368
+ 1 27062
+ 132 26730
+ 5 27064
= 27065 8
+ 132 25
= 27067 26639
spec 21537 5 21538
spec 27068 283 27069
refl 27063
law 27071
subst 27066 27062 26997 27070 27072
spec 14986 14368 21545
subst 27061 27063 26998 27073 27074
+ 283 13
+ 117 27076
+ 260 14441
+ 132 27078
= 27079 133
= 27078 1
+ 1 623
+ 5 14586
= 27083 8
refl 27082
law 27085
subst 27084 623 14368 26832 27086
spec 13984 5 27027
subst 27081 27082 27057 27087 27088
refl 27077
law 27090
subst 27080 27076 27057 27089 27091
+ 14945 1
+ 132 3963
= 27093 27094
= 15378 21534
all 27096
spec 23 117 2367
spec 27097 283 27098
spec 27095 13 27099
subst 27056 27077 27058 27092 27100
subst 27056 27058 26998 27075 27101
+ 14935 8
+ 14945 18
= 27104 27093
refl 27103
law 27106
subst 27105 8 13 15333 27107
+ 1 18
= 26993 27109
refl 26990
law 27111
subst 27110 26978 14935 27018 27112
subst 26996 27103 27054 27108 27113
subst 26996 27054 26998 27102 27114
subst 26996 26998 26999 27053 27115
subst 26995 118 17 26720 27116
subst 26994 623 132 26710 27117
mp 26991 26992 27118
intro 27119
mp 26989 2367 27120
intro 27121
gen 27122
mp 121 2367 27123
intro 27124
dne 27125
mp 26983 2367 27126
intro 27127
gen 27128
mp 136 2367 27129
intro 27130
dne 27131
intro 27132
intro 27133
gen 27134
gen 27135
gen 27136
gen 27137
mp 150 26977 27138
intro 27139
= 14984 17
spec 3956 8 2367
+ 283 18
= 27143 1
= 27143 13
= 1 10053
subst 27146 10045 117 2367 18810
subst 4191 117 10045 27147 4437
+ 1 14361
+ 10053 5
= 1 27150
= 27150 1
+ 14487 5
= 27153 1
+ 5 13546
spec 32 132 21401
+ 17 623
= 27157 25
spec 13973 1 13974
refl 14985
law 27160
subst 27158 133 13546 27159 27161
+ 17 3344
= 14488 27163
spec 21066 132 21067
spec 27164 1 27165
subst 27154 14985 27155 27162 27166
subst 27154 27155 27149 27156 27167
= 27150 13
spec 13973 5 13974
refl 15002
law 27171
subst 27169 10045 14361 27170 27172
subst 27152 26660 27149 27168 27173
subst 27151 15002 27149 27174 27172
+ 132 13
+ 283 14441
= 27177 1
+ 5 10053
= 27179 8
refl 27046
law 27181
subst 27180 10045 14361 27170 27182
spec 13985 1 13986
spec 21536 5 27184
subst 27178 27046 27149 27183 27185
= 27143 3344
refl 14984
law 27188
subst 27187 8 13 15333 27189
subst 27144 27176 27149 27186 27190
subst 27144 27149 15002 27175 27191
subst 27145 10045 117 27148 27192
subst 27144 118 17 26720 27193
mp 27141 27142 27194
intro 27195
mp 3958 2367 27196
intro 27197
gen 27198
mp 121 2367 27199
intro 27200
dne 27201
mp 8264 2367 27202
intro 27203
gen 27204
mp 121 2367 27205
intro 27206
dne 27207
intro 27208
intro 27209
gen 27210
gen 27211
gen 27212
mp 131 27140 27213
intro 27214
= 9987 1
spec 111 0 2367
= 9989 1
subst 27218 5 1 2367 9993
mp 27216 27217 27219
intro 27220
intro 27221
gen 27222
gen 27223
mp 116 27215 27224
intro 27225
= 10560 198
spec 105 51 2367
= 1 6
subst 27229 198 238 10579 26463
subst 10564 238 198 27230 10562
mp 27227 27228 27231
intro 27232
gen 27233
mp 108 27226 27234
intro 27235
spec 100 1 2367
mp 3 27237 13146
intro 27238
gen 27239
mp 103 27236 27240
intro 27241
= 10565 1
spec 95 0 2367
mp 27243 27244 10569
intro 27245
gen 27246
mp 98 27242 27247
intro 27248
* 1 0
= 27250 0
spec 90 0 2367
mul0 1
law 27253
mp 27251 27252 27254
intro 27255
gen 27256
mp 93 27249 27257
intro 27258
* 69 198
* 5 198
* 17 27261
= 27260 27262
imp 84 27263
all 27264
* 59 0
* 5 27250
= 27266 27267
ind 84
* 69 0
= 27270 1
= 12692 70
= 1 12700
refl 27250
law 27274
subst 27273 27250 0 27254 27275
refl 12700
law 27277
subst 27272 0 27250 27276 27278
= 1 12692
mul0 5
law 27281
subst 27280 12700 0 27282 27278
subst 3982 12700 27267 27279 27283
mul0 59
law 27285
subst 27271 0 27267 27284 27286
mp 27268 27269 27287
* 500 6
= 27289 1
+ 82 69
* 500 5
+ 27292 500
= 27293 1
+ 83 69
+ 24319 500
= 27296 1
+ 59 5
* 17 27298
+ 69 17
* 117 27300
= 27301 391
* 17 6
= 1 27303
mulS 5 1
law 27305
refl 27261
law 27307
subst 27304 27261 27298 27306 27308
refl 27299
law 27310
subst 27302 27298 27261 27309 27311
= 1 27301
* 117 1252
+ 24319 391
= 27314 27315
spec 21966 59 21967
spec 27316 5 27317
subst 27313 27299 27295 27318 27311
subst 27297 27299 27262 27312 27319
= 27293 23437
refl 27291
law 27322
subst 27321 82 83 2367 27323
subst 27294 27295 27262 27320 27324
mulS 69 1
law 27326
subst 27290 27291 27262 27325 27327
intro 27328
gen 27329
mp 27265 27288 27330
gen 27331
gen 27332
mp 87 27259 27333
intro 27334
* 1187 5
= 27336 1
* 1 18
* 5 1187
= 27339 1
+ 13050 64
+ 21747 21771
= 27342 1
+ 70 64
+ 153 21771
= 27345 12884
spec 66 1 2367
spec 65 5 27347
refl 27344
law 27349
subst 27346 64 59 27348 27350
+ 1 21771
= 27342 27352
spec 65 17 27347
refl 27341
law 27355
subst 27353 13050 70 27354 27356
subst 27343 27344 77 27351 27357
* 5 118
+ 21747 59
= 27359 27360
spec 73 17 21200
spec 27361 5 27362
subst 27340 27341 77 27358 27363
* 1187 1
* 1 1187
= 27365 27366
spec 66 18 2367
spec 27367 1 27368
subst 27337 27338 77 27364 27369
gen 27370
gen 27371
gen 27372
mp 81 27335 27373
intro 27374
* 17 26486
* 17 198
+ 69 27377
= 27376 27378
imp 72 27379
all 27380
* 5 10565
+ 59 12700
= 27382 27383
ind 72
* 17 9987
= 27386 1
= 69 1
+ 59 0
+ 69 0
= 27390 1252
refl 27389
law 27392
subst 27391 0 12700 27283 27393
= 1 27390
add0 59
law 27396
subst 27395 27389 59 27397 27393
subst 27388 27389 27383 27394 27398
= 27386 70
refl 27382
law 27401
subst 27400 10565 1 10569 27402
subst 27387 59 27383 27399 27403
mp 27384 27385 27404
* 117 26500
= 27406 1
* 17 9
s 18
* 117 27409
= 27410 1
+ 68 17
* 117 18
+ 27413 117
= 27414 1
+ 71 17
+ 500 153
+ 27417 117
= 27418 1
+ 70 17
+ 69 27420
+ 153 117
+ 500 27422
= 27423 1273
* 117 6
= 1 27425
mulS 17 1
law 27427
refl 27377
law 27429
subst 27426 27377 27420 27428 27430
refl 27421
law 27432
subst 27424 27420 27377 27431 27433
+ 27417 1
+ 500 12884
= 27435 27436
+ 13203 1
+ 1304 8
= 27438 27439
all 27440
spec 23 69 2367
spec 27441 70 27442
spec 27437 17 27443
subst 27419 27421 27378 27434 27444
= 27414 14026
refl 27412
law 27447
subst 27446 68 71 2367 27448
subst 27415 27416 27378 27445 27449
mulS 17 8
law 27451
subst 27411 27412 27378 27450 27452
= 27406 391
addS 5 1
law 27455
refl 27376
law 27457
subst 27454 26486 9 27456 27458
subst 27407 27408 27378 27453 27459
intro 27460
gen 27461
mp 27381 27405 27462
gen 27463
gen 27464
mp 75 27375 27465
intro 27466
= 27261 25171
imp 65 27468
all 27469
= 27250 48
ind 65
= 12700 1
= 1 13149
spec 49 1 2367
refl 48
law 27476
subst 27474 48 0 27475 27477
subst 27473 0 48 27478 27254
mp 27471 27472 27479
= 27303 1
= 27300 1
+ 64 5
* 6 17
= 1 27484
spec 62 1 2367
spec 61 5 27486
refl 25171
law 27488
subst 27485 25171 27483 27487 27489
= 27300 42
refl 27298
law 27492
subst 27491 59 64 2367 27493
subst 27482 27483 25171 27490 27494
subst 27481 27298 25171 27495 27306
intro 27496
gen 27497
mp 27470 27480 27498
gen 27499
mp 67 27467 27500
intro 27501
* 6 198
+ 27261 198
= 27503 27504
imp 61 27505
all 27506
+ 27250 0
= 25282 27508
ind 61
= 25286 1
+ 12700 0
= 1 27512
add0 27250
law 27514
refl 27508
law 27516
subst 27513 27508 27250 27515 27517
subst 3982 27250 27508 27518 27276
subst 27511 0 27508 27519 25290
mp 27509 27510 27520
* 173 6
= 27522 1
+ 13451 173
= 27524 1
+ 60 6
+ 69 5
+ 27527 173
= 27528 1
+ 60 5
s 27530
+ 27527 17
s 27532
= 27533 1
+ 27298 1
s 27535
+ 27300 5
s 27537
= 27538 1
+ 27298 198
+ 27300 6
= 27541 26488
refl 27540
law 27543
subst 27542 27298 27261 27309 27544
= 1 27541
addS 27298 1
law 27547
subst 27546 27540 27536 27548 27544
subst 27539 27540 27504 27545 27549
= 27533 198
+ 27527 1
+ 1252 5
= 27552 27553
+ 594 1
+ 1273 5
= 27555 27556
all 27557
spec 29 59 2367
spec 27558 1 27559
spec 27554 5 27560
refl 27531
law 27562
subst 27551 27530 27535 27561 27563
subst 27534 27536 27504 27550 27564
addS 60 5
law 27566
subst 27529 27531 27504 27565 27567
= 27524 26492
subst 27569 58 60 2367 25412
subst 27525 27526 27504 27568 27570
mulS 6 1
law 27572
subst 27523 25410 27504 27571 27573
intro 27574
gen 27575
mp 27507 27521 27576
gen 27577
mp 63 27502 27578
intro 27579
* 51 198
= 27581 198
imp 56 27582
all 27583
* 51 0
= 27585 0
ind 56
mul0 51
law 27588
mp 27586 27587 27589
* 51 6
= 27591 1
+ 55 51
+ 239 51
= 27594 1
+ 55 0
s 27596
+ 239 0
s 27598
= 27599 1
s 55
= 240 198
refl 27601
law 27603
subst 27602 55 1 2367 27604
= 27599 198
add0 55
law 27607
refl 27597
law 27609
subst 27606 27596 55 27608 27610
subst 27600 27601 198 27605 27611
addS 55 0
law 27613
subst 27595 27597 198 27612 27614
mulS 51 1
law 27616
subst 27592 27593 198 27615 27617
intro 27618
gen 27619
mp 27584 27590 27620
mp 57 27580 27621
intro 27622
= 10282 1
+ 27250 1
+ 12700 5
= 27626 1
= 27626 13
refl 27625
law 27629
subst 27628 27250 0 27254 27630
subst 27627 2 1 13146 27631
mulS 1 0
law 27633
subst 27624 27625 1 27632 27634
gen 27635
mp 54 27623 27636
intro 27637
* 0 198
= 27639 0
imp 49 27640
all 27641
* 0 0
= 27643 0
ind 49
mul0 0
law 27646
mp 27644 27645 27647
* 0 6
= 27649 1
+ 48 0
+ 13149 0
= 27652 1
add0 48
law 27654
subst 27653 48 0 2367 27655
mulS 0 1
law 27657
subst 27650 27651 0 27656 27658
intro 27659
gen 27660
mp 27642 27648 27661
mp 50 27638 27662
intro 27663
= 118 25
imp 27665 20005
= 133 8
imp 27667 5551
all 27668
spec 40 17 2367
spec 27669 5 27670
spec 27666 1 27671
= 1214 1
spec 14 5 10561
subst 27673 13 8 27674 2367
subst 14684 42 8 27675 14029
mp 36 27672 27676
intro 27677
gen 27678
gen 27679
gen 27680
mp 47 27664 27681
intro 27682
+ 17 198
= 27684 26486
imp 27685 37
imp 38 27686
all 27687
= 9987 10565
imp 27689 109
ind 38
subst 27218 10565 1 10569 2367
subst 1320 9987 1 27692 14815
intro 27693
mp 27690 27691 27694
= 26535 9
inj 25 8
law 27697
+ 117 6
= 27699 1
subst 27700 26486 9 27456 2367
= 1 27699
addS 17 1
law 27703
refl 27684
law 27705
subst 27702 27684 26535 27704 27706
subst 26538 27684 9 27701 27707
mp 27696 27698 27708
mp 36 2367 27709
intro 27710
intro 27711
gen 27712
mp 27688 27695 27713
gen 27714
gen 27715
mp 41 27683 27716
intro 27717
+ 117 18
= 27719 1
+ 1187 5
= 27721 1
+ 14441 1
= 1204 21817
spec 21066 17 21067
spec 27724 1 27725
= 27721 13
refl 19
law 27728
subst 27727 18 14441 14447 27729
subst 27722 27723 31 27726 27730
= 1 27721
+ 1187 1
= 27733 21816
spec 15004 5 15005
spec 27734 1 27735
subst 27732 19 20 27736 27729
subst 27720 19 31 27731 27737
gen 27738
gen 27739
gen 27740
mp 35 27718 27741
intro 27742
+ 17 13
+ 140 17
= 1 27745
spec 15004 1 15005
spec 21065 5 27747
refl 26
law 27749
subst 27746 26 27744 27748 27750
= 27719 118
refl 20
law 27753
subst 27752 8 13 15333 27754
subst 27720 27744 26 27751 27755
subst 27722 20 26 27756 27736
gen 27757
gen 27758
gen 27759
mp 30 27743 27760
intro 27761
+ 18 198
+ 17 26486
= 27763 27764
imp 21 27765
all 27766
+ 8 0
+ 5 10565
= 27768 27769
ind 21
+ 18 0
= 27772 1
= 18 25
= 1 9987
refl 10565
law 27776
subst 27775 10565 1 10569 27777
subst 27774 1 10565 27778 14817
add0 8
law 27780
subst 27773 8 27769 27779 27781
mp 27770 27771 27782
+ 1187 6
= 27784 1
s 19
s 27721
= 27787 1
s 20
s 27719
= 27790 1
+ 17 9
+ 117 27409
= 27793 118
= 1 26500
subst 27795 26486 9 27456 26512
refl 27792
law 27797
subst 27794 9 26486 27796 27798
= 1 27793
addS 17 8
law 27801
subst 27800 27792 27789 27802 27798
subst 27791 27792 27764 27799 27803
= 27787 198
refl 27786
law 27806
subst 27805 19 20 2367 27807
subst 27788 27789 27764 27804 27808
addS 18 1
law 27810
subst 27785 27786 27764 27809 27811
intro 27812
gen 27813
mp 27767 27783 27814
gen 27815
gen 27816
mp 24 27762 27817
intro 27818
= 26486 23624
imp 14 27820
all 27821
= 10565 2
ind 14
= 1 15368
refl 2
law 27826
subst 27825 2 1 13146 27827
subst 27216 1 2 27828 10569
mp 27823 27824 27829
= 27409 1
s 13
= 1 23627
spec 11 1 2367
spec 10 5 27834
subst 27833 23624 27832 27835 23656
= 27409 198
refl 9
law 27838
subst 27837 8 13 2367 27839
subst 27831 27832 23624 27836 27840
subst 26501 9 23624 27841 27456
intro 27842
gen 27843
mp 27822 27830 27844
gen 27845
mp 16 27819 27846
intro 27847
+ 6 198
s 26486
= 27849 27850
imp 10 27851
all 27852
+ 198 0
= 27854 10566
ind 10
+ 6 0
= 27857 1
subst 26441 1 10565 27778 26463
add0 198
law 27860
subst 27858 198 10566 27859 27861
mp 27855 27856 27862
+ 173 6
= 27864 1
s 7
s 23630
= 27867 1
s 9
s 27409
= 27870 198
refl 27869
law 27872
subst 27871 9 26486 27796 27873
= 27867 198
refl 27866
law 27876
subst 27875 7 9 2367 27877
subst 27868 27869 27850 27874 27878
addS 6 1
law 27880
subst 27865 27866 27850 27879 27881
intro 27882
gen 27883
mp 27853 27863 27884
gen 27885
mp 12 27848 27886
intro 27887
+ 0 198
= 27889 198
imp 3 27890
all 27891
= 26216 0
ind 3
mp 27893 27894 26218
+ 0 6
= 27896 1
s 2
s 15368
= 27899 198
refl 27898
law 27901
subst 27900 2 1 2367 27902
addS 0 1
law 27904
subst 27897 27898 198 27903 27905
intro 27906
gen 27907
mp 27892 27895 27908
mp 4 27888 27909"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n2) + n13) = n3) → False)) → False) → (((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n4) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n2) * n14))) + n5)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n7) + n17) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n3) * n14))) + n7)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n3) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n17) + n20) = n4) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)) → False)) → False) → False)) → False) → ((((((∀ n20 : Nat, ((((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) → False)) → False) → (((∀ n20 : Nat, ((n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n20 : Nat, ((n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n17 : Nat, ((((Nat.succ n9) + n17) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n4) * n14))) + n9)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n4) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n11 = n5)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((n9 * n13) + n11) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = n7)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n9) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n9) → False)) → False) → (((∀ n13 : Nat, ((((n9 * n13) + n12) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n12) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ n2)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) → False)) → False) → (((∀ n14 : Nat, ((n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n11 : Nat, ((((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + n5)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n3) = n5) → (((n0 = (Nat.succ (Nat.succ 0))) → ((n2 = 0) → False)) → False))))))))))))) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n2) + n13) = n3)) → ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n4)) → ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n5) + n17) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n2) * n14))) + n5)))) ∧ ((∃ n17 : Nat, (((Nat.succ n6) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n6)))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n7) + n17) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n3) * n14))) + n7)))) ∧ ((∃ n17 : Nat, (((Nat.succ n8) + n17) = (Nat.succ ((Nat.succ n3) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n3) * n16))) + n8)))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ (((∃ n17 : Nat, (((Nat.succ 0) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + 0)))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n17) + n20) = n4)) → (((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ ((Nat.succ n17) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ n17) * n14))) + n18)))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ n17) * n16))) + n19)))) → (((∃ n20 : Nat, (((Nat.succ ((n18 * n0) + (n1 * n19))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n14)))) ∧ (∃ n20 : Nat, (n13 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n14))) + ((n18 * n0) + (n1 * n19)))))) ∧ ((∃ n20 : Nat, (((Nat.succ (n18 + (n19 * n0))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n20 : Nat, (n15 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 + (n19 * n0))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ n9) + n17) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n4) * n14))) + n9)))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n4) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n4) * n16))) + n10)))))))))))) → ((((n9 = 0) → (n11 = n5)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n9)) ∧ (∃ n13 : Nat, (((n9 * n13) + n11) = n5))))) → ((((n9 = 0) → (n12 = n7)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n9)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n9)) ∧ (∃ n13 : Nat, (((n9 * n13) + n12) = n7))))) → (∃ n13 : Nat, (((Nat.succ n11) + n13) = n12))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n3) + n11) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n2) * n8))) + n3)))) ∧ ((∃ n11 : Nat, (((Nat.succ n4) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n4)))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ n2))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ n11) * n8))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n13)))) → (((∃ n14 : Nat, (((Nat.succ ((n12 * n0) + (n1 * n13))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n8)))) ∧ (∃ n14 : Nat, (n7 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n8))) + ((n12 * n0) + (n1 * n13)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + (n13 * n0))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + (n13 * n0))))))))))))) ∧ (((∃ n11 : Nat, (((Nat.succ n5) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n8))) + n5)))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n10))) + n6)))))))))))) → ((((Nat.succ (Nat.succ 0)) * n3) = n5) → ((n0 = (Nat.succ (Nat.succ 0))) ∧ (n2 = 0)))))))))))))))) :=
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
