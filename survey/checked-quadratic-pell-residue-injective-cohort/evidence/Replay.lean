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
+ 212 3
= 213 57
imp 214 9
all 215
imp 216 9
+ 57 3
* 2 209
= 218 219
imp 220 9
all 221
imp 222 9
* 5 24
+ 57 224
* 5 3
+ 75 226
= 225 227
imp 228 9
all 229
imp 230 9
imp 231 9
all 232
imp 233 9
= 43 2
= 212 1
= 57 0
= 50 2
imp 238 9
imp 237 239
imp 240 9
imp 241 9
imp 236 242
imp 243 9
imp 244 9
imp 235 245
imp 246 9
imp 247 9
v n15
= 42 249
imp 250 9
all 251
imp 252 9
v n18
* 31 254
v n17
* 256 24
+ 255 257
s 258
+ 259 3
= 260 94
imp 261 9
all 262
imp 263 9
+ 99 258
= 57 265
imp 266 9
all 267
imp 268 9
imp 269 9
imp 264 270
imp 271 9
* 24 254
+ 31 273
s 274
+ 275 3
= 276 113
imp 277 9
all 278
imp 279 9
+ 118 274
= 75 281
imp 282 9
all 283
imp 284 9
imp 285 9
imp 280 286
imp 287 9
imp 288 9
imp 272 289
imp 290 9
imp 84 291
imp 66 292
imp 253 293
all 294
all 295
all 296
s 43
+ 298 3
s 85
* 300 5
s 301
= 299 302
imp 303 9
all 304
imp 305 9
* 3 302
+ 307 43
= 13 308
imp 309 9
all 310
imp 311 9
imp 312 9
imp 306 313
imp 314 9
s 209
+ 316 3
* 300 24
s 318
= 317 319
imp 320 9
all 321
imp 322 9
* 3 319
+ 324 209
= 31 325
imp 326 9
all 327
imp 328 9
imp 329 9
imp 323 330
imp 331 9
imp 332 9
imp 315 333
imp 334 9
imp 335 9
imp 297 336
imp 337 9
imp 338 9
imp 40 339
imp 340 9
imp 341 9
imp 22 342
imp 343 9
imp 344 9
all 345
imp 346 9
imp 347 9
all 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 353 9
all 354
imp 355 9
v n14
= 42 357
imp 358 9
all 359
imp 360 9
imp 361 293
all 362
all 363
all 364
s 212
+ 366 3
s 87
* 368 5
s 369
= 367 370
imp 371 9
all 372
imp 373 9
* 3 370
+ 375 212
= 13 376
imp 377 9
all 378
imp 379 9
imp 380 9
imp 374 381
imp 382 9
+ 138 3
* 368 24
s 385
= 384 386
imp 387 9
all 388
imp 389 9
* 3 386
+ 391 57
= 31 392
imp 393 9
all 394
imp 395 9
imp 396 9
imp 390 397
imp 398 9
imp 399 9
imp 383 400
imp 401 9
imp 402 9
imp 365 403
imp 404 9
imp 405 9
imp 40 406
imp 407 9
imp 408 9
imp 22 409
imp 410 9
imp 411 9
all 412
imp 413 9
imp 414 9
all 415
imp 416 9
imp 417 9
all 418
imp 419 9
imp 420 9
all 421
imp 422 9
v n16
= 42 424
imp 425 9
all 426
imp 427 9
imp 428 293
all 429
all 430
all 431
v n13
s 433
* 434 5
s 435
= 137 436
imp 437 9
all 438
imp 439 9
* 3 436
+ 441 50
= 13 442
imp 443 9
all 444
imp 445 9
imp 446 9
imp 440 447
imp 448 9
* 434 24
s 450
= 155 451
imp 452 9
all 453
imp 454 9
* 3 451
+ 456 75
= 31 457
imp 458 9
all 459
imp 460 9
imp 461 9
imp 455 462
imp 463 9
imp 464 9
imp 449 465
imp 466 9
imp 467 9
imp 432 468
imp 469 9
imp 470 9
imp 40 471
imp 472 9
imp 473 9
imp 22 474
imp 475 9
imp 476 9
all 477
imp 478 9
imp 479 9
all 480
imp 481 9
imp 482 9
all 483
imp 484 9
imp 485 9
all 486
imp 487 9
= 57 50
imp 488 489
imp 423 490
imp 356 491
imp 248 492
imp 234 493
imp 223 494
imp 217 495
imp 211 496
imp 207 497
all 498
all 499
all 500
all 501
all 502
all 503
all 504
all 505
all 506
all 507
all 508
= 213 219
imp 510 9
all 511
imp 512 9
= 57 2
= 50 0
imp 515 9
imp 514 516
imp 517 9
imp 240 518
imp 519 9
imp 236 520
imp 235 521
imp 522 492
imp 234 523
imp 223 524
imp 513 525
imp 211 526
imp 207 527
all 528
all 529
all 530
all 531
all 532
all 533
all 534
all 535
all 536
all 537
all 538
= 23 212
imp 540 9
all 541
imp 542 9
= 213 209
imp 544 9
all 545
imp 546 9
s 2
s 548
* 549 209
= 218 550
imp 551 9
all 552
imp 553 9
+ 75 224
+ 57 226
= 555 556
imp 557 9
all 558
imp 559 9
imp 560 9
all 561
imp 562 9
= 50 57
imp 564 9
+ 50 57
* 549 212
= 566 567
imp 565 568
imp 488 569
imp 423 570
imp 356 571
imp 563 572
imp 554 573
imp 547 574
imp 543 575
imp 211 576
imp 207 577
all 578
all 579
all 580
all 581
all 582
all 583
all 584
all 585
all 586
all 587
all 588
imp 589 9
imp 539 590
imp 591 9
imp 592 9
imp 509 593
imp 594 9
imp 595 9
imp 203 596
imp 597 9"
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
imp 4023 89
imp 3720 4024
imp 4025 89
imp 4026 89
imp 3691 4027
imp 4028 89
hyp
mp 1083 4030 4030
mp 3691 4030 4030
mp 3720 4030 4030
mp 4023 4033 4030
intro 4034
mp 4026 4032 4035
intro 4036
mp 4029 4031 4037
intro 4038
intro 4039
imp 3553 89
v n21
* 17 4042
* 3164 5
+ 4043 4044
s 4045
+ 4046 1
= 4047 302
imp 4048 89
all 4049
imp 4050 89
+ 307 4045
= 267 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
* 5 4042
+ 17 4060
s 4061
+ 4062 1
= 4063 321
imp 4064 89
all 4065
imp 4066 89
+ 326 4061
= 283 4068
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
imp 4067 4073
imp 4074 89
imp 4075 89
imp 4059 4076
imp 4077 89
imp 292 4078
imp 276 4079
imp 893 4080
all 4081
all 4082
all 4083
imp 4084 975
imp 4085 89
imp 4086 89
imp 253 4087
imp 4088 89
imp 4089 89
imp 237 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
v n22
* 17 4110
* 4042 5
+ 4111 4112
s 4113
+ 4114 1
= 4115 302
imp 4116 89
all 4117
imp 4118 89
+ 307 4113
= 267 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
* 5 4110
+ 17 4128
s 4129
+ 4130 1
= 4131 321
imp 4132 89
all 4133
imp 4134 89
+ 326 4129
= 283 4136
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 4135 4141
imp 4142 89
imp 4143 89
imp 4127 4144
imp 4145 89
imp 292 4146
imp 276 4147
imp 893 4148
all 4149
all 4150
all 4151
imp 4152 975
imp 4153 89
imp 4154 89
imp 253 4155
imp 4156 89
imp 4157 89
imp 237 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
v n23
* 17 4179
+ 4180 897
s 4181
+ 4182 1
= 4183 302
imp 4184 89
all 4185
imp 4186 89
+ 307 4181
= 267 4188
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
imp 4187 4193
imp 4194 89
* 5 4179
+ 17 4196
s 4197
+ 4198 1
= 4199 321
imp 4200 89
all 4201
imp 4202 89
+ 326 4197
= 283 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 4211 89
imp 4195 4212
imp 4213 89
imp 292 4214
imp 276 4215
imp 893 4216
all 4217
all 4218
all 4219
imp 4220 975
imp 4221 89
imp 4222 89
imp 253 4223
imp 4224 89
imp 4225 89
imp 237 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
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
all 4246
spec 1082 896 4030
spec 4247 889 4248
spec 4178 1 4249
+ 295 293
* 3858 889
= 4251 4252
+ 293 889
* 3858 896
= 4254 4255
= 118 2186
imp 4257 89
all 4258
+ 117 889
+ 4260 1
+ 2186 889
= 4261 4262
imp 4263 89
all 4264
imp 4265 89
+ 132 5
+ 4267 1
* 221 1206
+ 4269 5
= 4268 4270
imp 4271 89
all 4272
imp 4273 89
= 133 4269
imp 4275 89
all 4276
imp 4277 89
imp 4274 4278
+ 623 1
= 4280 18
imp 4281 89
all 4282
imp 4283 89
+ 283 1
= 4285 17
imp 4286 89
all 4287
imp 4288 89
imp 4284 4289
all 4290
* 221 896
spec 171 17 4030
spec 4291 4292 4293
spec 4279 293 4294
+ 2186 2186
+ 4296 1
= 4297 4262
imp 4298 89
all 4299
imp 4300 89
= 4261 4296
imp 4302 89
all 4303
imp 4304 89
+ 132 896
+ 4306 1
+ 4269 4269
= 4307 4308
imp 4309 89
all 4310
imp 4311 89
+ 4308 1
= 4313 5
imp 4314 89
all 4315
imp 4316 89
= 4307 5
imp 4318 89
all 4319
imp 4320 89
imp 4317 4321
imp 4312 4322
+ 4292 293
+ 283 894
+ 4325 1
= 4326 17
imp 4327 89
all 4328
imp 4329 89
= 4326 5
imp 4331 89
all 4332
imp 4333 89
imp 113 4334
imp 4330 4335
all 4336
+ 4292 4292
+ 17 293
spec 130 4339 4030
spec 4337 4338 4340
spec 4323 4324 4341
= 4339 4338
= 4260 1
imp 4344 4321
spec 115 4339 4030
spec 4345 4338 4346
+ 293 17
+ 889 117
= 4349 1
* 3858 894
= 4351 1
+ 896 896
+ 896 4353
+ 896 4354
= 1 4296
= 4296 1
+ 4353 4353
+ 894 894
+ 4359 1
+ 894 1
+ 894 4361
= 4360 4362
+ 1206 5
+ 4364 1
+ 1206 8
= 4365 4366
all 4367
spec 23 896 4030
spec 4368 896 4369
spec 4363 4353 4370
+ 4353 4292
+ 4359 2186
= 4373 4360
= 2186 1
+ 51 51
* 4376 896
* 4376 894
= 4378 1
* 51 896
+ 4380 4380
* 51 894
+ 4382 4382
= 4383 1
+ 896 4380
+ 894 4382
= 4386 4361
spec 56 896 4030
refl 4385
law 4389
subst 4387 4380 896 4388 4390
+ 1 4382
= 4383 4392
refl 4381
law 4394
subst 4393 4380 896 4388 4395
subst 4384 4385 4353 4391 4396
* 4376 1
+ 55 55
= 4398 4399
+ 51 5
* 4401 1
+ 55 59
= 4402 4403
all 4404
spec 80 51 4030
spec 4405 51 4406
spec 4400 896 4407
subst 4379 4381 4353 4397 4408
* 1 894
= 2186 4410
= 1 4376
= 4376 1
+ 51 0
s 4414
= 4415 198
add0 51
law 4417
refl 4415
law 4419
subst 4416 4414 51 4418 4420
addS 51 0
law 4422
subst 4413 4415 221 4421 4423
refl 4376
law 4425
subst 4412 4376 221 4424 4426
refl 4292
law 4428
subst 4411 221 4376 4427 4429
subst 4375 4377 4353 4409 4430
refl 4372
law 4432
subst 4374 4292 4353 4431 4433
+ 1 2186
= 4296 4435
refl 4338
law 4437
subst 4436 4292 4353 4431 4438
subst 4357 4372 4358 4434 4439
subst 4357 4358 4355 4371 4440
subst 4356 4338 4355 4441 4438
+ 51 4376
+ 51 4443
* 4444 896
* 4444 894
= 4446 1
* 4443 896
+ 4380 4448
* 4443 894
+ 4382 4450
= 4451 1
+ 896 4448
+ 894 4450
= 4454 4361
= 4450 1
+ 4380 4377
+ 4382 4378
= 4458 1
+ 896 4377
+ 894 4378
= 4461 4361
refl 4460
law 4463
subst 4462 4377 4353 4409 4464
+ 1 4378
= 4458 4466
refl 4457
law 4468
subst 4467 4380 896 4388 4469
subst 4459 4460 4354 4465 4470
* 4443 1
+ 55 4398
= 4472 4473
spec 4405 4376 4406
spec 4474 896 4475
subst 4456 4457 4354 4471 4476
refl 4453
law 4478
subst 4455 4448 4354 4477 4479
+ 1 4450
= 4451 4481
refl 4449
law 4483
subst 4482 4380 896 4388 4484
subst 4452 4453 4355 4480 4485
* 4444 1
+ 55 4472
= 4487 4488
spec 4405 4443 4406
spec 4489 896 4490
subst 4447 4449 4355 4486 4491
= 4351 4410
= 3858 1
+ 4443 51
= 4495 1
+ 4376 51
+ 51 4497
= 4498 238
+ 4376 1
+ 51 238
= 4500 4501
+ 4401 1
+ 51 8
= 4503 4504
all 4505
spec 23 51 4030
spec 4506 51 4507
spec 4502 51 4508
refl 4498
law 4510
subst 4499 4497 4443 4509 4511
+ 4443 1
+ 51 4500
= 4513 4514
spec 4506 4376 4507
spec 4515 51 4516
subst 4496 4498 4444 4512 4517
s 4443
= 1 4495
+ 4443 0
s 4521
= 4522 198
add0 4443
law 4524
refl 4522
law 4526
subst 4523 4521 4443 4525 4527
addS 4443 0
law 4529
subst 4496 4522 4519 4528 4530
refl 4495
law 4532
subst 4520 4495 4519 4531 4533
= 3858 198
= 3857 1
s 4376
= 1 4497
= 4497 1
+ 4376 0
s 4540
= 4541 198
add0 4376
law 4543
refl 4541
law 4545
subst 4542 4540 4376 4544 4546
addS 4376 0
law 4548
subst 4539 4541 4537 4547 4549
refl 4497
law 4551
subst 4538 4497 4537 4550 4552
= 3857 198
refl 3857
law 4555
subst 4554 221 4376 4427 4556
subst 4536 4537 4497 4553 4557
subst 4536 4497 4443 4509 4558
refl 3858
law 4560
subst 4535 3857 4443 4559 4561
subst 4494 4519 4495 4534 4562
subst 4494 4495 4444 4518 4563
refl 4255
law 4565
subst 4493 3858 4444 4564 4566
subst 4352 4445 4355 4492 4567
subst 4352 4355 4338 4442 4568
subst 4350 4255 4338 4569 4030
= 1 4349
+ 1 889
= 3428 4572
spec 15 293 4030
spec 4573 17 4574
refl 4348
law 4576
subst 4571 4348 4339 4575 4577
subst 4344 4348 4338 4570 4578
mp 4343 4347 4579
mp 4305 4342 4580
+ 4262 1
= 4582 4262
imp 4583 89
all 4584
imp 4585 89
+ 4269 896
= 4313 4587
imp 4588 89
all 4589
imp 4590 89
+ 4587 1
= 4592 5
imp 4593 89
all 4594
imp 4595 89
imp 4596 4317
imp 4591 4597
* 221 1204
+ 4599 4599
+ 4600 1
= 4601 17
imp 4602 89
all 4603
imp 4604 89
= 4601 5
imp 4606 89
all 4607
imp 4608 89
imp 113 4609
imp 4605 4610
all 4611
spec 130 4338 4030
spec 4612 4324 4613
spec 4598 4324 4614
+ 2186 1
= 4616 889
imp 4617 89
all 4618
imp 4619 89
= 4616 2186
imp 4621 89
all 4622
imp 4623 89
+ 4269 1
= 4625 4269
imp 4626 89
all 4627
imp 4628 89
= 4625 5
imp 4630 89
all 4631
imp 4632 89
= 4313 4270
imp 4634 89
all 4635
imp 4636 89
imp 4633 4637
imp 4629 4638
+ 4599 1
= 4640 4599
imp 4641 89
all 4642
imp 4643 89
+ 4599 17
+ 4645 1
+ 4599 5
= 4646 4647
imp 4648 89
all 4649
imp 4650 89
imp 113 4651
imp 4644 4652
all 4653
+ 3777 1
= 4655 117
imp 4656 89
all 4657
imp 4658 89
+ 3777 17
+ 4660 1
= 4661 140
imp 4662 89
all 4663
imp 4664 89
imp 113 4665
imp 4659 4666
all 4667
all 4668
spec 149 4292 4030
spec 4669 4292 4670
spec 4654 4292 4671
spec 4639 293 4672
spec 97 4292 4030
mp 4624 4673 4674
= 3428 2186
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
+ 896 1
= 4681 5
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
= 8 896
imp 4687 89
all 4688
imp 4689 89
imp 4686 4690
spec 211 293 4030
spec 4691 4292 4692
mp 4680 4693 4030
mp 4620 4675 4694
mp 4301 4615 4695
= 4324 4324
= 4262 1
imp 4698 4596
spec 115 4324 4030
spec 4699 4324 4700
refl 4324
law 4702
mp 4697 4701 4703
mp 4586 4696 4704
mp 4301 4581 4705
mp 4266 4295 4706
+ 889 896
= 4708 4351
* 3858 1206
= 4681 4710
= 1 894
= 255 3164
imp 4713 89
all 4714
imp 4715 89
imp 4716 4148
all 4717
all 4718
all 4719
s 2030
* 4721 117
s 4722
= 2324 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 889
= 132 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
* 4721 5
s 4737
= 2341 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 293
= 17 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
imp 4751 89
imp 4736 4752
imp 4753 89
imp 4754 89
imp 4720 4755
imp 4756 89
imp 4757 89
imp 253 4758
imp 4759 89
imp 4760 89
imp 237 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
= 255 2686
imp 4776 89
all 4777
imp 4778 89
imp 4779 4148
all 4780
all 4781
all 4782
+ 2730 1
s 2032
* 4785 117
s 4786
= 4784 4787
imp 4788 89
all 4789
imp 4790 89
* 1 4787
+ 4792 1204
= 132 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4791 4798
imp 4799 89
+ 2452 1
* 4785 5
s 4802
= 4801 4803
imp 4804 89
all 4805
imp 4806 89
* 1 4803
+ 4808 1206
= 17 4809
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
imp 4807 4814
imp 4815 89
imp 4816 89
imp 4800 4817
imp 4818 89
imp 4819 89
imp 4783 4820
imp 4821 89
imp 4822 89
imp 253 4823
imp 4824 89
imp 4825 89
imp 237 4826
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
= 255 896
imp 4841 89
all 4842
imp 4843 89
imp 4844 4148
all 4845
all 4846
all 4847
* 1464 117
s 4849
= 1478 4850
imp 4851 89
all 4852
imp 4853 89
* 1 4850
+ 4855 267
= 132 4856
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 4854 4861
imp 4862 89
* 1464 5
s 4864
= 939 4865
imp 4866 89
all 4867
imp 4868 89
* 1 4865
+ 4870 260
= 17 4871
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
imp 4869 4876
imp 4877 89
imp 4878 89
imp 4863 4879
imp 4880 89
imp 4881 89
imp 4848 4882
imp 4883 89
imp 4884 89
imp 253 4885
imp 4886 89
imp 4887 89
imp 237 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
= 1204 221
= 894 51
= 896 221
imp 4905 89
imp 3367 4906
= 117 221
= 896 0
imp 4909 89
imp 4908 4910
imp 4911 89
imp 4907 4912
imp 4913 89
imp 4904 4914
imp 4903 4915
+ 132 2632
+ 896 2634
= 4917 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
= 4361 4269
imp 4926 89
all 4927
imp 4928 89
* 1204 1204
+ 1206 51
= 4930 4931
= 222 1533
imp 4933 89
all 4934
imp 4935 89
= 222 2032
imp 4937 89
all 4938
imp 4939 89
* 1533 1533
+ 1204 51
= 4941 4942
= 4285 4599
imp 4944 89
all 4945
imp 4946 89
+ 1206 1
= 4948 4599
imp 4949 89
all 4950
imp 4951 89
+ 283 296
* 295 1
+ 894 4954
= 4953 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
= 1533 221
= 1206 51
imp 3435 89
imp 3136 4965
= 132 221
= 894 0
imp 4968 89
imp 4967 4969
imp 4970 89
imp 4966 4971
imp 4972 89
imp 4964 4973
imp 4963 4974
* 4110 5
+ 4180 4976
s 4977
+ 4978 1
= 4979 302
imp 4980 89
all 4981
imp 4982 89
+ 307 4977
= 267 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 4212
imp 4992 89
imp 292 4993
imp 276 4994
imp 1203 4995
all 4996
all 4997
all 4998
imp 4999 1494
imp 5000 89
imp 5001 89
imp 253 5002
imp 5003 89
imp 5004 89
imp 237 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 4716 4995
all 5020
all 5021
all 5022
+ 3208 1
= 5024 4723
imp 5025 89
all 5026
imp 5027 89
+ 4728 1533
= 132 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
= 4784 4738
imp 5037 89
all 5038
imp 5039 89
+ 4743 1204
= 17 5041
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 5040 5046
imp 5047 89
imp 5048 89
imp 5036 5049
imp 5050 89
imp 5051 89
imp 5023 5052
imp 5053 89
imp 5054 89
imp 253 5055
imp 5056 89
imp 5057 89
imp 237 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
= 255 4042
imp 5073 89
all 5074
imp 5075 89
imp 5076 4995
all 5077
all 5078
all 5079
s 2281
* 5081 117
s 5082
= 2729 5083
imp 5084 89
all 5085
imp 5086 89
* 1 5083
+ 5088 896
= 132 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
* 5081 5
s 5097
= 956 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 283
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5111 89
imp 5096 5112
imp 5113 89
imp 5114 89
imp 5080 5115
imp 5116 89
imp 5117 89
imp 253 5118
imp 5119 89
imp 5120 89
imp 237 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
= 132 894
imp 5135 5136
imp 5072 5137
imp 5019 5138
imp 4975 5139
imp 4962 5140
imp 4952 5141
imp 4947 5142
imp 4943 5143
imp 4940 5144
= 222 2030
imp 5146 89
all 5147
imp 5148 89
* 2032 2032
+ 1533 51
= 5150 5151
= 2951 3777
imp 5153 89
all 5154
imp 5155 89
+ 1204 1
= 5157 3777
imp 5158 89
all 5159
imp 5160 89
+ 260 153
+ 1206 391
= 5162 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
= 2032 221
= 1204 51
= 283 0
= 1206 221
imp 5174 89
imp 5173 5175
= 283 221
= 1206 0
imp 5178 89
imp 5177 5179
imp 5180 89
imp 5176 5181
imp 5182 89
imp 5172 5183
imp 5171 5184
v n24
* 17 5186
* 4179 5
+ 5187 5188
s 5189
+ 5190 1
= 5191 302
imp 5192 89
all 5193
imp 5194 89
+ 307 5189
= 267 5196
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 5195 5201
imp 5202 89
* 5 5186
+ 17 5204
s 5205
+ 5206 1
= 5207 321
imp 5208 89
all 5209
imp 5210 89
+ 326 5205
= 283 5212
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
imp 5211 5217
imp 5218 89
imp 5219 89
imp 5203 5220
imp 5221 89
imp 292 5222
imp 276 5223
imp 1599 5224
all 5225
all 5226
all 5227
= 2341 1605
imp 5229 89
all 5230
imp 5231 89
+ 1610 293
= 132 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
= 1465 1620
imp 5241 89
all 5242
imp 5243 89
+ 1625 295
= 17 5245
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
imp 5244 5250
imp 5251 89
imp 5252 89
imp 5240 5253
imp 5254 89
imp 5255 89
imp 5228 5256
imp 5257 89
imp 5258 89
imp 253 5259
imp 5260 89
imp 5261 89
imp 237 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5076 5224
all 5277
all 5278
all 5279
+ 4785 1
= 5281 5083
imp 5282 89
all 5283
imp 5284 89
+ 5088 2032
= 132 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5285 5291
imp 5292 89
= 5024 5098
imp 5294 89
all 5295
imp 5296 89
+ 5103 1533
= 17 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 89
imp 5293 5306
imp 5307 89
imp 5308 89
imp 5280 5309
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
= 255 4110
imp 5330 89
all 5331
imp 5332 89
imp 5333 5224
all 5334
all 5335
all 5336
s 2686
* 5338 117
s 5339
= 939 5340
imp 5341 89
all 5342
imp 5343 89
* 1 5340
+ 5345 260
= 132 5346
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
imp 5344 5351
imp 5352 89
* 5338 5
s 5354
= 956 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 283
= 17 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
imp 5368 89
imp 5353 5369
imp 5370 89
imp 5371 89
imp 5337 5372
imp 5373 89
imp 5374 89
imp 253 5375
imp 5376 89
imp 5377 89
imp 237 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
= 283 1206
imp 5392 5393
imp 5329 5394
imp 5276 5395
imp 5185 5396
imp 5170 5397
imp 5161 5398
imp 5156 5399
imp 5152 5400
imp 5149 5401
all 5402
= 222 2281
imp 5404 89
all 5405
imp 5406 89
* 2030 2030
+ 2032 51
= 5408 5409
* 221 2032
= 3549 5411
imp 5412 89
all 5413
imp 5414 89
+ 1533 1
= 5416 5411
imp 5417 89
all 5418
imp 5419 89
+ 1204 391
= 3554 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
= 2030 221
= 1533 51
imp 4903 89
imp 2889 5431
= 1204 0
imp 5433 89
imp 3135 5434
imp 5435 89
imp 5432 5436
imp 5437 89
imp 5430 5438
imp 5429 5439
v n25
* 17 5441
* 5186 5
+ 5442 5443
s 5444
+ 5445 1
= 5446 302
imp 5447 89
all 5448
imp 5449 89
+ 307 5444
= 267 5451
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
imp 5450 5456
imp 5457 89
* 5 5441
+ 17 5459
s 5460
+ 5461 1
= 5462 321
imp 5463 89
all 5464
imp 5465 89
+ 326 5460
= 283 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
imp 5474 89
imp 5458 5475
imp 5476 89
imp 292 5477
imp 276 5478
imp 2280 5479
all 5480
all 5481
all 5482
imp 5483 2360
imp 5484 89
imp 5485 89
imp 253 5486
imp 5487 89
imp 5488 89
imp 237 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5333 5479
all 5504
all 5505
all 5506
+ 4721 1
= 5508 5340
imp 5509 89
all 5510
imp 5511 89
+ 5345 2030
= 132 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
= 1478 5355
imp 5521 89
all 5522
imp 5523 89
+ 5360 267
= 17 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
imp 5532 89
imp 5520 5533
imp 5534 89
imp 5535 89
imp 5507 5536
imp 5537 89
imp 5538 89
imp 253 5539
imp 5540 89
imp 5541 89
imp 237 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 255 4179
imp 5557 89
all 5558
imp 5559 89
imp 5560 5479
all 5561
all 5562
all 5563
s 3164
* 5565 117
s 5566
= 939 5567
imp 5568 89
all 5569
imp 5570 89
* 1 5567
+ 5572 260
= 132 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5571 5578
imp 5579 89
* 5565 5
s 5581
= 956 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 283
= 17 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
imp 5595 89
imp 5580 5596
imp 5597 89
imp 5598 89
imp 5564 5599
imp 5600 89
imp 5601 89
imp 253 5602
imp 5603 89
imp 5604 89
imp 237 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
= 260 1204
imp 5619 5620
imp 5556 5621
imp 5503 5622
imp 5440 5623
imp 5428 5624
imp 5420 5625
imp 5415 5626
imp 5410 5627
imp 5407 5628
all 5629
all 5630
= 222 2686
imp 5632 89
all 5633
imp 5634 89
* 2281 2281
+ 2030 51
= 5636 5637
* 221 2030
= 3544 5639
imp 5640 89
all 5641
imp 5642 89
+ 2032 1
= 5644 5639
imp 5645 89
all 5646
imp 5647 89
+ 295 153
= 5649 3555
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
= 2281 221
= 2032 51
imp 4963 89
imp 3564 5659
= 1533 0
imp 5661 89
imp 3696 5662
imp 5663 89
imp 5660 5664
imp 5665 89
imp 5658 5666
imp 5657 5667
v n26
* 17 5669
* 5441 5
+ 5670 5671
s 5672
+ 5673 1
= 5674 302
imp 5675 89
all 5676
imp 5677 89
+ 307 5672
= 267 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5678 5684
imp 5685 89
* 5 5669
+ 17 5687
s 5688
+ 5689 1
= 5690 321
imp 5691 89
all 5692
imp 5693 89
+ 326 5688
= 283 5695
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
imp 5694 5700
imp 5701 89
imp 5702 89
imp 5686 5703
imp 5704 89
imp 292 5705
imp 276 5706
imp 2384 5707
all 5708
all 5709
all 5710
= 2729 2391
imp 5712 89
all 5713
imp 5714 89
+ 2396 896
= 132 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5715 5721
imp 5722 89
= 2324 2406
imp 5724 89
all 5725
imp 5726 89
+ 2411 889
= 17 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
imp 5735 89
imp 5723 5736
imp 5737 89
imp 5738 89
imp 5711 5739
imp 5740 89
imp 5741 89
imp 253 5742
imp 5743 89
imp 5744 89
imp 237 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5560 5707
all 5760
all 5761
all 5762
= 1465 5567
imp 5764 89
all 5765
imp 5766 89
+ 5572 295
= 132 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5767 5773
imp 5774 89
= 1478 5582
imp 5776 89
all 5777
imp 5778 89
+ 5587 267
= 17 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5779 5785
imp 5786 89
imp 5787 89
imp 5775 5788
imp 5789 89
imp 5790 89
imp 5763 5791
imp 5792 89
imp 5793 89
imp 253 5794
imp 5795 89
imp 5796 89
imp 237 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
= 255 5186
imp 5812 89
all 5813
imp 5814 89
imp 5815 5707
all 5816
all 5817
all 5818
s 4042
* 5820 117
s 5821
= 939 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 260
= 132 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
* 5820 5
s 5836
= 956 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 283
= 17 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
imp 5850 89
imp 5835 5851
imp 5852 89
imp 5853 89
imp 5819 5854
imp 5855 89
imp 5856 89
imp 253 5857
imp 5858 89
imp 5859 89
imp 237 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
= 267 1533
imp 5874 5875
imp 5811 5876
imp 5759 5877
imp 5668 5878
imp 5656 5879
imp 5648 5880
imp 5643 5881
imp 5638 5882
imp 5635 5883
all 5884
all 5885
all 5886
= 222 3164
imp 5888 89
all 5889
imp 5890 89
* 2686 2686
+ 2281 51
= 5892 5893
+ 293 1
* 221 2281
= 5895 5896
imp 5897 89
all 5898
imp 5899 89
+ 2030 1
= 5901 5896
imp 5902 89
all 5903
imp 5904 89
+ 293 153
= 5906 3555
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
= 2686 221
= 2030 51
= 295 0
imp 5171 89
imp 5916 5917
= 295 221
= 2032 0
imp 5920 89
imp 5919 5921
imp 5922 89
imp 5918 5923
imp 5924 89
imp 5915 5925
imp 5914 5926
v n27
* 17 5928
* 5669 5
+ 5929 5930
s 5931
+ 5932 1
= 5933 302
imp 5934 89
all 5935
imp 5936 89
+ 307 5931
= 267 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5937 5943
imp 5944 89
* 5 5928
+ 17 5946
s 5947
+ 5948 1
= 5949 321
imp 5950 89
all 5951
imp 5952 89
+ 326 5947
= 283 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5953 5959
imp 5960 89
imp 5961 89
imp 5945 5962
imp 5963 89
imp 292 5964
imp 276 5965
imp 2447 5966
all 5967
all 5968
all 5969
= 3207 2454
imp 5971 89
all 5972
imp 5973 89
+ 2459 894
= 132 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5974 5980
imp 5981 89
imp 5982 2559
imp 5983 89
imp 5984 89
imp 5970 5985
imp 5986 89
imp 5987 89
imp 253 5988
imp 5989 89
imp 5990 89
imp 237 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 5815 5966
all 6006
all 6007
all 6008
= 1465 5822
imp 6010 89
all 6011
imp 6012 89
+ 5827 295
= 132 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6013 6019
imp 6020 89
= 1478 5837
imp 6022 89
all 6023
imp 6024 89
+ 5842 267
= 17 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6025 6031
imp 6032 89
imp 6033 89
imp 6021 6034
imp 6035 89
imp 6036 89
imp 6009 6037
imp 6038 89
imp 6039 89
imp 253 6040
imp 6041 89
imp 6042 89
imp 237 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
= 255 5441
imp 6058 89
all 6059
imp 6060 89
imp 6061 5966
all 6062
all 6063
all 6064
s 4110
* 6066 117
s 6067
= 939 6068
imp 6069 89
all 6070
imp 6071 89
* 1 6068
+ 6073 260
= 132 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6072 6079
imp 6080 89
* 6066 5
s 6082
= 956 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 283
= 17 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
imp 6096 89
imp 6081 6097
imp 6098 89
imp 6099 89
imp 6065 6100
imp 6101 89
imp 6102 89
imp 253 6103
imp 6104 89
imp 6105 89
imp 237 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
= 295 2032
imp 6120 6121
imp 6057 6122
imp 6005 6123
imp 5927 6124
imp 5913 6125
imp 5905 6126
imp 5900 6127
imp 5894 6128
imp 5891 6129
all 6130
all 6131
all 6132
all 6133
= 222 4042
imp 6135 89
all 6136
imp 6137 89
* 3164 3164
+ 2686 51
= 6139 6140
* 221 2686
= 3428 6142
imp 6143 89
all 6144
imp 6145 89
+ 2281 1
= 6147 6142
imp 6148 89
all 6149
imp 6150 89
= 3164 221
= 2281 51
= 293 0
imp 5429 89
imp 6154 6155
= 2030 0
imp 6157 89
imp 3438 6158
imp 6159 89
imp 6156 6160
imp 6161 89
imp 6153 6162
imp 6152 6163
v n28
* 17 6165
* 5928 5
+ 6166 6167
s 6168
+ 6169 1
= 6170 302
imp 6171 89
all 6172
imp 6173 89
+ 307 6168
= 267 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
* 5 6165
+ 17 6183
s 6184
+ 6185 1
= 6186 321
imp 6187 89
all 6188
imp 6189 89
+ 326 6184
= 283 6191
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6198 89
imp 6182 6199
imp 6200 89
imp 292 6201
imp 276 6202
imp 2685 6203
all 6204
all 6205
all 6206
imp 6207 3294
imp 6208 89
imp 6209 89
imp 253 6210
imp 6211 89
imp 6212 89
imp 237 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6061 6203
all 6228
all 6229
all 6230
= 1465 6068
imp 6232 89
all 6233
imp 6234 89
+ 6073 295
= 132 6236
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
imp 6235 6241
imp 6242 89
= 1478 6083
imp 6244 89
all 6245
imp 6246 89
+ 6088 267
= 17 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6247 6253
imp 6254 89
imp 6255 89
imp 6243 6256
imp 6257 89
imp 6258 89
imp 6231 6259
imp 6260 89
imp 6261 89
imp 253 6262
imp 6263 89
imp 6264 89
imp 237 6265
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
imp 6276 89
all 6277
imp 6278 89
= 255 5669
imp 6280 89
all 6281
imp 6282 89
imp 6283 6203
all 6284
all 6285
all 6286
s 4179
* 6288 117
s 6289
= 939 6290
imp 6291 89
all 6292
imp 6293 89
* 1 6290
+ 6295 260
= 132 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6294 6301
imp 6302 89
* 6288 5
s 6304
= 956 6305
imp 6306 89
all 6307
imp 6308 89
* 1 6305
+ 6310 283
= 17 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6309 6316
imp 6317 89
imp 6318 89
imp 6303 6319
imp 6320 89
imp 6321 89
imp 6287 6322
imp 6323 89
imp 6324 89
imp 253 6325
imp 6326 89
imp 6327 89
imp 237 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
= 293 2030
imp 6342 6343
imp 6279 6344
imp 6227 6345
imp 6164 6346
imp 3562 6347
imp 6151 6348
imp 6146 6349
imp 6141 6350
imp 6138 6351
all 6352
all 6353
all 6354
all 6355
all 6356
= 222 4110
imp 6358 89
all 6359
imp 6360 89
* 4042 4042
+ 3164 51
= 6362 6363
* 221 3164
= 4681 6365
imp 6366 89
all 6367
imp 6368 89
= 3549 6365
imp 6370 89
all 6371
imp 6372 89
= 4042 221
= 2686 51
imp 3437 3565
imp 3563 3697
imp 6377 89
imp 6376 6378
imp 6379 89
imp 6375 6380
imp 6374 6381
v n29
* 17 6383
* 6165 5
+ 6384 6385
s 6386
+ 6387 1
= 6388 302
imp 6389 89
all 6390
imp 6391 89
+ 307 6386
= 267 6393
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 6392 6398
imp 6399 89
* 5 6383
+ 17 6401
s 6402
+ 6403 1
= 6404 321
imp 6405 89
all 6406
imp 6407 89
+ 326 6402
= 283 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6408 6414
imp 6415 89
imp 6416 89
imp 6400 6417
imp 6418 89
imp 292 6419
imp 276 6420
imp 3163 6421
all 6422
all 6423
all 6424
= 2324 3210
imp 6426 89
all 6427
imp 6428 89
+ 3215 889
= 132 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
= 2341 3225
imp 6438 89
all 6439
imp 6440 89
+ 3230 293
= 17 6442
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 6441 6447
imp 6448 89
imp 6449 89
imp 6437 6450
imp 6451 89
imp 6452 89
imp 6425 6453
imp 6454 89
imp 6455 89
imp 253 6456
imp 6457 89
imp 6458 89
imp 237 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 2280 6421
all 6474
all 6475
all 6476
imp 6477 3650
imp 6478 89
imp 6479 89
imp 253 6480
imp 6481 89
imp 6482 89
imp 237 6483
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
imp 6494 89
all 6495
imp 6496 89
= 255 5928
imp 6498 89
all 6499
imp 6500 89
imp 6501 6421
all 6502
all 6503
all 6504
s 5186
* 6506 117
s 6507
= 939 6508
imp 6509 89
all 6510
imp 6511 89
* 1 6508
+ 6513 260
= 132 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6512 6519
imp 6520 89
* 6506 5
s 6522
= 956 6523
imp 6524 89
all 6525
imp 6526 89
* 1 6523
+ 6528 283
= 17 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6527 6534
imp 6535 89
imp 6536 89
imp 6521 6537
imp 6538 89
imp 6539 89
imp 6505 6540
imp 6541 89
imp 6542 89
imp 253 6543
imp 6544 89
imp 6545 89
imp 237 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
= 889 260
imp 6560 6561
imp 6497 6562
imp 6473 6563
imp 6382 6564
imp 3562 6565
imp 6373 6566
imp 6369 6567
imp 6364 6568
imp 6361 6569
all 6570
all 6571
all 6572
all 6573
all 6574
all 6575
= 222 4179
imp 6577 89
all 6578
imp 6579 89
* 4110 4110
+ 4042 51
= 6581 6582
* 221 4042
= 3544 6584
imp 6585 89
all 6586
imp 6587 89
= 3549 6584
imp 6589 89
all 6590
imp 6591 89
= 4110 221
= 3164 51
imp 6594 3701
imp 6593 6595
v n30
* 17 6597
* 6383 5
+ 6598 6599
s 6600
+ 6601 1
= 6602 302
imp 6603 89
all 6604
imp 6605 89
+ 307 6600
= 267 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6606 6612
imp 6613 89
* 5 6597
+ 17 6615
s 6616
+ 6617 1
= 6618 321
imp 6619 89
all 6620
imp 6621 89
+ 326 6616
= 283 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 89
imp 6614 6631
imp 6632 89
imp 292 6633
imp 276 6634
imp 2384 6635
all 6636
all 6637
all 6638
imp 6639 3602
imp 6640 89
imp 6641 89
imp 253 6642
imp 6643 89
imp 6644 89
imp 237 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 2280 6635
all 6660
all 6661
all 6662
imp 6663 3650
imp 6664 89
imp 6665 89
imp 253 6666
imp 6667 89
imp 6668 89
imp 237 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
= 255 6165
imp 6684 89
all 6685
imp 6686 89
imp 6687 6635
all 6688
all 6689
all 6690
s 5441
* 6692 117
s 6693
= 939 6694
imp 6695 89
all 6696
imp 6697 89
* 1 6694
+ 6699 260
= 132 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6698 6705
imp 6706 89
* 6692 5
s 6708
= 956 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 283
= 17 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
imp 6722 89
imp 6707 6723
imp 6724 89
imp 6725 89
imp 6691 6726
imp 6727 89
imp 6728 89
imp 253 6729
imp 6730 89
imp 6731 89
imp 237 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 3671
imp 6683 6747
imp 6659 6748
imp 6596 6749
imp 3562 6750
imp 6592 6751
imp 6588 6752
imp 6583 6753
imp 6580 6754
all 6755
all 6756
all 6757
all 6758
all 6759
all 6760
all 6761
= 222 5186
imp 6763 89
all 6764
imp 6765 89
* 4179 4179
+ 4110 51
= 6767 6768
= 4179 221
imp 6770 3702
v n31
* 17 6772
* 6597 5
+ 6773 6774
s 6775
+ 6776 1
= 6777 302
imp 6778 89
all 6779
imp 6780 89
+ 307 6775
= 267 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
* 5 6772
+ 17 6790
s 6791
+ 6792 1
= 6793 321
imp 6794 89
all 6795
imp 6796 89
+ 326 6791
= 283 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6797 6803
imp 6804 89
imp 6805 89
imp 6789 6806
imp 6807 89
imp 292 6808
imp 276 6809
imp 2384 6810
all 6811
all 6812
all 6813
imp 6814 3602
imp 6815 89
imp 6816 89
imp 253 6817
imp 6818 89
imp 6819 89
imp 237 6820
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
imp 6831 89
all 6832
imp 6833 89
imp 2280 6810
all 6835
all 6836
all 6837
imp 6838 3650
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
imp 2447 6810
all 6859
all 6860
all 6861
imp 6862 2486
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
imp 6882 3671
imp 6858 6883
imp 6834 6884
imp 6771 6885
imp 3562 6886
imp 3553 6887
imp 3695 6888
imp 6769 6889
imp 6766 6890
all 6891
all 6892
all 6893
all 6894
all 6895
all 6896
all 6897
all 6898
= 222 5441
imp 6900 89
all 6901
imp 6902 89
* 5186 5186
= 6904 2273
= 5186 221
imp 6906 3702
v n32
* 17 6908
+ 6909 2283
s 6910
+ 6911 1
= 6912 302
imp 6913 89
all 6914
imp 6915 89
+ 307 6910
= 267 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6916 6922
imp 6923 89
* 5 6908
+ 17 6925
s 6926
+ 6927 1
= 6928 321
imp 6929 89
all 6930
imp 6931 89
+ 326 6926
= 283 6933
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6932 6938
imp 6939 89
imp 6940 89
imp 6924 6941
imp 6942 89
imp 292 6943
imp 276 6944
imp 2384 6945
all 6946
all 6947
all 6948
imp 6949 3602
imp 6950 89
imp 6951 89
imp 253 6952
imp 6953 89
imp 6954 89
imp 237 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 2280 6945
all 6970
all 6971
all 6972
imp 6973 3650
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
imp 2447 6945
all 6994
all 6995
all 6996
imp 6997 2486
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
imp 7017 3671
imp 6993 7018
imp 6969 7019
imp 6907 7020
imp 3562 7021
imp 3553 7022
imp 3695 7023
imp 6905 7024
imp 6903 7025
all 7026
all 7027
all 7028
all 7029
all 7030
all 7031
all 7032
all 7033
all 7034
spec 3719 1204 4030
spec 7035 1206 7036
spec 6899 894 7037
spec 6762 117 7038
spec 6576 896 7039
spec 6357 17 7040
spec 6134 5 7041
spec 5887 293 7042
spec 5631 295 7043
spec 5403 283 7044
spec 5145 132 7045
mp 4936 7046 4030
mp 4932 7047 4030
= 4307 4587
imp 7049 89
all 7050
imp 7051 89
= 4280 4647
imp 7053 89
all 7054
imp 7055 89
imp 7056 4947
+ 260 5
+ 7058 1
= 7059 18
imp 7060 89
all 7061
imp 7062 89
= 2951 17
imp 7064 89
all 7065
imp 7066 89
imp 7063 7067
all 7068
spec 171 117 4030
spec 7069 2186 7070
spec 7057 889 7071
= 4326 4600
imp 7073 89
all 7074
imp 7075 89
imp 4609 4334
imp 7076 7077
+ 260 1206
+ 7079 1
= 7080 17
imp 7081 89
all 7082
imp 7083 89
= 7080 5
imp 7085 89
all 7086
imp 7087 89
imp 113 7088
imp 7084 7089
all 7090
spec 130 4260 4030
spec 7091 4296 7092
spec 7078 4262 7093
= 4260 4296
= 4306 1
imp 7096 4334
spec 115 4260 4030
spec 7097 4296 7098
+ 896 132
= 7100 1
= 4710 1
+ 894 4359
+ 894 7103
= 1 4308
= 4308 1
+ 4359 4359
+ 1206 1206
+ 7108 1
+ 1206 4948
= 7109 7110
+ 1204 5
+ 7112 1
+ 1204 8
= 7113 7114
all 7115
spec 23 894 4030
spec 7116 894 7117
spec 7111 4359 7118
+ 7108 4269
= 7120 7109
= 4269 1
* 4376 1206
= 7123 1
* 51 1206
+ 7125 7125
= 7126 1
+ 1206 7125
= 7128 4948
spec 56 894 4030
refl 4386
law 7131
subst 7129 4382 894 7130 7132
+ 1 7125
= 7126 7134
refl 4383
law 7136
subst 7135 4382 894 7130 7137
subst 7127 4386 4359 7133 7138
spec 4400 894 4407
subst 7124 4383 4359 7139 7140
* 1 1206
= 4269 7142
refl 2186
law 7144
subst 7143 221 4376 4427 7145
subst 7122 4378 4359 7141 7146
refl 4373
law 7148
subst 7121 2186 4359 7147 7149
+ 1 4269
= 4308 7151
refl 4296
law 7153
subst 7152 2186 4359 7147 7154
subst 7106 4373 7107 7150 7155
subst 7106 7107 7104 7119 7156
subst 7105 4296 7104 7157 7154
* 4444 1206
= 7159 1
* 4443 1206
+ 7125 7161
= 7162 1
+ 1206 7161
= 7164 4948
= 7161 1
+ 7125 7123
= 7167 1
+ 1206 7123
= 7169 4948
refl 4461
law 7171
subst 7170 4378 4359 7141 7172
+ 1 7123
= 7167 7174
refl 4458
law 7176
subst 7175 4382 894 7130 7177
subst 7168 4461 7103 7173 7178
spec 4474 894 4475
subst 7166 4458 7103 7179 7180
refl 4454
law 7182
subst 7165 4450 7103 7181 7183
+ 1 7161
= 7162 7185
refl 4451
law 7187
subst 7186 4382 894 7130 7188
subst 7163 4454 7104 7184 7189
spec 4489 894 4490
subst 7160 4451 7104 7190 7191
= 4710 7142
refl 4351
law 7194
subst 7193 3858 4444 4564 7195
subst 7102 4446 7104 7192 7196
subst 7102 7104 4296 7158 7197
subst 7101 4351 4296 7198 4030
= 1 7100
+ 1 896
= 4681 7201
spec 15 889 4030
spec 7202 117 7203
refl 4349
law 7205
subst 7200 4349 4260 7204 7206
subst 7096 4349 4296 7199 7207
mp 7095 7099 7208
mp 4312 7094 7209
= 4592 4587
imp 7211 89
all 7212
imp 7213 89
+ 4599 894
= 4601 7215
imp 7216 89
all 7217
imp 7218 89
+ 7215 1
= 7220 5
imp 7221 89
all 7222
imp 7223 89
imp 7224 4609
imp 7219 7225
+ 3777 3777
+ 7227 1
= 7228 17
imp 7229 89
all 7230
imp 7231 89
= 7228 5
imp 7233 89
all 7234
imp 7235 89
imp 113 7236
imp 7232 7237
all 7238
spec 130 4296 4030
spec 7239 4262 7240
spec 7226 4262 7241
= 4625 896
imp 7243 89
all 7244
imp 7245 89
= 4640 5
imp 7247 89
all 7248
imp 7249 89
= 4601 4647
imp 7251 89
all 7252
imp 7253 89
imp 7250 7254
imp 4644 7255
= 4655 3777
imp 7257 89
all 7258
imp 7259 89
+ 3777 5
= 4661 7261
imp 7262 89
all 7263
imp 7264 89
imp 113 7265
imp 7260 7266
all 7267
+ 5411 1
= 7269 117
imp 7270 89
all 7271
imp 7272 89
+ 5411 17
+ 7274 1
= 7275 140
imp 7276 89
all 7277
imp 7278 89
imp 113 7279
imp 7273 7280
all 7281
all 7282
spec 149 2186 4030
spec 7283 2186 7284
spec 7268 2186 7285
spec 7256 889 7286
spec 97 2186 4030
mp 4629 7287 7288
= 4681 4269
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
= 4361 5
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
= 8 894
imp 7300 89
all 7301
imp 7302 89
imp 7299 7303
spec 211 889 4030
spec 7304 2186 7305
mp 7294 7306 4030
mp 7246 7289 7307
mp 4591 7242 7308
= 4262 4262
= 4587 1
imp 7311 7224
spec 115 4262 4030
spec 7312 4262 7313
refl 4262
law 7315
mp 7310 7314 7316
mp 7214 7309 7317
mp 4591 7210 7318
mp 7052 7072 7319
mp 4278 7048 7320
= 4948 4269
imp 7322 89
all 7323
imp 7324 89
= 4361 1206
imp 7326 89
all 7327
imp 7328 89
= 4948 1204
imp 7330 89
all 7331
imp 7332 89
= 5157 5
imp 7334 89
all 7335
imp 7336 89
= 4948 5
imp 7338 89
all 7339
imp 7340 89
imp 7337 7341
imp 7333 7342
= 5157 17
imp 7344 89
all 7345
imp 7346 89
imp 113 7337
imp 7347 7348
all 7349
spec 130 896 4030
spec 7350 894 7351
spec 7343 2186 7352
mp 7329 7353 4030
+ 7125 1
= 7355 4269
imp 7356 89
all 7357
imp 7358 89
= 4948 7125
imp 7360 89
all 7361
imp 7362 89
* 51 1204
= 5157 7364
imp 7365 89
all 7366
imp 7367 89
+ 7364 1
= 7369 5
imp 7370 89
all 7371
imp 7372 89
imp 7373 7337
imp 7368 7374
= 5416 17
imp 7376 89
all 7377
imp 7378 89
= 5416 5
imp 7380 89
all 7381
imp 7382 89
imp 113 7383
imp 7379 7384
all 7385
spec 130 894 4030
spec 7386 4382 7387
spec 7375 2186 7388
= 894 4382
= 1206 1
imp 7391 7337
spec 115 894 4030
spec 7392 4382 7393
= 1 7125
refl 4382
law 7396
subst 7395 4382 894 7130 7397
mp 7390 7394 7398
mp 7363 7389 7399
= 7369 4599
imp 7401 89
all 7402
imp 7403 89
imp 7250 7373
imp 7404 7405
* 51 1533
+ 7407 1
= 7408 17
imp 7409 89
all 7410
imp 7411 89
= 7408 5
imp 7413 89
all 7414
imp 7415 89
imp 113 7416
imp 7412 7417
all 7418
spec 130 4382 4030
spec 7419 2186 7420
spec 7406 2186 7421
= 4948 1206
imp 7423 89
all 7424
imp 7425 89
= 238 221
imp 7427 89
all 7428
imp 7429 89
* 221 5
= 7369 7431
imp 7432 89
all 7433
imp 7434 89
imp 7337 7435
imp 7430 7436
* 51 17
+ 7438 1
= 7439 7431
imp 7440 89
all 7441
imp 7442 89
imp 113 7443
imp 7430 7444
all 7445
= 7439 153
imp 7447 89
all 7448
imp 7449 89
imp 113 7450
imp 641 7451
all 7452
all 7453
spec 162 51 4030
spec 7454 221 7455
spec 7446 894 7456
spec 7437 894 7457
spec 107 51 4030
mp 7430 7458 7459
spec 97 894 4030
mp 7426 7460 7461
mp 7359 7422 7462
= 2186 2186
imp 7122 7250
spec 115 2186 4030
spec 7465 2186 7466
mp 7464 7467 7145
mp 4629 7463 7468
mp 7359 7400 7469
mp 7325 7354 7470
mp 4929 7321 7471
+ 293 2632
= 7473 4918
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
+ 293 2634
= 4917 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
+ 889 4954
= 4953 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
+ 889 296
+ 17 4954
= 7497 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
= 4953 7498
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7505 7512
imp 7496 7513
* 293 5
+ 260 7515
+ 117 2507
= 7516 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
+ 117 7515
+ 17 2507
= 7525 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
= 7516 7526
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7533 7540
imp 7524 7541
all 7542
+ 132 1329
* 889 1
+ 117 7545
= 7544 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
+ 117 1329
+ 17 7545
= 7554 7555
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
= 7544 7555
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7562 7569
imp 7553 7570
all 7571
all 7572
spec 1868 283 4030
spec 7573 17 7574
spec 7543 267 7575
spec 7514 293 7576
+ 132 2634
= 7473 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
+ 17 296
= 7586 7489
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7505 7593
+ 17 7515
= 7595 7517
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7533 7602
all 7603
spec 1795 283 4030
spec 7604 267 7605
spec 7594 17 7606
imp 3163 4148
all 7608
all 7609
all 7610
imp 7611 3242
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
+ 1 117
= 7632 2186
= 4349 4351
= 7100 4710
+ 5 132
= 7636 4269
= 2324 5098
imp 7638 89
all 7639
imp 7640 89
+ 5103 889
= 17 7642
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
imp 7649 89
imp 5096 7650
imp 7651 89
imp 7652 89
imp 5080 7653
imp 7654 89
imp 7655 89
imp 253 7656
imp 7657 89
imp 7658 89
imp 237 7659
imp 7660 89
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
imp 4779 4995
all 7674
all 7675
all 7676
= 4801 4787
imp 7678 89
all 7679
imp 7680 89
+ 4792 1206
= 132 7682
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 7681 7687
imp 7688 89
= 956 4803
imp 7690 89
all 7691
imp 7692 89
+ 4808 283
= 17 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7693 7699
imp 7700 89
imp 7701 89
imp 7689 7702
imp 7703 89
imp 7704 89
imp 7677 7705
imp 7706 89
imp 7707 89
imp 253 7708
imp 7709 89
imp 7710 89
imp 237 7711
imp 7712 89
imp 7713 89
all 7714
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
+ 283 4954
= 7497 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7725 7733
imp 5019 7734
imp 7673 7735
imp 7637 7736
imp 7635 7737
imp 4943 7738
+ 894 283
* 3858 1204
= 7740 7741
+ 17 283
= 7743 4599
= 3207 5340
imp 7745 89
all 7746
imp 7747 89
+ 5345 894
= 132 7749
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 7748 7754
imp 7755 89
= 2729 5355
imp 7757 89
all 7758
imp 7759 89
+ 5360 896
= 17 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7760 7766
imp 7767 89
imp 7768 89
imp 7756 7769
imp 7770 89
imp 7771 89
imp 5337 7772
imp 7773 89
imp 7774 89
imp 253 7775
imp 7776 89
imp 7777 89
imp 237 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 4716 5224
all 7793
all 7794
all 7795
= 939 4723
imp 7797 89
all 7798
imp 7799 89
+ 4728 260
= 132 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
= 956 4738
imp 7809 89
all 7810
imp 7811 89
+ 4743 283
= 17 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7812 7818
imp 7819 89
imp 7820 89
imp 7808 7821
imp 7822 89
imp 7823 89
imp 7796 7824
imp 7825 89
imp 7826 89
imp 253 7827
imp 7828 89
imp 7829 89
imp 237 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
+ 260 2507
= 7525 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7844 7852
imp 5276 7853
imp 7792 7854
imp 7744 7855
imp 7742 7856
imp 5152 7857
all 7858
+ 1206 260
* 3858 1533
= 7860 7861
+ 117 260
= 7863 3777
= 4801 5567
imp 7865 89
all 7866
imp 7867 89
+ 5572 1206
= 132 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7868 7874
imp 7875 89
= 3207 5582
imp 7877 89
all 7878
imp 7879 89
+ 5587 894
= 17 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7880 7886
imp 7887 89
imp 7888 89
imp 7876 7889
imp 7890 89
imp 7891 89
imp 5564 7892
imp 7893 89
imp 7894 89
imp 253 7895
imp 7896 89
imp 7897 89
imp 237 7898
imp 7899 89
imp 7900 89
all 7901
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
imp 2340 3647
imp 7913 89
imp 7914 89
imp 5483 7915
imp 7916 89
imp 7917 89
imp 253 7918
imp 7919 89
imp 7920 89
imp 237 7921
imp 7922 89
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 5076 5479
all 7936
all 7937
all 7938
= 939 5083
imp 7940 89
all 7941
imp 7942 89
+ 5088 260
= 132 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
imp 7951 5112
imp 7952 89
imp 7953 89
imp 7939 7954
imp 7955 89
imp 7956 89
imp 253 7957
imp 7958 89
imp 7959 89
imp 237 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
+ 267 7545
= 7554 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7974 7982
imp 7935 7983
imp 7912 7984
imp 7864 7985
imp 7862 7986
imp 5410 7987
all 7988
all 7989
+ 1204 267
* 3858 2032
= 7991 7992
+ 132 267
= 7994 5411
= 4784 5822
imp 7996 89
all 7997
imp 7998 89
+ 5827 1204
= 132 8000
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 7999 8005
imp 8006 89
= 4801 5837
imp 8008 89
all 8009
imp 8010 89
+ 5842 1206
= 17 8012
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
imp 8011 8017
imp 8018 89
imp 8019 89
imp 8007 8020
imp 8021 89
imp 8022 89
imp 5819 8023
imp 8024 89
imp 8025 89
imp 253 8026
imp 8027 89
imp 8028 89
imp 237 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 5711 2423
imp 8044 89
imp 8045 89
imp 253 8046
imp 8047 89
imp 8048 89
imp 237 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 5333 5707
all 8064
all 8065
all 8066
imp 8067 5372
imp 8068 89
imp 8069 89
imp 253 8070
imp 8071 89
imp 8072 89
imp 237 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
+ 117 897
* 896 1
+ 283 8089
= 8088 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8087 8097
imp 8063 8098
imp 8043 8099
imp 7995 8100
imp 7993 8101
imp 5638 8102
all 8103
all 8104
all 8105
+ 1533 295
* 3858 2030
= 8107 8108
+ 283 295
= 8110 5639
= 5024 6068
imp 8112 89
all 8113
imp 8114 89
+ 6073 1533
= 132 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8115 8121
imp 8122 89
= 2341 6083
imp 8124 89
all 8125
imp 8126 89
+ 6088 293
= 17 8128
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 8127 8133
imp 8134 89
imp 8135 89
imp 8123 8136
imp 8137 89
imp 8138 89
imp 6065 8139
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
imp 5970 3346
imp 8160 89
imp 8161 89
imp 253 8162
imp 8163 89
imp 8164 89
imp 237 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 5560 5966
all 8180
all 8181
all 8182
imp 8183 5599
imp 8184 89
imp 8185 89
imp 253 8186
imp 8187 89
imp 8188 89
imp 237 8189
imp 8190 89
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
* 894 5
+ 117 8204
* 894 1
+ 283 8206
= 8205 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
imp 8203 8214
imp 8179 8215
imp 8159 8216
imp 8111 8217
imp 8109 8218
imp 5894 8219
all 8220
all 8221
all 8222
all 8223
+ 2032 293
* 3858 2281
= 8225 8226
+ 260 293
= 8228 5896
= 2324 6290
imp 8230 89
all 8231
imp 8232 89
+ 6295 889
= 132 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8233 8239
imp 8240 89
= 2341 6305
imp 8242 89
all 8243
imp 8244 89
+ 6310 293
= 17 8246
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 8245 8251
imp 8252 89
imp 8253 89
imp 8241 8254
imp 8255 89
imp 8256 89
imp 6287 8257
imp 8258 89
imp 8259 89
imp 253 8260
imp 8261 89
imp 8262 89
imp 237 8263
imp 8264 89
imp 8265 89
all 8266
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
= 1465 2732
imp 8278 89
all 8279
imp 8280 89
+ 2737 295
= 132 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8281 8287
imp 8288 89
= 1478 2747
imp 8290 89
all 8291
imp 8292 89
+ 2752 267
= 17 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8293 8299
imp 8300 89
imp 8301 89
imp 8289 8302
imp 8303 89
imp 8304 89
imp 6207 8305
imp 8306 89
imp 8307 89
imp 253 8308
imp 8309 89
imp 8310 89
imp 237 8311
imp 8312 89
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 5815 6203
all 8326
all 8327
all 8328
imp 8329 5854
imp 8330 89
imp 8331 89
imp 253 8332
imp 8333 89
imp 8334 89
imp 237 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 3959
imp 8325 8350
imp 8277 8351
imp 8229 8352
imp 8227 8353
imp 6141 8354
all 8355
all 8356
all 8357
all 8358
all 8359
+ 2030 889
* 3858 2686
= 8361 8362
+ 260 889
= 8364 6142
= 2324 6508
imp 8366 89
all 8367
imp 8368 89
+ 6513 889
= 132 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8369 8375
imp 8376 89
= 2341 6523
imp 8378 89
all 8379
imp 8380 89
+ 6528 293
= 17 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 89
imp 8377 8390
imp 8391 89
imp 8392 89
imp 6505 8393
imp 8394 89
imp 8395 89
imp 253 8396
imp 8397 89
imp 8398 89
imp 237 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
= 1465 3210
imp 8414 89
all 8415
imp 8416 89
+ 3215 295
= 132 8418
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 8417 8423
imp 8424 89
= 1478 3225
imp 8426 89
all 8427
imp 8428 89
+ 3230 267
= 17 8430
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 8429 8435
imp 8436 89
imp 8437 89
imp 8425 8438
imp 8439 89
imp 8440 89
imp 6425 8441
imp 8442 89
imp 8443 89
imp 253 8444
imp 8445 89
imp 8446 89
imp 237 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
all 8459
imp 8460 89
imp 6061 6421
all 8462
all 8463
all 8464
imp 8465 6100
imp 8466 89
imp 8467 89
imp 253 8468
imp 8469 89
imp 8470 89
imp 237 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 3959
imp 8461 8486
imp 8413 8487
imp 8365 8488
imp 8363 8489
imp 6364 8490
all 8491
all 8492
all 8493
all 8494
all 8495
all 8496
+ 267 896
* 3858 3164
= 8498 8499
+ 260 896
= 8501 6365
= 2324 6694
imp 8503 89
all 8504
imp 8505 89
+ 6699 889
= 132 8507
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8506 8512
imp 8513 89
= 2341 6709
imp 8515 89
all 8516
imp 8517 89
+ 6714 293
= 17 8519
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8518 8524
imp 8525 89
imp 8526 89
imp 8514 8527
imp 8528 89
imp 8529 89
imp 6691 8530
imp 8531 89
imp 8532 89
imp 253 8533
imp 8534 89
imp 8535 89
imp 237 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
all 8548
imp 8549 89
imp 4779 6635
all 8551
all 8552
all 8553
= 1465 4787
imp 8555 89
all 8556
imp 8557 89
+ 4792 295
= 132 8559
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 8558 8564
imp 8565 89
= 1478 4803
imp 8567 89
all 8568
imp 8569 89
+ 4808 267
= 17 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8570 8576
imp 8577 89
imp 8578 89
imp 8566 8579
imp 8580 89
imp 8581 89
imp 8554 8582
imp 8583 89
imp 8584 89
imp 253 8585
imp 8586 89
imp 8587 89
imp 237 8588
imp 8589 89
imp 8590 89
all 8591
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
imp 6639 3930
imp 8603 89
imp 8604 89
imp 253 8605
imp 8606 89
imp 8607 89
imp 237 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
imp 8622 3959
imp 8602 8623
imp 8550 8624
imp 8502 8625
imp 8500 8626
imp 6583 8627
all 8628
all 8629
all 8630
all 8631
all 8632
all 8633
all 8634
* 3858 4042
= 2680 8636
= 3861 6584
= 255 6383
imp 8639 89
all 8640
imp 8641 89
imp 8642 6810
all 8643
all 8644
all 8645
s 5669
* 8647 117
s 8648
= 2324 8649
imp 8650 89
all 8651
imp 8652 89
* 1 8649
+ 8654 889
= 132 8655
imp 8656 89
all 8657
imp 8658 89
imp 8659 89
imp 8653 8660
imp 8661 89
* 8647 5
s 8663
= 2341 8664
imp 8665 89
all 8666
imp 8667 89
* 1 8664
+ 8669 293
= 17 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8668 8675
imp 8676 89
imp 8677 89
imp 8662 8678
imp 8679 89
imp 8680 89
imp 8646 8681
imp 8682 89
imp 8683 89
imp 253 8684
imp 8685 89
imp 8686 89
imp 237 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 6862 3346
imp 8702 89
imp 8703 89
imp 253 8704
imp 8705 89
imp 8706 89
imp 237 8707
imp 8708 89
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 6814 3930
imp 8722 89
imp 8723 89
imp 253 8724
imp 8725 89
imp 8726 89
imp 237 8727
imp 8728 89
imp 8729 89
all 8730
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
imp 8741 3959
imp 8721 8742
imp 8701 8743
imp 8638 8744
imp 8637 8745
imp 6769 8746
all 8747
all 8748
all 8749
all 8750
all 8751
all 8752
all 8753
all 8754
+ 4179 51
= 6904 8756
* 6772 5
+ 6909 8758
s 8759
+ 8760 1
= 8761 302
imp 8762 89
all 8763
imp 8764 89
+ 307 8759
= 267 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8765 8771
imp 8772 89
imp 8773 6941
imp 8774 89
imp 292 8775
imp 276 8776
imp 2685 8777
all 8778
all 8779
all 8780
imp 8781 3294
imp 8782 89
imp 8783 89
imp 253 8784
imp 8785 89
imp 8786 89
imp 237 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 2447 8777
all 8802
all 8803
all 8804
imp 8805 3346
imp 8806 89
imp 8807 89
imp 253 8808
imp 8809 89
imp 8810 89
imp 237 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 2384 8777
all 8826
all 8827
all 8828
imp 8829 3930
imp 8830 89
imp 8831 89
imp 253 8832
imp 8833 89
imp 8834 89
imp 237 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8849 3959
imp 8825 8850
imp 8801 8851
imp 3862 8852
imp 3860 8853
imp 8757 8854
all 8855
all 8856
all 8857
all 8858
all 8859
all 8860
all 8861
all 8862
all 8863
* 5441 5441
= 8865 2674
v n33
* 17 8867
+ 8868 2688
s 8869
+ 8870 1
= 8871 302
imp 8872 89
all 8873
imp 8874 89
+ 307 8869
= 267 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8875 8881
imp 8882 89
* 5 8867
+ 17 8884
s 8885
+ 8886 1
= 8887 321
imp 8888 89
all 8889
imp 8890 89
+ 326 8885
= 283 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8891 8897
imp 8898 89
imp 8899 89
imp 8883 8900
imp 8901 89
imp 292 8902
imp 276 8903
imp 2685 8904
all 8905
all 8906
all 8907
imp 8908 3294
imp 8909 89
imp 8910 89
imp 253 8911
imp 8912 89
imp 8913 89
imp 237 8914
imp 8915 89
imp 8916 89
all 8917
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
imp 2447 8904
all 8929
all 8930
all 8931
imp 8932 3346
imp 8933 89
imp 8934 89
imp 253 8935
imp 8936 89
imp 8937 89
imp 237 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 2384 8904
all 8953
all 8954
all 8955
imp 8956 3930
imp 8957 89
imp 8958 89
imp 253 8959
imp 8960 89
imp 8961 89
imp 237 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 3959
imp 8952 8977
imp 8928 8978
imp 3862 8979
imp 3860 8980
imp 8866 8981
all 8982
all 8983
all 8984
all 8985
all 8986
all 8987
all 8988
all 8989
all 8990
all 8991
spec 3976 1204 4030
spec 8992 1206 8993
spec 8864 894 8994
spec 8755 117 8995
spec 8635 889 8996
spec 8497 1 8997
spec 8360 283 8998
spec 8224 132 8999
spec 8106 17 9000
spec 7990 5 9001
spec 7859 267 9002
spec 7739 260 9003
mp 4932 9004 4030
mp 7634 9005 4030
= 7636 1
= 1 4267
+ 1 132
= 133 9009
spec 15 117 4030
spec 9010 1 9011
refl 118
law 9013
subst 9008 118 7632 9012 9014
subst 9007 118 2186 4030 9015
mp 7633 9006 9016
mp 4775 9017 4030
mp 4902 9018 4030
mp 7631 9019 4030
mp 7585 7607 9020
mp 7488 7577 9021
mp 7480 9022 4030
mp 4925 7472 9023
= 222 51
imp 9025 89
all 9026
imp 9027 89
spec 186 51 4030
= 222 221
imp 9030 89
all 9031
imp 9032 89
= 222 5
imp 9034 89
all 9035
imp 9036 89
imp 9037 9037
imp 9033 9038
imp 113 9037
imp 1429 9040
all 9041
spec 130 221 4030
spec 9042 221 9043
spec 9039 51 9044
spec 97 221 4030
mp 9033 9045 9046
= 8 1204
imp 9048 89
all 9049
imp 9050 89
subst 9051 896 221 4030 4030
subst 9037 894 51 4030 9052
mp 9028 9047 9053
mp 9028 9029 9054
intro 9055
intro 9056
mp 4907 4030 9057
= 238 0
imp 9059 89
all 9060
imp 9061 89
spec 186 0 4030
= 4361 0
imp 9064 89
all 9065
imp 9066 89
= 238 894
imp 9068 89
all 9069
imp 9070 89
= 238 1206
imp 9072 89
all 9073
imp 9074 89
imp 7341 382
imp 9075 9076
imp 113 382
imp 378 9078
all 9079
spec 130 51 4030
spec 9080 896 9081
spec 9077 0 9082
mp 9071 9083 4030
= 894 1
imp 9085 7341
spec 115 896 4030
spec 9086 0 9087
mp 4909 9088 4030
mp 9067 9084 9089
mp 9062 9063 9090
intro 9091
intro 9092
mp 4911 9058 9093
intro 9094
intro 9095
intro 9096
mp 4916 9024 9097
mp 4902 9098 4030
mp 4840 9099 4030
mp 4775 9100 4030
refl 117
law 9102
subst 2890 117 896 9101 9103
refl 896
law 9105
subst 4712 896 117 9104 9106
subst 4711 117 896 9107 4030
mp 4709 4030 9108
intro 9109
gen 9110
mp 4259 4707 9111
intro 9112
dne 9113
mp 4256 4030 9114
intro 9115
gen 9116
mp 4106 4030 9117
intro 9118
dne 9119
mp 4253 4030 9120
intro 9121
gen 9122
mp 4109 4250 9123
intro 9124
dne 9125
mp 3860 4030 9126
intro 9127
gen 9128
mp 3988 4030 9129
intro 9130
dne 9131
mp 4002 4030 9132
intro 9133
imp 3696 89
imp 2889 9135
imp 3564 89
imp 3135 9137
imp 9138 89
imp 9136 9139
imp 9140 89
imp 3436 9141
imp 3563 9142
* 221 889
= 3544 9144
imp 9145 89
all 9146
imp 9147 89
= 5895 9144
imp 9149 89
all 9150
imp 9151 89
+ 260 1442
+ 295 1775
= 9153 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
all 9159
imp 9160 89
= 293 51
imp 5919 89
imp 3564 9163
imp 5916 89
imp 3696 9165
imp 9166 89
imp 9164 9167
imp 9168 89
imp 9162 9169
imp 4905 9170
= 2341 2391
imp 9172 89
all 9173
imp 9174 89
+ 2396 293
= 132 9176
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 9175 9181
imp 9182 89
= 1465 2406
imp 9184 89
all 9185
imp 9186 89
+ 2411 295
= 17 9188
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9187 9193
imp 9194 89
imp 9195 89
imp 9183 9196
imp 9197 89
imp 9198 89
imp 2840 9199
imp 9200 89
imp 9201 89
imp 253 9202
imp 9203 89
imp 9204 89
imp 237 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
= 2729 2454
imp 9220 89
all 9221
imp 9222 89
+ 2459 896
= 132 9224
imp 9225 89
all 9226
imp 9227 89
imp 9228 89
imp 9223 9229
imp 9230 89
= 2324 2469
imp 9232 89
all 9233
imp 9234 89
+ 2474 889
= 17 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9235 9241
imp 9242 89
imp 9243 89
imp 9231 9244
imp 9245 89
imp 9246 89
imp 2788 9247
imp 9248 89
imp 9249 89
imp 253 9250
imp 9251 89
imp 9252 89
imp 237 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
all 9265
imp 9266 89
= 1478 2732
imp 9268 89
all 9269
imp 9270 89
+ 2737 267
= 132 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
= 956 2747
imp 9280 89
all 9281
imp 9282 89
+ 2752 283
= 17 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9283 9289
imp 9290 89
imp 9291 89
imp 9279 9292
imp 9293 89
imp 9294 89
imp 2728 9295
imp 9296 89
imp 9297 89
imp 253 9298
imp 9299 89
imp 9300 89
imp 237 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
= 267 295
imp 9315 9316
imp 9267 9317
imp 9219 9318
imp 9171 9319
imp 9161 9320
imp 9152 9321
imp 9148 9322
imp 2675 9323
imp 2672 9324
= 5895 4292
imp 9326 89
all 9327
imp 9328 89
= 3428 4292
imp 9330 89
all 9331
imp 9332 89
+ 293 391
= 3554 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
all 9339
imp 9340 89
= 889 51
imp 5916 3439
imp 6154 89
imp 5919 9344
imp 9345 89
imp 9343 9346
imp 9347 89
imp 9342 9348
imp 3435 9349
imp 3318 2562
imp 9351 89
imp 9352 89
imp 253 9353
imp 9354 89
imp 9355 89
imp 237 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
= 3207 2732
imp 9371 89
all 9372
imp 9373 89
+ 2737 894
= 132 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9374 9380
imp 9381 89
= 2729 2747
imp 9383 89
all 9384
imp 9385 89
+ 2752 896
= 17 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 9394 89
imp 9382 9395
imp 9396 89
imp 9397 89
imp 3266 9398
imp 9399 89
imp 9400 89
imp 253 9401
imp 9402 89
imp 9403 89
imp 237 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
= 939 3210
imp 9419 89
all 9420
imp 9421 89
+ 3215 260
= 132 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9422 9428
imp 9429 89
= 956 3225
imp 9431 89
all 9432
imp 9433 89
+ 3230 283
= 17 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
imp 9442 89
imp 9430 9443
imp 9444 89
imp 9445 89
imp 3206 9446
imp 9447 89
imp 9448 89
imp 253 9449
imp 9450 89
imp 9451 89
imp 237 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
all 9464
imp 9465 89
= 295 293
imp 9466 9467
imp 9418 9468
imp 9370 9469
imp 9350 9470
imp 9341 9471
imp 9333 9472
imp 9329 9473
imp 3423 9474
imp 3155 9475
all 9476
= 222 1204
imp 9478 89
all 9479
imp 9480 89
* 1206 1206
+ 894 51
= 9482 9483
= 4681 2186
imp 9485 89
all 9486
imp 9487 89
+ 889 391
= 5649 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
= 896 51
imp 3563 89
imp 6154 9498
imp 3437 89
imp 3438 9500
imp 9501 89
imp 9499 9502
imp 9503 89
imp 9497 9504
imp 5174 9505
imp 2685 4080
all 9507
all 9508
all 9509
imp 9510 2764
imp 9511 89
imp 9512 89
imp 253 9513
imp 9514 89
imp 9515 89
imp 237 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9527 89
all 9528
imp 9529 89
imp 3163 4080
all 9531
all 9532
all 9533
= 4801 3210
imp 9535 89
all 9536
imp 9537 89
+ 3215 1206
= 132 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 8438
imp 9547 89
imp 9548 89
imp 9534 9549
imp 9550 89
imp 9551 89
imp 253 9552
imp 9553 89
imp 9554 89
imp 237 9555
imp 9556 89
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 4779 4080
all 9570
all 9571
all 9572
= 939 4787
imp 9574 89
all 9575
imp 9576 89
+ 4792 260
= 132 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9577 9583
imp 9584 89
imp 9585 7702
imp 9586 89
imp 9587 89
imp 9573 9588
imp 9589 89
imp 9590 89
imp 253 9591
imp 9592 89
imp 9593 89
imp 237 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
= 293 889
imp 9608 9609
imp 9569 9610
imp 9530 9611
imp 9506 9612
imp 9496 9613
imp 9488 9614
imp 4679 9615
imp 9484 9616
imp 9481 9617
all 9618
all 9619
imp 3437 4906
imp 3563 4910
imp 9622 89
imp 9621 9623
imp 9624 89
imp 4904 9625
imp 4903 9626
imp 4783 8582
imp 9628 89
imp 9629 89
imp 253 9630
imp 9631 89
imp 9632 89
imp 237 9633
imp 9634 89
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 4720 7824
imp 9648 89
imp 9649 89
imp 253 9650
imp 9651 89
imp 9652 89
imp 237 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
= 889 896
imp 9667 9668
imp 9647 9669
imp 7631 9670
imp 9627 9671
imp 5913 9672
imp 4929 9673
imp 7293 9674
imp 4932 9675
imp 4936 9676
all 9677
all 9678
all 9679
= 4361 4599
imp 9681 89
all 9682
imp 9683 89
+ 889 153
= 9685 3555
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 4909 4965
imp 4905 4969
imp 9694 89
imp 9693 9695
imp 9696 89
imp 4964 9697
imp 4963 9698
= 2341 4803
imp 9700 89
all 9701
imp 9702 89
+ 4808 293
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9703 9709
imp 9710 89
imp 9711 89
imp 7689 9712
imp 9713 89
imp 9714 89
imp 7677 9715
imp 9716 89
imp 9717 89
imp 253 9718
imp 9719 89
imp 9720 89
imp 237 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
= 1465 4723
imp 9736 89
all 9737
imp 9738 89
+ 4728 295
= 132 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
= 1478 4738
imp 9748 89
all 9749
imp 9750 89
+ 4743 267
= 17 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9751 9757
imp 9758 89
imp 9759 89
imp 9747 9760
imp 9761 89
imp 9762 89
imp 5023 9763
imp 9764 89
imp 9765 89
imp 253 9766
imp 9767 89
imp 9768 89
imp 237 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 5080 7954
imp 9784 89
imp 9785 89
imp 253 9786
imp 9787 89
imp 9788 89
imp 237 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
= 896 894
imp 9803 9804
imp 9783 9805
imp 9735 9806
imp 9699 9807
imp 9692 9808
imp 4952 9809
imp 9684 9810
imp 4943 9811
imp 4940 9812
all 9813
all 9814
all 9815
all 9816
= 4948 3777
imp 9818 89
all 9819
imp 9820 89
imp 4968 5175
imp 3435 5179
imp 9823 89
imp 9822 9824
imp 9825 89
imp 5172 9826
imp 5171 9827
imp 7796 4755
imp 9829 89
imp 9830 89
imp 253 9831
imp 9832 89
imp 9833 89
imp 237 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
= 1465 5083
imp 9849 89
all 9850
imp 9851 89
+ 5088 295
= 132 9853
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9852 9858
imp 9859 89
= 1478 5098
imp 9861 89
all 9862
imp 9863 89
+ 5103 267
= 17 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9864 9870
imp 9871 89
imp 9872 89
imp 9860 9873
imp 9874 89
imp 9875 89
imp 5280 9876
imp 9877 89
imp 9878 89
imp 253 9879
imp 9880 89
imp 9881 89
imp 237 9882
imp 9883 89
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
= 894 1206
imp 5392 9897
imp 9896 9898
imp 9848 9899
imp 9828 9900
imp 3562 9901
imp 5161 9902
imp 9821 9903
imp 5152 9904
imp 5149 9905
all 9906
all 9907
all 9908
all 9909
all 9910
= 5157 5411
imp 9912 89
all 9913
imp 9914 89
imp 5178 3565
imp 5174 3697
imp 9917 89
imp 9916 9918
imp 9919 89
imp 5430 9920
imp 5429 9921
= 2324 5083
imp 9923 89
all 9924
imp 9925 89
+ 5088 889
= 132 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
= 2341 5098
imp 9935 89
all 9936
imp 9937 89
+ 5103 293
= 17 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9938 9944
imp 9945 89
imp 9946 89
imp 9934 9947
imp 9948 89
imp 9949 89
imp 7939 9950
imp 9951 89
imp 9952 89
imp 253 9953
imp 9954 89
imp 9955 89
imp 237 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
imp 9961 89
all 9962
imp 9963 89
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 5483 3650
imp 9971 89
imp 9972 89
imp 253 9973
imp 9974 89
imp 9975 89
imp 237 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
= 1206 260
imp 5619 9991
imp 9990 9992
imp 9970 9993
imp 9922 9994
imp 3562 9995
imp 5415 9996
imp 9915 9997
imp 5410 9998
imp 5407 9999
all 10000
all 10001
all 10002
all 10003
all 10004
all 10005
= 3549 5639
imp 10007 89
all 10008
imp 10009 89
imp 5658 3701
imp 5657 10011
imp 5711 3602
imp 10013 89
imp 10014 89
imp 253 10015
imp 10016 89
imp 10017 89
imp 237 10018
imp 10019 89
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 2280 5707
all 10033
all 10034
all 10035
imp 10036 3650
imp 10037 89
imp 10038 89
imp 253 10039
imp 10040 89
imp 10041 89
imp 237 10042
imp 10043 89
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 5874 3671
imp 10056 10057
imp 10032 10058
imp 10012 10059
imp 3562 10060
imp 10010 10061
imp 5643 10062
imp 5638 10063
imp 5635 10064
all 10065
all 10066
all 10067
all 10068
all 10069
all 10070
all 10071
imp 5914 3702
imp 2384 5966
all 10074
all 10075
all 10076
imp 10077 3602
imp 10078 89
imp 10079 89
imp 253 10080
imp 10081 89
imp 10082 89
imp 237 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 2280 5966
all 10098
all 10099
all 10100
imp 10101 3650
imp 10102 89
imp 10103 89
imp 253 10104
imp 10105 89
imp 10106 89
imp 237 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
imp 5970 2486
imp 10122 89
imp 10123 89
imp 253 10124
imp 10125 89
imp 10126 89
imp 237 10127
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
imp 10141 3671
imp 10121 10142
imp 10097 10143
imp 10073 10144
imp 3562 10145
imp 3553 10146
imp 3695 10147
imp 5894 10148
imp 5891 10149
all 10150
all 10151
all 10152
all 10153
all 10154
all 10155
all 10156
all 10157
= 6139 2273
imp 6152 3702
+ 6166 2283
s 10161
+ 10162 1
= 10163 302
imp 10164 89
all 10165
imp 10166 89
+ 307 10161
= 267 10168
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 6199
imp 10176 89
imp 292 10177
imp 276 10178
imp 2384 10179
all 10180
all 10181
all 10182
imp 10183 3602
imp 10184 89
imp 10185 89
imp 253 10186
imp 10187 89
imp 10188 89
imp 237 10189
imp 10190 89
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
all 10201
imp 10202 89
imp 2280 10179
all 10204
all 10205
all 10206
imp 10207 3650
imp 10208 89
imp 10209 89
imp 253 10210
imp 10211 89
imp 10212 89
imp 237 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 2447 10179
all 10228
all 10229
all 10230
imp 10231 2486
imp 10232 89
imp 10233 89
imp 253 10234
imp 10235 89
imp 10236 89
imp 237 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
all 10249
imp 10250 89
imp 10251 3671
imp 10227 10252
imp 10203 10253
imp 10160 10254
imp 3562 10255
imp 3553 10256
imp 3695 10257
imp 10159 10258
imp 6138 10259
all 10260
all 10261
all 10262
all 10263
all 10264
all 10265
all 10266
all 10267
all 10268
spec 3719 889 4030
spec 10269 293 10270
spec 10158 295 10271
spec 10072 260 10272
spec 10006 267 10273
spec 9911 117 10274
spec 9817 17 10275
spec 9680 283 10276
spec 9620 132 10277
spec 9477 5 10278
spec 9325 1 10279
mp 3543 10280 4030
mp 2274 10281 4030
mp 3553 10282 4030
= 5895 2195
imp 10284 89
all 10285
imp 10286 89
= 5895 889
imp 10288 89
all 10289
imp 10290 89
= 3428 5
imp 10292 89
all 10293
imp 10294 89
= 5895 5
imp 10296 89
all 10297
imp 10298 89
imp 10295 10299
imp 10291 10300
= 3428 17
imp 10302 89
all 10303
imp 10304 89
imp 113 10295
imp 10305 10306
all 10307
spec 130 267 4030
spec 10308 295 10309
spec 10301 2533 10310
mp 3985 10311 4030
* 51 293
+ 10313 1
= 10314 2195
imp 10315 89
all 10316
imp 10317 89
= 5895 10313
imp 10319 89
all 10320
imp 10321 89
* 51 889
= 3428 10323
imp 10324 89
all 10325
imp 10326 89
+ 10323 1
= 10328 5
imp 10329 89
all 10330
imp 10331 89
imp 10332 10295
imp 10327 10333
= 4681 17
imp 10335 89
all 10336
imp 10337 89
imp 113 4685
imp 10338 10339
all 10340
* 51 295
spec 130 295 4030
spec 10341 10342 10343
spec 10334 2533 10344
= 295 10342
= 293 1
imp 10347 10295
spec 115 295 4030
spec 10348 10342 10349
= 1 10313
spec 56 295 4030
refl 10342
law 10353
subst 10351 10342 295 10352 10354
mp 10346 10350 10355
mp 10322 10345 10356
+ 2195 1
= 10358 2195
imp 10359 89
all 10360
imp 10361 89
= 10328 9144
imp 10363 89
all 10364
imp 10365 89
+ 9144 1
= 10367 5
imp 10368 89
all 10369
imp 10370 89
imp 10371 10332
imp 10366 10372
+ 4380 1
= 10374 17
imp 10375 89
all 10376
imp 10377 89
= 10374 5
imp 10379 89
all 10380
imp 10381 89
imp 113 10382
imp 10378 10383
all 10384
spec 130 10342 4030
spec 10385 2533 10386
spec 10373 2533 10387
= 5895 293
imp 10389 89
all 10390
imp 10391 89
= 10328 7431
imp 10393 89
all 10394
imp 10395 89
imp 10295 10396
imp 7430 10397
spec 7446 295 7456
spec 10398 295 10399
mp 7430 10400 7459
spec 97 295 4030
mp 10392 10401 10402
mp 10318 10388 10403
= 2533 2533
= 2195 1
imp 10406 10371
spec 115 2533 4030
spec 10407 2533 10408
refl 2533
law 10410
mp 10405 10409 10411
mp 10362 10404 10412
mp 10318 10357 10413
mp 10287 10312 10414
mp 3695 10283 10415
mp 3998 10416 4030
= 8 889
imp 10418 89
all 10419
imp 10420 89
subst 10421 267 221 4030 4030
subst 9037 295 51 4030 10422
mp 9028 9047 10423
mp 9028 9029 10424
intro 10425
intro 10426
mp 9136 4030 10427
= 3544 0
imp 10429 89
all 10430
imp 10431 89
imp 10299 382
imp 3427 10433
spec 9080 267 9081
spec 10434 0 10435
mp 3981 10436 4030
= 295 1
imp 10438 10299
spec 115 267 4030
spec 10439 0 10440
mp 3564 10441 4030
mp 10432 10437 10442
mp 9062 9063 10443
intro 10444
intro 10445
mp 9138 10428 10446
intro 10447
intro 10448
intro 10449
mp 9143 10417 10450
mp 3670 10451 4030
mp 3622 10452 4030
mp 2506 10453 4030
mp 3999 4030 10454
intro 10455
dne 10456
mp 4002 4030 10457
intro 10458
mp 4041 9134 10459
intro 10460
dne 10461
intro 10462
intro 10463
intro 10464
intro 10465
intro 10466
intro 10467
intro 10468
intro 10469
intro 10470
intro 10471
gen 10472
gen 10473
gen 10474
gen 10475
gen 10476
gen 10477
gen 10478
gen 10479
gen 10480
gen 10481
gen 10482
mp 4023 4040 10483
intro 10484
imp 2447 4080
all 10486
all 10487
all 10488
imp 10489 2486
imp 10490 89
imp 10491 89
imp 253 10492
imp 10493 89
imp 10494 89
imp 237 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10512 89
all 10513
spec 4178 260 4249
+ 132 296
+ 260 4954
= 10516 10517
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
all 10522
imp 10523 89
+ 283 7515
+ 267 2507
= 10525 10526
imp 10527 89
all 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
+ 283 117
+ 10534 7515
+ 267 117
+ 10536 2507
= 10535 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
+ 260 17
+ 10545 1329
+ 295 17
+ 10547 7545
= 10546 10548
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
+ 260 1329
+ 295 7545
= 10556 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10555 10564
+ 267 17
+ 10566 897
+ 1805 8089
= 10567 10568
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
+ 267 897
+ 117 8089
= 10576 10577
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
imp 10575 10584
all 10585
+ 138 8204
+ 1805 8206
= 10587 10588
imp 10589 89
all 10590
imp 10591 89
imp 10592 89
all 10593
imp 10594 89
+ 132 8204
+ 117 8206
= 10596 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
imp 10595 10604
all 10605
all 10606
spec 1994 267 4030
spec 10607 117 10608
spec 10586 283 10609
spec 10565 5 10610
+ 0 7515
= 10612 10537
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
all 10617
imp 10618 89
+ 0 2507
= 10535 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
+ 260 132
+ 10628 1329
+ 0 7545
= 10629 10630
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
+ 0 1329
= 10638 7555
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
= 10629 7555
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
all 10650
imp 10651 89
imp 10645 10652
imp 10637 10653
+ 267 283
+ 10655 897
= 10656 10577
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
+ 17 8089
= 8088 10664
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
= 10656 10664
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10671 10678
imp 10663 10679
all 10680
+ 17 8206
= 8205 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
= 10596 10682
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10689 10696
imp 10604 10697
all 10698
all 10699
spec 1868 267 4030
spec 10700 140 10701
spec 10681 0 10702
spec 10654 623 10703
+ 6142 2032
= 255 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 4080
all 10710
all 10711
all 10712
+ 5411 1206
s 10714
* 10715 117
s 10716
= 1465 10717
imp 10718 89
all 10719
imp 10720 89
* 1 10717
+ 10722 295
= 132 10723
imp 10724 89
all 10725
imp 10726 89
imp 10727 89
imp 10721 10728
imp 10729 89
* 10715 5
s 10731
= 1478 10732
imp 10733 89
all 10734
imp 10735 89
* 1 10732
+ 10737 267
= 17 10738
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
imp 10736 10743
imp 10744 89
imp 10745 89
imp 10730 10746
imp 10747 89
imp 10748 89
imp 10713 10749
imp 10750 89
imp 10751 89
imp 253 10752
imp 10753 89
imp 10754 89
imp 237 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
= 3207 4787
imp 10770 89
all 10771
imp 10772 89
+ 4792 894
= 132 10774
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 10773 10779
imp 10780 89
= 2729 4803
imp 10782 89
all 10783
imp 10784 89
+ 4808 896
= 17 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10785 10791
imp 10792 89
imp 10793 89
imp 10781 10794
imp 10795 89
imp 10796 89
imp 9573 10797
imp 10798 89
imp 10799 89
imp 253 10800
imp 10801 89
imp 10802 89
imp 237 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
= 4801 4723
imp 10818 89
all 10819
imp 10820 89
+ 4728 1206
= 132 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10821 10827
imp 10828 89
= 3207 4738
imp 10830 89
all 10831
imp 10832 89
+ 4743 894
= 17 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10833 10839
imp 10840 89
imp 10841 89
imp 10829 10842
imp 10843 89
imp 10844 89
imp 4720 10845
imp 10846 89
imp 10847 89
imp 253 10848
imp 10849 89
imp 10850 89
imp 237 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
all 10863
imp 10864 89
imp 2685 4148
all 10866
all 10867
all 10868
= 939 2747
imp 10870 89
all 10871
imp 10872 89
+ 2752 260
= 17 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10873 10879
imp 10880 89
imp 10881 89
imp 9279 10882
imp 10883 89
imp 10884 89
imp 10869 10885
imp 10886 89
imp 10887 89
imp 253 10888
imp 10889 89
imp 10890 89
imp 237 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
+ 6365 2030
= 255 10906
imp 10907 89
all 10908
imp 10909 89
imp 10910 4148
all 10911
all 10912
all 10913
+ 5639 1204
s 10915
* 10916 117
s 10917
= 2341 10918
imp 10919 89
all 10920
imp 10921 89
* 1 10918
+ 10923 293
= 132 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10922 10929
imp 10930 89
* 10916 5
s 10932
= 956 10933
imp 10934 89
all 10935
imp 10936 89
* 1 10933
+ 10938 283
= 17 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10937 10944
imp 10945 89
imp 10946 89
imp 10931 10947
imp 10948 89
imp 10949 89
imp 10914 10950
imp 10951 89
imp 10952 89
imp 253 10953
imp 10954 89
imp 10955 89
imp 237 10956
imp 10957 89
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 10637
imp 10905 10971
imp 10865 10972
imp 4932 10973
= 4784 5083
imp 10975 89
all 10976
imp 10977 89
+ 5088 1204
= 132 10979
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
imp 10978 10984
imp 10985 89
= 4801 5098
imp 10987 89
all 10988
imp 10989 89
+ 5103 1206
= 17 10991
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10990 10996
imp 10997 89
imp 10998 89
imp 10986 10999
imp 11000 89
imp 11001 89
imp 5080 11002
imp 11003 89
imp 11004 89
imp 253 11005
imp 11006 89
imp 11007 89
imp 237 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
all 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 3163 4995
all 11023
all 11024
all 11025
imp 11026 8441
imp 11027 89
imp 11028 89
imp 253 11029
imp 11030 89
imp 11031 89
imp 237 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
all 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
+ 6584 2281
= 255 11047
imp 11048 89
all 11049
imp 11050 89
imp 11051 4995
all 11052
all 11053
all 11054
+ 5896 1533
s 11056
* 11057 117
s 11058
= 939 11059
imp 11060 89
all 11061
imp 11062 89
* 1 11059
+ 11064 260
= 132 11065
imp 11066 89
all 11067
imp 11068 89
imp 11069 89
imp 11063 11070
imp 11071 89
* 11057 5
s 11073
= 956 11074
imp 11075 89
all 11076
imp 11077 89
* 1 11074
+ 11079 283
= 17 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11078 11085
imp 11086 89
imp 11087 89
imp 11072 11088
imp 11089 89
imp 11090 89
imp 11055 11091
imp 11092 89
imp 11093 89
imp 253 11094
imp 11095 89
imp 11096 89
imp 237 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
+ 2631 897
+ 0 8089
= 11112 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
all 11118
imp 11119 89
imp 11111 11120
imp 11046 11121
imp 11022 11122
imp 4943 11123
all 11124
= 5024 5340
imp 11126 89
all 11127
imp 11128 89
+ 5345 1533
= 132 11130
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11129 11135
imp 11136 89
= 4784 5355
imp 11138 89
all 11139
imp 11140 89
+ 5360 1204
= 17 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 11141 11147
imp 11148 89
imp 11149 89
imp 11137 11150
imp 11151 89
imp 11152 89
imp 5337 11153
imp 11154 89
imp 11155 89
imp 253 11156
imp 11157 89
imp 11158 89
imp 237 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
all 11171
imp 11172 89
imp 4779 5224
all 11174
all 11175
all 11176
= 2341 4787
imp 11178 89
all 11179
imp 11180 89
+ 4792 293
= 132 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
imp 11189 8579
imp 11190 89
imp 11191 89
imp 11177 11192
imp 11193 89
imp 11194 89
imp 253 11195
imp 11196 89
imp 11197 89
imp 237 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
* 221 4110
+ 11213 2686
= 255 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 5224
all 11219
all 11220
all 11221
s 10705
* 11223 117
s 11224
= 939 11225
imp 11226 89
all 11227
imp 11228 89
* 1 11225
+ 11230 260
= 132 11231
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
imp 11229 11236
imp 11237 89
* 11223 5
s 11239
= 956 11240
imp 11241 89
all 11242
imp 11243 89
* 1 11240
+ 11245 283
= 17 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11244 11251
imp 11252 89
imp 11253 89
imp 11238 11254
imp 11255 89
imp 11256 89
imp 11222 11257
imp 11258 89
imp 11259 89
imp 253 11260
imp 11261 89
imp 11262 89
imp 237 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
+ 7863 8204
+ 0 8206
= 11278 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
all 11284
imp 11285 89
imp 11277 11286
imp 11212 11287
imp 11173 11288
imp 5152 11289
all 11290
all 11291
= 5281 5567
imp 11293 89
all 11294
imp 11295 89
+ 5572 2032
= 132 11297
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 11296 11302
imp 11303 89
= 5024 5582
imp 11305 89
all 11306
imp 11307 89
+ 5587 1533
= 17 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 11308 11314
imp 11315 89
imp 11316 89
imp 11304 11317
imp 11318 89
imp 11319 89
imp 5564 11320
imp 11321 89
imp 11322 89
imp 253 11323
imp 11324 89
imp 11325 89
imp 237 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 4716 5479
all 11341
all 11342
all 11343
imp 11344 9763
imp 11345 89
imp 11346 89
imp 253 11347
imp 11348 89
imp 11349 89
imp 237 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
* 221 4179
+ 11365 3164
= 255 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 5479
all 11371
all 11372
all 11373
s 10906
* 11375 117
s 11376
= 939 11377
imp 11378 89
all 11379
imp 11380 89
* 1 11377
+ 11382 260
= 132 11383
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 11381 11388
imp 11389 89
* 11375 5
s 11391
= 956 11392
imp 11393 89
all 11394
imp 11395 89
* 1 11392
+ 11397 283
= 17 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11396 11403
imp 11404 89
imp 11405 89
imp 11390 11406
imp 11407 89
imp 11408 89
imp 11374 11409
imp 11410 89
imp 11411 89
imp 253 11412
imp 11413 89
imp 11414 89
imp 237 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
all 11427
imp 11428 89
+ 2631 1207
* 1206 1
+ 0 11431
= 11430 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11429 11439
imp 11364 11440
imp 11340 11441
imp 5410 11442
all 11443
all 11444
all 11445
= 5508 5822
imp 11447 89
all 11448
imp 11449 89
+ 5827 2030
= 132 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11450 11456
imp 11457 89
= 2341 5837
imp 11459 89
all 11460
imp 11461 89
+ 5842 293
= 17 11463
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 11462 11468
imp 11469 89
imp 11470 89
imp 11458 11471
imp 11472 89
imp 11473 89
imp 5819 11474
imp 11475 89
imp 11476 89
imp 253 11477
imp 11478 89
imp 11479 89
imp 237 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
imp 5076 5707
all 11495
all 11496
all 11497
imp 11498 9876
imp 11499 89
imp 11500 89
imp 253 11501
imp 11502 89
imp 11503 89
imp 237 11504
imp 11505 89
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
* 221 5186
+ 11519 4042
= 255 11520
imp 11521 89
all 11522
imp 11523 89
imp 11524 5707
all 11525
all 11526
all 11527
s 11047
* 11529 117
s 11530
= 939 11531
imp 11532 89
all 11533
imp 11534 89
* 1 11531
+ 11536 260
= 132 11537
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
imp 11535 11542
imp 11543 89
* 11529 5
s 11545
= 956 11546
imp 11547 89
all 11548
imp 11549 89
* 1 11546
+ 11551 283
= 17 11552
imp 11553 89
all 11554
imp 11555 89
imp 11556 89
imp 11550 11557
imp 11558 89
imp 11559 89
imp 11544 11560
imp 11561 89
imp 11562 89
imp 11528 11563
imp 11564 89
imp 11565 89
imp 253 11566
imp 11567 89
imp 11568 89
imp 237 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
+ 2631 1535
* 1204 1
+ 0 11585
= 11584 11586
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11583 11593
imp 11518 11594
imp 11494 11595
imp 5638 11596
all 11597
all 11598
all 11599
all 11600
= 2324 6068
imp 11602 89
all 11603
imp 11604 89
+ 6073 889
= 132 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11605 11611
imp 11612 89
imp 11613 8136
imp 11614 89
imp 11615 89
imp 6065 11616
imp 11617 89
imp 11618 89
imp 253 11619
imp 11620 89
imp 11621 89
imp 237 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 5333 5966
all 11637
all 11638
all 11639
= 1465 5340
imp 11641 89
all 11642
imp 11643 89
+ 5345 295
= 132 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11644 11650
imp 11651 89
imp 11652 5533
imp 11653 89
imp 11654 89
imp 11640 11655
imp 11656 89
imp 11657 89
imp 253 11658
imp 11659 89
imp 11660 89
imp 237 11661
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
imp 11672 89
all 11673
imp 11674 89
* 221 5441
+ 11676 4110
= 255 11677
imp 11678 89
all 11679
imp 11680 89
imp 11681 5966
all 11682
all 11683
all 11684
s 11214
* 11686 117
s 11687
= 939 11688
imp 11689 89
all 11690
imp 11691 89
* 1 11688
+ 11693 260
= 132 11694
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
imp 11692 11699
imp 11700 89
* 11686 5
s 11702
= 956 11703
imp 11704 89
all 11705
imp 11706 89
* 1 11703
+ 11708 283
= 17 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 11707 11714
imp 11715 89
imp 11716 89
imp 11701 11717
imp 11718 89
imp 11719 89
imp 11685 11720
imp 11721 89
imp 11722 89
imp 253 11723
imp 11724 89
imp 11725 89
imp 237 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11740 2642
imp 11675 11741
imp 11636 11742
imp 5894 11743
all 11744
all 11745
all 11746
all 11747
all 11748
imp 2280 6203
all 11750
all 11751
all 11752
imp 11753 3650
imp 11754 89
imp 11755 89
imp 253 11756
imp 11757 89
imp 11758 89
imp 237 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
* 221 5669
+ 11774 1204
= 255 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 6203
all 11780
all 11781
all 11782
+ 11365 896
s 11784
* 11785 117
s 11786
= 939 11787
imp 11788 89
all 11789
imp 11790 89
* 1 11787
+ 11792 260
= 132 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11791 11798
imp 11799 89
* 11785 5
s 11801
= 956 11802
imp 11803 89
all 11804
imp 11805 89
* 1 11802
+ 11807 283
= 17 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11806 11813
imp 11814 89
imp 11815 89
imp 11800 11816
imp 11817 89
imp 11818 89
imp 11783 11819
imp 11820 89
imp 11821 89
imp 253 11822
imp 11823 89
imp 11824 89
imp 237 11825
imp 11826 89
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
imp 11839 2642
imp 11773 11840
imp 8277 11841
imp 6141 11842
all 11843
all 11844
all 11845
all 11846
all 11847
all 11848
imp 2384 6421
all 11850
all 11851
all 11852
imp 11853 3602
imp 11854 89
imp 11855 89
imp 253 11856
imp 11857 89
imp 11858 89
imp 237 11859
imp 11860 89
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 3782 6421
all 11874
all 11875
all 11876
imp 11877 3822
imp 11878 89
imp 11879 89
imp 253 11880
imp 11881 89
imp 11882 89
imp 237 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 11894 89
all 11895
imp 11896 89
imp 11897 2642
imp 6497 11898
imp 11873 11899
imp 6364 11900
all 11901
all 11902
all 11903
all 11904
all 11905
all 11906
all 11907
= 6581 3727
+ 6598 2033
s 11910
+ 11911 1
= 11912 302
imp 11913 89
all 11914
imp 11915 89
+ 307 11910
= 267 11917
imp 11918 89
all 11919
imp 11920 89
imp 11921 89
imp 11916 11922
imp 11923 89
imp 11924 6631
imp 11925 89
imp 292 11926
imp 276 11927
imp 2384 11928
all 11929
all 11930
all 11931
imp 11932 3602
imp 11933 89
imp 11934 89
imp 253 11935
imp 11936 89
imp 11937 89
imp 237 11938
imp 11939 89
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
all 11950
imp 11951 89
imp 2280 11928
all 11953
all 11954
all 11955
imp 11956 3650
imp 11957 89
imp 11958 89
imp 253 11959
imp 11960 89
imp 11961 89
imp 237 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
all 11974
imp 11975 89
imp 3782 11928
all 11977
all 11978
all 11979
imp 11980 3822
imp 11981 89
imp 11982 89
imp 253 11983
imp 11984 89
imp 11985 89
imp 237 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
imp 11997 89
all 11998
imp 11999 89
imp 12000 2642
imp 11976 12001
imp 11952 12002
imp 11909 12003
all 12004
all 12005
all 12006
all 12007
all 12008
all 12009
all 12010
all 12011
spec 3855 1206 4030
spec 12012 894 12013
spec 11908 896 12014
spec 11849 295 12015
spec 11749 267 12016
spec 11601 260 12017
spec 11446 5 12018
spec 11292 1 12019
spec 11125 117 12020
spec 10974 17 12021
mp 9484 12022 4030
mp 10817 12023 4030
mp 10509 12024 4030
= 255 295
imp 12026 89
all 12027
imp 12028 89
imp 12029 4148
all 12030
all 12031
all 12032
* 709 117
s 12034
= 2341 12035
imp 12036 89
all 12037
imp 12038 89
* 1 12035
+ 12040 293
= 132 12041
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 12039 12046
imp 12047 89
* 709 5
s 12049
= 1465 12050
imp 12051 89
all 12052
imp 12053 89
* 1 12050
+ 12055 295
= 17 12056
imp 12057 89
all 12058
imp 12059 89
imp 12060 89
imp 12054 12061
imp 12062 89
imp 12063 89
imp 12048 12064
imp 12065 89
imp 12066 89
imp 12033 12067
imp 12068 89
imp 12069 89
imp 253 12070
imp 12071 89
imp 12072 89
imp 237 12073
imp 12074 89
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
+ 4292 295
+ 12088 889
= 4254 12089
+ 2186 293
+ 12091 1
= 3428 12092
= 889 12091
imp 12093 12094
= 4681 8
= 896 5
imp 12096 12097
all 12098
spec 40 293 4030
spec 12099 12088 12100
spec 12095 889 12101
= 4708 1
+ 295 889
+ 4292 12104
+ 293 896
+ 2186 12106
= 12107 1
+ 889 4353
+ 295 12109
+ 12091 896
= 1 12111
= 12111 1
+ 295 4353
+ 12114 889
+ 293 4359
+ 12116 896
= 12117 1
+ 4353 889
+ 295 12119
+ 4359 896
+ 293 12121
= 12122 5895
= 12121 1
+ 896 4708
+ 894 4681
+ 896 4361
= 12126 12127
+ 5 4948
= 4366 12129
all 12130
spec 34 896 4030
spec 12131 889 12132
spec 12128 896 12133
+ 896 889
+ 896 12135
+ 894 896
+ 894 12137
= 12138 4361
+ 1 894
= 4361 12140
spec 15 896 4030
spec 12141 889 12142
refl 12136
law 12144
subst 12139 12135 4708 12143 12145
spec 4363 889 4370
subst 12124 12136 12125 12146 12147
subst 12124 12125 12109 12134 12148
refl 12120
law 12150
subst 12123 12119 12109 12149 12151
+ 12116 1
+ 293 4360
= 12153 12154
+ 889 5
+ 12156 1
+ 889 8
= 12157 12158
all 12159
spec 23 295 4030
spec 12160 4353 12161
spec 12155 889 12162
subst 12118 12120 12110 12152 12163
= 12111 7201
= 12091 1
+ 4353 295
+ 4359 293
= 12168 1
+ 295 896
+ 896 12170
+ 894 5895
+ 293 4361
= 12172 12173
spec 12131 295 12132
spec 12174 896 12175
+ 896 295
+ 896 12177
+ 894 2103
= 12179 4361
spec 12141 295 12142
refl 12178
law 12182
subst 12180 12177 12170 12181 12183
spec 4363 295 4370
subst 12169 12178 12171 12184 12185
subst 12169 12171 12114 12176 12186
+ 1 293
= 12091 12188
refl 12088
law 12190
subst 12189 4292 4353 4431 12191
subst 12166 12167 12114 12187 12192
refl 12089
law 12194
subst 12165 12088 12114 12193 12195
subst 12113 12115 12110 12164 12196
subst 12112 12089 12110 12197 12195
+ 4353 12104
+ 4359 12106
= 12200 1
+ 295 4708
+ 896 12202
+ 896 894
+ 293 12204
+ 894 12205
= 12206 1
+ 295 12125
+ 894 12204
+ 293 12209
= 12210 5895
refl 12208
law 12212
subst 12211 12125 12109 12134 12213
spec 12174 4708 12175
subst 12207 12208 12110 12214 12215
+ 896 12104
+ 896 12217
+ 894 12106
+ 894 12219
= 12220 4361
= 12219 1
+ 295 12135
+ 293 12137
= 12224 5895
refl 12223
law 12226
subst 12225 12135 4708 12143 12227
spec 12174 889 12175
subst 12222 12223 12202 12228 12229
refl 12218
law 12231
subst 12221 12217 12202 12230 12232
spec 4363 12104 4370
subst 12201 12218 12203 12233 12234
subst 12201 12203 12110 12216 12235
+ 1 12106
= 12107 12237
refl 12105
law 12239
subst 12238 4292 4353 4431 12240
subst 12108 12199 12110 12236 12241
subst 12108 12110 12089 12198 12242
+ 1 1
= 12244 12237
= 1 2186
= 1 12106
refl 12104
law 12248
subst 12247 12104 4292 4030 12249
subst 12246 4292 12104 12250 4429
+ 12104 12104
refl 12252
law 12253
subst 12245 12104 4292 12251 12254
subst 4357 12105 12089 12243 12255
subst 4352 4338 12089 12256 4569
subst 12103 4255 12089 12257 4030
mp 12090 12102 12258
subst 12087 293 12088 12259 4030
mp 10769 12025 12260
mp 10627 10704 12261
+ 10536 7515
= 12263 10620
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
+ 295 132
+ 12271 1329
= 12272 7555
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
+ 17 1329
+ 12271 7545
= 12280 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
all 12286
imp 12287 89
imp 12279 12288
+ 17 897
= 12290 10577
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
all 12295
imp 12296 89
imp 10671 12297
all 12298
spec 1795 267 4030
spec 12299 623 12300
spec 12289 0 12301
refl 0
law 12303
= 12280 10630
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
+ 5 283
= 1 10545
+ 1 260
= 2951 12314
spec 15 283 4030
spec 12315 5 12316
refl 623
law 12318
subst 12313 623 12312 12317 12319
imp 9534 6453
imp 12321 89
imp 12322 89
imp 253 12323
imp 12324 89
imp 12325 89
imp 237 12326
imp 12327 89
imp 12328 89
all 12329
imp 12330 89
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
= 12104 4292
= 12106 2186
= 2729 4787
imp 12343 89
all 12344
imp 12345 89
+ 4792 896
= 132 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12346 12352
imp 12353 89
= 2324 4803
imp 12355 89
all 12356
imp 12357 89
+ 4808 889
= 17 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12358 12364
imp 12365 89
imp 12366 89
imp 12354 12367
imp 12368 89
imp 12369 89
imp 4783 12370
imp 12371 89
imp 12372 89
imp 253 12373
imp 12374 89
imp 12375 89
imp 237 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 10869 9295
imp 12391 89
imp 12392 89
imp 253 12393
imp 12394 89
imp 12395 89
imp 237 12396
imp 12397 89
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
all 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
all 12408
imp 12409 89
+ 132 295
+ 12411 1329
= 12412 10630
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 12410 12419
imp 12390 12420
imp 10865 12421
imp 12342 12422
imp 4932 12423
+ 889 894
= 12425 4269
= 3207 4723
imp 12427 89
all 12428
imp 12429 89
+ 4728 894
= 132 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12430 12436
imp 12437 89
= 2729 4738
imp 12439 89
all 12440
imp 12441 89
+ 4743 896
= 17 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12442 12448
imp 12449 89
imp 12450 89
imp 12438 12451
imp 12452 89
imp 12453 89
imp 5023 12454
imp 12455 89
imp 12456 89
imp 253 12457
imp 12458 89
imp 12459 89
imp 237 12460
imp 12461 89
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
all 12469
imp 12470 89
imp 12471 89
all 12472
imp 12473 89
imp 11026 9446
imp 12475 89
imp 12476 89
imp 253 12477
imp 12478 89
imp 12479 89
imp 237 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
+ 117 293
+ 12495 897
= 12496 11113
imp 12497 89
all 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 12494 12503
imp 12474 12504
imp 11022 12505
imp 12426 12506
imp 4943 12507
all 12508
+ 896 1206
= 12510 4599
= 4801 5083
imp 12512 89
all 12513
imp 12514 89
+ 5088 1206
= 132 12516
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 12515 12521
imp 12522 89
imp 12523 9873
imp 12524 89
imp 12525 89
imp 5280 12526
imp 12527 89
imp 12528 89
imp 253 12529
imp 12530 89
imp 12531 89
imp 237 12532
imp 12533 89
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 11177 9588
imp 12547 89
imp 12548 89
imp 253 12549
imp 12550 89
imp 12551 89
imp 237 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
all 12561
imp 12562 89
imp 12563 89
all 12564
imp 12565 89
+ 4260 8204
= 12567 11279
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12566 12574
imp 12546 12575
imp 11173 12576
imp 12511 12577
imp 5152 12578
all 12579
all 12580
+ 894 1204
= 12582 3777
imp 5507 11655
imp 12584 89
imp 12585 89
imp 253 12586
imp 12587 89
imp 12588 89
imp 237 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
all 12601
imp 12602 89
imp 11344 7824
imp 12604 89
imp 12605 89
imp 253 12606
imp 12607 89
imp 12608 89
imp 237 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 12623 11439
imp 12603 12624
imp 11340 12625
imp 12583 12626
imp 5410 12627
all 12628
all 12629
all 12630
+ 1206 1533
= 12632 5411
imp 11498 7954
imp 12634 89
imp 12635 89
imp 253 12636
imp 12637 89
imp 12638 89
imp 237 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 12653 11593
imp 5811 12654
imp 11494 12655
imp 12633 12656
imp 5638 12657
all 12658
all 12659
all 12660
all 12661
+ 1204 2032
= 12663 5639
imp 11640 5372
imp 12665 89
imp 12666 89
imp 253 12667
imp 12668 89
imp 12669 89
imp 237 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 2642
imp 6057 12685
imp 11636 12686
imp 12664 12687
imp 5894 12688
all 12689
all 12690
all 12691
all 12692
all 12693
+ 260 2030
= 12695 5896
imp 11753 2610
imp 12697 89
imp 12698 89
imp 253 12699
imp 12700 89
imp 12701 89
imp 237 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
all 12714
imp 12715 89
imp 12716 2642
imp 6279 12717
imp 8277 12718
imp 12696 12719
imp 6141 12720
all 12721
all 12722
all 12723
all 12724
all 12725
all 12726
= 2275 6142
imp 11853 2423
imp 12729 89
imp 12730 89
imp 253 12731
imp 12732 89
imp 12733 89
imp 237 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
all 12746
imp 12747 89
imp 6477 2610
imp 12749 89
imp 12750 89
imp 253 12751
imp 12752 89
imp 12753 89
imp 237 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 2642
imp 12748 12769
imp 8413 12770
imp 12728 12771
imp 6364 12772
all 12773
all 12774
all 12775
all 12776
all 12777
all 12778
all 12779
imp 2447 6635
all 12781
all 12782
all 12783
imp 12784 2562
imp 12785 89
imp 12786 89
imp 253 12787
imp 12788 89
imp 12789 89
imp 237 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
all 12802
imp 12803 89
imp 6639 2423
imp 12805 89
imp 12806 89
imp 253 12807
imp 12808 89
imp 12809 89
imp 237 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 6663 2610
imp 12825 89
imp 12826 89
imp 253 12827
imp 12828 89
imp 12829 89
imp 237 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 12841 89
all 12842
imp 12843 89
imp 12844 2642
imp 12824 12845
imp 12804 12846
imp 2534 12847
imp 6583 12848
all 12849
all 12850
all 12851
all 12852
all 12853
all 12854
all 12855
all 12856
= 6767 2273
+ 6773 2283
s 12859
+ 12860 1
= 12861 302
imp 12862 89
all 12863
imp 12864 89
+ 307 12859
= 267 12866
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
imp 12865 12871
imp 12872 89
imp 12873 6806
imp 12874 89
imp 292 12875
imp 276 12876
imp 2447 12877
all 12878
all 12879
all 12880
imp 12881 2562
imp 12882 89
imp 12883 89
imp 253 12884
imp 12885 89
imp 12886 89
imp 237 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 2384 12877
all 12902
all 12903
all 12904
imp 12905 2423
imp 12906 89
imp 12907 89
imp 253 12908
imp 12909 89
imp 12910 89
imp 237 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
all 12923
imp 12924 89
imp 2280 12877
all 12926
all 12927
all 12928
imp 12929 2610
imp 12930 89
imp 12931 89
imp 253 12932
imp 12933 89
imp 12934 89
imp 237 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
all 12947
imp 12948 89
imp 12949 2642
imp 12925 12950
imp 12901 12951
imp 2534 12952
imp 12858 12953
all 12954
all 12955
all 12956
all 12957
all 12958
all 12959
all 12960
all 12961
all 12962
spec 2657 1206 4030
spec 12963 894 12964
spec 12857 896 12965
spec 12780 889 12966
spec 12727 295 12967
spec 12694 267 12968
spec 12662 260 12969
spec 12631 283 12970
spec 12581 132 12971
spec 12509 5 12972
spec 12424 1 12973
mp 9484 12974 4030
mp 12341 12975 4030
mp 10817 12976 4030
mp 12340 12977 4030
mp 10509 12978 4030
subst 12311 12312 623 12320 12979
subst 12279 0 0 12304 12980
mp 12270 12302 12981
mp 10619 12262 12982
mp 10544 10611 12983
mp 10533 4030 12984
intro 12985
gen 12986
mp 10511 4030 12987
intro 12988
dne 12989
mp 10524 4030 12990
intro 12991
gen 12992
mp 10514 10515 12993
intro 12994
dne 12995
intro 12996
intro 12997
intro 12998
intro 12999
intro 13000
intro 13001
gen 13002
gen 13003
gen 13004
gen 13005
gen 13006
gen 13007
gen 13008
gen 13009
gen 13010
gen 13011
gen 13012
gen 13013
mp 3977 10485 13014
intro 13015
= 255 5639
imp 13017 89
all 13018
imp 13019 89
imp 13020 2724
all 13021
all 13022
all 13023
s 4599
* 13025 117
s 13026
= 939 13027
imp 13028 89
all 13029
imp 13030 89
* 1 13027
+ 13032 260
= 132 13033
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
imp 13031 13038
imp 13039 89
* 13025 5
s 13041
= 956 13042
imp 13043 89
all 13044
imp 13045 89
* 1 13042
+ 13047 283
= 17 13048
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 13046 13053
imp 13054 89
imp 13055 89
imp 13040 13056
imp 13057 89
imp 13058 89
imp 13024 13059
imp 13060 89
imp 13061 89
imp 253 13062
imp 13063 89
imp 13064 89
imp 237 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 893 3202
all 13085
all 13086
all 13087
imp 13088 975
imp 13089 89
imp 13090 89
imp 253 13091
imp 13092 89
imp 13093 89
imp 237 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
* 221 267
+ 4043 897
s 13116
+ 13117 1
= 13118 302
imp 13119 89
all 13120
imp 13121 89
+ 307 13116
= 267 13123
imp 13124 89
all 13125
imp 13126 89
imp 13127 89
imp 13122 13128
imp 13129 89
imp 13130 4076
imp 13131 89
imp 292 13132
imp 276 13133
imp 893 13134
all 13135
all 13136
all 13137
imp 13138 975
imp 13139 89
imp 13140 89
imp 253 13141
imp 13142 89
imp 13143 89
imp 237 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
all 13164
spec 1082 293 4030
spec 13165 295 13166
spec 13114 13115 13167
+ 132 260
+ 13169 296
+ 0 4954
= 13170 13171
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
+ 283 267
+ 13179 7515
= 13180 10620
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
= 4954 13169
imp 13188 89
all 13189
imp 13190 89
= 2507 5
imp 13192 89
all 13193
imp 13194 89
imp 13195 12311
spec 1803 267 4030
spec 13196 2631 13197
+ 5 51
* 13199 283
* 889 132
* 1 13201
+ 13200 13202
* 1997 260
* 896 283
* 5 13205
+ 13204 13206
= 13207 1
* 7545 132
+ 1448 13209
+ 13210 283
= 12314 13169
* 897 283
+ 3107 13213
= 1 13214
= 117 13210
* 5 132
* 1 283
+ 13217 13218
= 17 13219
imp 13220 89
imp 13216 13221
+ 5639 2032
= 255 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 2724
all 13228
all 13229
all 13230
+ 4599 1206
s 13232
* 13233 117
s 13234
= 1465 13235
imp 13236 89
all 13237
imp 13238 89
* 1 13235
+ 13240 295
= 132 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13239 13246
imp 13247 89
* 13233 5
s 13249
= 1478 13250
imp 13251 89
all 13252
imp 13253 89
* 1 13250
+ 13255 267
= 17 13256
imp 13257 89
all 13258
imp 13259 89
imp 13260 89
imp 13254 13261
imp 13262 89
imp 13263 89
imp 13248 13264
imp 13265 89
imp 13266 89
imp 13231 13267
imp 13268 89
imp 13269 89
imp 253 13270
imp 13271 89
imp 13272 89
imp 237 13273
imp 13274 89
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 2788 2562
imp 13288 89
imp 13289 89
imp 253 13290
imp 13291 89
imp 13292 89
imp 237 13293
imp 13294 89
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
all 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 3266 2764
imp 13308 89
imp 13309 89
imp 253 13310
imp 13311 89
imp 13312 89
imp 237 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
all 13325
imp 13326 89
+ 5896 2030
= 255 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 3202
all 13333
all 13334
all 13335
s 3778
* 13337 117
s 13338
= 2341 13339
imp 13340 89
all 13341
imp 13342 89
* 1 13339
+ 13344 293
= 132 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 13343 13350
imp 13351 89
* 13337 5
s 13353
= 956 13354
imp 13355 89
all 13356
imp 13357 89
* 1 13354
+ 13359 283
= 17 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13358 13365
imp 13366 89
imp 13367 89
imp 13352 13368
imp 13369 89
imp 13370 89
imp 13336 13371
imp 13372 89
imp 13373 89
imp 253 13374
imp 13375 89
imp 13376 89
imp 237 13377
imp 13378 89
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
= 132 13214
+ 1441 1303
= 1 13393
imp 13394 89
imp 13392 13395
imp 13396 89
imp 13391 13397
imp 13327 13398
imp 9534 3242
imp 13400 89
imp 13401 89
imp 253 13402
imp 13403 89
imp 13404 89
imp 237 13405
imp 13406 89
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
+ 6142 2281
= 255 13420
imp 13421 89
all 13422
imp 13423 89
imp 13424 4080
all 13425
all 13426
all 13427
+ 5411 1533
s 13429
* 13430 117
s 13431
= 939 13432
imp 13433 89
all 13434
imp 13435 89
* 1 13432
+ 13437 260
= 132 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
imp 13436 13443
imp 13444 89
* 13430 5
s 13446
= 956 13447
imp 13448 89
all 13449
imp 13450 89
* 1 13447
+ 13452 283
= 17 13453
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 13451 13458
imp 13459 89
imp 13460 89
imp 13445 13461
imp 13462 89
imp 13463 89
imp 13428 13464
imp 13465 89
imp 13466 89
imp 253 13467
imp 13468 89
imp 13469 89
imp 237 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
* 117 267
* 894 17
* 13486 260
+ 13485 13487
= 5 13488
* 17 267
+ 3103 13490
= 1 13491
imp 13492 89
imp 13489 13493
imp 13494 89
imp 13484 13495
imp 13419 13496
all 13497
imp 7689 8579
imp 13499 89
imp 13500 89
imp 4783 13501
imp 13502 89
imp 13503 89
imp 253 13504
imp 13505 89
imp 13506 89
imp 237 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
+ 6365 2686
= 255 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 4148
all 13527
all 13528
all 13529
s 13223
* 13531 117
s 13532
= 939 13533
imp 13534 89
all 13535
imp 13536 89
* 1 13533
+ 13538 260
= 132 13539
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 13537 13544
imp 13545 89
* 13531 5
s 13547
= 956 13548
imp 13549 89
all 13550
imp 13551 89
* 1 13548
+ 13553 283
= 17 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13552 13559
imp 13560 89
imp 13561 89
imp 13546 13562
imp 13563 89
imp 13564 89
imp 13530 13565
imp 13566 89
imp 13567 89
imp 253 13568
imp 13569 89
imp 13570 89
imp 237 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
* 132 295
* 1206 117
* 13587 17
+ 13586 13588
= 5 13589
* 117 295
+ 151 13591
= 1 13592
imp 13593 89
imp 13590 13594
imp 13595 89
imp 13585 13596
imp 13521 13597
all 13598
all 13599
+ 6584 3164
= 255 13601
imp 13602 89
all 13603
imp 13604 89
imp 13605 4995
all 13606
all 13607
all 13608
s 13328
* 13610 117
s 13611
= 939 13612
imp 13613 89
all 13614
imp 13615 89
* 1 13612
+ 13617 260
= 132 13618
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13616 13623
imp 13624 89
* 13610 5
s 13626
= 956 13627
imp 13628 89
all 13629
imp 13630 89
* 1 13627
+ 13632 283
= 17 13633
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 13631 13638
imp 13639 89
imp 13640 89
imp 13625 13641
imp 13642 89
imp 13643 89
imp 13609 13644
imp 13645 89
imp 13646 89
imp 253 13647
imp 13648 89
imp 13649 89
imp 237 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
* 1204 132
* 13665 17
+ 2164 13666
= 5 13667
+ 3104 1906
= 1 13669
imp 13670 89
imp 13668 13671
imp 13672 89
imp 13664 13673
imp 9783 13674
all 13675
all 13676
all 13677
imp 1203 5224
all 13679
all 13680
all 13681
imp 13682 1494
imp 13683 89
imp 13684 89
imp 253 13685
imp 13686 89
imp 13687 89
imp 237 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
+ 11213 894
= 255 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 5224
all 13708
all 13709
all 13710
+ 6142 293
s 13712
* 13713 117
s 13714
= 939 13715
imp 13716 89
all 13717
imp 13718 89
* 1 13715
+ 13720 260
= 132 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
imp 13719 13726
imp 13727 89
* 13713 5
s 13729
= 956 13730
imp 13731 89
all 13732
imp 13733 89
* 1 13730
+ 13735 283
= 17 13736
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
imp 13734 13741
imp 13742 89
imp 13743 89
imp 13728 13744
imp 13745 89
imp 13746 89
imp 13711 13747
imp 13748 89
imp 13749 89
imp 253 13750
imp 13751 89
imp 13752 89
imp 237 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
all 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
* 1533 283
* 13768 17
+ 2159 13769
= 5 13770
imp 13771 2167
imp 13772 89
imp 13767 13773
imp 13702 13774
all 13775
all 13776
all 13777
all 13778
= 255 5896
imp 13780 89
all 13781
imp 13782 89
imp 13783 3202
all 13784
all 13785
all 13786
s 3777
* 13788 117
s 13789
= 1478 13790
imp 13791 89
all 13792
imp 13793 89
* 1 13790
+ 13795 267
= 132 13796
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13794 13801
imp 13802 89
* 13788 5
s 13804
= 956 13805
imp 13806 89
all 13807
imp 13808 89
* 1 13805
+ 13810 283
= 17 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13809 13816
imp 13817 89
imp 13818 89
imp 13803 13819
imp 13820 89
imp 13821 89
imp 13787 13822
imp 13823 89
imp 13824 89
imp 253 13825
imp 13826 89
imp 13827 89
imp 237 13828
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
imp 13839 89
all 13840
imp 13841 89
imp 1203 5479
all 13843
all 13844
all 13845
imp 13846 1494
imp 13847 89
imp 13848 89
imp 253 13849
imp 13850 89
imp 13851 89
imp 237 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
+ 11365 894
= 255 13867
imp 13868 89
all 13869
imp 13870 89
imp 13871 5479
all 13872
all 13873
all 13874
+ 6365 293
s 13876
* 13877 117
s 13878
= 939 13879
imp 13880 89
all 13881
imp 13882 89
* 1 13879
+ 13884 260
= 132 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13883 13890
imp 13891 89
* 13877 5
s 13893
= 956 13894
imp 13895 89
all 13896
imp 13897 89
* 1 13894
+ 13899 283
= 17 13900
imp 13901 89
all 13902
imp 13903 89
imp 13904 89
imp 13898 13905
imp 13906 89
imp 13907 89
imp 13892 13908
imp 13909 89
imp 13910 89
imp 13875 13911
imp 13912 89
imp 13913 89
imp 253 13914
imp 13915 89
imp 13916 89
imp 237 13917
imp 13918 89
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
* 267 117
* 2032 283
* 13933 17
+ 13932 13934
= 5 13935
* 267 17
+ 13937 2164
= 1 13938
imp 13939 89
imp 13936 13940
imp 13941 89
imp 13931 13942
imp 13866 13943
all 13944
all 13945
all 13946
all 13947
all 13948
imp 13842 13949
= 255 6142
imp 13951 89
all 13952
imp 13953 89
imp 13954 4080
all 13955
all 13956
all 13957
s 5411
* 13959 117
s 13960
= 939 13961
imp 13962 89
all 13963
imp 13964 89
* 1 13961
+ 13966 260
= 132 13967
imp 13968 89
all 13969
imp 13970 89
imp 13971 89
imp 13965 13972
imp 13973 89
* 13959 5
s 13975
= 956 13976
imp 13977 89
all 13978
imp 13979 89
* 1 13976
+ 13981 283
= 17 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13980 13987
imp 13988 89
imp 13989 89
imp 13974 13990
imp 13991 89
imp 13992 89
imp 13958 13993
imp 13994 89
imp 13995 89
imp 253 13996
imp 13997 89
imp 13998 89
imp 237 13999
imp 14000 89
imp 14001 89
all 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 1203 5707
all 14014
all 14015
all 14016
imp 14017 1494
imp 14018 89
imp 14019 89
imp 253 14020
imp 14021 89
imp 14022 89
imp 237 14023
imp 14024 89
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
all 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
+ 11519 894
= 255 14038
imp 14039 89
all 14040
imp 14041 89
imp 14042 5707
all 14043
all 14044
all 14045
+ 6584 293
s 14047
* 14048 117
s 14049
= 939 14050
imp 14051 89
all 14052
imp 14053 89
* 1 14050
+ 14055 260
= 132 14056
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
imp 14054 14061
imp 14062 89
* 14048 5
s 14064
= 956 14065
imp 14066 89
all 14067
imp 14068 89
* 1 14065
+ 14070 283
= 17 14071
imp 14072 89
all 14073
imp 14074 89
imp 14075 89
imp 14069 14076
imp 14077 89
imp 14078 89
imp 14063 14079
imp 14080 89
imp 14081 89
imp 14046 14082
imp 14083 89
imp 14084 89
imp 253 14085
imp 14086 89
imp 14087 89
imp 237 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
all 14100
imp 14101 89
* 2030 283
* 14103 17
+ 2159 14104
= 5 14105
imp 14106 2167
imp 14107 89
imp 14102 14108
imp 14037 14109
all 14110
all 14111
all 14112
all 14113
all 14114
imp 14013 14115
all 14116
imp 1203 5966
all 14118
all 14119
all 14120
imp 14121 1494
imp 14122 89
imp 14123 89
imp 253 14124
imp 14125 89
imp 14126 89
imp 237 14127
imp 14128 89
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
imp 14138 89
all 14139
imp 14140 89
imp 2098 5966
all 14142
all 14143
all 14144
imp 14145 2138
imp 14146 89
imp 14147 89
imp 253 14148
imp 14149 89
imp 14150 89
imp 237 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
* 2281 283
* 14166 17
+ 2159 14167
= 5 14168
imp 14169 2167
imp 14170 89
imp 14165 14171
imp 14141 14172
all 14173
all 14174
all 14175
all 14176
all 14177
imp 4172 14178
all 14179
all 14180
+ 6166 2033
s 14182
+ 14183 1
= 14184 302
imp 14185 89
all 14186
imp 14187 89
+ 307 14182
= 267 14189
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 14188 14194
imp 14195 89
imp 14196 6199
imp 14197 89
imp 292 14198
imp 276 14199
imp 1203 14200
all 14201
all 14202
all 14203
imp 14204 1494
imp 14205 89
imp 14206 89
imp 253 14207
imp 14208 89
imp 14209 89
imp 237 14210
imp 14211 89
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 2098 14200
all 14225
all 14226
all 14227
imp 14228 2138
imp 14229 89
imp 14230 89
imp 253 14231
imp 14232 89
imp 14233 89
imp 237 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14248 2169
imp 14224 14249
all 14250
all 14251
all 14252
all 14253
all 14254
imp 4240 14255
all 14256
all 14257
all 14258
spec 2181 896 4030
spec 14259 889 14260
spec 14181 2195 14261
spec 14117 5 14262
spec 13950 1 14263
mp 13079 14264 4030
spec 13779 295 14265
spec 13678 283 14266
spec 13600 132 14267
spec 13498 117 14268
spec 13399 17 14269
mp 13307 14270 4030
mp 13287 14271 4030
mp 13216 4030 4030
intro 14273
intro 14274
mp 13222 14272 14275
intro 14276
dne 14277
subst 2890 117 13210 14278 9103
refl 13210
law 14280
subst 13215 13210 117 14279 14281
refl 2631
law 14283
subst 13212 117 13210 14282 14284
* 132 889
* 1 14286
+ 1448 283
+ 14287 14288
+ 13214 260
= 1 14290
= 14290 1
+ 14287 1448
+ 14293 283
* 283 896
* 5 14295
+ 14296 3107
+ 14297 1
+ 3107 1
+ 14296 14299
= 14298 14300
* 260 894
* 17 14302
+ 14303 5
+ 14304 1
+ 14303 8
= 14305 14306
all 14307
spec 23 14287 4030
spec 14308 1448 14309
spec 14301 283 14310
= 14290 12314
= 13214 1
+ 1448 14287
+ 1 3107
= 14299 14315
spec 15 1448 4030
spec 14316 14287 14317
= 13214 14299
= 13213 1
* 1 889
* 14321 132
* 1345 283
= 14323 1
= 13206 59
* 1 896
= 8089 14326
spec 66 889 4030
spec 14327 132 14328
refl 13202
law 14330
subst 14325 13201 14286 14329 14331
* 1345 1
* 5 8089
= 14333 14334
spec 86 1 4030
spec 85 889 14336
spec 14335 132 14337
subst 14324 13202 14287 14332 14338
= 13213 13218
spec 14327 1 14328
refl 13209
law 14342
subst 14340 7545 14321 14341 14343
subst 14320 14322 14287 14339 14344
subst 14319 13209 14287 14345 14281
subst 14313 14314 14293 14318 14346
refl 13211
law 14348
subst 14312 13210 14293 14347 14349
subst 14292 14294 14289 14311 14350
subst 14291 13211 14289 14351 14349
+ 14288 14287
+ 3107 260
+ 14354 14296
= 14355 1
+ 14287 283
+ 1448 14357
+ 14296 1
+ 3107 14359
= 14360 14300
+ 13485 8
+ 13485 1
+ 5 14363
= 14362 14364
all 14365
spec 34 1448 4030
spec 14366 14287 14367
spec 14361 283 14368
+ 283 14287
+ 1448 14370
+ 260 14296
+ 3107 14372
= 14373 14299
spec 12315 14287 12316
refl 14371
law 14376
subst 14374 14370 14357 14375 14377
+ 14354 1
+ 3107 2951
= 14379 14380
+ 13485 5
+ 14382 1
= 14383 14362
all 14384
spec 23 1448 4030
spec 14385 283 14386
spec 14381 14287 14387
subst 14356 14371 14358 14378 14388
subst 14356 14358 14289 14369 14389
+ 14288 13202
+ 14354 13206
= 14392 14379
refl 14391
law 14394
subst 14393 13202 14287 14332 14395
+ 1 13206
= 13207 14397
= 13204 1
* 4401 283
+ 51 17
* 14401 260
= 14402 1
+ 283 1448
spec 12315 1448 12316
* 51 283
+ 14406 1448
* 51 260
+ 14408 3107
= 14409 14315
spec 56 283 4030
refl 14407
law 14412
subst 14410 14406 283 14411 14413
* 14401 1
+ 55 70
= 14415 14416
spec 4405 5 4406
spec 14417 283 14418
subst 14403 14407 14404 14414 14419
subst 14403 14404 14288 14405 14420
= 13204 1307
= 25 42
spec 15 5 4030
spec 14423 51 14424
refl 13200
law 14426
subst 14422 13199 4401 14425 14427
subst 14399 14400 14288 14421 14428
refl 13203
law 14430
subst 14398 13200 14288 14429 14431
subst 13208 14391 14353 14396 14432
subst 13208 14353 14289 14390 14433
subst 13208 14289 13211 14352 14434
subst 13208 13211 2631 14285 14435
= 4954 13206
imp 14437 89
all 14438
imp 14439 89
= 4954 13204
imp 14441 89
all 14442
imp 14443 89
+ 117 51
* 14445 267
= 2507 14446
imp 14447 89
all 14448
imp 14449 89
+ 14446 5
= 2507 14451
imp 14452 89
all 14453
imp 14454 89
imp 13195 14455
imp 14450 14456
= 7545 17
imp 14458 89
all 14459
imp 14460 89
= 7545 5
imp 14462 89
all 14463
imp 14464 89
= 7545 18
imp 14466 89
all 14467
imp 14468 89
imp 14465 14469
imp 14461 14470
all 14471
spec 3724 267 4030
spec 14472 13200 14473
spec 14457 13202 14474
= 4954 1997
imp 14476 89
all 14477
imp 14478 89
= 2507 14445
imp 14480 89
all 14481
imp 14482 89
* 14445 5
= 2507 14484
imp 14485 89
all 14486
imp 14487 89
imp 14483 14488
= 7545 69
imp 14490 89
all 14491
imp 14492 89
imp 14461 14493
all 14494
spec 402 267 4030
spec 14495 13199 14496
spec 14489 283 14497
= 4954 5
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 14479 14503
imp 2728 9398
imp 14505 89
imp 14506 89
imp 253 14507
imp 14508 89
imp 14509 89
imp 237 14510
imp 14511 89
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
= 3207 3225
imp 14525 89
all 14526
imp 14527 89
+ 3230 894
= 17 14529
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
imp 14528 14534
imp 14535 89
imp 14536 89
imp 9546 14537
imp 14538 89
imp 14539 89
imp 3206 14540
imp 14541 89
imp 14542 89
imp 253 14543
imp 14544 89
imp 14545 89
imp 237 14546
imp 14547 89
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
all 14552
imp 14553 89
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 13195 89
imp 14483 14561
imp 14562 89
imp 13842 14563
imp 14560 14564
imp 3423 14565
imp 9573 4820
imp 14567 89
imp 14568 89
imp 253 14569
imp 14570 89
imp 14571 89
imp 237 14572
imp 14573 89
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
all 14578
imp 14579 89
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
= 7545 1997
imp 14587 89
all 14588
imp 14589 89
imp 14465 89
imp 14590 14591
imp 14592 89
imp 14013 14593
imp 14586 14594
imp 9484 14595
all 14596
imp 5036 9760
imp 14598 89
imp 14599 89
imp 4720 14600
imp 14601 89
imp 14602 89
imp 253 14603
imp 14604 89
imp 14605 89
imp 237 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
all 14618
imp 14619 89
= 255 6365
imp 14621 89
all 14622
imp 14623 89
imp 14624 4148
all 14625
all 14626
all 14627
s 5639
* 14629 117
s 14630
= 939 14631
imp 14632 89
all 14633
imp 14634 89
* 1 14631
+ 14636 260
= 132 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
imp 14635 14642
imp 14643 89
* 14629 5
s 14645
= 956 14646
imp 14647 89
all 14648
imp 14649 89
* 1 14646
+ 14651 283
= 17 14652
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 14650 14657
imp 14658 89
imp 14659 89
imp 14644 14660
imp 14661 89
imp 14662 89
imp 14628 14663
imp 14664 89
imp 14665 89
imp 253 14666
imp 14667 89
imp 14668 89
imp 237 14669
imp 14670 89
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
= 8089 1997
imp 14684 89
all 14685
imp 14686 89
= 8089 5
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 14687 14692
imp 14693 89
imp 14683 14694
imp 14620 14695
imp 4932 14696
all 14697
all 14698
imp 5080 9876
imp 14700 89
imp 14701 89
imp 253 14702
imp 14703 89
imp 14704 89
imp 237 14705
imp 14706 89
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
all 14717
imp 14718 89
= 255 6584
imp 14720 89
all 14721
imp 14722 89
imp 14723 4995
all 14724
all 14725
all 14726
s 5896
* 14728 117
s 14729
= 939 14730
imp 14731 89
all 14732
imp 14733 89
* 1 14730
+ 14735 260
= 132 14736
imp 14737 89
all 14738
imp 14739 89
imp 14740 89
imp 14734 14741
imp 14742 89
* 14728 5
s 14744
= 956 14745
imp 14746 89
all 14747
imp 14748 89
* 1 14745
+ 14750 283
= 17 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14749 14756
imp 14757 89
imp 14758 89
imp 14743 14759
imp 14760 89
imp 14761 89
imp 14727 14762
imp 14763 89
imp 14764 89
imp 253 14765
imp 14766 89
imp 14767 89
imp 237 14768
imp 14769 89
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
all 14777
imp 14778 89
imp 14779 89
all 14780
imp 14781 89
imp 14782 2261
imp 14719 14783
imp 4943 14784
all 14785
all 14786
all 14787
imp 2190 5224
all 14789
all 14790
all 14791
imp 14792 2230
imp 14793 89
imp 14794 89
imp 253 14795
imp 14796 89
imp 14797 89
imp 237 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
all 14810
imp 14811 89
imp 14812 2261
imp 13702 14813
imp 5152 14814
all 14815
all 14816
all 14817
all 14818
= 5408 2184
+ 5442 1207
s 14821
+ 14822 1
= 14823 302
imp 14824 89
all 14825
imp 14826 89
+ 307 14821
= 267 14828
imp 14829 89
all 14830
imp 14831 89
imp 14832 89
imp 14827 14833
imp 14834 89
imp 14835 5475
imp 14836 89
imp 292 14837
imp 276 14838
imp 1203 14839
all 14840
all 14841
all 14842
imp 14843 1494
imp 14844 89
imp 14845 89
imp 253 14846
imp 14847 89
imp 14848 89
imp 237 14849
imp 14850 89
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
all 14861
imp 14862 89
imp 2190 14839
all 14864
all 14865
all 14866
imp 14867 2230
imp 14868 89
imp 14869 89
imp 253 14870
imp 14871 89
imp 14872 89
imp 237 14873
imp 14874 89
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
all 14879
imp 14880 89
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
all 14885
imp 14886 89
imp 14887 2261
imp 14863 14888
imp 14820 14889
all 14890
all 14891
all 14892
all 14893
all 14894
spec 2270 896 4030
spec 14895 889 14896
spec 14819 293 14897
spec 14788 267 14898
spec 14699 260 14899
spec 14597 5 14900
spec 14566 1 14901
mp 2675 14902 4030
mp 14524 14903 4030
mp 13079 14904 4030
mp 14479 4030 4030
intro 14906
intro 14907
mp 14504 14905 14908
intro 14909
dne 14910
mp 14479 14498 14911
mp 14444 14475 14912
= 2507 17
imp 14914 89
all 14915
imp 14916 89
= 2507 69
imp 14918 89
all 14919
imp 14920 89
imp 14917 14921
spec 14495 1 14496
spec 14922 13201 14923
mp 14502 4030 4030
intro 14925
intro 14926
mp 14504 14905 14927
intro 14928
dne 14929
mp 14502 14924 14930
mp 14440 14913 14931
subst 13195 13203 2631 14436 14932
mp 13191 13198 14933
mp 13187 4030 14934
intro 14935
gen 14936
mp 13081 4030 14937
intro 14938
dne 14939
mp 13178 4030 14940
intro 14941
gen 14942
mp 13084 13168 14943
intro 14944
dne 14945
intro 14946
intro 14947
intro 14948
intro 14949
gen 14950
gen 14951
gen 14952
gen 14953
gen 14954
gen 14955
gen 14956
gen 14957
gen 14958
gen 14959
mp 3856 13016 14960
intro 14961
= 1775 1805
imp 14963 89
all 14964
imp 14965 89
= 1775 17
imp 14967 89
all 14968
+ 132 117
= 1304 14970
imp 14971 89
all 14972
imp 14973 89
* 132 8
= 14975 1805
spec 14972 8 4030
* 283 18
= 14978 1
+ 1442 1775
+ 3104 1749
= 14981 1
= 1760 133
refl 1785
law 14984
subst 14983 1775 17 4030 14985
+ 1 1749
= 14981 14987
refl 14980
law 14989
subst 14988 1442 117 4030 14990
subst 14982 1785 1805 14986 14991
* 283 25
+ 3104 1304
= 14993 14994
* 260 8
+ 3517 3519
= 14996 14997
all 14998
spec 74 132 4030
spec 14999 5 15000
spec 14995 1 15001
subst 14979 14980 1805 14992 15002
mp 14976 14977 15003
intro 15004
mp 14974 4030 15005
intro 15006
gen 15007
mp 14969 4030 15008
intro 15009
dne 15010
mp 14966 4030 15011
intro 15012
gen 15013
mp 394 4030 15014
intro 15015
dne 15016
intro 15017
intro 15018
gen 15019
gen 15020
gen 15021
mp 3725 14962 15022
intro 15023
imp 3548 89
= 1 267
imp 9136 89
imp 15027 89
imp 3436 15028
imp 15029 89
imp 15030 89
imp 3563 15031
imp 15032 89
imp 15033 89
= 3549 295
imp 15035 89
all 15036
imp 15037 89
imp 9164 89
imp 15039 89
imp 9162 15040
imp 15041 89
imp 15042 89
imp 4905 15043
imp 15044 89
imp 15045 89
imp 15046 9319
imp 9161 15047
imp 9152 15048
imp 3985 15049
imp 2675 15050
imp 2672 15051
imp 9343 89
imp 15053 89
imp 9342 15054
imp 15055 89
imp 15056 89
imp 3435 15057
imp 15058 89
imp 15059 89
imp 15060 9470
imp 9341 15061
imp 9333 15062
imp 10291 15063
imp 3423 15064
imp 3155 15065
all 15066
= 3428 896
imp 15068 89
all 15069
imp 15070 89
imp 9499 89
imp 15072 89
imp 9497 15073
imp 15074 89
imp 15075 89
imp 5174 15076
imp 15077 89
imp 15078 89
imp 15079 9612
imp 9496 15080
imp 9488 15081
imp 15071 15082
imp 9484 15083
imp 9481 15084
all 15085
all 15086
= 4681 894
imp 15088 89
all 15089
imp 15090 89
imp 9621 89
imp 15092 89
imp 4904 15093
imp 15094 89
imp 15095 89
imp 4903 15096
imp 15097 89
imp 15098 89
imp 15099 9671
imp 5913 15100
imp 4929 15101
imp 15091 15102
imp 4932 15103
imp 4936 15104
all 15105
all 15106
all 15107
imp 9693 89
imp 15109 89
imp 4964 15110
imp 15111 89
imp 15112 89
imp 4963 15113
imp 15114 89
imp 15115 89
imp 15116 9807
imp 9692 15117
imp 4952 15118
imp 7329 15119
imp 4943 15120
imp 4940 15121
all 15122
all 15123
all 15124
all 15125
imp 9822 89
imp 15127 89
imp 5172 15128
imp 15129 89
imp 15130 89
imp 5171 15131
imp 15132 89
imp 15133 89
imp 15134 9900
imp 3562 15135
imp 5161 15136
imp 7333 15137
imp 5152 15138
imp 5149 15139
all 15140
all 15141
all 15142
all 15143
all 15144
= 5157 267
imp 15146 89
all 15147
imp 15148 89
imp 9916 89
imp 15150 89
imp 5430 15151
imp 15152 89
imp 15153 89
imp 5429 15154
imp 15155 89
imp 15156 89
imp 15157 9994
imp 3562 15158
imp 5415 15159
imp 15149 15160
imp 5410 15161
imp 5407 15162
all 15163
all 15164
all 15165
all 15166
all 15167
all 15168
imp 5658 3568
imp 15170 89
imp 15171 89
imp 5657 15172
imp 15173 89
imp 15174 89
imp 15175 10059
imp 3562 15176
imp 10010 15177
imp 3548 15178
imp 5638 15179
imp 5635 15180
all 15181
all 15182
all 15183
all 15184
all 15185
all 15186
all 15187
imp 5914 3571
imp 15189 89
imp 15190 89
imp 15191 10144
imp 3562 15192
imp 3553 15193
imp 3548 15194
imp 5894 15195
imp 5891 15196
all 15197
all 15198
all 15199
all 15200
all 15201
all 15202
all 15203
all 15204
imp 6152 3571
imp 15206 89
imp 15207 89
imp 15208 10254
imp 3562 15209
imp 3553 15210
imp 3548 15211
imp 10159 15212
imp 6138 15213
all 15214
all 15215
all 15216
all 15217
all 15218
all 15219
all 15220
all 15221
all 15222
spec 3690 889 4030
spec 15223 293 15224
spec 15205 295 15225
spec 15188 260 15226
spec 15169 267 15227
spec 15145 117 15228
spec 15126 17 15229
spec 15108 283 15230
spec 15087 132 15231
spec 15067 5 15232
spec 15052 1 15233
mp 3543 15234 4030
mp 2274 15235 4030
imp 10299 89
= 8 293
imp 15238 89
all 15239
imp 15240 89
imp 15237 15241
spec 211 267 4030
spec 15242 260 15243
mp 15025 15244 4030
mp 15038 15236 15245
mp 3695 15246 4030
+ 295 1442
= 15248 1776
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
= 1784 9154
imp 15256 89
all 15257
imp 15258 89
imp 15259 89
all 15260
imp 15261 89
imp 15255 15262
+ 17 1749
= 15264 1761
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 1856 15271
all 15272
spec 1795 5 4030
spec 15273 283 15274
spec 15263 117 15275
mp 3562 15276 4030
mp 3998 15247 15277
mp 3563 4030 4030
mp 3436 15279 4030
mp 3698 4030 4030
intro 15281
intro 15282
mp 3700 15280 15283
intro 15284
dne 15285
mp 3696 15286 4030
mp 2889 15287 4030
intro 15288
mp 3696 4030 4030
intro 15290
intro 15291
mp 9136 4030 15292
intro 15293
dne 15294
mp 3696 15289 15295
intro 15296
mp 2889 4030 4030
intro 15298
intro 15299
mp 9136 4030 15300
intro 15301
dne 15302
mp 2889 15297 15303
intro 15304
mp 15027 4030 4030
intro 15306
intro 15307
mp 15029 4030 15308
intro 15309
dne 15310
mp 15027 15305 15311
intro 15312
mp 3436 4030 4030
intro 15314
intro 15315
mp 15029 4030 15316
intro 15317
dne 15318
mp 3436 15313 15319
intro 15320
mp 15030 4030 4030
intro 15322
intro 15323
mp 15032 4030 15324
intro 15325
dne 15326
mp 15030 15321 15327
intro 15328
intro 15279
intro 15330
mp 15032 4030 15331
intro 15332
dne 15333
mp 3563 15329 15334
intro 15335
mp 15033 15336 4030
intro 15337
mp 15034 15278 15338
mp 3670 15339 4030
mp 3622 15340 4030
mp 2506 15341 4030
refl 260
law 15343
subst 15026 260 267 15342 15344
mp 3671 4030 15345
intro 15346
= 5895 295
imp 15348 89
all 15349
imp 15350 89
+ 260 1775
= 15248 15352
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 5916 9135
imp 15360 89
imp 15361 89
imp 9162 15362
imp 15363 89
imp 15364 89
imp 4905 15365
imp 15366 89
imp 15367 89
= 295 267
imp 9315 15369
imp 9219 15370
imp 9267 15371
imp 15368 15372
imp 15359 15373
imp 9148 15374
imp 15351 15375
imp 2675 15376
imp 2672 15377
= 3428 293
imp 15379 89
all 15380
imp 15381 89
= 5906 3991
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 6154 9163
imp 15390 89
imp 15391 89
imp 9342 15392
imp 15393 89
imp 15394 89
imp 3435 15395
imp 15396 89
imp 15397 89
imp 9466 3433
imp 9370 15399
imp 9418 15400
imp 15398 15401
imp 15389 15402
imp 9329 15403
imp 15382 15404
imp 3423 15405
imp 3155 15406
all 15407
= 4681 889
imp 15409 89
all 15410
imp 15411 89
+ 295 391
= 9685 15413
imp 15414 89
all 15415
imp 15416 89
imp 15417 89
all 15418
imp 15419 89
imp 9497 3442
imp 15421 89
imp 15422 89
imp 5174 15423
imp 15424 89
imp 15425 89
imp 9534 14540
imp 15427 89
imp 15428 89
imp 253 15429
imp 15430 89
imp 15431 89
imp 237 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
all 15444
imp 15445 89
imp 2745 8302
imp 15447 89
imp 15448 89
imp 9510 15449
imp 15450 89
imp 15451 89
imp 253 15452
imp 15453 89
imp 15454 89
imp 237 15455
imp 15456 89
imp 15457 89
all 15458
imp 15459 89
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
= 889 293
imp 9608 15470
imp 15469 15471
imp 15446 15472
imp 15426 15473
imp 15420 15474
imp 4679 15475
imp 15412 15476
imp 9484 15477
imp 9481 15478
all 15479
all 15480
= 4361 896
imp 15482 89
all 15483
imp 15484 89
+ 896 153
= 15486 3555
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 4909 9498
imp 15494 89
imp 15495 89
imp 4904 15496
imp 15497 89
imp 15498 89
imp 4903 15499
imp 15500 89
imp 15501 89
imp 7611 8441
imp 15503 89
imp 15504 89
imp 253 15505
imp 15506 89
imp 15507 89
imp 237 15508
imp 15509 89
imp 15510 89
all 15511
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
= 896 889
imp 9667 15523
imp 15522 15524
imp 4840 15525
imp 15502 15526
imp 15493 15527
imp 7293 15528
imp 15485 15529
imp 4932 15530
imp 4936 15531
all 15532
all 15533
all 15534
= 4948 894
imp 15536 89
all 15537
imp 15538 89
+ 894 153
= 15540 3555
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
all 15545
imp 15546 89
imp 4968 4906
imp 15548 89
imp 15549 89
imp 4964 15550
imp 15551 89
imp 15552 89
imp 4963 15553
imp 15554 89
imp 15555 89
imp 5036 4752
imp 15557 89
imp 15558 89
imp 5023 15559
imp 15560 89
imp 15561 89
imp 253 15562
imp 15563 89
imp 15564 89
imp 237 15565
imp 15566 89
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
imp 7677 8582
imp 15580 89
imp 15581 89
imp 253 15582
imp 15583 89
imp 15584 89
imp 237 15585
imp 15586 89
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
all 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
= 894 896
imp 9803 15600
imp 15599 15601
imp 15579 15602
imp 15556 15603
imp 15547 15604
imp 9684 15605
imp 15539 15606
imp 4943 15607
imp 4940 15608
all 15609
all 15610
all 15611
all 15612
= 5157 1206
imp 15614 89
all 15615
imp 15616 89
imp 5178 4965
imp 15618 89
imp 15619 89
imp 5172 15620
imp 15621 89
imp 15622 89
imp 5171 15623
imp 15624 89
imp 15625 89
imp 5280 9950
imp 15627 89
imp 15628 89
imp 253 15629
imp 15630 89
imp 15631 89
imp 237 15632
imp 15633 89
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
all 15638
imp 15639 89
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
all 15644
imp 15645 89
imp 7796 9763
imp 15647 89
imp 15648 89
imp 253 15649
imp 15650 89
imp 15651 89
imp 237 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
all 15664
imp 15665 89
= 1206 894
imp 5392 15667
imp 15666 15668
imp 15646 15669
imp 15626 15670
imp 3562 15671
imp 9821 15672
imp 15617 15673
imp 5152 15674
imp 5149 15675
all 15676
all 15677
all 15678
all 15679
all 15680
= 5416 267
imp 15682 89
all 15683
imp 15684 89
imp 5433 3565
imp 15686 89
imp 15687 89
imp 5430 15688
imp 15689 89
imp 15690 89
imp 5429 15691
imp 15692 89
imp 15693 89
= 2324 5340
imp 15695 89
all 15696
imp 15697 89
+ 5345 889
= 132 15699
imp 15700 89
all 15701
imp 15702 89
imp 15703 89
imp 15698 15704
imp 15705 89
= 2341 5355
imp 15707 89
all 15708
imp 15709 89
+ 5360 293
= 17 15711
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
imp 15710 15716
imp 15717 89
imp 15718 89
imp 15706 15719
imp 15720 89
imp 15721 89
imp 5507 15722
imp 15723 89
imp 15724 89
imp 253 15725
imp 15726 89
imp 15727 89
imp 237 15728
imp 15729 89
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
all 15734
imp 15735 89
imp 15736 89
all 15737
imp 15738 89
imp 15739 89
all 15740
imp 15741 89
= 1204 260
imp 5619 15743
imp 9990 15744
imp 15742 15745
imp 15694 15746
imp 3562 15747
imp 5415 15748
imp 15685 15749
imp 5410 15750
imp 5407 15751
all 15752
all 15753
all 15754
all 15755
all 15756
all 15757
spec 15188 267 15226
spec 15758 260 15759
spec 15681 283 15760
spec 15613 132 15761
spec 15535 117 15762
spec 15481 17 15763
spec 15408 5 15764
spec 15378 1 15765
mp 3543 15766 4030
mp 2274 15767 4030
mp 3548 15768 4030
mp 3553 15769 4030
mp 3562 15770 4030
mp 3566 4030 4030
intro 15772
intro 15773
mp 3700 15280 15774
intro 15775
dne 15776
mp 3564 15777 4030
mp 3135 15778 4030
intro 15779
mp 3135 4030 4030
intro 15781
intro 15782
mp 3566 4030 15783
intro 15784
dne 15785
mp 3135 15780 15786
intro 15787
mp 3564 4030 4030
intro 15789
intro 15790
mp 3566 4030 15791
intro 15792
dne 15793
mp 3564 15788 15794
intro 15795
mp 3567 4030 4030
intro 15797
intro 15798
mp 3569 4030 15799
intro 15800
dne 15801
mp 3567 15796 15802
intro 15803
mp 3569 4030 15316
intro 15805
dne 15806
mp 3436 15804 15807
intro 15808
mp 3570 4030 4030
intro 15810
intro 15811
mp 3572 4030 15812
intro 15813
dne 15814
mp 3570 15809 15815
intro 15816
mp 3572 4030 15331
intro 15818
dne 15819
mp 3563 15817 15820
intro 15821
mp 3573 15822 4030
intro 15823
mp 3574 15771 15824
mp 3622 15825 4030
mp 3670 15826 4030
mp 2506 15827 4030
mp 3671 4030 15828
intro 15829
mp 15025 15347 15830
intro 15831
dne 15832
intro 15833
intro 15834
intro 15835
intro 15836
intro 15837
intro 15838
intro 15839
intro 15840
intro 15841
gen 15842
gen 15843
gen 15844
gen 15845
gen 15846
gen 15847
gen 15848
gen 15849
gen 15850
gen 15851
gen 15852
mp 3720 15024 15853
intro 15854
imp 3671 89
= 260 295
imp 15857 89
= 1 260
imp 1098 15859
= 1101 267
imp 15861 89
all 15862
imp 15863 89
imp 15864 89
imp 574 15865
imp 15866 89
imp 641 15867
imp 15868 89
imp 15860 15869
imp 15870 89
imp 15871 89
all 15872
imp 1118 15026
= 1121 295
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 530 15879
imp 15880 89
imp 378 15881
imp 15882 89
imp 15874 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
spec 1136 283 4030
spec 15888 5 15889
imp 3399 89
all 15891
imp 1118 15859
= 1121 267
imp 15894 89
all 15895
imp 15896 89
imp 15897 89
imp 530 15898
imp 15899 89
imp 378 15900
imp 15901 89
imp 15893 15902
imp 15903 89
imp 15904 89
all 15905
imp 15906 89
spec 1136 132 4030
spec 15907 17 15908
imp 1665 1517
spec 194 5 4030
spec 15910 1 15911
imp 3206 8441
imp 15913 89
imp 15914 89
imp 253 15915
imp 15916 89
imp 15917 89
imp 237 15918
imp 15919 89
imp 15920 89
all 15921
imp 15922 89
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
= 295 889
imp 15933 89
= 238 896
imp 15935 89
all 15936
imp 15937 89
= 293 896
imp 15939 89
= 1465 4803
imp 15941 89
all 15942
imp 15943 89
+ 4808 295
= 17 15945
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 15944 15950
imp 15951 89
imp 15952 89
imp 11189 15953
imp 15954 89
imp 15955 89
imp 9573 15956
imp 15957 89
imp 15958 89
imp 253 15959
imp 15960 89
imp 15961 89
imp 237 15962
imp 15963 89
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
= 17 295
imp 3136 15977
+ 1304 117
= 15979 293
imp 15980 89
all 15981
imp 15982 89
imp 15983 89
imp 1905 15984
imp 15985 89
imp 3491 15986
imp 15987 89
imp 15978 15988
imp 15989 89
imp 3136 15859
= 3505 267
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 1915 15996
imp 15997 89
imp 3491 15998
imp 15999 89
imp 15991 16000
imp 16001 89
imp 16002 1665
imp 15990 16003
imp 15976 16004
imp 9530 16005
imp 15446 16006
imp 15426 16007
imp 15940 16008
imp 4679 16009
imp 3159 16010
imp 9071 16011
imp 9484 16012
imp 9481 16013
= 3207 896
imp 16015 89
all 16016
imp 16017 89
= 889 894
imp 16019 89
= 5 293
imp 5173 16021
= 238 260
imp 16023 89
all 16024
imp 16025 89
+ 3519 17
= 16027 889
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 816 16032
imp 16033 89
imp 16026 16034
imp 16035 89
imp 16022 16036
imp 16037 89
imp 5173 15026
= 7 260
imp 16040 89
all 16041
imp 16042 89
+ 3519 5
= 16044 295
imp 16045 89
all 16046
imp 16047 89
imp 16048 89
imp 16043 16049
imp 16050 89
imp 16026 16051
imp 16052 89
imp 16039 16053
imp 16054 89
imp 16055 191
imp 16038 16056
imp 4775 16057
imp 7631 16058
imp 4840 16059
imp 15502 16060
imp 16020 16061
imp 7293 16062
imp 16018 16063
imp 9075 16064
imp 4932 16065
imp 4936 16066
all 16067
= 238 1204
imp 16069 89
all 16070
imp 16071 89
= 4801 894
imp 16073 89
all 16074
imp 16075 89
= 896 1206
imp 16077 89
= 3207 4803
imp 16079 89
all 16080
imp 16081 89
+ 4808 894
= 17 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16082 16088
imp 16089 89
imp 16090 89
imp 7689 16091
imp 16092 89
imp 16093 89
imp 7677 16094
imp 16095 89
imp 16096 89
imp 253 16097
imp 16098 89
imp 16099 89
imp 237 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
all 16106
imp 16107 89
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
all 16112
imp 16113 89
imp 5096 9873
imp 16115 89
imp 16116 89
imp 5080 16117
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
= 5 889
imp 2889 16138
= 174 267
imp 16140 89
all 16141
imp 16142 89
+ 2634 17
= 16144 896
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
imp 16143 16149
imp 16150 89
imp 2895 16151
imp 16152 89
imp 16139 16153
imp 16154 89
= 1 295
imp 2889 16156
= 2900 293
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
imp 2899 16162
imp 16163 89
imp 2895 16164
imp 16165 89
imp 16157 16166
imp 16167 89
imp 16168 191
imp 16155 16169
imp 16137 16170
imp 16114 16171
imp 5072 16172
imp 15556 16173
imp 16078 16174
imp 9684 16175
imp 16076 16176
imp 16072 16177
imp 4943 16178
imp 4940 16179
all 16180
all 16181
= 238 1533
imp 16183 89
all 16184
imp 16185 89
= 4784 1206
imp 16187 89
all 16188
imp 16189 89
= 894 1204
imp 16191 89
= 4784 4723
imp 16193 89
all 16194
imp 16195 89
+ 4728 1204
= 132 16197
imp 16198 89
all 16199
imp 16200 89
imp 16201 89
imp 16196 16202
imp 16203 89
= 4801 4738
imp 16205 89
all 16206
imp 16207 89
+ 4743 1206
= 17 16209
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 16208 16214
imp 16215 89
imp 16216 89
imp 16204 16217
imp 16218 89
imp 16219 89
imp 7796 16220
imp 16221 89
imp 16222 89
imp 253 16223
imp 16224 89
imp 16225 89
imp 237 16226
imp 16227 89
imp 16228 89
all 16229
imp 16230 89
imp 16231 89
all 16232
imp 16233 89
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
all 16238
imp 16239 89
imp 5337 11655
imp 16241 89
imp 16242 89
imp 253 16243
imp 16244 89
imp 16245 89
imp 237 16246
imp 16247 89
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
= 5 896
imp 3367 16261
= 3374 894
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 3373 16267
imp 16268 89
imp 511 16269
imp 16270 89
imp 16262 16271
imp 16272 89
= 1 293
imp 3367 16274
= 3388 889
imp 16276 89
all 16277
imp 16278 89
imp 16279 89
imp 1874 16280
imp 16281 89
imp 511 16282
imp 16283 89
imp 16275 16284
imp 16285 89
imp 16286 191
imp 16273 16287
imp 16260 16288
imp 16240 16289
imp 5329 16290
imp 15626 16291
imp 16192 16292
imp 9821 16293
imp 16190 16294
imp 16186 16295
imp 5152 16296
imp 5149 16297
all 16298
all 16299
all 16300
= 238 2032
imp 16302 89
all 16303
imp 16304 89
= 5024 1204
imp 16306 89
all 16307
imp 16308 89
= 1206 1533
imp 16310 89
imp 5433 5175
imp 16312 89
imp 16313 89
imp 5430 16314
imp 16315 89
imp 16316 89
imp 5429 16317
imp 16318 89
imp 16319 89
= 5281 5355
imp 16321 89
all 16322
imp 16323 89
+ 5360 2032
= 17 16325
imp 16326 89
all 16327
imp 16328 89
imp 16329 89
imp 16324 16330
imp 16331 89
imp 16332 89
imp 5520 16333
imp 16334 89
imp 16335 89
imp 5507 16336
imp 16337 89
imp 16338 89
imp 253 16339
imp 16340 89
imp 16341 89
imp 237 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
all 16348
imp 16349 89
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
= 5024 5083
imp 16357 89
all 16358
imp 16359 89
+ 5088 1533
= 132 16361
imp 16362 89
all 16363
imp 16364 89
imp 16365 89
imp 16360 16366
imp 16367 89
imp 16368 9947
imp 16369 89
imp 16370 89
imp 7939 16371
imp 16372 89
imp 16373 89
imp 253 16374
imp 16375 89
imp 16376 89
imp 237 16377
imp 16378 89
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
all 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
all 16389
imp 16390 89
imp 5564 5791
imp 16392 89
imp 16393 89
imp 253 16394
imp 16395 89
imp 16396 89
imp 237 16397
imp 16398 89
imp 16399 89
all 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
imp 16405 89
all 16406
imp 16407 89
imp 16408 89
all 16409
imp 16410 89
= 5 894
imp 3367 16412
= 3374 1206
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 3373 16418
imp 16419 89
imp 511 16420
imp 16421 89
imp 16413 16422
imp 16423 89
= 1 889
imp 3367 16425
= 3388 896
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 1874 16431
imp 16432 89
imp 511 16433
imp 16434 89
imp 16426 16435
imp 16436 89
imp 16437 191
imp 16424 16438
imp 16411 16439
imp 16391 16440
imp 16356 16441
imp 16320 16442
imp 16311 16443
imp 9915 16444
imp 16309 16445
imp 16305 16446
imp 5410 16447
imp 5407 16448
all 16449
all 16450
all 16451
all 16452
= 238 2030
imp 16454 89
all 16455
imp 16456 89
= 5281 1533
imp 16458 89
all 16459
imp 16460 89
= 5416 5639
imp 16462 89
all 16463
imp 16464 89
= 1204 2032
imp 16466 89
imp 5661 5431
imp 16468 89
imp 16469 89
imp 5658 16470
imp 16471 89
imp 16472 89
imp 5657 16473
imp 16474 89
imp 16475 89
+ 5081 1
= 16477 5567
imp 16478 89
all 16479
imp 16480 89
+ 5572 2281
= 132 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16481 16487
imp 16488 89
= 5508 5582
imp 16490 89
all 16491
imp 16492 89
+ 5587 2030
= 17 16494
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16493 16499
imp 16500 89
imp 16501 89
imp 16489 16502
imp 16503 89
imp 16504 89
imp 5763 16505
imp 16506 89
imp 16507 89
imp 253 16508
imp 16509 89
imp 16510 89
imp 237 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
all 16520
imp 16521 89
imp 16522 89
all 16523
imp 16524 89
imp 8067 15722
imp 16526 89
imp 16527 89
imp 253 16528
imp 16529 89
imp 16530 89
imp 237 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
all 16543
imp 16544 89
imp 5819 6037
imp 16546 89
imp 16547 89
imp 253 16548
imp 16549 89
imp 16550 89
imp 237 16551
imp 16552 89
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
= 5 1206
imp 3367 16566
= 3374 1204
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 3373 16572
imp 16573 89
imp 511 16574
imp 16575 89
imp 16567 16576
imp 16577 89
imp 16578 3400
imp 16565 16579
imp 16545 16580
imp 16525 16581
imp 16476 16582
imp 16467 16583
imp 16465 16584
imp 16461 16585
imp 16457 16586
imp 5638 16587
imp 5635 16588
all 16589
all 16590
all 16591
all 16592
all 16593
= 238 2281
imp 16595 89
all 16596
imp 16597 89
= 5508 2032
imp 16599 89
all 16600
imp 16601 89
= 5644 5896
imp 16603 89
all 16604
imp 16605 89
= 1533 2030
imp 16607 89
imp 5920 5659
imp 16609 89
imp 16610 89
imp 5915 16611
imp 16612 89
imp 16613 89
imp 5914 16614
imp 16615 89
imp 16616 89
+ 5338 1
= 16618 5822
imp 16619 89
all 16620
imp 16621 89
+ 5827 2686
= 132 16623
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
imp 16622 16628
imp 16629 89
= 2729 5837
imp 16631 89
all 16632
imp 16633 89
+ 5842 896
= 17 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
imp 16634 16640
imp 16641 89
imp 16642 89
imp 16630 16643
imp 16644 89
imp 16645 89
imp 6009 16646
imp 16647 89
imp 16648 89
imp 253 16649
imp 16650 89
imp 16651 89
imp 237 16652
imp 16653 89
imp 16654 89
all 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 89
all 16664
imp 16665 89
= 2324 5567
imp 16667 89
all 16668
imp 16669 89
+ 5572 889
= 132 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16670 16676
imp 16677 89
= 2341 5582
imp 16679 89
all 16680
imp 16681 89
+ 5587 293
= 17 16683
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
imp 16682 16688
imp 16689 89
imp 16690 89
imp 16678 16691
imp 16692 89
imp 16693 89
imp 8183 16694
imp 16695 89
imp 16696 89
imp 253 16697
imp 16698 89
imp 16699 89
imp 237 16700
imp 16701 89
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
all 16706
imp 16707 89
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
all 16712
imp 16713 89
imp 6065 6259
imp 16715 89
imp 16716 89
imp 253 16717
imp 16718 89
imp 16719 89
imp 237 16720
imp 16721 89
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
= 5 1204
imp 3367 16735
= 3374 1533
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 3373 16741
imp 16742 89
imp 511 16743
imp 16744 89
imp 16736 16745
imp 16746 89
imp 16747 3400
imp 16734 16748
imp 16714 16749
imp 16666 16750
imp 16617 16751
imp 16608 16752
imp 16606 16753
imp 16602 16754
imp 16598 16755
imp 5894 16756
imp 5891 16757
all 16758
all 16759
all 16760
all 16761
all 16762
all 16763
= 238 2686
imp 16765 89
all 16766
imp 16767 89
= 16477 2030
imp 16769 89
all 16770
imp 16771 89
= 5901 6142
imp 16773 89
all 16774
imp 16775 89
= 2032 2281
imp 16777 89
imp 6157 5917
imp 16779 89
imp 16780 89
imp 6153 16781
imp 16782 89
imp 16783 89
imp 6152 16784
imp 16785 89
imp 16786 89
= 3207 6068
imp 16788 89
all 16789
imp 16790 89
+ 6073 894
= 132 16792
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 16791 16797
imp 16798 89
= 2729 6083
imp 16800 89
all 16801
imp 16802 89
+ 6088 896
= 17 16804
imp 16805 89
all 16806
imp 16807 89
imp 16808 89
imp 16803 16809
imp 16810 89
imp 16811 89
imp 16799 16812
imp 16813 89
imp 16814 89
imp 6231 16815
imp 16816 89
imp 16817 89
imp 253 16818
imp 16819 89
imp 16820 89
imp 237 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
= 2324 5822
imp 16836 89
all 16837
imp 16838 89
+ 5827 889
= 132 16840
imp 16841 89
all 16842
imp 16843 89
imp 16844 89
imp 16839 16845
imp 16846 89
imp 16847 11471
imp 16848 89
imp 16849 89
imp 8329 16850
imp 16851 89
imp 16852 89
imp 253 16853
imp 16854 89
imp 16855 89
imp 237 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
= 1465 6290
imp 16871 89
all 16872
imp 16873 89
+ 6295 295
= 132 16875
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
imp 16874 16880
imp 16881 89
= 1478 6305
imp 16883 89
all 16884
imp 16885 89
+ 6310 267
= 17 16887
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
imp 16886 16892
imp 16893 89
imp 16894 89
imp 16882 16895
imp 16896 89
imp 16897 89
imp 6287 16898
imp 16899 89
imp 16900 89
imp 253 16901
imp 16902 89
imp 16903 89
imp 237 16904
imp 16905 89
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
all 16916
imp 16917 89
imp 16918 3401
imp 16870 16919
imp 16835 16920
imp 16787 16921
imp 16778 16922
imp 16776 16923
imp 16772 16924
imp 16768 16925
imp 6141 16926
imp 6138 16927
all 16928
all 16929
all 16930
all 16931
all 16932
all 16933
all 16934
= 16618 2281
imp 16936 89
all 16937
imp 16938 89
= 6147 2195
imp 16940 89
all 16941
imp 16942 89
= 2030 295
imp 16944 89
= 2281 0
imp 16946 6155
imp 16947 89
imp 16948 89
imp 3436 16949
imp 16950 89
imp 16951 89
imp 6374 16952
imp 16953 89
imp 16954 89
imp 6283 6421
all 16956
all 16957
all 16958
= 3207 6290
imp 16960 89
all 16961
imp 16962 89
+ 6295 894
= 132 16964
imp 16965 89
all 16966
imp 16967 89
imp 16968 89
imp 16963 16969
imp 16970 89
= 2729 6305
imp 16972 89
all 16973
imp 16974 89
+ 6310 896
= 17 16976
imp 16977 89
all 16978
imp 16979 89
imp 16980 89
imp 16975 16981
imp 16982 89
imp 16983 89
imp 16971 16984
imp 16985 89
imp 16986 89
imp 16959 16987
imp 16988 89
imp 16989 89
imp 253 16990
imp 16991 89
imp 16992 89
imp 237 16993
imp 16994 89
imp 16995 89
all 16996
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
imp 8465 11616
imp 17008 89
imp 17009 89
imp 253 17010
imp 17011 89
imp 17012 89
imp 237 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
imp 2447 6421
all 17028
all 17029
all 17030
imp 17031 3346
imp 17032 89
imp 17033 89
imp 253 17034
imp 17035 89
imp 17036 89
imp 237 17037
imp 17038 89
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 3401
imp 17027 17052
imp 17007 17053
imp 16955 17054
imp 16945 17055
imp 16943 17056
imp 16939 17057
imp 3427 17058
imp 6364 17059
imp 6361 17060
all 17061
all 17062
all 17063
all 17064
all 17065
all 17066
all 17067
all 17068
+ 5565 1
= 17070 889
imp 17071 89
all 17072
imp 17073 89
= 2686 0
imp 17075 3439
imp 17076 89
imp 17077 89
imp 3436 17078
imp 17079 89
imp 17080 89
imp 6593 17081
imp 17082 89
imp 17083 89
imp 6501 6635
all 17085
all 17086
all 17087
= 3207 6508
imp 17089 89
all 17090
imp 17091 89
+ 6513 894
= 132 17093
imp 17094 89
all 17095
imp 17096 89
imp 17097 89
imp 17092 17098
imp 17099 89
= 2729 6523
imp 17101 89
all 17102
imp 17103 89
+ 6528 896
= 17 17105
imp 17106 89
all 17107
imp 17108 89
imp 17109 89
imp 17104 17110
imp 17111 89
imp 17112 89
imp 17100 17113
imp 17114 89
imp 17115 89
imp 17088 17116
imp 17117 89
imp 17118 89
imp 253 17119
imp 17120 89
imp 17121 89
imp 237 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 2685 6635
all 17137
all 17138
all 17139
imp 17140 3294
imp 17141 89
imp 17142 89
imp 253 17143
imp 17144 89
imp 17145 89
imp 237 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 17154 89
all 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 12784 3346
imp 17161 89
imp 17162 89
imp 253 17163
imp 17164 89
imp 17165 89
imp 237 17166
imp 17167 89
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
all 17178
imp 17179 89
imp 17180 3401
imp 17160 17181
imp 17136 17182
imp 17084 17183
imp 3434 17184
imp 3432 17185
imp 17074 17186
imp 3427 17187
imp 6583 17188
imp 6580 17189
all 17190
all 17191
all 17192
all 17193
all 17194
all 17195
all 17196
all 17197
all 17198
imp 6770 3445
imp 17200 89
imp 17201 89
imp 3163 6810
all 17203
all 17204
all 17205
imp 17206 3242
imp 17207 89
imp 17208 89
imp 253 17209
imp 17210 89
imp 17211 89
imp 237 17212
imp 17213 89
imp 17214 89
all 17215
imp 17216 89
imp 17217 89
all 17218
imp 17219 89
imp 17220 89
all 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
imp 2685 6810
all 17227
all 17228
all 17229
imp 17230 3294
imp 17231 89
imp 17232 89
imp 253 17233
imp 17234 89
imp 17235 89
imp 237 17236
imp 17237 89
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
all 17248
imp 17249 89
imp 8721 3401
imp 17250 17251
imp 17226 17252
imp 17202 17253
imp 3434 17254
imp 3432 17255
imp 3159 17256
imp 3427 17257
imp 6769 17258
imp 6766 17259
all 17260
all 17261
all 17262
all 17263
all 17264
all 17265
all 17266
all 17267
all 17268
all 17269
= 6904 3422
imp 6906 3445
imp 17272 89
imp 17273 89
+ 6909 3166
s 17275
+ 17276 1
= 17277 302
imp 17278 89
all 17279
imp 17280 89
+ 307 17275
= 267 17282
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
imp 17281 17287
imp 17288 89
imp 17289 6941
imp 17290 89
imp 292 17291
imp 276 17292
imp 3163 17293
all 17294
all 17295
all 17296
imp 17297 3242
imp 17298 89
imp 17299 89
imp 253 17300
imp 17301 89
imp 17302 89
imp 237 17303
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
imp 17314 89
all 17315
imp 17316 89
imp 2685 17293
all 17318
all 17319
all 17320
imp 17321 3294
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
imp 2447 17293
all 17342
all 17343
all 17344
imp 17345 3346
imp 17346 89
imp 17347 89
imp 253 17348
imp 17349 89
imp 17350 89
imp 237 17351
imp 17352 89
imp 17353 89
all 17354
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
all 17363
imp 17364 89
imp 17365 3401
imp 17341 17366
imp 17317 17367
imp 17274 17368
imp 3434 17369
imp 3432 17370
imp 3159 17371
imp 3427 17372
imp 17271 17373
imp 6903 17374
all 17375
all 17376
all 17377
all 17378
all 17379
all 17380
all 17381
all 17382
all 17383
all 17384
all 17385
spec 3467 894 4030
spec 17386 896 17387
spec 17270 293 17388
spec 17199 295 17389
spec 17069 889 17390
spec 16935 267 17391
spec 16764 260 17392
spec 16594 283 17393
spec 16453 132 17394
spec 16301 117 17395
spec 16182 17 17396
spec 16068 5 17397
spec 16014 1 17398
mp 3155 17399 4030
mp 3423 17400 4030
= 0 889
imp 17402 89
= 2 896
imp 17404 89
all 17405
imp 17406 89
= 0 1
imp 17408 89
imp 17409 382
imp 102 17410
spec 215 0 4030
spec 17411 889 17412
spec 102 889 4030
mp 17407 17413 17414
subst 196 0 889 4030 12304
mp 3437 4030 17416
intro 17417
mp 17403 17415 17418
mp 15938 17401 17419
= 889 1
imp 17421 89
= 2729 5
imp 17423 89
all 17424
imp 17425 89
imp 17422 17426
imp 4685 17427
spec 215 293 4030
spec 17428 295 17429
mp 15382 17430 4030
mp 3434 17431 4030
mp 2679 17420 17432
mp 9329 17433 4030
mp 15934 17434 4030
mp 15398 17435 4030
mp 9418 17436 4030
mp 9370 17437 4030
mp 15932 17438 4030
mp 3385 17439 4030
mp 3399 17440 4030
mp 191 15912 17441
+ 293 1749
+ 267 1304
= 17443 17444
imp 17445 89
all 17446
imp 17447 89
imp 17448 89
all 17449
imp 17450 89
imp 17451 109
imp 109 17451
imp 17453 89
imp 17452 17454
+ 889 3517
+ 295 3519
= 17456 17457
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
all 17462
imp 17463 89
imp 17464 1516
imp 1516 17464
imp 17466 89
imp 17465 17467
imp 17468 89
imp 16002 17469
imp 15990 17470
+ 896 2632
= 17472 7481
imp 17473 89
all 17474
imp 17475 89
imp 17476 89
all 17477
imp 17478 89
imp 17479 109
imp 109 17479
imp 17481 89
imp 17480 17482
imp 17483 89
imp 16055 17484
imp 16038 17485
all 17486
imp 2889 1119
= 2900 117
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 2899 17493
imp 17494 89
imp 2895 17495
imp 17496 89
imp 17488 17497
imp 17498 89
+ 894 296
+ 132 4954
= 17500 17501
imp 17502 89
all 17503
imp 17504 89
imp 17505 89
all 17506
imp 17507 89
imp 17508 109
imp 109 17508
imp 17510 89
imp 17509 17511
imp 17512 89
imp 17499 17513
imp 16155 17514
all 17515
all 17516
imp 3564 3486
= 174 295
imp 17519 89
all 17520
imp 17521 89
+ 4954 17
= 17523 132
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17522 17528
imp 17529 89
imp 3981 17530
imp 17531 89
imp 17518 17532
imp 17533 89
imp 3564 1119
= 7 295
imp 17536 89
all 17537
imp 17538 89
+ 4954 5
= 17540 117
imp 17541 89
all 17542
imp 17543 89
imp 17544 89
imp 17539 17545
imp 17546 89
imp 3981 17547
imp 17548 89
imp 17535 17549
imp 17550 89
+ 132 2507
= 10525 17552
imp 17553 89
all 17554
imp 17555 89
imp 17556 89
all 17557
imp 17558 89
imp 17559 109
imp 109 17559
imp 17561 89
imp 17560 17562
imp 17563 89
imp 17551 17564
imp 17534 17565
all 17566
all 17567
all 17568
spec 3538 117 4030
spec 17569 267 17570
spec 17517 283 17571
spec 17487 5 17572
spec 17471 1 17573
mp 3385 17574 4030
mp 3399 17575 4030
mp 17452 4030 4030
intro 17577
intro 17578
mp 17455 17576 17579
intro 17580
dne 17581
mp 17451 17582 4030
mp 109 17442 17583
intro 17584
dne 17585
mp 3433 4030 17586
intro 17587
gen 17588
mp 15892 15909 17589
intro 17590
dne 17591
mp 15369 4030 17592
intro 17593
gen 17594
mp 15873 15890 17595
intro 17596
dne 17597
mp 3671 4030 17598
intro 17599
= 0 283
imp 382 17409
spec 194 0 4030
spec 17602 283 17603
imp 9231 2483
imp 17605 89
imp 17606 89
imp 2788 17607
imp 17608 89
imp 17609 89
imp 253 17610
imp 17611 89
imp 17612 89
imp 237 17613
imp 17614 89
imp 17615 89
all 17616
imp 17617 89
imp 17618 89
all 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 17627 2895
= 939 2732
imp 17629 89
all 17630
imp 17631 89
+ 2737 260
= 132 17633
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
imp 17632 17638
imp 17639 89
imp 17640 9292
imp 17641 89
imp 17642 89
imp 3266 17643
imp 17644 89
imp 17645 89
imp 253 17646
imp 17647 89
imp 17648 89
imp 237 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 17663 378
all 17664
imp 4104 378
all 17666
all 17667
+ 4111 897
s 17669
+ 17670 1
= 17671 302
imp 17672 89
all 17673
imp 17674 89
+ 307 17669
= 267 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 17675 17681
imp 17682 89
imp 17683 4144
imp 17684 89
imp 292 17685
imp 276 17686
imp 893 17687
all 17688
all 17689
all 17690
imp 17691 975
imp 17692 89
imp 17693 89
imp 253 17694
imp 17695 89
imp 17696 89
imp 237 17697
imp 17698 89
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 378
all 17712
all 17713
all 17714
imp 2672 17715
spec 1435 889 4030
spec 17716 293 17717
mp 3543 17718 4030
spec 17668 267 17719
spec 17665 283 17720
spec 17628 132 17721
mp 3622 17722 4030
mp 16026 17604 17723
= 939 17
imp 17725 89
all 17726
imp 17727 89
= 3554 1737
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
all 17733
imp 17734 89
= 1478 117
imp 17736 89
all 17737
imp 17738 89
= 260 1
imp 574 17740
imp 17739 17741
imp 15255 17742
imp 1874 109
imp 3373 17744
imp 1856 17745
all 17746
spec 1846 5 4030
spec 17747 283 17748
spec 17743 0 17749
+ 117 153
= 17751 1737
imp 17752 89
all 17753
imp 17754 89
imp 17755 89
all 17756
imp 17757 89
+ 117 391
= 3554 17759
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
+ 132 1775
= 15248 17767
imp 17768 89
all 17769
imp 17770 89
imp 17771 89
all 17772
imp 17773 89
+ 132 1442
= 17775 1776
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
all 17780
imp 17781 89
imp 17782 15255
imp 17774 17783
= 17443 1761
imp 17785 89
all 17786
imp 17787 89
imp 17788 89
all 17789
imp 17790 89
= 17443 1849
imp 17792 89
all 17793
imp 17794 89
imp 17795 89
all 17796
imp 17797 89
imp 1856 17798
imp 17791 17799
all 17800
+ 132 3517
+ 117 3519
= 17802 17803
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
all 17808
imp 17809 89
+ 117 3517
+ 17 3519
= 17811 17812
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
all 17817
imp 17818 89
= 17802 17812
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
all 17824
imp 17825 89
imp 17819 17826
imp 17810 17827
all 17828
all 17829
spec 1868 5 4030
spec 17830 283 17831
spec 17801 5 17832
spec 17784 0 17833
imp 2451 3346
imp 17835 89
imp 17836 89
imp 253 17837
imp 17838 89
imp 17839 89
imp 237 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 17848 89
all 17849
imp 17850 89
imp 17851 89
all 17852
imp 17853 89
= 2341 2732
imp 17855 89
all 17856
imp 17857 89
+ 2737 293
= 132 17859
imp 17860 89
all 17861
imp 17862 89
imp 17863 89
imp 17858 17864
imp 17865 89
= 1465 2747
imp 17867 89
all 17868
imp 17869 89
+ 2752 295
= 17 17871
imp 17872 89
all 17873
imp 17874 89
imp 17875 89
imp 17870 17876
imp 17877 89
imp 17878 89
imp 17866 17879
imp 17880 89
imp 17881 89
imp 2728 17882
imp 17883 89
imp 17884 89
imp 253 17885
imp 17886 89
imp 17887 89
imp 237 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 17899 89
all 17900
imp 17901 89
= 132 17
= 117 1
imp 17904 89
imp 17903 17905
imp 17906 89
imp 9315 17907
imp 17902 17908
imp 3206 6453
imp 17910 89
imp 17911 89
imp 253 17912
imp 17913 89
imp 17914 89
imp 237 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
all 17924
imp 17925 89
imp 17926 89
all 17927
imp 17928 89
= 283 5
= 132 1
imp 17931 89
imp 17930 17932
imp 17933 89
imp 9466 17934
imp 17929 17935
all 17936
imp 12354 8579
imp 17938 89
imp 17939 89
imp 9573 17940
imp 17941 89
imp 17942 89
imp 253 17943
imp 17944 89
imp 17945 89
imp 237 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
all 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
all 17958
imp 17959 89
= 260 5
imp 17961 1517
imp 17962 89
imp 9608 17963
imp 17960 17964
all 17965
all 17966
imp 4720 9763
imp 17968 89
imp 17969 89
imp 253 17970
imp 17971 89
imp 17972 89
imp 237 17973
imp 17974 89
imp 17975 89
all 17976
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
imp 9667 1519
imp 17987 17988
all 17989
all 17990
all 17991
imp 4999 1282
imp 17993 89
imp 17994 89
imp 253 17995
imp 17996 89
imp 17997 89
imp 237 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
all 18010
imp 18011 89
imp 18012 1519
imp 5019 18013
all 18014
all 18015
all 18016
all 18017
+ 5187 1207
s 18019
+ 18020 1
= 18021 302
imp 18022 89
all 18023
imp 18024 89
+ 307 18019
= 267 18026
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
imp 18025 18031
imp 18032 89
imp 18033 5220
imp 18034 89
imp 292 18035
imp 276 18036
imp 1203 18037
all 18038
all 18039
all 18040
imp 18041 1494
imp 18042 89
imp 18043 89
imp 253 18044
imp 18045 89
imp 18046 89
imp 237 18047
imp 18048 89
imp 18049 89
all 18050
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
all 18059
imp 18060 89
imp 18041 1282
imp 18062 89
imp 18063 89
imp 253 18064
imp 18065 89
imp 18066 89
imp 237 18067
imp 18068 89
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
all 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
imp 18081 1519
imp 18061 18082
all 18083
all 18084
all 18085
all 18086
all 18087
spec 1527 889 4030
spec 18088 293 18089
spec 18018 295 18090
spec 17992 117 18091
spec 17967 17 18092
spec 17937 5 18093
spec 17909 1 18094
imp 12029 2724
all 18096
all 18097
all 18098
imp 18099 12067
imp 18100 89
imp 18101 89
imp 253 18102
imp 18103 89
imp 18104 89
imp 237 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
all 18117
imp 18118 89
subst 18119 260 295 4030 4030
mp 17854 18095 18120
mp 2506 18121 4030
mp 1515 4030 4030
intro 18123
intro 18124
mp 1518 18122 18125
intro 18126
dne 18127
subst 15255 117 5 18128 4030
mp 17766 17834 18129
spec 2667 5 4030
mp 17758 18130 18131
mp 17735 17750 18132
= 956 5
imp 18134 89
all 18135
imp 18136 89
imp 18137 89
imp 17728 18138
= 1465 293
imp 18140 89
all 18141
imp 18142 89
= 2341 889
imp 18144 89
all 18145
imp 18146 89
= 939 5
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
imp 17739 18152
imp 18153 89
imp 9315 18154
imp 9267 18155
imp 18147 18156
= 2324 896
imp 18158 89
all 18159
imp 18160 89
= 1465 17
imp 18162 89
all 18163
imp 18164 89
= 1478 5
imp 18166 89
all 18167
imp 18168 89
imp 18169 89
imp 18165 18170
imp 18171 89
imp 9466 18172
imp 9418 18173
imp 18161 18174
all 18175
= 2729 894
imp 18177 89
all 18178
imp 18179 89
= 2341 17
imp 18181 89
all 18182
imp 18183 89
imp 18184 1666
imp 18185 89
imp 9608 18186
imp 9569 18187
imp 18180 18188
all 18189
all 18190
= 3207 1206
imp 18192 89
all 18193
imp 18194 89
imp 9667 1668
imp 9647 18196
imp 18195 18197
all 18198
all 18199
all 18200
= 956 1204
imp 18202 89
all 18203
imp 18204 89
imp 9803 1668
imp 5019 18206
imp 18205 18207
all 18208
all 18209
all 18210
all 18211
imp 5228 1637
imp 18213 89
imp 18214 89
imp 253 18215
imp 18216 89
imp 18217 89
imp 237 18218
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
imp 18229 89
all 18230
imp 18231 89
imp 18232 1668
imp 13702 18233
imp 1532 18234
all 18235
all 18236
all 18237
all 18238
all 18239
+ 5442 1535
s 18241
+ 18242 1
= 18243 302
imp 18244 89
all 18245
imp 18246 89
+ 307 18241
= 267 18248
imp 18249 89
all 18250
imp 18251 89
imp 18252 89
imp 18247 18253
imp 18254 89
imp 18255 5475
imp 18256 89
imp 292 18257
imp 276 18258
imp 1203 18259
all 18260
all 18261
all 18262
imp 18263 1494
imp 18264 89
imp 18265 89
imp 253 18266
imp 18267 89
imp 18268 89
imp 237 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
imp 18280 89
all 18281
imp 18282 89
imp 1599 18259
all 18284
all 18285
all 18286
imp 18287 1637
imp 18288 89
imp 18289 89
imp 253 18290
imp 18291 89
imp 18292 89
imp 237 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
imp 18304 89
all 18305
imp 18306 89
imp 18307 1668
imp 18283 18308
imp 1532 18309
all 18310
all 18311
all 18312
all 18313
all 18314
all 18315
imp 2672 18316
spec 1679 889 4030
spec 18317 293 18318
mp 3543 18319 4030
spec 18240 295 18320
spec 18212 267 18321
spec 18201 283 18322
spec 18191 132 18323
spec 18176 5 18324
spec 18157 1 18325
= 2341 5
imp 18327 89
all 18328
imp 18329 89
imp 10438 89
imp 18331 18330
imp 10299 18332
spec 215 267 4030
spec 18333 260 18334
mp 3548 18335 4030
mp 15856 18336 4030
subst 18330 260 295 4030 18337
mp 18143 18326 18338
mp 3622 18339 4030
mp 2506 18340 4030
mp 17728 4030 4030
intro 18342
intro 18343
mp 18139 18341 18344
intro 18345
dne 18346
mp 17728 18133 18347
imp 9315 641
imp 9466 378
all 18350
spec 17668 295 17719
spec 18351 5 18352
spec 18349 1 18353
mp 2506 18354 4030
mp 378 18348 18355
refl 283
law 18357
subst 15859 283 0 18356 18358
mp 17601 17724 18359
intro 18360
dne 18361
mp 3671 4030 18362
intro 18363
mp 15858 17600 18364
intro 18365
dne 18366
mp 3671 4030 18367
intro 18368
= 1465 295
imp 18370 89
all 18371
imp 18372 89
spec 186 267 4030
= 2 295
imp 18375 89
all 18376
imp 18377 89
= 1465 0
imp 18379 89
all 18380
imp 18381 89
= 2341 0
imp 18383 89
all 18384
imp 18385 89
imp 102 18330
imp 18386 18387
= 2324 17
imp 18389 89
all 18390
imp 18391 89
= 2324 5
imp 18393 89
all 18394
imp 18395 89
imp 113 18396
imp 18392 18397
all 18398
spec 130 940 4030
spec 18399 0 18400
spec 18388 267 18401
= 3549 0
imp 18403 89
all 18404
imp 18405 89
= 1465 267
imp 18407 89
all 18408
imp 18409 89
= 2341 295
imp 18411 89
all 18412
imp 18413 89
= 3544 5
imp 18415 89
all 18416
imp 18417 89
imp 18418 18330
imp 18414 18419
spec 18399 260 18400
spec 18420 0 18421
mp 18410 18422 18337
* 221 1
= 18424 0
refl 295
law 18426
subst 16274 295 0 4030 18427
* 221 0
= 18429 1
* 4376 0
mul0 4376
law 18432
* 1 0
= 18429 18434
refl 18429
law 18436
subst 18435 221 4376 4427 18437
subst 18430 18431 0 18433 18438
subst 18425 0 295 18428 18439
subst 18418 2533 0 18440 4030
mp 18406 18423 18441
mp 18382 18402 18442
spec 102 267 4030
mp 18378 18443 18444
mp 18373 18374 18445
intro 18446
dne 18447
mp 3671 4030 18448
intro 18449
mp 9165 18369 18450
intro 18451
dne 18452
mp 3671 4030 18453
intro 18454
mp 3671 4030 4030
intro 18456
mp 15856 18455 18457
intro 18458
dne 18459
intro 18460
intro 18461
intro 18462
intro 18463
intro 18464
intro 18465
intro 18466
intro 18467
intro 18468
gen 18469
gen 18470
gen 18471
gen 18472
gen 18473
gen 18474
gen 18475
gen 18476
gen 18477
gen 18478
gen 18479
mp 3691 15855 18480
intro 18481
+ 17 2634
= 4917 18483
imp 18484 89
all 18485
imp 18486 89
imp 18487 89
all 18488
imp 18489 89
= 255 260
imp 18491 89
all 18492
imp 18493 89
imp 16043 1516
imp 18494 18495
imp 18490 18496
+ 117 296
= 18498 7498
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
all 18503
imp 18504 89
imp 2899 109
imp 16143 18506
imp 18505 18507
all 18508
spec 1846 132 4030
spec 18509 5 18510
spec 18497 1 18511
= 3518 17812
imp 18513 89
all 18514
imp 18515 89
imp 18516 89
all 18517
imp 18518 89
+ 283 3519
= 17811 18520
imp 18521 89
all 18522
imp 18523 89
imp 18524 89
all 18525
imp 18526 89
+ 260 2634
= 4917 18528
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
+ 260 2632
= 18536 18483
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
all 18541
imp 18542 89
imp 18543 18490
imp 18535 18544
+ 117 4954
= 4953 18546
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
all 18551
imp 18552 89
imp 18505 7512
imp 18553 18554
all 18555
+ 132 7515
= 18557 7517
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
= 18557 7526
imp 18565 89
all 18566
imp 18567 89
imp 18568 89
all 18569
imp 18570 89
imp 7533 18571
imp 18564 18572
all 18573
all 18574
spec 1868 132 4030
spec 18575 5 18576
spec 18556 117 18577
spec 18545 1 18578
imp 5173 2890
= 16044 283
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
imp 16043 18585
imp 18586 89
imp 16026 18587
imp 18588 89
imp 18580 18589
imp 18590 89
+ 17 2632
= 18592 18528
imp 18593 89
all 18594
imp 18595 89
imp 18596 89
all 18597
imp 18598 89
imp 18591 18599
imp 1118 3386
= 1121 260
imp 18602 89
all 18603
imp 18604 89
imp 18605 89
imp 530 18606
imp 18607 89
imp 378 18608
imp 18609 89
imp 18601 18610
imp 18611 89
= 1736 3991
imp 18613 89
all 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18612 18619
all 18620
spec 1952 117 4030
spec 18621 132 18622
spec 18600 5 18623
mp 3503 18624 4030
mp 18527 18579 18625
= 18536 3952
imp 18627 89
all 18628
imp 18629 89
imp 18630 89
all 18631
imp 18632 89
+ 283 2632
= 18634 18483
imp 18635 89
all 18636
imp 18637 89
imp 18638 89
all 18639
imp 18640 89
imp 18641 18543
imp 18633 18642
+ 267 296
= 18644 18546
imp 18645 89
all 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
= 18644 7498
imp 18652 89
all 18653
imp 18654 89
imp 18655 89
all 18656
imp 18657 89
imp 18505 18658
imp 18651 18659
all 18660
spec 18575 117 18576
spec 18661 17 18662
spec 18643 1 18663
mp 3527 18664 4030
+ 17 3517
= 18666 3520
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
all 18671
imp 18672 89
= 3951 18483
imp 18674 89
all 18675
imp 18676 89
imp 18677 89
all 18678
imp 18679 89
+ 117 2634
= 18592 18681
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
all 18686
imp 18687 89
imp 18680 18688
= 7586 18546
imp 18690 89
all 18691
imp 18692 89
imp 18693 89
all 18694
imp 18695 89
imp 18505 18696
all 18697
spec 1795 132 4030
spec 18698 1 18699
spec 18689 17 18700
imp 5173 1099
= 16044 132
imp 18703 89
all 18704
imp 18705 89
imp 18706 89
imp 16043 18707
imp 18708 89
imp 16026 18709
imp 18710 89
imp 18702 18711
imp 18712 89
= 18592 3952
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
imp 18713 18720
imp 1118 2890
= 1121 283
imp 18723 89
all 18724
imp 18725 89
imp 18726 89
imp 530 18727
imp 18728 89
imp 378 18729
imp 18730 89
imp 18722 18731
imp 18732 89
+ 260 391
= 1736 18734
imp 18735 89
all 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18733 18741
all 18742
spec 1952 17 4030
spec 18743 132 18744
spec 18721 1 18745
mp 3516 18746 4030
mp 18673 18701 18747
mp 17826 18665 18748
mp 18519 18626 18749
mp 17819 18512 18750
mp 3500 4030 4030
intro 18752
intro 18753
mp 3502 4030 18754
intro 18755
dne 18756
= 0 132
imp 18758 89
= 2 283
imp 18760 89
all 18761
imp 18762 89
spec 17411 132 17412
spec 102 132 4030
mp 18763 18764 18765
subst 196 0 132 4030 12304
mp 3136 4030 18767
intro 18768
mp 18759 18766 18769
mp 3491 18757 18770
mp 659 4030 4030
intro 18772
intro 18773
mp 3498 18771 18774
intro 18775
dne 18776
mp 659 18751 18777
mp 3513 4030 4030
intro 18779
intro 18780
mp 3515 4030 18781
intro 18782
dne 18783
mp 3491 18784 18770
mp 1915 4030 4030
intro 18786
intro 18787
mp 3511 18785 18788
intro 18789
dne 18790
mp 1915 18778 18791
mp 109 4030 18792
intro 18793
= 1 5
mp 3504 4030 4030
intro 18796
intro 18797
mp 3515 4030 18798
intro 18799
dne 18800
mp 3136 18801 4030
refl 1
law 18803
subst 18795 1 17 18802 18804
+ 283 3469
+ 132 48
= 18806 18807
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
= 117 17
imp 18814 18815
imp 18815 18814
imp 18817 89
imp 18816 18818
+ 260 3469
= 18820 3471
imp 18821 89
all 18822
imp 18823 89
imp 18824 89
all 18825
imp 18826 89
imp 18827 17931
imp 17931 18827
imp 18829 89
imp 18828 18830
imp 18831 89
spec 3484 117 4030
spec 18832 17 18833
mp 18816 4030 4030
intro 18835
intro 18836
mp 18819 18834 18837
intro 18838
dne 18839
+ 260 69
+ 283 70
= 18841 18842
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
subst 18849 132 0 4030 4030
mp 18814 18840 18850
subst 17931 17 1 18805 18851
mp 3487 4030 4030
intro 18853
intro 18854
mp 3502 4030 18855
intro 18856
dne 18857
mp 3136 18858 4030
subst 1516 117 1 18852 18859
mp 109 4030 18860
intro 18861
mp 3137 18794 18862
intro 18863
dne 18864
intro 18865
mp 3528 4030 18866
= 17811 3520
imp 18868 89
all 18869
imp 18870 89
imp 18871 89
all 18872
imp 18873 89
= 3518 17803
imp 18875 89
all 18876
imp 18877 89
imp 18878 89
all 18879
imp 18880 89
= 18536 7578
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
all 18886
imp 18887 89
imp 18490 18543
imp 18888 18889
spec 18661 5 18662
spec 18890 17 18891
= 18592 7578
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 18490 18899
spec 18698 5 18699
spec 18900 117 18901
mp 18527 18902 18625
mp 18881 18892 18903
refl 5
law 18905
subst 1119 5 1 4030 18906
subst 18720 1 5 18907 18747
mp 18874 18904 18908
intro 18909
mp 3529 18867 18910
intro 18911
intro 18912
intro 18913
gen 18914
gen 18915
gen 18916
gen 18917
gen 18918
mp 3539 18482 18919
intro 18920
* 0 17
+ 132 18922
= 18923 1
= 3470 1
+ 17 0
add0 17
law 18927
= 3470 118
spec 49 1 4030
refl 3471
law 18931
subst 18929 48 0 18930 18932
subst 18925 18926 17 18928 18933
subst 18924 3471 17 18934 4030
= 1 18923
+ 117 0
add0 117
law 18938
= 18923 133
spec 49 5 4030
refl 3470
law 18942
subst 18940 3469 0 18941 18943
subst 18924 18937 117 18939 18944
subst 18936 3470 117 18945 18943
subst 17931 3470 17 18935 18946
mp 18815 4030 18947
intro 18948
gen 18949
mp 3474 4030 18950
intro 18951
dne 18952
mp 37 4030 18953
intro 18954
gen 18955
mp 3477 4030 18956
intro 18957
dne 18958
intro 18959
mp 3479 4030 18960
+ 132 3469
= 18962 3471
imp 18963 89
all 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
+ 17 3469
= 18970 3471
imp 18971 89
all 18972
imp 18973 89
imp 18974 89
all 18975
imp 18976 89
spec 2945 0 4030
spec 18977 5 18978
subst 18969 5 1 4030 18979
intro 18980
mp 3480 18961 18981
intro 18982
gen 18983
gen 18984
mp 3485 18921 18985
intro 18986
imp 2679 89
imp 893 4995
all 18989
all 18990
all 18991
imp 18992 975
imp 18993 89
imp 18994 89
imp 253 18995
imp 18996 89
imp 18997 89
imp 237 18998
imp 18999 89
imp 19000 89
all 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
all 19016
imp 893 5224
all 19018
all 19019
all 19020
imp 19021 975
imp 19022 89
imp 19023 89
imp 253 19024
imp 19025 89
imp 19026 89
imp 237 19027
imp 19028 89
imp 19029 89
all 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
imp 19038 89
all 19039
imp 19040 89
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
+ 5442 897
s 19048
+ 19049 1
= 19050 302
imp 19051 89
all 19052
imp 19053 89
+ 307 19048
= 267 19055
imp 19056 89
all 19057
imp 19058 89
imp 19059 89
imp 19054 19060
imp 19061 89
imp 19062 5475
imp 19063 89
imp 292 19064
imp 276 19065
imp 893 19066
all 19067
all 19068
all 19069
imp 19070 975
imp 19071 89
imp 19072 89
imp 253 19073
imp 19074 89
imp 19075 89
imp 237 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
imp 19090 89
all 19091
imp 19092 89
imp 19093 89
all 19094
imp 19095 89
all 19096
spec 1082 1206 4030
spec 19097 894 19098
spec 19047 1 19099
= 956 132
imp 19101 89
all 19102
imp 19103 89
= 4784 894
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
= 1206 896
imp 19110 89
= 5157 2186
imp 19112 89
all 19113
= 4948 2186
imp 19115 89
all 19116
imp 19117 89
= 5416 1204
imp 19119 89
all 19120
imp 19121 89
imp 7337 7383
imp 19122 19123
= 5644 17
imp 19125 89
all 19126
imp 19127 89
= 5644 5
imp 19129 89
all 19130
imp 19131 89
imp 113 19132
imp 19128 19133
all 19134
spec 130 1206 4030
spec 19135 894 19136
spec 19124 4292 19137
= 5157 2730
imp 19139 89
all 19140
imp 19141 89
= 5416 3208
imp 19143 89
all 19144
imp 19145 89
= 5024 5
imp 19147 89
all 19148
imp 19149 89
imp 19150 7383
imp 19146 19151
spec 19135 2452 19136
spec 19152 894 19153
spec 107 1206 4030
mp 19142 19154 19155
mp 16190 19156 4030
mp 15617 19138 19157
mp 19118 19158 4030
= 939 283
imp 19160 89
all 19161
imp 19162 89
imp 893 5707
all 19164
all 19165
all 19166
imp 19167 975
imp 19168 89
imp 19169 89
imp 253 19170
imp 19171 89
imp 19172 89
imp 237 19173
imp 19174 89
imp 19175 89
all 19176
imp 19177 89
imp 19178 89
all 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
all 19188
imp 19189 89
imp 19190 89
all 19191
imp 893 5966
all 19193
all 19194
all 19195
imp 19196 975
imp 19197 89
imp 19198 89
imp 253 19199
imp 19200 89
imp 19201 89
imp 237 19202
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 19207 89
all 19208
imp 19209 89
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
+ 6166 897
s 19223
+ 19224 1
= 19225 302
imp 19226 89
all 19227
imp 19228 89
+ 307 19223
= 267 19230
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 19229 19235
imp 19236 89
imp 19237 6199
imp 19238 89
imp 292 19239
imp 276 19240
imp 893 19241
all 19242
all 19243
all 19244
imp 19245 975
imp 19246 89
imp 19247 89
imp 253 19248
imp 19249 89
imp 19250 89
imp 237 19251
imp 19252 89
imp 19253 89
all 19254
imp 19255 89
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
all 19263
imp 19264 89
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
all 19271
spec 1082 2032 4030
spec 19272 1533 19273
spec 19222 1 19274
= 1478 260
imp 19276 89
all 19277
imp 19278 89
+ 295 283
s 19280
+ 19281 1
= 19282 10655
imp 19283 89
all 19284
imp 19285 89
+ 293 5
s 19287
+ 19288 1
+ 295 5
= 19289 19290
imp 19291 89
all 19292
imp 19293 89
imp 19294 18414
s 12156
+ 19296 1
= 19297 18
imp 19298 89
all 19299
imp 19300 89
imp 19301 18392
all 19302
spec 1150 267 4030
spec 19303 260 19304
spec 19295 132 19305
+ 293 260
s 19307
+ 19308 1
= 19309 5
imp 19310 89
all 19311
imp 19312 89
+ 267 5
= 10547 1
= 1 10655
= 260 896
imp 6154 19317
= 238 889
imp 19319 89
all 19320
imp 19321 89
= 1478 889
imp 19323 89
all 19324
imp 19325 89
+ 7545 267
= 19327 894
imp 19328 89
all 19329
imp 19330 89
imp 19331 89
imp 19326 19332
imp 19333 89
imp 19322 19334
imp 19335 89
imp 19318 19336
imp 19337 89
imp 1599 5707
all 19339
all 19340
all 19341
imp 19342 5256
imp 19343 89
imp 19344 89
imp 253 19345
imp 19346 89
imp 19347 89
imp 237 19348
imp 19349 89
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
all 19354
imp 19355 89
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
all 19360
imp 19361 89
imp 5763 11320
imp 19363 89
imp 19364 89
imp 253 19365
imp 19366 89
imp 19367 89
imp 237 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
= 4784 5340
imp 19383 89
all 19384
imp 19385 89
+ 5345 1204
= 132 19387
imp 19388 89
all 19389
imp 19390 89
imp 19391 89
imp 19386 19392
imp 19393 89
= 4801 5355
imp 19395 89
all 19396
imp 19397 89
+ 5360 1206
= 17 19399
imp 19400 89
all 19401
imp 19402 89
imp 19403 89
imp 19398 19404
imp 19405 89
imp 19406 89
imp 19394 19407
imp 19408 89
imp 19409 89
imp 8067 19410
imp 19411 89
imp 19412 89
imp 253 19413
imp 19414 89
imp 19415 89
imp 237 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
imp 19421 89
all 19422
imp 19423 89
imp 19424 89
all 19425
imp 19426 89
imp 19427 89
all 19428
imp 19429 89
+ 283 1533
= 19431 4599
= 5024 2032
imp 19433 89
all 19434
imp 19435 89
= 5281 2030
imp 19437 89
all 19438
imp 19439 89
+ 260 2032
= 19441 3777
= 5024 5567
imp 19443 89
all 19444
imp 19445 89
+ 5572 1533
= 132 19447
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
imp 19446 19452
imp 19453 89
= 4784 5582
imp 19455 89
all 19456
imp 19457 89
+ 5587 1204
= 17 19459
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
imp 19458 19464
imp 19465 89
imp 19466 89
imp 19454 19467
imp 19468 89
imp 19469 89
imp 8183 19470
imp 19471 89
imp 19472 89
imp 253 19473
imp 19474 89
imp 19475 89
imp 237 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 19487 89
all 19488
imp 19489 89
= 5281 5837
imp 19491 89
all 19492
imp 19493 89
+ 5842 2032
= 17 19495
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 19494 19500
imp 19501 89
imp 19502 89
imp 11458 19503
imp 19504 89
imp 19505 89
imp 6009 19506
imp 19507 89
imp 19508 89
imp 253 19509
imp 19510 89
imp 19511 89
imp 237 19512
imp 19513 89
imp 19514 89
all 19515
imp 19516 89
imp 19517 89
all 19518
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
imp 19523 89
all 19524
imp 19525 89
imp 10101 2360
imp 19527 89
imp 19528 89
imp 253 19529
imp 19530 89
imp 19531 89
imp 237 19532
imp 19533 89
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
all 19538
imp 19539 89
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 3437 4712
= 7 896
imp 19548 89
all 19549
imp 19550 89
+ 8089 5
= 19552 1206
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
imp 19551 19557
imp 19558 89
imp 15938 19559
imp 19560 89
imp 19547 19561
imp 19562 89
+ 1 283
= 19564 889
imp 19563 19565
imp 19546 19566
imp 19526 19567
imp 19490 19568
imp 19442 19569
imp 19440 19570
imp 5894 19571
imp 5891 19572
= 5508 2281
imp 19574 89
all 19575
imp 19576 89
+ 267 2030
= 19578 5411
= 5281 5822
imp 19580 89
all 19581
imp 19582 89
+ 5827 2032
= 132 19584
imp 19585 89
all 19586
imp 19587 89
imp 19588 89
imp 19583 19589
imp 19590 89
= 5024 5837
imp 19592 89
all 19593
imp 19594 89
+ 5842 1533
= 17 19596
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
imp 19595 19601
imp 19602 89
imp 19603 89
imp 19591 19604
imp 19605 89
imp 19606 89
imp 8329 19607
imp 19608 89
imp 19609 89
imp 253 19610
imp 19611 89
imp 19612 89
imp 237 19613
imp 19614 89
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
all 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
= 16477 6068
imp 19628 89
all 19629
imp 19630 89
+ 6073 2281
= 132 19632
imp 19633 89
all 19634
imp 19635 89
imp 19636 89
imp 19631 19637
imp 19638 89
= 5508 6083
imp 19640 89
all 19641
imp 19642 89
+ 6088 2030
= 17 19644
imp 19645 89
all 19646
imp 19647 89
imp 19648 89
imp 19643 19649
imp 19650 89
imp 19651 89
imp 19639 19652
imp 19653 89
imp 19654 89
imp 6231 19655
imp 19656 89
imp 19657 89
imp 253 19658
imp 19659 89
imp 19660 89
imp 237 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
all 19673
imp 19674 89
imp 2384 6203
all 19676
all 19677
all 19678
imp 5723 2865
imp 19680 89
imp 19681 89
imp 19679 19682
imp 19683 89
imp 19684 89
imp 253 19685
imp 19686 89
imp 19687 89
imp 237 19688
imp 19689 89
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
imp 19701 89
= 1 1206
imp 4909 19703
= 7 894
imp 19705 89
all 19706
imp 19707 89
+ 8206 5
= 19709 1204
imp 19710 89
all 19711
imp 19712 89
imp 19713 89
imp 19708 19714
imp 19715 89
imp 9071 19716
imp 19717 89
imp 19704 19718
imp 19719 89
= 12314 896
imp 19720 19721
imp 19702 19722
imp 19675 19723
imp 19627 19724
imp 19579 19725
imp 19577 19726
imp 6141 19727
imp 6138 19728
all 19729
= 16477 2686
imp 19731 89
all 19732
imp 19733 89
+ 295 2281
= 19735 5639
= 5508 6068
imp 19737 89
all 19738
imp 19739 89
+ 6073 2030
= 132 19741
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
imp 19740 19746
imp 19747 89
= 5281 6083
imp 19749 89
all 19750
imp 19751 89
+ 6088 2032
= 17 19753
imp 19754 89
all 19755
imp 19756 89
imp 19757 89
imp 19752 19758
imp 19759 89
imp 19760 89
imp 19748 19761
imp 19762 89
imp 19763 89
imp 8465 19764
imp 19765 89
imp 19766 89
imp 253 19767
imp 19768 89
imp 19769 89
imp 237 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
all 19776
imp 19777 89
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
= 16618 6290
imp 19785 89
all 19786
imp 19787 89
+ 6295 2686
= 132 19789
imp 19790 89
all 19791
imp 19792 89
imp 19793 89
imp 19788 19794
imp 19795 89
= 16477 6305
imp 19797 89
all 19798
imp 19799 89
+ 6310 2281
= 17 19801
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 19800 19806
imp 19807 89
imp 19808 89
imp 19796 19809
imp 19810 89
imp 19811 89
imp 16959 19812
imp 19813 89
imp 19814 89
imp 253 19815
imp 19816 89
imp 19817 89
imp 237 19818
imp 19819 89
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
all 19824
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
all 19830
imp 19831 89
= 1478 2454
imp 19833 89
all 19834
imp 19835 89
+ 2459 267
= 132 19837
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
imp 19836 19842
imp 19843 89
= 939 2469
imp 19845 89
all 19846
imp 19847 89
+ 2474 260
= 17 19849
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 19848 19854
imp 19855 89
imp 19856 89
imp 19844 19857
imp 19858 89
imp 19859 89
imp 17031 19860
imp 19861 89
imp 19862 89
imp 253 19863
imp 19864 89
imp 19865 89
imp 237 19866
imp 19867 89
imp 19868 89
all 19869
imp 19870 89
imp 19871 89
all 19872
imp 19873 89
imp 19874 89
all 19875
imp 19876 89
imp 19877 89
all 19878
imp 19879 89
= 1 1204
imp 4968 19881
= 7 1206
imp 19883 89
all 19884
imp 19885 89
+ 11431 5
= 19887 1533
imp 19888 89
all 19889
imp 19890 89
imp 19891 89
imp 19886 19892
imp 19893 89
imp 9075 19894
imp 19895 89
imp 19882 19896
imp 19897 89
= 42 894
imp 19898 19899
imp 19880 19900
imp 19832 19901
imp 19784 19902
imp 19736 19903
imp 19734 19904
imp 6364 19905
imp 6361 19906
all 19907
all 19908
= 16618 3164
imp 19910 89
all 19911
imp 19912 89
+ 293 2686
= 19914 5896
imp 6283 6635
all 19916
all 19917
all 19918
= 16477 6290
imp 19920 89
all 19921
imp 19922 89
+ 6295 2281
= 132 19924
imp 19925 89
all 19926
imp 19927 89
imp 19928 89
imp 19923 19929
imp 19930 89
= 5508 6305
imp 19932 89
all 19933
imp 19934 89
+ 6310 2030
= 17 19936
imp 19937 89
all 19938
imp 19939 89
imp 19940 89
imp 19935 19941
imp 19942 89
imp 19943 89
imp 19931 19944
imp 19945 89
imp 19946 89
imp 19919 19947
imp 19948 89
imp 19949 89
imp 253 19950
imp 19951 89
imp 19952 89
imp 237 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 19961 89
all 19962
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
= 17070 6508
imp 19968 89
all 19969
imp 19970 89
+ 6513 3164
= 132 19972
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
imp 19971 19977
imp 19978 89
= 1465 6523
imp 19980 89
all 19981
imp 19982 89
+ 6528 295
= 17 19984
imp 19985 89
all 19986
imp 19987 89
imp 19988 89
imp 19983 19989
imp 19990 89
imp 19991 89
imp 19979 19992
imp 19993 89
imp 19994 89
imp 17088 19995
imp 19996 89
imp 19997 89
imp 253 19998
imp 19999 89
imp 20000 89
imp 237 20001
imp 20002 89
imp 20003 89
all 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 17140 10885
imp 20016 89
imp 20017 89
imp 253 20018
imp 20019 89
imp 20020 89
imp 237 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
all 20027
imp 20028 89
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
all 20033
imp 20034 89
= 1 1533
imp 5178 20036
= 7 1204
imp 20038 89
all 20039
imp 20040 89
+ 11585 5
= 20042 2032
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
imp 20041 20047
imp 20048 89
imp 16072 20049
imp 20050 89
imp 20037 20051
imp 20052 89
= 42 1206
imp 20053 20054
imp 20035 20055
imp 20015 20056
imp 19967 20057
imp 19915 20058
imp 19913 20059
imp 6583 20060
imp 6580 20061
all 20062
all 20063
all 20064
= 17070 4042
imp 20066 89
all 20067
imp 20068 89
+ 889 3164
= 20070 6142
imp 6501 6810
all 20072
all 20073
all 20074
= 16618 6508
imp 20076 89
all 20077
imp 20078 89
+ 6513 2686
= 132 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 89
imp 20079 20085
imp 20086 89
= 16477 6523
imp 20088 89
all 20089
imp 20090 89
+ 6528 2281
= 17 20092
imp 20093 89
all 20094
imp 20095 89
imp 20096 89
imp 20091 20097
imp 20098 89
imp 20099 89
imp 20087 20100
imp 20101 89
imp 20102 89
imp 20075 20103
imp 20104 89
imp 20105 89
imp 253 20106
imp 20107 89
imp 20108 89
imp 237 20109
imp 20110 89
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
all 20115
imp 20116 89
imp 20117 89
all 20118
imp 20119 89
imp 20120 89
all 20121
imp 20122 89
imp 6687 6810
all 20124
all 20125
all 20126
= 2341 6694
imp 20128 89
all 20129
imp 20130 89
+ 6699 293
= 132 20132
imp 20133 89
all 20134
imp 20135 89
imp 20136 89
imp 20131 20137
imp 20138 89
= 1465 6709
imp 20140 89
all 20141
imp 20142 89
+ 6714 295
= 17 20144
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
imp 20143 20149
imp 20150 89
imp 20151 89
imp 20139 20152
imp 20153 89
imp 20154 89
imp 20127 20155
imp 20156 89
imp 20157 89
imp 253 20158
imp 20159 89
imp 20160 89
imp 237 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
imp 20172 89
all 20173
imp 20174 89
= 1478 3210
imp 20176 89
all 20177
imp 20178 89
+ 3215 267
= 132 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
imp 20179 20185
imp 20186 89
= 939 3225
imp 20188 89
all 20189
imp 20190 89
+ 3230 260
= 17 20192
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
imp 20191 20197
imp 20198 89
imp 20199 89
imp 20187 20200
imp 20201 89
imp 20202 89
imp 17206 20203
imp 20204 89
imp 20205 89
imp 253 20206
imp 20207 89
imp 20208 89
imp 237 20209
imp 20210 89
imp 20211 89
all 20212
imp 20213 89
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 5433 2890
= 7 1533
imp 20225 89
all 20226
imp 20227 89
* 1533 1
+ 20229 5
= 20230 283
imp 20231 89
all 20232
imp 20233 89
imp 20234 89
imp 20228 20235
imp 20236 89
imp 16186 20237
imp 20238 89
imp 20224 20239
imp 20240 89
= 42 1204
imp 20241 20242
imp 20223 20243
imp 20175 20244
imp 20123 20245
imp 20071 20246
imp 20069 20247
imp 6769 20248
imp 6766 20249
all 20250
all 20251
all 20252
all 20253
+ 5820 1
= 20255 4110
imp 20256 89
all 20257
imp 20258 89
+ 896 4042
= 20260 6365
imp 6687 8777
all 20262
all 20263
all 20264
= 17070 6694
imp 20266 89
all 20267
imp 20268 89
+ 6699 3164
= 132 20270
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
imp 20269 20275
imp 20276 89
= 2324 6709
imp 20278 89
all 20279
imp 20280 89
+ 6714 889
= 17 20282
imp 20283 89
all 20284
imp 20285 89
imp 20286 89
imp 20281 20287
imp 20288 89
imp 20289 89
imp 20277 20290
imp 20291 89
imp 20292 89
imp 20265 20293
imp 20294 89
imp 20295 89
imp 253 20296
imp 20297 89
imp 20298 89
imp 237 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 8642 8777
all 20314
all 20315
all 20316
= 2341 8649
imp 20318 89
all 20319
imp 20320 89
+ 8654 293
= 132 20322
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
imp 20321 20327
imp 20328 89
= 1465 8664
imp 20330 89
all 20331
imp 20332 89
+ 8669 295
= 17 20334
imp 20335 89
all 20336
imp 20337 89
imp 20338 89
imp 20333 20339
imp 20340 89
imp 20341 89
imp 20329 20342
imp 20343 89
imp 20344 89
imp 20317 20345
imp 20346 89
imp 20347 89
imp 253 20348
imp 20349 89
imp 20350 89
imp 237 20351
imp 20352 89
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
all 20357
imp 20358 89
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
all 20363
imp 20364 89
imp 4779 8777
all 20366
all 20367
all 20368
= 1478 4787
imp 20370 89
all 20371
imp 20372 89
+ 4792 267
= 132 20374
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
imp 20373 20379
imp 20380 89
= 939 4803
imp 20382 89
all 20383
imp 20384 89
+ 4808 260
= 17 20386
imp 20387 89
all 20388
imp 20389 89
imp 20390 89
imp 20385 20391
imp 20392 89
imp 20393 89
imp 20381 20394
imp 20395 89
imp 20396 89
imp 20369 20397
imp 20398 89
imp 20399 89
imp 253 20400
imp 20401 89
imp 20402 89
imp 237 20403
imp 20404 89
imp 20405 89
all 20406
imp 20407 89
imp 20408 89
all 20409
imp 20410 89
imp 20411 89
all 20412
imp 20413 89
imp 20414 89
all 20415
imp 20416 89
imp 5661 2890
= 7 2032
imp 20419 89
all 20420
imp 20421 89
* 2032 1
+ 20423 5
= 20424 283
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
imp 20422 20429
imp 20430 89
imp 16305 20431
imp 20432 89
imp 20418 20433
imp 20434 89
= 42 1533
imp 20435 20436
imp 20417 20437
imp 20365 20438
imp 20313 20439
imp 20261 20440
imp 20259 20441
imp 8757 20442
imp 6903 20443
all 20444
all 20445
all 20446
all 20447
all 20448
= 222 5669
imp 20450 89
all 20451
imp 20452 89
+ 5186 51
= 8865 20454
+ 6066 1
= 20456 4179
imp 20457 89
all 20458
imp 20459 89
+ 894 4110
= 20461 6584
* 6908 5
+ 8868 20463
s 20464
+ 20465 1
= 20466 302
imp 20467 89
all 20468
imp 20469 89
+ 307 20464
= 267 20471
imp 20472 89
all 20473
imp 20474 89
imp 20475 89
imp 20470 20476
imp 20477 89
imp 20478 8900
imp 20479 89
imp 292 20480
imp 276 20481
imp 8642 20482
all 20483
all 20484
all 20485
= 2729 8649
imp 20487 89
all 20488
imp 20489 89
+ 8654 896
= 132 20491
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
imp 20490 20496
imp 20497 89
= 2324 8664
imp 20499 89
all 20500
imp 20501 89
+ 8669 889
= 17 20503
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
imp 20502 20508
imp 20509 89
imp 20510 89
imp 20498 20511
imp 20512 89
imp 20513 89
imp 20486 20514
imp 20515 89
imp 20516 89
imp 253 20517
imp 20518 89
imp 20519 89
imp 237 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
imp 20531 89
all 20532
imp 20533 89
= 255 6597
imp 20535 89
all 20536
imp 20537 89
imp 20538 20482
all 20539
all 20540
all 20541
s 5928
* 20543 117
s 20544
= 2341 20545
imp 20546 89
all 20547
imp 20548 89
* 1 20545
+ 20550 293
= 132 20551
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20549 20556
imp 20557 89
* 20543 5
s 20559
= 1465 20560
imp 20561 89
all 20562
imp 20563 89
* 1 20560
+ 20565 295
= 17 20566
imp 20567 89
all 20568
imp 20569 89
imp 20570 89
imp 20564 20571
imp 20572 89
imp 20573 89
imp 20558 20574
imp 20575 89
imp 20576 89
imp 20542 20577
imp 20578 89
imp 20579 89
imp 253 20580
imp 20581 89
imp 20582 89
imp 237 20583
imp 20584 89
imp 20585 89
all 20586
imp 20587 89
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
imp 4716 20482
all 20598
all 20599
all 20600
= 1478 4723
imp 20602 89
all 20603
imp 20604 89
+ 4728 267
= 132 20606
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
imp 20605 20611
imp 20612 89
= 939 4738
imp 20614 89
all 20615
imp 20616 89
+ 4743 260
= 17 20618
imp 20619 89
all 20620
imp 20621 89
imp 20622 89
imp 20617 20623
imp 20624 89
imp 20625 89
imp 20613 20626
imp 20627 89
imp 20628 89
imp 20601 20629
imp 20630 89
imp 20631 89
imp 253 20632
imp 20633 89
imp 20634 89
imp 237 20635
imp 20636 89
imp 20637 89
all 20638
imp 20639 89
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
all 20644
imp 20645 89
imp 20646 89
all 20647
imp 20648 89
imp 20649 2913
imp 20597 20650
imp 20534 20651
imp 20462 20652
imp 20460 20653
imp 20455 20654
imp 20453 20655
all 20656
all 20657
all 20658
all 20659
all 20660
all 20661
= 222 5928
imp 20663 89
all 20664
imp 20665 89
* 5669 5669
+ 5441 51
= 20667 20668
+ 6288 1
= 20670 5186
imp 20671 89
all 20672
imp 20673 89
+ 267 4179
= 20675 11213
v n34
* 17 20677
* 8867 5
+ 20678 20679
s 20680
+ 20681 1
= 20682 302
imp 20683 89
all 20684
imp 20685 89
+ 307 20680
= 267 20687
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
imp 20686 20692
imp 20693 89
* 5 20677
+ 17 20695
s 20696
+ 20697 1
= 20698 321
imp 20699 89
all 20700
imp 20701 89
+ 326 20696
= 283 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20702 20708
imp 20709 89
imp 20710 89
imp 20694 20711
imp 20712 89
imp 292 20713
imp 276 20714
imp 20538 20715
all 20716
all 20717
all 20718
= 2729 20545
imp 20720 89
all 20721
imp 20722 89
+ 20550 896
= 132 20724
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
imp 20723 20729
imp 20730 89
= 2324 20560
imp 20732 89
all 20733
imp 20734 89
+ 20565 889
= 17 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20735 20741
imp 20742 89
imp 20743 89
imp 20731 20744
imp 20745 89
imp 20746 89
imp 20719 20747
imp 20748 89
imp 20749 89
imp 253 20750
imp 20751 89
imp 20752 89
imp 237 20753
imp 20754 89
imp 20755 89
all 20756
imp 20757 89
imp 20758 89
all 20759
imp 20760 89
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
all 20765
imp 20766 89
= 255 6772
imp 20768 89
all 20769
imp 20770 89
imp 20771 20715
all 20772
all 20773
all 20774
s 6165
* 20776 117
s 20777
= 2341 20778
imp 20779 89
all 20780
imp 20781 89
* 1 20778
+ 20783 293
= 132 20784
imp 20785 89
all 20786
imp 20787 89
imp 20788 89
imp 20782 20789
imp 20790 89
* 20776 5
s 20792
= 1465 20793
imp 20794 89
all 20795
imp 20796 89
* 1 20793
+ 20798 295
= 17 20799
imp 20800 89
all 20801
imp 20802 89
imp 20803 89
imp 20797 20804
imp 20805 89
imp 20806 89
imp 20791 20807
imp 20808 89
imp 20809 89
imp 20775 20810
imp 20811 89
imp 20812 89
imp 253 20813
imp 20814 89
imp 20815 89
imp 237 20816
imp 20817 89
imp 20818 89
all 20819
imp 20820 89
imp 20821 89
all 20822
imp 20823 89
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
all 20828
imp 20829 89
imp 2384 20715
all 20831
all 20832
all 20833
imp 20834 2868
imp 20835 89
imp 20836 89
imp 253 20837
imp 20838 89
imp 20839 89
imp 237 20840
imp 20841 89
imp 20842 89
all 20843
imp 20844 89
imp 20845 89
all 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
imp 20851 89
all 20852
imp 20853 89
imp 20854 2913
imp 20830 20855
imp 20767 20856
imp 20676 20857
imp 20674 20858
imp 20669 20859
imp 20666 20860
all 20861
all 20862
all 20863
all 20864
all 20865
all 20866
all 20867
= 222 6165
imp 20869 89
all 20870
imp 20871 89
* 5928 5928
+ 5669 51
= 20873 20874
+ 6506 1
= 20876 293
imp 20877 89
all 20878
imp 20879 89
= 2680 11365
v n35
* 17 20882
* 20677 5
+ 20883 20884
s 20885
+ 20886 1
= 20887 302
imp 20888 89
all 20889
imp 20890 89
+ 307 20885
= 267 20892
imp 20893 89
all 20894
imp 20895 89
imp 20896 89
imp 20891 20897
imp 20898 89
* 5 20882
+ 17 20900
s 20901
+ 20902 1
= 20903 321
imp 20904 89
all 20905
imp 20906 89
+ 326 20901
= 283 20908
imp 20909 89
all 20910
imp 20911 89
imp 20912 89
imp 20907 20913
imp 20914 89
imp 20915 89
imp 20899 20916
imp 20917 89
imp 292 20918
imp 276 20919
imp 20771 20920
all 20921
all 20922
all 20923
= 2729 20778
imp 20925 89
all 20926
imp 20927 89
+ 20783 896
= 132 20929
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
imp 20928 20934
imp 20935 89
= 2324 20793
imp 20937 89
all 20938
imp 20939 89
+ 20798 889
= 17 20941
imp 20942 89
all 20943
imp 20944 89
imp 20945 89
imp 20940 20946
imp 20947 89
imp 20948 89
imp 20936 20949
imp 20950 89
imp 20951 89
imp 20924 20952
imp 20953 89
imp 20954 89
imp 253 20955
imp 20956 89
imp 20957 89
imp 237 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
imp 20969 89
all 20970
imp 20971 89
imp 2447 20920
all 20973
all 20974
all 20975
imp 20976 2816
imp 20977 89
imp 20978 89
imp 253 20979
imp 20980 89
imp 20981 89
imp 237 20982
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 2384 20920
all 20997
all 20998
all 20999
imp 21000 2868
imp 21001 89
imp 21002 89
imp 253 21003
imp 21004 89
imp 21005 89
imp 237 21006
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
imp 21017 89
all 21018
imp 21019 89
imp 21020 2913
imp 20996 21021
imp 20972 21022
imp 20881 21023
imp 20880 21024
imp 20875 21025
imp 20872 21026
all 21027
all 21028
all 21029
all 21030
all 21031
all 21032
all 21033
all 21034
= 222 6383
imp 21036 89
all 21037
imp 21038 89
* 6165 6165
+ 5928 51
= 21040 21041
v n36
* 17 21043
* 20882 5
+ 21044 21045
s 21046
+ 21047 1
= 21048 302
imp 21049 89
all 21050
imp 21051 89
+ 307 21046
= 267 21053
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
imp 21052 21058
imp 21059 89
* 5 21043
+ 17 21061
s 21062
+ 21063 1
= 21064 321
imp 21065 89
all 21066
imp 21067 89
+ 326 21062
= 283 21069
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
imp 21068 21074
imp 21075 89
imp 21076 89
imp 21060 21077
imp 21078 89
imp 292 21079
imp 276 21080
imp 2685 21081
all 21082
all 21083
all 21084
imp 21085 2764
imp 21086 89
imp 21087 89
imp 253 21088
imp 21089 89
imp 21090 89
imp 237 21091
imp 21092 89
imp 21093 89
all 21094
imp 21095 89
imp 21096 89
all 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 2447 21081
all 21106
all 21107
all 21108
imp 21109 2816
imp 21110 89
imp 21111 89
imp 253 21112
imp 21113 89
imp 21114 89
imp 237 21115
imp 21116 89
imp 21117 89
all 21118
imp 21119 89
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
all 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
imp 2384 21081
all 21130
all 21131
all 21132
imp 21133 2868
imp 21134 89
imp 21135 89
imp 253 21136
imp 21137 89
imp 21138 89
imp 237 21139
imp 21140 89
imp 21141 89
all 21142
imp 21143 89
imp 21144 89
all 21145
imp 21146 89
imp 21147 89
all 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 21153 2913
imp 21129 21154
imp 21105 21155
imp 2681 21156
imp 2679 21157
imp 21042 21158
imp 21039 21159
all 21160
all 21161
all 21162
all 21163
all 21164
all 21165
all 21166
all 21167
all 21168
= 222 6597
imp 21170 89
all 21171
imp 21172 89
* 6383 6383
= 21174 2674
v n37
* 17 21176
+ 21177 2688
s 21178
+ 21179 1
= 21180 302
imp 21181 89
all 21182
imp 21183 89
+ 307 21178
= 267 21185
imp 21186 89
all 21187
imp 21188 89
imp 21189 89
imp 21184 21190
imp 21191 89
* 5 21176
+ 17 21193
s 21194
+ 21195 1
= 21196 321
imp 21197 89
all 21198
imp 21199 89
+ 326 21194
= 283 21201
imp 21202 89
all 21203
imp 21204 89
imp 21205 89
imp 21200 21206
imp 21207 89
imp 21208 89
imp 21192 21209
imp 21210 89
imp 292 21211
imp 276 21212
imp 2685 21213
all 21214
all 21215
all 21216
imp 21217 2764
imp 21218 89
imp 21219 89
imp 253 21220
imp 21221 89
imp 21222 89
imp 237 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
imp 21231 89
all 21232
imp 21233 89
imp 21234 89
all 21235
imp 21236 89
imp 2447 21213
all 21238
all 21239
all 21240
imp 21241 2816
imp 21242 89
imp 21243 89
imp 253 21244
imp 21245 89
imp 21246 89
imp 237 21247
imp 21248 89
imp 21249 89
all 21250
imp 21251 89
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 2384 21213
all 21262
all 21263
all 21264
imp 21265 2868
imp 21266 89
imp 21267 89
imp 253 21268
imp 21269 89
imp 21270 89
imp 237 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
all 21280
imp 21281 89
imp 21282 89
all 21283
imp 21284 89
imp 21285 2913
imp 21261 21286
imp 21237 21287
imp 2681 21288
imp 2679 21289
imp 21175 21290
imp 21173 21291
all 21292
all 21293
all 21294
all 21295
all 21296
all 21297
all 21298
all 21299
all 21300
all 21301
spec 2931 2281 4030
spec 21302 2030 21303
spec 21169 1204 21304
spec 21035 1533 21305
spec 20868 283 21306
spec 20662 293 21307
spec 20449 295 21308
spec 20254 896 21309
spec 20065 889 21310
spec 19909 132 21311
spec 19730 117 21312
spec 19573 260 21313
mp 5635 21314 4030
mp 5638 21315 4030
= 1204 1533
imp 21317 89
= 5416 2032
imp 21319 89
all 21320
imp 21321 89
= 1533 1
imp 21323 89
= 5281 5
imp 21325 89
all 21326
imp 21327 89
imp 21324 21328
imp 19132 21329
spec 215 1204 4030
spec 21330 1533 21331
imp 16461 89
= 5508 5
imp 21334 89
all 21335
imp 21336 89
imp 21337 89
= 8 2030
imp 21339 89
all 21340
imp 21341 89
imp 21338 21342
spec 2935 1533 4030
spec 21343 1204 21344
mp 21333 21345 4030
mp 21322 21332 21346
= 1533 1204
refl 1204
law 21349
subst 20036 1204 1533 4030 21350
mp 21348 4030 21351
intro 21352
mp 21318 21347 21353
mp 19436 21316 21354
= 19441 1
+ 1533 283
+ 2032 260
= 1 21358
+ 1 2032
= 5644 21360
spec 15 1533 4030
spec 21361 283 21362
refl 21357
law 21364
subst 21359 21357 19431 21363 21365
subst 21356 21357 4599 4030 21366
mp 19432 21355 21367
mp 19430 21368 4030
mp 19382 21369 4030
mp 19362 21370 4030
mp 19338 21371 4030
refl 10628
law 21373
subst 19316 10628 293 21372 21374
= 267 1206
imp 6154 21376
= 1465 889
imp 21378 89
all 21379
imp 21380 89
+ 7545 295
= 21382 1204
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
imp 21381 21387
imp 21388 89
imp 19322 21389
imp 21390 89
imp 21377 21391
imp 21392 89
= 16477 5822
imp 21394 89
all 21395
imp 21396 89
+ 5827 2281
= 132 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21397 21403
imp 21404 89
= 5508 5837
imp 21406 89
all 21407
imp 21408 89
+ 5842 2030
= 17 21410
imp 21411 89
all 21412
imp 21413 89
imp 21414 89
imp 21409 21415
imp 21416 89
imp 21417 89
imp 21405 21418
imp 21419 89
imp 21420 89
imp 5819 21421
imp 21422 89
imp 21423 89
imp 253 21424
imp 21425 89
imp 21426 89
imp 237 21427
imp 21428 89
imp 21429 89
all 21430
imp 21431 89
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
all 21436
imp 21437 89
imp 21438 89
all 21439
imp 21440 89
+ 17 2032
= 21442 4599
= 5024 2030
imp 21444 89
all 21445
imp 21446 89
= 5281 2281
imp 21448 89
all 21449
imp 21450 89
+ 117 2030
= 21452 3777
= 16618 6068
imp 21454 89
all 21455
imp 21456 89
+ 6073 2686
= 132 21458
imp 21459 89
all 21460
imp 21461 89
imp 21462 89
imp 21457 21463
imp 21464 89
= 16477 6083
imp 21466 89
all 21467
imp 21468 89
+ 6088 2281
= 17 21470
imp 21471 89
all 21472
imp 21473 89
imp 21474 89
imp 21469 21475
imp 21476 89
imp 21477 89
imp 21465 21478
imp 21479 89
imp 21480 89
imp 6065 21481
imp 21482 89
imp 21483 89
imp 253 21484
imp 21485 89
imp 21486 89
imp 237 21487
imp 21488 89
imp 21489 89
all 21490
imp 21491 89
imp 21492 89
all 21493
imp 21494 89
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
all 21499
imp 21500 89
imp 4844 5966
all 21502
all 21503
all 21504
imp 21505 4882
imp 21506 89
imp 21507 89
imp 253 21508
imp 21509 89
imp 21510 89
imp 237 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
imp 3437 19881
= 19552 1533
imp 21527 89
all 21528
imp 21529 89
imp 21530 89
imp 19551 21531
imp 21532 89
imp 15938 21533
imp 21534 89
imp 21526 21535
imp 21536 89
= 42 889
imp 21537 21538
imp 21525 21539
imp 21501 21540
imp 19490 21541
imp 21453 21542
imp 21451 21543
imp 5894 21544
imp 5891 21545
= 5508 2686
imp 21547 89
all 21548
imp 21549 89
+ 132 2281
= 21551 5411
= 17070 6290
imp 21553 89
all 21554
imp 21555 89
+ 6295 3164
= 132 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 21556 21562
imp 21563 89
= 16618 6305
imp 21565 89
all 21566
imp 21567 89
+ 6310 2686
= 17 21569
imp 21570 89
all 21571
imp 21572 89
imp 21573 89
imp 21568 21574
imp 21575 89
imp 21576 89
imp 21564 21577
imp 21578 89
imp 21579 89
imp 6287 21580
imp 21581 89
imp 21582 89
imp 253 21583
imp 21584 89
imp 21585 89
imp 237 21586
imp 21587 89
imp 21588 89
all 21589
imp 21590 89
imp 21591 89
all 21592
imp 21593 89
imp 21594 89
all 21595
imp 21596 89
imp 21597 89
all 21598
imp 21599 89
imp 1203 6203
all 21601
all 21602
all 21603
= 939 1265
imp 21605 89
all 21606
imp 21607 89
+ 1270 260
= 17 21609
imp 21610 89
all 21611
imp 21612 89
imp 21613 89
imp 21608 21614
imp 21615 89
imp 21616 89
imp 1477 21617
imp 21618 89
imp 21619 89
imp 21604 21620
imp 21621 89
imp 21622 89
imp 253 21623
imp 21624 89
imp 21625 89
imp 237 21626
imp 21627 89
imp 21628 89
all 21629
imp 21630 89
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
all 21635
imp 21636 89
imp 21637 89
all 21638
imp 21639 89
imp 4909 20036
= 19709 2032
imp 21642 89
all 21643
imp 21644 89
imp 21645 89
imp 19708 21646
imp 21647 89
imp 9071 21648
imp 21649 89
imp 21641 21650
imp 21651 89
= 7632 896
imp 21652 21653
imp 21640 21654
imp 21600 21655
imp 19627 21656
imp 21552 21657
imp 21550 21658
imp 6141 21659
imp 6138 21660
all 21661
= 16477 3164
imp 21663 89
all 21664
imp 21665 89
+ 283 2686
= 21667 5639
= 20255 6508
imp 21669 89
all 21670
imp 21671 89
+ 6513 4042
= 132 21673
imp 21674 89
all 21675
imp 21676 89
imp 21677 89
imp 21672 21678
imp 21679 89
= 17070 6523
imp 21681 89
all 21682
imp 21683 89
+ 6528 3164
= 17 21685
imp 21686 89
all 21687
imp 21688 89
imp 21689 89
imp 21684 21690
imp 21691 89
imp 21692 89
imp 21680 21693
imp 21694 89
imp 21695 89
imp 6505 21696
imp 21697 89
imp 21698 89
imp 253 21699
imp 21700 89
imp 21701 89
imp 237 21702
imp 21703 89
imp 21704 89
all 21705
imp 21706 89
imp 21707 89
all 21708
imp 21709 89
imp 21710 89
all 21711
imp 21712 89
imp 21713 89
all 21714
imp 21715 89
imp 1599 6421
all 21717
all 21718
all 21719
= 1478 1605
imp 21721 89
all 21722
imp 21723 89
+ 1610 267
= 132 21725
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
imp 21724 21730
imp 21731 89
= 939 1620
imp 21733 89
all 21734
imp 21735 89
+ 1625 260
= 17 21737
imp 21738 89
all 21739
imp 21740 89
imp 21741 89
imp 21736 21742
imp 21743 89
imp 21744 89
imp 21732 21745
imp 21746 89
imp 21747 89
imp 21720 21748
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
= 1 2032
imp 4968 21769
= 19887 2030
imp 21771 89
all 21772
imp 21773 89
imp 21774 89
imp 19886 21775
imp 21776 89
imp 9075 21777
imp 21778 89
imp 21770 21779
imp 21780 89
imp 21781 19899
imp 21768 21782
imp 21716 21783
imp 19784 21784
imp 21668 21785
imp 21666 21786
imp 6364 21787
imp 6361 21788
all 21789
all 21790
= 16618 4042
imp 21792 89
all 21793
imp 21794 89
+ 260 3164
= 21796 5896
= 20456 6694
imp 21798 89
all 21799
imp 21800 89
+ 6699 4110
= 132 21802
imp 21803 89
all 21804
imp 21805 89
imp 21806 89
imp 21801 21807
imp 21808 89
imp 21809 20152
imp 21810 89
imp 21811 89
imp 6691 21812
imp 21813 89
imp 21814 89
imp 253 21815
imp 21816 89
imp 21817 89
imp 237 21818
imp 21819 89
imp 21820 89
all 21821
imp 21822 89
imp 21823 89
all 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
= 1478 2327
imp 21833 89
all 21834
imp 21835 89
+ 2332 267
= 132 21837
imp 21838 89
all 21839
imp 21840 89
imp 21841 89
imp 21836 21842
imp 21843 89
= 939 2343
imp 21845 89
all 21846
imp 21847 89
+ 2348 260
= 17 21849
imp 21850 89
all 21851
imp 21852 89
imp 21853 89
imp 21848 21854
imp 21855 89
imp 21856 89
imp 21844 21857
imp 21858 89
imp 21859 89
imp 6663 21860
imp 21861 89
imp 21862 89
imp 253 21863
imp 21864 89
imp 21865 89
imp 237 21866
imp 21867 89
imp 21868 89
all 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
= 1 2030
imp 5178 21881
= 20042 2281
imp 21883 89
all 21884
imp 21885 89
imp 21886 89
imp 20041 21887
imp 21888 89
imp 16072 21889
imp 21890 89
imp 21882 21891
imp 21892 89
imp 21893 20054
imp 21880 21894
imp 21832 21895
imp 19967 21896
imp 21797 21897
imp 21795 21898
imp 6583 21899
imp 6580 21900
all 21901
all 21902
all 21903
= 17070 4110
imp 21905 89
all 21906
imp 21907 89
+ 267 4042
= 21909 6142
imp 8646 20345
imp 21911 89
imp 21912 89
imp 253 21913
imp 21914 89
imp 21915 89
imp 237 21916
imp 21917 89
imp 21918 89
all 21919
imp 21920 89
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 6814 2868
imp 21931 89
imp 21932 89
imp 253 21933
imp 21934 89
imp 21935 89
imp 237 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 21947 89
all 21948
imp 21949 89
imp 21950 20243
imp 21930 21951
imp 20123 21952
imp 21910 21953
imp 21908 21954
imp 6769 21955
imp 6766 21956
all 21957
all 21958
all 21959
all 21960
= 20255 4179
imp 21962 89
all 21963
imp 21964 89
+ 295 4110
= 21966 6365
imp 20538 8777
all 21968
all 21969
all 21970
imp 21971 20577
imp 21972 89
imp 21973 89
imp 253 21974
imp 21975 89
imp 21976 89
imp 237 21977
imp 21978 89
imp 21979 89
all 21980
imp 21981 89
imp 21982 89
all 21983
imp 21984 89
imp 21985 89
all 21986
imp 21987 89
imp 21988 89
all 21989
imp 21990 89
imp 8805 19860
imp 21992 89
imp 21993 89
imp 253 21994
imp 21995 89
imp 21996 89
imp 237 21997
imp 21998 89
imp 21999 89
all 22000
imp 22001 89
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
all 22006
imp 22007 89
imp 22008 89
all 22009
imp 22010 89
imp 22011 20437
imp 21991 22012
imp 20313 22013
imp 21967 22014
imp 21965 22015
imp 8757 22016
imp 6903 22017
all 22018
all 22019
all 22020
all 22021
all 22022
= 20456 5186
imp 22024 89
all 22025
imp 22026 89
+ 293 4179
= 22028 6584
imp 20771 20482
all 22030
all 22031
all 22032
imp 22033 20810
imp 22034 89
imp 22035 89
imp 253 22036
imp 22037 89
imp 22038 89
imp 237 22039
imp 22040 89
imp 22041 89
all 22042
imp 22043 89
imp 22044 89
all 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 2685 20482
all 22054
all 22055
all 22056
imp 22057 10885
imp 22058 89
imp 22059 89
imp 253 22060
imp 22061 89
imp 22062 89
imp 237 22063
imp 22064 89
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
imp 22077 2913
imp 22053 22078
imp 20534 22079
imp 22029 22080
imp 22027 22081
imp 20455 22082
imp 20453 22083
all 22084
all 22085
all 22086
all 22087
all 22088
all 22089
= 20670 5441
imp 22091 89
all 22092
imp 22093 89
+ 267 5186
= 22095 11213
= 255 6908
imp 22097 89
all 22098
imp 22099 89
imp 22100 20715
all 22101
all 22102
all 22103
s 6383
* 22105 117
s 22106
= 2341 22107
imp 22108 89
all 22109
imp 22110 89
* 1 22107
+ 22112 293
= 132 22113
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
imp 22111 22118
imp 22119 89
* 22105 5
s 22121
= 1465 22122
imp 22123 89
all 22124
imp 22125 89
* 1 22122
+ 22127 295
= 17 22128
imp 22129 89
all 22130
imp 22131 89
imp 22132 89
imp 22126 22133
imp 22134 89
imp 22135 89
imp 22120 22136
imp 22137 89
imp 22138 89
imp 22104 22139
imp 22140 89
imp 22141 89
imp 253 22142
imp 22143 89
imp 22144 89
imp 237 22145
imp 22146 89
imp 22147 89
all 22148
imp 22149 89
imp 22150 89
all 22151
imp 22152 89
imp 22153 89
all 22154
imp 22155 89
imp 22156 89
all 22157
imp 22158 89
imp 22159 20855
imp 20767 22160
imp 22096 22161
imp 22094 22162
imp 20669 22163
imp 20666 22164
all 22165
all 22166
all 22167
all 22168
all 22169
all 22170
all 22171
spec 21035 2032 21305
spec 22172 17 22173
spec 22090 293 22174
spec 22023 295 22175
spec 21961 1206 22176
spec 21904 894 22177
spec 21791 5 22178
spec 21662 1 22179
spec 21546 267 22180
mp 5635 22181 4030
mp 5638 22182 4030
= 5416 2030
imp 22184 89
all 22185
imp 22186 89
spec 21330 2032 21331
= 5508 1533
imp 22189 89
all 22190
imp 22191 89
imp 22192 89
= 16477 5
imp 22194 89
all 22195
imp 22196 89
imp 22197 89
= 8 2281
imp 22199 89
all 22200
imp 22201 89
imp 22198 22202
spec 2935 2032 4030
spec 22203 1204 22204
mp 22193 22205 4030
mp 22187 22188 22206
= 2032 1204
subst 20036 1204 2032 4030 21350
mp 22208 4030 22209
intro 22210
mp 16467 22207 22211
mp 21447 22183 22212
= 21452 1
+ 2032 17
+ 2030 117
= 1 22216
+ 1 2030
= 5901 22218
spec 15 2032 4030
spec 22219 17 22220
refl 22215
law 22222
subst 22217 22215 21442 22221 22223
subst 22214 22215 4599 4030 22224
mp 21443 22213 22225
mp 19430 22226 4030
mp 21441 22227 4030
mp 19187 22228 4030
mp 21393 22229 4030
subst 19315 293 10628 21375 22230
+ 293 117
= 7 22232
imp 22233 89
all 22234
imp 22235 89
+ 267 132
= 1 19280
+ 1 295
= 3544 22239
spec 15 267 4030
spec 22240 132 22241
refl 22237
law 22243
subst 22238 22237 7994 22242 22244
s 8228
+ 22246 1
= 22247 5
imp 22248 89
all 22249
imp 22250 89
+ 5 267
= 1 10547
spec 22240 5 22241
refl 19314
law 22255
subst 22253 19314 22252 22254 22256
= 3544 295
imp 22258 89
all 22259
imp 22260 89
= 956 17
imp 22262 89
all 22263
imp 22264 89
= 939 117
imp 22266 89
all 22267
imp 22268 89
= 22247 140
imp 22270 89
all 22271
imp 22272 89
imp 10299 22273
imp 22269 22274
= 1478 132
imp 22276 89
all 22277
imp 22278 89
s 10566
+ 22280 1
= 22281 4267
imp 22282 89
all 22283
imp 22284 89
imp 113 22285
imp 22279 22286
all 22287
= 1465 117
imp 22289 89
all 22290
imp 22291 89
s 10547
+ 22293 1
= 22294 140
imp 22295 89
all 22296
imp 22297 89
imp 113 22298
imp 22292 22299
all 22300
all 22301
spec 1695 132 4030
spec 22302 5 22303
spec 22288 267 22304
spec 22275 267 22305
= 708 5
imp 22307 89
all 22308
imp 22309 89
imp 22310 89
imp 22265 22311
= 956 4865
imp 22313 89
all 22314
imp 22315 89
+ 4870 283
= 17 22317
imp 22318 89
all 22319
imp 22320 89
imp 22321 89
imp 22316 22322
imp 22323 89
imp 22324 89
imp 4863 22325
imp 22326 89
imp 22327 89
imp 21505 22328
imp 22329 89
imp 22330 89
imp 253 22331
imp 22332 89
imp 22333 89
imp 237 22334
imp 22335 89
imp 22336 89
all 22337
imp 22338 89
imp 22339 89
all 22340
imp 22341 89
imp 22342 89
all 22343
imp 22344 89
imp 22345 89
all 22346
imp 22347 89
imp 22269 18138
imp 22349 89
imp 22348 22350
imp 19546 22351
imp 22279 22352
= 1465 283
imp 22354 89
all 22355
imp 22356 89
imp 19679 5739
imp 22358 89
imp 22359 89
imp 253 22360
imp 22361 89
imp 22362 89
imp 237 22363
imp 22364 89
imp 22365 89
all 22366
imp 22367 89
imp 22368 89
all 22369
imp 22370 89
imp 22371 89
all 22372
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 21604 1282
imp 22378 89
imp 22379 89
imp 253 22380
imp 22381 89
imp 22382 89
imp 237 22383
imp 22384 89
imp 22385 89
all 22386
imp 22387 89
imp 22388 89
all 22389
imp 22390 89
imp 22391 89
all 22392
imp 22393 89
imp 22394 89
all 22395
imp 22396 89
= 1478 17
imp 22398 89
all 22399
imp 22400 89
imp 22401 18152
imp 22402 89
imp 22397 22403
imp 22377 22404
imp 22357 22405
all 22406
= 2341 260
imp 22408 89
all 22409
imp 22410 89
imp 5982 3343
imp 22412 89
imp 22413 89
imp 17031 22414
imp 22415 89
imp 22416 89
imp 253 22417
imp 22418 89
imp 22419 89
imp 237 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
imp 22427 89
imp 22428 89
all 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 21720 1637
imp 22435 89
imp 22436 89
imp 253 22437
imp 22438 89
imp 22439 89
imp 237 22440
imp 22441 89
imp 22442 89
all 22443
imp 22444 89
imp 22445 89
all 22446
imp 22447 89
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
all 22452
imp 22453 89
imp 18165 1666
imp 22455 89
imp 22454 22456
imp 22434 22457
imp 22411 22458
all 22459
all 22460
= 2324 267
imp 22462 89
all 22463
imp 22464 89
imp 17140 8305
imp 22466 89
imp 22467 89
imp 253 22468
imp 22469 89
imp 22470 89
imp 237 22471
imp 22472 89
imp 22473 89
all 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 22482 89
all 22483
imp 22484 89
imp 12844 1668
imp 22485 22486
imp 22465 22487
all 22488
all 22489
all 22490
= 956 295
imp 22492 89
all 22493
imp 22494 89
imp 1203 6810
all 22496
all 22497
all 22498
imp 22499 1494
imp 22500 89
imp 22501 89
imp 253 22502
imp 22503 89
imp 22504 89
imp 237 22505
imp 22506 89
imp 22507 89
all 22508
imp 22509 89
imp 22510 89
all 22511
imp 22512 89
imp 22513 89
all 22514
imp 22515 89
imp 22516 89
all 22517
imp 22518 89
imp 8741 1668
imp 22519 22520
imp 22495 22521
all 22522
all 22523
all 22524
all 22525
imp 1203 8777
all 22527
all 22528
all 22529
imp 22530 1494
imp 22531 89
imp 22532 89
imp 253 22533
imp 22534 89
imp 22535 89
imp 237 22536
imp 22537 89
imp 22538 89
all 22539
imp 22540 89
imp 22541 89
all 22542
imp 22543 89
imp 22544 89
all 22545
imp 22546 89
imp 22547 89
all 22548
imp 22549 89
imp 1599 8777
all 22551
all 22552
all 22553
imp 22554 1637
imp 22555 89
imp 22556 89
imp 253 22557
imp 22558 89
imp 22559 89
imp 237 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
imp 22574 1668
imp 22550 22575
imp 1532 22576
all 22577
all 22578
all 22579
all 22580
all 22581
+ 8868 1535
s 22583
+ 22584 1
= 22585 302
imp 22586 89
all 22587
imp 22588 89
+ 307 22583
= 267 22590
imp 22591 89
all 22592
imp 22593 89
imp 22594 89
imp 22589 22595
imp 22596 89
imp 22597 8900
imp 22598 89
imp 292 22599
imp 276 22600
imp 1203 22601
all 22602
all 22603
all 22604
imp 22605 1494
imp 22606 89
imp 22607 89
imp 253 22608
imp 22609 89
imp 22610 89
imp 237 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
imp 22616 89
all 22617
imp 22618 89
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
all 22623
imp 22624 89
imp 1599 22601
all 22626
all 22627
all 22628
imp 22629 1637
imp 22630 89
imp 22631 89
imp 253 22632
imp 22633 89
imp 22634 89
imp 237 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
all 22641
imp 22642 89
imp 22643 89
all 22644
imp 22645 89
imp 22646 89
all 22647
imp 22648 89
imp 22649 1668
imp 22625 22650
imp 1532 22651
all 22652
all 22653
all 22654
all 22655
all 22656
all 22657
imp 5891 22658
spec 1679 2281 4030
spec 22659 2030 22660
mp 5635 22661 4030
spec 22582 17 22662
spec 22526 283 22663
spec 22491 132 22664
spec 22461 117 22665
spec 22407 5 22666
spec 22353 1 22667
s 12695
+ 22669 1
= 22670 21452
imp 22671 89
all 22672
imp 22673 89
s 19314
+ 22675 1
= 22676 4267
imp 22677 89
all 22678
imp 22679 89
imp 22680 22279
s 19290
+ 22682 1
= 22683 18
imp 22684 89
all 22685
imp 22686 89
imp 22687 18165
all 22688
spec 1150 283 4030
spec 22689 17 22690
spec 22681 2032 22691
+ 267 2281
s 22693
+ 22694 1
= 22695 5
imp 22696 89
all 22697
imp 22698 89
= 21358 1
= 3777 1
subst 22217 22215 4599 4030 22223
subst 22701 22215 21442 22221 22702
subst 22700 4599 21442 22703 4030
subst 21356 21357 21442 22704 21366
= 7 19578
imp 22706 89
all 22707
imp 22708 89
+ 2032 283
+ 283 2032
spec 22219 283 22220
+ 2281 267
s 22713
+ 22714 1
= 22715 5
imp 22716 89
all 22717
imp 22718 89
= 2951 260
imp 22720 89
all 22721
imp 22722 89
= 3549 5
imp 22724 89
all 22725
imp 22726 89
+ 2030 5
= 22715 22728
imp 22729 89
all 22730
imp 22731 89
imp 22727 22732
imp 16772 22733
+ 2686 17
s 22735
+ 22736 1
+ 2281 5
= 22737 22738
imp 22739 89
all 22740
imp 22741 89
imp 113 22742
imp 16939 22743
all 22744
= 17070 117
imp 22746 89
all 22747
imp 22748 89
+ 3164 17
s 22750
+ 22751 1
= 22752 140
imp 22753 89
all 22754
imp 22755 89
imp 113 22756
imp 22749 22757
all 22758
all 22759
spec 1695 2032 4030
spec 22760 1533 22761
spec 22745 283 22762
spec 22734 283 22763
mp 16602 22764 4030
spec 97 283 4030
mp 22723 22765 22766
subst 22719 21357 19431 21363 22767
subst 22709 22710 22711 22712 22768
subst 22699 19431 21442 22705 22769
mp 22674 22692 22770
mp 22269 22668 22771
mp 19362 22772 4030
mp 19187 22773 4030
mp 22265 4030 4030
intro 22775
intro 22776
mp 22312 22774 22777
intro 22778
dne 22779
mp 22265 22306 22780
spec 97 267 4030
mp 22261 22781 22782
subst 22251 22252 19314 22257 22783
subst 22236 7994 22237 22245 22784
subst 19313 19314 10628 22231 22785
mp 19286 19306 22786
mp 18410 4030 22787
intro 22788
gen 22789
mp 19189 4030 22790
intro 22791
dne 22792
mp 19279 4030 22793
intro 22794
gen 22795
mp 19192 19275 22796
intro 22797
dne 22798
mp 19163 4030 22799
intro 22800
gen 22801
mp 19114 19159 22802
intro 22803
dne 22804
mp 19104 4030 22805
intro 22806
= 132 889
imp 2889 22808
= 956 267
imp 22810 89
all 22811
imp 22812 89
+ 2634 283
= 22814 896
imp 22815 89
all 22816
imp 22817 89
imp 22818 89
imp 22813 22819
imp 22820 89
imp 2895 22821
imp 22822 89
imp 22809 22823
imp 22824 89
= 1 896
imp 3564 22826
= 17540 894
imp 22828 89
all 22829
imp 22830 89
imp 22831 89
imp 17539 22832
imp 22833 89
imp 3981 22834
imp 22835 89
imp 22827 22836
imp 22837 89
imp 22838 196
= 17500 13171
imp 22840 89
all 22841
imp 22842 89
imp 22843 89
all 22844
imp 22845 89
+ 1206 69
= 22847 2660
imp 22848 89
all 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
imp 1118 4712
= 1121 1206
imp 22856 89
all 22857
imp 22858 89
imp 22859 89
imp 530 22860
imp 22861 89
imp 378 22862
imp 22863 89
imp 22855 22864
imp 22865 89
imp 22866 196
all 22867
imp 382 22868
imp 22854 22869
+ 1204 69
= 22871 1955
imp 22872 89
all 22873
imp 22874 89
imp 22875 89
all 22876
imp 22877 89
imp 1118 19703
= 1121 1204
imp 22880 89
all 22881
imp 22882 89
imp 22883 89
imp 530 22884
imp 22885 89
imp 378 22886
imp 22887 89
imp 22879 22888
imp 22889 89
imp 22890 1119
all 22891
imp 191 22892
imp 22878 22893
all 22894
spec 1980 889 4030
spec 22895 0 22896
spec 22870 260 22897
= 7595 10620
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
= 293 283
imp 22906 89
imp 6561 22907
imp 7677 12370
imp 22909 89
imp 22910 89
imp 253 22911
imp 22912 89
imp 22913 89
imp 237 22914
imp 22915 89
imp 22916 89
all 22917
imp 22918 89
imp 22919 89
all 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 22925 89
all 22926
imp 22927 89
= 5024 4787
imp 22929 89
all 22930
imp 22931 89
+ 4792 1533
= 132 22933
imp 22934 89
all 22935
imp 22936 89
imp 22937 89
imp 22932 22938
imp 22939 89
= 4784 4803
imp 22941 89
all 22942
imp 22943 89
+ 4808 1204
= 17 22945
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
imp 22944 22950
imp 22951 89
imp 22952 89
imp 22940 22953
imp 22954 89
imp 22955 89
imp 7677 22956
imp 22957 89
imp 22958 89
imp 253 22959
imp 22960 89
imp 22961 89
imp 237 22962
imp 22963 89
imp 22964 89
all 22965
imp 22966 89
imp 22967 89
all 22968
imp 22969 89
imp 22970 89
all 22971
imp 22972 89
imp 22973 89
all 22974
imp 22975 89
= 5281 4723
imp 22977 89
all 22978
imp 22979 89
+ 4728 2032
= 132 22981
imp 22982 89
all 22983
imp 22984 89
imp 22985 89
imp 22980 22986
imp 22987 89
= 5024 4738
imp 22989 89
all 22990
imp 22991 89
+ 4743 1533
= 17 22993
imp 22994 89
all 22995
imp 22996 89
imp 22997 89
imp 22992 22998
imp 22999 89
imp 23000 89
imp 22988 23001
imp 23002 89
imp 23003 89
imp 7796 23004
imp 23005 89
imp 23006 89
imp 253 23007
imp 23008 89
imp 23009 89
imp 237 23010
imp 23011 89
imp 23012 89
all 23013
imp 23014 89
imp 23015 89
all 23016
imp 23017 89
imp 23018 89
all 23019
imp 23020 89
imp 23021 89
all 23022
imp 23023 89
imp 12438 7821
imp 23025 89
imp 23026 89
imp 7796 23027
imp 23028 89
imp 23029 89
imp 253 23030
imp 23031 89
imp 23032 89
imp 237 23033
imp 23034 89
imp 23035 89
all 23036
imp 23037 89
imp 23038 89
all 23039
imp 23040 89
imp 23041 89
all 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
= 896 267
imp 23048 17422
imp 23049 89
imp 23047 23050
imp 23024 23051
= 5508 5083
imp 23053 89
all 23054
imp 23055 89
+ 5088 2030
= 132 23057
imp 23058 89
all 23059
imp 23060 89
imp 23061 89
imp 23056 23062
imp 23063 89
= 5281 5098
imp 23065 89
all 23066
imp 23067 89
+ 5103 2032
= 17 23069
imp 23070 89
all 23071
imp 23072 89
imp 23073 89
imp 23068 23074
imp 23075 89
imp 23076 89
imp 23064 23077
imp 23078 89
imp 23079 89
imp 7939 23080
imp 23081 89
imp 23082 89
imp 253 23083
imp 23084 89
imp 23085 89
imp 237 23086
imp 23087 89
imp 23088 89
all 23089
imp 23090 89
imp 23091 89
all 23092
imp 23093 89
imp 23094 89
all 23095
imp 23096 89
imp 23097 89
all 23098
imp 23099 89
= 894 5
= 896 1
imp 23102 89
imp 23101 23103
imp 23104 89
imp 7974 23105
imp 23100 23106
all 23107
= 16477 5340
imp 23109 89
all 23110
imp 23111 89
+ 5345 2281
= 132 23113
imp 23114 89
all 23115
imp 23116 89
imp 23117 89
imp 23112 23118
imp 23119 89
imp 23120 5533
imp 23121 89
imp 23122 89
imp 8067 23123
imp 23124 89
imp 23125 89
imp 253 23126
imp 23127 89
imp 23128 89
imp 237 23129
imp 23130 89
imp 23131 89
all 23132
imp 23133 89
imp 23134 89
all 23135
imp 23136 89
imp 23137 89
all 23138
imp 23139 89
imp 23140 89
all 23141
imp 23142 89
= 1206 5
imp 23144 1517
imp 23145 89
imp 8087 23146
imp 23143 23147
all 23148
all 23149
imp 8183 5791
imp 23151 89
imp 23152 89
imp 253 23153
imp 23154 89
imp 23155 89
imp 237 23156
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
imp 23167 89
all 23168
imp 23169 89
imp 8203 1519
imp 23170 23171
all 23172
all 23173
all 23174
imp 21604 1494
imp 23176 89
imp 23177 89
imp 253 23178
imp 23179 89
imp 23180 89
imp 237 23181
imp 23182 89
imp 23183 89
all 23184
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
imp 22397 1519
imp 23195 23196
all 23197
all 23198
all 23199
all 23200
+ 6384 1207
s 23202
+ 23203 1
= 23204 302
imp 23205 89
all 23206
imp 23207 89
+ 307 23202
= 267 23209
imp 23210 89
all 23211
imp 23212 89
imp 23213 89
imp 23208 23214
imp 23215 89
imp 23216 6417
imp 23217 89
imp 292 23218
imp 276 23219
imp 1203 23220
all 23221
all 23222
all 23223
imp 23224 1494
imp 23225 89
imp 23226 89
imp 253 23227
imp 23228 89
imp 23229 89
imp 237 23230
imp 23231 89
imp 23232 89
all 23233
imp 23234 89
imp 23235 89
all 23236
imp 23237 89
imp 23238 89
all 23239
imp 23240 89
imp 23241 89
all 23242
imp 23243 89
imp 23224 1282
imp 23245 89
imp 23246 89
imp 253 23247
imp 23248 89
imp 23249 89
imp 237 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
imp 23255 89
all 23256
imp 23257 89
imp 23258 89
all 23259
imp 23260 89
imp 23261 89
all 23262
imp 23263 89
imp 23264 1519
imp 23244 23265
all 23266
all 23267
all 23268
all 23269
all 23270
spec 1527 1533 4030
spec 23271 1204 23272
spec 23201 896 23273
spec 23175 889 23274
spec 23150 293 23275
spec 23108 260 23276
spec 23052 283 23277
imp 12029 5224
all 23279
all 23280
all 23281
= 5281 12035
imp 23283 89
all 23284
imp 23285 89
+ 12040 2032
= 132 23287
imp 23288 89
all 23289
imp 23290 89
imp 23291 89
imp 23286 23292
imp 23293 89
= 5024 12050
imp 23295 89
all 23296
imp 23297 89
+ 12055 1533
= 17 23299
imp 23300 89
all 23301
imp 23302 89
imp 23303 89
imp 23298 23304
imp 23305 89
imp 23306 89
imp 23294 23307
imp 23308 89
imp 23309 89
imp 23282 23310
imp 23311 89
imp 23312 89
imp 253 23313
imp 23314 89
imp 23315 89
imp 237 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
imp 23324 89
all 23325
imp 23326 89
imp 23327 89
all 23328
imp 23329 89
subst 23330 1206 896 4030 4030
mp 22976 23278 23331
mp 22928 23332 4030
mp 6561 4030 4030
intro 23334
intro 23335
mp 22908 23333 23336
intro 23337
dne 23338
refl 889
law 23340
subst 22826 889 260 23339 23341
spec 2667 260 4030
subst 22905 260 889 23342 23343
mp 22846 22898 23344
imp 23047 3981
imp 7974 378
all 23347
imp 19187 378
all 23349
all 23350
+ 5929 897
s 23352
+ 23353 1
= 23354 302
imp 23355 89
all 23356
imp 23357 89
+ 307 23352
= 267 23359
imp 23360 89
all 23361
imp 23362 89
imp 23363 89
imp 23358 23364
imp 23365 89
imp 23366 5962
imp 23367 89
imp 292 23368
imp 276 23369
imp 893 23370
all 23371
all 23372
all 23373
imp 23374 975
imp 23375 89
imp 23376 89
imp 253 23377
imp 23378 89
imp 23379 89
imp 237 23380
imp 23381 89
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
all 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 23391 89
all 23392
imp 23393 89
imp 23394 378
all 23395
all 23396
all 23397
imp 5149 23398
spec 1435 1533 4030
spec 23399 1204 23400
mp 4940 23401 4030
spec 23351 896 23402
spec 23348 260 23403
spec 23346 283 23404
mp 22928 23405 4030
mp 2895 23345 23406
spec 22839 132 23407
mp 22825 23408 4030
refl 132
law 23410
subst 3386 132 0 23409 23411
= 0 117
imp 23413 89
= 2 132
imp 23415 89
all 23416
imp 23417 89
spec 17411 117 17412
spec 102 117 4030
mp 23418 23419 23420
= 174 17
imp 23422 89
all 23423
imp 23424 89
spec 186 5 4030
= 3549 17
imp 23427 89
all 23428
imp 23429 89
imp 18418 1665
imp 12029 23431
imp 113 22310
imp 1661 23433
all 23434
spec 130 6 4030
spec 23435 260 23436
spec 23432 5 23437
imp 16043 89
imp 16143 23439
= 708 1206
imp 23441 89
all 23442
imp 23443 89
imp 4844 5224
all 23445
all 23446
all 23447
imp 23448 4882
imp 23449 89
imp 23450 89
imp 253 23451
imp 23452 89
imp 23453 89
imp 237 23454
imp 23455 89
imp 23456 89
all 23457
imp 23458 89
imp 23459 89
all 23460
imp 23461 89
imp 23462 89
all 23463
imp 23464 89
imp 23465 89
all 23466
imp 23467 89
imp 12029 2933
imp 23469 89
imp 23047 23470
imp 23468 23471
imp 23444 23472
imp 7974 1668
imp 13866 23474
imp 18205 23475
all 23476
= 939 1533
imp 23478 89
all 23479
imp 23480 89
imp 5240 2980
imp 23482 89
imp 23483 89
imp 19342 23484
imp 23485 89
imp 23486 89
imp 253 23487
imp 23488 89
imp 23489 89
imp 237 23490
imp 23491 89
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
all 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 23501 89
all 23502
imp 23503 89
imp 22265 1666
imp 23505 89
imp 8087 23506
imp 23504 23507
imp 23481 23508
all 23509
all 23510
= 1478 2032
imp 23512 89
all 23513
imp 23514 89
imp 8203 1668
imp 10121 23516
imp 23515 23517
all 23518
all 23519
all 23520
= 956 2030
imp 23522 89
all 23523
imp 23524 89
imp 8349 1668
imp 23195 23526
imp 23525 23527
all 23528
all 23529
all 23530
all 23531
imp 1203 6421
all 23533
all 23534
all 23535
imp 23536 1494
imp 23537 89
imp 23538 89
imp 253 23539
imp 23540 89
imp 23541 89
imp 237 23542
imp 23543 89
imp 23544 89
all 23545
imp 23546 89
imp 23547 89
all 23548
imp 23549 89
imp 23550 89
all 23551
imp 23552 89
imp 23553 89
all 23554
imp 23555 89
imp 22454 1668
imp 23556 23557
imp 1532 23558
all 23559
all 23560
all 23561
all 23562
all 23563
+ 6598 1535
s 23565
+ 23566 1
= 23567 302
imp 23568 89
all 23569
imp 23570 89
+ 307 23565
= 267 23572
imp 23573 89
all 23574
imp 23575 89
imp 23576 89
imp 23571 23577
imp 23578 89
imp 23579 6631
imp 23580 89
imp 292 23581
imp 276 23582
imp 1203 23583
all 23584
all 23585
all 23586
imp 23587 1494
imp 23588 89
imp 23589 89
imp 253 23590
imp 23591 89
imp 23592 89
imp 237 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 23604 89
all 23605
imp 23606 89
imp 1599 23583
all 23608
all 23609
all 23610
imp 23611 1637
imp 23612 89
imp 23613 89
imp 253 23614
imp 23615 89
imp 23616 89
imp 237 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
imp 23622 89
all 23623
imp 23624 89
imp 23625 89
all 23626
imp 23627 89
imp 23628 89
all 23629
imp 23630 89
imp 23631 1668
imp 23607 23632
imp 1532 23633
all 23634
all 23635
all 23636
all 23637
all 23638
all 23639
imp 5149 23640
spec 1679 1533 4030
spec 23641 1204 23642
mp 4940 23643 4030
spec 23564 896 23644
spec 23532 17 23645
spec 23521 5 23646
spec 23511 1 23647
spec 23477 260 23648
spec 23473 283 23649
+ 17 894
= 23651 4292
= 4801 1204
imp 23653 89
all 23654
imp 23655 89
+ 1 1206
= 23657 2186
imp 23658 19886
imp 23656 23659
= 4784 17
imp 23661 89
all 23662
imp 23663 89
= 13 4269
imp 23665 20041
imp 23664 23666
all 23667
spec 1702 896 4030
spec 23668 894 23669
spec 23660 17 23670
imp 9804 89
imp 9085 89
= 4801 5
imp 23674 89
all 23675
imp 23676 89
imp 23673 23677
imp 7341 23678
spec 215 896 4030
spec 23679 894 23680
imp 16076 89
= 4784 5
imp 23683 89
all 23684
imp 23685 89
imp 23686 89
imp 23687 9051
spec 2935 894 4030
spec 23688 896 23689
mp 23682 23690 4030
mp 7329 23681 23691
subst 4712 896 894 4030 9106
mp 15600 4030 23693
intro 23694
mp 23672 23692 23695
mp 18195 23671 23696
+ 117 1206
= 23698 1
+ 894 17
+ 1206 117
= 1 23701
= 4948 23657
spec 15 894 4030
spec 23703 17 23704
refl 23700
law 23706
subst 23702 23700 23651 23705 23707
subst 23699 23700 4292 4030 23708
mp 23652 23697 23709
mp 1203 23650 23710
mp 19012 23711 4030
mp 22928 23712 4030
mp 16143 4030 4030
intro 23714
intro 23715
mp 23440 23713 23716
intro 23717
dne 23718
mp 16143 23438 23719
= 267 1
imp 23721 18418
spec 115 260 4030
spec 23722 5 23723
= 117 295
imp 2889 23725
= 708 267
imp 23727 89
all 23728
imp 23729 89
+ 2634 132
= 23731 293
imp 23732 89
all 23733
imp 23734 89
imp 23735 89
imp 23730 23736
imp 23737 89
imp 2895 23738
imp 23739 89
imp 23726 23740
imp 23741 89
imp 5023 10845
imp 23743 89
imp 23744 89
imp 253 23745
imp 23746 89
imp 23747 89
imp 237 23748
imp 23749 89
imp 23750 89
all 23751
imp 23752 89
imp 23753 89
all 23754
imp 23755 89
imp 23756 89
all 23757
imp 23758 89
imp 23759 89
all 23760
imp 23761 89
= 23698 2186
imp 7796 12454
imp 23764 89
imp 23765 89
imp 253 23766
imp 23767 89
imp 23768 89
imp 237 23769
imp 23770 89
imp 23771 89
all 23772
imp 23773 89
imp 23774 89
all 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 5280 11002
imp 23784 89
imp 23785 89
imp 253 23786
imp 23787 89
imp 23788 89
imp 237 23789
imp 23790 89
imp 23791 89
all 23792
imp 23793 89
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 3564 16274
= 17540 889
imp 23805 89
all 23806
imp 23807 89
imp 23808 89
imp 17539 23809
imp 23810 89
imp 3981 23811
imp 23812 89
imp 23804 23813
imp 23814 89
= 42 267
imp 23815 23816
imp 23468 23817
imp 23803 23818
imp 23783 23819
imp 23763 23820
imp 23656 23821
imp 5152 23822
imp 5149 23823
= 4784 1533
imp 23825 89
all 23826
imp 23827 89
+ 132 1204
= 23829 4269
= 3207 5098
imp 23831 89
all 23832
imp 23833 89
+ 5103 894
= 17 23835
imp 23836 89
all 23837
imp 23838 89
imp 23839 89
imp 23834 23840
imp 23841 89
imp 23842 89
imp 12523 23843
imp 23844 89
imp 23845 89
imp 7939 23846
imp 23847 89
imp 23848 89
imp 253 23849
imp 23850 89
imp 23851 89
imp 237 23852
imp 23853 89
imp 23854 89
all 23855
imp 23856 89
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
all 23861
imp 23862 89
imp 23863 89
all 23864
imp 23865 89
imp 5507 11153
imp 23867 89
imp 23868 89
imp 253 23869
imp 23870 89
imp 23871 89
imp 237 23872
imp 23873 89
imp 23874 89
all 23875
imp 23876 89
imp 23877 89
all 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 13846 21620
imp 23887 89
imp 23888 89
imp 253 23889
imp 23890 89
imp 23891 89
imp 237 23892
imp 23893 89
imp 23894 89
all 23895
imp 23896 89
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
imp 23903 89
all 23904
imp 23905 89
imp 5916 16425
= 7 293
imp 23908 89
all 23909
imp 23910 89
+ 2507 5
= 23912 896
imp 23913 89
all 23914
imp 23915 89
imp 23916 89
imp 23911 23917
imp 23918 89
imp 3427 23919
imp 23920 89
imp 23907 23921
imp 23922 89
= 7632 295
imp 23923 23924
imp 23906 23925
imp 23886 23926
imp 23866 23927
imp 23830 23928
imp 23828 23929
imp 5410 23930
imp 5407 23931
all 23932
imp 19342 21748
imp 23934 89
imp 23935 89
imp 253 23936
imp 23937 89
imp 23938 89
imp 237 23939
imp 23940 89
imp 23941 89
all 23942
imp 23943 89
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
all 23951
imp 23952 89
imp 6154 22826
= 7 889
imp 23955 89
all 23956
imp 23957 89
+ 7545 5
= 23959 894
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 23958 23964
imp 23965 89
imp 19322 23966
imp 23967 89
imp 23954 23968
imp 23969 89
= 42 293
imp 23970 23971
imp 23953 23972
imp 19382 23973
imp 19430 23974
imp 19432 23975
imp 19436 23976
imp 5638 23977
imp 5635 23978
all 23979
all 23980
= 1465 5837
imp 23982 89
all 23983
imp 23984 89
+ 5842 295
= 17 23986
imp 23987 89
all 23988
imp 23989 89
imp 23990 89
imp 23985 23991
imp 23992 89
imp 23993 89
imp 11458 23994
imp 23995 89
imp 23996 89
imp 6009 23997
imp 23998 89
imp 23999 89
imp 253 24000
imp 24001 89
imp 24002 89
imp 237 24003
imp 24004 89
imp 24005 89
all 24006
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
imp 24011 89
all 24012
imp 24013 89
imp 24014 89
all 24015
imp 24016 89
imp 10101 21860
imp 24018 89
imp 24019 89
imp 253 24020
imp 24021 89
imp 24022 89
imp 237 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 24028 89
all 24029
imp 24030 89
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
all 24035
imp 24036 89
imp 19563 21538
imp 24037 24038
imp 24017 24039
imp 19490 24040
imp 19442 24041
imp 19440 24042
imp 5894 24043
imp 5891 24044
all 24045
all 24046
all 24047
= 2341 6068
imp 24049 89
all 24050
imp 24051 89
+ 6073 293
= 132 24053
imp 24054 89
all 24055
imp 24056 89
imp 24057 89
imp 24052 24058
imp 24059 89
= 1465 6083
imp 24061 89
all 24062
imp 24063 89
+ 6088 295
= 17 24065
imp 24066 89
all 24067
imp 24068 89
imp 24069 89
imp 24064 24070
imp 24071 89
imp 24072 89
imp 24060 24073
imp 24074 89
imp 24075 89
imp 6231 24076
imp 24077 89
imp 24078 89
imp 253 24079
imp 24080 89
imp 24081 89
imp 237 24082
imp 24083 89
imp 24084 89
all 24085
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
imp 24090 89
all 24091
imp 24092 89
imp 24093 89
all 24094
imp 24095 89
imp 19679 2868
imp 24097 89
imp 24098 89
imp 253 24099
imp 24100 89
imp 24101 89
imp 237 24102
imp 24103 89
imp 24104 89
all 24105
imp 24106 89
imp 24107 89
all 24108
imp 24109 89
imp 24110 89
all 24111
imp 24112 89
imp 24113 89
all 24114
imp 24115 89
imp 4909 2890
= 19709 283
imp 24118 89
all 24119
imp 24120 89
imp 24121 89
imp 19708 24122
imp 24123 89
imp 9071 24124
imp 24125 89
imp 24117 24126
imp 24127 89
= 42 896
imp 24128 24129
imp 24116 24130
imp 24096 24131
imp 19627 24132
imp 19579 24133
imp 19577 24134
imp 6141 24135
imp 6138 24136
all 24137
all 24138
all 24139
all 24140
= 2324 6083
imp 24142 89
all 24143
imp 24144 89
+ 6088 889
= 17 24146
imp 24147 89
all 24148
imp 24149 89
imp 24150 89
imp 24145 24151
imp 24152 89
imp 24153 89
imp 19748 24154
imp 24155 89
imp 24156 89
imp 8465 24157
imp 24158 89
imp 24159 89
imp 253 24160
imp 24161 89
imp 24162 89
imp 237 24163
imp 24164 89
imp 24165 89
all 24166
imp 24167 89
imp 24168 89
all 24169
imp 24170 89
imp 24171 89
all 24172
imp 24173 89
imp 24174 89
all 24175
imp 24176 89
= 2341 6290
imp 24178 89
all 24179
imp 24180 89
+ 6295 293
= 132 24182
imp 24183 89
all 24184
imp 24185 89
imp 24186 89
imp 24181 24187
imp 24188 89
= 1465 6305
imp 24190 89
all 24191
imp 24192 89
+ 6310 295
= 17 24194
imp 24195 89
all 24196
imp 24197 89
imp 24198 89
imp 24193 24199
imp 24200 89
imp 24201 89
imp 24189 24202
imp 24203 89
imp 24204 89
imp 16959 24205
imp 24206 89
imp 24207 89
imp 253 24208
imp 24209 89
imp 24210 89
imp 237 24211
imp 24212 89
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
all 24217
imp 24218 89
imp 24219 89
all 24220
imp 24221 89
imp 24222 89
all 24223
imp 24224 89
imp 4968 2890
= 19887 283
imp 24227 89
all 24228
imp 24229 89
imp 24230 89
imp 19886 24231
imp 24232 89
imp 9075 24233
imp 24234 89
imp 24226 24235
imp 24236 89
imp 24237 19899
imp 19880 24238
imp 24225 24239
imp 24177 24240
imp 19736 24241
imp 19734 24242
imp 6364 24243
imp 6361 24244
all 24245
all 24246
all 24247
all 24248
all 24249
= 2729 6290
imp 24251 89
all 24252
imp 24253 89
+ 6295 896
= 132 24255
imp 24256 89
all 24257
imp 24258 89
imp 24259 89
imp 24254 24260
imp 24261 89
= 2324 6305
imp 24263 89
all 24264
imp 24265 89
+ 6310 889
= 17 24267
imp 24268 89
all 24269
imp 24270 89
imp 24271 89
imp 24266 24272
imp 24273 89
imp 24274 89
imp 24262 24275
imp 24276 89
imp 24277 89
imp 19919 24278
imp 24279 89
imp 24280 89
imp 253 24281
imp 24282 89
imp 24283 89
imp 237 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
all 24293
imp 24294 89
imp 24295 89
all 24296
imp 24297 89
= 2341 6508
imp 24299 89
all 24300
imp 24301 89
+ 6513 293
= 132 24303
imp 24304 89
all 24305
imp 24306 89
imp 24307 89
imp 24302 24308
imp 24309 89
imp 24310 19992
imp 24311 89
imp 24312 89
imp 17088 24313
imp 24314 89
imp 24315 89
imp 253 24316
imp 24317 89
imp 24318 89
imp 237 24319
imp 24320 89
imp 24321 89
all 24322
imp 24323 89
imp 24324 89
all 24325
imp 24326 89
imp 24327 89
all 24328
imp 24329 89
imp 24330 89
all 24331
imp 24332 89
imp 20035 2913
imp 24333 24334
imp 24298 24335
imp 19915 24336
imp 19913 24337
imp 6583 24338
imp 6580 24339
all 24340
all 24341
all 24342
all 24343
all 24344
all 24345
+ 267 3164
= 24347 6142
= 2729 6508
imp 24349 89
all 24350
imp 24351 89
+ 6513 896
= 132 24353
imp 24354 89
all 24355
imp 24356 89
imp 24357 89
imp 24352 24358
imp 24359 89
= 2324 6523
imp 24361 89
all 24362
imp 24363 89
+ 6528 889
= 17 24365
imp 24366 89
all 24367
imp 24368 89
imp 24369 89
imp 24364 24370
imp 24371 89
imp 24372 89
imp 24360 24373
imp 24374 89
imp 24375 89
imp 20075 24376
imp 24377 89
imp 24378 89
imp 253 24379
imp 24380 89
imp 24381 89
imp 237 24382
imp 24383 89
imp 24384 89
all 24385
imp 24386 89
imp 24387 89
all 24388
imp 24389 89
imp 24390 89
all 24391
imp 24392 89
imp 24393 89
all 24394
imp 24395 89
imp 21950 2913
imp 20175 24397
imp 24396 24398
imp 24348 24399
imp 20069 24400
imp 6769 24401
imp 6766 24402
all 24403
all 24404
all 24405
all 24406
all 24407
all 24408
all 24409
= 20255 293
imp 24411 89
all 24412
imp 24413 89
= 2680 6365
= 2729 6694
imp 24416 89
all 24417
imp 24418 89
+ 6699 896
= 132 24420
imp 24421 89
all 24422
imp 24423 89
imp 24424 89
imp 24419 24425
imp 24426 89
imp 24427 20290
imp 24428 89
imp 24429 89
imp 20265 24430
imp 24431 89
imp 24432 89
imp 253 24433
imp 24434 89
imp 24435 89
imp 237 24436
imp 24437 89
imp 24438 89
all 24439
imp 24440 89
imp 24441 89
all 24442
imp 24443 89
imp 24444 89
all 24445
imp 24446 89
imp 24447 89
all 24448
imp 24449 89
imp 8805 2816
imp 24451 89
imp 24452 89
imp 253 24453
imp 24454 89
imp 24455 89
imp 237 24456
imp 24457 89
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
imp 24467 89
all 24468
imp 24469 89
imp 8829 2868
imp 24471 89
imp 24472 89
imp 253 24473
imp 24474 89
imp 24475 89
imp 237 24476
imp 24477 89
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
imp 24484 89
all 24485
imp 24486 89
imp 24487 89
all 24488
imp 24489 89
imp 24490 2913
imp 24470 24491
imp 24450 24492
imp 24415 24493
imp 24414 24494
imp 8757 24495
imp 6903 24496
all 24497
all 24498
all 24499
all 24500
all 24501
all 24502
all 24503
all 24504
imp 22057 2764
imp 24506 89
imp 24507 89
imp 253 24508
imp 24509 89
imp 24510 89
imp 237 24511
imp 24512 89
imp 24513 89
all 24514
imp 24515 89
imp 24516 89
all 24517
imp 24518 89
imp 24519 89
all 24520
imp 24521 89
imp 24522 89
all 24523
imp 24524 89
imp 2447 20482
all 24526
all 24527
all 24528
imp 24529 2816
imp 24530 89
imp 24531 89
imp 253 24532
imp 24533 89
imp 24534 89
imp 237 24535
imp 24536 89
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
all 24541
imp 24542 89
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
all 24547
imp 24548 89
imp 2384 20482
all 24550
all 24551
all 24552
imp 24553 2868
imp 24554 89
imp 24555 89
imp 253 24556
imp 24557 89
imp 24558 89
imp 237 24559
imp 24560 89
imp 24561 89
all 24562
imp 24563 89
imp 24564 89
all 24565
imp 24566 89
imp 24567 89
all 24568
imp 24569 89
imp 24570 89
all 24571
imp 24572 89
imp 24573 2913
imp 24549 24574
imp 24525 24575
imp 2681 24576
imp 2679 24577
imp 20455 24578
imp 20453 24579
all 24580
all 24581
all 24582
all 24583
all 24584
all 24585
all 24586
all 24587
all 24588
= 20667 2674
+ 20678 2688
s 24591
+ 24592 1
= 24593 302
imp 24594 89
all 24595
imp 24596 89
+ 307 24591
= 267 24598
imp 24599 89
all 24600
imp 24601 89
imp 24602 89
imp 24597 24603
imp 24604 89
imp 24605 20711
imp 24606 89
imp 292 24607
imp 276 24608
imp 2685 24609
all 24610
all 24611
all 24612
imp 24613 2764
imp 24614 89
imp 24615 89
imp 253 24616
imp 24617 89
imp 24618 89
imp 237 24619
imp 24620 89
imp 24621 89
all 24622
imp 24623 89
imp 24624 89
all 24625
imp 24626 89
imp 24627 89
all 24628
imp 24629 89
imp 24630 89
all 24631
imp 24632 89
imp 2447 24609
all 24634
all 24635
all 24636
imp 24637 2816
imp 24638 89
imp 24639 89
imp 253 24640
imp 24641 89
imp 24642 89
imp 237 24643
imp 24644 89
imp 24645 89
all 24646
imp 24647 89
imp 24648 89
all 24649
imp 24650 89
imp 24651 89
all 24652
imp 24653 89
imp 24654 89
all 24655
imp 24656 89
imp 2384 24609
all 24658
all 24659
all 24660
imp 24661 2868
imp 24662 89
imp 24663 89
imp 253 24664
imp 24665 89
imp 24666 89
imp 237 24667
imp 24668 89
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
imp 24675 89
all 24676
imp 24677 89
imp 24678 89
all 24679
imp 24680 89
imp 24681 2913
imp 24657 24682
imp 24633 24683
imp 2681 24684
imp 2679 24685
imp 24590 24686
imp 20666 24687
all 24688
all 24689
all 24690
all 24691
all 24692
all 24693
all 24694
all 24695
all 24696
all 24697
spec 2931 1533 4030
spec 24698 1204 24699
spec 24589 896 24700
spec 24505 894 24701
spec 24410 17 24702
spec 24346 260 24703
spec 24250 283 24704
spec 24141 295 24705
spec 24048 267 24706
spec 23981 5 24707
spec 23933 1 24708
spec 23824 117 24709
mp 4940 24710 4030
mp 4943 24711 4030
mp 18195 24712 23696
mp 23652 24713 23709
mp 22928 24714 4030
mp 23762 24715 4030
mp 19012 24716 4030
mp 23742 24717 4030
= 17 42
subst 2890 117 0 4030 9103
+ 0 17
= 1 24721
+ 0 5
spec 3 5 4030
refl 24723
law 24725
subst 24722 24723 5 24724 24726
subst 24719 0 117 24720 24727
subst 1516 140 260 24718 24728
subst 1119 5 260 24729 18906
mp 17961 23724 24730
mp 23430 23720 24731
mp 23425 23426 24732
intro 24733
subst 196 0 117 4030 12304
mp 3367 24734 24735
intro 24736
mp 23414 23421 24737
subst 1915 0 132 23412 24738
mp 19104 4030 24739
intro 24740
mp 19111 22807 24741
intro 24742
dne 24743
mp 19104 4030 24744
intro 24745
= 894 198
imp 24747 89
all 24748
spec 489 896 4030
mp 9071 24750 4030
+ 295 260
= 7 24752
imp 24753 89
all 24754
imp 24755 89
+ 1206 132
= 19564 19280
imp 21537 19881
= 4784 889
imp 24760 89
all 24761
imp 24762 89
+ 1533 897
+ 1533 8089
= 24764 24765
imp 24766 89
all 24767
imp 24768 89
imp 24769 89
all 24770
imp 24771 89
+ 2032 69
+ 2032 70
= 24773 24774
imp 24775 89
all 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
imp 1118 20036
= 1121 2032
imp 24783 89
all 24784
imp 24785 89
imp 24786 89
imp 530 24787
imp 24788 89
imp 378 24789
imp 24790 89
imp 24782 24791
imp 24792 89
imp 24793 20036
all 24794
imp 19150 24795
imp 24781 24796
+ 2030 69
= 24798 1955
imp 24799 89
all 24800
imp 24801 89
imp 24802 89
all 24803
imp 24804 89
imp 1118 21769
= 1121 2030
imp 24807 89
all 24808
imp 24809 89
imp 24810 89
imp 530 24811
imp 24812 89
imp 378 24813
imp 24814 89
imp 24806 24815
imp 24816 89
imp 24817 1119
all 24818
imp 191 24819
imp 24805 24820
all 24821
spec 1980 1206 4030
spec 24822 1206 24823
spec 24797 293 24824
+ 17 8204
= 24826 10682
imp 24827 89
all 24828
imp 24829 89
imp 24830 89
all 24831
imp 24832 89
spec 2945 293 4030
spec 24833 1206 24834
mp 24772 24825 24835
= 4801 293
imp 24837 89
all 24838
imp 24839 89
imp 24840 89
imp 24763 24841
= 16477 2032
imp 24843 89
all 24844
imp 24845 89
imp 19454 5596
imp 24847 89
imp 24848 89
imp 8183 24849
imp 24850 89
imp 24851 89
imp 253 24852
imp 24853 89
imp 24854 89
imp 237 24855
imp 24856 89
imp 24857 89
all 24858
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
= 5024 896
imp 24870 89
all 24871
imp 24872 89
imp 24873 23687
imp 24874 89
imp 24869 24875
imp 21501 24876
imp 24846 24877
= 16618 2030
imp 24879 89
all 24880
imp 24881 89
= 5281 17
imp 24883 89
all 24884
imp 24885 89
imp 19150 89
imp 24886 24887
imp 24888 89
imp 8349 24889
imp 21600 24890
imp 24882 24891
all 24892
= 17070 2281
imp 24894 89
all 24895
imp 24896 89
= 1478 6523
imp 24898 89
all 24899
imp 24900 89
+ 6528 267
= 17 24902
imp 24903 89
all 24904
imp 24905 89
imp 24906 89
imp 24901 24907
imp 24908 89
imp 24909 89
imp 21680 24910
imp 24911 89
imp 24912 89
imp 6505 24913
imp 24914 89
imp 24915 89
imp 253 24916
imp 24917 89
imp 24918 89
imp 237 24919
imp 24920 89
imp 24921 89
all 24922
imp 24923 89
imp 24924 89
all 24925
imp 24926 89
imp 24927 89
all 24928
imp 24929 89
imp 24930 89
all 24931
imp 24932 89
= 5508 17
imp 24934 89
all 24935
imp 24936 89
imp 24937 1666
imp 24938 89
imp 8485 24939
imp 24933 24940
imp 24897 24941
all 24942
all 24943
= 20255 2686
imp 24945 89
all 24946
imp 24947 89
= 1465 6694
imp 24949 89
all 24950
imp 24951 89
+ 6699 295
= 132 24953
imp 24954 89
all 24955
imp 24956 89
imp 24957 89
imp 24952 24958
imp 24959 89
= 1478 6709
imp 24961 89
all 24962
imp 24963 89
+ 6714 267
= 17 24965
imp 24966 89
all 24967
imp 24968 89
imp 24969 89
imp 24964 24970
imp 24971 89
imp 24972 89
imp 24960 24973
imp 24974 89
imp 24975 89
imp 6691 24976
imp 24977 89
imp 24978 89
imp 253 24979
imp 24980 89
imp 24981 89
imp 237 24982
imp 24983 89
imp 24984 89
all 24985
imp 24986 89
imp 24987 89
all 24988
imp 24989 89
imp 24990 89
all 24991
imp 24992 89
imp 24993 89
all 24994
imp 24995 89
imp 19919 6322
imp 24997 89
imp 24998 89
imp 253 24999
imp 25000 89
imp 25001 89
imp 237 25002
imp 25003 89
imp 25004 89
all 25005
imp 25006 89
imp 25007 89
all 25008
imp 25009 89
imp 25010 89
all 25011
imp 25012 89
imp 25013 89
all 25014
imp 25015 89
imp 25016 1668
imp 24996 25017
imp 24948 25018
all 25019
all 25020
all 25021
= 956 3164
imp 25023 89
all 25024
imp 25025 89
imp 20075 6540
imp 25027 89
imp 25028 89
imp 253 25029
imp 25030 89
imp 25031 89
imp 237 25032
imp 25033 89
imp 25034 89
all 25035
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
imp 25040 89
all 25041
imp 25042 89
imp 25043 89
all 25044
imp 25045 89
imp 25046 1668
imp 22519 25047
imp 25026 25048
all 25049
all 25050
all 25051
all 25052
spec 22582 1204 22662
spec 25053 2032 25054
spec 25022 1206 25055
spec 24944 894 25056
spec 24893 293 25057
spec 24878 295 25058
mp 22192 25059 4030
mp 21441 25060 4030
mp 19430 25061 4030
mp 24763 4030 4030
intro 25063
intro 25064
mp 24842 25062 25065
intro 25066
dne 25067
mp 24763 24836 25068
spec 24759 267 25069
mp 21393 25070 4030
refl 267
law 25072
subst 16156 267 1206 25071 25073
refl 1206
law 25075
subst 19881 1206 267 25074 25076
subst 24758 267 1206 25077 22244
+ 1533 260
s 25079
+ 25080 1
= 25081 5
imp 25082 89
all 25083
imp 25084 89
s 1697
+ 25086 1
= 25087 889
imp 25088 89
all 25089
imp 25090 89
+ 1204 283
s 25092
+ 25093 1
= 25094 25086
imp 25095 89
all 25096
imp 25097 89
s 3133
= 25081 25099
imp 25100 89
all 25101
imp 25102 89
+ 25099 1
= 25104 5
imp 25105 89
all 25106
imp 25107 89
imp 25108 25085
imp 25103 25109
+ 2032 267
s 25111
+ 25112 1
= 25113 17
imp 25114 89
all 25115
imp 25116 89
= 25113 5
imp 25118 89
all 25119
imp 25120 89
imp 113 25121
imp 25117 25122
all 25123
s 7431
s 24757
spec 130 25126 4030
spec 25124 25125 25127
spec 25110 293 25128
+ 25092 1
= 25130 1697
imp 25131 89
all 25132
imp 25133 89
+ 25079 1
= 25135 5
imp 25136 89
all 25137
imp 25138 89
= 25081 6
imp 25140 89
all 25141
imp 25142 89
imp 25139 25143
spec 180 24757 4030
spec 25144 7431 25145
= 25130 25092
imp 25147 89
all 25148
imp 25149 89
= 25135 25079
imp 25151 89
all 25152
imp 25153 89
imp 25139 25139
imp 25154 25155
+ 25111 1
= 25157 17
imp 25158 89
all 25159
imp 25160 89
= 25157 5
imp 25162 89
all 25163
imp 25164 89
imp 113 25165
imp 25161 25166
all 25167
spec 130 24757 4030
spec 25168 24757 25169
spec 25156 7431 25170
= 24757 24757
= 25092 1
imp 25173 25139
spec 115 24757 4030
spec 25174 24757 25175
refl 24757
law 25177
mp 25172 25176 25178
mp 25150 25171 25179
+ 17 17
+ 25181 1
= 25182 1697
imp 25183 89
all 25184
imp 25185 89
= 25130 25181
imp 25187 89
all 25188
imp 25189 89
+ 117 117
= 25135 25191
imp 25192 89
all 25193
imp 25194 89
+ 25191 1
= 25196 5
imp 25197 89
all 25198
imp 25199 89
imp 25200 25139
imp 25195 25201
+ 5 5
spec 25168 25203 25169
spec 25202 7431 25204
= 5416 117
imp 25206 89
all 25207
imp 25208 89
= 2951 5
imp 25210 89
all 25211
imp 25212 89
= 25135 140
imp 25214 89
all 25215
imp 25216 89
imp 25213 25217
imp 25209 25218
= 5644 132
imp 25220 89
all 25221
imp 25222 89
+ 22215 1
= 25224 4267
imp 25225 89
all 25226
imp 25227 89
imp 113 25228
imp 25223 25229
all 25230
= 5901 117
imp 25232 89
all 25233
imp 25234 89
+ 2030 17
+ 25236 1
= 25237 140
imp 25238 89
all 25239
imp 25240 89
imp 113 25241
imp 25235 25242
all 25243
all 25244
spec 149 1206 4030
spec 25245 5 25246
spec 25231 132 25247
spec 25219 5 25248
= 6147 132
imp 25250 89
all 25251
imp 25252 89
imp 22348 25209
imp 21501 25254
imp 25253 25255
imp 5891 25256
+ 2686 1
= 25258 283
imp 25259 89
all 25260
imp 25261 89
imp 22397 19128
imp 21600 25263
imp 25262 25264
imp 6138 25265
all 25266
+ 3164 1
= 25268 260
imp 25269 89
all 25270
imp 25271 89
= 5901 17
imp 25273 89
all 25274
imp 25275 89
imp 22454 25276
imp 24933 25277
imp 25272 25278
imp 6361 25279
all 25280
all 25281
+ 4042 1
= 25283 267
imp 25284 89
all 25285
imp 25286 89
imp 12844 3027
imp 24996 25288
imp 25287 25289
imp 6580 25290
all 25291
all 25292
all 25293
+ 4110 1
= 25295 283
imp 25296 89
all 25297
imp 25298 89
= 1465 8649
imp 25300 89
all 25301
imp 25302 89
+ 8654 295
= 132 25304
imp 25305 89
all 25306
imp 25307 89
imp 25308 89
imp 25303 25309
imp 25310 89
= 1478 8664
imp 25312 89
all 25313
imp 25314 89
+ 8669 267
= 17 25316
imp 25317 89
all 25318
imp 25319 89
imp 25320 89
imp 25315 25321
imp 25322 89
imp 25323 89
imp 25311 25324
imp 25325 89
imp 25326 89
imp 8646 25327
imp 25328 89
imp 25329 89
imp 253 25330
imp 25331 89
imp 25332 89
imp 237 25333
imp 25334 89
imp 25335 89
all 25336
imp 25337 89
imp 25338 89
all 25339
imp 25340 89
imp 25341 89
all 25342
imp 25343 89
imp 25344 89
all 25345
imp 25346 89
imp 22499 1282
imp 25348 89
imp 25349 89
imp 253 25350
imp 25351 89
imp 25352 89
imp 237 25353
imp 25354 89
imp 25355 89
all 25356
imp 25357 89
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
all 25362
imp 25363 89
imp 25364 89
all 25365
imp 25366 89
imp 25367 3027
imp 25347 25368
imp 25299 25369
imp 6766 25370
all 25371
all 25372
all 25373
all 25374
imp 22554 2983
imp 25376 89
imp 25377 89
imp 253 25378
imp 25379 89
imp 25380 89
imp 237 25381
imp 25382 89
imp 25383 89
all 25384
imp 25385 89
imp 25386 89
all 25387
imp 25388 89
imp 25389 89
all 25390
imp 25391 89
imp 25392 89
all 25393
imp 25394 89
imp 22530 1282
imp 25396 89
imp 25397 89
imp 253 25398
imp 25399 89
imp 25400 89
imp 237 25401
imp 25402 89
imp 25403 89
all 25404
imp 25405 89
imp 25406 89
all 25407
imp 25408 89
imp 25409 89
all 25410
imp 25411 89
imp 25412 89
all 25413
imp 25414 89
imp 25415 3027
imp 25395 25416
imp 2955 25417
imp 6903 25418
all 25419
all 25420
all 25421
all 25422
all 25423
imp 22629 2983
imp 25425 89
imp 25426 89
imp 253 25427
imp 25428 89
imp 25429 89
imp 237 25430
imp 25431 89
imp 25432 89
all 25433
imp 25434 89
imp 25435 89
all 25436
imp 25437 89
imp 25438 89
all 25439
imp 25440 89
imp 25441 89
all 25442
imp 25443 89
imp 22605 1282
imp 25445 89
imp 25446 89
imp 253 25447
imp 25448 89
imp 25449 89
imp 237 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 25458 89
all 25459
imp 25460 89
imp 25461 89
all 25462
imp 25463 89
imp 25464 3027
imp 25444 25465
imp 2955 25466
imp 20453 25467
all 25468
all 25469
all 25470
all 25471
all 25472
all 25473
spec 3038 2281 4030
spec 25474 2030 25475
spec 25424 2032 25476
spec 25375 17 25477
spec 25294 1206 25478
spec 25282 894 25479
spec 25267 5 25480
spec 25257 1 25481
mp 5635 25482 4030
= 5508 254
imp 25484 89
all 25485
imp 25486 89
= 16477 6
imp 25488 89
all 25489
imp 25490 89
= 6147 5
imp 25492 89
all 25493
imp 25494 89
imp 25491 25495
spec 405 2032 4030
spec 25496 17 25497
subst 22197 1204 173 4030 4030
mp 25487 25498 25499
mp 25235 25483 25500
mp 21441 25501 4030
mp 19187 25502 4030
mp 7347 25249 25503
= 2951 117
imp 25505 89
all 25506
imp 25507 89
= 3549 132
imp 25509 89
all 25510
imp 25511 89
imp 22348 25508
imp 19546 25513
imp 25512 25514
imp 5891 25515
= 3544 283
imp 25517 89
all 25518
imp 25519 89
imp 22397 23430
imp 22377 25521
imp 25520 25522
imp 6138 25523
all 25524
= 5895 260
imp 25526 89
all 25527
imp 25528 89
= 3544 17
imp 25530 89
all 25531
imp 25532 89
imp 22454 25533
imp 22434 25534
imp 25529 25535
imp 6361 25536
all 25537
all 25538
= 3428 267
imp 25540 89
all 25541
imp 25542 89
imp 22485 25288
imp 25543 25544
imp 6580 25545
all 25546
all 25547
all 25548
= 4681 283
imp 25550 89
all 25551
imp 25552 89
imp 17206 8441
imp 25554 89
imp 25555 89
imp 253 25556
imp 25557 89
imp 25558 89
imp 237 25559
imp 25560 89
imp 25561 89
all 25562
imp 25563 89
imp 25564 89
all 25565
imp 25566 89
imp 25567 89
all 25568
imp 25569 89
imp 25570 89
all 25571
imp 25572 89
imp 25573 25368
imp 25553 25574
imp 6766 25575
all 25576
all 25577
all 25578
all 25579
spec 25424 283 25476
spec 25580 17 25581
spec 25549 132 25582
spec 25539 117 25583
spec 25525 5 25584
spec 25516 1 25585
mp 5635 25586 4030
= 939 254
imp 25588 89
all 25589
imp 25590 89
= 1478 6
imp 25592 89
all 25593
imp 25594 89
imp 25595 22727
spec 405 283 4030
spec 25596 17 25597
= 21360 3777
imp 25599 20422
imp 19440 25600
= 13 5411
= 7 2030
imp 25603 89
all 25604
imp 25605 89
imp 25602 25606
imp 24937 25607
all 25608
spec 1702 1204 4030
spec 25609 1533 25610
spec 25601 283 25611
mp 19436 25612 21354
mp 19432 25613 21367
subst 18169 1204 173 4030 25614
mp 25591 25598 25615
mp 25508 25587 25616
mp 19362 25617 4030
mp 19187 25618 4030
mp 4289 25504 25619
mp 25190 25205 25620
= 25203 7431
= 25181 1
imp 25623 25200
spec 115 25203 4030
spec 25624 7431 25625
= 1 1697
= 1697 1
* 4376 5
* 4376 17
= 25630 1
+ 239 239
+ 7438 7438
= 25633 1
+ 5 239
+ 17 7438
= 25636 25
spec 56 5 4030
refl 25635
law 25639
subst 25637 239 5 25638 25640
+ 1 7438
= 25633 25642
refl 25632
law 25644
subst 25643 239 5 25638 25645
subst 25634 25635 25203 25641 25646
spec 4400 5 4407
subst 25631 25632 25203 25647 25648
* 1 17
= 1697 25650
refl 7431
law 25652
subst 25651 221 4376 4427 25653
subst 25628 25629 25203 25649 25654
subst 25627 7431 25203 25655 25653
mp 25622 25626 25656
mp 25186 25621 25657
mp 25134 25180 25658
mp 25134 25146 25659
mp 25098 25129 25660
= 7431 293
imp 25662 89
+ 1697 1
= 25664 889
imp 25665 89
all 25666
imp 25667 89
+ 3133 1
= 25669 5
imp 25670 89
all 25671
imp 25672 89
imp 25628 89
imp 25674 25108
imp 25673 25675
spec 215 7431 4030
spec 25676 293 25677
* 2030 1
+ 2299 25679
= 293 25680
* 1 2281
+ 5 25682
= 295 25683
imp 25684 89
imp 25681 25685
imp 1000 5707
all 25687
all 25688
all 25689
= 4784 1012
imp 25691 89
all 25692
imp 25693 89
+ 1017 1204
= 132 25695
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
imp 25694 25700
imp 25701 89
= 4801 1031
imp 25703 89
all 25704
imp 25705 89
+ 1036 1206
= 17 25707
imp 25708 89
all 25709
imp 25710 89
imp 25711 89
imp 25706 25712
imp 25713 89
imp 25714 89
imp 25702 25715
imp 25716 89
imp 25717 89
imp 25690 25718
imp 25719 89
imp 25720 89
imp 253 25721
imp 25722 89
imp 25723 89
imp 237 25724
imp 25725 89
imp 25726 89
all 25727
imp 25728 89
imp 25729 89
all 25730
imp 25731 89
imp 25732 89
all 25733
imp 25734 89
imp 25735 89
all 25736
imp 25737 89
= 255 2325
imp 25739 89
all 25740
imp 25741 89
imp 25742 5966
all 25743
all 25744
all 25745
s 1464
* 25747 117
s 25748
= 5024 25749
imp 25750 89
all 25751
imp 25752 89
* 1 25749
+ 25754 1533
= 132 25755
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
imp 25753 25760
imp 25761 89
* 25747 5
s 25763
= 956 25764
imp 25765 89
all 25766
imp 25767 89
* 1 25764
+ 25769 283
= 17 25770
imp 25771 89
all 25772
imp 25773 89
imp 25774 89
imp 25768 25775
imp 25776 89
imp 25777 89
imp 25762 25778
imp 25779 89
imp 25780 89
imp 25746 25781
imp 25782 89
imp 25783 89
imp 253 25784
imp 25785 89
imp 25786 89
imp 237 25787
imp 25788 89
imp 25789 89
all 25790
imp 25791 89
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
all 25796
imp 25797 89
imp 25798 89
all 25799
imp 25800 89
= 889 2689
= 1 2705
imp 25803 89
imp 25802 25804
imp 25805 89
imp 25801 25806
imp 21525 25807
imp 3043 6203
all 25809
all 25810
all 25811
imp 25812 3082
imp 25813 89
imp 25814 89
imp 253 25815
imp 25816 89
imp 25817 89
imp 237 25818
imp 25819 89
imp 25820 89
all 25821
imp 25822 89
imp 25823 89
all 25824
imp 25825 89
imp 25826 89
all 25827
imp 25828 89
imp 25829 89
all 25830
imp 25831 89
* 117 3164
* 2686 17
+ 25833 25834
= 5 25835
+ 117 3165
= 1 25837
imp 25838 89
imp 25836 25839
imp 25840 89
imp 25832 25841
imp 23195 25842
all 25843
imp 21720 23484
imp 25845 89
imp 25846 89
imp 253 25847
imp 25848 89
imp 25849 89
imp 237 25850
imp 25851 89
imp 25852 89
all 25853
imp 25854 89
imp 25855 89
all 25856
imp 25857 89
imp 25858 89
all 25859
imp 25860 89
imp 25861 89
all 25862
imp 25863 89
= 255 2452
imp 25865 89
all 25866
imp 25867 89
imp 25868 6421
all 25869
all 25870
all 25871
s 996
* 25873 117
s 25874
= 939 25875
imp 25876 89
all 25877
imp 25878 89
* 1 25875
+ 25880 260
= 132 25881
imp 25882 89
all 25883
imp 25884 89
imp 25885 89
imp 25879 25886
imp 25887 89
* 25873 5
s 25889
= 956 25890
imp 25891 89
all 25892
imp 25893 89
* 1 25890
+ 25895 283
= 17 25896
imp 25897 89
all 25898
imp 25899 89
imp 25900 89
imp 25894 25901
imp 25902 89
imp 25903 89
imp 25888 25904
imp 25905 89
imp 25906 89
imp 25872 25907
imp 25908 89
imp 25909 89
imp 253 25910
imp 25911 89
imp 25912 89
imp 237 25913
imp 25914 89
imp 25915 89
all 25916
imp 25917 89
imp 25918 89
all 25919
imp 25920 89
imp 25921 89
all 25922
imp 25923 89
imp 25924 89
all 25925
imp 25926 89
* 132 4042
* 3164 17
+ 25928 25929
= 5 25930
+ 132 4043
= 1 25932
imp 25933 89
imp 25931 25934
imp 25935 89
imp 25927 25936
imp 25864 25937
all 25938
all 25939
= 255 2730
imp 25941 89
all 25942
imp 25943 89
imp 25944 6635
all 25945
all 25946
all 25947
s 2325
* 25949 117
s 25950
= 939 25951
imp 25952 89
all 25953
imp 25954 89
* 1 25951
+ 25956 260
= 132 25957
imp 25958 89
all 25959
imp 25960 89
imp 25961 89
imp 25955 25962
imp 25963 89
* 25949 5
s 25965
= 956 25966
imp 25967 89
all 25968
imp 25969 89
* 1 25966
+ 25971 283
= 17 25972
imp 25973 89
all 25974
imp 25975 89
imp 25976 89
imp 25970 25977
imp 25978 89
imp 25979 89
imp 25964 25980
imp 25981 89
imp 25982 89
imp 25948 25983
imp 25984 89
imp 25985 89
imp 253 25986
imp 25987 89
imp 25988 89
imp 237 25989
imp 25990 89
imp 25991 89
all 25992
imp 25993 89
imp 25994 89
all 25995
imp 25996 89
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
all 26001
imp 26002 89
* 117 4110
* 4042 17
+ 26004 26005
= 5 26006
+ 117 4111
= 1 26008
imp 26009 89
imp 26007 26010
imp 26011 89
imp 26003 26012
imp 6683 26013
all 26014
all 26015
all 26016
imp 3043 6810
all 26018
all 26019
all 26020
imp 26021 3082
imp 26022 89
imp 26023 89
imp 253 26024
imp 26025 89
imp 26026 89
imp 237 26027
imp 26028 89
imp 26029 89
all 26030
imp 26031 89
imp 26032 89
all 26033
imp 26034 89
imp 26035 89
all 26036
imp 26037 89
imp 26038 89
all 26039
imp 26040 89
* 117 4179
* 4110 17
+ 26042 26043
= 5 26044
+ 117 4180
= 1 26046
imp 26047 89
imp 26045 26048
imp 26049 89
imp 26041 26050
imp 22519 26051
all 26052
all 26053
all 26054
all 26055
+ 6909 1207
s 26057
+ 26058 1
= 26059 302
imp 26060 89
all 26061
imp 26062 89
+ 307 26057
= 267 26064
imp 26065 89
all 26066
imp 26067 89
imp 26068 89
imp 26063 26069
imp 26070 89
imp 26071 6941
imp 26072 89
imp 292 26073
imp 276 26074
imp 1203 26075
all 26076
all 26077
all 26078
imp 26079 1494
imp 26080 89
imp 26081 89
imp 253 26082
imp 26083 89
imp 26084 89
imp 237 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
all 26097
imp 26098 89
imp 3043 26075
all 26100
all 26101
all 26102
imp 26103 3082
imp 26104 89
imp 26105 89
imp 253 26106
imp 26107 89
imp 26108 89
imp 237 26109
imp 26110 89
imp 26111 89
all 26112
imp 26113 89
imp 26114 89
all 26115
imp 26116 89
imp 26117 89
all 26118
imp 26119 89
imp 26120 89
all 26121
imp 26122 89
* 117 5186
+ 26124 3104
= 5 26125
+ 117 5187
= 1 26127
imp 26128 89
imp 26126 26129
imp 26130 89
imp 26123 26131
imp 26099 26132
all 26133
all 26134
all 26135
all 26136
all 26137
spec 3120 2281 4030
spec 26138 2030 26139
spec 26056 17 26140
spec 26017 5 26141
spec 25940 1 26142
spec 25844 293 26143
spec 25808 295 26144
mp 19187 26145 4030
imp 12029 5966
all 26147
all 26148
all 26149
= 5024 12035
imp 26151 89
all 26152
imp 26153 89
+ 12040 1533
= 132 26155
imp 26156 89
all 26157
imp 26158 89
imp 26159 89
imp 26154 26160
imp 26161 89
= 4784 12050
imp 26163 89
all 26164
imp 26165 89
+ 12055 1204
= 17 26167
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 26166 26172
imp 26173 89
imp 26174 89
imp 26162 26175
imp 26176 89
imp 26177 89
imp 26150 26178
imp 26179 89
imp 26180 89
imp 253 26181
imp 26182 89
imp 26183 89
imp 237 26184
imp 26185 89
imp 26186 89
all 26187
imp 26188 89
imp 26189 89
all 26190
imp 26191 89
imp 26192 89
all 26193
imp 26194 89
imp 26195 89
all 26196
imp 26197 89
subst 26198 1204 173 4030 4030
mp 25738 26146 26199
mp 25681 4030 4030
intro 26201
intro 26202
mp 25686 26200 26203
intro 26204
dne 26205
refl 293
law 26207
subst 16425 293 25680 26206 26208
+ 2687 1
= 26210 2689
imp 26211 89
all 26212
imp 26213 89
= 25664 2687
imp 26215 89
all 26216
imp 26217 89
= 25669 25833
imp 26219 89
all 26220
imp 26221 89
+ 25833 1
= 26223 5
imp 26224 89
all 26225
imp 26226 89
imp 26227 25673
imp 26222 26228
* 221 132
+ 26230 1
= 26231 17
imp 26232 89
all 26233
imp 26234 89
= 26231 5
imp 26236 89
all 26237
imp 26238 89
imp 113 26239
imp 26235 26240
all 26241
spec 130 7431 4030
spec 26242 2299 26243
spec 26229 25680 26244
= 25664 1697
imp 26246 89
all 26247
imp 26248 89
= 25669 3133
imp 26250 89
all 26251
imp 26252 89
imp 25673 25673
imp 26253 26254
spec 26242 7431 26243
spec 26255 2299 26256
= 7431 7431
imp 25628 25673
spec 115 7431 4030
spec 26259 7431 26260
mp 26258 26261 25653
mp 26249 26257 26262
+ 25834 1
= 26264 2687
imp 26265 89
all 26266
imp 26267 89
= 25664 25834
imp 26269 89
all 26270
imp 26271 89
* 3164 117
= 25669 26273
imp 26274 89
all 26275
imp 26276 89
+ 26273 1
= 26278 5
imp 26279 89
all 26280
imp 26281 89
imp 26282 25673
imp 26277 26283
spec 26242 2688 26243
spec 26284 2299 26285
= 25 17
imp 26287 89
all 26288
imp 26289 89
= 25669 4044
imp 26291 89
all 26292
imp 26293 89
imp 126 26294
imp 5891 26295
= 25664 4112
imp 26297 89
all 26298
imp 26299 89
imp 113 26300
imp 6138 26301
all 26302
= 222 117
imp 26304 89
all 26305
imp 26306 89
= 25664 153
imp 26308 89
all 26309
imp 26310 89
imp 113 26311
imp 26307 26312
all 26313
all 26314
spec 162 221 4030
spec 26315 2281 26316
spec 26303 5 26317
spec 26296 5 26318
mp 5635 26319 4030
spec 97 5 4030
mp 26290 26320 26321
mp 26272 26286 26322
= 2688 2299
= 25834 1
imp 26325 26282
spec 115 2688 4030
spec 26326 2299 26327
* 2686 1
* 1 2686
= 26329 26330
spec 66 2281 4030
spec 26331 5 26332
mp 26324 26328 26333
mp 26268 26323 26334
mp 26218 26263 26335
mp 26218 26245 26336
+ 2687 0
+ 26338 1
= 26339 2689
imp 26340 89
all 26341
imp 26342 89
= 26210 26338
imp 26344 89
all 26345
imp 26346 89
+ 25833 0
= 26223 26348
imp 26349 89
all 26350
imp 26351 89
+ 26348 1
= 26353 5
imp 26354 89
all 26355
imp 26356 89
imp 26357 26227
imp 26352 26358
+ 25928 1
= 26360 17
imp 26361 89
all 26362
imp 26363 89
= 26360 5
imp 26365 89
all 26366
imp 26367 89
imp 113 26368
imp 26364 26369
all 26370
+ 2299 0
spec 130 2299 4030
spec 26371 26372 26373
spec 26359 25680 26374
= 2299 26372
= 2687 1
imp 26377 26227
spec 115 2299 4030
spec 26378 26372 26379
= 1 26338
add0 2299
law 26382
refl 26372
law 26384
subst 26381 26372 2299 26383 26385
mp 26376 26380 26386
mp 26347 26375 26387
+ 2689 1
= 26389 2689
imp 26390 89
all 26391
imp 26392 89
= 26353 25835
imp 26394 89
all 26395
imp 26396 89
+ 25835 1
= 26398 5
imp 26399 89
all 26400
imp 26401 89
imp 26402 26357
imp 26397 26403
+ 25928 0
+ 26405 1
= 26406 17
imp 26407 89
all 26408
imp 26409 89
= 26406 5
imp 26411 89
all 26412
imp 26413 89
imp 113 26414
imp 26410 26415
all 26416
spec 130 26372 4030
spec 26417 25680 26418
spec 26404 25680 26419
= 2 2688
imp 26421 89
all 26422
imp 26423 89
= 26210 2687
imp 26425 89
all 26426
imp 26427 89
= 26223 25833
imp 26429 89
all 26430
imp 26431 89
+ 25833 5
= 26353 26433
imp 26434 89
all 26435
imp 26436 89
imp 102 26437
imp 26432 26438
= 26360 25928
imp 26440 89
all 26441
imp 26442 89
+ 25928 17
+ 26444 1
+ 25928 5
= 26445 26446
imp 26447 89
all 26448
imp 26449 89
imp 113 26450
imp 26443 26451
all 26452
* 283 4110
+ 26454 1
= 26455 117
imp 26456 89
all 26457
imp 26458 89
+ 26454 17
+ 26460 1
= 26461 140
imp 26462 89
all 26463
imp 26464 89
imp 113 26465
imp 26459 26466
all 26467
all 26468
spec 149 2299 4030
spec 26469 2299 26470
spec 26453 0 26471
spec 26439 25679 26472
spec 97 2299 4030
mp 26428 26473 26474
spec 102 25679 4030
mp 26424 26475 26476
mp 26343 26420 26477
= 25680 25680
= 2689 1
imp 26480 26402
spec 115 25680 4030
spec 26481 25680 26482
refl 25680
law 26484
mp 26479 26483 26485
mp 26393 26478 26486
mp 26343 26388 26487
mp 26214 26337 26488
subst 25673 25680 293 26209 26489
mp 25668 25678 26490
imp 5172 16611
imp 26492 89
imp 26493 89
imp 5657 26494
imp 26495 89
imp 1098 89
imp 5657 26497
= 1697 889
imp 3367 89
imp 5914 26500
imp 26501 89
imp 26499 26502
imp 25801 26503
imp 21525 26504
imp 5894 26505
imp 5891 26506
imp 6152 3137
imp 26508 89
imp 3134 26509
imp 25832 26510
imp 23195 26511
imp 6141 26512
imp 6138 26513
all 26514
= 26230 5
imp 5173 89
imp 6374 26517
imp 26518 89
imp 26516 26519
imp 25927 26520
imp 25864 26521
imp 6364 26522
imp 6361 26523
all 26524
all 26525
imp 6593 3697
imp 26527 89
imp 3134 26528
imp 26003 26529
imp 6683 26530
imp 6583 26531
imp 6580 26532
all 26533
all 26534
all 26535
imp 6770 3137
imp 26537 89
imp 3134 26538
imp 26041 26539
imp 22519 26540
imp 6769 26541
imp 6766 26542
all 26543
all 26544
all 26545
all 26546
= 6904 2184
imp 6906 3137
imp 26549 89
imp 3134 26550
imp 26123 26551
imp 26099 26552
imp 26548 26553
imp 6903 26554
all 26555
all 26556
all 26557
all 26558
all 26559
spec 3150 2281 4030
spec 26560 2030 26561
spec 26547 17 26562
spec 26536 5 26563
spec 26526 1 26564
spec 26515 293 26565
spec 26507 295 26566
mp 5635 26567 4030
mp 5638 26568 4030
mp 19187 26569 4030
mp 25738 26570 26199
mp 25662 26571 4030
mp 5657 4030 4030
intro 26573
intro 26574
mp 26498 26572 26575
intro 26576
dne 26577
mp 5657 4030 26578
= 198 51
mp 1098 4030 4030
intro 26581
intro 26582
mp 26498 26572 26583
intro 26584
dne 26585
refl 17
law 26587
subst 1099 17 0 26586 26588
refl 51
law 26590
subst 26580 0 17 26589 26591
subst 21323 173 51 26592 4030
mp 5172 4030 26593
= 5901 0
imp 26595 89
all 26596
imp 26597 89
spec 1716 2032 4030
subst 25495 17 0 26586 25500
mp 26598 26599 26600
mp 5920 4030 26601
= 2032 1
= 18424 221
subst 20036 1204 51 26593 21350
* 221 51
= 26606 1
= 1 221
refl 221
law 26609
subst 26608 221 4376 4427 26610
* 4376 51
= 26612 1
* 51 51
+ 26614 26614
= 26615 1
+ 51 26614
= 26617 238
spec 56 51 4030
refl 26617
law 26620
subst 26618 26614 51 26619 26621
+ 1 26614
= 26615 26623
refl 26615
law 26625
subst 26624 26614 51 26619 26626
subst 26616 26617 4376 26622 26627
spec 4400 51 4407
subst 26613 26615 4376 26628 26629
= 26606 52
refl 26606
law 26632
subst 26631 221 4376 4427 26633
subst 26607 26612 4376 26630 26634
subst 26607 4376 221 26611 26635
subst 26604 51 1204 26605 26636
subst 22700 4599 221 26637 4030
= 2032 5644
= 2951 0
imp 26640 89
all 26641
imp 26642 89
spec 1716 283 4030
subst 22727 17 0 26586 25616
mp 26643 26644 26645
subst 15859 283 0 26646 18358
+ 2032 0
= 1 26648
+ 1533 0
add0 1533
law 26651
refl 26650
law 26653
subst 26649 26650 1533 26652 26654
subst 26639 0 283 26647 26655
subst 26603 21357 221 26638 26656
mp 4963 26602 26657
intro 26658
mp 16610 26594 26659
intro 26660
mp 26493 26579 26661
intro 26662
mp 26496 4030 26663
intro 26664
mp 25663 26491 26665
mp 25091 25661 26666
subst 25085 293 10628 21375 26667
subst 24756 24757 22237 25078 26668
mp 19286 19306 26669
mp 18410 4030 26670
intro 26671
gen 26672
mp 19189 4030 26673
intro 26674
dne 26675
mp 19279 4030 26676
intro 26677
gen 26678
mp 19192 19275 26679
intro 26680
dne 26681
mp 19163 4030 26682
intro 26683
gen 26684
mp 24749 24751 26685
intro 26686
dne 26687
mp 19104 4030 26688
intro 26689
mp 19109 24746 26690
intro 26691
dne 26692
mp 19104 4030 26693
intro 26694
gen 26695
mp 19014 4030 26696
intro 26697
dne 26698
mp 1684 4030 26699
intro 26700
gen 26701
mp 19017 19100 26702
intro 26703
dne 26704
mp 1147 4030 26705
intro 26706
gen 26707
mp 3431 4030 26708
intro 26709
dne 26710
mp 191 4030 26711
intro 26712
imp 9573 16094
imp 26714 89
imp 26715 89
imp 253 26716
imp 26717 89
imp 26718 89
imp 237 26719
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
all 26725
imp 26726 89
imp 26727 89
all 26728
imp 26729 89
imp 26730 89
all 26731
imp 26732 89
= 2729 3210
imp 26734 89
all 26735
imp 26736 89
+ 3215 896
= 132 26738
imp 26739 89
all 26740
imp 26741 89
imp 26742 89
imp 26737 26743
imp 26744 89
= 2324 3225
imp 26746 89
all 26747
imp 26748 89
+ 3230 889
= 17 26750
imp 26751 89
all 26752
imp 26753 89
imp 26754 89
imp 26749 26755
imp 26756 89
imp 26757 89
imp 26745 26758
imp 26759 89
imp 26760 89
imp 9534 26761
imp 26762 89
imp 26763 89
imp 253 26764
imp 26765 89
imp 26766 89
imp 237 26767
imp 26768 89
imp 26769 89
all 26770
imp 26771 89
imp 26772 89
all 26773
imp 26774 89
imp 26775 89
all 26776
imp 26777 89
imp 26778 89
all 26779
imp 26780 89
imp 9510 17882
imp 26782 89
imp 26783 89
imp 253 26784
imp 26785 89
imp 26786 89
imp 237 26787
imp 26788 89
imp 26789 89
all 26790
imp 26791 89
imp 26792 89
all 26793
imp 26794 89
imp 26795 89
all 26796
imp 26797 89
imp 26798 89
all 26799
imp 26800 89
imp 26801 16004
imp 26781 26802
imp 26733 26803
imp 3159 26804
imp 16018 26805
imp 9481 26806
imp 4720 16220
imp 26808 89
imp 26809 89
imp 253 26810
imp 26811 89
imp 26812 89
imp 237 26813
imp 26814 89
imp 26815 89
all 26816
imp 26817 89
imp 26818 89
all 26819
imp 26820 89
imp 26821 89
all 26822
imp 26823 89
imp 26824 89
all 26825
imp 26826 89
imp 4783 10797
imp 26828 89
imp 26829 89
imp 253 26830
imp 26831 89
imp 26832 89
imp 237 26833
imp 26834 89
imp 26835 89
all 26836
imp 26837 89
imp 26838 89
all 26839
imp 26840 89
imp 26841 89
all 26842
imp 26843 89
imp 26844 89
all 26845
imp 26846 89
imp 7611 6453
imp 26848 89
imp 26849 89
imp 253 26850
imp 26851 89
imp 26852 89
imp 237 26853
imp 26854 89
imp 26855 89
all 26856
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
imp 26867 16057
imp 26847 26868
imp 26827 26869
imp 16018 26870
imp 16076 26871
imp 4936 26872
all 26873
= 4784 5098
imp 26875 89
all 26876
imp 26877 89
+ 5103 1204
= 17 26879
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
imp 26878 26884
imp 26885 89
imp 26886 89
imp 16368 26887
imp 26888 89
imp 26889 89
imp 5080 26890
imp 26891 89
imp 26892 89
imp 253 26893
imp 26894 89
imp 26895 89
imp 237 26896
imp 26897 89
imp 26898 89
all 26899
imp 26900 89
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
all 26905
imp 26906 89
imp 26907 89
all 26908
imp 26909 89
imp 7677 17940
imp 26911 89
imp 26912 89
imp 253 26913
imp 26914 89
imp 26915 89
imp 237 26916
imp 26917 89
imp 26918 89
all 26919
imp 26920 89
imp 26921 89
all 26922
imp 26923 89
imp 26924 89
all 26925
imp 26926 89
imp 26927 89
all 26928
imp 26929 89
imp 26930 16170
imp 23762 26931
imp 26910 26932
imp 16076 26933
imp 16190 26934
imp 4940 26935
all 26936
all 26937
= 5281 5340
imp 26939 89
all 26940
imp 26941 89
+ 5345 2032
= 132 26943
imp 26944 89
all 26945
imp 26946 89
imp 26947 89
imp 26942 26948
imp 26949 89
= 5024 5355
imp 26951 89
all 26952
imp 26953 89
+ 5360 1533
= 17 26955
imp 26956 89
all 26957
imp 26958 89
imp 26959 89
imp 26954 26960
imp 26961 89
imp 26962 89
imp 26950 26963
imp 26964 89
imp 26965 89
imp 5337 26966
imp 26967 89
imp 26968 89
imp 253 26969
imp 26970 89
imp 26971 89
imp 237 26972
imp 26973 89
imp 26974 89
all 26975
imp 26976 89
imp 26977 89
all 26978
imp 26979 89
imp 26980 89
all 26981
imp 26982 89
imp 26983 89
all 26984
imp 26985 89
imp 15666 16288
imp 23803 26987
imp 26986 26988
imp 16190 26989
imp 16309 26990
imp 5149 26991
all 26992
all 26993
all 26994
= 5508 5567
imp 26996 89
all 26997
imp 26998 89
+ 5572 2030
= 132 27000
imp 27001 89
all 27002
imp 27003 89
imp 27004 89
imp 26999 27005
imp 27006 89
= 5281 5582
imp 27008 89
all 27009
imp 27010 89
+ 5587 2032
= 17 27012
imp 27013 89
all 27014
imp 27015 89
imp 27016 89
imp 27011 27017
imp 27018 89
imp 27019 89
imp 27007 27020
imp 27021 89
imp 27022 89
imp 5564 27023
imp 27024 89
imp 27025 89
imp 253 27026
imp 27027 89
imp 27028 89
imp 237 27029
imp 27030 89
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
all 27035
imp 27036 89
imp 27037 89
all 27038
imp 27039 89
imp 27040 89
all 27041
imp 27042 89
imp 11137 15719
imp 27044 89
imp 27045 89
imp 5507 27046
imp 27047 89
imp 27048 89
imp 253 27049
imp 27050 89
imp 27051 89
imp 237 27052
imp 27053 89
imp 27054 89
all 27055
imp 27056 89
imp 27057 89
all 27058
imp 27059 89
imp 27060 89
all 27061
imp 27062 89
imp 27063 89
all 27064
imp 27065 89
imp 7939 9876
imp 27067 89
imp 27068 89
imp 253 27069
imp 27070 89
imp 27071 89
imp 237 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
imp 27077 89
all 27078
imp 27079 89
imp 27080 89
all 27081
imp 27082 89
imp 27083 89
all 27084
imp 27085 89
imp 27086 16439
imp 27066 27087
imp 27043 27088
imp 16309 27089
imp 16461 27090
imp 5407 27091
all 27092
all 27093
all 27094
all 27095
imp 5763 16694
imp 27097 89
imp 27098 89
imp 253 27099
imp 27100 89
imp 27101 89
imp 237 27102
imp 27103 89
imp 27104 89
all 27105
imp 27106 89
imp 27107 89
all 27108
imp 27109 89
imp 27110 89
all 27111
imp 27112 89
imp 27113 89
all 27114
imp 27115 89
imp 8067 11655
imp 27117 89
imp 27118 89
imp 253 27119
imp 27120 89
imp 27121 89
imp 237 27122
imp 27123 89
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
all 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 27133 89
all 27134
imp 27135 89
imp 27136 16579
imp 27116 27137
imp 21441 27138
imp 16461 27139
imp 16602 27140
imp 5635 27141
all 27142
all 27143
all 27144
all 27145
all 27146
imp 21465 16812
imp 27148 89
imp 27149 89
imp 6065 27150
imp 27151 89
imp 27152 89
imp 253 27153
imp 27154 89
imp 27155 89
imp 237 27156
imp 27157 89
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
all 27162
imp 27163 89
imp 27164 89
all 27165
imp 27166 89
imp 27167 89
all 27168
imp 27169 89
imp 6009 16850
imp 27171 89
imp 27172 89
imp 253 27173
imp 27174 89
imp 27175 89
imp 237 27176
imp 27177 89
imp 27178 89
all 27179
imp 27180 89
imp 27181 89
all 27182
imp 27183 89
imp 27184 89
all 27185
imp 27186 89
imp 27187 89
all 27188
imp 27189 89
imp 23170 16748
imp 27190 27191
imp 27170 27192
imp 16602 27193
imp 16772 27194
imp 5891 27195
all 27196
all 27197
all 27198
all 27199
all 27200
all 27201
imp 6287 16987
imp 27203 89
imp 27204 89
imp 253 27205
imp 27206 89
imp 27207 89
imp 237 27208
imp 27209 89
imp 27210 89
all 27211
imp 27212 89
imp 27213 89
all 27214
imp 27215 89
imp 27216 89
all 27217
imp 27218 89
imp 27219 89
all 27220
imp 27221 89
imp 6231 11616
imp 27223 89
imp 27224 89
imp 253 27225
imp 27226 89
imp 27227 89
imp 237 27228
imp 27229 89
imp 27230 89
all 27231
imp 27232 89
imp 27233 89
all 27234
imp 27235 89
imp 27236 89
all 27237
imp 27238 89
imp 27239 89
all 27240
imp 27241 89
imp 8329 6037
imp 27243 89
imp 27244 89
imp 253 27245
imp 27246 89
imp 27247 89
imp 237 27248
imp 27249 89
imp 27250 89
all 27251
imp 27252 89
imp 27253 89
all 27254
imp 27255 89
imp 27256 89
all 27257
imp 27258 89
imp 27259 89
all 27260
imp 27261 89
imp 27262 3401
imp 27242 27263
imp 27222 27264
imp 16772 27265
imp 16939 27266
imp 6138 27267
all 27268
all 27269
all 27270
all 27271
all 27272
all 27273
all 27274
= 17070 2686
imp 27276 89
all 27277
imp 27278 89
= 16618 293
imp 27280 89
all 27281
imp 27282 89
imp 6505 17116
imp 27284 89
imp 27285 89
imp 253 27286
imp 27287 89
imp 27288 89
imp 237 27289
imp 27290 89
imp 27291 89
all 27292
imp 27293 89
imp 27294 89
all 27295
imp 27296 89
imp 27297 89
all 27298
imp 27299 89
imp 27300 89
all 27301
imp 27302 89
imp 16959 8257
imp 27304 89
imp 27305 89
imp 253 27306
imp 27307 89
imp 27308 89
imp 237 27309
imp 27310 89
imp 27311 89
all 27312
imp 27313 89
imp 27314 89
all 27315
imp 27316 89
imp 27317 89
all 27318
imp 27319 89
imp 27320 89
all 27321
imp 27322 89
imp 27323 17052
imp 27303 27324
imp 27283 27325
imp 27279 27326
imp 6361 27327
all 27328
all 27329
all 27330
all 27331
all 27332
all 27333
all 27334
all 27335
= 20255 889
imp 27337 89
all 27338
imp 27339 89
= 3207 6694
imp 27341 89
all 27342
imp 27343 89
+ 6699 894
= 132 27345
imp 27346 89
all 27347
imp 27348 89
imp 27349 89
imp 27344 27350
imp 27351 89
= 2729 6709
imp 27353 89
all 27354
imp 27355 89
+ 6714 896
= 17 27357
imp 27358 89
all 27359
imp 27360 89
imp 27361 89
imp 27356 27362
imp 27363 89
imp 27364 89
imp 27352 27365
imp 27366 89
imp 27367 89
imp 6691 27368
imp 27369 89
imp 27370 89
imp 253 27371
imp 27372 89
imp 27373 89
imp 237 27374
imp 27375 89
imp 27376 89
all 27377
imp 27378 89
imp 27379 89
all 27380
imp 27381 89
imp 27382 89
all 27383
imp 27384 89
imp 27385 89
all 27386
imp 27387 89
imp 27388 17182
imp 2679 27389
imp 27340 27390
imp 6580 27391
all 27392
all 27393
all 27394
all 27395
all 27396
all 27397
all 27398
all 27399
all 27400
imp 2679 17253
imp 3159 27402
imp 6766 27403
all 27404
all 27405
all 27406
all 27407
all 27408
all 27409
all 27410
all 27411
all 27412
all 27413
imp 2679 17368
imp 3159 27415
imp 6903 27416
all 27417
all 27418
all 27419
all 27420
all 27421
all 27422
all 27423
all 27424
all 27425
all 27426
all 27427
spec 3419 894 4030
spec 27428 896 27429
spec 27414 889 27430
spec 27401 293 27431
spec 27336 295 27432
spec 27275 267 27433
spec 27202 260 27434
spec 27147 283 27435
spec 27096 132 27436
spec 26995 117 27437
spec 26938 17 27438
spec 26874 5 27439
spec 26807 1 27440
mp 3155 27441 4030
mp 3159 27442 4030
mp 2679 27443 4030
mp 3262 27444 4030
mp 3314 27445 4030
mp 3366 27446 4030
mp 3385 27447 4030
mp 3399 27448 4030
mp 191 4030 27449
intro 27450
mp 18988 26713 27451
intro 27452
dne 27453
intro 27454
intro 27455
intro 27456
intro 27457
intro 27458
intro 27459
intro 27460
intro 27461
intro 27462
intro 27463
intro 27464
intro 27465
gen 27466
gen 27467
gen 27468
gen 27469
gen 27470
gen 27471
gen 27472
gen 27473
gen 27474
gen 27475
gen 27476
gen 27477
gen 27478
mp 3468 18987 27479
intro 27480
imp 3136 16156
= 3505 293
imp 27483 89
all 27484
imp 27485 89
imp 27486 89
imp 1915 27487
imp 27488 89
imp 3491 27489
imp 27490 89
imp 27482 27491
imp 27492 89
imp 27493 16156
= 1465 132
imp 27495 89
all 27496
imp 27497 89
+ 293 1304
= 17443 27499
imp 27500 89
all 27501
imp 27502 89
imp 27503 89
all 27504
imp 27505 89
+ 889 69
+ 889 70
= 27507 27508
imp 27509 89
all 27510
imp 27511 89
imp 27512 89
all 27513
imp 27514 89
imp 1118 16274
= 1121 889
imp 27517 89
all 27518
imp 27519 89
imp 27520 89
imp 530 27521
imp 27522 89
imp 378 27523
imp 27524 89
imp 27516 27525
imp 27526 89
imp 27527 16274
all 27528
imp 18330 27529
imp 27515 27530
+ 896 69
= 27532 1955
imp 27533 89
all 27534
imp 27535 89
imp 27536 89
all 27537
imp 27538 89
imp 1118 16425
= 1121 896
imp 27541 89
all 27542
imp 27543 89
imp 27544 89
imp 530 27545
imp 27546 89
imp 378 27547
imp 27548 89
imp 27540 27549
imp 27550 89
imp 27551 1119
all 27552
imp 191 27553
imp 27539 27554
all 27555
spec 1980 267 4030
spec 27556 267 27557
spec 27531 117 27558
= 18666 17812
imp 27560 89
all 27561
imp 27562 89
imp 27563 89
all 27564
imp 27565 89
spec 2945 117 4030
spec 27566 267 27567
mp 27506 27559 27568
= 2951 132
imp 27570 89
all 27571
imp 27572 89
= 1465 260
imp 27574 89
all 27575
imp 27576 89
= 2341 267
imp 27578 89
all 27579
imp 27580 89
imp 22727 18330
imp 27581 27582
spec 18399 283 18400
spec 27583 117 27584
= 1478 283
imp 27586 89
all 27587
imp 27588 89
imp 27589 89
imp 27577 27590
imp 26745 9443
imp 27592 89
imp 27593 89
imp 9534 27594
imp 27595 89
imp 27596 89
imp 253 27597
imp 27598 89
imp 27599 89
imp 237 27600
imp 27601 89
imp 27602 89
all 27603
imp 27604 89
imp 27605 89
all 27606
imp 27607 89
imp 27608 89
all 27609
imp 27610 89
imp 27611 89
all 27612
imp 27613 89
= 1465 5
imp 27615 89
all 27616
imp 27617 89
imp 27618 89
imp 27581 27619
imp 27620 89
imp 27614 27621
imp 26733 27622
imp 16018 27623
imp 4783 9588
imp 27625 89
imp 27626 89
imp 253 27627
imp 27628 89
imp 27629 89
imp 237 27630
imp 27631 89
imp 27632 89
all 27633
imp 27634 89
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
all 27639
imp 27640 89
imp 27641 89
all 27642
imp 27643 89
imp 18330 89
imp 18392 27645
imp 27646 89
imp 27644 27647
imp 26827 27648
imp 16076 27649
all 27650
imp 16368 9873
imp 27652 89
imp 27653 89
imp 5080 27654
imp 27655 89
imp 27656 89
imp 253 27657
imp 27658 89
imp 27659 89
imp 237 27660
imp 27661 89
imp 27662 89
all 27663
imp 27664 89
imp 27665 89
all 27666
imp 27667 89
imp 27668 89
all 27669
imp 27670 89
imp 27671 89
all 27672
imp 27673 89
imp 5023 7824
imp 27675 89
imp 27676 89
imp 253 27677
imp 27678 89
imp 27679 89
imp 237 27680
imp 27681 89
imp 27682 89
all 27683
imp 27684 89
imp 27685 89
all 27686
imp 27687 89
imp 27688 89
all 27689
imp 27690 89
imp 27691 89
all 27692
imp 27693 89
= 2729 17
imp 27695 89
all 27696
imp 27697 89
imp 27698 1666
imp 27699 89
imp 27694 27700
imp 27674 27701
imp 16190 27702
all 27703
all 27704
imp 5280 7954
imp 27706 89
imp 27707 89
imp 253 27708
imp 27709 89
imp 27710 89
imp 237 27711
imp 27712 89
imp 27713 89
all 27714
imp 27715 89
imp 27716 89
all 27717
imp 27718 89
imp 27719 89
all 27720
imp 27721 89
imp 27722 89
all 27723
imp 27724 89
imp 27725 1668
imp 16260 27726
imp 16309 27727
all 27728
all 27729
all 27730
= 956 1533
imp 27732 89
all 27733
imp 27734 89
imp 5507 5372
imp 27736 89
imp 27737 89
imp 253 27738
imp 27739 89
imp 27740 89
imp 237 27741
imp 27742 89
imp 27743 89
all 27744
imp 27745 89
imp 27746 89
all 27747
imp 27748 89
imp 27749 89
all 27750
imp 27751 89
imp 27752 89
all 27753
imp 27754 89
imp 27755 1668
imp 13866 27756
imp 27735 27757
all 27758
all 27759
all 27760
all 27761
imp 19342 1637
imp 27763 89
imp 27764 89
imp 253 27765
imp 27766 89
imp 27767 89
imp 237 27768
imp 27769 89
imp 27770 89
all 27771
imp 27772 89
imp 27773 89
all 27774
imp 27775 89
imp 27776 89
all 27777
imp 27778 89
imp 27779 89
all 27780
imp 27781 89
imp 27782 1668
imp 14037 27783
imp 1532 27784
all 27785
all 27786
all 27787
all 27788
all 27789
+ 5929 1535
s 27791
+ 27792 1
= 27793 302
imp 27794 89
all 27795
imp 27796 89
+ 307 27791
= 267 27798
imp 27799 89
all 27800
imp 27801 89
imp 27802 89
imp 27797 27803
imp 27804 89
imp 27805 5962
imp 27806 89
imp 292 27807
imp 276 27808
imp 1203 27809
all 27810
all 27811
all 27812
imp 27813 1494
imp 27814 89
imp 27815 89
imp 253 27816
imp 27817 89
imp 27818 89
imp 237 27819
imp 27820 89
imp 27821 89
all 27822
imp 27823 89
imp 27824 89
all 27825
imp 27826 89
imp 27827 89
all 27828
imp 27829 89
imp 27830 89
all 27831
imp 27832 89
imp 1599 27809
all 27834
all 27835
all 27836
imp 27837 1637
imp 27838 89
imp 27839 89
imp 253 27840
imp 27841 89
imp 27842 89
imp 237 27843
imp 27844 89
imp 27845 89
all 27846
imp 27847 89
imp 27848 89
all 27849
imp 27850 89
imp 27851 89
all 27852
imp 27853 89
imp 27854 89
all 27855
imp 27856 89
imp 27857 1668
imp 27833 27858
imp 1532 27859
all 27860
all 27861
all 27862
all 27863
all 27864
all 27865
imp 9481 27866
spec 1679 894 4030
spec 27867 896 27868
mp 3155 27869 4030
spec 27790 293 27870
spec 27762 889 27871
spec 27731 267 27872
spec 27705 260 27873
spec 27651 283 27874
spec 27624 132 27875
mp 3159 27876 4030
mp 3262 27877 4030
mp 3314 27878 4030
mp 27577 4030 4030
intro 27880
intro 27881
mp 27591 27879 27882
intro 27883
dne 27884
mp 27577 27585 27885
= 939 132
imp 27887 89
all 27888
imp 27889 89
= 2951 938
imp 27891 89
all 27892
imp 27893 89
= 3549 940
imp 27895 89
all 27896
imp 27897 89
imp 18169 22727
imp 27898 27899
imp 113 18418
imp 25533 27901
all 27902
spec 130 283 4030
spec 27903 709 27904
spec 27900 117 27905
spec 107 283 4030
mp 27894 27906 27907
= 956 117
imp 27909 89
all 27910
imp 27911 89
imp 27912 89
imp 27890 27913
imp 17866 9292
imp 27915 89
imp 27916 89
imp 9510 27917
imp 27918 89
imp 27919 89
imp 253 27920
imp 27921 89
imp 27922 89
imp 237 27923
imp 27924 89
imp 27925 89
all 27926
imp 27927 89
imp 27928 89
all 27929
imp 27930 89
imp 27931 89
all 27932
imp 27933 89
imp 27934 89
all 27935
imp 27936 89
imp 27589 18152
imp 27938 89
imp 27937 27939
imp 26781 27940
imp 3159 27941
imp 7611 9446
imp 27943 89
imp 27944 89
imp 253 27945
imp 27946 89
imp 27947 89
imp 237 27948
imp 27949 89
imp 27950 89
all 27951
imp 27952 89
imp 27953 89
all 27954
imp 27955 89
imp 27956 89
all 27957
imp 27958 89
imp 27959 89
all 27960
imp 27961 89
imp 27962 18172
imp 26847 27963
imp 16018 27964
all 27965
imp 10829 9760
imp 27967 89
imp 27968 89
imp 5023 27969
imp 27970 89
imp 27971 89
imp 253 27972
imp 27973 89
imp 27974 89
imp 237 27975
imp 27976 89
imp 27977 89
all 27978
imp 27979 89
imp 27980 89
all 27981
imp 27982 89
imp 27983 89
all 27984
imp 27985 89
imp 27986 89
all 27987
imp 27988 89
imp 7677 9588
imp 27990 89
imp 27991 89
imp 253 27992
imp 27993 89
imp 27994 89
imp 237 27995
imp 27996 89
imp 27997 89
all 27998
imp 27999 89
imp 28000 89
all 28001
imp 28002 89
imp 28003 89
all 28004
imp 28005 89
imp 28006 89
all 28007
imp 28008 89
imp 28009 18186
imp 27989 28010
imp 16076 28011
all 28012
all 28013
imp 7844 1668
imp 9896 28015
imp 16190 28016
all 28017
all 28018
all 28019
all 23477
all 28021
all 28022
spec 27790 295 27870
spec 28023 293 28024
spec 28020 283 28025
spec 28014 132 28026
spec 27966 117 28027
spec 27942 17 28028
mp 2679 28029 4030
mp 3314 28030 4030
mp 3366 28031 4030
mp 27890 4030 4030
intro 28033
intro 28034
mp 27914 28032 28035
intro 28036
dne 28037
mp 27890 27908 28038
mp 27573 27886 28039
mp 27498 27569 28040
spec 27494 5 28041
mp 3385 28042 4030
subst 1119 5 267 28043 18906
imp 16002 15859
+ 267 1749
= 28046 17444
imp 28047 89
all 28048
imp 28049 89
imp 28050 89
all 28051
imp 28052 89
+ 295 69
+ 295 70
= 28054 28055
imp 28056 89
all 28057
imp 28058 89
imp 28059 89
all 28060
imp 28061 89
imp 15885 15026
all 28063
imp 18169 28064
imp 28062 28065
+ 293 69
= 28067 1955
imp 28068 89
all 28069
imp 28070 89
imp 28071 89
all 28072
imp 28073 89
imp 1118 16156
= 1121 293
imp 28076 89
all 28077
imp 28078 89
imp 28079 89
imp 530 28080
imp 28081 89
imp 378 28082
imp 28083 89
imp 28075 28084
imp 28085 89
imp 28086 1119
all 28087
imp 191 28088
imp 28074 28089
all 28090
spec 1980 283 4030
spec 28091 283 28092
spec 28066 117 28093
spec 27566 283 27567
mp 28053 28094 28095
mp 27890 28096 28038
spec 28045 1 28097
mp 3399 28098 4030
subst 18795 1 283 28099 18804
subst 18330 283 1 28100 27885
subst 530 267 5 28044 28101
intro 28102
intro 28103
intro 28104
intro 28105
intro 28106
intro 28107
intro 28108
intro 28109
gen 28110
gen 28111
gen 28112
gen 28113
gen 28114
gen 28115
gen 28116
gen 28117
gen 28118
gen 28119
gen 28120
gen 28121
gen 28122
mp 3420 27481 28123
intro 28124
s 26230
+ 28126 1
= 28127 26230
imp 28128 89
all 28129
imp 28130 89
spec 186 3133 4030
= 25 26230
imp 28133 89
all 28134
imp 28135 89
= 28127 17
imp 28137 89
all 28138
imp 28139 89
* 221 283
s 28141
+ 28142 1
= 28143 117
imp 28144 89
all 28145
imp 28146 89
= 28143 5
imp 28148 89
all 28149
imp 28150 89
imp 126 28151
imp 28147 28152
* 221 260
s 28154
+ 28155 1
= 28156 17
imp 28157 89
all 28158
imp 28159 89
= 28156 5
imp 28161 89
all 28162
imp 28163 89
imp 113 28164
imp 28160 28165
all 28166
spec 130 25099 4030
spec 28167 5 28168
spec 28153 3133 28169
imp 1603 5256
imp 28171 89
imp 28172 89
imp 253 28173
imp 28174 89
imp 28175 89
imp 237 28176
imp 28177 89
imp 28178 89
all 28179
imp 28180 89
imp 28181 89
all 28182
imp 28183 89
imp 28184 89
all 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
imp 25868 1571
all 28191
all 28192
all 28193
= 1478 25875
imp 28195 89
all 28196
imp 28197 89
+ 25880 267
= 132 28199
imp 28200 89
all 28201
imp 28202 89
imp 28203 89
imp 28198 28204
imp 28205 89
imp 28206 25904
imp 28207 89
imp 28208 89
imp 28194 28209
imp 28210 89
imp 28211 89
imp 253 28212
imp 28213 89
imp 28214 89
imp 237 28215
imp 28216 89
imp 28217 89
all 28218
imp 28219 89
imp 28220 89
all 28221
imp 28222 89
imp 28223 89
all 28224
imp 28225 89
imp 28226 89
all 28227
imp 28228 89
* 132 267
+ 28230 2159
= 17 28231
+ 132 13485
= 1 28233
imp 28234 89
imp 28232 28235
imp 28236 89
imp 28229 28237
imp 28190 28238
* 17 2032
* 1533 5
+ 28240 28241
s 28242
+ 28243 1
= 28244 302
imp 28245 89
all 28246
imp 28247 89
+ 307 28242
= 267 28249
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
imp 28248 28254
imp 28255 89
* 5 2032
+ 17 28257
s 28258
+ 28259 1
= 28260 321
imp 28261 89
all 28262
imp 28263 89
+ 326 28258
= 283 28265
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
imp 28264 28270
imp 28271 89
imp 28272 89
imp 28256 28273
imp 28274 89
imp 292 28275
imp 276 28276
imp 2280 28277
all 28278
all 28279
all 28280
imp 28281 2360
imp 28282 89
imp 28283 89
imp 253 28284
imp 28285 89
imp 28286 89
imp 237 28287
imp 28288 89
imp 28289 89
all 28290
imp 28291 89
imp 28292 89
all 28293
imp 28294 89
imp 28295 89
all 28296
imp 28297 89
imp 28298 89
all 28299
imp 28300 89
imp 25944 28277
all 28302
all 28303
all 28304
imp 28305 25983
imp 28306 89
imp 28307 89
imp 253 28308
imp 28309 89
imp 28310 89
imp 237 28311
imp 28312 89
imp 28313 89
all 28314
imp 28315 89
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
all 28320
imp 28321 89
imp 28322 89
all 28323
imp 28324 89
* 283 295
* 267 132
+ 28326 28327
= 5 28328
+ 283 13586
= 1 28330
imp 28331 89
imp 28329 28332
imp 28333 89
imp 28325 28334
imp 28301 28335
all 28336
imp 5723 2420
imp 28338 89
imp 28339 89
imp 3732 28340
imp 28341 89
imp 28342 89
imp 253 28343
imp 28344 89
imp 28345 89
imp 237 28346
imp 28347 89
imp 28348 89
all 28349
imp 28350 89
imp 28351 89
all 28352
imp 28353 89
imp 28354 89
all 28355
imp 28356 89
imp 28357 89
all 28358
imp 28359 89
= 255 3208
imp 28361 89
all 28362
imp 28363 89
imp 28364 2069
all 28365
all 28366
all 28367
s 2389
* 28369 117
s 28370
= 939 28371
imp 28372 89
all 28373
imp 28374 89
* 1 28371
+ 28376 260
= 132 28377
imp 28378 89
all 28379
imp 28380 89
imp 28381 89
imp 28375 28382
imp 28383 89
* 28369 5
s 28385
= 956 28386
imp 28387 89
all 28388
imp 28389 89
* 1 28386
+ 28391 283
= 17 28392
imp 28393 89
all 28394
imp 28395 89
imp 28396 89
imp 28390 28397
imp 28398 89
imp 28399 89
imp 28384 28400
imp 28401 89
imp 28402 89
imp 28368 28403
imp 28404 89
imp 28405 89
imp 253 28406
imp 28407 89
imp 28408 89
imp 237 28409
imp 28410 89
imp 28411 89
all 28412
imp 28413 89
imp 28414 89
all 28415
imp 28416 89
imp 28417 89
all 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
* 295 17
+ 1005 28424
= 5 28425
+ 260 294
= 1 28427
imp 28428 89
imp 28426 28429
imp 28430 89
imp 28423 28431
imp 28360 28432
all 28433
all 28434
= 255 4785
imp 28436 89
all 28437
imp 28438 89
imp 28439 2319
all 28440
all 28441
all 28442
s 2452
* 28444 117
s 28445
= 939 28446
imp 28447 89
all 28448
imp 28449 89
* 1 28446
+ 28451 260
= 132 28452
imp 28453 89
all 28454
imp 28455 89
imp 28456 89
imp 28450 28457
imp 28458 89
* 28444 5
s 28460
= 956 28461
imp 28462 89
all 28463
imp 28464 89
* 1 28461
+ 28466 283
= 17 28467
imp 28468 89
all 28469
imp 28470 89
imp 28471 89
imp 28465 28472
imp 28473 89
imp 28474 89
imp 28459 28475
imp 28476 89
imp 28477 89
imp 28443 28478
imp 28479 89
imp 28480 89
imp 253 28481
imp 28482 89
imp 28483 89
imp 237 28484
imp 28485 89
imp 28486 89
all 28487
imp 28488 89
imp 28489 89
all 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 28495 89
all 28496
imp 28497 89
* 117 889
* 293 17
+ 28499 28500
= 5 28501
* 17 889
+ 117 28503
= 1 28504
imp 28505 89
imp 28502 28506
imp 28507 89
imp 28498 28508
imp 17854 28509
all 28510
all 28511
all 28512
imp 1203 2724
all 28514
all 28515
all 28516
imp 28517 1494
imp 28518 89
imp 28519 89
imp 253 28520
imp 28521 89
imp 28522 89
imp 237 28523
imp 28524 89
imp 28525 89
all 28526
imp 28527 89
imp 28528 89
all 28529
imp 28530 89
imp 28531 89
all 28532
imp 28533 89
imp 28534 89
all 28535
imp 28536 89
imp 3043 2724
all 28538
all 28539
all 28540
imp 28541 3082
imp 28542 89
imp 28543 89
imp 253 28544
imp 28545 89
imp 28546 89
imp 237 28547
imp 28548 89
imp 28549 89
all 28550
imp 28551 89
imp 28552 89
all 28553
imp 28554 89
imp 28555 89
all 28556
imp 28557 89
imp 28558 89
all 28559
imp 28560 89
* 117 896
* 889 17
+ 28562 28563
= 5 28564
+ 117 1328
= 1 28566
imp 28567 89
imp 28565 28568
imp 28569 89
imp 28561 28570
imp 28537 28571
all 28572
all 28573
all 28574
all 28575
+ 3165 1207
s 28577
+ 28578 1
= 28579 302
imp 28580 89
all 28581
imp 28582 89
+ 307 28577
= 267 28584
imp 28585 89
all 28586
imp 28587 89
imp 28588 89
imp 28583 28589
imp 28590 89
imp 28591 3198
imp 28592 89
imp 292 28593
imp 276 28594
imp 1203 28595
all 28596
all 28597
all 28598
imp 28599 1494
imp 28600 89
imp 28601 89
imp 253 28602
imp 28603 89
imp 28604 89
imp 237 28605
imp 28606 89
imp 28607 89
all 28608
imp 28609 89
imp 28610 89
all 28611
imp 28612 89
imp 28613 89
all 28614
imp 28615 89
imp 28616 89
all 28617
imp 28618 89
imp 3043 28595
all 28620
all 28621
all 28622
imp 28623 3082
imp 28624 89
imp 28625 89
imp 253 28626
imp 28627 89
imp 28628 89
imp 237 28629
imp 28630 89
imp 28631 89
all 28632
imp 28633 89
imp 28634 89
all 28635
imp 28636 89
imp 28637 89
all 28638
imp 28639 89
imp 28640 89
all 28641
imp 28642 89
* 117 894
+ 28644 3104
= 5 28645
+ 117 895
= 1 28647
imp 28648 89
imp 28646 28649
imp 28650 89
imp 28643 28651
imp 28619 28652
all 28653
all 28654
all 28655
all 28656
all 28657
spec 3120 260 4030
spec 28658 283 28659
spec 28576 132 28660
spec 28513 117 28661
spec 28435 17 28662
spec 28337 5 28663
spec 28239 1 28664
mp 1514 28665 4030
mp 3102 28666 4030
mp 3106 4030 4030
intro 28668
intro 28669
mp 3111 28667 28670
intro 28671
dne 28672
subst 1119 5 3105 28673 18906
s 28230
+ 28675 1
= 28676 28231
imp 28677 89
all 28678
imp 28679 89
= 28127 28675
imp 28681 89
all 28682
imp 28683 89
s 28326
= 28143 28685
imp 28686 89
all 28687
imp 28688 89
+ 28685 1
= 28690 5
imp 28691 89
all 28692
imp 28693 89
imp 28694 28151
imp 28689 28695
s 3103
spec 28167 28697 28168
spec 28696 3105 28698
= 26231 28230
imp 28700 89
all 28701
imp 28702 89
+ 28141 1
= 28704 5
imp 28705 89
all 28706
imp 28707 89
= 28143 6
imp 28709 89
all 28710
imp 28711 89
imp 28708 28712
spec 180 3133 4030
spec 28713 3103 28714
= 26231 26230
imp 28716 89
all 28717
imp 28718 89
= 28704 28141
imp 28720 89
all 28721
imp 28722 89
imp 28708 28708
imp 28723 28724
+ 28154 1
= 28726 17
imp 28727 89
all 28728
imp 28729 89
= 28726 5
imp 28731 89
all 28732
imp 28733 89
imp 113 28734
imp 28730 28735
all 28736
spec 130 3133 4030
spec 28737 3133 28738
spec 28725 3103 28739
= 3133 3133
= 26230 1
imp 28742 28708
spec 115 3133 4030
spec 28743 3133 28744
refl 3133
law 28746
mp 28741 28745 28747
mp 28719 28740 28748
+ 28327 1
= 28750 28230
imp 28751 89
all 28752
imp 28753 89
= 26231 28327
imp 28755 89
all 28756
imp 28757 89
= 28704 1006
imp 28759 89
all 28760
imp 28761 89
+ 1006 1
= 28763 5
imp 28764 89
all 28765
imp 28766 89
imp 28767 28708
imp 28762 28768
spec 28737 2159 28738
spec 28769 3103 28770
= 133 132
imp 28772 89
all 28773
imp 28774 89
= 4285 5
imp 28776 89
all 28777
imp 28778 89
= 28704 296
imp 28780 89
all 28781
imp 28782 89
imp 28779 28783
imp 2950 28784
= 222 293
imp 28786 89
all 28787
imp 28788 89
= 25664 7515
imp 28790 89
all 28791
imp 28792 89
imp 113 28793
imp 28789 28794
all 28795
spec 26315 260 26316
spec 28796 117 28797
spec 28785 117 28798
mp 3132 28799 4030
spec 97 117 4030
mp 28775 28800 28801
mp 28758 28771 28802
= 2159 3103
= 28327 1
imp 28805 28767
spec 115 2159 4030
spec 28806 3103 28807
* 1 267
= 2634 28809
spec 66 260 4030
spec 28810 117 28811
mp 28804 28808 28812
mp 28754 28803 28813
mp 28703 28749 28814
mp 28703 28715 28815
mp 28684 28699 28816
+ 28230 51
+ 28818 1
= 28819 28231
imp 28820 89
all 28821
imp 28822 89
= 28676 28818
imp 28824 89
all 28825
imp 28826 89
+ 28326 51
= 28690 28828
imp 28829 89
all 28830
imp 28831 89
+ 28828 1
= 28833 5
imp 28834 89
all 28835
imp 28836 89
imp 28837 28694
imp 28832 28838
s 1005
+ 28840 1
= 28841 17
imp 28842 89
all 28843
imp 28844 89
= 28841 5
imp 28846 89
all 28847
imp 28848 89
imp 113 28849
imp 28845 28850
all 28851
+ 3103 51
spec 130 28697 4030
spec 28852 28853 28854
spec 28839 3105 28855
= 28697 28853
= 28675 1
imp 28858 28694
spec 115 28697 4030
spec 28859 28853 28860
+ 51 3103
= 1 28818
+ 28230 1
+ 1 28230
= 28864 28865
spec 15 3103 4030
spec 28866 51 28867
refl 28853
law 28869
subst 28863 28853 28862 28868 28870
= 28818 1
+ 3103 0
s 28873
+ 28230 0
s 28875
= 28876 198
add0 3103
law 28878
refl 28874
law 28880
subst 28877 28873 3103 28879 28881
addS 3103 0
law 28883
subst 28872 28874 28697 28882 28884
subst 28863 28853 28697 28885 28870
subst 28858 28853 28862 28868 28886
subst 28858 28862 28853 28871 28887
mp 28857 28861 28888
mp 28827 28856 28889
+ 28231 1
= 28891 28231
imp 28892 89
all 28893
imp 28894 89
= 28833 28328
imp 28896 89
all 28897
imp 28898 89
+ 28328 1
= 28900 5
imp 28901 89
all 28902
imp 28903 89
imp 28904 28837
imp 28899 28905
+ 1005 51
+ 28907 1
= 28908 17
imp 28909 89
all 28910
imp 28911 89
= 28908 5
imp 28913 89
all 28914
imp 28915 89
imp 113 28916
imp 28912 28917
all 28918
spec 130 28853 4030
spec 28919 3105 28920
spec 28906 3105 28921
= 238 2159
imp 28923 89
all 28924
imp 28925 89
= 28864 28230
imp 28927 89
all 28928
imp 28929 89
+ 28326 1
= 28931 28326
imp 28932 89
all 28933
imp 28934 89
+ 28326 5
= 28833 28936
imp 28937 89
all 28938
imp 28939 89
imp 382 28940
imp 28935 28941
+ 1005 1
= 28943 1005
imp 28944 89
all 28945
imp 28946 89
+ 1005 17
+ 28948 1
+ 1005 5
= 28949 28950
imp 28951 89
all 28952
imp 28953 89
imp 113 28954
imp 28947 28955
all 28956
* 267 889
+ 28958 1
= 28959 117
imp 28960 89
all 28961
imp 28962 89
+ 28958 17
+ 28964 1
= 28965 140
imp 28966 89
all 28967
imp 28968 89
imp 113 28969
imp 28963 28970
all 28971
all 28972
spec 149 3103 4030
spec 28973 3103 28974
spec 28957 51 28975
spec 28942 3104 28976
spec 97 3103 4030
mp 28930 28977 28978
= 238 2632
imp 28980 89
all 28981
imp 28982 89
imp 382 28983
imp 2895 28984
spec 389 283 4030
spec 28985 17 28986
+ 260 51
= 4500 28988
imp 28989 89
all 28990
imp 28991 89
= 4503 19314
imp 28993 89
all 28994
imp 28995 89
imp 28996 2895
= 4503 18
imp 28998 89
all 28999
imp 29000 89
imp 29001 378
all 29002
spec 171 51 4030
spec 29003 283 29004
spec 28997 51 29005
= 222 28988
imp 29007 89
all 29008
imp 29009 89
= 4500 221
imp 29011 89
all 29012
imp 29013 89
= 4500 5
imp 29015 89
all 29016
imp 29017 89
imp 9037 29018
imp 29014 29019
= 4500 17
imp 29021 89
all 29022
imp 29023 89
imp 113 29018
imp 29024 29025
all 29026
spec 130 4376 4030
spec 29027 221 29028
spec 29020 2184 29029
= 4376 221
imp 4413 29018
spec 115 4376 4030
spec 29032 221 29033
mp 29031 29034 26611
mp 29014 29030 29035
* 267 267
+ 29037 1
= 29038 28988
imp 29039 89
all 29040
imp 29041 89
= 222 29037
imp 29043 89
all 29044
imp 29045 89
* 295 295
= 222 29047
imp 29048 89
all 29049
imp 29050 89
+ 29047 1
= 29052 5
imp 29053 89
all 29054
imp 29055 89
imp 29056 9037
imp 29051 29057
spec 9042 2183 9043
spec 29058 2184 29059
+ 3858 1
= 29061 29037
imp 29062 89
all 29063
imp 29064 89
= 222 3858
imp 29066 89
all 29067
imp 29068 89
= 29061 5
imp 29070 89
all 29071
imp 29072 89
imp 29073 9037
imp 29069 29074
spec 9042 3858 9043
spec 29075 2183 29076
+ 221 221
= 29078 3858
spec 29067 221 4030
= 29078 1
= 1 3858
subst 29082 3858 4444 4564 4561
+ 4376 4376
spec 4502 4376 4508
+ 4376 221
= 29086 4500
refl 29086
law 29088
subst 29087 221 4376 4427 29089
+ 1 221
= 29078 29091
refl 29078
law 29093
subst 29092 221 4376 4427 29094
subst 29081 29086 29084 29090 29095
subst 29081 29084 4444 29085 29096
subst 29081 4444 3858 29083 29097
mp 29079 29080 29098
intro 29099
mp 29069 29077 29100
* 221 221
+ 29102 1
= 29103 29037
imp 29104 89
all 29105
imp 29106 89
= 29061 29102
imp 29108 89
all 29109
imp 29110 89
= 29103 5
imp 29112 89
all 29113
imp 29114 89
imp 29115 29073
imp 29111 29116
= 29061 17
imp 29118 89
all 29119
imp 29120 89
imp 113 29073
imp 29121 29122
all 29123
spec 130 3858 4030
spec 29124 29102 29125
spec 29117 2183 29126
= 3858 29102
imp 4494 29073
spec 115 3858 4030
spec 29129 29102 29130
= 1 29102
= 29102 1
* 4376 4376
= 29134 1
* 51 4376
+ 29136 29136
= 29137 1
+ 4376 29136
= 29139 4500
= 29136 1
* 51 238
+ 26614 55
= 29142 29143
* 51 8
+ 239 55
= 29145 29146
all 29147
spec 74 51 4030
spec 29148 51 29149
spec 29144 51 29150
subst 29141 26615 4376 26628 29151
refl 29139
law 29153
subst 29140 29136 4376 29152 29154
+ 1 29136
= 29137 29156
refl 29137
law 29158
subst 29157 29136 4376 29152 29159
subst 29138 29139 29084 29155 29160
spec 4400 4376 4407
subst 29135 29137 29084 29161 29162
subst 29135 29084 4444 29085 29163
* 4376 221
= 29165 4398
refl 29165
law 29167
subst 29166 221 4376 4427 29168
* 1 221
= 29102 29170
refl 29102
law 29172
subst 29171 221 4376 4427 29173
subst 29133 29165 29134 29169 29174
subst 29133 29134 4444 29164 29175
subst 29132 29102 4444 29176 29173
subst 4494 4444 29102 29177 4564
mp 29128 29131 29178
mp 29111 29127 29179
= 29038 29037
imp 29181 89
all 29182
imp 29183 89
= 29103 29047
imp 29185 89
all 29186
imp 29187 89
imp 29056 29115
imp 29188 29189
= 29103 17
imp 29191 89
all 29192
imp 29193 89
imp 113 29115
imp 29194 29195
all 29196
spec 130 29102 4030
spec 29197 2183 29198
spec 29190 2183 29199
= 29103 296
imp 29201 89
all 29202
imp 29203 89
imp 9037 29204
imp 2950 29205
spec 28796 221 28797
spec 29206 260 29207
mp 3132 29208 4030
mp 3132 29209 4030
mp 29107 29200 29210
= 2183 2183
= 29037 1
imp 29213 29056
spec 115 2183 4030
spec 29214 2183 29215
refl 2183
law 29217
mp 29212 29216 29218
mp 29184 29211 29219
mp 29107 29180 29220
mp 29065 29101 29221
mp 29046 29060 29222
spec 29214 2184 29215
mp 2185 29224 4030
mp 29042 29223 29225
mp 29010 29036 29226
mp 28992 29006 29227
mp 16026 28987 29228
= 4285 117
imp 29230 89
all 29231
imp 29232 89
imp 25213 382
imp 16026 29234
spec 9080 132 9081
spec 29235 17 29236
mp 3491 29237 18770
imp 5240 1634
imp 29239 89
imp 29240 89
imp 1603 29241
imp 29242 89
imp 29243 89
imp 253 29244
imp 29245 89
imp 29246 89
imp 237 29247
imp 29248 89
imp 29249 89
all 29250
imp 29251 89
imp 29252 89
all 29253
imp 29254 89
imp 29255 89
all 29256
imp 29257 89
imp 29258 89
all 29259
imp 29260 89
imp 29261 25213
imp 28281 2610
imp 29263 89
imp 29264 89
imp 253 29265
imp 29266 89
imp 29267 89
imp 237 29268
imp 29269 89
imp 29270 89
all 29271
imp 29272 89
imp 29273 89
all 29274
imp 29275 89
imp 29276 89
all 29277
imp 29278 89
imp 29279 89
all 29280
imp 29281 89
imp 29282 22727
all 29283
imp 893 2069
all 29285
all 29286
all 29287
imp 29288 975
imp 29289 89
imp 29290 89
imp 253 29291
imp 29292 89
imp 29293 89
imp 237 29294
imp 29295 89
imp 29296 89
all 29297
imp 29298 89
imp 29299 89
all 29300
imp 29301 89
imp 29302 89
all 29303
imp 29304 89
imp 29305 89
all 29306
imp 29307 89
imp 29308 126
all 29309
all 29310
+ 2282 897
s 29312
+ 29313 1
= 29314 302
imp 29315 89
all 29316
imp 29317 89
+ 307 29312
= 267 29319
imp 29320 89
all 29321
imp 29322 89
imp 29323 89
imp 29318 29324
imp 29325 89
imp 29326 2315
imp 29327 89
imp 292 29328
imp 276 29329
imp 893 29330
all 29331
all 29332
all 29333
imp 29334 975
imp 29335 89
imp 29336 89
imp 253 29337
imp 29338 89
imp 29339 89
imp 237 29340
imp 29341 89
imp 29342 89
all 29343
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
imp 29354 126
all 29355
all 29356
all 29357
imp 2950 29358
spec 3127 260 4030
spec 29359 283 29360
mp 3132 29361 4030
spec 29311 132 29362
spec 29284 117 29363
spec 29262 17 29364
mp 1514 29365 4030
mp 29233 29238 29366
mp 641 29229 29367
mp 28926 28979 29368
mp 28823 28922 29369
= 3105 3105
= 28231 1
imp 29372 28904
spec 115 3105 4030
spec 29373 3105 29374
refl 3105
law 29376
mp 29371 29375 29377
mp 28895 29370 29378
mp 28823 28890 29379
mp 28680 28817 29380
subst 28151 3105 5 28674 29381
mp 28140 28170 29382
= 5 3133
imp 1516 126
spec 115 5 4030
spec 29385 3133 29386
= 1 26230
subst 29388 3133 5 4030 28747
mp 29384 29387 29389
mp 28136 29383 29390
mp 28131 28132 29391
intro 29392
dne 29393
mp 3139 4030 29394
intro 29395
= 117 51
imp 29397 26497
imp 259 1243
all 29399
all 29400
all 29401
= 1465 224
imp 29403 89
all 29404
imp 29405 89
+ 229 295
= 132 29407
imp 29408 89
all 29409
imp 29410 89
imp 29411 89
imp 29406 29412
imp 29413 89
= 1478 240
imp 29415 89
all 29416
imp 29417 89
+ 245 267
= 17 29419
imp 29420 89
all 29421
imp 29422 89
imp 29423 89
imp 29418 29424
imp 29425 89
imp 29426 89
imp 29414 29427
imp 29428 89
imp 29429 89
imp 29402 29430
imp 29431 89
imp 29432 89
imp 253 29433
imp 29434 89
imp 29435 89
imp 237 29436
imp 29437 89
imp 29438 89
all 29439
imp 29440 89
imp 29441 89
all 29442
imp 29443 89
imp 29444 89
all 29445
imp 29446 89
imp 29447 89
all 29448
imp 29449 89
imp 259 1571
all 29451
all 29452
all 29453
= 2341 224
imp 29455 89
all 29456
imp 29457 89
+ 229 293
= 132 29459
imp 29460 89
all 29461
imp 29462 89
imp 29463 89
imp 29458 29464
imp 29465 89
imp 29466 1394
imp 29467 89
imp 29468 89
imp 29454 29469
imp 29470 89
imp 29471 89
imp 253 29472
imp 29473 89
imp 29474 89
imp 237 29475
imp 29476 89
imp 29477 89
all 29478
imp 29479 89
imp 29480 89
all 29481
imp 29482 89
imp 29483 89
all 29484
imp 29485 89
imp 29486 89
all 29487
imp 29488 89
= 132 51
imp 29490 197
imp 29491 89
imp 29489 29492
imp 259 28277
all 29494
all 29495
all 29496
imp 29497 1397
imp 29498 89
imp 29499 89
imp 253 29500
imp 29501 89
imp 29502 89
imp 237 29503
imp 29504 89
imp 29505 89
all 29506
imp 29507 89
imp 29508 89
all 29509
imp 29510 89
imp 29511 89
all 29512
imp 29513 89
imp 29514 89
all 29515
imp 29516 89
imp 29517 1420
all 29518
+ 2031 1329
s 29520
+ 29521 1
= 29522 302
imp 29523 89
all 29524
imp 29525 89
+ 307 29520
= 267 29527
imp 29528 89
all 29529
imp 29530 89
imp 29531 89
imp 29526 29532
imp 29533 89
imp 29534 2065
imp 29535 89
imp 292 29536
imp 276 29537
imp 259 29538
all 29539
all 29540
all 29541
imp 29542 1397
imp 29543 89
imp 29544 89
imp 253 29545
imp 29546 89
imp 29547 89
imp 237 29548
imp 29549 89
imp 29550 89
all 29551
imp 29552 89
imp 29553 89
all 29554
imp 29555 89
imp 29556 89
all 29557
imp 29558 89
imp 29559 89
all 29560
imp 29561 89
imp 29562 1420
all 29563
all 29564
spec 1424 260 4030
spec 29565 283 29566
spec 29519 117 29567
spec 29493 17 29568
imp 12029 1571
all 29570
all 29571
all 29572
imp 29573 12067
imp 29574 89
imp 29575 89
imp 253 29576
imp 29577 89
imp 29578 89
imp 237 29579
imp 29580 89
imp 29581 89
all 29582
imp 29583 89
imp 29584 89
all 29585
imp 29586 89
imp 29587 89
all 29588
imp 29589 89
imp 29590 89
all 29591
imp 29592 89
subst 29593 132 0 4030 4030
mp 29450 29569 29594
mp 29397 4030 4030
intro 29596
intro 29597
mp 29398 29595 29598
intro 29599
dne 29600
subst 2890 117 51 29601 9103
subst 26604 51 117 29602 26636
subst 1516 3133 221 29603 29389
subst 29372 5 221 29604 28674
+ 28809 2159
= 267 29606
* 51 267
+ 29608 3519
= 267 29609
mp 29398 29595 26583
intro 29611
dne 29612
subst 1099 17 0 29613 26588
* 260 0
+ 29608 29615
= 1 29616
* 283 0
+ 14408 29618
= 29616 1
+ 260 0
add0 260
law 29622
+ 260 29618
+ 267 29615
= 29625 3549
mul0 283
law 29627
refl 29624
law 29629
subst 29626 29618 0 29628 29630
+ 1 29615
= 29616 29632
spec 56 260 4030
refl 29619
law 29635
subst 29633 14408 260 29634 29636
subst 29620 29624 29621 29631 29637
subst 29620 29621 260 29623 29638
subst 29617 29619 260 29639 29636
subst 29610 0 17 29614 29640
subst 29607 51 117 29602 29641
subst 23721 3105 221 29605 29642
mp 3135 4030 29643
mp 3136 29644 4030
intro 29645
mp 3139 4030 29646
intro 29647
mp 3137 29396 29648
intro 29649
dne 29650
intro 29651
intro 29652
intro 29653
intro 29654
intro 29655
gen 29656
gen 29657
gen 29658
gen 29659
gen 29660
gen 29661
gen 29662
mp 3151 28125 29663
intro 29664
imp 1199 1665
all 29666
all 29667
imp 3124 29668
all 29669
imp 1417 102
all 29671
all 29672
ind 3124
spec 102 1 4030
intro 29675
gen 29676
gen 29677
mp 29673 29674 29678
* 17 1206
+ 29680 8204
s 29681
+ 29682 1
= 29683 302
imp 29684 89
all 29685
imp 29686 89
+ 307 29681
= 267 29688
imp 29689 89
all 29690
imp 29691 89
imp 29692 89
imp 29687 29693
imp 29694 89
* 5 1206
+ 17 29696
s 29697
+ 29698 1
= 29699 321
imp 29700 89
all 29701
imp 29702 89
+ 326 29697
= 283 29704
imp 29705 89
all 29706
imp 29707 89
imp 29708 89
imp 29703 29709
imp 29710 89
imp 29711 89
imp 29695 29712
imp 29713 89
imp 292 29714
imp 276 29715
imp 25742 29716
all 29717
all 29718
all 29719
= 1478 25749
imp 29721 89
all 29722
imp 29723 89
+ 25754 267
= 132 29725
imp 29726 89
all 29727
imp 29728 89
imp 29729 89
imp 29724 29730
imp 29731 89
imp 29732 25778
imp 29733 89
imp 29734 89
imp 29720 29735
imp 29736 89
imp 29737 89
imp 253 29738
imp 29739 89
imp 29740 89
imp 237 29741
imp 29742 89
imp 29743 89
all 29744
imp 29745 89
imp 29746 89
all 29747
imp 29748 89
imp 29749 89
all 29750
imp 29751 89
imp 29752 89
all 29753
imp 29754 89
* 5 267
+ 29756 3519
= 132 29757
+ 5 28809
= 17 29759
imp 29760 89
imp 29758 29761
imp 29762 89
imp 29763 89
imp 1657 29764
imp 29765 89
imp 29766 89
all 29767
imp 29768 89
imp 29769 89
all 29770
imp 29771 89
imp 29755 29772
* 5 295
+ 29774 2634
= 117 29775
* 1 295
+ 5 29777
= 17 29778
imp 29779 89
imp 29776 29780
imp 29781 89
imp 29782 89
imp 29282 29783
imp 29784 89
imp 29785 89
all 29786
imp 29787 89
imp 29788 89
all 29789
imp 29790 89
imp 3102 29791
all 29792
imp 1000 1571
all 29794
all 29795
all 29796
imp 29797 1179
imp 29798 89
imp 29799 89
imp 253 29800
imp 29801 89
imp 29802 89
imp 237 29803
imp 29804 89
imp 29805 89
all 29806
imp 29807 89
imp 29808 89
all 29809
imp 29810 89
imp 29811 89
all 29812
imp 29813 89
imp 29814 89
all 29815
imp 29816 89
imp 2073 1282
imp 29818 89
imp 29819 89
imp 253 29820
imp 29821 89
imp 29822 89
imp 237 29823
imp 29824 89
imp 29825 89
all 29826
imp 29827 89
imp 29828 89
all 29829
imp 29830 89
imp 29831 89
all 29832
imp 29833 89
imp 29834 89
all 29835
imp 29836 89
+ 316 4954
= 117 29838
* 1 293
+ 5 29840
= 17 29841
imp 29842 89
imp 29839 29843
imp 29844 89
imp 29845 89
imp 29837 29846
imp 29847 89
imp 29848 89
all 29849
imp 29850 89
imp 29851 89
all 29852
imp 29853 89
imp 29817 29854
all 29855
all 29856
+ 28240 897
s 29858
+ 29859 1
= 29860 302
imp 29861 89
all 29862
imp 29863 89
+ 307 29858
= 267 29865
imp 29866 89
all 29867
imp 29868 89
imp 29869 89
imp 29864 29870
imp 29871 89
imp 29872 28273
imp 29873 89
imp 292 29874
imp 276 29875
imp 1000 29876
all 29877
all 29878
all 29879
imp 29880 1179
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
+ 2282 1207
s 29901
+ 29902 1
= 29903 302
imp 29904 89
all 29905
imp 29906 89
+ 307 29901
= 267 29908
imp 29909 89
all 29910
imp 29911 89
imp 29912 89
imp 29907 29913
imp 29914 89
imp 29915 2315
imp 29916 89
imp 292 29917
imp 276 29918
imp 1203 29919
all 29920
all 29921
all 29922
imp 29923 1282
imp 29924 89
imp 29925 89
imp 253 29926
imp 29927 89
imp 29928 89
imp 237 29929
imp 29930 89
imp 29931 89
all 29932
imp 29933 89
imp 29934 89
all 29935
imp 29936 89
imp 29937 89
all 29938
imp 29939 89
imp 29940 89
all 29941
imp 29942 89
* 5 889
+ 29944 1304
= 117 29945
+ 5 14321
= 17 29947
imp 29948 89
imp 29946 29949
imp 29950 89
imp 29951 89
imp 29943 29952
imp 29953 89
imp 29954 89
all 29955
imp 29956 89
imp 29957 89
all 29958
imp 29959 89
imp 29900 29960
all 29961
all 29962
all 29963
spec 1326 132 4030
spec 29964 117 29965
spec 29857 17 29966
spec 29793 5 29967
spec 29773 1 29968
mp 1199 29969 4030
subst 1099 17 1308 4030 26588
+ 17 29756
= 7 29972
imp 29973 89
all 29974
imp 29975 89
= 956 6
imp 29977 89
all 29978
imp 29979 89
= 939 173
imp 29981 89
all 29982
imp 29983 89
imp 191 18151
imp 29984 29985
imp 113 18169
imp 22401 29987
all 29988
spec 130 707 4030
spec 29989 198 29990
spec 29986 1308 29991
= 939 6
imp 29993 89
all 29994
imp 29995 89
imp 25213 29996
spec 180 132 4030
spec 29997 1 29998
imp 21732 1634
imp 30000 89
imp 30001 89
imp 1603 30002
imp 30003 89
imp 30004 89
imp 253 30005
imp 30006 89
imp 30007 89
imp 237 30008
imp 30009 89
imp 30010 89
all 30011
imp 30012 89
imp 30013 89
all 30014
imp 30015 89
imp 30016 89
all 30017
imp 30018 89
imp 30019 89
all 30020
imp 30021 89
imp 30022 25213
spec 29284 5 4030
spec 30023 1 30024
mp 1302 30025 4030
mp 28779 29999 30026
mp 29980 29992 30027
+ 13490 3517
= 174 30029
imp 30030 89
all 30031
imp 30032 89
imp 29976 89
imp 30033 30034
+ 13591 2632
= 255 30036
imp 30037 89
all 30038
imp 30039 89
+ 117 29774
= 7 30041
imp 30042 89
all 30043
imp 30044 89
imp 30045 89
imp 30040 30046
imp 30047 89
imp 30022 30048
imp 2950 30049
= 174 297
imp 30051 89
all 30052
imp 30053 89
= 7 317
imp 30055 89
all 30056
imp 30057 89
imp 30058 89
imp 30054 30059
imp 30060 89
imp 29282 30061
imp 28789 30062
all 30063
= 222 889
imp 30065 89
all 30066
imp 30067 89
+ 28503 7515
= 174 30069
imp 30070 89
all 30071
imp 30072 89
+ 17 29944
= 7 30074
imp 30075 89
all 30076
imp 30077 89
imp 30078 89
imp 30073 30079
imp 30080 89
imp 29308 30081
imp 30068 30082
all 30083
all 30084
+ 1328 1442
= 174 30086
imp 30087 89
all 30088
imp 30089 89
= 7 1346
imp 30091 89
all 30092
imp 30093 89
imp 30094 89
imp 30090 30095
imp 30096 89
imp 29354 30097
imp 3543 30098
all 30099
all 30100
all 30101
spec 1462 260 4030
spec 30102 283 30103
spec 30085 132 30104
spec 30064 5 30105
spec 30050 1 30106
mp 3132 30107 4030
mp 1302 30108 4030
mp 29976 4030 4030
intro 30110
intro 30111
mp 30035 30109 30112
intro 30113
dne 30114
mp 29976 30028 30115
subst 18151 1308 17 29971 30116
intro 30117
mp 1309 4030 4030
intro 30119
intro 30120
mp 1311 4030 30121
intro 30122
dne 30123
mp 1309 30118 30124
intro 30125
mp 1306 4030 4030
intro 30127
intro 30128
mp 1311 4030 30129
intro 30130
dne 30131
mp 1306 30126 30132
intro 30133
mp 1312 4030 4030
intro 30135
intro 30136
mp 1314 4030 30137
intro 30138
dne 30139
mp 1312 30134 30140
intro 30141
mp 1302 4030 4030
intro 30143
intro 30144
mp 1314 4030 30145
intro 30146
dne 30147
mp 1302 30142 30148
intro 30149
mp 1315 30150 4030
mp 27912 4030 30151
intro 30152
gen 30153
mp 1317 4030 30154
intro 30155
dne 30156
mp 1661 4030 30157
intro 30158
gen 30159
mp 1320 29970 30160
intro 30161
dne 30162
intro 30163
gen 30164
gen 30165
intro 30166
gen 30167
mp 29670 29679 30168
intro 30169
gen 30170
gen 30171
mp 3128 29665 30172
intro 30173
imp 3732 3930
imp 30175 89
imp 30176 89
imp 253 30177
imp 30178 89
imp 30179 89
imp 237 30180
imp 30181 89
imp 30182 89
all 30183
imp 30184 89
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
all 30189
imp 30190 89
imp 30191 89
all 30192
imp 30193 89
= 132 29838
imp 30195 29843
imp 30196 89
imp 30197 89
imp 30194 30198
imp 30199 89
imp 30200 89
all 30201
imp 30202 89
imp 30203 89
all 30204
imp 30205 89
imp 28229 30206
+ 29944 2507
= 117 30208
imp 30209 29949
imp 30210 89
imp 30211 89
imp 2506 30212
imp 30213 89
imp 30214 89
all 30215
imp 30216 89
imp 30217 89
all 30218
imp 30219 89
imp 28325 30220
all 30221
imp 1000 2069
all 30223
all 30224
all 30225
imp 30226 1179
imp 30227 89
imp 30228 89
imp 253 30229
imp 30230 89
imp 30231 89
imp 237 30232
imp 30233 89
imp 30234 89
all 30235
imp 30236 89
imp 30237 89
all 30238
imp 30239 89
imp 30240 89
all 30241
imp 30242 89
imp 30243 89
all 30244
imp 30245 89
imp 28517 1282
imp 30247 89
imp 30248 89
imp 253 30249
imp 30250 89
imp 30251 89
imp 237 30252
imp 30253 89
imp 30254 89
all 30255
imp 30256 89
imp 30257 89
all 30258
imp 30259 89
imp 30260 89
all 30261
imp 30262 89
imp 30263 89
all 30264
imp 30265 89
+ 1345 7545
= 117 30267
+ 5 14326
= 17 30269
imp 30270 89
imp 30268 30271
imp 30272 89
imp 30273 89
imp 30266 30274
imp 30275 89
imp 30276 89
all 30277
imp 30278 89
imp 30279 89
all 30280
imp 30281 89
imp 30246 30282
all 30283
all 30284
imp 1000 29330
all 30286
all 30287
all 30288
imp 30289 1179
imp 30290 89
imp 30291 89
imp 253 30292
imp 30293 89
imp 30294 89
imp 237 30295
imp 30296 89
imp 30297 89
all 30298
imp 30299 89
imp 30300 89
all 30301
imp 30302 89
imp 30303 89
all 30304
imp 30305 89
imp 30306 89
all 30307
imp 30308 89
imp 28599 1282
imp 30310 89
imp 30311 89
imp 253 30312
imp 30313 89
imp 30314 89
imp 237 30315
imp 30316 89
imp 30317 89
all 30318
imp 30319 89
imp 30320 89
all 30321
imp 30322 89
imp 30323 89
all 30324
imp 30325 89
imp 30326 89
all 30327
imp 30328 89
+ 913 1304
= 117 30330
+ 5 4410
= 17 30332
imp 30333 89
imp 30331 30334
imp 30335 89
imp 30336 89
imp 30329 30337
imp 30338 89
imp 30339 89
all 30340
imp 30341 89
imp 30342 89
all 30343
imp 30344 89
imp 30309 30345
all 30346
all 30347
all 30348
spec 1326 260 4030
spec 30349 283 30350
spec 30285 132 30351
spec 30222 5 30352
spec 30207 1 30353
mp 3102 30354 4030
= 5 28233
imp 30356 89
imp 28232 30357
imp 30358 89
= 117 28328
= 17 28330
imp 30361 89
imp 30360 30362
imp 30363 89
+ 29840 296
= 30365 1007
= 5 283
imp 2890 89
imp 30367 30368
imp 3732 2868
imp 30370 89
imp 30371 89
imp 253 30372
imp 30373 89
imp 30374 89
imp 237 30375
imp 30376 89
imp 30377 89
all 30378
imp 30379 89
imp 30380 89
all 30381
imp 30382 89
imp 30383 89
all 30384
imp 30385 89
imp 30386 89
all 30387
imp 30388 89
imp 5723 3927
imp 30390 89
imp 30391 89
imp 3732 30392
imp 30393 89
imp 30394 89
imp 253 30395
imp 30396 89
imp 30397 89
imp 237 30398
imp 30399 89
imp 30400 89
all 30401
imp 30402 89
imp 30403 89
all 30404
imp 30405 89
imp 30406 89
all 30407
imp 30408 89
imp 30409 89
all 30410
imp 30411 89
= 17 260
imp 30413 192
imp 30414 89
imp 30412 30415
imp 30389 30416
imp 2506 1519
imp 17854 30418
all 30419
imp 17866 8302
imp 30421 89
imp 30422 89
imp 2728 30423
imp 30424 89
imp 30425 89
imp 253 30426
imp 30427 89
imp 30428 89
imp 237 30429
imp 30430 89
imp 30431 89
all 30432
imp 30433 89
imp 30434 89
all 30435
imp 30436 89
imp 30437 89
all 30438
imp 30439 89
imp 30440 89
all 30441
imp 30442 89
imp 2728 17643
imp 30444 89
imp 30445 89
imp 253 30446
imp 30447 89
imp 30448 89
imp 237 30449
imp 30450 89
imp 30451 89
all 30452
imp 30453 89
imp 30454 89
all 30455
imp 30456 89
imp 30457 89
all 30458
imp 30459 89
imp 30460 89
all 30461
imp 30462 89
= 132 5
imp 30464 1517
imp 30465 89
imp 30463 30466
imp 30443 30467
all 30468
all 30469
imp 9466 1519
imp 15932 30471
all 30472
all 30473
all 30474
imp 1203 4080
all 30476
all 30477
all 30478
imp 30479 1494
imp 30480 89
imp 30481 89
imp 253 30482
imp 30483 89
imp 30484 89
imp 237 30485
imp 30486 89
imp 30487 89
all 30488
imp 30489 89
imp 30490 89
all 30491
imp 30492 89
imp 30493 89
all 30494
imp 30495 89
imp 30496 89
all 30497
imp 30498 89
imp 30479 1282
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
imp 30519 1519
imp 30499 30520
all 30521
all 30522
all 30523
all 30524
+ 4111 1207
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
imp 30540 4144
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
spec 1527 295 4030
spec 30595 267 30596
spec 30525 260 30597
spec 30475 5 30598
spec 30470 1 30599
spec 30420 283 30600
spec 30417 132 30601
mp 29282 30602 4030
mp 28301 30603 4030
mp 30367 4030 4030
intro 30605
intro 30606
mp 30369 30604 30607
intro 30608
dne 30609
subst 1119 5 283 30610 18906
+ 1005 4954
= 30612 1007
mp 2890 4030 4030
intro 30614
intro 30615
mp 30369 30604 30616
intro 30617
dne 30618
subst 18795 1 132 30619 18804
refl 28328
law 30621
subst 30613 132 1 30620 30622
subst 30366 283 5 30611 30623
subst 17931 29775 28328 30624 4030
mp 30360 4030 30625
+ 1 316
= 30627 1027
+ 260 29840
= 30629 1027
refl 28330
law 30631
subst 30630 132 1 30620 30632
subst 30628 283 5 30611 30633
subst 17904 29778 28330 30634 4030
mp 30361 30626 30635
intro 30636
intro 30637
mp 29779 4030 4030
intro 30639
intro 30640
mp 29781 4030 30641
intro 30642
dne 30643
mp 29779 30638 30644
intro 30645
mp 29776 4030 4030
intro 30647
intro 30648
mp 29781 4030 30649
intro 30650
dne 30651
mp 29776 30646 30652
intro 30653
mp 29782 4030 4030
intro 30655
intro 30656
mp 29784 4030 30657
intro 30658
dne 30659
mp 29782 30654 30660
intro 30661
mp 29282 4030 4030
intro 30663
intro 30664
mp 29784 4030 30665
intro 30666
dne 30667
mp 29282 30662 30668
intro 30669
mp 29785 30670 4030
mp 30364 4030 30671
intro 30672
gen 30673
mp 29787 4030 30674
intro 30675
dne 30676
mp 30359 4030 30677
intro 30678
gen 30679
mp 29790 30355 30680
intro 30681
dne 30682
intro 30683
intro 30684
gen 30685
gen 30686
gen 30687
gen 30688
gen 30689
gen 30690
gen 30691
mp 3121 30174 30692
intro 30693
= 283 132
imp 30695 89
= 133 707
imp 30697 89
all 30698
imp 30699 89
= 4285 709
imp 30701 89
all 30702
imp 30703 89
imp 18137 28779
imp 30704 30705
imp 113 25213
imp 7067 30707
all 30708
spec 130 117 4030
spec 30709 254 30710
spec 30706 5 30711
spec 107 117 4030
mp 30700 30712 30713
= 2341 2327
imp 30715 89
all 30716
imp 30717 89
+ 2332 293
= 132 30719
imp 30720 89
all 30721
imp 30722 89
imp 30723 89
imp 30718 30724
imp 30725 89
= 1465 2343
imp 30727 89
all 30728
imp 30729 89
+ 2348 295
= 17 30731
imp 30732 89
all 30733
imp 30734 89
imp 30735 89
imp 30730 30736
imp 30737 89
imp 30738 89
imp 30726 30739
imp 30740 89
imp 30741 89
imp 28281 30742
imp 30743 89
imp 30744 89
imp 253 30745
imp 30746 89
imp 30747 89
imp 237 30748
imp 30749 89
imp 30750 89
all 30751
imp 30752 89
imp 30753 89
all 30754
imp 30755 89
imp 30756 89
all 30757
imp 30758 89
imp 30759 89
all 30760
imp 30761 89
imp 1599 28277
all 30763
all 30764
all 30765
imp 30766 30002
imp 30767 89
imp 30768 89
imp 253 30769
imp 30770 89
imp 30771 89
imp 237 30772
imp 30773 89
imp 30774 89
all 30775
imp 30776 89
imp 30777 89
all 30778
imp 30779 89
imp 30780 89
all 30781
imp 30782 89
imp 30783 89
all 30784
imp 30785 89
imp 27912 22311
imp 30787 89
imp 30786 30788
imp 30762 30789
imp 19279 30790
imp 3756 2610
imp 30792 89
imp 30793 89
imp 253 30794
imp 30795 89
imp 30796 89
imp 237 30797
imp 30798 89
imp 30799 89
all 30800
imp 30801 89
imp 30802 89
all 30803
imp 30804 89
imp 30805 89
all 30806
imp 30807 89
imp 30808 89
all 30809
imp 30810 89
imp 18139 89
imp 30811 30812
imp 3752 30813
imp 18410 30814
all 30815
imp 9231 3343
imp 30817 89
imp 30818 89
imp 2451 30819
imp 30820 89
imp 30821 89
imp 253 30822
imp 30823 89
imp 30824 89
imp 237 30825
imp 30826 89
imp 30827 89
all 30828
imp 30829 89
imp 30830 89
all 30831
imp 30832 89
imp 30833 89
all 30834
imp 30835 89
imp 30836 89
all 30837
imp 30838 89
imp 2388 3930
imp 30840 89
imp 30841 89
imp 253 30842
imp 30843 89
imp 30844 89
imp 237 30845
imp 30846 89
imp 30847 89
all 30848
imp 30849 89
imp 30850 89
all 30851
imp 30852 89
imp 30853 89
all 30854
imp 30855 89
imp 30856 89
all 30857
imp 30858 89
imp 22401 1666
imp 30860 89
imp 30859 30861
imp 30839 30862
imp 18414 30863
all 30864
all 30865
imp 2728 8305
imp 30867 89
imp 30868 89
imp 253 30869
imp 30870 89
imp 30871 89
imp 237 30872
imp 30873 89
imp 30874 89
all 30875
imp 30876 89
imp 30877 89
all 30878
imp 30879 89
imp 30880 89
all 30881
imp 30882 89
imp 30883 89
all 30884
imp 30885 89
imp 2788 2486
imp 30887 89
imp 30888 89
imp 253 30889
imp 30890 89
imp 30891 89
imp 237 30892
imp 30893 89
imp 30894 89
all 30895
imp 30896 89
imp 30897 89
all 30898
imp 30899 89
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
imp 30906 1668
imp 30886 30907
imp 2679 30908
all 30909
all 30910
all 30911
= 956 889
imp 30913 89
all 30914
imp 30915 89
imp 1203 3202
all 30917
all 30918
all 30919
imp 30920 1494
imp 30921 89
imp 30922 89
imp 253 30923
imp 30924 89
imp 30925 89
imp 237 30926
imp 30927 89
imp 30928 89
all 30929
imp 30930 89
imp 30931 89
all 30932
imp 30933 89
imp 30934 89
all 30935
imp 30936 89
imp 30937 89
all 30938
imp 30939 89
imp 17663 1668
imp 30940 30941
imp 30916 30942
all 30943
all 30944
all 30945
all 30946
imp 1599 4080
all 30948
all 30949
all 30950
imp 30951 1637
imp 30952 89
imp 30953 89
imp 253 30954
imp 30955 89
imp 30956 89
imp 237 30957
imp 30958 89
imp 30959 89
all 30960
imp 30961 89
imp 30962 89
all 30963
imp 30964 89
imp 30965 89
all 30966
imp 30967 89
imp 30968 89
all 30969
imp 30970 89
imp 30971 1668
imp 30499 30972
imp 1532 30973
all 30974
all 30975
all 30976
all 30977
all 30978
+ 4111 1535
s 30980
+ 30981 1
= 30982 302
imp 30983 89
all 30984
imp 30985 89
+ 307 30980
= 267 30987
imp 30988 89
all 30989
imp 30990 89
imp 30991 89
imp 30986 30992
imp 30993 89
imp 30994 4144
imp 30995 89
imp 292 30996
imp 276 30997
imp 1203 30998
all 30999
all 31000
all 31001
imp 31002 1494
imp 31003 89
imp 31004 89
imp 253 31005
imp 31006 89
imp 31007 89
imp 237 31008
imp 31009 89
imp 31010 89
all 31011
imp 31012 89
imp 31013 89
all 31014
imp 31015 89
imp 31016 89
all 31017
imp 31018 89
imp 31019 89
all 31020
imp 31021 89
imp 1599 30998
all 31023
all 31024
all 31025
imp 31026 1637
imp 31027 89
imp 31028 89
imp 253 31029
imp 31030 89
imp 31031 89
imp 237 31032
imp 31033 89
imp 31034 89
all 31035
imp 31036 89
imp 31037 89
all 31038
imp 31039 89
imp 31040 89
all 31041
imp 31042 89
imp 31043 89
all 31044
imp 31045 89
imp 31046 1668
imp 31022 31047
imp 1532 31048
all 31049
all 31050
all 31051
all 31052
all 31053
all 31054
imp 28789 31055
spec 1679 267 4030
spec 31056 260 31057
mp 2950 31058 4030
spec 30979 132 31059
spec 30947 283 31060
spec 30912 117 31061
spec 30866 17 31062
spec 30816 5 31063
spec 30791 1 31064
imp 17740 89
imp 31066 18169
imp 22727 31067
spec 215 283 4030
spec 31068 132 31069
mp 2955 31070 4030
mp 30696 31071 4030
mp 19163 31065 31072
mp 3003 31073 4030
mp 3023 31074 4030
mp 1661 4030 4030
intro 31076
intro 31077
mp 1667 31075 31078
intro 31079
dne 31080
mp 1661 30714 31081
mp 3027 4030 31082
intro 31083
imp 17931 28779
spec 115 117 4030
spec 31085 5 31086
imp 30766 5256
imp 31088 89
imp 31089 89
imp 253 31090
imp 31091 89
imp 31092 89
imp 237 31093
imp 31094 89
imp 31095 89
all 31096
imp 31097 89
imp 31098 89
all 31099
imp 31100 89
imp 31101 89
all 31102
imp 31103 89
imp 31104 89
all 31105
imp 31106 89
imp 30786 17907
imp 31107 31108
imp 3756 2360
imp 31110 89
imp 31111 89
imp 253 31112
imp 31113 89
imp 31114 89
imp 237 31115
imp 31116 89
imp 31117 89
all 31118
imp 31119 89
imp 31120 89
all 31121
imp 31122 89
imp 31123 89
all 31124
imp 31125 89
imp 31126 89
all 31127
imp 31128 89
imp 30811 17934
imp 31129 31130
all 31131
imp 2388 28340
imp 31133 89
imp 31134 89
imp 253 31135
imp 31136 89
imp 31137 89
imp 237 31138
imp 31139 89
imp 31140 89
all 31141
imp 31142 89
imp 31143 89
all 31144
imp 31145 89
imp 31146 89
all 31147
imp 31148 89
imp 31149 89
all 31150
imp 31151 89
imp 30859 17963
imp 31152 31153
all 31154
all 31155
imp 30906 1519
imp 3902 31157
all 31158
all 31159
all 31160
imp 30920 1282
imp 31162 89
imp 31163 89
imp 253 31164
imp 31165 89
imp 31166 89
imp 237 31167
imp 31168 89
imp 31169 89
all 31170
imp 31171 89
imp 31172 89
all 31173
imp 31174 89
imp 31175 89
all 31176
imp 31177 89
imp 31178 89
all 31179
imp 31180 89
imp 31181 1519
imp 30940 31182
all 31183
all 31184
all 31185
all 31186
+ 4043 1207
s 31188
+ 31189 1
= 31190 302
imp 31191 89
all 31192
imp 31193 89
+ 307 31188
= 267 31195
imp 31196 89
all 31197
imp 31198 89
imp 31199 89
imp 31194 31200
imp 31201 89
imp 31202 4076
imp 31203 89
imp 292 31204
imp 276 31205
imp 1203 31206
all 31207
all 31208
all 31209
imp 31210 1494
imp 31211 89
imp 31212 89
imp 253 31213
imp 31214 89
imp 31215 89
imp 237 31216
imp 31217 89
imp 31218 89
all 31219
imp 31220 89
imp 31221 89
all 31222
imp 31223 89
imp 31224 89
all 31225
imp 31226 89
imp 31227 89
all 31228
imp 31229 89
imp 31210 1282
imp 31231 89
imp 31232 89
imp 253 31233
imp 31234 89
imp 31235 89
imp 237 31236
imp 31237 89
imp 31238 89
all 31239
imp 31240 89
imp 31241 89
all 31242
imp 31243 89
imp 31244 89
all 31245
imp 31246 89
imp 31247 89
all 31248
imp 31249 89
imp 31250 1519
imp 31230 31251
all 31252
all 31253
all 31254
all 31255
all 31256
spec 1527 267 4030
spec 31257 260 31258
spec 31187 132 31259
spec 31161 117 31260
spec 31156 17 31261
spec 31132 5 31262
spec 31109 1 31263
imp 12029 28277
all 31265
all 31266
all 31267
imp 31268 12067
imp 31269 89
imp 31270 89
imp 253 31271
imp 31272 89
imp 31273 89
imp 237 31274
imp 31275 89
imp 31276 89
all 31277
imp 31278 89
imp 31279 89
all 31280
imp 31281 89
imp 31282 89
all 31283
imp 31284 89
imp 31285 89
all 31286
imp 31287 89
subst 31288 283 132 4030 4030
mp 1595 31264 31289
mp 3023 31290 4030
mp 1518 31291 18125
intro 31292
dne 31293
mp 1515 31087 31294
mp 3027 4030 31295
intro 31296
mp 30696 31084 31297
intro 31298
dne 31299
intro 31300
intro 31301
intro 31302
intro 31303
gen 31304
gen 31305
gen 31306
gen 31307
gen 31308
gen 31309
gen 31310
gen 31311
mp 3039 30694 31312
intro 31313
* 17 0
+ 5 31315
+ 5 70
= 31316 31317
imp 31318 89
all 31319
imp 31320 89
spec 2942 0 4030
* 5 0
+ 1 31323
= 31324 31324
spec 31319 0 4030
refl 31324
law 31327
mp 31325 31326 31328
intro 31329
mp 31321 31322 31330
intro 31331
gen 31332
gen 31333
mp 2946 31314 31334
intro 31335
imp 209 89
spec 705 1 4030
spec 704 5 31338
mp 31337 31339 4030
mp 191 4030 31340
intro 31341
dne 31342
intro 31343
gen 31344
gen 31345
mp 2936 31336 31346
intro 31347
= 118 267
imp 31349 89
all 31350
= 255 267
imp 31352 89
all 31353
imp 31354 89
= 118 254
imp 31356 89
all 31357
imp 31358 89
imp 22310 769
imp 30700 31360
imp 113 28779
imp 4289 31362
all 31363
spec 130 17 4030
spec 31364 173 31365
spec 31361 260 31366
spec 107 17 4030
mp 31359 31367 31368
imp 816 89
imp 31355 31370
= 2341 896
imp 31372 89
all 31373
imp 31374 89
imp 3223 9443
imp 31376 89
imp 31377 89
imp 3206 31378
imp 31379 89
imp 31380 89
imp 253 31381
imp 31382 89
imp 31383 89
imp 237 31384
imp 31385 89
imp 31386 89
all 31387
imp 31388 89
imp 31389 89
all 31390
imp 31391 89
imp 31392 89
all 31393
imp 31394 89
imp 31395 89
all 31396
imp 31397 89
= 708 295
imp 31399 89
all 31400
imp 31401 89
imp 31402 1666
imp 31403 89
imp 31398 31404
imp 3366 31405
imp 31375 31406
= 2324 894
imp 31408 89
all 31409
imp 31410 89
imp 22312 89
imp 9608 31412
imp 26801 31413
imp 31411 31414
all 31415
= 2729 1206
imp 31417 89
all 31418
imp 31419 89
imp 6437 8438
imp 31421 89
imp 31422 89
imp 7611 31423
imp 31424 89
imp 31425 89
imp 253 31426
imp 31427 89
imp 31428 89
imp 237 31429
imp 31430 89
imp 31431 89
all 31432
imp 31433 89
imp 31434 89
all 31435
imp 31436 89
imp 31437 89
all 31438
imp 31439 89
imp 31440 89
all 31441
imp 31442 89
imp 17728 1666
imp 31444 89
imp 9667 31445
imp 31443 31446
imp 31420 31447
all 31448
all 31449
= 3207 1204
imp 31451 89
all 31452
imp 31453 89
imp 15599 18206
imp 31454 31455
all 31456
all 31457
all 31458
imp 5392 1668
imp 13702 31460
imp 27735 31461
all 31462
all 31463
all 31464
all 31465
imp 1599 5479
all 31467
all 31468
all 31469
imp 31470 1637
imp 31471 89
imp 31472 89
imp 253 31473
imp 31474 89
imp 31475 89
imp 237 31476
imp 31477 89
imp 31478 89
all 31479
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
imp 31490 1668
imp 13866 31491
imp 1532 31492
all 31493
all 31494
all 31495
all 31496
all 31497
+ 5670 1535
s 31499
+ 31500 1
= 31501 302
imp 31502 89
all 31503
imp 31504 89
+ 307 31499
= 267 31506
imp 31507 89
all 31508
imp 31509 89
imp 31510 89
imp 31505 31511
imp 31512 89
imp 31513 5703
imp 31514 89
imp 292 31515
imp 276 31516
imp 1203 31517
all 31518
all 31519
all 31520
imp 31521 1494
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
imp 1599 31517
all 31542
all 31543
all 31544
imp 31545 1637
imp 31546 89
imp 31547 89
imp 253 31548
imp 31549 89
imp 31550 89
imp 237 31551
imp 31552 89
imp 31553 89
all 31554
imp 31555 89
imp 31556 89
all 31557
imp 31558 89
imp 31559 89
all 31560
imp 31561 89
imp 31562 89
all 31563
imp 31564 89
imp 31565 1668
imp 31541 31566
imp 1532 31567
all 31568
all 31569
all 31570
all 31571
all 31572
all 31573
imp 3155 31574
spec 1679 896 4030
spec 31575 889 31576
mp 2672 31577 4030
spec 31498 293 31578
spec 31466 267 31579
spec 31459 17 31580
spec 31450 5 31581
spec 31416 260 31582
spec 31407 283 31583
= 12188 9144
imp 31585 19551
imp 3159 31586
= 3207 17
imp 31588 89
all 31589
imp 31590 89
= 13 4292
imp 31592 19708
imp 31591 31593
all 31594
spec 1702 293 4030
spec 31595 295 31596
spec 31587 267 31597
mp 2679 31598 4030
mp 2681 31599 4030
mp 21381 31584 31600
mp 2888 31601 4030
mp 2784 31602 4030
mp 31355 4030 4030
intro 31604
intro 31605
mp 31371 31603 31606
intro 31607
dne 31608
mp 31355 31369 31609
= 1832 267
= 9009 295
imp 3564 30367
= 17523 260
imp 31614 89
all 31615
imp 31616 89
imp 31617 89
imp 17522 31618
imp 31619 89
imp 3981 31620
imp 31621 89
imp 31613 31622
imp 31623 89
imp 5916 15859
= 23912 267
imp 31626 89
all 31627
imp 31628 89
imp 31629 89
imp 23911 31630
imp 31631 89
imp 3427 31632
imp 31633 89
imp 31625 31634
imp 31635 89
imp 31636 18795
+ 267 7515
= 31638 7526
imp 31639 89
all 31640
imp 31641 89
imp 31642 89
all 31643
imp 31644 89
= 28054 1955
imp 31646 89
all 31647
imp 31648 89
imp 31649 89
all 31650
imp 31651 89
imp 15885 1119
all 31653
imp 191 31654
imp 31652 31655
spec 28091 1 28092
spec 31656 267 31657
+ 10655 7515
+ 7743 2507
= 31659 31660
imp 31661 89
all 31662
imp 31663 89
imp 31664 89
all 31665
imp 31666 89
+ 10547 1329
+ 1805 7545
= 31668 31669
imp 31670 89
all 31671
imp 31672 89
imp 31673 89
all 31674
imp 31675 89
+ 295 1329
= 31677 7546
imp 31678 89
all 31679
imp 31680 89
imp 31681 89
all 31682
imp 31683 89
imp 31676 31684
+ 4348 897
= 31686 10568
imp 31687 89
all 31688
imp 31689 89
imp 31690 89
all 31691
imp 31692 89
+ 293 897
= 31694 10577
imp 31695 89
all 31696
imp 31697 89
imp 31698 89
all 31699
imp 31700 89
imp 31693 31701
all 31702
spec 10607 283 10608
spec 31703 1 31704
spec 31685 117 31705
= 10612 31660
imp 31707 89
all 31708
imp 31709 89
imp 31710 89
all 31711
imp 31712 89
= 31659 10620
imp 31714 89
all 31715
imp 31716 89
imp 31717 89
all 31718
imp 31719 89
+ 24752 1329
= 31721 10630
imp 31722 89
all 31723
imp 31724 89
imp 31725 89
all 31726
imp 31727 89
= 31721 7555
imp 31729 89
all 31730
imp 31731 89
imp 31732 89
all 31733
imp 31734 89
imp 10645 31735
imp 31728 31736
+ 293 267
+ 31738 897
= 31739 10577
imp 31740 89
all 31741
imp 31742 89
imp 31743 89
all 31744
imp 31745 89
= 31739 10664
imp 31747 89
all 31748
imp 31749 89
imp 31750 89
all 31751
imp 31752 89
imp 10671 31753
imp 31746 31754
all 31755
spec 10700 10534 10701
spec 31756 0 31757
spec 31737 7632 31758
+ 293 295
= 31760 9144
+ 889 293
= 31762 4292
imp 27614 31728
imp 26801 31764
imp 26733 31765
imp 31763 31766
imp 9484 31767
= 12135 2186
+ 117 267
+ 31770 897
= 31771 11113
imp 31772 89
all 31773
imp 31774 89
imp 31775 89
all 31776
imp 31777 89
imp 27644 31778
imp 26867 31779
imp 26827 31780
imp 31769 31781
imp 4932 31782
all 31783
= 12137 4269
+ 117 295
+ 31786 8204
= 31787 11279
imp 31788 89
all 31789
imp 31790 89
imp 31791 89
all 31792
imp 31793 89
imp 27694 31794
imp 26930 31795
imp 26910 31796
imp 31785 31797
imp 4943 31798
all 31799
all 31800
+ 1206 894
= 31802 4599
imp 27725 11439
imp 15666 31804
imp 26986 31805
imp 31803 31806
imp 5152 31807
all 31808
all 31809
all 31810
+ 1204 1206
= 31812 3777
imp 27007 16691
imp 31814 89
imp 31815 89
imp 5564 31816
imp 31817 89
imp 31818 89
imp 253 31819
imp 31820 89
imp 31821 89
imp 237 31822
imp 31823 89
imp 31824 89
all 31825
imp 31826 89
imp 31827 89
all 31828
imp 31829 89
imp 31830 89
all 31831
imp 31832 89
imp 31833 89
all 31834
imp 31835 89
imp 27755 11593
imp 27086 31837
imp 31836 31838
imp 31813 31839
imp 5410 31840
all 31841
all 31842
all 31843
all 31844
+ 1533 1204
= 31846 5411
imp 5819 16850
imp 31848 89
imp 31849 89
imp 253 31850
imp 31851 89
imp 31852 89
imp 237 31853
imp 31854 89
imp 31855 89
all 31856
imp 31857 89
imp 31858 89
all 31859
imp 31860 89
imp 31861 89
all 31862
imp 31863 89
imp 31864 89
all 31865
imp 31866 89
imp 5763 5599
imp 31868 89
imp 31869 89
imp 253 31870
imp 31871 89
imp 31872 89
imp 237 31873
imp 31874 89
imp 31875 89
all 31876
imp 31877 89
imp 31878 89
all 31879
imp 31880 89
imp 31881 89
all 31882
imp 31883 89
imp 31884 89
all 31885
imp 31886 89
imp 31887 2642
imp 27136 31888
imp 31867 31889
imp 31847 31890
imp 5638 31891
all 31892
all 31893
all 31894
all 31895
all 31896
+ 260 1533
= 31898 5639
imp 10101 2610
imp 31900 89
imp 31901 89
imp 253 31902
imp 31903 89
imp 31904 89
imp 237 31905
imp 31906 89
imp 31907 89
all 31908
imp 31909 89
imp 31910 89
all 31911
imp 31912 89
imp 31913 89
all 31914
imp 31915 89
imp 31916 89
all 31917
imp 31918 89
imp 31919 2642
imp 23170 31920
imp 11636 31921
imp 31899 31922
imp 5894 31923
all 31924
all 31925
all 31926
all 31927
all 31928
all 31929
= 2275 5896
imp 19679 2423
imp 31932 89
imp 31933 89
imp 253 31934
imp 31935 89
imp 31936 89
imp 237 31937
imp 31938 89
imp 31939 89
all 31940
imp 31941 89
imp 31942 89
all 31943
imp 31944 89
imp 31945 89
all 31946
imp 31947 89
imp 31948 89
all 31949
imp 31950 89
imp 31951 12717
imp 8277 31952
imp 31931 31953
imp 6141 31954
all 31955
all 31956
all 31957
all 31958
all 31959
all 31960
all 31961
imp 17031 2562
imp 31963 89
imp 31964 89
imp 253 31965
imp 31966 89
imp 31967 89
imp 237 31968
imp 31969 89
imp 31970 89
all 31971
imp 31972 89
imp 31973 89
all 31974
imp 31975 89
imp 31976 89
all 31977
imp 31978 89
imp 31979 89
all 31980
imp 31981 89
imp 31982 12770
imp 2534 31983
imp 6364 31984
all 31985
all 31986
all 31987
all 31988
all 31989
all 31990
all 31991
all 31992
= 6581 2273
+ 6598 2283
s 31995
+ 31996 1
= 31997 302
imp 31998 89
all 31999
imp 32000 89
+ 307 31995
= 267 32002
imp 32003 89
all 32004
imp 32005 89
imp 32006 89
imp 32001 32007
imp 32008 89
imp 32009 6631
imp 32010 89
imp 292 32011
imp 276 32012
imp 2447 32013
all 32014
all 32015
all 32016
imp 32017 2562
imp 32018 89
imp 32019 89
imp 253 32020
imp 32021 89
imp 32022 89
imp 237 32023
imp 32024 89
imp 32025 89
all 32026
imp 32027 89
imp 32028 89
all 32029
imp 32030 89
imp 32031 89
all 32032
imp 32033 89
imp 32034 89
all 32035
imp 32036 89
imp 2384 32013
all 32038
all 32039
all 32040
imp 32041 2423
imp 32042 89
imp 32043 89
imp 253 32044
imp 32045 89
imp 32046 89
imp 237 32047
imp 32048 89
imp 32049 89
all 32050
imp 32051 89
imp 32052 89
all 32053
imp 32054 89
imp 32055 89
all 32056
imp 32057 89
imp 32058 89
all 32059
imp 32060 89
imp 2280 32013
all 32062
all 32063
all 32064
imp 32065 2610
imp 32066 89
imp 32067 89
imp 253 32068
imp 32069 89
imp 32070 89
imp 237 32071
imp 32072 89
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
all 32077
imp 32078 89
imp 32079 89
all 32080
imp 32081 89
imp 32082 89
all 32083
imp 32084 89
imp 32085 2642
imp 32061 32086
imp 32037 32087
imp 2534 32088
imp 31994 32089
all 32090
all 32091
all 32092
all 32093
all 32094
all 32095
all 32096
all 32097
all 32098
spec 2657 894 4030
spec 32099 896 32100
spec 31993 889 32101
spec 31962 295 32102
spec 31930 293 32103
spec 31897 267 32104
spec 31845 260 32105
spec 31811 117 32106
spec 31801 17 32107
spec 31784 283 32108
spec 31768 132 32109
mp 3423 32110 4030
= 31762 1
spec 4573 295 4574
subst 32112 4251 9144 4030 32113
mp 31761 32111 32114
mp 3262 32115 4030
mp 3366 32116 4030
mp 3314 32117 4030
mp 31720 31759 32118
+ 7743 7515
= 32120 10620
imp 32121 89
all 32122
imp 32123 89
imp 32124 89
all 32125
imp 32126 89
+ 7863 1329
= 32128 7555
imp 32129 89
all 32130
imp 32131 89
imp 32132 89
all 32133
imp 32134 89
+ 7863 7545
= 12280 32136
imp 32137 89
all 32138
imp 32139 89
imp 32140 89
all 32141
imp 32142 89
imp 32135 32143
spec 12299 7632 12300
spec 32144 0 32145
subst 9008 118 267 4030 9014
subst 10438 118 7632 9012 32147
spec 2667 267 4030
subst 12311 267 7632 32148 32149
mp 32127 32146 32150
mp 31713 32119 32151
mp 31667 31706 32152
mp 31645 31658 32153
spec 3 1 4030
s 24721
+ 32156 1
= 32157 5
imp 32158 89
all 32159
imp 32160 89
= 32157 623
imp 32162 89
all 32163
imp 32164 89
imp 113 32165
imp 3491 32166
= 32157 7058
imp 32168 89
all 32169
imp 32170 89
imp 113 32171
imp 16026 32172
all 32173
= 32157 140
imp 32175 89
all 32176
imp 32177 89
imp 113 32178
imp 641 32179
all 32180
all 32181
spec 1695 0 4030
spec 32182 117 32183
spec 32174 1 32184
spec 32167 1 32185
imp 27937 3491
imp 27962 378
all 32188
imp 19012 378
all 32190
all 32191
+ 5187 897
s 32193
+ 32194 1
= 32195 302
imp 32196 89
all 32197
imp 32198 89
+ 307 32193
= 267 32200
imp 32201 89
all 32202
imp 32203 89
imp 32204 89
imp 32199 32205
imp 32206 89
imp 32207 5220
imp 32208 89
imp 292 32209
imp 276 32210
imp 893 32211
all 32212
all 32213
all 32214
imp 32215 975
imp 32216 89
imp 32217 89
imp 253 32218
imp 32219 89
imp 32220 89
imp 237 32221
imp 32222 89
imp 32223 89
all 32224
imp 32225 89
imp 32226 89
all 32227
imp 32228 89
imp 32229 89
all 32230
imp 32231 89
imp 32232 89
all 32233
imp 32234 89
imp 32235 378
all 32236
all 32237
all 32238
imp 9481 32239
spec 1435 894 4030
spec 32240 896 32241
mp 3155 32242 4030
spec 32192 295 32243
spec 32189 117 32244
spec 32187 17 32245
mp 3366 32246 4030
mp 511 32186 32247
spec 97 1 4030
mp 97 32248 32249
subst 32161 118 267 4030 32250
subst 23911 2 1 32155 32251
mp 17539 32154 32252
spec 31637 5 32253
mp 31624 32254 4030
subst 1119 5 1 32255 18906
subst 9007 118 267 4030 9015
subst 31612 1 5 32256 32257
mp 31611 4030 32258
intro 32259
gen 32260
mp 31351 31610 32261
intro 32262
dne 32263
intro 32264
intro 32265
intro 32266
intro 32267
intro 32268
intro 32269
intro 32270
intro 32271
gen 32272
gen 32273
gen 32274
gen 32275
gen 32276
gen 32277
gen 32278
gen 32279
gen 32280
gen 32281
gen 32282
gen 32283
mp 2932 31348 32284
intro 32285
+ 5 31323
+ 0 59
= 32287 32288
imp 32289 89
all 32290
imp 32291 89
spec 2665 0 4030
+ 1 18434
+ 0 52
= 32294 32295
spec 32290 51 4030
= 32287 1
* 5 51
+ 0 32299
= 1 32300
= 32300 1
= 32300 2
spec 53 1 4030
refl 32295
law 32305
subst 32303 52 1 32304 32306
subst 32302 2 1 32155 32307
subst 32301 32295 1 32308 32306
+ 1 0
add0 1
law 32311
= 32287 8
mul0 1
law 32314
refl 32294
law 32316
subst 32313 18434 0 32315 32317
subst 32298 32310 1 32312 32318
subst 32298 1 32295 32309 32319
mp 32296 32297 32320
intro 32321
mp 32292 32293 32322
intro 32323
gen 32324
mp 2668 32286 32325
intro 32326
= 939 13790
imp 32328 89
all 32329
imp 32330 89
+ 13795 260
= 132 32332
imp 32333 89
all 32334
imp 32335 89
imp 32336 89
imp 32331 32337
imp 32338 89
imp 32339 13819
imp 32340 89
imp 32341 89
imp 13787 32342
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
imp 32362 89
all 32363
imp 32364 89
imp 32365 89
all 32366
imp 4109 89
imp 17711 89
all 32369
imp 32370 89
imp 32371 89
all 32372
imp 32373 89
all 32374
spec 1082 889 4030
spec 32375 293 32376
spec 32368 2533 32377
* 8204 283
+ 32379 13169
= 4954 32380
imp 32381 89
all 32382
imp 32383 89
= 4954 32379
imp 32385 89
all 32386
imp 32387 89
* 1206 17
* 32389 260
= 2507 32390
imp 32391 89
all 32392
imp 32393 89
+ 32390 5
= 2507 32395
imp 32396 89
all 32397
imp 32398 89
imp 32399 13195
imp 32394 32400
imp 14469 14465
imp 14461 32402
all 32403
* 8089 132
spec 1729 267 4030
spec 32404 32405 32406
spec 32401 2631 32407
* 896 132
* 1 32409
* 894 283
* 5 32411
= 32412 1
* 132 896
* 1 32414
= 1 32379
= 32379 1
* 14326 132
* 913 283
= 32419 1
= 32412 59
= 8206 4410
spec 66 896 4030
spec 32422 132 32423
refl 32410
law 32425
subst 32421 32409 32414 32424 32426
* 913 1
* 5 8206
= 32428 32429
spec 85 896 14336
spec 32430 132 32431
subst 32420 32410 32415 32427 32432
= 32379 13218
spec 32422 1 32423
refl 32405
law 32436
subst 32434 8089 14326 32435 32437
subst 32417 32418 32415 32433 32438
subst 32416 32405 32415 32439 32437
subst 32413 32415 32405 32440 32427
spec 14922 32409 14923
= 1478 13961
imp 32443 89
all 32444
imp 32445 89
+ 13966 267
= 132 32447
imp 32448 89
all 32449
imp 32450 89
imp 32451 89
imp 32446 32452
imp 32453 89
imp 32454 13990
imp 32455 89
imp 32456 89
imp 13958 32457
imp 32458 89
imp 32459 89
imp 253 32460
imp 32461 89
imp 32462 89
imp 237 32463
imp 32464 89
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
all 32469
imp 32470 89
imp 32471 89
all 32472
imp 32473 89
imp 32474 89
all 32475
imp 32476 89
imp 32477 14563
imp 26733 32478
imp 9484 32479
imp 14683 14593
imp 26827 32481
imp 4932 32482
all 32483
imp 14782 14694
imp 27674 32485
imp 4943 32486
all 32487
all 32488
= 255 11213
imp 32490 89
all 32491
imp 32492 89
imp 32493 5224
all 32494
all 32495
all 32496
s 6142
* 32498 117
s 32499
= 939 32500
imp 32501 89
all 32502
imp 32503 89
* 1 32500
+ 32505 260
= 132 32506
imp 32507 89
all 32508
imp 32509 89
imp 32510 89
imp 32504 32511
imp 32512 89
* 32498 5
s 32514
= 956 32515
imp 32516 89
all 32517
imp 32518 89
* 1 32515
+ 32520 283
= 17 32521
imp 32522 89
all 32523
imp 32524 89
imp 32525 89
imp 32519 32526
imp 32527 89
imp 32528 89
imp 32513 32529
imp 32530 89
imp 32531 89
imp 32497 32532
imp 32533 89
imp 32534 89
imp 253 32535
imp 32536 89
imp 32537 89
imp 237 32538
imp 32539 89
imp 32540 89
all 32541
imp 32542 89
imp 32543 89
all 32544
imp 32545 89
imp 32546 89
all 32547
imp 32548 89
imp 32549 89
all 32550
imp 32551 89
imp 32552 2261
imp 16260 32553
imp 5152 32554
all 32555
all 32556
all 32557
imp 2190 5479
all 32559
all 32560
all 32561
imp 32562 2230
imp 32563 89
imp 32564 89
imp 253 32565
imp 32566 89
imp 32567 89
imp 237 32568
imp 32569 89
imp 32570 89
all 32571
imp 32572 89
imp 32573 89
all 32574
imp 32575 89
imp 32576 89
all 32577
imp 32578 89
imp 32579 89
all 32580
imp 32581 89
imp 32582 2261
imp 13866 32583
imp 5410 32584
all 32585
all 32586
all 32587
all 32588
= 5636 2184
+ 5670 1207
s 32591
+ 32592 1
= 32593 302
imp 32594 89
all 32595
imp 32596 89
+ 307 32591
= 267 32598
imp 32599 89
all 32600
imp 32601 89
imp 32602 89
imp 32597 32603
imp 32604 89
imp 32605 5703
imp 32606 89
imp 292 32607
imp 276 32608
imp 1203 32609
all 32610
all 32611
all 32612
imp 32613 1494
imp 32614 89
imp 32615 89
imp 253 32616
imp 32617 89
imp 32618 89
imp 237 32619
imp 32620 89
imp 32621 89
all 32622
imp 32623 89
imp 32624 89
all 32625
imp 32626 89
imp 32627 89
all 32628
imp 32629 89
imp 32630 89
all 32631
imp 32632 89
imp 2190 32609
all 32634
all 32635
all 32636
imp 32637 2230
imp 32638 89
imp 32639 89
imp 253 32640
imp 32641 89
imp 32642 89
imp 237 32643
imp 32644 89
imp 32645 89
all 32646
imp 32647 89
imp 32648 89
all 32649
imp 32650 89
imp 32651 89
all 32652
imp 32653 89
imp 32654 89
all 32655
imp 32656 89
imp 32657 2261
imp 32633 32658
imp 32590 32659
all 32660
all 32661
all 32662
all 32663
all 32664
spec 2270 894 4030
spec 32665 896 32666
spec 32589 889 32667
spec 32558 267 32668
spec 32489 260 32669
spec 32484 5 32670
spec 32480 1 32671
mp 3423 32672 4030
mp 3262 32673 4030
mp 32362 32674 4030
mp 14504 32675 14927
intro 32676
dne 32677
mp 14502 32442 32678
subst 13195 32410 32405 32441 32679
mp 32388 32408 32680
+ 32405 2631
= 14354 1
+ 117 32405
+ 32684 283
+ 132 32379
+ 32686 260
= 32687 1
+ 32415 2631
= 1 32380
+ 1 13169
= 32380 32691
refl 32682
law 32693
subst 32692 32405 32415 32439 32694
subst 32690 32682 32689 32695 32694
+ 32415 117
+ 32697 283
* 283 894
* 5 32699
+ 32700 132
+ 32701 1
+ 32700 133
= 32702 32703
* 260 1206
* 17 32705
+ 32706 5
+ 32707 1
+ 32706 8
= 32708 32709
all 32710
spec 23 32415 4030
spec 32711 117 32712
spec 32704 283 32713
= 32687 12314
= 32686 1
+ 117 32415
spec 9010 32415 9011
= 32686 133
refl 32684
law 32720
subst 32719 32405 32415 32439 32721
subst 32716 32717 32697 32718 32722
refl 32685
law 32724
subst 32715 32684 32697 32723 32725
subst 32688 32698 32689 32714 32726
subst 32688 32689 32682 32696 32727
= 12314 32687
= 1 3107
= 1 32686
= 32684 1448
+ 17 13217
= 32733 1304
imp 32734 89
imp 32732 32735
= 4251 9144
= 4254 4292
* 8206 283
+ 132 32739
= 32740 3107
+ 117 1441
= 32742 3519
imp 32743 89
imp 32741 32744
imp 32745 89
imp 32477 32746
imp 26781 32747
imp 26801 32748
imp 32738 32749
imp 9484 32750
= 4708 2186
* 11431 260
+ 283 32753
= 32754 29756
+ 132 1303
= 32756 2634
imp 32757 89
imp 32755 32758
imp 32759 89
imp 14683 32760
imp 26847 32761
imp 26867 32762
imp 32752 32763
imp 4932 32764
all 32765
= 12204 4269
* 11585 17
+ 260 32768
= 32769 29774
+ 283 2511
= 32771 4954
imp 32772 89
imp 32770 32773
imp 32774 89
imp 14782 32775
imp 27989 32776
imp 22928 32777
imp 32767 32778
imp 4943 32779
all 32780
all 32781
+ 894 1206
= 32783 4599
* 20229 17
+ 267 32785
= 32786 2003
+ 260 2511
= 32788 391
imp 32789 89
imp 32787 32790
imp 32791 89
imp 32552 32792
imp 9896 32793
imp 23783 32794
imp 32784 32795
imp 5152 32796
all 32797
all 32798
all 32799
+ 1206 1204
= 32801 3777
imp 12523 9947
imp 32803 89
imp 32804 89
imp 7939 32805
imp 32806 89
imp 32807 89
imp 253 32808
imp 32809 89
imp 32810 89
imp 237 32811
imp 32812 89
imp 32813 89
all 32814
imp 32815 89
imp 32816 89
all 32817
imp 32818 89
imp 32819 89
all 32820
imp 32821 89
imp 32822 89
all 32823
imp 32824 89
= 255 11365
imp 32826 89
all 32827
imp 32828 89
imp 32829 5479
all 32830
all 32831
all 32832
s 6365
* 32834 117
s 32835
= 939 32836
imp 32837 89
all 32838
imp 32839 89
* 1 32836
+ 32841 260
= 132 32842
imp 32843 89
all 32844
imp 32845 89
imp 32846 89
imp 32840 32847
imp 32848 89
* 32834 5
s 32850
= 956 32851
imp 32852 89
all 32853
imp 32854 89
* 1 32851
+ 32856 283
= 17 32857
imp 32858 89
all 32859
imp 32860 89
imp 32861 89
imp 32855 32862
imp 32863 89
imp 32864 89
imp 32849 32865
imp 32866 89
imp 32867 89
imp 32833 32868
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
* 20423 17
+ 295 32889
= 32890 2003
imp 32891 2514
imp 32892 89
imp 32888 32893
imp 12603 32894
imp 32825 32895
imp 32802 32896
imp 5410 32897
all 32898
all 32899
all 32900
all 32901
+ 1204 1533
= 32903 5411
= 255 11519
imp 32905 89
all 32906
imp 32907 89
imp 32908 5707
all 32909
all 32910
all 32911
s 6584
* 32913 117
s 32914
= 939 32915
imp 32916 89
all 32917
imp 32918 89
* 1 32915
+ 32920 260
= 132 32921
imp 32922 89
all 32923
imp 32924 89
imp 32925 89
imp 32919 32926
imp 32927 89
* 32913 5
s 32929
= 956 32930
imp 32931 89
all 32932
imp 32933 89
* 1 32930
+ 32935 283
= 17 32936
imp 32937 89
all 32938
imp 32939 89
imp 32940 89
imp 32934 32941
imp 32942 89
imp 32943 89
imp 32928 32944
imp 32945 89
imp 32946 89
imp 32912 32947
imp 32948 89
imp 32949 89
imp 253 32950
imp 32951 89
imp 32952 89
imp 237 32953
imp 32954 89
imp 32955 89
all 32956
imp 32957 89
imp 32958 89
all 32959
imp 32960 89
imp 32961 89
all 32962
imp 32963 89
imp 32964 89
all 32965
imp 32966 89
* 25679 17
+ 283 32968
= 32969 2003
imp 32970 2514
imp 32971 89
imp 32967 32972
imp 5811 32973
imp 16545 32974
imp 32904 32975
imp 5638 32976
all 32977
all 32978
all 32979
all 32980
all 32981
= 19441 5639
= 255 11676
imp 32984 89
all 32985
imp 32986 89
imp 32987 5966
all 32988
all 32989
all 32990
s 11213
* 32992 117
s 32993
= 939 32994
imp 32995 89
all 32996
imp 32997 89
* 1 32994
+ 32999 260
= 132 33000
imp 33001 89
all 33002
imp 33003 89
imp 33004 89
imp 32998 33005
imp 33006 89
* 32992 5
s 33008
= 956 33009
imp 33010 89
all 33011
imp 33012 89
* 1 33009
+ 33014 283
= 17 33015
imp 33016 89
all 33017
imp 33018 89
imp 33019 89
imp 33013 33020
imp 33021 89
imp 33022 89
imp 33007 33023
imp 33024 89
imp 33025 89
imp 32991 33026
imp 33027 89
imp 33028 89
imp 253 33029
imp 33030 89
imp 33031 89
imp 237 33032
imp 33033 89
imp 33034 89
all 33035
imp 33036 89
imp 33037 89
all 33038
imp 33039 89
imp 33040 89
all 33041
imp 33042 89
imp 33043 89
all 33044
imp 33045 89
* 2281 1
* 33047 17
+ 283 33048
= 33049 2003
imp 33050 2514
imp 33051 89
imp 33046 33052
imp 6057 33053
imp 19546 33054
imp 32983 33055
imp 5894 33056
all 33057
all 33058
all 33059
all 33060
all 33061
all 33062
imp 11753 2360
imp 33064 89
imp 33065 89
imp 253 33066
imp 33067 89
imp 33068 89
imp 237 33069
imp 33070 89
imp 33071 89
all 33072
imp 33073 89
imp 33074 89
all 33075
imp 33076 89
imp 33077 89
all 33078
imp 33079 89
imp 33080 89
all 33081
imp 33082 89
= 255 11774
imp 33084 89
all 33085
imp 33086 89
imp 33087 6203
all 33088
all 33089
all 33090
s 11365
* 33092 117
s 33093
= 939 33094
imp 33095 89
all 33096
imp 33097 89
* 1 33094
+ 33099 260
= 132 33100
imp 33101 89
all 33102
imp 33103 89
imp 33104 89
imp 33098 33105
imp 33106 89
* 33092 5
s 33108
= 956 33109
imp 33110 89
all 33111
imp 33112 89
* 1 33109
+ 33114 283
= 17 33115
imp 33116 89
all 33117
imp 33118 89
imp 33119 89
imp 33113 33120
imp 33121 89
imp 33122 89
imp 33107 33123
imp 33124 89
imp 33125 89
imp 33091 33126
imp 33127 89
imp 33128 89
imp 253 33129
imp 33130 89
imp 33131 89
imp 237 33132
imp 33133 89
imp 33134 89
all 33135
imp 33136 89
imp 33137 89
all 33138
imp 33139 89
imp 33140 89
all 33141
imp 33142 89
imp 33143 89
all 33144
imp 33145 89
* 26329 17
+ 283 33147
= 33148 2003
imp 33149 2514
imp 33150 89
imp 33146 33151
imp 31951 33152
imp 33083 33153
imp 31931 33154
imp 6141 33155
all 33156
all 33157
all 33158
all 33159
all 33160
all 33161
all 33162
imp 6477 2360
imp 33164 89
imp 33165 89
imp 253 33166
imp 33167 89
imp 33168 89
imp 237 33169
imp 33170 89
imp 33171 89
all 33172
imp 33173 89
imp 33174 89
all 33175
imp 33176 89
imp 33177 89
all 33178
imp 33179 89
imp 33180 89
all 33181
imp 33182 89
imp 17031 2486
imp 33184 89
imp 33185 89
imp 253 33186
imp 33187 89
imp 33188 89
imp 237 33189
imp 33190 89
imp 33191 89
all 33192
imp 33193 89
imp 33194 89
all 33195
imp 33196 89
imp 33197 89
all 33198
imp 33199 89
imp 33200 89
all 33201
imp 33202 89
* 3164 1
* 33204 17
+ 283 33205
= 33206 2003
imp 33207 2514
imp 33208 89
imp 33203 33209
imp 12748 33210
imp 33183 33211
imp 2276 33212
imp 6364 33213
all 33214
all 33215
all 33216
all 33217
all 33218
all 33219
all 33220
all 33221
imp 32065 2360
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
imp 32017 2486
imp 33243 89
imp 33244 89
imp 253 33245
imp 33246 89
imp 33247 89
imp 237 33248
imp 33249 89
imp 33250 89
all 33251
imp 33252 89
imp 33253 89
all 33254
imp 33255 89
imp 33256 89
all 33257
imp 33258 89
imp 33259 89
all 33260
imp 33261 89
imp 33262 2516
imp 32061 33263
imp 33242 33264
imp 2276 33265
imp 31994 33266
all 33267
all 33268
all 33269
all 33270
all 33271
all 33272
all 33273
all 33274
all 33275
spec 2531 894 4030
spec 33276 896 33277
spec 33222 9144 33278
spec 33163 293 33279
spec 33063 295 33280
spec 32982 117 33281
spec 32902 17 33282
spec 32800 283 33283
spec 32782 132 33284
spec 32766 5 33285
spec 32751 1 33286
mp 3423 33287 4030
mp 32737 33288 4030
mp 3366 33289 4030
mp 3314 33290 4030
mp 32362 33291 4030
mp 32732 4030 4030
intro 33293
intro 33294
mp 32736 33292 33295
intro 33296
dne 33297
subst 32731 32684 1448 33298 32721
refl 1448
law 33300
subst 32730 1448 32684 33299 33301
subst 32729 32684 1448 33302 32725
subst 32683 32685 32682 32728 33303
mp 14504 32675 14908
intro 33305
dne 33306
mp 14479 14498 33307
subst 13195 13200 14288 14429 33308
subst 13195 14288 32682 33304 33309
mp 32384 32681 33310
mp 13191 13198 33311
mp 13187 4030 33312
intro 33313
gen 33314
mp 32364 4030 33315
intro 33316
dne 33317
mp 13178 4030 33318
intro 33319
gen 33320
mp 32367 32378 33321
intro 33322
dne 33323
intro 33324
intro 33325
intro 33326
intro 33327
intro 33328
gen 33329
gen 33330
gen 33331
gen 33332
gen 33333
gen 33334
gen 33335
gen 33336
gen 33337
gen 33338
gen 33339
mp 2658 32327 33340
intro 33341
* 1329 117
+ 260 33343
* 1 132
= 33344 33345
* 293 132
* 33347 17
+ 2164 33348
= 5 33349
imp 33350 13671
= 255 32903
imp 33352 89
all 33353
imp 33354 89
imp 33355 2319
all 33356
all 33357
all 33358
s 12204
* 33360 117
s 33361
= 939 33362
imp 33363 89
all 33364
imp 33365 89
* 1 33362
+ 33367 260
= 132 33368
imp 33369 89
all 33370
imp 33371 89
imp 33372 89
imp 33366 33373
imp 33374 89
* 33360 5
s 33376
= 956 33377
imp 33378 89
all 33379
imp 33380 89
* 1 33377
+ 33382 283
= 17 33383
imp 33384 89
all 33385
imp 33386 89
imp 33387 89
imp 33381 33388
imp 33389 89
imp 33390 89
imp 33375 33391
imp 33392 89
imp 33393 89
imp 33359 33394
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
+ 1533 2032
= 255 33415
imp 33416 89
all 33417
imp 33418 89
imp 33419 2724
all 33420
all 33421
all 33422
s 32783
* 33424 117
s 33425
= 1478 33426
imp 33427 89
all 33428
imp 33429 89
* 1 33426
+ 33431 267
= 132 33432
imp 33433 89
all 33434
imp 33435 89
imp 33436 89
imp 33430 33437
imp 33438 89
* 33424 5
s 33440
= 956 33441
imp 33442 89
all 33443
imp 33444 89
* 1 33441
+ 33446 283
= 17 33447
imp 33448 89
all 33449
imp 33450 89
imp 33451 89
imp 33445 33452
imp 33453 89
imp 33454 89
imp 33439 33455
imp 33456 89
imp 33457 89
imp 33423 33458
imp 33459 89
imp 33460 89
imp 253 33461
imp 33462 89
imp 33463 89
imp 237 33464
imp 33465 89
imp 33466 89
all 33467
imp 33468 89
imp 33469 89
all 33470
imp 33471 89
imp 33472 89
all 33473
imp 33474 89
imp 33475 89
all 33476
imp 33477 89
* 260 132
* 889 283
* 33480 117
+ 33479 33481
= 17 33482
* 283 132
+ 2159 33484
= 1 33485
imp 33486 89
imp 33483 33487
imp 33488 89
imp 33478 33489
imp 2836 33490
+ 2032 2030
= 255 33492
imp 33493 89
all 33494
imp 33495 89
imp 33496 3202
all 33497
all 33498
all 33499
s 32801
* 33501 117
s 33502
= 939 33503
imp 33504 89
all 33505
imp 33506 89
* 1 33503
+ 33508 260
= 132 33509
imp 33510 89
all 33511
imp 33512 89
imp 33513 89
imp 33507 33514
imp 33515 89
* 33501 5
s 33517
= 956 33518
imp 33519 89
all 33520
imp 33521 89
* 1 33518
+ 33523 283
= 17 33524
imp 33525 89
all 33526
imp 33527 89
imp 33528 89
imp 33522 33529
imp 33530 89
imp 33531 89
imp 33516 33532
imp 33533 89
imp 33534 89
imp 33500 33535
imp 33536 89
imp 33537 89
imp 253 33538
imp 33539 89
imp 33540 89
imp 237 33541
imp 33542 89
imp 33543 89
all 33544
imp 33545 89
imp 33546 89
all 33547
imp 33548 89
imp 33549 89
all 33550
imp 33551 89
imp 33552 89
all 33553
imp 33554 89
* 267 283
* 896 260
* 33557 132
+ 33556 33558
= 5 33559
* 260 283
+ 28327 33561
= 1 33562
imp 33563 89
imp 33560 33564
imp 33565 89
imp 33555 33566
imp 3314 33567
all 33568
imp 26745 8438
imp 33570 89
imp 33571 89
imp 9534 33572
imp 33573 89
imp 33574 89
imp 253 33575
imp 33576 89
imp 33577 89
imp 237 33578
imp 33579 89
imp 33580 89
all 33581
imp 33582 89
imp 33583 89
all 33584
imp 33585 89
imp 33586 89
all 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
+ 2030 2281
= 255 33593
imp 33594 89
all 33595
imp 33596 89
imp 33597 4080
all 33598
all 33599
all 33600
s 32903
* 33602 117
s 33603
= 939 33604
imp 33605 89
all 33606
imp 33607 89
* 1 33604
+ 33609 260
= 132 33610
imp 33611 89
all 33612
imp 33613 89
imp 33614 89
imp 33608 33615
imp 33616 89
* 33602 5
s 33618
= 956 33619
imp 33620 89
all 33621
imp 33622 89
* 1 33619
+ 33624 283
= 17 33625
imp 33626 89
all 33627
imp 33628 89
imp 33629 89
imp 33623 33630
imp 33631 89
imp 33632 89
imp 33617 33633
imp 33634 89
imp 33635 89
imp 33601 33636
imp 33637 89
imp 33638 89
imp 253 33639
imp 33640 89
imp 33641 89
imp 237 33642
imp 33643 89
imp 33644 89
all 33645
imp 33646 89
imp 33647 89
all 33648
imp 33649 89
imp 33650 89
all 33651
imp 33652 89
imp 33653 89
all 33654
imp 33655 89
* 295 260
* 894 267
* 33658 17
+ 33657 33659
= 5 33660
* 267 260
+ 28424 33662
= 1 33663
imp 33664 89
imp 33661 33665
imp 33666 89
imp 33656 33667
imp 33592 33668
all 33669
all 33670
+ 2281 2686
= 255 33672
imp 33673 89
all 33674
imp 33675 89
imp 33676 4148
all 33677
all 33678
all 33679
s 33415
* 33681 117
s 33682
= 939 33683
imp 33684 89
all 33685
imp 33686 89
* 1 33683
+ 33688 260
= 132 33689
imp 33690 89
all 33691
imp 33692 89
imp 33693 89
imp 33687 33694
imp 33695 89
* 33681 5
s 33697
= 956 33698
imp 33699 89
all 33700
imp 33701 89
* 1 33698
+ 33703 283
= 17 33704
imp 33705 89
all 33706
imp 33707 89
imp 33708 89
imp 33702 33709
imp 33710 89
imp 33711 89
imp 33696 33712
imp 33713 89
imp 33714 89
imp 33680 33715
imp 33716 89
imp 33717 89
imp 253 33718
imp 33719 89
imp 33720 89
imp 237 33721
imp 33722 89
imp 33723 89
all 33724
imp 33725 89
imp 33726 89
all 33727
imp 33728 89
imp 33729 89
all 33730
imp 33731 89
imp 33732 89
all 33733
imp 33734 89
* 293 117
* 1206 295
* 33737 17
+ 33736 33738
= 5 33739
* 295 117
+ 28500 33741
= 1 33742
imp 33743 89
imp 33740 33744
imp 33745 89
imp 33735 33746
imp 9647 33747
all 33748
all 33749
all 33750
+ 2686 894
= 255 33752
imp 33753 89
all 33754
imp 33755 89
imp 33756 4995
all 33757
all 33758
all 33759
s 8225
* 33761 117
s 33762
= 939 33763
imp 33764 89
all 33765
imp 33766 89
* 1 33763
+ 33768 260
= 132 33769
imp 33770 89
all 33771
imp 33772 89
imp 33773 89
imp 33767 33774
imp 33775 89
* 33761 5
s 33777
= 956 33778
imp 33779 89
all 33780
imp 33781 89
* 1 33778
+ 33783 283
= 17 33784
imp 33785 89
all 33786
imp 33787 89
imp 33788 89
imp 33782 33789
imp 33790 89
imp 33791 89
imp 33776 33792
imp 33793 89
imp 33794 89
imp 33760 33795
imp 33796 89
imp 33797 89
imp 253 33798
imp 33799 89
imp 33800 89
imp 237 33801
imp 33802 89
imp 33803 89
all 33804
imp 33805 89
imp 33806 89
all 33807
imp 33808 89
imp 33809 89
all 33810
imp 33811 89
imp 33812 89
all 33813
imp 33814 89
* 889 117
* 1204 293
* 33817 17
+ 33816 33818
= 5 33819
+ 28563 33736
= 1 33821
imp 33822 89
imp 33820 33823
imp 33824 89
imp 33815 33825
imp 5019 33826
all 33827
all 33828
all 33829
all 33830
imp 2840 30392
imp 33832 89
imp 33833 89
imp 253 33834
imp 33835 89
imp 33836 89
imp 237 33837
imp 33838 89
imp 33839 89
all 33840
imp 33841 89
imp 33842 89
all 33843
imp 33844 89
imp 33845 89
all 33846
imp 33847 89
imp 33848 89
all 33849
imp 33850 89
+ 3164 894
= 255 33852
imp 33853 89
all 33854
imp 33855 89
imp 33856 5224
all 33857
all 33858
all 33859
+ 2030 293
s 33861
* 33862 117
s 33863
= 939 33864
imp 33865 89
all 33866
imp 33867 89
* 1 33864
+ 33869 260
= 132 33870
imp 33871 89
all 33872
imp 33873 89
imp 33874 89
imp 33868 33875
imp 33876 89
* 33862 5
s 33878
= 956 33879
imp 33880 89
all 33881
imp 33882 89
* 1 33879
+ 33884 283
= 17 33885
imp 33886 89
all 33887
imp 33888 89
imp 33889 89
imp 33883 33890
imp 33891 89
imp 33892 89
imp 33877 33893
imp 33894 89
imp 33895 89
imp 33860 33896
imp 33897 89
imp 33898 89
imp 253 33899
imp 33900 89
imp 33901 89
imp 237 33902
imp 33903 89
imp 33904 89
all 33905
imp 33906 89
imp 33907 89
all 33908
imp 33909 89
imp 33910 89
all 33911
imp 33912 89
imp 33913 89
all 33914
imp 33915 89
* 896 117
+ 33917 13769
= 5 33918
* 896 17
+ 33920 2164
= 1 33921
imp 33922 89
imp 33919 33923
imp 33924 89
imp 33916 33925
imp 13702 33926
all 33927
all 33928
all 33929
all 33930
all 33931
imp 33851 33932
imp 3318 2486
imp 33934 89
imp 33935 89
imp 253 33936
imp 33937 89
imp 33938 89
imp 237 33939
imp 33940 89
imp 33941 89
all 33942
imp 33943 89
imp 33944 89
all 33945
imp 33946 89
imp 33947 89
all 33948
imp 33949 89
imp 33950 89
all 33951
imp 33952 89
+ 4042 894
= 255 33954
imp 33955 89
all 33956
imp 33957 89
imp 33958 5479
all 33959
all 33960
all 33961
+ 2281 293
s 33963
* 33964 117
s 33965
= 939 33966
imp 33967 89
all 33968
imp 33969 89
* 1 33966
+ 33971 260
= 132 33972
imp 33973 89
all 33974
imp 33975 89
imp 33976 89
imp 33970 33977
imp 33978 89
* 33964 5
s 33980
= 956 33981
imp 33982 89
all 33983
imp 33984 89
* 1 33981
+ 33986 283
= 17 33987
imp 33988 89
all 33989
imp 33990 89
imp 33991 89
imp 33985 33992
imp 33993 89
imp 33994 89
imp 33979 33995
imp 33996 89
imp 33997 89
imp 33962 33998
imp 33999 89
imp 34000 89
imp 253 34001
imp 34002 89
imp 34003 89
imp 237 34004
imp 34005 89
imp 34006 89
all 34007
imp 34008 89
imp 34009 89
all 34010
imp 34011 89
imp 34012 89
all 34013
imp 34014 89
imp 34015 89
all 34016
imp 34017 89
+ 2159 13934
= 5 34019
imp 34020 2167
imp 34021 89
imp 34018 34022
imp 13866 34023
all 34024
all 34025
all 34026
all 34027
all 34028
imp 33953 34029
all 34030
imp 2098 5707
all 34032
all 34033
all 34034
imp 34035 2138
imp 34036 89
imp 34037 89
imp 253 34038
imp 34039 89
imp 34040 89
imp 237 34041
imp 34042 89
imp 34043 89
all 34044
imp 34045 89
imp 34046 89
all 34047
imp 34048 89
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
all 34053
imp 34054 89
imp 34055 14108
imp 14037 34056
all 34057
all 34058
all 34059
all 34060
all 34061
imp 4104 34062
all 34063
all 34064
+ 5929 2033
s 34066
+ 34067 1
= 34068 302
imp 34069 89
all 34070
imp 34071 89
+ 307 34066
= 267 34073
imp 34074 89
all 34075
imp 34076 89
imp 34077 89
imp 34072 34078
imp 34079 89
imp 34080 5962
imp 34081 89
imp 292 34082
imp 276 34083
imp 1203 34084
all 34085
all 34086
all 34087
imp 34088 1494
imp 34089 89
imp 34090 89
imp 253 34091
imp 34092 89
imp 34093 89
imp 237 34094
imp 34095 89
imp 34096 89
all 34097
imp 34098 89
imp 34099 89
all 34100
imp 34101 89
imp 34102 89
all 34103
imp 34104 89
imp 34105 89
all 34106
imp 34107 89
imp 2098 34084
all 34109
all 34110
all 34111
imp 34112 2138
imp 34113 89
imp 34114 89
imp 253 34115
imp 34116 89
imp 34117 89
imp 237 34118
imp 34119 89
imp 34120 89
all 34121
imp 34122 89
imp 34123 89
all 34124
imp 34125 89
imp 34126 89
all 34127
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
imp 34132 2169
imp 34108 34133
all 34134
all 34135
all 34136
all 34137
all 34138
imp 17711 34139
all 34140
all 34141
all 34142
spec 2181 889 4030
spec 34143 293 34144
spec 34065 260 34145
spec 34031 283 34146
spec 33933 132 34147
mp 2380 34148 4030
spec 33831 267 34149
spec 33751 117 34150
spec 33671 17 34151
spec 33569 5 34152
spec 33491 1 34153
mp 2443 34154 4030
= 1478 12035
imp 34156 89
all 34157
imp 34158 89
+ 12040 267
= 132 34160
imp 34161 89
all 34162
imp 34163 89
imp 34164 89
imp 34159 34165
imp 34166 89
= 939 12050
imp 34168 89
all 34169
imp 34170 89
+ 12055 260
= 17 34172
imp 34173 89
all 34174
imp 34175 89
imp 34176 89
imp 34171 34177
imp 34178 89
imp 34179 89
imp 34167 34180
imp 34181 89
imp 34182 89
imp 18099 34183
imp 34184 89
imp 34185 89
imp 253 34186
imp 34187 89
imp 34188 89
imp 237 34189
imp 34190 89
imp 34191 89
all 34192
imp 34193 89
imp 34194 89
all 34195
imp 34196 89
imp 34197 89
all 34198
imp 34199 89
imp 34200 89
all 34201
imp 34202 89
= 1 2680
refl 2275
law 34205
subst 34204 2275 295 4030 34206
subst 34203 295 2275 34207 4030
mp 33414 34155 34208
mp 33350 4030 4030
intro 34210
intro 34211
mp 33351 34209 34212
intro 34213
dne 34214
subst 1119 5 33349 34215 18906
* 7545 117
+ 260 34217
* 33482 132
= 34218 34219
mp 13670 4030 4030
intro 34221
intro 34222
mp 33351 34209 34223
intro 34224
dne 34225
subst 18795 1 13669 34226 18804
* 889 33485
* 34228 117
+ 260 34229
= 34230 1
* 293 283
* 34232 17
* 34233 17
+ 283 34234
* 33347 117
* 34236 17
+ 34235 34237
* 33349 117
* 889 260
* 34240 117
* 34241 117
+ 260 34242
* 33480 132
* 34244 117
+ 34243 34245
= 34246 1
* 283 1996
* 33348 117
+ 34248 34249
* 132 132
* 260 34251
* 33481 132
+ 34252 34253
= 34254 1
* 132 293
* 117 34256
* 17 34257
* 117 283
* 117 34259
+ 34258 34260
= 1 34219
= 34219 1
* 17 34256
+ 34264 34259
* 34265 117
* 283 889
* 117 34267
* 132 260
+ 34268 34269
* 34270 132
= 34271 1
* 34264 117
* 34259 117
+ 34273 34274
* 34268 132
* 34269 132
+ 34276 34277
= 34278 1
+ 34258 34274
* 132 34267
* 117 34281
+ 34282 34277
+ 34282 1
= 34283 34284
= 34277 1
* 117 2164
* 132 33479
= 34288 1775
= 3519 1307
spec 66 283 4030
spec 34290 117 34291
refl 34287
law 34293
subst 34289 2164 34259 34292 34294
* 34269 1
* 132 3519
= 34296 34297
* 1749 1
* 283 59
= 34299 34300
all 34301
spec 86 117 4030
spec 34302 283 34303
spec 34298 117 34304
subst 34286 34287 34260 34295 34305
refl 34280
law 34307
subst 34285 34274 34260 34306 34308
+ 1 34277
= 34278 34310
= 34276 1
* 34256 117
* 17 34313
* 34267 132
* 117 34315
= 34316 391
= 34315 1
* 117 293
* 132 34319
* 283 14286
= 34321 1
* 117 132
* 34323 293
* 132 283
* 34325 1
* 132 1304
= 34326 34327
spec 34302 132 34303
spec 34328 293 34329
* 1906 293
* 33484 889
= 34332 14321
= 1304 13218
spec 66 132 4030
spec 34334 117 34335
refl 34331
law 34337
subst 34333 1906 34323 34336 34338
= 1 34332
* 33484 1
* 283 1775
= 34341 34342
* 3517 1
* 260 59
= 34344 34345
all 34346
spec 86 132 4030
spec 34347 117 34348
spec 34343 293 34349
subst 34340 34331 34320 34350 34338
subst 34322 34331 34324 34339 34351
subst 34322 34324 34257 34330 34352
* 132 33736
* 283 13201
= 34355 1304
= 7545 14321
spec 66 293 4030
spec 34357 117 34358
refl 34354
law 34360
subst 34356 33736 34319 34359 34361
* 34267 1
* 283 7545
= 34363 34364
spec 34347 293 34348
spec 34365 117 34366
subst 34318 34354 34320 34362 34367
subst 34318 34320 34257 34353 34368
refl 34314
law 34370
subst 34317 34313 34257 34369 34371
* 34268 1
* 117 34363
= 34373 34374
* 1442 1
* 132 59
= 34376 34377
all 34378
spec 86 17 4030
spec 34379 34256 34380
spec 34375 117 34381
subst 34312 34314 34258 34372 34382
refl 34275
law 34384
subst 34311 34273 34258 34383 34385
subst 34279 34280 34261 34309 34386
* 34270 1
+ 34373 34296
= 34388 34389
* 260 896
* 132 34391
+ 34392 5
* 34393 1
* 34392 1
+ 34395 59
= 34394 34396
all 34397
spec 80 34264 4030
spec 34398 34259 34399
spec 34390 117 34400
subst 34272 34275 34261 34387 34401
= 34219 33345
= 33482 1
+ 34259 34264
+ 34269 1
+ 1 34269
= 34406 34407
spec 15 34259 4030
spec 34408 34264 34409
+ 34259 33348
+ 34269 33481
= 34412 34406
= 33481 1
* 34256 17
* 34267 117
= 34416 1
* 132 294
* 283 28499
= 34419 1
* 17 132
* 34421 293
* 34259 1
* 117 1304
= 34423 34424
spec 34379 132 34380
spec 34425 293 34426
* 151 293
* 2164 889
= 34429 14321
spec 34334 17 34335
refl 34428
law 34432
subst 34430 151 34421 34431 34433
= 1 34429
* 2164 1
* 283 391
= 34436 34437
spec 34347 17 34348
spec 34438 293 34439
subst 34435 34428 34418 34440 34433
subst 34420 34428 34422 34434 34441
subst 34420 34422 34264 34427 34442
* 132 28500
* 283 33816
= 34445 1304
spec 34357 17 34358
refl 34444
law 34448
subst 34446 28500 294 34447 34449
spec 34365 17 34366
subst 34417 34444 34418 34450 34451
subst 34417 34418 34264 34443 34452
= 33481 2006
spec 34357 132 34358
refl 33348
law 34456
subst 34454 33347 34256 34455 34457
subst 34414 34415 34264 34453 34458
refl 34411
law 34460
subst 34413 33348 34264 34459 34461
+ 1 33481
= 33482 34463
refl 33349
law 34465
subst 34464 2164 34259 34292 34466
subst 34404 34411 34405 34462 34467
subst 34404 34405 34265 34410 34468
refl 34239
law 34470
subst 34403 33349 34265 34469 34471
subst 34263 34266 34261 34402 34472
subst 34262 34239 34261 34473 34471
+ 34260 34258
* 132 34269
+ 34476 1
+ 1 34476
= 34477 34478
spec 15 34260 4030
spec 34479 34258 34480
+ 34260 34249
+ 34476 34253
= 34483 34477
= 34253 1
= 34253 33345
refl 34249
law 34487
subst 34486 33348 34264 34459 34488
subst 34485 34273 34258 34383 34489
refl 34482
law 34491
subst 34484 34249 34258 34490 34492
+ 1 34253
= 34254 34494
= 34252 1
* 2164 117
* 33479 132
= 34498 33345
refl 34497
law 34500
subst 34499 2164 34259 34292 34501
= 1 34498
* 33479 1
* 260 1775
= 34504 34505
* 2632 1
* 267 59
= 34507 34508
all 34509
spec 86 283 4030
spec 34510 117 34511
spec 34506 117 34512
subst 34503 34497 34248 34513 34501
subst 34496 34497 34274 34502 34514
subst 34496 34274 34287 34305 34515
subst 34496 34287 34260 34295 34516
refl 34250
law 34518
subst 34495 34248 34260 34517 34519
subst 34255 34482 34475 34493 34520
subst 34255 34475 34261 34481 34521
subst 34255 34261 34239 34474 34522
+ 3519 34253
= 34246 34524
* 17 17
* 293 34526
+ 34527 51
= 1 34251
imp 2800 2483
imp 34530 89
imp 34531 89
imp 2788 34532
imp 34533 89
imp 34534 89
imp 253 34535
imp 34536 89
imp 34537 89
imp 237 34538
imp 34539 89
imp 34540 89
all 34541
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
* 889 1999
+ 34553 51
= 34251 34554
imp 34552 34555
* 896 1999
+ 34557 51
= 491 34558
imp 17663 34559
all 34560
* 894 1999
+ 34562 51
= 491 34563
imp 4104 34564
all 34565
all 34566
= 2673 2018
imp 17711 2022
all 34569
all 34570
all 34571
imp 34568 34572
spec 2028 889 4030
spec 34573 293 34574
mp 2274 34575 4030
spec 34567 267 34576
spec 34561 117 34577
spec 34556 17 34578
mp 2443 34579 4030
refl 1996
law 34581
subst 34529 1996 34528 34580 34582
* 17 1026
* 17 34584
+ 34258 283
+ 34585 34586
* 283 34528
+ 34588 34249
* 889 1996
+ 34590 51
* 260 34591
+ 34592 34253
= 1 34593
= 34593 1
+ 34585 283
+ 34596 34258
* 260 889
* 117 34598
* 117 34599
+ 34600 260
+ 34601 34282
= 34602 1
+ 283 34258
+ 34585 34604
+ 260 34282
+ 34600 34606
+ 34600 1
= 34607 34608
spec 12315 34258 12316
refl 34605
law 34611
subst 34609 34604 34586 34610 34612
+ 34601 1
+ 34600 2951
= 34614 34615
* 267 896
* 132 34617
* 132 34618
+ 34619 5
+ 34620 1
+ 34619 8
= 34621 34622
all 34623
spec 23 34585 4030
spec 34624 283 34625
spec 34616 34258 34626
subst 34603 34605 34587 34613 34627
+ 34596 34249
+ 34601 34253
= 34630 34614
refl 34629
law 34632
subst 34631 34249 34258 34490 34633
= 34593 34494
= 34592 1
* 17 294
+ 51 34637
* 283 34638
* 117 28499
+ 51 34640
* 260 34641
= 34642 1
+ 283 34585
spec 12315 34585 12316
* 283 51
* 283 34637
+ 34646 34647
* 260 51
* 260 34640
+ 34649 34650
= 34651 1
+ 283 34647
+ 260 34650
= 34654 2951
= 34650 1
* 283 294
* 17 34657
* 260 28499
* 117 34659
= 34660 391
= 34659 1
* 1441 293
* 3103 1
* 117 3519
= 34664 34665
spec 34379 283 34380
spec 34666 293 34667
* 3104 293
* 2159 889
= 34670 14321
spec 34290 17 34291
refl 34669
law 34673
subst 34671 3104 1441 34672 34674
= 1 34670
* 2159 1
* 260 391
= 34677 34678
spec 34510 17 34511
spec 34679 293 34680
subst 34676 34669 34657 34681 34674
subst 34662 34669 34663 34675 34682
subst 34662 34663 34584 34668 34683
refl 34658
law 34685
subst 34661 34657 34584 34684 34686
* 1441 294
spec 34666 294 34667
* 3104 294
* 2159 28499
* 1 28499
= 34691 34692
refl 34690
law 34694
subst 34693 3104 1441 34672 34695
= 1 34691
spec 34679 294 34680
subst 34697 34690 34647 34698 34695
subst 34656 34690 34688 34696 34699
subst 34656 34688 34658 34689 34700
subst 34656 34658 34585 34687 34701
refl 34653
law 34703
subst 34655 34647 34585 34702 34704
+ 1 34650
= 34651 34706
spec 53 283 4030
refl 34648
law 34709
subst 34707 34646 283 34708 34710
subst 34652 34653 34644 34705 34711
* 260 238
+ 34649 3519
= 34713 34714
* 267 8
+ 2632 2634
= 34716 34717
all 34718
spec 74 283 4030
spec 34719 51 34720
spec 34715 34637 34721
subst 34643 34648 34644 34712 34722
subst 34643 34644 34596 34645 34723
= 34592 3519
= 34591 1
+ 34637 51
+ 34640 1
+ 1 34640
= 34728 34729
spec 15 34637 4030
spec 34730 51 34731
= 34591 2018
= 34590 1
* 17 28500
* 117 33816
= 34736 391
refl 34735
law 34738
subst 34737 28500 294 34447 34739
* 294 17
* 28499 1
* 117 7545
= 34742 34743
spec 34379 293 34380
spec 34744 17 34745
* 28500 17
* 33816 117
= 34748 2006
refl 34747
law 34750
subst 34749 28500 294 34447 34751
= 1 34748
* 33816 1
* 889 391
= 34754 34755
* 897 1
* 896 59
= 34757 34758
all 34759
spec 86 293 4030
spec 34760 17 34761
spec 34756 17 34762
subst 34753 34747 34527 34763 34751
subst 34734 34747 34741 34752 34764
subst 34734 34741 34735 34746 34765
subst 34734 34735 34637 34740 34766
refl 34528
law 34768
subst 34733 34527 34637 34767 34769
subst 34726 34727 34638 34732 34770
refl 34588
law 34772
subst 34725 34528 34638 34771 34773
subst 34636 34639 34596 34724 34774
refl 34589
law 34776
subst 34635 34588 34596 34775 34777
subst 34595 34629 34597 34634 34778
subst 34595 34597 34587 34628 34779
subst 34594 34589 34587 34780 34777
+ 34596 34237
+ 34601 34245
= 34783 34614
= 34245 1
* 34257 17
* 34281 117
= 34787 1
* 117 34264
* 132 34268
= 34790 1
* 17 117
* 34792 34256
* 34323 1
* 117 1775
= 34794 34795
spec 34379 117 34380
spec 34796 34256 34797
* 500 34256
* 1906 34267
* 1 34267
= 34800 34801
= 1775 33345
spec 66 117 4030
spec 34803 17 34804
refl 34799
law 34806
subst 34802 500 34792 34805 34807
= 1 34800
* 1906 1
* 132 391
= 34810 34811
spec 34302 17 34303
spec 34812 34256 34813
subst 34809 34799 34789 34814 34807
subst 34791 34799 34793 34808 34815
subst 34791 34793 34258 34798 34816
* 117 34415
* 132 34416
= 34819 1775
refl 34818
law 34821
subst 34820 34415 34264 34453 34822
* 34281 1
* 132 34363
= 34824 34825
spec 34302 34256 34303
spec 34826 17 34827
subst 34788 34818 34789 34823 34828
subst 34788 34789 34258 34817 34829
= 34245 2006
= 34244 1
= 34244 33345
refl 34236
law 34834
subst 34833 33347 34256 34455 34835
subst 34832 34313 34257 34369 34836
refl 34237
law 34838
subst 34831 34236 34257 34837 34839
subst 34785 34786 34258 34830 34840
refl 34782
law 34842
subst 34784 34237 34258 34841 34843
+ 1 34245
= 34246 34845
= 34243 1
= 34243 2951
= 34242 1
* 34584 17
* 34599 117
= 34851 1
* 1026 17
* 17 34853
* 34598 117
* 117 34855
= 34856 391
= 34855 1
* 283 28500
* 260 33816
= 34860 3519
refl 34859
law 34862
subst 34861 28500 294 34447 34863
* 34598 1
* 260 7545
= 34865 34866
spec 34510 293 34511
spec 34867 17 34868
subst 34858 34859 34657 34864 34869
subst 34858 34657 34584 34684 34870
refl 34854
law 34872
subst 34857 34853 34584 34871 34873
* 34599 1
* 117 34865
= 34875 34876
spec 34379 1026 34380
spec 34877 17 34878
subst 34852 34854 34585 34874 34879
= 34242 2006
= 34241 1
= 34241 2006
spec 34357 283 34358
refl 34233
law 34885
subst 34883 34232 1026 34884 34886
subst 34882 34853 34584 34871 34887
refl 34234
law 34889
subst 34881 34233 34584 34888 34890
subst 34849 34850 34585 34880 34891
refl 34235
law 34893
subst 34848 34234 34585 34892 34894
subst 34847 34644 34596 34645 34895
refl 34238
law 34897
subst 34846 34235 34596 34896 34898
subst 34247 34782 34597 34844 34899
subst 34247 34597 34587 34628 34900
subst 34247 34587 34589 34781 34901
subst 34525 34528 1996 34583 34902
subst 34247 34250 34239 34523 34903
= 1 34246
subst 34905 34238 34587 34901 34898
+ 34585 34258
+ 283 34907
+ 34600 34282
+ 260 34909
= 34910 1
+ 260 34608
= 34912 34615
+ 267 8
+ 5 3549
= 34914 34915
all 34916
spec 34 283 4030
spec 34917 34585 34918
spec 34913 34258 34919
subst 34911 34605 34587 34613 34920
= 34230 2951
* 293 13669
* 34923 17
= 34229 1
+ 34584 34257
* 34926 17
+ 34599 34281
* 34928 117
= 34929 1
+ 34850 34786
+ 34851 34787
= 34932 1
+ 34585 34786
+ 34600 34787
= 34935 34608
refl 34934
law 34937
subst 34936 34786 34258 34830 34938
+ 1 34787
= 34932 34940
refl 34931
law 34942
subst 34941 34850 34585 34880 34943
subst 34933 34934 34907 34939 34944
* 34928 1
+ 34875 34824
= 34946 34947
+ 34618 5
* 34949 1
* 34618 1
+ 34951 59
= 34950 34952
all 34953
spec 80 34584 4030
spec 34954 34257 34955
spec 34948 17 34956
subst 34930 34931 34907 34945 34957
= 34229 2006
= 34228 1
+ 1441 34323
* 293 34961
+ 3103 34325
* 889 34963
= 34964 1
* 293 1441
* 293 34323
+ 34966 34967
* 889 3103
* 889 34325
+ 34969 34970
= 34971 1
+ 34584 34967
+ 34599 34970
+ 34599 1
= 34974 34975
= 34970 1
* 117 33347
* 132 33480
= 34979 1775
refl 34978
law 34981
subst 34980 33347 34256 34455 34982
* 34319 132
* 14286 1
* 132 7545
= 34985 34986
spec 34302 293 34303
spec 34987 132 34988
* 33736 132
* 13201 283
= 34991 13218
refl 34990
law 34993
subst 34992 33736 34319 34359 34994
= 1 34991
* 13201 1
* 889 1775
= 34997 34998
spec 34760 117 34761
spec 34999 132 35000
subst 34996 34990 34967 35001 34994
subst 34977 34990 34984 34995 35002
subst 34977 34984 34978 34989 35003
subst 34977 34978 34257 34983 35004
refl 34973
law 35006
subst 34976 34967 34257 35005 35007
+ 1 34970
= 34971 35009
= 34969 1
* 17 34232
* 117 34240
= 35013 391
refl 35012
law 35015
subst 35014 34232 1026 34884 35016
* 294 283
spec 34744 283 34745
* 28500 283
* 33816 260
= 35021 1307
refl 35020
law 35023
subst 35022 28500 294 34447 35024
= 1 35021
spec 34756 283 34762
subst 35026 35020 34966 35027 35024
subst 35011 35020 35018 35025 35028
subst 35011 35018 35012 35019 35029
subst 35011 35012 34584 35017 35030
refl 34968
law 35032
subst 35010 34966 34584 35031 35033
subst 34972 34973 34926 35008 35034
+ 3103 1
* 889 35036
+ 34969 7545
= 35037 35038
* 896 8
+ 897 8089
= 35040 35041
all 35042
spec 74 293 4030
spec 35043 1441 35044
spec 35039 34323 35045
subst 34965 34968 34926 35035 35046
= 34228 7545
= 33485 1
+ 1441 1906
+ 3103 33484
= 35051 35036
refl 35050
law 35053
subst 35052 1906 34323 34336 35054
+ 1 33484
= 33485 35056
refl 13669
law 35058
subst 35057 3104 1441 34672 35059
subst 35049 35050 34961 35055 35060
refl 34923
law 35062
subst 35048 13669 34961 35061 35063
subst 34960 34962 34926 35047 35064
refl 34924
law 35066
subst 34959 34923 34926 35065 35067
subst 34925 34927 34907 34958 35068
+ 283 34924
refl 35070
law 35071
subst 34922 34924 34907 35069 35072
subst 34231 34908 34587 34921 35073
subst 34231 34587 34238 34906 35074
subst 34231 34238 34239 34904 35075
subst 34220 13669 1 34227 35076
subst 33346 33349 5 34216 35077
mp 2510 4030 35078
+ 283 2006
= 35080 1442
* 33482 117
+ 283 35082
= 35083 1775
= 35083 1
* 2164 17
+ 132 35086
* 33348 17
+ 35087 35088
* 117 13669
* 33479 117
+ 283 35091
* 33481 117
+ 35092 35093
= 35094 1
* 3104 117
* 132 1996
+ 35096 35097
* 2159 132
* 283 34251
+ 35099 35100
= 35101 1
* 17 34259
* 117 34323
+ 35103 35104
* 132 33485
= 1 35106
= 35106 1
* 117 34961
* 132 34963
= 35110 1
* 117 1441
+ 35112 35104
* 132 3103
* 132 34325
+ 35114 35115
+ 1 35115
= 35116 35117
= 35114 1
* 34792 283
spec 34796 283 34797
* 500 283
* 1906 260
= 35123 1307
refl 35122
law 35125
subst 35124 500 34792 34805 35126
= 1 35123
spec 34812 283 34813
subst 35128 35122 35112 35129 35126
subst 35119 35122 35120 35127 35130
subst 35119 35120 35103 35121 35131
refl 35113
law 35133
subst 35118 35112 35103 35132 35134
* 132 35036
+ 35114 1775
= 35136 35137
* 283 8
+ 1749 1304
= 35139 35140
all 35141
spec 74 117 4030
spec 35142 1441 35143
spec 35138 34323 35144
subst 35111 35113 35105 35135 35145
= 35106 1775
refl 35090
law 35148
subst 35147 13669 34961 35061 35149
subst 35108 35109 35105 35146 35150
subst 35107 35090 35105 35151 35149
+ 35103 35097
* 117 34269
+ 35154 35100
+ 35154 1
= 35155 35156
= 35100 1
* 117 1906
* 132 33484
= 35160 1775
refl 35159
law 35162
subst 35161 1906 34323 34336 35163
* 34323 117
spec 34328 117 34329
* 1906 117
* 33484 132
= 35168 33345
refl 35167
law 35170
subst 35169 1906 34323 34336 35171
= 1 35168
spec 34343 117 34349
subst 35173 35167 35097 35174 35171
subst 35158 35167 35165 35172 35175
subst 35158 35165 35159 35166 35176
subst 35158 35159 35104 35164 35177
refl 35153
law 35179
subst 35157 35097 35104 35178 35180
+ 1 35100
= 35101 35182
= 35099 1
* 1441 117
* 3103 132
= 35186 1
* 17 2164
* 117 33479
= 35189 391
refl 35188
law 35191
subst 35190 2164 34259 34292 35192
spec 34666 117 34667
subst 35187 35188 35103 35193 35194
= 35099 33345
refl 35096
law 35197
subst 35196 3104 1441 34672 35198
subst 35184 35185 35103 35195 35199
refl 35098
law 35201
subst 35183 35096 35103 35200 35202
subst 35102 35153 35105 35181 35203
subst 35102 35105 35090 35152 35204
+ 35099 1304
= 35094 35206
* 17 34264
+ 35103 132
+ 35208 35209
* 132 34528
+ 35096 35211
* 283 34591
+ 35099 35213
= 1 35214
= 35214 1
+ 35208 132
+ 35103 35217
* 117 34268
+ 35219 1
+ 35154 35220
+ 35219 35156
= 35221 35222
* 283 267
* 132 35224
+ 35225 8
+ 35225 1
+ 5 35227
= 35226 35228
all 35229
spec 34 35103 4030
spec 35230 35208 35231
spec 35223 132 35232
+ 35103 35211
+ 35154 35213
= 35235 35156
= 35213 1
* 132 34638
* 283 34641
= 35239 1
+ 132 35208
= 4285 19564
spec 15 132 4030
spec 35242 35208 35243
* 132 51
* 132 34637
+ 35245 35246
* 283 34640
+ 34646 35248
= 35249 1
+ 132 35246
+ 283 35248
= 35252 4285
= 35248 1
* 17 34418
* 117 34419
= 35256 391
refl 35255
law 35258
subst 35257 34418 34264 34443 35259
* 34421 294
spec 34425 294 34426
* 151 294
* 2164 28499
= 35264 34692
refl 35263
law 35266
subst 35265 151 34421 34431 35267
= 1 35264
spec 34438 294 34439
subst 35269 35263 35246 35270 35267
subst 35254 35263 35261 35268 35271
subst 35254 35261 35255 35262 35272
subst 35254 35255 35208 35260 35273
refl 35251
law 35275
subst 35253 35246 35208 35274 35276
+ 1 35248
= 35249 35278
spec 53 132 4030
refl 35247
law 35281
subst 35279 35245 132 35280 35282
subst 35250 35251 35241 35277 35283
* 283 238
+ 34646 1304
= 35285 35286
spec 14999 51 15000
spec 35287 34637 35288
subst 35240 35247 35241 35284 35289
subst 35240 35241 35217 35244 35290
= 35213 1304
refl 35211
law 35293
subst 35292 34528 34638 34771 35294
subst 35237 35238 35217 35291 35295
refl 35234
law 35297
subst 35236 35211 35217 35296 35298
+ 1 35213
= 35214 35300
refl 35212
law 35302
subst 35301 35096 35103 35200 35303
subst 35216 35234 35218 35299 35304
subst 35216 35218 35210 35233 35305
subst 35215 35212 35210 35306 35303
+ 35209 35208
+ 35154 283
+ 35309 35219
= 35310 1
+ 35103 35241
+ 283 35219
+ 35154 35313
= 35314 35156
refl 35312
law 35316
subst 35315 35241 35217 35244 35317
+ 35309 1
+ 35154 4285
= 35319 35320
+ 35225 5
+ 35322 1
= 35323 35226
all 35324
spec 23 35103 4030
spec 35325 132 35326
spec 35321 35208 35327
subst 35311 35312 35218 35318 35328
subst 35311 35218 35210 35233 35329
+ 35209 35088
+ 35309 35093
= 35332 35319
= 35093 1
* 34264 17
* 34268 117
= 35336 1
* 17 34415
* 117 34416
= 35339 391
refl 35338
law 35341
subst 35340 34415 34264 34453 35342
spec 34375 17 34381
subst 35337 35338 35208 35343 35344
= 35093 2006
refl 35088
law 35347
subst 35346 33348 34264 34459 35348
subst 35334 35335 35208 35345 35349
refl 35331
law 35351
subst 35333 35088 35208 35350 35352
+ 1 35093
= 35094 35354
= 35092 1
+ 132 35103
spec 35242 35103 35243
= 35092 4285
= 35091 1
* 34259 17
* 34269 117
= 35362 1
* 117 3104
* 132 2159
= 35365 1775
refl 35364
law 35367
subst 35366 3104 1441 34672 35368
spec 34298 17 34304
subst 35363 35364 35112 35369 35370
subst 35363 35112 35103 35132 35371
= 35091 2006
refl 35086
law 35374
subst 35373 2164 34259 34292 35375
subst 35360 35361 35103 35372 35376
refl 35087
law 35378
subst 35359 35086 35103 35377 35379
subst 35356 35357 35209 35358 35380
refl 35089
law 35382
subst 35355 35087 35209 35381 35383
subst 35095 35331 35308 35353 35384
subst 35095 35308 35210 35330 35385
subst 35095 35210 35212 35307 35386
subst 35207 34528 1996 34583 35387
subst 35095 35098 35090 35205 35388
= 1 35094
subst 35390 35089 35210 35386 35383
+ 35208 35103
+ 132 35392
+ 35219 35154
+ 283 35394
= 35395 1
+ 35208 35357
+ 283 35154
+ 35219 35398
= 35399 35220
refl 35397
law 35401
subst 35400 35357 35209 35358 35402
+ 283 35220
+ 35219 4285
= 35404 35405
+ 260 8
+ 5 2951
= 35407 35408
all 35409
spec 34 132 4030
spec 35410 35208 35411
spec 35406 35103 35412
subst 35396 35397 35210 35403 35413
= 35083 4285
* 33349 17
= 35082 1
* 34265 17
* 34270 117
= 35419 1
+ 35335 35361
+ 35336 35362
= 35422 1
+ 35208 35361
+ 35219 35362
= 35425 35220
refl 35424
law 35427
subst 35426 35361 35103 35372 35428
+ 1 35362
= 35422 35430
refl 35421
law 35432
subst 35431 35335 35208 35345 35433
subst 35423 35424 35392 35429 35434
spec 34390 17 34400
subst 35420 35421 35392 35435 35436
= 35082 2006
refl 35416
law 35439
subst 35438 33349 34265 34469 35440
subst 35417 35418 35392 35437 35441
+ 132 35416
refl 35443
law 35444
subst 35415 35416 35392 35442 35445
subst 35085 35393 35210 35414 35446
subst 35085 35210 35089 35391 35447
subst 35085 35089 35090 35389 35448
subst 35084 13669 1 34227 35449
subst 35081 33349 5 34216 35450
mp 2513 35079 35451
intro 35452
intro 35453
intro 35454
intro 35455
intro 35456
intro 35457
gen 35458
gen 35459
gen 35460
gen 35461
gen 35462
gen 35463
gen 35464
gen 35465
gen 35466
gen 35467
gen 35468
mp 2532 33342 35469
intro 35470
* 117 3133
= 35472 13199
spec 2252 3133 4030
* 132 26230
= 35475 1
+ 1996 1996
+ 34251 34251
= 35478 1
* 3104 17
+ 1996 35480
+ 35481 51
= 2018 1997
* 2159 117
+ 34251 35484
= 1 35485
= 5 35481
+ 500 34792
= 1 35488
imp 35489 89
imp 35487 35490
= 255 4359
imp 35492 89
all 35493
imp 35494 89
imp 35495 1243
all 35496
all 35497
all 35498
+ 293 293
s 35500
* 35501 117
s 35502
= 939 35503
imp 35504 89
all 35505
imp 35506 89
* 1 35503
+ 35508 260
= 132 35509
imp 35510 89
all 35511
imp 35512 89
imp 35513 89
imp 35507 35514
imp 35515 89
* 35501 5
s 35517
= 956 35518
imp 35519 89
all 35520
imp 35521 89
* 1 35518
+ 35523 283
= 17 35524
imp 35525 89
all 35526
imp 35527 89
imp 35528 89
imp 35522 35529
imp 35530 89
imp 35531 89
imp 35516 35532
imp 35533 89
imp 35534 89
imp 35499 35535
imp 35536 89
imp 35537 89
imp 253 35538
imp 35539 89
imp 35540 89
imp 237 35541
imp 35542 89
imp 35543 89
all 35544
imp 35545 89
imp 35546 89
all 35547
imp 35548 89
imp 35549 89
all 35550
imp 35551 89
imp 35552 89
all 35553
imp 35554 89
= 255 7108
imp 35556 89
all 35557
imp 35558 89
imp 35559 1571
all 35560
all 35561
all 35562
+ 889 889
s 35564
* 35565 117
s 35566
= 1478 35567
imp 35568 89
all 35569
imp 35570 89
* 1 35567
+ 35572 267
= 132 35573
imp 35574 89
all 35575
imp 35576 89
imp 35577 89
imp 35571 35578
imp 35579 89
* 35565 5
s 35581
= 956 35582
imp 35583 89
all 35584
imp 35585 89
* 1 35582
+ 35587 283
= 17 35588
imp 35589 89
all 35590
imp 35591 89
imp 35592 89
imp 35586 35593
imp 35594 89
imp 35595 89
imp 35580 35596
imp 35597 89
imp 35598 89
imp 35563 35599
imp 35600 89
imp 35601 89
imp 253 35602
imp 35603 89
imp 35604 89
imp 237 35605
imp 35606 89
imp 35607 89
all 35608
imp 35609 89
imp 35610 89
all 35611
imp 35612 89
imp 35613 89
all 35614
imp 35615 89
imp 35616 89
all 35617
imp 35618 89
= 17 35485
+ 1906 34323
= 1 35621
imp 35622 89
imp 35620 35623
imp 35624 89
imp 35619 35625
imp 28190 35626
+ 1204 1204
= 255 35628
imp 35629 89
all 35630
imp 35631 89
imp 35632 28277
all 35633
all 35634
all 35635
s 4353
* 35637 117
s 35638
= 939 35639
imp 35640 89
all 35641
imp 35642 89
* 1 35639
+ 35644 260
= 132 35645
imp 35646 89
all 35647
imp 35648 89
imp 35649 89
imp 35643 35650
imp 35651 89
* 35637 5
s 35653
= 956 35654
imp 35655 89
all 35656
imp 35657 89
* 1 35654
+ 35659 283
= 17 35660
imp 35661 89
all 35662
imp 35663 89
imp 35664 89
imp 35658 35665
imp 35666 89
imp 35667 89
imp 35652 35668
imp 35669 89
imp 35670 89
imp 35636 35671
imp 35672 89
imp 35673 89
imp 253 35674
imp 35675 89
imp 35676 89
imp 237 35677
imp 35678 89
imp 35679 89
all 35680
imp 35681 89
imp 35682 89
all 35683
imp 35684 89
imp 35685 89
all 35686
imp 35687 89
imp 35688 89
all 35689
imp 35690 89
* 283 283
* 28327 132
+ 35692 35693
= 5 35694
+ 33484 34325
= 1 35696
imp 35697 89
imp 35695 35698
imp 35699 89
imp 35691 35700
imp 28301 35701
all 35702
+ 1533 1533
= 255 35704
imp 35705 89
all 35706
imp 35707 89
imp 35708 2069
all 35709
all 35710
all 35711
s 4359
* 35713 117
s 35714
= 939 35715
imp 35716 89
all 35717
imp 35718 89
* 1 35715
+ 35720 260
= 132 35721
imp 35722 89
all 35723
imp 35724 89
imp 35725 89
imp 35719 35726
imp 35727 89
* 35713 5
s 35729
= 956 35730
imp 35731 89
all 35732
imp 35733 89
* 1 35730
+ 35735 283
= 17 35736
imp 35737 89
all 35738
imp 35739 89
imp 35740 89
imp 35734 35741
imp 35742 89
imp 35743 89
imp 35728 35744
imp 35745 89
imp 35746 89
imp 35712 35747
imp 35748 89
imp 35749 89
imp 253 35750
imp 35751 89
imp 35752 89
imp 237 35753
imp 35754 89
imp 35755 89
all 35756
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
+ 2183 2160
= 5 35768
* 283 260
+ 2163 35770
= 1 35771
imp 35772 89
imp 35769 35773
imp 35774 89
imp 35767 35775
imp 28360 35776
all 35777
all 35778
+ 2032 2032
= 255 35780
imp 35781 89
all 35782
imp 35783 89
imp 35784 2319
all 35785
all 35786
all 35787
s 7108
* 35789 117
s 35790
= 939 35791
imp 35792 89
all 35793
imp 35794 89
* 1 35791
+ 35796 260
= 132 35797
imp 35798 89
all 35799
imp 35800 89
imp 35801 89
imp 35795 35802
imp 35803 89
* 35789 5
s 35805
= 956 35806
imp 35807 89
all 35808
imp 35809 89
* 1 35806
+ 35811 283
= 17 35812
imp 35813 89
all 35814
imp 35815 89
imp 35816 89
imp 35810 35817
imp 35818 89
imp 35819 89
imp 35804 35820
imp 35821 89
imp 35822 89
imp 35788 35823
imp 35824 89
imp 35825 89
imp 253 35826
imp 35827 89
imp 35828 89
imp 237 35829
imp 35830 89
imp 35831 89
all 35832
imp 35833 89
imp 35834 89
all 35835
imp 35836 89
imp 35837 89
all 35838
imp 35839 89
imp 35840 89
all 35841
imp 35842 89
* 293 260
* 35844 17
+ 13932 35845
= 5 35846
+ 13937 2159
= 1 35848
imp 35849 89
imp 35847 35850
imp 35851 89
imp 35843 35852
imp 17854 35853
all 35854
all 35855
all 35856
+ 2030 894
= 255 35858
imp 35859 89
all 35860
imp 35861 89
imp 35862 2724
all 35863
all 35864
all 35865
+ 1204 293
s 35867
* 35868 117
s 35869
= 939 35870
imp 35871 89
all 35872
imp 35873 89
* 1 35870
+ 35875 260
= 132 35876
imp 35877 89
all 35878
imp 35879 89
imp 35880 89
imp 35874 35881
imp 35882 89
* 35868 5
s 35884
= 956 35885
imp 35886 89
all 35887
imp 35888 89
* 1 35885
+ 35890 283
= 17 35891
imp 35892 89
all 35893
imp 35894 89
imp 35895 89
imp 35889 35896
imp 35897 89
imp 35898 89
imp 35883 35899
imp 35900 89
imp 35901 89
imp 35866 35902
imp 35903 89
imp 35904 89
imp 253 35905
imp 35906 89
imp 35907 89
imp 237 35908
imp 35909 89
imp 35910 89
all 35911
imp 35912 89
imp 35913 89
all 35914
imp 35915 89
imp 35916 89
all 35917
imp 35918 89
imp 35919 89
all 35920
imp 35921 89
* 889 267
* 35923 17
+ 33741 35924
= 5 35925
+ 28424 13932
= 1 35927
imp 35928 89
imp 35926 35929
imp 35930 89
imp 35922 35931
imp 28537 35932
all 35933
all 35934
all 35935
all 35936
+ 2281 894
= 255 35938
imp 35939 89
all 35940
imp 35941 89
imp 35942 3202
all 35943
all 35944
all 35945
+ 1533 293
s 35947
* 35948 117
s 35949
= 939 35950
imp 35951 89
all 35952
imp 35953 89
* 1 35950
+ 35955 260
= 132 35956
imp 35957 89
all 35958
imp 35959 89
imp 35960 89
imp 35954 35961
imp 35962 89
* 35948 5
s 35964
= 956 35965
imp 35966 89
all 35967
imp 35968 89
* 1 35965
+ 35970 283
= 17 35971
imp 35972 89
all 35973
imp 35974 89
imp 35975 89
imp 35969 35976
imp 35977 89
imp 35978 89
imp 35963 35979
imp 35980 89
imp 35981 89
imp 35946 35982
imp 35983 89
imp 35984 89
imp 253 35985
imp 35986 89
imp 35987 89
imp 237 35988
imp 35989 89
imp 35990 89
all 35991
imp 35992 89
imp 35993 89
all 35994
imp 35995 89
imp 35996 89
all 35997
imp 35998 89
imp 35999 89
all 36000
imp 36001 89
* 13205 17
+ 33736 36003
= 5 36004
+ 28500 2164
= 1 36006
imp 36007 89
imp 36005 36008
imp 36009 89
imp 36002 36010
imp 30940 36011
all 36012
all 36013
all 36014
all 36015
all 36016
imp 29261 36017
imp 33756 4080
all 36019
all 36020
all 36021
imp 36022 33795
imp 36023 89
imp 36024 89
imp 253 36025
imp 36026 89
imp 36027 89
imp 237 36028
imp 36029 89
imp 36030 89
all 36031
imp 36032 89
imp 36033 89
all 36034
imp 36035 89
imp 36036 89
all 36037
imp 36038 89
imp 36039 89
all 36040
imp 36041 89
* 32411 17
+ 2159 36043
= 5 36044
imp 36045 2167
imp 36046 89
imp 36042 36047
imp 30499 36048
all 36049
all 36050
all 36051
all 36052
all 36053
imp 29282 36054
all 36055
imp 1203 4148
all 36057
all 36058
all 36059
imp 36060 1494
imp 36061 89
imp 36062 89
imp 253 36063
imp 36064 89
imp 36065 89
imp 237 36066
imp 36067 89
imp 36068 89
all 36069
imp 36070 89
imp 36071 89
all 36072
imp 36073 89
imp 36074 89
all 36075
imp 36076 89
imp 36077 89
all 36078
imp 36079 89
imp 2098 4148
all 36081
all 36082
all 36083
imp 36084 2138
imp 36085 89
imp 36086 89
imp 253 36087
imp 36088 89
imp 36089 89
imp 237 36090
imp 36091 89
imp 36092 89
all 36093
imp 36094 89
imp 36095 89
all 36096
imp 36097 89
imp 36098 89
all 36099
imp 36100 89
imp 36101 89
all 36102
imp 36103 89
* 1206 283
* 36105 17
+ 2159 36106
= 5 36107
imp 36108 2167
imp 36109 89
imp 36104 36110
imp 36080 36111
all 36112
all 36113
all 36114
all 36115
all 36116
imp 29308 36117
all 36118
all 36119
+ 4180 2033
s 36121
+ 36122 1
= 36123 302
imp 36124 89
all 36125
imp 36126 89
+ 307 36121
= 267 36128
imp 36129 89
all 36130
imp 36131 89
imp 36132 89
imp 36127 36133
imp 36134 89
imp 36135 4212
imp 36136 89
imp 292 36137
imp 276 36138
imp 1203 36139
all 36140
all 36141
all 36142
imp 36143 1494
imp 36144 89
imp 36145 89
imp 253 36146
imp 36147 89
imp 36148 89
imp 237 36149
imp 36150 89
imp 36151 89
all 36152
imp 36153 89
imp 36154 89
all 36155
imp 36156 89
imp 36157 89
all 36158
imp 36159 89
imp 36160 89
all 36161
imp 36162 89
imp 2098 36139
all 36164
all 36165
all 36166
imp 36167 2138
imp 36168 89
imp 36169 89
imp 253 36170
imp 36171 89
imp 36172 89
imp 237 36173
imp 36174 89
imp 36175 89
all 36176
imp 36177 89
imp 36178 89
all 36179
imp 36180 89
imp 36181 89
all 36182
imp 36183 89
imp 36184 89
all 36185
imp 36186 89
imp 36187 2169
imp 36163 36188
all 36189
all 36190
all 36191
all 36192
all 36193
imp 29354 36194
all 36195
all 36196
all 36197
spec 2181 260 4030
spec 36198 283 36199
spec 36120 132 36200
spec 36056 117 36201
spec 36018 17 36202
mp 1514 36203 4030
spec 35937 132 36204
spec 35857 117 36205
spec 35779 17 36206
spec 35703 5 36207
spec 35627 1 36208
mp 1514 36209 4030
imp 29573 34183
imp 36211 89
imp 36212 89
imp 253 36213
imp 36214 89
imp 36215 89
imp 237 36216
imp 36217 89
imp 36218 89
all 36219
imp 36220 89
imp 36221 89
all 36222
imp 36223 89
imp 36224 89
all 36225
imp 36226 89
imp 36227 89
all 36228
imp 36229 89
+ 132 132
= 28141 1
* 4376 132
* 4376 283
= 36234 1
* 51 132
+ 36236 36236
+ 14406 14406
= 36238 1
+ 132 36236
+ 283 14406
= 36241 4285
spec 56 132 4030
refl 36240
law 36244
subst 36242 36236 132 36243 36245
+ 1 14406
= 36238 36247
refl 36237
law 36249
subst 36248 36236 132 36243 36250
subst 36239 36240 36231 36246 36251
spec 4400 132 4407
subst 36235 36237 36231 36252 36253
= 28141 13218
refl 26230
law 36256
subst 36255 221 4376 4427 36257
subst 36232 36233 36231 36254 36258
subst 36230 26230 36231 36259 4030
mp 35555 36210 36260
mp 35487 4030 4030
intro 36262
intro 36263
mp 35491 36261 36264
intro 36265
dne 36266
subst 1119 5 35481 36267 18906
refl 35481
law 36269
subst 35486 35481 5 36268 36270
refl 13199
law 36272
subst 35483 5 35481 36271 36273
+ 1 35484
+ 36275 51
= 12244 36276
* 283 34526
+ 36278 51
* 260 1999
+ 36280 51
= 34251 36281
imp 29261 36282
* 267 1999
+ 36284 51
= 491 36285
imp 29282 36286
all 36287
* 295 1999
+ 36289 51
= 491 36290
imp 29308 36291
all 36292
all 36293
= 29037 2018
imp 29354 2022
all 36296
all 36297
all 36298
imp 36295 36299
spec 2028 260 4030
spec 36300 283 36301
mp 2185 36302 4030
spec 36294 132 36303
spec 36288 117 36304
spec 36283 17 36305
mp 1514 36306 4030
subst 34529 1996 36279 36307 34582
* 260 1996
+ 36309 51
+ 36310 36310
= 36311 1
* 17 1441
+ 36313 36313
+ 51 36314
+ 51 36315
+ 36279 35480
+ 36317 51
+ 36310 35484
+ 36319 51
= 1 36320
= 36320 1
+ 36315 51
* 117 3103
+ 36324 36324
+ 51 36325
+ 36326 51
= 36327 1
+ 36314 51
+ 51 36329
+ 36325 51
+ 51 36331
= 36332 238
= 36331 1
+ 51 36313
+ 36313 36335
+ 36324 238
+ 36324 1
+ 51 36338
= 36337 36339
* 132 28230
+ 36341 8
+ 36341 1
+ 5 36343
= 36342 36344
all 36345
spec 34 36313 4030
spec 36346 51 36347
spec 36340 36313 36348
+ 36313 51
+ 36313 36350
+ 36324 51
+ 36324 36352
= 36353 36338
+ 1 36324
= 36338 36355
spec 15 36313 4030
spec 36356 51 36357
refl 36351
law 36359
subst 36354 36350 36335 36358 36360
+ 36325 1
+ 36324 36338
= 36362 36363
+ 36341 5
+ 36365 1
= 36366 36342
all 36367
spec 23 36313 4030
spec 36368 36313 36369
spec 36364 51 36370
subst 36334 36351 36336 36361 36371
subst 36334 36336 36315 36349 36372
refl 36330
law 36374
subst 36333 36329 36315 36373 36375
+ 36326 1
+ 51 36362
= 36377 36378
spec 4506 36314 4507
spec 36379 51 36380
subst 36328 36330 36316 36376 36381
= 36320 2018
= 36319 1
+ 36335 36313
+ 51 36324
+ 36386 1
= 36387 36339
spec 4506 36313 4507
spec 36388 36313 36389
+ 36335 35480
+ 36386 35484
= 36392 36387
= 35484 1
* 1441 17
* 3103 117
= 36396 1
* 17 3104
* 117 2159
= 36399 391
refl 36398
law 36401
subst 36400 3104 1441 34672 36402
spec 34666 17 34667
subst 36397 36398 36313 36403 36404
= 35484 2006
refl 35480
law 36407
subst 36406 3104 1441 34672 36408
subst 36394 36395 36313 36405 36409
refl 36391
law 36411
subst 36393 35480 36313 36410 36412
= 36319 36275
= 36310 1
= 36310 2018
= 36309 1
= 1 35484
spec 34679 17 34680
subst 36418 35480 36278 36419 36408
subst 36417 35480 36395 36409 36420
subst 36417 36395 36398 36404 36421
subst 36417 36398 36313 36403 36422
refl 36279
law 36424
subst 36416 36278 36313 36423 36425
subst 36415 36350 36335 36358 36426
refl 36317
law 36428
subst 36414 36279 36335 36427 36429
subst 36384 36391 36385 36413 36430
subst 36384 36385 36315 36390 36431
refl 36318
law 36433
subst 36383 36317 36315 36432 36434
subst 36322 36323 36316 36382 36435
subst 36321 36318 36316 36436 36434
+ 36335 36335
+ 36386 36386
= 36439 1
+ 51 36336
+ 36324 36386
+ 51 36442
= 36443 238
refl 36441
law 36445
subst 36444 36336 36315 36349 36446
spec 36388 36335 36389
subst 36440 36441 36316 36447 36448
+ 36335 36279
+ 36386 36310
= 36451 36387
refl 36450
law 36453
subst 36452 36279 36335 36427 36454
+ 1 36310
= 36311 36456
+ 36279 36279
refl 36458
law 36459
subst 36457 36279 36335 36427 36460
subst 36312 36450 36438 36455 36461
subst 36312 36438 36316 36449 36462
subst 36312 36316 36318 36437 36463
subst 36277 36279 1996 36308 36464
subst 35479 35482 13199 36274 36465
* 117 25191
* 132 133
+ 34251 1775
= 36468 36469
spec 35142 117 35143
spec 36470 117 36471
= 35475 1775
* 4376 117
= 36233 1
+ 223 223
= 36237 1
+ 117 223
= 36240 133
spec 56 117 4030
refl 36478
law 36481
subst 36479 223 117 36480 36482
+ 1 36236
= 36237 36484
refl 36476
law 36486
subst 36485 223 117 36480 36487
subst 36477 36478 25191 36483 36488
spec 4400 117 4407
subst 36475 36476 25191 36489 36490
= 26230 33345
subst 36492 221 4376 4427 28747
subst 28742 36474 25191 36491 36493
refl 35472
law 36495
subst 36473 3133 25191 36494 36496
subst 35476 36467 35477 36472 36497
subst 35476 35477 13199 36466 36498
mp 35473 35474 36499
intro 36500
mp 2254 4030 36501
* 117 1697
= 36503 1
spec 2256 1697 4030
* 132 3133
= 36506 1
mp 35489 4030 4030
intro 36508
intro 36509
mp 35491 36261 36510
intro 36511
dne 36512
subst 18795 1 35488 36513 18804
+ 34792 34792
+ 1 34323
= 35621 36516
refl 35488
law 36518
subst 36517 500 34792 34805 36519
subst 35622 35488 36515 36520 36519
* 117 25181
* 132 25191
= 36523 1
+ 500 500
+ 1906 1906
= 36526 1
+ 34792 500
+ 34323 1906
+ 34323 1
= 36529 36530
refl 36528
law 36532
subst 36531 500 34792 34805 36533
+ 1 1906
= 36526 36535
refl 36525
law 36537
subst 36536 500 34792 34805 36538
subst 36527 36528 36515 36534 36539
* 132 118
+ 1906 1775
= 36541 36542
spec 35142 17 35143
spec 36543 17 36544
subst 36524 36525 36515 36540 36545
= 36506 1775
= 3133 1
= 36474 1
= 36476 1
= 36478 118
spec 56 17 4030
refl 25636
law 36553
subst 36551 7438 17 36552 36554
+ 1 223
= 36476 36556
refl 25633
law 36558
subst 36557 7438 17 36552 36559
subst 36550 25636 25181 36555 36560
spec 4400 17 4407
subst 36549 25633 25181 36561 36562
= 3133 2006
refl 1697
law 36565
subst 36564 221 4376 4427 36566
subst 36548 25630 25181 36563 36567
refl 36503
law 36569
subst 36547 1697 25181 36568 36570
subst 36507 36522 36515 36546 36571
subst 36507 36515 35488 36521 36572
subst 36507 35488 1 36514 36573
mp 36504 36505 36574
intro 36575
mp 2258 36502 36576
intro 36577
intro 36578
intro 36579
intro 36580
gen 36581
gen 36582
gen 36583
gen 36584
gen 36585
gen 36586
gen 36587
mp 2271 35471 36588
intro 36589
imp 3043 2069
all 36591
all 36592
all 36593
= 1465 3050
imp 36595 89
all 36596
imp 36597 89
+ 3055 295
= 132 36599
imp 36600 89
all 36601
imp 36602 89
imp 36603 89
imp 36598 36604
imp 36605 89
= 1478 3065
imp 36607 89
all 36608
imp 36609 89
+ 3070 267
= 17 36611
imp 36612 89
all 36613
imp 36614 89
imp 36615 89
imp 36610 36616
imp 36617 89
imp 36618 89
imp 36606 36619
imp 36620 89
imp 36621 89
imp 36594 36622
imp 36623 89
imp 36624 89
imp 253 36625
imp 36626 89
imp 36627 89
imp 237 36628
imp 36629 89
imp 36630 89
all 36631
imp 36632 89
imp 36633 89
all 36634
imp 36635 89
imp 36636 89
all 36637
imp 36638 89
imp 36639 89
all 36640
imp 36641 89
+ 1533 2389
= 255 36643
imp 36644 89
all 36645
imp 36646 89
imp 36647 2069
all 36648
all 36649
all 36650
+ 894 1248
s 36652
* 36653 117
s 36654
= 939 36655
imp 36656 89
all 36657
imp 36658 89
* 1 36655
+ 36660 260
= 132 36661
imp 36662 89
all 36663
imp 36664 89
imp 36665 89
imp 36659 36666
imp 36667 89
* 36653 5
s 36669
= 956 36670
imp 36671 89
all 36672
imp 36673 89
* 1 36670
+ 36675 283
= 17 36676
imp 36677 89
all 36678
imp 36679 89
imp 36680 89
imp 36674 36681
imp 36682 89
imp 36683 89
imp 36668 36684
imp 36685 89
imp 36686 89
imp 36651 36687
imp 36688 89
imp 36689 89
imp 253 36690
imp 36691 89
imp 36692 89
imp 237 36693
imp 36694 89
imp 36695 89
all 36696
imp 36697 89
imp 36698 89
all 36699
imp 36700 89
imp 36701 89
all 36702
imp 36703 89
imp 36704 89
all 36705
imp 36706 89
imp 36707 2169
imp 36642 36708
all 36709
all 36710
all 36711
all 36712
imp 2175 36713
all 36714
imp 29497 29430
imp 36716 89
imp 36717 89
imp 253 36718
imp 36719 89
imp 36720 89
imp 237 36721
imp 36722 89
imp 36723 89
all 36724
imp 36725 89
imp 36726 89
all 36727
imp 36728 89
imp 36729 89
all 36730
imp 36731 89
imp 36732 89
all 36733
imp 36734 89
+ 1204 0
= 255 36736
imp 36737 89
all 36738
imp 36739 89
imp 36740 28277
all 36741
all 36742
all 36743
+ 896 0
s 36745
* 36746 117
s 36747
= 939 36748
imp 36749 89
all 36750
imp 36751 89
* 1 36748
+ 36753 260
= 132 36754
imp 36755 89
all 36756
imp 36757 89
imp 36758 89
imp 36752 36759
imp 36760 89
* 36746 5
s 36762
= 956 36763
imp 36764 89
all 36765
imp 36766 89
* 1 36763
+ 36768 283
= 17 36769
imp 36770 89
all 36771
imp 36772 89
imp 36773 89
imp 36767 36774
imp 36775 89
imp 36776 89
imp 36761 36777
imp 36778 89
imp 36779 89
imp 36744 36780
imp 36781 89
imp 36782 89
imp 253 36783
imp 36784 89
imp 36785 89
imp 237 36786
imp 36787 89
imp 36788 89
all 36789
imp 36790 89
imp 36791 89
all 36792
imp 36793 89
imp 36794 89
all 36795
imp 36796 89
imp 36797 89
all 36798
imp 36799 89
* 28327 17
+ 2164 36801
= 5 36802
imp 36803 13671
imp 36804 89
imp 36800 36805
imp 36735 36806
all 36807
all 36808
all 36809
all 36810
ind 2175
* 1006 117
+ 3519 36813
= 17 36814
imp 259 2069
all 36816
all 36817
all 36818
imp 36819 29469
imp 36820 89
imp 36821 89
imp 253 36822
imp 36823 89
imp 36824 89
imp 237 36825
imp 36826 89
imp 36827 89
all 36828
imp 36829 89
imp 36830 89
all 36831
imp 36832 89
imp 36833 89
all 36834
imp 36835 89
imp 36836 89
all 36837
imp 36838 89
imp 36839 29492
imp 259 2319
all 36841
all 36842
all 36843
imp 36844 1397
imp 36845 89
imp 36846 89
imp 253 36847
imp 36848 89
imp 36849 89
imp 237 36850
imp 36851 89
imp 36852 89
all 36853
imp 36854 89
imp 36855 89
all 36856
imp 36857 89
imp 36858 89
all 36859
imp 36860 89
imp 36861 89
all 36862
imp 36863 89
imp 36864 1420
all 36865
+ 2687 1329
s 36867
+ 36868 1
= 36869 302
imp 36870 89
all 36871
imp 36872 89
+ 307 36867
= 267 36874
imp 36875 89
all 36876
imp 36877 89
imp 36878 89
imp 36873 36879
imp 36880 89
imp 36881 2720
imp 36882 89
imp 292 36883
imp 276 36884
imp 259 36885
all 36886
all 36887
all 36888
imp 36889 1397
imp 36890 89
imp 36891 89
imp 253 36892
imp 36893 89
imp 36894 89
imp 237 36895
imp 36896 89
imp 36897 89
all 36898
imp 36899 89
imp 36900 89
all 36901
imp 36902 89
imp 36903 89
all 36904
imp 36905 89
imp 36906 89
all 36907
imp 36908 89
imp 36909 1420
all 36910
all 36911
spec 1424 295 4030
spec 36912 267 36913
spec 36866 117 36914
spec 36840 17 36915
mp 36735 36916 4030
mp 29398 36917 29598
intro 36918
dne 36919
subst 2890 117 51 36920 9103
* 1006 1
+ 34649 36922
= 17 36923
mp 29398 36917 26583
intro 36925
dne 36926
subst 1099 17 0 36927 26588
* 28327 0
+ 34646 36929
* 1006 0
+ 34649 36931
= 1 36932
= 36932 1
+ 283 0
add0 283
law 36936
+ 283 36929
+ 260 36931
= 36939 2951
= 36931 1
* 28230 0
mul0 28230
law 36943
= 36931 18434
= 4954 29777
spec 66 267 4030
spec 36946 132 36947
refl 36929
law 36949
subst 36945 28327 28230 36948 36950
subst 36941 36942 0 36944 36951
refl 36938
law 36953
subst 36940 36929 0 36952 36954
+ 1 36931
= 36932 36956
refl 36930
law 36958
subst 36957 34646 283 34708 36959
subst 36934 36938 36935 36955 36960
subst 36934 36935 283 36937 36961
subst 36933 36930 283 36962 36959
imp 12029 2069
all 36964
all 36965
all 36966
imp 36967 34183
imp 36968 89
imp 36969 89
imp 253 36970
imp 36971 89
imp 36972 89
imp 237 36973
imp 36974 89
imp 36975 89
all 36976
imp 36977 89
imp 36978 89
all 36979
imp 36980 89
imp 36981 89
all 36982
imp 36983 89
imp 36984 89
all 36985
imp 36986 89
subst 36987 29621 260 29623 4030
mp 29282 30602 36988
mp 28301 36989 4030
mp 30369 36990 30607
intro 36991
dne 36992
subst 1516 283 36930 36963 36993
subst 36924 0 17 36928 36994
subst 36815 51 117 36921 36995
mp 36803 4030 36996
+ 2159 1304
= 5 36998
+ 3519 34646
= 5 37000
+ 29618 35245
+ 29615 34646
= 1 37003
= 37003 1
+ 0 132
spec 3 132 4030
+ 0 35245
+ 0 34646
= 37009 2
refl 37008
law 37011
subst 37010 35245 132 35280 37012
+ 1 34646
= 37003 37014
refl 37002
law 37016
subst 37015 29618 0 29628 37017
subst 37005 37008 37006 37013 37018
subst 37005 37006 132 37007 37019
subst 37004 37002 132 37020 37017
mp 30369 36990 30616
intro 37022
dne 37023
subst 109 132 37002 37021 37024
subst 37001 0 17 36928 37025
subst 36999 51 117 36921 37026
mp 13670 36997 37027
intro 37028
intro 37029
intro 37030
gen 37031
gen 37032
gen 37033
gen 37034
mp 36811 36812 37035
imp 2280 2724
all 37037
all 37038
all 37039
imp 37040 2610
imp 37041 89
imp 37042 89
imp 253 37043
imp 37044 89
imp 37045 89
imp 237 37046
imp 37047 89
imp 37048 89
all 37049
imp 37050 89
imp 37051 89
all 37052
imp 37053 89
imp 37054 89
all 37055
imp 37056 89
imp 37057 89
all 37058
imp 37059 89
= 283 30267
= 132 30269
imp 37062 89
imp 37061 37063
imp 37064 89
imp 37065 89
imp 37060 37066
imp 37067 89
imp 37068 89
all 37069
imp 37070 89
imp 37071 89
all 37072
imp 25868 2319
all 37074
all 37075
all 37076
= 2341 25875
imp 37078 89
all 37079
imp 37080 89
+ 25880 293
= 132 37082
imp 37083 89
all 37084
imp 37085 89
imp 37086 89
imp 37081 37087
imp 37088 89
imp 37089 25904
imp 37090 89
imp 37091 89
imp 37077 37092
imp 37093 89
imp 37094 89
imp 253 37095
imp 37096 89
imp 37097 89
imp 237 37098
imp 37099 89
imp 37100 89
all 37101
imp 37102 89
imp 37103 89
all 37104
imp 37105 89
imp 37106 89
all 37107
imp 37108 89
imp 37109 89
all 37110
imp 37111 89
imp 2384 3202
all 37113
all 37114
all 37115
imp 37116 3930
imp 37117 89
imp 37118 89
imp 253 37119
imp 37120 89
imp 37121 89
imp 237 37122
imp 37123 89
imp 37124 89
all 37125
imp 37126 89
imp 37127 89
all 37128
imp 37129 89
imp 37130 89
all 37131
imp 37132 89
imp 37133 89
all 37134
imp 37135 89
+ 913 8089
= 260 37137
imp 37138 30334
imp 37139 89
imp 37140 89
imp 37136 37141
imp 37142 89
imp 37143 89
all 37144
imp 37145 89
imp 37146 89
all 37147
imp 37148 89
imp 37112 37149
imp 25944 2724
all 37151
all 37152
all 37153
imp 37154 25983
imp 37155 89
imp 37156 89
imp 253 37157
imp 37158 89
imp 37159 89
imp 237 37160
imp 37161 89
imp 37162 89
all 37163
imp 37164 89
imp 37165 89
all 37166
imp 37167 89
imp 37168 89
all 37169
imp 37170 89
imp 37171 89
all 37172
imp 37173 89
+ 29696 8206
= 117 37175
+ 5 7142
= 17 37177
imp 37178 89
imp 37176 37179
imp 37180 89
imp 37181 89
imp 10509 37182
imp 37183 89
imp 37184 89
all 37185
imp 37186 89
imp 37187 89
all 37188
imp 37189 89
imp 37174 37190
all 37191
imp 1000 3202
all 37193
all 37194
all 37195
imp 37196 1179
imp 37197 89
imp 37198 89
imp 253 37199
imp 37200 89
imp 37201 89
imp 237 37202
imp 37203 89
imp 37204 89
all 37205
imp 37206 89
imp 37207 89
all 37208
imp 37209 89
imp 37210 89
all 37211
imp 37212 89
imp 37213 89
all 37214
imp 37215 89
imp 36060 1282
imp 37217 89
imp 37218 89
imp 253 37219
imp 37220 89
imp 37221 89
imp 237 37222
imp 37223 89
imp 37224 89
all 37225
imp 37226 89
imp 37227 89
all 37228
imp 37229 89
imp 37230 89
all 37231
imp 37232 89
imp 37233 89
all 37234
imp 37235 89
+ 1223 11431
= 117 37237
* 1 1204
+ 5 37239
= 17 37240
imp 37241 89
imp 37238 37242
imp 37243 89
imp 37244 89
imp 37236 37245
imp 37246 89
imp 37247 89
all 37248
imp 37249 89
imp 37250 89
all 37251
imp 37252 89
imp 37216 37253
all 37254
all 37255
imp 1000 13134
all 37257
all 37258
all 37259
imp 37260 1179
imp 37261 89
imp 37262 89
imp 253 37263
imp 37264 89
imp 37265 89
imp 237 37266
imp 37267 89
imp 37268 89
all 37269
imp 37270 89
imp 37271 89
all 37272
imp 37273 89
imp 37274 89
all 37275
imp 37276 89
imp 37277 89
all 37278
imp 37279 89
+ 4180 1207
s 37281
+ 37282 1
= 37283 302
imp 37284 89
all 37285
imp 37286 89
+ 307 37281
= 267 37288
imp 37289 89
all 37290
imp 37291 89
imp 37292 89
imp 37287 37293
imp 37294 89
imp 37295 4212
imp 37296 89
imp 292 37297
imp 276 37298
imp 1203 37299
all 37300
all 37301
all 37302
imp 37303 1282
imp 37304 89
imp 37305 89
imp 253 37306
imp 37307 89
imp 37308 89
imp 237 37309
imp 37310 89
imp 37311 89
all 37312
imp 37313 89
imp 37314 89
all 37315
imp 37316 89
imp 37317 89
all 37318
imp 37319 89
imp 37320 89
all 37321
imp 37322 89
+ 1551 1304
= 117 37324
* 1 1533
+ 5 37326
= 17 37327
imp 37328 89
imp 37325 37329
imp 37330 89
imp 37331 89
imp 37323 37332
imp 37333 89
imp 37334 89
all 37335
imp 37336 89
imp 37337 89
all 37338
imp 37339 89
imp 37280 37340
all 37341
all 37342
all 37343
spec 1326 293 4030
spec 37344 295 37345
spec 37256 132 37346
spec 37192 117 37347
spec 37150 17 37348
mp 36642 37349 4030
* 35844 117
+ 28327 37351
= 17 37352
+ 13932 33479
= 5 37354
imp 37355 89
imp 37353 37356
imp 37357 89
* 35923 132
+ 1006 37359
= 117 37360
* 295 132
+ 37362 33556
= 17 37363
imp 37364 89
imp 37361 37365
imp 37366 89
+ 2686 2032
= 255 37368
imp 37369 89
all 37370
imp 37371 89
imp 37372 4080
all 37373
all 37374
all 37375
+ 2032 1206
s 37377
* 37378 117
s 37379
= 939 37380
imp 37381 89
all 37382
imp 37383 89
* 1 37380
+ 37385 260
= 132 37386
imp 37387 89
all 37388
imp 37389 89
imp 37390 89
imp 37384 37391
imp 37392 89
* 37378 5
s 37394
= 956 37395
imp 37396 89
all 37397
imp 37398 89
* 1 37395
+ 37400 283
= 17 37401
imp 37402 89
all 37403
imp 37404 89
imp 37405 89
imp 37399 37406
imp 37407 89
imp 37408 89
imp 37393 37409
imp 37410 89
imp 37411 89
imp 37376 37412
imp 37413 89
imp 37414 89
imp 253 37415
imp 37416 89
imp 37417 89
imp 237 37418
imp 37419 89
imp 37420 89
all 37421
imp 37422 89
imp 37423 89
all 37424
imp 37425 89
imp 37426 89
all 37427
imp 37428 89
imp 37429 89
all 37430
imp 37431 89
= 283 37175
= 132 37177
imp 37434 89
imp 37433 37435
imp 37436 89
imp 37437 89
imp 37432 37438
imp 37439 89
imp 37440 89
all 37441
imp 37442 89
imp 37443 89
all 37444
+ 2030 1204
s 37446
= 255 37447
imp 37448 89
all 37449
imp 37450 89
imp 37451 2724
all 37452
all 37453
all 37454
+ 1204 896
s 37456
s 37457
* 37458 117
s 37459
= 1465 37460
imp 37461 89
all 37462
imp 37463 89
* 1 37460
+ 37465 295
= 132 37466
imp 37467 89
all 37468
imp 37469 89
imp 37470 89
imp 37464 37471
imp 37472 89
* 37458 5
s 37474
= 1478 37475
imp 37476 89
all 37477
imp 37478 89
* 1 37475
+ 37480 267
= 17 37481
imp 37482 89
all 37483
imp 37484 89
imp 37485 89
imp 37479 37486
imp 37487 89
imp 37488 89
imp 37473 37489
imp 37490 89
imp 37491 89
imp 37455 37492
imp 37493 89
imp 37494 89
imp 253 37495
imp 37496 89
imp 37497 89
imp 237 37498
imp 37499 89
imp 37500 89
all 37501
imp 37502 89
imp 37503 89
all 37504
imp 37505 89
imp 37506 89
all 37507
imp 37508 89
imp 37509 89
all 37510
imp 37511 89
+ 2281 1533
s 37513
= 255 37514
imp 37515 89
all 37516
imp 37517 89
imp 37518 3202
all 37519
all 37520
all 37521
s 2094
s 37523
* 37524 117
s 37525
= 2341 37526
imp 37527 89
all 37528
imp 37529 89
* 1 37526
+ 37531 293
= 132 37532
imp 37533 89
all 37534
imp 37535 89
imp 37536 89
imp 37530 37537
imp 37538 89
* 37524 5
s 37540
= 956 37541
imp 37542 89
all 37543
imp 37544 89
* 1 37541
+ 37546 283
= 17 37547
imp 37548 89
all 37549
imp 37550 89
imp 37551 89
imp 37545 37552
imp 37553 89
imp 37554 89
imp 37539 37555
imp 37556 89
imp 37557 89
imp 37522 37558
imp 37559 89
imp 37560 89
imp 253 37561
imp 37562 89
imp 37563 89
imp 237 37564
imp 37565 89
imp 37566 89
all 37567
imp 37568 89
imp 37569 89
all 37570
imp 37571 89
imp 37572 89
all 37573
imp 37574 89
imp 37575 89
all 37576
imp 37577 89
+ 3164 2030
= 255 37579
imp 37580 89
all 37581
imp 37582 89
imp 37583 4148
all 37584
all 37585
all 37586
* 37447 117
s 37588
= 939 37589
imp 37590 89
all 37591
imp 37592 89
* 1 37589
+ 37594 260
= 132 37595
imp 37596 89
all 37597
imp 37598 89
imp 37599 89
imp 37593 37600
imp 37601 89
* 37447 5
s 37603
= 956 37604
imp 37605 89
all 37606
imp 37607 89
* 1 37604
+ 37609 283
= 17 37610
imp 37611 89
all 37612
imp 37613 89
imp 37614 89
imp 37608 37615
imp 37616 89
imp 37617 89
imp 37602 37618
imp 37619 89
imp 37620 89
imp 37587 37621
imp 37622 89
imp 37623 89
imp 253 37624
imp 37625 89
imp 37626 89
imp 237 37627
imp 37628 89
imp 37629 89
all 37630
imp 37631 89
imp 37632 89
all 37633
imp 37634 89
imp 37635 89
all 37636
imp 37637 89
imp 37638 89
all 37639
imp 37640 89
= 260 37237
imp 37642 37242
imp 37643 89
imp 37644 89
imp 37641 37645
imp 37646 89
imp 37647 89
all 37648
imp 37649 89
imp 37650 89
all 37651
imp 37652 89
imp 37578 37653
s 37368
= 255 37655
imp 37656 89
all 37657
imp 37658 89
imp 37659 4080
all 37660
all 37661
all 37662
s 37378
* 37664 117
s 37665
= 939 37666
imp 37667 89
all 37668
imp 37669 89
* 1 37666
+ 37671 260
= 132 37672
imp 37673 89
all 37674
imp 37675 89
imp 37676 89
imp 37670 37677
imp 37678 89
* 37664 5
s 37680
= 956 37681
imp 37682 89
all 37683
imp 37684 89
* 1 37681
+ 37686 283
= 17 37687
imp 37688 89
all 37689
imp 37690 89
imp 37691 89
imp 37685 37692
imp 37693 89
imp 37694 89
imp 37679 37695
imp 37696 89
imp 37697 89
imp 37663 37698
imp 37699 89
imp 37700 89
imp 253 37701
imp 37702 89
imp 37703 89
imp 237 37704
imp 37705 89
imp 37706 89
all 37707
imp 37708 89
imp 37709 89
all 37710
imp 37711 89
imp 37712 89
all 37713
imp 37714 89
imp 37715 89
all 37716
imp 37717 89
+ 4042 2281
= 255 37719
imp 37720 89
all 37721
imp 37722 89
imp 37723 4995
all 37724
all 37725
all 37726
* 37514 117
s 37728
= 939 37729
imp 37730 89
all 37731
imp 37732 89
* 1 37729
+ 37734 260
= 132 37735
imp 37736 89
all 37737
imp 37738 89
imp 37739 89
imp 37733 37740
imp 37741 89
* 37514 5
s 37743
= 956 37744
imp 37745 89
all 37746
imp 37747 89
* 1 37744
+ 37749 283
= 17 37750
imp 37751 89
all 37752
imp 37753 89
imp 37754 89
imp 37748 37755
imp 37756 89
imp 37757 89
imp 37742 37758
imp 37759 89
imp 37760 89
imp 37727 37761
imp 37762 89
imp 37763 89
imp 253 37764
imp 37765 89
imp 37766 89
imp 237 37767
imp 37768 89
imp 37769 89
all 37770
imp 37771 89
imp 37772 89
all 37773
imp 37774 89
imp 37775 89
all 37776
imp 37777 89
imp 37778 89
all 37779
imp 37780 89
+ 1551 11585
= 117 37782
imp 37783 37329
imp 37784 89
imp 37785 89
imp 37781 37786
imp 37787 89
imp 37788 89
all 37789
imp 37790 89
imp 37791 89
all 37792
imp 37793 89
imp 37718 37794
all 37795
imp 1000 4148
all 37797
all 37798
all 37799
imp 37800 1179
imp 37801 89
imp 37802 89
imp 253 37803
imp 37804 89
imp 37805 89
imp 237 37806
imp 37807 89
imp 37808 89
all 37809
imp 37810 89
imp 37811 89
all 37812
imp 37813 89
imp 37814 89
all 37815
imp 37816 89
imp 37817 89
all 37818
imp 37819 89
imp 13682 1282
imp 37821 89
imp 37822 89
imp 253 37823
imp 37824 89
imp 37825 89
imp 237 37826
imp 37827 89
imp 37828 89
all 37829
imp 37830 89
imp 37831 89
all 37832
imp 37833 89
imp 37834 89
all 37835
imp 37836 89
imp 37837 89
all 37838
imp 37839 89
+ 28257 20229
= 117 37841
* 1 2032
+ 5 37843
= 17 37844
imp 37845 89
imp 37842 37846
imp 37847 89
imp 37848 89
imp 37840 37849
imp 37850 89
imp 37851 89
all 37852
imp 37853 89
imp 37854 89
all 37855
imp 37856 89
imp 37820 37857
all 37858
all 37859
imp 1000 4216
all 37861
all 37862
all 37863
imp 37864 1179
imp 37865 89
imp 37866 89
imp 253 37867
imp 37868 89
imp 37869 89
imp 237 37870
imp 37871 89
imp 37872 89
all 37873
imp 37874 89
imp 37875 89
all 37876
imp 37877 89
imp 37878 89
all 37879
imp 37880 89
imp 37881 89
all 37882
imp 37883 89
imp 14843 1282
imp 37885 89
imp 37886 89
imp 253 37887
imp 37888 89
imp 37889 89
imp 237 37890
imp 37891 89
imp 37892 89
all 37893
imp 37894 89
imp 37895 89
all 37896
imp 37897 89
imp 37898 89
all 37899
imp 37900 89
imp 37901 89
all 37902
imp 37903 89
+ 2049 1304
= 117 37905
* 1 2030
+ 5 37907
= 17 37908
imp 37909 89
imp 37906 37910
imp 37911 89
imp 37912 89
imp 37904 37913
imp 37914 89
imp 37915 89
all 37916
imp 37917 89
imp 37918 89
all 37919
imp 37920 89
imp 37884 37921
all 37922
all 37923
all 37924
spec 1326 896 4030
spec 37925 889 37926
spec 37860 19307 37927
spec 37796 117 37928
spec 37654 17 37929
imp 12029 3202
all 37931
all 37932
all 37933
imp 37934 12067
imp 37935 89
imp 37936 89
imp 253 37937
imp 37938 89
imp 37939 89
imp 237 37940
imp 37941 89
imp 37942 89
all 37943
imp 37944 89
imp 37945 89
all 37946
imp 37947 89
imp 37948 89
all 37949
imp 37950 89
imp 37951 89
all 37952
imp 37953 89
+ 293 938
+ 889 940
= 37956 1
+ 51 8228
+ 889 267
s 37959
= 1 37960
= 37960 1
+ 8228 51
+ 267 889
+ 37964 51
= 37965 1
+ 51 293
+ 260 37967
+ 267 238
+ 51 3549
= 37969 37970
+ 295 8
+ 5 3544
= 37972 37973
all 37974
spec 34 260 4030
spec 37975 51 37976
spec 37971 293 37977
+ 260 2273
+ 267 2674
= 37980 3549
spec 4573 51 4574
refl 37979
law 37983
subst 37981 2273 37967 37982 37984
+ 37964 1
+ 267 3428
= 37986 37987
+ 19290 1
= 37989 37972
all 37990
spec 23 260 4030
spec 37991 293 37992
spec 37988 51 37993
subst 37966 37979 37968 37985 37994
subst 37966 37968 37958 37978 37995
= 1 37965
+ 8228 0
s 37998
+ 37964 0
s 38000
= 38001 198
add0 8228
law 38003
refl 37999
law 38005
subst 38002 37998 8228 38004 38006
addS 8228 0
law 38008
subst 37966 37999 22246 38007 38009
refl 37963
law 38011
subst 37997 37963 22246 38010 38012
= 37960 198
spec 4573 260 4574
refl 19308
law 38016
subst 38014 19307 8228 38015 38017
subst 37962 22246 37963 38013 38018
subst 37962 37963 37958 37996 38019
subst 37961 19308 37958 38020 38017
+ 51 260
+ 293 38022
+ 51 267
+ 889 38024
= 38025 1
+ 51 19307
+ 51 37959
= 38028 238
refl 38027
law 38030
subst 38029 19307 8228 38015 38031
+ 889 238
+ 51 3428
= 38033 38034
+ 896 8
+ 5 4681
= 38036 38037
all 38038
spec 34 293 4030
spec 38039 51 38040
spec 38035 260 38041
subst 38026 38027 37958 38032 38042
= 37956 3428
= 940 1
+ 1 267
= 3549 38046
spec 15 260 4030
spec 38047 51 38048
+ 267 51
= 1 38050
= 38050 1
s 29621
+ 267 0
s 38054
= 38055 198
refl 38053
law 38057
subst 38056 29621 260 29623 38058
addS 260 0
law 38060
subst 38052 38053 938 38059 38061
refl 28988
law 38063
subst 38051 28988 938 38062 38064
subst 38045 28988 38022 38049 38065
refl 37955
law 38067
subst 38044 938 38022 38066 38068
subst 37957 38023 37958 38043 38069
subst 37957 37958 19308 38021 38070
subst 37954 37955 19308 38071 4030
mp 37512 37930 38072
* 896 295
* 38074 283
+ 35844 38075
= 132 38076
+ 34232 33657
= 117 38078
imp 38079 89
imp 38077 38080
imp 38081 89
* 894 293
* 38083 260
+ 35923 38084
= 283 38085
* 293 267
+ 34240 38087
= 132 38088
imp 38089 89
imp 38086 38090
imp 38091 89
* 1206 889
* 38093 267
+ 38074 38094
= 1 38095
subst 15859 283 37175 4030 18358
+ 37239 1207
= 38098 38095
* 38083 17
+ 33816 38100
= 5 38101
imp 38102 33823
imp 10489 3346
imp 38104 89
imp 38105 89
imp 253 38106
imp 38107 89
imp 38108 89
imp 237 38109
imp 38110 89
imp 38111 89
all 38112
imp 38113 89
imp 38114 89
all 38115
imp 38116 89
imp 38117 89
all 38118
imp 38119 89
imp 38120 89
all 38121
imp 38122 89
imp 10869 17882
imp 38124 89
imp 38125 89
imp 253 38126
imp 38127 89
imp 38128 89
imp 237 38129
imp 38130 89
imp 38131 89
all 38132
imp 38133 89
imp 38134 89
all 38135
imp 38136 89
imp 38137 89
all 38138
imp 38139 89
imp 38140 89
all 38141
imp 38142 89
= 1478 37589
imp 38144 89
all 38145
imp 38146 89
+ 37594 267
= 132 38148
imp 38149 89
all 38150
imp 38151 89
imp 38152 89
imp 38147 38153
imp 38154 89
imp 38155 37618
imp 38156 89
imp 38157 89
imp 37587 38158
imp 38159 89
imp 38160 89
imp 253 38161
imp 38162 89
imp 38163 89
imp 237 38164
imp 38165 89
imp 38166 89
all 38167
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
* 38093 117
+ 32409 38179
= 17 38180
+ 33917 13201
= 1 38182
imp 38183 89
imp 38181 38184
imp 38185 89
imp 38178 38186
imp 38143 38187
imp 11026 6453
imp 38189 89
imp 38190 89
imp 253 38191
imp 38192 89
imp 38193 89
imp 237 38194
imp 38195 89
imp 38196 89
all 38197
imp 38198 89
imp 38199 89
all 38200
imp 38201 89
imp 38202 89
all 38203
imp 38204 89
imp 38205 89
all 38206
imp 38207 89
* 1204 896
* 38209 132
+ 32411 38210
= 5 38211
* 894 132
+ 38213 13205
= 1 38214
imp 38215 89
imp 38212 38216
imp 38217 89
imp 37781 38218
imp 38208 38219
all 38220
imp 11177 17940
imp 38222 89
imp 38223 89
imp 253 38224
imp 38225 89
imp 38226 89
imp 237 38227
imp 38228 89
imp 38229 89
all 38230
imp 38231 89
imp 38232 89
all 38233
imp 38234 89
imp 38235 89
all 38236
imp 38237 89
imp 38238 89
all 38239
imp 38240 89
+ 4110 2686
= 255 38242
imp 38243 89
all 38244
imp 38245 89
imp 38246 5224
all 38247
all 38248
all 38249
* 37655 117
s 38251
= 939 38252
imp 38253 89
all 38254
imp 38255 89
* 1 38252
+ 38257 260
= 132 38258
imp 38259 89
all 38260
imp 38261 89
imp 38262 89
imp 38256 38263
imp 38264 89
* 37655 5
s 38266
= 956 38267
imp 38268 89
all 38269
imp 38270 89
* 1 38267
+ 38272 283
= 17 38273
imp 38274 89
all 38275
imp 38276 89
imp 38277 89
imp 38271 38278
imp 38279 89
imp 38280 89
imp 38265 38281
imp 38282 89
imp 38283 89
imp 38250 38284
imp 38285 89
imp 38286 89
imp 253 38287
imp 38288 89
imp 38289 89
imp 237 38290
imp 38291 89
imp 38292 89
all 38293
imp 38294 89
imp 38295 89
all 38296
imp 38297 89
imp 38298 89
all 38299
imp 38300 89
imp 38301 89
all 38302
imp 38303 89
* 1206 260
* 1533 894
* 38306 17
+ 38305 38307
= 5 38308
* 894 260
+ 32389 38310
= 1 38311
imp 38312 89
imp 38309 38313
imp 38314 89
imp 38304 38315
imp 38241 38316
all 38317
all 38318
+ 4179 3164
= 255 38320
imp 38321 89
all 38322
imp 38323 89
imp 38324 5479
all 38325
all 38326
all 38327
s 37579
* 38329 117
s 38330
= 939 38331
imp 38332 89
all 38333
imp 38334 89
* 1 38331
+ 38336 260
= 132 38337
imp 38338 89
all 38339
imp 38340 89
imp 38341 89
imp 38335 38342
imp 38343 89
* 38329 5
s 38345
= 956 38346
imp 38347 89
all 38348
imp 38349 89
* 1 38346
+ 38351 283
= 17 38352
imp 38353 89
all 38354
imp 38355 89
imp 38356 89
imp 38350 38357
imp 38358 89
imp 38359 89
imp 38344 38360
imp 38361 89
imp 38362 89
imp 38328 38363
imp 38364 89
imp 38365 89
imp 253 38366
imp 38367 89
imp 38368 89
imp 237 38369
imp 38370 89
imp 38371 89
all 38372
imp 38373 89
imp 38374 89
all 38375
imp 38376 89
imp 38377 89
all 38378
imp 38379 89
imp 38380 89
all 38381
imp 38382 89
* 1204 117
* 2032 1206
* 38385 17
+ 38384 38386
= 5 38387
* 1204 17
+ 38389 13587
= 1 38390
imp 38391 89
imp 38388 38392
imp 38393 89
imp 38383 38394
imp 11364 38395
all 38396
all 38397
all 38398
spec 38399 117 4030
spec 38319 17 38400
spec 38221 5 38401
spec 38188 1 38402
mp 38123 38403 4030
mp 37432 38404 4030
mp 38102 4030 4030
intro 38406
intro 38407
mp 38103 38405 38408
intro 38409
dne 38410
subst 1119 5 38101 38411 18906
* 38180 1204
+ 38413 11431
= 38414 38095
mp 33822 4030 4030
intro 38416
intro 38417
mp 38103 38405 38418
intro 38419
dne 38420
subst 18795 1 33821 38421 18804
* 1206 38182
+ 38413 38423
+ 8089 38094
= 38424 38425
* 117 1206
+ 38427 13486
subst 16156 267 38428 4030 25073
* 132 1204
+ 38430 13587
* 896 38431
* 38093 1
+ 38432 38433
= 38424 38434
+ 117 29680
subst 15026 260 38436 4030 15344
= 38424 1
* 894 1206
* 293 38439
* 17 38440
* 889 894
* 17 38442
* 293 894
* 117 38444
* 889 1206
* 117 38446
+ 38445 38447
+ 38443 38448
+ 38441 38449
* 889 38428
* 38083 38436
+ 38451 38452
* 117 1204
+ 132 38454
* 38093 38455
+ 38432 38456
= 1 38457
= 38457 1
+ 38443 38447
+ 38441 38445
+ 38460 38461
* 896 1206
* 117 38463
* 896 1204
* 132 38465
+ 38464 38466
* 1206 1204
* 889 38468
* 117 38469
* 132 38446
+ 38470 38471
+ 38467 38472
= 38473 1
+ 38441 38448
+ 38443 38475
+ 38470 1
+ 38464 38477
+ 38464 1
+ 38470 38479
= 38478 38480
* 894 1204
* 132 38482
+ 38483 8
+ 38483 1
+ 5 38485
= 38484 38486
all 38487
spec 34 38443 4030
spec 38488 38441 38489
spec 38481 38448 38490
+ 38447 38461
+ 38443 38492
+ 38466 38472
+ 38464 38494
= 38495 38479
= 38494 1
+ 38447 38445
+ 38441 38498
+ 38466 38471
+ 38470 38500
= 38501 38477
+ 38466 1
+ 1 38466
= 38503 38504
spec 15 38447 4030
spec 38505 38445 38506
refl 38499
law 38508
subst 38502 38498 38448 38507 38509
+ 38466 38477
+ 38470 38503
= 38511 38512
* 894 1533
* 283 38514
+ 38515 8
+ 38515 1
+ 5 38517
= 38516 38518
all 38519
spec 34 38447 4030
spec 38520 38441 38521
spec 38513 38445 38522
subst 38497 38499 38475 38510 38523
refl 38493
law 38525
subst 38496 38492 38475 38524 38526
+ 38467 1
+ 38464 38503
= 38528 38529
+ 38483 5
+ 38531 1
= 38532 38484
all 38533
spec 23 38443 4030
spec 38534 38447 38535
spec 38530 38461 38536
subst 38474 38493 38476 38527 38537
subst 38474 38476 38450 38491 38538
+ 38460 38452
+ 38467 38456
= 38541 38528
= 38456 1
+ 29680 117
* 38444 38544
+ 38454 132
* 38446 38546
= 38547 1
* 38444 29680
* 38444 117
+ 38549 38550
* 38446 38454
* 38446 132
+ 38552 38553
= 38554 1
+ 38441 38550
+ 38470 38553
= 38557 38477
= 38553 1
* 293 28644
* 132 1206
* 889 38561
= 38562 1
* 34319 894
spec 34987 894 34988
* 33736 894
* 13201 1206
= 38567 7142
refl 38566
law 38569
subst 38568 33736 34319 34359 38570
= 1 38567
spec 34999 894 35000
subst 38572 38566 38560 38573 38570
subst 38563 38566 38564 38571 38574
subst 38563 38564 38445 38565 38575
* 894 117
* 293 38577
* 1206 132
* 889 38579
= 38580 7545
= 11431 7142
spec 66 894 4030
spec 38582 117 38583
refl 38578
law 38585
subst 38581 38577 28644 38584 38586
* 38446 1
* 889 11431
= 38588 38589
spec 34760 894 34761
spec 38590 117 38591
subst 38559 38578 38560 38587 38592
subst 38559 38560 38445 38576 38593
refl 38556
law 38595
subst 38558 38550 38445 38594 38596
+ 1 38553
= 38554 38598
= 38552 1
* 17 38439
* 293 38601
* 117 38468
* 889 38603
= 38604 1
* 294 38439
spec 34744 38439 34745
* 28500 38439
* 33816 38468
* 1 38468
= 38609 38610
refl 38608
law 38612
subst 38611 28500 294 34447 38613
= 1 38609
spec 34756 38439 34762
subst 38615 38608 38602 38616 38613
subst 38605 38608 38606 38614 38617
subst 38605 38606 38441 38607 38618
* 894 29680
* 293 38620
* 1206 38454
* 889 38622
= 38623 7545
= 38622 1
* 895 1206
* 38427 1
* 117 11431
= 38627 38628
spec 34379 894 34380
spec 38629 1206 38630
* 13486 1206
* 13587 1204
= 38633 37239
spec 38582 17 38583
refl 38632
law 38636
subst 38634 13486 895 38635 38637
= 1 38633
* 13587 1
* 1206 391
= 38640 38641
* 1535 1
* 1204 59
= 38643 38644
all 38645
spec 86 894 4030
spec 38646 17 38647
spec 38642 1206 38648
subst 38639 38632 38620 38649 38637
subst 38625 38632 38626 38638 38650
subst 38625 38626 38601 38631 38651
refl 38621
law 38653
subst 38624 38620 38601 38652 38654
spec 38590 29680 38591
subst 38600 38621 38602 38655 38656
subst 38600 38602 38441 38619 38657
refl 38551
law 38659
subst 38599 38549 38441 38658 38660
subst 38555 38556 38461 38597 38661
+ 38454 1
* 38446 38663
+ 38552 38588
= 38664 38665
* 38465 8
* 38465 5
* 38465 1
+ 38668 38669
= 38667 38670
all 38671
spec 74 38444 4030
spec 38672 29680 38673
spec 38666 117 38674
subst 38548 38551 38461 38662 38675
* 38444 38436
* 38446 38455
= 38678 38588
spec 9010 29680 9011
refl 38677
law 38681
subst 38679 38436 38544 38680 38682
* 1 38455
= 38456 38684
spec 38582 293 38583
refl 38452
law 38687
subst 38685 38083 38444 38686 38688
subst 38543 38677 38545 38683 38689
subst 38543 38545 38461 38676 38690
refl 38540
law 38692
subst 38542 38452 38461 38691 38693
+ 1 38456
= 38457 38695
= 38432 1
+ 895 38427
* 889 38698
+ 38427 38430
* 896 38700
= 38701 1
* 889 895
* 889 38427
+ 38703 38704
* 896 38427
* 896 38430
+ 38706 38707
= 38708 1
+ 38443 38704
+ 38464 38707
= 38711 38479
= 38707 1
* 28499 1206
* 32414 1
* 132 8089
= 38715 38716
spec 34302 889 34303
spec 38717 1206 38718
* 33816 1206
* 32409 1204
= 38721 37239
spec 14327 117 14328
refl 38720
law 38724
subst 38722 33816 28499 38723 38725
= 1 38721
* 32409 1
* 896 1775
= 38728 38729
* 8204 1
* 894 59
= 38731 38732
all 38733
spec 86 889 4030
spec 38734 117 38735
spec 38730 1206 38736
subst 38727 38720 38704 38737 38725
subst 38713 38720 38714 38726 38738
subst 38713 38714 38447 38719 38739
refl 38710
law 38741
subst 38712 38704 38447 38740 38742
+ 1 38707
= 38708 38744
= 38706 1
* 28503 894
* 28562 1
* 117 8089
= 38748 38749
spec 34379 889 34380
spec 38750 894 38751
* 28563 894
* 33917 1206
= 38754 7142
spec 14327 17 14328
refl 38753
law 38757
subst 38755 28563 28503 38756 38758
= 1 38754
* 33917 1
* 896 391
= 38761 38762
spec 38734 17 38735
spec 38763 894 38764
subst 38760 38753 38703 38765 38758
subst 38746 38753 38747 38759 38766
subst 38746 38747 38443 38752 38767
refl 38705
law 38769
subst 38745 38703 38443 38768 38770
subst 38709 38710 38460 38743 38771
+ 38427 1
* 896 38773
+ 38706 8089
= 38774 38775
* 894 8
+ 8204 8206
= 38777 38778
all 38779
spec 74 889 4030
spec 38780 895 38781
spec 38776 38427 38782
subst 38702 38705 38460 38772 38783
= 38432 8089
= 38431 1
+ 38427 895
+ 38430 1
+ 1 38430
= 38788 38789
spec 15 38427 4030
spec 38790 895 38791
= 38431 38788
refl 38428
law 38794
subst 38793 13486 895 38635 38795
subst 38786 38787 38698 38792 38796
refl 38451
law 38798
subst 38785 38428 38698 38797 38799
subst 38697 38699 38460 38784 38800
refl 38453
law 38802
subst 38696 38451 38460 38801 38803
subst 38459 38540 38462 38694 38804
subst 38459 38462 38450 38539 38805
subst 38458 38453 38450 38806 38803
+ 38441 38447
+ 38443 38445
+ 38808 38809
+ 38470 38466
+ 38464 38471
+ 38811 38812
= 38813 1
+ 38447 38809
+ 38441 38815
+ 38466 38812
+ 38470 38817
= 38818 38477
= 38817 1
+ 38443 38498
+ 38464 38500
= 38822 38479
refl 38821
law 38824
subst 38823 38498 38448 38507 38825
+ 38466 38479
= 38827 38529
spec 38520 38443 38521
spec 38828 38445 38829
subst 38820 38821 38449 38826 38830
refl 38816
law 38832
subst 38819 38815 38449 38831 38833
+ 38811 1
= 38835 38512
* 1204 1533
* 896 38837
* 132 38838
+ 38839 5
+ 38840 1
+ 38839 8
= 38841 38842
all 38843
spec 23 38441 4030
spec 38844 38447 38845
spec 38836 38809 38846
subst 38814 38816 38450 38834 38847
* 894 33821
+ 38808 38849
+ 38811 38423
= 38851 38835
= 38423 1
+ 28503 34319
* 894 38854
+ 28562 14286
* 1206 38856
= 38857 1
* 894 28503
* 894 34319
+ 38859 38860
* 1206 28562
* 1206 14286
+ 38862 38863
= 38864 1
+ 38443 38860
+ 38464 38863
= 38867 38479
= 38863 1
* 117 38083
* 132 38093
= 38871 1775
refl 38870
law 38873
subst 38872 38083 38444 38686 38874
* 28644 293
* 38561 1
* 132 11431
= 38877 38878
spec 34302 894 34303
spec 38879 293 38880
* 38577 293
* 38579 889
= 38883 14321
refl 38882
law 38885
subst 38884 38577 28644 38584 38886
= 1 38883
* 38579 1
* 1206 1775
= 38889 38890
spec 38646 117 38647
spec 38891 293 38892
subst 38888 38882 38860 38893 38886
subst 38869 38882 38876 38887 38894
subst 38869 38876 38870 38881 38895
subst 38869 38870 38445 38875 38896
refl 38866
law 38898
subst 38868 38860 38445 38897 38899
+ 1 38863
= 38864 38901
= 38862 1
* 894 889
* 17 38904
* 1206 896
* 117 38906
= 38907 391
spec 38582 889 38583
refl 38905
law 38910
subst 38908 38904 38442 38909 38911
* 895 889
spec 38629 889 38630
* 13486 889
* 13587 896
= 38916 14326
refl 38915
law 38918
subst 38917 13486 895 38635 38919
= 1 38916
spec 38642 889 38648
subst 38921 38915 38859 38922 38919
subst 38903 38915 38913 38920 38923
subst 38903 38913 38905 38914 38924
subst 38903 38905 38443 38912 38925
refl 38861
law 38927
subst 38902 38859 38443 38926 38928
subst 38865 38866 38809 38900 38929
+ 28562 1
* 1206 38931
+ 38862 11431
= 38932 38933
* 1204 8
+ 1535 11585
= 38935 38936
all 38937
spec 74 894 4030
spec 38938 28503 38939
spec 38934 34319 38940
subst 38858 38861 38809 38930 38941
= 38423 11431
= 38182 1
+ 28503 33736
+ 28562 13201
= 38946 38931
refl 38945
law 38948
subst 38947 33736 34319 34359 38949
+ 1 13201
= 38182 38951
refl 33821
law 38953
subst 38952 28563 28503 38756 38954
subst 38944 38945 38854 38950 38955
refl 38849
law 38957
subst 38943 33821 38854 38956 38958
subst 38853 38855 38809 38942 38959
refl 38850
law 38961
subst 38852 38849 38809 38960 38962
+ 1 38423
= 38424 38964
* 38101 1206
= 38413 1
* 17 38444
+ 38968 28499
* 38969 1206
+ 38447 32414
* 38971 1204
= 38972 1
* 38968 1206
+ 38974 38714
* 38447 1204
* 32414 1204
+ 38976 38977
= 38978 1
+ 38441 38714
+ 38470 38977
= 38981 38477
refl 38980
law 38983
subst 38982 38714 38447 38719 38984
+ 1 38977
= 38978 38986
= 38976 1
* 38444 1206
* 17 38989
* 38446 1204
* 117 38991
= 38992 391
spec 38590 1206 38591
refl 38990
law 38995
subst 38993 38989 38440 38994 38996
* 38447 1
* 117 38588
= 38998 38999
spec 34379 38444 34380
spec 39000 1206 39001
subst 38988 38990 38441 38997 39002
refl 38975
law 39004
subst 38987 38974 38441 39003 39005
subst 38979 38980 38808 38985 39006
* 38971 1
+ 38998 38715
= 39008 39009
+ 38466 5
* 39011 1
* 38466 1
+ 39013 59
= 39012 39014
all 39015
spec 80 38968 4030
spec 39016 28499 39017
spec 39010 1206 39018
subst 38973 38975 38808 39007 39019
= 38413 37239
= 38180 1
+ 28499 38968
+ 32414 1
+ 1 32414
= 39024 39025
spec 15 28499 4030
spec 39026 38968 39027
+ 28499 38100
+ 32414 38179
= 39030 39024
= 38179 1
* 38444 17
* 38446 117
= 39034 1
* 293 895
= 38704 1
* 294 894
spec 34744 894 34745
* 28500 894
= 38720 7142
refl 39040
law 39042
subst 39041 28500 294 34447 39043
= 1 38720
spec 34756 894 34762
subst 39045 39040 39036 39046 39043
subst 39037 39040 39038 39044 39047
subst 39037 39038 38968 39039 39048
* 293 13486
* 889 13587
= 39051 7545
refl 39050
law 39053
subst 39052 13486 895 38635 39054
spec 38590 17 38591
subst 39035 39050 39036 39055 39056
subst 39035 39036 38968 39049 39057
= 38179 2006
refl 38100
law 39060
subst 39059 38083 38444 38686 39061
subst 39032 39033 38968 39058 39062
refl 39029
law 39064
subst 39031 38100 38968 39063 39065
+ 1 38179
= 38180 39067
refl 38101
law 39069
subst 39068 33816 28499 38723 39070
subst 39022 39029 39023 39066 39071
subst 39022 39023 38969 39028 39072
refl 38966
law 39074
subst 39021 38101 38969 39073 39075
subst 38967 38970 38808 39020 39076
+ 38966 38849
refl 39078
law 39079
subst 38965 38966 38808 39077 39080
subst 38438 38850 38810 38963 39081
subst 38438 38810 38450 38848 39082
subst 38438 38450 38453 38807 39083
subst 38435 38436 260 38437 39084
subst 38426 38428 267 38429 39085
subst 38415 33821 1 38422 39086
subst 38099 38101 5 38412 39087
subst 38096 37175 283 38097 39088
mp 38086 4030 39089
* 896 267
* 889 295
+ 39091 39092
= 1 39093
subst 3386 132 37177 4030 23411
+ 1 1223
= 39096 39093
+ 38180 37239
= 39098 39093
* 38182 1204
+ 38180 39100
+ 39091 7545
= 39101 39102
* 889 38431
+ 8089 39104
= 39101 39105
= 39101 1
* 17 38446
* 293 1206
* 117 39109
+ 39110 28499
+ 39108 39111
+ 38968 39112
* 889 38436
* 293 38428
+ 39114 39115
* 896 38455
+ 39117 39104
= 1 39118
= 39118 1
+ 39108 28499
+ 38968 39110
+ 39121 39122
* 117 38465
+ 39124 32414
* 889 1204
* 132 39126
+ 38447 39127
+ 39125 39128
= 39129 1
+ 38968 39111
+ 39108 39131
+ 38447 1
+ 39124 39133
+ 39124 1
+ 38447 39135
= 39134 39136
* 132 38514
+ 39138 8
+ 39138 1
+ 5 39140
= 39139 39141
all 39142
spec 34 39108 4030
spec 39143 38968 39144
spec 39137 39111 39145
+ 28499 39122
+ 39108 39147
+ 32414 39128
+ 39124 39149
= 39150 39135
= 39149 1
+ 28499 39110
+ 38968 39153
+ 32414 39127
+ 38447 39155
= 39156 39133
spec 39026 39110 39027
refl 39154
law 39159
subst 39157 39153 39111 39158 39160
+ 32414 39133
+ 38447 39024
= 39162 39163
+ 32699 8
+ 32699 1
+ 5 39166
= 39165 39167
all 39168
spec 34 28499 4030
spec 39169 38968 39170
spec 39164 39110 39171
subst 39152 39154 39131 39161 39172
refl 39148
law 39174
subst 39151 39147 39131 39173 39175
+ 39125 1
+ 39124 39024
= 39177 39178
+ 39138 5
+ 39180 1
= 39181 39139
all 39182
spec 23 39108 4030
spec 39183 28499 39184
spec 39179 39122 39185
subst 39130 39148 39132 39176 39186
subst 39130 39132 39113 39146 39187
+ 39121 39115
+ 39125 39104
= 39190 39177
= 39104 1
* 293 38698
* 889 38700
= 39194 1
* 293 38427
+ 39036 39196
* 889 38430
+ 38704 39198
= 39199 1
+ 38968 39196
+ 38447 39198
= 39202 39133
= 39198 1
* 34319 1206
spec 34987 1206 34988
* 33736 1206
* 13201 1204
= 39208 37239
refl 39207
law 39210
subst 39209 33736 34319 34359 39211
= 1 39208
spec 34999 1206 35000
subst 39213 39207 39196 39214 39211
subst 39204 39207 39205 39212 39215
subst 39204 39205 39110 39206 39216
refl 39201
law 39218
subst 39203 39196 39110 39217 39219
+ 1 39198
= 39199 39221
refl 39197
law 39223
subst 39222 39036 38968 39049 39224
subst 39200 39201 39122 39220 39225
* 889 38773
+ 38704 7545
= 39227 39228
spec 35043 895 35044
spec 39229 38427 39230
subst 39195 39197 39122 39226 39231
= 39104 7545
refl 39115
law 39234
subst 39233 38428 38698 38797 39235
subst 39192 39193 39122 39232 39236
refl 39189
law 39238
subst 39191 39115 39122 39237 39239
+ 1 39104
= 39118 39241
= 39117 1
* 889 38544
* 896 38546
= 39245 1
* 889 29680
+ 39247 33816
* 896 38454
+ 39249 32409
= 39250 1
+ 39108 33816
+ 39124 32409
= 39253 39135
refl 39252
law 39255
subst 39254 33816 28499 38723 39256
+ 1 32409
= 39250 39258
= 39249 1
* 28503 1206
spec 38750 1206 38751
* 28563 1206
* 33917 1204
= 39264 37239
refl 39263
law 39266
subst 39265 28563 28503 38756 39267
= 1 39264
spec 38763 1206 38764
subst 39269 39263 39247 39270 39267
subst 39260 39263 39261 39268 39271
subst 39260 39261 39108 39262 39272
refl 39248
law 39274
subst 39259 39247 39108 39273 39275
subst 39251 39252 39121 39257 39276
* 896 38663
+ 39249 8089
= 39278 39279
spec 38780 29680 38781
spec 39280 117 39281
subst 39246 39248 39121 39277 39282
= 39117 8089
refl 39114
law 39285
subst 39284 38436 38544 38680 39286
subst 39243 39244 39121 39283 39287
refl 39116
law 39289
subst 39242 39114 39121 39288 39290
subst 39120 39189 39123 39240 39291
subst 39120 39123 39113 39188 39292
subst 39119 39116 39113 39293 39290
+ 39108 39110
+ 38969 39295
+ 39124 39127
+ 38971 39297
= 39298 1
+ 28499 39295
+ 38968 39300
+ 32414 39297
+ 38447 39302
= 39303 39133
= 39302 1
+ 39108 39153
+ 39124 39155
= 39307 39135
refl 39306
law 39309
subst 39308 39153 39111 39158 39310
+ 32414 39135
= 39312 39178
spec 39169 39108 39170
spec 39313 39110 39314
subst 39305 39306 39112 39311 39315
refl 39301
law 39317
subst 39304 39300 39112 39316 39318
+ 38971 1
= 39320 39163
+ 39011 1
+ 38466 8
= 39322 39323
all 39324
spec 23 38968 4030
spec 39325 28499 39326
spec 39321 39295 39327
subst 39299 39301 39113 39319 39328
* 33821 1206
+ 38969 39330
+ 38971 39100
= 39332 39320
= 39100 1
* 38854 1206
* 38856 1204
= 39336 1
+ 39261 39205
* 28562 1204
* 14286 1204
+ 39339 39340
= 39341 1
+ 39108 39205
+ 39124 39340
= 39344 39135
refl 39343
law 39346
subst 39345 39205 39110 39206 39347
+ 1 39340
= 39341 39349
refl 39338
law 39351
subst 39350 39261 39108 39262 39352
subst 39342 39343 39295 39348 39353
* 38856 1
+ 38748 34985
= 39355 39356
* 132 894
+ 39358 5
* 39359 1
* 39358 1
+ 39361 59
= 39360 39362
all 39363
spec 80 28503 4030
spec 39364 34319 39365
spec 39357 1206 39366
subst 39337 39338 39295 39354 39367
= 39100 37239
refl 39330
law 39370
subst 39369 33821 38854 38956 39371
subst 39334 39335 39295 39368 39372
refl 39331
law 39374
subst 39333 39330 39295 39373 39375
+ 1 39100
= 39101 39377
+ 38101 39330
refl 39379
law 39380
subst 39378 38101 38969 39073 39381
subst 39107 39331 39296 39376 39382
subst 39107 39296 39113 39329 39383
subst 39107 39113 39116 39294 39384
subst 39106 38436 260 38437 39385
subst 39103 38428 267 38429 39386
subst 39099 33821 1 38422 39387
subst 39097 38101 5 38412 39388
subst 39094 37177 132 39095 39389
mp 38089 39090 39390
intro 39391
intro 39392
mp 37434 4030 4030
intro 39394
intro 39395
mp 37436 4030 39396
intro 39397
dne 39398
mp 37434 39393 39399
intro 39400
mp 37433 4030 4030
intro 39402
intro 39403
mp 37436 4030 39404
intro 39405
dne 39406
mp 37433 39401 39407
intro 39408
mp 37437 4030 4030
intro 39410
intro 39411
mp 37439 4030 39412
intro 39413
dne 39414
mp 37437 39409 39415
intro 39416
mp 37432 4030 4030
intro 39418
intro 39419
mp 37439 4030 39420
intro 39421
dne 39422
mp 37432 39417 39423
intro 39424
mp 37440 39425 4030
mp 38092 4030 39426
intro 39427
gen 39428
mp 37442 4030 39429
intro 39430
dne 39431
mp 38082 4030 39432
intro 39433
gen 39434
mp 37445 38073 39435
intro 39436
dne 39437
intro 39438
mp 37062 4030 4030
intro 39440
intro 39441
mp 37064 4030 39442
intro 39443
dne 39444
mp 37062 39439 39445
intro 39446
mp 37061 4030 4030
intro 39448
intro 39449
mp 37064 4030 39450
intro 39451
dne 39452
mp 37061 39447 39453
intro 39454
mp 37065 4030 4030
intro 39456
intro 39457
mp 37067 4030 39458
intro 39459
dne 39460
mp 37065 39455 39461
intro 39462
mp 37060 4030 4030
intro 39464
intro 39465
mp 37067 4030 39466
intro 39467
dne 39468
mp 37060 39463 39469
intro 39470
mp 37068 39471 4030
mp 37367 4030 39472
intro 39473
gen 39474
mp 37070 4030 39475
intro 39476
dne 39477
mp 37358 4030 39478
intro 39479
gen 39480
mp 37073 37350 39481
intro 39482
dne 39483
intro 39484
intro 39485
gen 39486
gen 39487
gen 39488
gen 39489
intro 39490
gen 39491
mp 36715 37036 39492
intro 39493
gen 39494
gen 39495
gen 39496
gen 39497
gen 39498
mp 2182 36590 39499
intro 39500
imp 1199 2022
all 39502
all 39503
imp 2025 39504
all 39505
imp 1417 2002
all 39507
all 39508
ind 2025
* 117 491
+ 39511 51
= 1999 39512
imp 259 933
all 39514
all 39515
all 39516
= 1478 224
imp 39518 89
all 39519
imp 39520 89
+ 229 267
= 132 39522
imp 39523 89
all 39524
imp 39525 89
imp 39526 89
imp 39521 39527
imp 39528 89
imp 39529 1394
imp 39530 89
imp 39531 89
imp 39517 39532
imp 39533 89
imp 39534 89
imp 253 39535
imp 39536 89
imp 39537 89
imp 237 39538
imp 39539 89
imp 39540 89
all 39541
imp 39542 89
imp 39543 89
all 39544
imp 39545 89
imp 39546 89
all 39547
imp 39548 89
imp 39549 89
all 39550
imp 39551 89
= 17 51
imp 39553 197
imp 39554 89
imp 39552 39555
imp 259 29716
all 39557
all 39558
all 39559
imp 39560 1397
imp 39561 89
imp 39562 89
imp 253 39563
imp 39564 89
imp 39565 89
imp 237 39566
imp 39567 89
imp 39568 89
all 39569
imp 39570 89
imp 39571 89
all 39572
imp 39573 89
imp 39574 89
all 39575
imp 39576 89
imp 39577 89
all 39578
imp 39579 89
imp 39580 1420
all 39581
+ 1205 1329
s 39583
+ 39584 1
= 39585 302
imp 39586 89
all 39587
imp 39588 89
+ 307 39583
= 267 39590
imp 39591 89
all 39592
imp 39593 89
imp 39594 89
imp 39589 39595
imp 39596 89
imp 39597 1239
imp 39598 89
imp 292 39599
imp 276 39600
imp 259 39601
all 39602
all 39603
all 39604
imp 39605 1397
imp 39606 89
imp 39607 89
imp 253 39608
imp 39609 89
imp 39610 89
imp 237 39611
imp 39612 89
imp 39613 89
all 39614
imp 39615 89
imp 39616 89
all 39617
imp 39618 89
imp 39619 89
all 39620
imp 39621 89
imp 39622 89
all 39623
imp 39624 89
imp 39625 1420
all 39626
all 39627
spec 1424 117 4030
spec 39628 17 39629
spec 39582 5 39630
spec 39556 1 39631
mp 1417 39632 4030
mp 1418 4030 4030
intro 39634
intro 39635
mp 1419 39633 39636
intro 39637
dne 39638
subst 1119 5 51 39639 18906
= 26614 2021
mp 196 4030 4030
intro 39642
intro 39643
mp 1419 39633 39644
intro 39645
dne 39646
subst 18795 1 0 39647 18804
= 26614 1
* 0 0
* 17 39650
+ 39651 51
* 117 39650
+ 39653 51
= 1 39654
= 39654 1
+ 0 51
spec 3 51 4030
= 39654 2018
= 39653 1
mul0 17
law 39661
= 39653 391
mul0 0
law 39664
refl 39651
law 39666
subst 39663 39650 0 39665 39667
subst 39660 31315 0 39662 39668
refl 39652
law 39670
subst 39659 39651 0 39669 39671
subst 39656 39657 51 39658 39672
subst 39655 39652 51 39673 39671
subst 39649 51 39652 39674 26619
subst 39641 0 1 39648 39675
subst 39513 51 5 39640 39676
intro 39677
gen 39678
gen 39679
mp 39509 39510 39680
* 132 491
+ 39682 51
= 34526 39683
= 1996 36279
= 1999 36310
subst 2890 117 1305 4030 9103
* 30029 30029
= 39688 36281
* 283 1999
+ 39690 51
= 491 39691
= 29037 28988
= 34526 36281
+ 13490 3519
* 39695 39695
+ 17 28809
* 39697 39697
* 260 39698
+ 39699 51
= 39696 39700
imp 39694 39701
imp 39693 39702
= 29047 38050
* 29775 29775
* 29778 29778
* 267 39706
+ 39707 51
= 39705 39708
imp 36286 39709
imp 39704 39710
all 39711
= 3726 1997
+ 316 70
* 39714 39714
* 29841 29841
* 17 39716
+ 39717 51
= 39715 39718
imp 2002 39719
imp 39713 39720
all 39721
all 39722
spec 2016 260 4030
spec 39723 283 39724
spec 39712 5 39725
spec 39703 1 39726
mp 2185 39727 4030
imp 30022 39694
spec 36288 5 4030
spec 39729 1 39730
mp 1302 39731 4030
mp 39692 39728 39732
subst 39689 1308 17 29971 39733
subst 39686 1305 117 39687 39734
intro 39735
mp 1309 39736 30124
intro 39737
mp 1306 39738 30132
intro 39739
mp 1312 39740 30140
intro 39741
mp 1302 39742 30148
intro 39743
mp 1315 39744 4030
mp 39685 4030 39745
intro 39746
gen 39747
mp 1317 4030 39748
intro 39749
dne 39750
mp 39684 4030 39751
intro 39752
gen 39753
mp 1320 29970 39754
intro 39755
dne 39756
intro 39757
gen 39758
gen 39759
intro 39760
gen 39761
mp 39506 39681 39762
intro 39763
gen 39764
gen 39765
mp 2029 39501 39766
intro 39767
+ 34421 153
* 39769 39769
= 39770 1
* 1996 491
* 500 5
* 39773 1
* 221 39774
+ 39772 39775
* 34526 1999
+ 39776 39777
* 34251 34526
* 1906 17
* 39780 5
* 221 39781
+ 39779 39782
+ 39783 39772
= 39784 1
* 17 491
+ 39786 39775
* 17 1996
* 39788 1999
+ 39787 39789
+ 39790 51
* 117 34526
+ 39792 39782
* 117 34251
* 39794 491
+ 39793 39795
+ 39796 51
= 39797 1
* 1 39788
* 1 39799
* 5 34792
* 1 39801
* 5 2511
+ 39802 39803
+ 39802 39804
+ 39800 39805
+ 51 39806
* 32733 32733
* 117 39808
+ 39809 51
= 1 39810
= 39810 1
+ 39806 51
* 5 39794
* 5 39814
* 17 34323
* 5 39816
* 17 34792
+ 39817 39818
+ 39817 39819
+ 39815 39820
+ 39821 51
= 39822 1
+ 51 39805
+ 39800 39824
+ 39815 238
+ 39815 1
+ 51 39827
= 39826 39828
* 132 35692
* 17 39830
* 17 39831
+ 39832 8
+ 39832 1
+ 5 39834
= 39833 39835
all 39836
spec 34 39800 4030
spec 39837 51 39838
spec 39829 39805 39839
+ 39805 51
+ 39800 39841
+ 39820 51
+ 39815 39843
= 39844 39827
= 39843 1
+ 51 39804
+ 39802 39847
+ 39817 238
+ 39817 1
+ 51 39850
= 39849 39851
* 117 34325
* 17 39853
+ 39854 8
+ 39854 1
+ 5 39856
= 39855 39857
all 39858
spec 34 39802 4030
spec 39859 51 39860
spec 39852 39804 39861
+ 39804 51
+ 39802 39863
+ 39819 51
+ 39817 39865
= 39866 39850
= 39865 1
+ 51 39803
+ 39802 39869
spec 39852 39803 39861
+ 39803 51
+ 39802 39872
+ 39818 51
+ 39817 39874
= 39875 39850
+ 39818 1
+ 1 39818
= 39877 39878
spec 15 39803 4030
spec 39879 51 39880
refl 39873
law 39882
subst 39876 39872 39869 39881 39883
+ 39819 1
+ 39817 39877
= 39885 39886
+ 39854 5
+ 39888 1
= 39889 39855
all 39890
spec 23 39802 4030
spec 39891 39803 39892
spec 39887 51 39893
subst 39868 39873 39870 39884 39894
subst 39868 39870 39847 39871 39895
refl 39864
law 39897
subst 39867 39863 39847 39896 39898
+ 39820 1
+ 39817 39885
= 39900 39901
spec 39891 39804 39892
spec 39902 51 39903
subst 39846 39864 39848 39899 39904
subst 39846 39848 39824 39862 39905
refl 39842
law 39907
subst 39845 39841 39824 39906 39908
+ 39821 1
+ 39815 39900
= 39910 39911
+ 39832 5
+ 39913 1
= 39914 39833
all 39915
spec 23 39800 4030
spec 39916 39805 39917
spec 39912 51 39918
subst 39823 39842 39825 39909 39919
subst 39823 39825 39807 39840 39920
= 39810 2018
= 39809 1
* 1 1996
* 1 39924
* 1 2003
+ 39926 491
+ 39926 39927
+ 39925 39928
* 17 39929
* 5 34251
* 5 39931
* 5 34421
+ 39933 34526
+ 39933 39934
+ 39932 39935
* 117 39936
= 39937 1
* 17 39925
* 17 39928
+ 39939 39940
* 117 39932
* 117 39935
+ 39942 39943
= 39944 1
+ 39800 39940
+ 39815 39943
= 39947 39827
= 39943 1
* 17 39926
* 17 39927
+ 39950 39951
* 117 39933
* 117 39934
+ 39953 39954
= 39955 1
+ 39802 39951
+ 39817 39954
= 39958 39850
= 39954 1
+ 39950 39786
+ 39953 39792
= 39962 1
+ 39802 39786
+ 39817 39792
= 39965 39850
= 39792 1
* 5 69
* 17 500
= 39969 70
= 391 2006
spec 66 17 4030
spec 39971 5 39972
refl 39968
law 39974
subst 39970 69 2511 39973 39975
* 2511 5
* 34792 1
* 17 391
= 39978 39979
* 153 1
* 117 59
= 39981 39982
all 39983
spec 86 5 4030
spec 39984 17 39985
spec 39980 5 39986
* 69 5
* 500 17
= 39989 25650
refl 39988
law 39991
subst 39990 69 2511 39973 39992
= 1 39989
* 500 1
* 117 70
= 39995 39996
spec 34379 5 34380
spec 39997 5 39998
subst 39994 39988 39786 39999 39992
subst 39967 39988 39977 39993 40000
subst 39967 39977 39968 39987 40001
subst 39967 39968 39803 39976 40002
refl 39964
law 40004
subst 39966 39786 39803 40003 40005
+ 1 39792
= 39962 40007
= 39953 1
* 17 2003
* 1 40010
* 117 34421
* 5 40012
= 40013 59
= 40012 1
* 2511 117
spec 39980 117 39986
* 69 117
* 500 132
= 40019 33345
refl 40018
law 40021
subst 40020 69 2511 39973 40022
= 1 40019
spec 39997 117 39998
subst 40024 40018 40010 40025 40022
subst 40015 40018 40016 40023 40026
subst 40015 40016 39801 40017 40027
refl 40011
law 40029
subst 40014 40010 39801 40028 40030
* 25650 2003
* 2003 1
* 5 391
= 40033 40034
spec 85 17 14336
spec 40035 2003 40036
* 70 2003
* 153 34421
* 1 34421
= 40039 40040
spec 39971 1 39972
refl 40038
law 40043
subst 40041 70 25650 40042 40044
= 1 40039
spec 34379 1 34380
spec 39983 2003 40047
subst 40046 40038 39950 40048 40044
subst 40009 40038 40032 40045 40049
subst 40009 40032 40011 40037 40050
subst 40009 40011 39802 40031 40051
refl 39961
law 40053
subst 40008 39950 39802 40052 40054
subst 39963 39964 39804 40006 40055
+ 39933 1
* 117 40057
+ 39953 391
= 40058 40059
= 14975 14980
all 40061
spec 74 17 4030
spec 40062 39926 40063
spec 40060 491 40064
subst 39960 39961 39804 40056 40065
refl 39957
law 40067
subst 39959 39951 39804 40066 40068
+ 1 39954
= 39955 40070
refl 39952
law 40072
subst 40071 39950 39802 40052 40073
subst 39956 39957 39805 40069 40074
spec 40060 39927 40064
subst 39949 39952 39805 40075 40076
refl 39946
law 40078
subst 39948 39940 39805 40077 40079
+ 1 39943
= 39944 40081
= 39942 1
* 17 39924
* 1 40084
* 117 39931
* 5 40086
= 40087 59
= 40086 1
* 25650 1996
spec 40035 1996 40036
* 70 1996
* 153 34251
* 1 34251
= 40093 40094
refl 40092
law 40096
subst 40095 70 25650 40042 40097
= 1 40093
spec 39983 1996 40047
subst 40099 40092 40084 40100 40097
subst 40089 40092 40090 40098 40101
subst 40089 40090 39799 40091 40102
refl 40085
law 40104
subst 40088 40084 39799 40103 40105
* 25650 39924
spec 40035 39924 40036
* 70 39924
* 153 39931
* 1 39931
= 40110 40111
refl 40109
law 40113
subst 40112 70 25650 40042 40114
= 1 40110
spec 39983 39924 40047
subst 40116 40109 39939 40117 40114
subst 40083 40109 40107 40115 40118
subst 40083 40107 40085 40108 40119
subst 40083 40085 39800 40106 40120
refl 39941
law 40122
subst 40082 39939 39800 40121 40123
subst 39945 39946 39806 40080 40124
+ 39932 1
* 117 40126
+ 39942 391
= 40127 40128
spec 40062 39925 40063
spec 40129 39928 40130
subst 39938 39941 39806 40125 40131
= 39809 391
= 39808 1
+ 2006 5
* 40135 40135
+ 13217 17
* 40137 40137
= 40138 1
+ 39925 39926
+ 40140 39927
+ 39932 39933
+ 40142 1
+ 39932 40057
= 40143 40144
* 17 35692
* 17 40146
+ 40147 5
+ 40148 1
+ 40147 8
= 40149 40150
all 40151
spec 23 39925 4030
spec 40152 39926 40153
spec 40145 39927 40154
* 2006 40135
* 5 40135
+ 40156 40157
* 13217 40137
* 17 40137
+ 40159 40160
= 40161 1
+ 40140 40157
+ 40142 40160
= 40164 40143
= 40160 1
* 5 2006
+ 40167 491
* 17 13217
+ 40169 34526
+ 1 34526
= 40170 40171
= 40169 1
* 64 117
* 2511 1
* 5 70
= 40175 40176
spec 85 5 14336
spec 40177 117 40178
* 59 117
* 69 132
= 40181 33345
= 70 25650
spec 66 5 4030
spec 40183 1 40184
refl 40180
law 40186
subst 40182 59 64 40185 40187
= 1 40181
spec 39984 1 39985
spec 84 117 40190
subst 40189 40180 40167 40191 40187
subst 40173 40180 40174 40188 40192
subst 40173 40174 39926 40179 40193
refl 40168
law 40195
subst 40172 40167 39926 40194 40196
+ 13217 1
* 17 40198
+ 40169 70
= 40199 40200
* 117 8
+ 153 391
= 40202 40203
all 40204
spec 74 5 4030
spec 40205 2006 40206
spec 40201 5 40207
subst 40166 40168 39927 40197 40208
refl 40163
law 40210
subst 40165 40157 39927 40209 40211
+ 1 40160
= 40161 40213
= 40159 1
* 2006 2006
* 2006 5
+ 40216 40217
* 13217 13217
* 13217 17
+ 40219 40220
= 40221 1
+ 39925 40217
+ 39932 40220
= 40224 40126
= 40220 1
* 1 153
* 5 151
= 40228 59
spec 34803 5 34804
refl 40227
law 40231
subst 40229 153 2003 40230 40232
* 13217 1
* 5 1775
= 40234 40235
spec 85 117 14336
spec 40236 5 40237
subst 40226 40227 39926 40233 40238
refl 40223
law 40240
subst 40225 40217 39926 40239 40241
+ 1 40220
= 40221 40243
= 40219 1
* 117 2006
* 1 40246
* 132 13217
* 5 40248
= 40249 59
= 40248 1
* 2006 117
spec 40236 117 40237
* 391 117
* 1442 132
= 40255 33345
spec 34803 1 34804
refl 40254
law 40258
subst 40256 391 2006 40257 40259
= 1 40255
spec 34302 1 34303
spec 34378 117 40262
subst 40261 40254 40246 40263 40259
subst 40251 40254 40252 40260 40264
subst 40251 40252 39924 40253 40265
refl 40247
law 40267
subst 40250 40246 39924 40266 40268
spec 40236 2006 40237
subst 40245 40247 39925 40269 40270
refl 40218
law 40272
subst 40244 40216 39925 40271 40273
subst 40222 40223 40140 40242 40274
* 13217 40198
+ 40219 40234
= 40276 40277
* 1441 8
* 1441 5
* 1441 1
+ 40280 40281
= 40279 40282
all 40283
spec 74 2006 4030
spec 40284 2006 40285
spec 40278 5 40286
subst 40215 40218 40140 40275 40287
refl 40158
law 40289
subst 40214 40156 40140 40288 40290
subst 40162 40163 40141 40212 40291
* 40137 1
+ 40234 70
= 40293 40294
+ 1441 5
* 40296 1
+ 40281 59
= 40297 40298
all 40299
spec 80 2006 4030
spec 40300 5 40301
spec 40295 40135 40302
subst 40139 40158 40141 40292 40303
subst 40139 40141 39929 40155 40304
* 40135 2007
* 40137 32733
= 40307 40293
spec 14423 2006 14424
refl 40306
law 40310
subst 40308 2007 40135 40309 40311
* 1 32733
= 39808 40313
refl 2008
law 40315
subst 40314 2007 40135 40309 40316
subst 40134 40306 40136 40312 40317
subst 40134 40136 39929 40305 40318
refl 2009
law 40320
subst 40133 2008 39929 40319 40321
subst 39923 39930 39806 40132 40322
refl 2010
law 40324
subst 39922 2009 39806 40323 40325
subst 39812 39813 39807 39921 40326
subst 39811 2010 39807 40327 40325
= 39797 2018
= 39796 1
+ 39805 39800
+ 39820 39815
= 40332 1
+ 39800 39804
+ 39802 40334
+ 39817 39827
+ 39815 39850
= 40336 40337
spec 39859 39800 39860
spec 40338 39804 40339
+ 39804 39800
+ 39802 40341
+ 39819 39815
+ 39817 40343
= 40344 39850
= 40343 1
+ 39800 39803
+ 39802 40347
spec 40338 39803 40339
+ 39803 39800
+ 39802 40350
+ 39818 39815
+ 39817 40352
= 40353 39850
spec 39879 39800 39880
refl 40351
law 40356
subst 40354 40350 40347 40355 40357
spec 39887 39800 39893
subst 40346 40351 40348 40358 40359
subst 40346 40348 40334 40349 40360
refl 40342
law 40362
subst 40345 40341 40334 40361 40363
spec 39902 39800 39903
subst 40333 40342 40335 40364 40365
subst 40333 40335 39806 40340 40366
+ 39805 39789
+ 39820 39795
= 40369 39900
= 39795 1
* 1996 1999
* 17 40372
* 34251 491
* 117 40374
= 40375 391
= 40374 1
* 1 2006
* 117 40378
* 5 13217
* 132 40380
= 40381 1
* 391 2006
* 1442 13217
* 1 13217
= 40384 40385
refl 40383
law 40387
subst 40386 391 2006 40257 40388
= 1 40384
spec 34378 2006 40262
subst 40390 40383 40379 40391 40388
subst 40382 40383 40216 40389 40392
subst 40382 40216 40247 40270 40393
subst 40382 40247 39925 40269 40394
* 117 2020
* 132 39682
= 40397 1775
= 39682 1
* 1 391
* 5 1442
= 40401 59
refl 40400
law 40403
subst 40402 391 2006 40257 40404
* 2006 1
spec 40236 1 40237
* 391 1
* 1442 5
= 40409 64
refl 40408
law 40411
subst 40410 391 2006 40257 40412
= 1 40409
spec 34378 1 40262
subst 40414 40408 2020 40415 40412
subst 40399 40408 40406 40413 40416
subst 40399 40406 40400 40407 40417
subst 40399 40400 40378 40405 40418
refl 40396
law 40420
subst 40398 2020 40378 40419 40421
* 34251 1
* 132 1775
= 40423 40424
spec 34302 117 34303
spec 40425 1999 40426
subst 40377 40396 40379 40422 40427
subst 40377 40379 39925 40395 40428
refl 40373
law 40430
subst 40376 40372 39925 40429 40431
* 39794 1
* 117 40423
= 40433 40434
spec 34379 1996 34380
spec 40435 1999 40436
subst 40371 40373 39939 40432 40437
subst 40371 39939 39800 40121 40438
refl 40368
law 40440
subst 40370 39789 39800 40439 40441
+ 1 39795
= 39796 40443
= 39793 1
+ 39802 39802
+ 39803 40446
+ 39817 39817
+ 39818 40448
= 40449 1
+ 39803 39802
+ 39802 40451
+ 39818 39817
+ 39817 40453
= 40454 39850
spec 39879 39802 39880
refl 40452
law 40457
subst 40455 40451 39804 40456 40458
+ 39818 39850
= 40460 39886
+ 35104 8
+ 35104 1
+ 5 40463
= 40462 40464
all 40465
spec 34 39803 4030
spec 40466 39802 40467
spec 40461 39802 40468
subst 40450 40452 39805 40459 40469
+ 39803 39775
+ 39818 39782
= 40472 39877
= 39782 1
* 4376 39802
* 4376 39817
= 40476 1
* 51 39802
+ 40478 40478
* 51 39817
+ 40480 40480
= 40481 1
+ 39802 40478
+ 39817 40480
= 40484 39850
spec 56 39802 4030
refl 40483
law 40487
subst 40485 40478 39802 40486 40488
+ 1 40480
= 40481 40490
refl 40479
law 40492
subst 40491 40478 39802 40486 40493
subst 40482 40483 40446 40489 40494
spec 4400 39802 4407
subst 40477 40479 40446 40495 40496
* 4376 39774
* 4376 39781
= 40499 4398
= 39781 1
* 39801 1
* 39816 5
= 40503 1
* 1 34792
* 5 40505
* 5 34323
* 17 40507
= 40508 1
* 64 34792
spec 40177 34792 40178
* 59 34792
* 69 34323
* 1 34323
= 40513 40514
refl 40512
law 40516
subst 40515 59 64 40185 40517
= 1 40513
spec 84 34792 40190
subst 40519 40512 40506 40520 40517
subst 40509 40512 40510 40518 40521
subst 40509 40510 39802 40511 40522
* 5 39978
* 34323 5
* 17 40525
= 40526 70
= 40525 1
* 17 2006
* 117 13217
= 40530 1
* 25650 117
spec 40035 117 40036
* 70 117
* 153 132
= 40535 33345
refl 40534
law 40537
subst 40536 70 25650 40042 40538
= 1 40535
spec 39983 117 40047
subst 40540 40534 40529 40541 40538
subst 40531 40534 40532 40539 40542
subst 40531 40532 40505 40533 40543
* 117 1442
= 40545 391
refl 39979
law 40547
subst 40546 391 2006 40257 40548
spec 34796 1 34797
subst 40528 39979 40529 40549 40550
subst 40528 40529 40505 40544 40551
refl 40524
law 40553
subst 40527 39978 40505 40552 40554
* 39816 1
* 17 34794
= 40556 40557
spec 39984 34792 39985
spec 40558 1 40559
subst 40504 40524 40506 40555 40560
subst 40504 40506 39802 40523 40561
= 39781 64
= 39780 1
* 34792 5
* 34323 17
= 40566 1
* 17 153
* 117 151
= 40569 391
refl 40568
law 40571
subst 40570 153 2003 40230 40572
spec 34796 5 34797
subst 40567 40568 40010 40573 40574
subst 40567 40010 39801 40028 40575
= 39780 25650
refl 39773
law 40578
subst 40577 500 34792 34805 40579
subst 40564 40565 39801 40576 40580
refl 39774
law 40582
subst 40563 39773 39801 40581 40583
subst 40501 40502 39802 40562 40584
refl 40498
law 40586
subst 40500 39774 39802 40585 40587
* 1 39781
= 39782 40589
refl 39775
law 40591
subst 40590 221 4376 4427 40592
subst 40474 40498 40475 40588 40593
subst 40474 40475 40446 40497 40594
refl 40471
law 40596
subst 40473 39775 40446 40595 40597
+ 1 39782
= 39793 40599
refl 39787
law 40601
subst 40600 39786 39803 40003 40602
subst 40445 40471 40447 40598 40603
subst 40445 40447 39805 40470 40604
refl 39790
law 40606
subst 40444 39787 39805 40605 40607
subst 40330 40368 40331 40442 40608
subst 40330 40331 39806 40367 40609
refl 39791
law 40611
subst 40329 39790 39806 40610 40612
subst 39798 39813 39807 39921 40613
subst 39798 39807 2010 40328 40614
* 1 34526
+ 40616 39782
+ 40617 39772
* 391 491
+ 39793 40619
+ 40620 51
= 40618 40621
subst 34529 1996 1997 4030 34582
* 14445 1
+ 40624 39782
+ 40625 39772
+ 391 39782
* 117 14445
* 40628 491
+ 40627 40629
+ 40630 51
= 40626 40631
= 1 34526
refl 491
law 40634
subst 40633 491 2001 4030 40635
* 14445 39512
+ 40637 39782
+ 40638 39772
= 40639 1
* 1 25650
* 1 40616
+ 39802 17
+ 39802 40643
+ 40642 40644
+ 40642 40645
+ 40641 40646
+ 51 40647
* 17 2001
+ 40649 39775
* 17 1997
* 40651 1999
+ 40650 40652
+ 40653 51
* 117 39512
+ 40655 39782
+ 40656 40629
+ 40657 51
= 1 40658
= 40658 1
+ 40647 51
* 5 2003
* 5 1996
* 5 40663
+ 39817 117
+ 39817 40665
+ 40664 40666
+ 40664 40667
+ 40662 40668
+ 40669 51
= 40670 1
+ 51 40646
+ 40641 40672
+ 40662 238
+ 40662 1
+ 51 40675
= 40674 40676
* 17 34421
+ 40678 8
+ 40678 1
+ 5 40680
= 40679 40681
all 40682
spec 34 40641 4030
spec 40683 51 40684
spec 40677 40646 40685
+ 40646 51
+ 40641 40687
+ 40668 51
+ 40662 40689
= 40690 40675
= 40689 1
+ 51 40645
+ 40642 40693
+ 40664 238
+ 40664 1
+ 51 40696
= 40695 40697
* 17 34251
* 17 40699
+ 40700 8
+ 40700 1
+ 5 40702
= 40701 40703
all 40704
spec 34 40642 4030
spec 40705 51 40706
spec 40698 40645 40707
+ 40645 51
+ 40642 40709
+ 40667 51
+ 40664 40711
= 40712 40696
= 40711 1
+ 51 40644
+ 40642 40715
spec 40698 40644 40707
+ 40644 51
+ 40642 40718
+ 40666 51
+ 40664 40720
= 40721 40696
= 40720 1
+ 51 40643
+ 39802 40724
spec 39852 40643 39861
+ 40643 51
+ 39802 40727
+ 40665 51
+ 39817 40729
= 40730 39850
= 40729 1
+ 39802 14401
spec 39852 17 39861
+ 39802 1997
+ 39817 14445
= 40736 39850
= 118 7632
spec 15 17 4030
spec 40738 51 40739
refl 40735
law 40741
subst 40737 1997 14401 40740 40742
+ 40665 1
+ 39817 118
= 40744 40745
spec 39891 17 39892
spec 40746 51 40747
subst 40732 40735 40733 40743 40748
subst 40732 40733 40724 40734 40749
refl 40728
law 40751
subst 40731 40727 40724 40750 40752
+ 40666 1
+ 39817 40744
= 40754 40755
spec 39891 40643 39892
spec 40756 51 40757
subst 40723 40728 40725 40753 40758
subst 40723 40725 40715 40726 40759
refl 40719
law 40761
subst 40722 40718 40715 40760 40762
+ 40667 1
+ 40664 40754
= 40764 40765
+ 40700 5
+ 40767 1
= 40768 40701
all 40769
spec 23 40642 4030
spec 40770 40644 40771
spec 40766 51 40772
subst 40714 40719 40716 40763 40773
subst 40714 40716 40693 40717 40774
refl 40710
law 40776
subst 40713 40709 40693 40775 40777
+ 40668 1
+ 40664 40764
= 40779 40780
spec 40770 40645 40771
spec 40781 51 40782
subst 40692 40710 40694 40778 40783
subst 40692 40694 40672 40708 40784
refl 40688
law 40786
subst 40691 40687 40672 40785 40787
+ 40669 1
+ 40662 40779
= 40789 40790
+ 40678 5
+ 40792 1
= 40793 40679
all 40794
spec 23 40641 4030
spec 40795 40646 40796
spec 40791 51 40797
subst 40671 40688 40673 40788 40798
subst 40671 40673 40648 40686 40799
= 40658 2018
= 40657 1
+ 40641 40642
+ 40645 40803
+ 40662 40664
+ 40667 40805
= 40806 1
+ 40641 40645
+ 40642 40808
+ 40664 40675
+ 40662 40696
= 40810 40811
spec 40705 40641 40706
spec 40812 40645 40813
+ 40644 40803
+ 40642 40815
+ 40666 40805
+ 40664 40817
= 40818 40696
= 40817 1
+ 40642 40643
+ 40641 40821
+ 39802 40822
+ 40664 40665
+ 40662 40824
+ 39817 40825
= 40826 1
+ 39802 40821
+ 40641 40828
+ 39817 40824
+ 40662 40830
= 40831 40675
+ 39817 40696
+ 40664 39850
= 40833 40834
spec 39859 40642 39860
spec 40835 40643 40836
refl 40829
law 40838
subst 40832 40828 40645 40837 40839
+ 39817 40675
+ 40662 39850
= 40841 40842
spec 39859 40641 39860
spec 40843 40821 40844
subst 40827 40829 40808 40840 40845
+ 40643 40803
+ 39802 40847
+ 40665 40805
+ 39817 40849
= 40850 39850
= 40849 1
+ 40642 17
+ 40641 40853
+ 39802 40854
+ 40664 117
+ 40662 40856
+ 39817 40857
= 40858 1
+ 39802 40853
+ 40641 40860
+ 39817 40856
+ 40662 40862
= 40863 40675
spec 40835 17 40836
refl 40861
law 40866
subst 40864 40860 40821 40865 40867
spec 40843 40853 40844
subst 40859 40861 40822 40868 40869
+ 17 40803
+ 39802 40871
+ 117 40805
+ 39817 40873
= 40874 39850
= 40873 1
+ 17 40642
+ 40641 40877
+ 117 40664
+ 40662 40879
= 40880 40675
spec 40738 40642 40739
refl 40878
law 40883
subst 40881 40877 40853 40882 40884
+ 117 40675
+ 40662 118
= 40886 40887
+ 132 8
+ 5 133
= 40889 40890
all 40891
spec 34 17 4030
spec 40892 40641 40893
spec 40888 40642 40894
subst 40876 40878 40854 40885 40895
refl 40872
law 40897
subst 40875 40871 40854 40896 40898
spec 40746 40803 40747
subst 40852 40872 40855 40899 40900
subst 40852 40855 40822 40870 40901
refl 40848
law 40903
subst 40851 40847 40822 40902 40904
spec 40756 40803 40757
subst 40820 40848 40823 40905 40906
subst 40820 40823 40808 40846 40907
refl 40816
law 40909
subst 40819 40815 40808 40908 40910
spec 40766 40803 40772
subst 40807 40816 40809 40911 40912
subst 40807 40809 40647 40814 40913
+ 40645 40652
+ 40667 40629
= 40916 40764
= 40629 1
+ 17 34526
* 40919 1999
+ 117 1996
* 40921 491
= 40922 1
+ 2000 39777
+ 39511 39772
= 40925 1
+ 40641 39777
+ 40662 39772
= 40928 40675
= 39772 1
* 17 40641
* 117 40662
= 40932 1
* 17 25650
* 1 40934
* 117 2003
* 5 40936
= 40937 59
= 40936 1
* 25650 17
spec 40035 17 40036
* 70 17
* 153 117
= 40943 2006
refl 40942
law 40945
subst 40944 70 25650 40042 40946
= 1 40943
spec 39983 17 40047
subst 40948 40942 40934 40949 40946
subst 40939 40942 40940 40947 40950
subst 40939 40940 40616 40941 40951
refl 40935
law 40953
subst 40938 40934 40616 40952 40954
* 25650 25650
spec 40035 25650 40036
* 70 25650
* 153 2003
= 40959 39926
refl 40958
law 40961
subst 40960 70 25650 40042 40962
= 1 40959
spec 39983 25650 40047
subst 40964 40958 40931 40965 40962
subst 40933 40958 40956 40963 40966
subst 40933 40956 40935 40957 40967
subst 40933 40935 40642 40955 40968
* 17 2000
* 117 39511
= 40971 391
= 39511 1
* 1 70
* 5 153
= 40975 59
refl 40974
law 40977
subst 40976 70 25650 40042 40978
* 25650 1
spec 40035 1 40036
* 70 1
* 153 5
= 40983 64
refl 40982
law 40985
subst 40984 70 25650 40042 40986
= 1 40983
spec 39983 1 40047
subst 40988 40982 2000 40989 40986
subst 40973 40982 40980 40987 40990
subst 40973 40980 40974 40981 40991
subst 40973 40974 40641 40979 40992
refl 40970
law 40994
subst 40972 2000 40641 40993 40995
* 1996 1
* 117 391
= 40997 40998
spec 34379 17 34380
spec 40999 1999 41000
subst 40930 40970 40931 40996 41001
subst 40930 40931 40642 40969 41002
refl 40927
law 41004
subst 40929 39777 40642 41003 41005
+ 1 39772
= 40925 41007
refl 40924
law 41009
subst 41008 2000 40641 40993 41010
subst 40926 40927 40803 41006 41011
* 40921 1
+ 391 40997
= 41013 41014
* 4267 1
+ 1775 59
= 41016 41017
all 41018
spec 80 17 4030
spec 41019 34526 41020
spec 41015 1999 41021
subst 40923 40924 40803 41012 41022
* 1 491
= 40629 41024
= 40628 1
* 17 14401
+ 51 117
* 117 41028
= 41029 1
* 17 51
+ 41031 34526
* 117 51
+ 41033 1996
+ 1 1996
= 41034 41035
spec 53 17 4030
refl 41032
law 41038
subst 41036 41031 17 41037 41039
* 117 238
+ 41033 391
= 41041 41042
spec 40062 51 40063
spec 41043 17 41044
subst 41030 41032 40919 41040 41045
= 40628 391
refl 40651
law 41048
subst 41047 1997 14401 40740 41049
subst 41026 41027 40919 41046 41050
refl 40652
law 41052
subst 41025 40651 40919 41051 41053
subst 40918 40920 40803 41023 41054
refl 40915
law 41056
subst 40917 40652 40803 41055 41057
+ 1 40629
= 40657 41059
= 40656 1
+ 40853 40446
+ 40856 40448
= 41063 1
+ 17 40446
+ 40642 41065
+ 117 40448
+ 40664 41067
= 41068 40696
= 41067 1
+ 17 39802
+ 39802 41071
+ 117 39817
+ 39817 41073
= 41074 39850
spec 40738 39802 40739
refl 41072
law 41077
subst 41075 41071 40643 41076 41078
+ 117 39850
= 41080 40745
spec 40892 39802 40893
spec 41081 39802 41082
subst 41070 41072 40644 41079 41083
refl 41066
law 41085
subst 41069 41065 40644 41084 41086
+ 40856 1
+ 40664 118
= 41088 41089
spec 40770 17 40771
spec 41090 40446 41091
subst 41064 41066 40645 41087 41092
+ 40853 39775
+ 40856 39782
= 41095 41088
refl 41094
law 41097
subst 41096 39775 40446 40595 41098
= 40656 40599
= 40655 1
+ 51 40641
* 17 41102
+ 51 40662
* 117 41104
= 41105 1
+ 41031 40931
+ 41033 40932
= 41108 1
+ 17 40931
+ 117 40932
= 41111 118
refl 41110
law 41113
subst 41112 40931 40642 40969 41114
+ 1 40932
= 41108 41116
refl 41107
law 41118
subst 41117 41031 17 41037 41119
subst 41109 41110 40877 41115 41120
spec 41043 40641 41044
subst 41106 41107 40877 41121 41122
subst 41106 40877 40853 40882 41123
= 40655 391
= 39512 1
+ 40641 51
+ 1 40662
= 40675 41128
spec 15 40641 4030
spec 41129 51 41130
= 39512 2018
refl 2001
law 41133
subst 41132 2000 40641 40993 41134
subst 41126 41127 41102 41131 41135
refl 40649
law 41137
subst 41125 2001 41102 41136 41138
subst 41101 41103 40853 41124 41139
refl 40650
law 41141
subst 41100 40649 40853 41140 41142
subst 41061 41094 41062 41099 41143
subst 41061 41062 40645 41093 41144
refl 40653
law 41146
subst 41060 40650 40645 41145 41147
subst 40802 40915 40804 41058 41148
subst 40802 40804 40647 40914 41149
refl 40654
law 41151
subst 40801 40653 40647 41150 41152
subst 40660 40661 40648 40800 41153
subst 40659 40654 40648 41154 41152
+ 51 40808
+ 41156 40642
+ 40662 40667
+ 51 41158
+ 41159 40664
= 41160 1
+ 40808 40642
+ 51 41162
+ 41158 40664
+ 51 41164
= 41165 238
= 41164 1
+ 40645 40642
+ 40641 41168
+ 40667 40664
+ 40662 41170
= 41171 40675
= 41170 1
+ 40644 40642
+ 40642 41174
+ 40666 40664
+ 40664 41176
= 41177 40696
= 41176 1
+ 40643 40642
+ 39802 41180
+ 40665 40664
+ 39817 41182
= 41183 39850
= 41182 1
+ 39802 40877
+ 39817 40879
= 41187 39850
refl 41186
law 41189
subst 41188 40877 40853 40882 41190
spec 40746 40642 40747
subst 41185 41186 40860 41191 41192
subst 41185 40860 40821 40865 41193
refl 41181
law 41195
subst 41184 41180 40821 41194 41196
spec 40756 40642 40757
subst 41179 41181 40828 41197 41198
subst 41179 40828 40645 40837 41199
refl 41175
law 41201
subst 41178 41174 40645 41200 41202
spec 40766 40642 40772
subst 41173 41175 40646 41203 41204
refl 41169
law 41206
subst 41172 41168 40646 41205 41207
+ 41158 1
+ 40662 40764
= 41209 41210
spec 40795 40645 40796
spec 41211 40642 41212
subst 41167 41169 40647 41208 41213
refl 41163
law 41215
subst 41166 41162 40647 41214 41216
+ 41159 1
+ 51 41209
= 41218 41219
spec 4506 40808 4507
spec 41220 40642 41221
subst 41161 41163 40648 41217 41222
+ 41156 39777
+ 41159 39772
= 41225 41218
refl 41224
law 41227
subst 41226 39777 40642 41003 41228
= 40639 41007
* 1997 2001
+ 41231 39775
= 40638 1
+ 51 40854
+ 41234 40446
+ 51 40857
+ 41236 40448
= 41237 1
+ 40854 40446
+ 51 41239
+ 40857 40448
+ 51 41241
= 41242 238
= 41241 1
+ 40641 41062
+ 40662 41063
= 41246 40675
refl 41245
law 41248
subst 41247 41062 40645 41093 41249
+ 40857 1
+ 40662 41088
= 41251 41252
spec 40795 40853 40796
spec 41253 40446 41254
subst 41244 41245 40808 41250 41255
refl 41240
law 41257
subst 41243 41239 40808 41256 41258
+ 41236 1
+ 51 41251
= 41260 41261
spec 4506 40854 4507
spec 41262 40446 41263
subst 41238 41240 41156 41259 41264
+ 41234 39775
+ 41236 39782
= 41267 41260
refl 41266
law 41269
subst 41268 39775 40446 40595 41270
= 40638 40599
= 40637 1
* 14401 41102
* 41028 41104
= 41275 1
+ 41102 40853
+ 41104 1
= 41278 40676
spec 4506 40641 4507
spec 41279 40853 41280
* 51 41102
+ 41282 41103
* 51 41104
+ 41284 41105
= 41285 1
+ 41102 41103
+ 41104 41105
= 41288 41278
refl 41287
law 41290
subst 41289 41103 40853 41124 41291
+ 1 41105
= 41285 41293
= 41284 1
* 51 40641
+ 26614 41296
* 51 40662
+ 26614 41298
= 41299 1
+ 51 41296
+ 51 41298
= 41302 238
spec 56 40641 4030
refl 41301
law 41305
subst 41303 41296 40641 41304 41306
+ 1 41298
= 41299 41308
refl 41297
law 41310
subst 41309 26614 51 26619 41311
subst 41300 41301 41102 41307 41312
spec 29144 40641 29150
subst 41295 41297 41102 41313 41314
refl 41283
law 41316
subst 41294 41282 41102 41315 41317
subst 41286 41287 41277 41292 41318
* 41028 1
+ 55 391
= 41320 41321
spec 4405 17 4406
spec 41322 41102 41323
subst 41276 41283 41277 41319 41324
subst 41276 41277 41234 41281 41325
* 14401 2001
* 41028 39512
= 41328 41320
refl 41327
law 41330
subst 41329 2001 41102 41136 41331
* 1 39512
= 40637 41333
refl 41231
law 41335
subst 41334 1997 14401 40740 41336
subst 41273 41327 41274 41332 41337
subst 41273 41274 41234 41326 41338
refl 41232
law 41340
subst 41272 41231 41234 41339 41341
subst 41233 41266 41235 41271 41342
subst 41233 41235 41156 41265 41343
+ 41232 39777
refl 41345
law 41346
subst 41230 41232 41156 41344 41347
subst 40640 41224 41157 41229 41348
subst 40640 41157 40648 41223 41349
subst 40640 40648 40654 41155 41350
subst 40632 2001 491 40636 41351
subst 40622 1997 1996 40623 41352
subst 39785 39791 2010 40615 41353
+ 39802 40664
+ 39802 41355
+ 40642 41356
= 1 39784
+ 41356 40642
+ 39817 40700
+ 39817 41360
+ 41361 40664
= 41362 1
+ 40642 41355
+ 39802 41364
spec 40835 41355 40836
+ 41355 40642
+ 39802 41367
+ 41360 40664
+ 39817 41369
= 41370 39850
= 41369 1
+ 40642 40664
+ 39802 41373
spec 40835 40664 40836
+ 40664 40642
+ 39802 41376
+ 40700 40664
+ 39817 41378
= 41379 39850
+ 1 40700
= 40702 41381
spec 15 40664 4030
spec 41382 40642 41383
refl 41377
law 41385
subst 41380 41376 41373 41384 41386
+ 41360 1
+ 39817 40702
= 41388 41389
spec 39891 40664 39892
spec 41390 40642 41391
subst 41372 41377 41374 41387 41392
subst 41372 41374 41364 41375 41393
refl 41368
law 41395
subst 41371 41367 41364 41394 41396
+ 41361 1
+ 39817 41388
= 41398 41399
spec 39891 41355 39892
spec 41400 40642 41401
subst 41363 41368 41365 41397 41402
subst 41363 41365 41357 41366 41403
+ 41356 39777
+ 41361 39772
= 41406 41398
refl 41405
law 41408
subst 41407 39777 40642 41003 41409
= 39784 41007
= 39783 1
+ 40664 40446
+ 40700 40448
= 41414 1
+ 40664 39802
+ 39802 41416
+ 40700 39817
+ 39817 41418
= 41419 39850
spec 41382 39802 41383
refl 41417
law 41422
subst 41420 41416 41355 41421 41423
+ 40700 39850
= 41425 41389
* 117 35692
* 117 41427
+ 41428 8
+ 41428 1
+ 5 41430
= 41429 41431
all 41432
spec 34 40664 4030
spec 41433 39802 41434
spec 41426 39802 41435
subst 41415 41417 41356 41424 41436
+ 40664 39775
+ 40700 39782
= 41439 40702
refl 41438
law 41441
subst 41440 39775 40446 40595 41442
= 39783 40599
= 39779 1
* 132 40678
= 41446 1
* 132 34421
* 17 41448
= 41449 70
= 41448 1
* 2003 117
* 34421 1
* 17 1775
= 41453 41454
spec 39984 117 39985
spec 41455 117 41456
* 151 132
= 41458 33345
refl 40943
law 41460
subst 41459 153 2003 40230 41461
= 1 41458
* 151 1
* 132 70
= 41464 41465
spec 34302 5 34303
spec 41466 117 41467
subst 41463 40943 40936 41468 41461
subst 41451 40943 41452 41462 41469
subst 41451 41452 40663 41457 41470
refl 40937
law 41472
subst 41450 40936 40663 41471 41473
* 2003 2003
spec 41455 2003 41456
* 151 34421
= 41477 40040
refl 40959
law 41479
subst 41478 153 2003 40230 41480
= 1 41477
spec 41466 2003 41467
subst 41482 40959 40932 41483 41480
subst 41447 40959 41475 41481 41484
subst 41447 41475 40937 41476 41485
subst 41447 40937 40664 41474 41486
* 132 34526
* 132 41488
= 41489 1775
= 41488 1
* 17 151
= 41492 70
refl 40975
law 41494
subst 41493 153 2003 40230 41495
* 2003 5
spec 41455 5 41456
* 151 17
= 41499 25650
refl 40983
law 41501
subst 41500 153 2003 40230 41502
= 1 41499
spec 41466 5 41467
subst 41504 40983 39511 41505 41502
subst 41491 40983 41497 41503 41506
subst 41491 41497 40975 41498 41507
subst 41491 40975 40662 41496 41508
refl 40971
law 41510
subst 41490 39511 40662 41509 41511
spec 40425 491 40426
subst 41445 40971 40932 41512 41513
subst 41445 40932 40664 41487 41514
refl 39776
law 41516
subst 41444 39772 40664 41515 41517
subst 41412 41438 41413 41443 41518
subst 41412 41413 41356 41437 41519
refl 39778
law 41521
subst 41411 39776 41356 41520 41522
subst 39785 41405 41359 41410 41523
subst 39785 41359 41357 41404 41524
subst 41358 39778 41357 41525 41522
+ 25650 2003
* 41527 41527
+ 2003 34421
* 41529 41529
= 41530 1
+ 40642 39802
+ 41532 41355
+ 40664 39817
+ 41534 1
= 41535 40834
spec 40770 39802 40771
spec 41536 41355 41537
* 25650 41527
* 2003 41527
+ 41539 41540
* 2003 41529
* 34421 41529
+ 41542 41543
= 41544 1
+ 41532 41540
+ 41534 41543
= 41547 41535
= 41543 1
* 2003 25650
+ 41550 41475
* 34421 2003
* 34421 34421
+ 41552 41553
= 41554 1
+ 39802 41475
+ 39817 41553
= 41557 39850
= 41553 1
subst 41559 40937 40664 41474 41476
refl 41556
law 41561
subst 41558 41475 40664 41560 41562
+ 1 41553
= 41554 41564
= 41552 1
* 117 25650
* 5 41567
* 132 2003
* 17 41569
= 41570 70
= 41569 1
* 1 500
* 5 1906
= 41574 59
refl 41573
law 41576
subst 41575 500 34792 34805 41577
* 2006 17
spec 40236 17 40237
* 391 17
* 1442 117
= 41582 2006
refl 41581
law 41584
subst 41583 391 2006 40257 41585
= 1 41582
spec 34378 17 40262
subst 41587 41581 41567 41588 41585
subst 41572 41581 41579 41586 41589
subst 41572 41579 41573 41580 41590
subst 41572 41573 40505 41578 41591
refl 41568
law 41593
subst 41571 41567 40505 41592 41594
spec 41455 25650 41456
subst 41566 41568 40506 41595 41596
subst 41566 40506 39802 40523 41597
refl 41551
law 41599
subst 41565 41550 39802 41598 41600
subst 41555 41556 41355 41563 41601
+ 2003 1
* 34421 41603
+ 41552 41453
= 41604 41605
* 34259 8
* 34259 5
+ 41608 34423
= 41607 41609
all 41610
spec 74 2003 4030
spec 41611 25650 41612
spec 41606 2003 41613
subst 41549 41551 41355 41602 41614
refl 41546
law 41616
subst 41548 41540 41355 41615 41617
+ 1 41543
= 41544 41619
= 41542 1
+ 40956 40032
* 2003 34421
+ 41475 41623
= 41624 1
+ 40642 40032
+ 40664 41623
= 41627 40696
= 41623 1
subst 41629 40011 39802 40031 40037
refl 41626
law 41631
subst 41628 40032 39802 41630 41632
+ 1 41623
= 41624 41634
= 41475 1
subst 41636 40935 40642 40955 40957
refl 41622
law 41638
subst 41635 40956 40642 41637 41639
subst 41625 41626 41532 41633 41640
* 2003 41603
+ 41475 40033
= 41642 41643
* 34421 8
* 34421 5
+ 41646 41453
= 41645 41647
all 41648
spec 74 25650 4030
spec 41649 25650 41650
spec 41644 2003 41651
subst 41621 41622 41532 41641 41652
refl 41541
law 41654
subst 41620 41539 41532 41653 41655
subst 41545 41546 41533 41618 41656
* 41529 1
+ 40033 41453
= 41658 41659
+ 34421 5
* 41661 1
+ 41453 59
= 41662 41663
all 41664
spec 80 25650 4030
spec 41665 2003 41666
spec 41660 41527 41667
subst 41531 41541 41533 41657 41668
subst 41531 41533 41357 41538 41669
* 41527 2004
* 41529 39769
= 41672 41658
= 39769 1
+ 2003 25650
+ 34421 1
+ 1 34421
= 41676 41677
spec 15 2003 4030
spec 41678 25650 41679
= 39769 41676
refl 2004
law 41682
subst 41681 70 25650 40042 41683
subst 41674 41675 41527 41680 41684
refl 41671
law 41686
subst 41673 2004 41527 41685 41687
* 1 39769
= 39770 41689
refl 2005
law 41691
subst 41690 2004 41527 41685 41692
subst 39771 41671 41528 41688 41693
subst 39771 41528 41357 41670 41694
subst 39771 41357 39778 41526 41695
subst 39771 39778 2010 41354 41696
intro 41697
intro 41698
gen 41699
gen 41700
gen 41701
gen 41702
mp 2017 39768 41703
intro 41704
+ 283 2163
= 41706 3520
imp 41707 89
all 41708
imp 41709 89
spec 18631 5 4030
spec 41708 1 4030
+ 17 1760
+ 17 1761
= 41713 41714
+ 1 41706
+ 1 17802
= 41716 41717
= 41706 17802
imp 41718 41719
+ 260 13932
+ 1 41721
= 41722 13
= 41721 5
imp 41723 41724
all 41725
spec 46 1760 4030
spec 41726 1761 41727
spec 41720 17 41728
+ 117 41706
= 41730 1
+ 10534 2163
= 41732 1
+ 14970 3517
= 41734 1
+ 13218 1751
+ 117 17802
= 1 41737
= 41737 1
+ 13218 117
+ 17 41740
+ 1303 1
+ 117 41742
+ 1303 118
= 41743 41744
spec 40892 13218 40893
spec 41745 117 41746
= 41737 118
= 17802 1
+ 117 13218
spec 9010 13218 9011
= 17802 133
spec 34290 1 34291
refl 1761
law 41754
subst 41752 1304 13218 41753 41755
subst 41749 41750 41740 41751 41756
refl 41714
law 41758
subst 41748 1761 41740 41757 41759
subst 41739 41741 41736 41747 41760
subst 41738 41714 41736 41761 41759
+ 1751 13218
+ 117 132
+ 41764 1303
= 41765 1
+ 17 41750
+ 117 32756
= 41768 118
refl 41767
law 41770
subst 41769 41750 41740 41751 41771
+ 41764 1
+ 117 133
= 41773 41774
= 4268 40889
all 41776
spec 23 17 4030
spec 41777 117 41778
spec 41775 13218 41779
subst 41766 41767 41741 41772 41780
subst 41766 41741 41736 41747 41781
+ 41764 3517
= 41783 41773
refl 1752
law 41785
subst 41784 1304 13218 41753 41786
+ 1 3517
= 41734 41788
spec 9010 17 9011
refl 1983
law 41791
subst 41789 1805 1751 41790 41792
subst 41735 1752 41763 41787 41793
subst 41735 41763 41736 41782 41794
subst 41735 41736 41714 41762 41795
subst 41733 1983 41714 41796 4030
+ 1448 1748
= 1 41732
+ 1748 1448
+ 2631 3107
= 41801 1
+ 1448 132
+ 17 41803
+ 117 14299
+ 3107 118
= 41805 41806
spec 40892 1448 40893
spec 41807 132 41808
+ 132 1448
+ 17 41810
+ 283 3107
+ 117 41812
= 41813 118
spec 35242 1448 35243
refl 41811
law 41816
subst 41814 41810 41803 41815 41817
+ 2631 1
+ 117 4285
= 41819 41820
spec 41777 132 41778
spec 41821 1448 41822
subst 41802 41811 41804 41818 41823
subst 41802 41804 41798 41809 41824
+ 2631 2163
= 41826 41819
spec 34290 5 34291
refl 1750
law 41829
subst 41827 1749 1448 41828 41830
+ 1 2163
= 41732 41832
spec 35242 17 35243
refl 1982
law 41835
subst 41833 138 1748 41834 41836
subst 41733 1750 41800 41831 41837
subst 41733 41800 41798 41825 41838
subst 41799 1982 41798 41839 41836
= 41730 118
= 41706 1
= 41706 4285
refl 1760
law 41844
subst 41843 1749 1448 41828 41845
subst 41842 41810 41803 41815 41846
refl 41713
law 41848
subst 41841 1760 41803 41847 41849
subst 41731 41804 41798 41809 41850
subst 41731 41798 1982 41840 41851
subst 41731 1982 41714 41797 41852
mp 41715 41729 41853
mp 1762 41712 41854
intro 41855
mp 41710 41711 41856
intro 41857
mp 18633 4030 41858
intro 41859
gen 41860
mp 1986 4030 41861
intro 41862
dne 41863
mp 3527 4030 41864
intro 41865
gen 41866
mp 1989 4030 41867
intro 41868
dne 41869
intro 41870
gen 41871
gen 41872
gen 41873
gen 41874
mp 1995 41705 41875
intro 41876
spec 17747 1 17748
spec 1844 17 41878
= 3990 1942
imp 41880 89
all 41881
imp 41882 89
imp 41883 89
all 41884
imp 41885 89
= 1736 3555
imp 41887 89
all 41888
imp 41889 89
imp 41890 89
all 41891
imp 41892 89
= 1774 15352
imp 41894 89
all 41895
imp 41896 89
imp 41897 89
all 41898
imp 41899 89
= 9153 1776
imp 41901 89
all 41902
imp 41903 89
imp 41904 89
all 41905
imp 41906 89
imp 41907 1783
imp 41900 41908
spec 17830 1 17831
spec 1866 117 41910
spec 41909 17 41911
imp 1098 2890
= 1101 283
imp 41914 89
all 41915
imp 41916 89
imp 41917 89
imp 574 41918
imp 41919 89
imp 641 41920
imp 41921 89
imp 41913 41922
imp 41923 89
= 1784 15352
imp 41925 89
all 41926
imp 41927 89
imp 41928 89
all 41929
imp 41930 89
imp 41924 41931
spec 18621 5 18622
spec 41932 1 41933
mp 1974 41934 4030
mp 41893 41912 41935
mp 41886 41936 4030
mp 1949 41879 41937
mp 1971 4030 4030
intro 41939
intro 41940
mp 1973 4030 41941
intro 41942
dne 41943
= 238 254
imp 41945 89
all 41946
imp 41947 89
= 238 707
imp 41949 89
all 41950
imp 41951 89
imp 22310 382
imp 41952 41953
spec 9080 173 9081
spec 41954 5 41955
= 2 117
imp 41957 89
all 41958
imp 41959 89
imp 102 373
spec 180 0 4030
spec 41961 17 41962
spec 102 17 4030
mp 41960 41963 41964
mp 41948 41956 41965
mp 1147 41966 4030
mp 378 41944 41967
mp 530 4030 4030
intro 41969
intro 41970
mp 1969 41968 41971
intro 41972
dne 41973
mp 530 41938 41974
mp 1147 41975 4030
intro 41976
gen 41977
intro 41978
intro 41979
gen 41980
gen 41981
gen 41982
mp 1981 41877 41983
intro 41984
imp 1098 196
+ 153 1
= 41987 132
imp 41988 89
imp 1874 41989
imp 41990 89
imp 41991 89
all 41992
imp 41993 89
imp 641 41994
imp 41995 89
imp 41986 41996
imp 41997 89
imp 41998 89
all 41999
= 1084 283
imp 42001 89
imp 574 42002
imp 42003 89
imp 42004 89
all 42005
imp 42006 89
imp 378 42007
imp 42008 89
imp 1892 42009
imp 42010 89
imp 42011 89
all 42012
imp 42013 89
spec 1900 17 4030
spec 42014 5 42015
+ 283 1775
= 1774 42017
imp 42018 89
all 42019
imp 42020 89
imp 42021 89
all 42022
imp 42023 89
spec 42022 1 4030
+ 117 31315
= 31317 42026
spec 1944 0 4030
= 1736 1
+ 153 17
= 42030 1
* 117 0
+ 132 42032
= 1 42033
= 42033 1
= 42033 133
refl 42026
law 42037
subst 42036 31315 0 39662 42038
subst 42035 18937 117 18939 42039
subst 42034 42026 117 42040 42038
imp 1098 3486
+ 391 17
= 42043 132
imp 42044 89
all 42045
imp 42046 89
imp 42047 89
imp 871 42048
imp 42049 89
imp 641 42050
imp 42051 89
imp 42042 42052
imp 42053 89
imp 3367 1118
= 152 283
imp 42056 89
imp 1915 42057
imp 42058 89
imp 42059 89
all 42060
imp 42061 89
imp 511 42062
imp 42063 89
imp 42055 42064
imp 42065 89
imp 3367 2890
= 3388 283
imp 42068 89
all 42069
imp 42070 89
imp 42071 89
imp 1874 42072
imp 42073 89
imp 511 42074
imp 42075 89
imp 42067 42076
imp 42077 89
imp 42078 41988
imp 42066 42079
imp 3136 1118
+ 3104 1
= 42082 260
imp 42083 89
imp 16043 42084
imp 42085 89
imp 42086 89
all 42087
imp 42088 89
imp 3491 42089
imp 42090 89
imp 42081 42091
imp 42092 89
imp 3136 3386
= 3505 260
imp 42095 89
all 42096
imp 42097 89
imp 42098 89
imp 1915 42099
imp 42100 89
imp 3491 42101
imp 42102 89
imp 42094 42103
imp 42104 89
imp 42105 1917
imp 42093 42106
all 42107
= 1875 267
imp 42109 89
imp 1874 42110
imp 42111 89
imp 42112 89
all 42113
imp 42114 89
imp 641 42115
imp 42116 89
imp 1870 42117
imp 42118 89
= 1084 260
imp 15871 42120
imp 42119 42121
all 42122
all 42123
spec 1940 117 4030
spec 42124 17 42125
spec 42108 1 42126
spec 42080 5 42127
mp 41998 42128 4030
mp 42054 42129 4030
subst 42031 117 42026 42041 42130
+ 25650 5
= 1 42030
= 42030 42
refl 1121
law 42135
subst 42134 70 25650 40042 42136
subst 42133 1121 42132 42137 42136
+ 5 25650
spec 14423 25650 14424
= 1736 25
refl 31317
law 42142
subst 42141 70 25650 40042 42143
subst 42029 42139 42132 42140 42144
subst 42029 42132 1121 42138 42145
subst 42029 1121 42026 42131 42146
mp 42027 42028 42147
intro 42148
mp 1946 42025 42149
intro 42150
mp 42024 4030 42151
intro 42152
gen 42153
mp 42000 42016 42154
intro 42155
dne 42156
intro 42157
gen 42158
gen 42159
gen 42160
mp 1953 41985 42161
intro 42162
imp 3367 1098
+ 1906 1
= 42165 283
imp 42166 89
imp 1915 42167
imp 42168 89
imp 42169 89
all 42170
imp 42171 89
imp 511 42172
imp 42173 89
imp 42164 42174
imp 42175 89
imp 42078 1879
imp 42176 42177
imp 511 42178
imp 42105 1920
imp 42093 42180
imp 3491 42181
all 42182
imp 42120 89
imp 574 42184
imp 42185 89
imp 15871 42186
imp 42119 42187
imp 641 42188
all 42189
all 42190
spec 1934 117 4030
spec 42191 17 42192
spec 42183 5 42193
spec 42179 1 42194
= 0 17
imp 42196 89
spec 17411 17 17412
mp 41960 42198 41964
subst 196 0 17 4030 12304
mp 1098 4030 42200
intro 42201
mp 42197 42199 42202
mp 641 42195 42203
mp 1886 42204 4030
mp 1112 42205 4030
mp 1085 4030 4030
intro 42207
intro 42208
mp 1087 42206 42209
intro 42210
dne 42211
mp 1085 4030 42212
intro 42213
= 594 1
mp 1100 4030 4030
intro 42216
intro 42217
mp 1111 4030 42218
intro 42219
dne 42220
mp 1098 42221 4030
= 594 13
= 500 1
= 500 25650
refl 69
law 42226
subst 42225 17 0 4030 42227
subst 42224 3469 0 18941 42228
refl 1084
law 42230
subst 42223 69 0 42229 42231
subst 42215 2 1 32155 42232
subst 42215 1 117 42222 42233
mp 1085 4030 42234
intro 42235
mp 26497 42214 42236
intro 42237
dne 42238
intro 42239
intro 42240
gen 42241
gen 42242
gen 42243
gen 42244
mp 1941 42163 42245
intro 42246
mp 1883 4030 4030
intro 42248
intro 42249
mp 1885 4030 42250
intro 42251
dne 42252
mp 641 42253 4030
= 594 132
imp 42255 89
imp 3373 42256
imp 42257 89
= 3374 283
imp 42259 89
all 42260
imp 42261 89
imp 42262 89
imp 3373 42263
imp 42264 89
imp 1905 42260
imp 42266 89
+ 33484 1
= 42268 260
imp 42269 89
imp 16043 42270
imp 42271 89
= 5 17
imp 42273 89
imp 17904 42274
+ 1906 5
= 42276 283
imp 42277 89
imp 659 42278
imp 42279 89
+ 33484 17
= 42281 260
imp 42282 89
imp 18494 42283
imp 42284 89
+ 1749 1
= 42286 260
imp 42287 89
imp 16043 42288
imp 42289 89
imp 42290 30466
imp 42285 42291
+ 33561 117
= 42293 267
imp 42294 89
imp 23730 42295
imp 42296 89
+ 3517 1
= 42298 267
imp 42299 89
imp 2899 42300
imp 42301 89
imp 17930 17905
imp 42303 89
imp 42302 42304
imp 42297 42305
all 42306
+ 33662 17
= 42308 295
imp 42309 89
imp 12029 42310
imp 42311 89
+ 2632 1
= 42313 295
imp 42314 89
imp 17539 42315
imp 42316 89
imp 42317 17963
imp 42312 42318
all 42319
all 42320
= 255 293
imp 42322 89
all 42323
imp 42324 89
+ 33741 17
= 42326 293
imp 42327 89
imp 42325 42328
imp 42329 89
+ 296 1
= 42331 293
imp 42332 89
imp 23911 42333
imp 42334 89
imp 42335 1519
imp 42330 42336
all 42337
all 42338
all 42339
= 1907 889
imp 42341 89
imp 1905 42342
imp 42343 89
= 1916 889
imp 42345 89
imp 1915 42346
imp 42347 89
imp 42348 1519
imp 42344 42349
all 42350
all 42351
all 42352
all 42353
spec 1927 283 4030
spec 42354 132 42355
spec 42340 117 42356
spec 42321 5 42357
spec 42307 1 42358
spec 42292 17 42359
mp 42280 42360 4030
mp 42267 42361 4030
mp 42273 4030 4030
intro 42363
intro 42364
mp 42275 42362 42365
intro 42366
dne 42367
subst 42272 5 17 42368 4030
intro 42369
mp 1905 4030 4030
mp 42259 42371 4030
intro 42372
mp 42267 42370 42373
mp 1911 4030 42374
intro 42375
gen 42376
mp 42261 4030 42377
intro 42378
dne 42379
intro 42380
mp 42262 4030 4030
intro 42382
intro 42383
mp 42264 4030 42384
intro 42385
dne 42386
mp 42262 42381 42387
intro 42388
mp 3373 4030 4030
intro 42390
intro 42391
mp 42264 4030 42392
intro 42393
dne 42394
mp 3373 42389 42395
intro 42396
= 5 132
imp 3367 42398
imp 511 42265
imp 42400 89
imp 42399 42401
mp 42400 4030 4030
intro 42403
intro 42404
mp 42402 4030 42405
intro 42406
dne 42407
mp 511 42408 4030
mp 42265 42397 42409
intro 42410
mp 1876 4030 4030
intro 42412
intro 42413
mp 1878 4030 42414
intro 42415
dne 42416
mp 1876 42411 42417
intro 42418
mp 1874 4030 4030
intro 42420
intro 42421
mp 1878 4030 42422
intro 42423
dne 42424
mp 1874 42419 42425
intro 42426
mp 1879 42427 4030
mp 42258 4030 42428
intro 42429
gen 42430
mp 1881 42254 42431
intro 42432
dne 42433
intro 42434
intro 42435
intro 42436
gen 42437
gen 42438
gen 42439
gen 42440
mp 1935 42247 42441
intro 42442
= 283 198
imp 42444 89
all 42445
spec 489 132 4030
spec 41954 132 41955
mp 41948 42448 41965
intro 42371
intro 42450
mp 1910 4030 42451
intro 42452
dne 42453
mp 1905 42449 42454
mp 3491 42447 42455
imp 1515 89
imp 17903 42457
imp 42458 89
= 708 6
imp 42460 89
all 42461
imp 42462 89
* 198 132
+ 42464 117
= 42465 260
imp 42466 89
imp 42463 42467
imp 42468 89
* 198 17
+ 42470 5
= 42471 260
imp 42472 89
imp 178 42473
imp 42474 89
= 118 283
imp 42476 89
all 42477
imp 42478 89
= 8 260
imp 42480 89
all 42481
imp 42482 89
= 283 1
imp 42483 42484
imp 25213 42485
spec 219 132 4030
spec 42486 17 42487
= 255 173
imp 42489 89
all 42490
imp 42491 89
* 6 117
+ 42493 17
= 42494 267
+ 58 132
= 42496 267
imp 42497 515
imp 42495 42498
imp 42492 42499
= 708 254
imp 42501 89
all 42502
imp 42503 89
* 173 5
+ 42505 117
= 42506 295
* 173 1
+ 42508 283
= 42509 295
imp 42510 209
imp 42507 42511
imp 42504 42512
all 42513
= 956 707
imp 42515 89
all 42516
imp 42517 89
* 254 5
+ 42519 132
= 42520 293
= 733 293
imp 42522 209
imp 42521 42523
imp 42518 42524
all 42525
all 42526
= 715 889
= 718 889
imp 42529 209
imp 42528 42530
imp 713 42531
all 42532
all 42533
all 42534
= 715 896
= 718 896
imp 42537 209
imp 42536 42538
imp 713 42539
all 42540
all 42541
all 42542
all 42543
spec 727 260 4030
spec 42544 1 42545
spec 42535 5 42546
spec 42527 117 42547
spec 42514 17 42548
spec 42500 132 42549
mp 178 42550 4030
mp 42472 42551 4030
mp 42466 42552 4030
mp 29233 42488 42553
= 956 173
imp 42555 89
all 42556
imp 42557 89
* 6 283
+ 42559 132
= 42560 267
+ 58 17
= 42562 267
imp 42563 42483
imp 42561 42564
imp 42558 42565
+ 42505 283
= 42567 295
+ 42508 117
= 42569 295
imp 42570 209
imp 42568 42571
imp 25591 42572
all 42573
= 1478 707
imp 42575 89
all 42576
imp 42577 89
+ 42519 260
= 42579 293
imp 42580 42523
imp 42578 42581
all 42582
all 42583
spec 42535 117 42546
spec 42584 5 42585
spec 42574 132 42586
spec 42566 17 42587
mp 42463 42588 4030
mp 42466 42589 4030
mp 42472 42590 4030
mp 42479 42554 42591
mp 17903 4030 42592
+ 42464 5
= 42465 42594
= 9009 42
imp 42596 17903
= 19564 13
imp 42598 17930
all 42599
spec 46 117 4030
spec 42600 5 42601
spec 42597 42464 42602
= 42560 1
= 42494 42562
subst 3386 132 17 42592 23411
refl 42471
law 42607
subst 42605 17 132 42606 42608
= 1 42494
subst 42610 42471 260 4030 42608
subst 23721 42471 42594 42609 42611
subst 42604 260 42594 42612 4030
mp 42595 42603 42613
mp 1515 42593 42614
intro 42615
intro 42616
mp 42472 4030 4030
intro 42618
intro 42619
mp 42474 4030 42620
intro 42621
dne 42622
mp 42472 42617 42623
intro 42624
mp 178 4030 4030
intro 42626
intro 42627
mp 42474 4030 42628
intro 42629
dne 42630
mp 178 42625 42631
intro 42632
+ 2006 17
= 42634 267
imp 42635 89
imp 1665 42636
imp 42637 89
subst 42638 283 198 4030 4030
mp 42475 42633 42639
intro 42640
mp 42466 4030 4030
intro 42642
intro 42643
mp 42468 4030 42644
intro 42645
dne 42646
mp 42466 42641 42647
intro 42648
mp 42463 4030 4030
intro 42650
intro 42651
mp 42468 4030 42652
intro 42653
dne 42654
mp 42463 42649 42655
intro 42656
+ 13218 132
= 42658 267
imp 42659 89
imp 18137 42660
imp 42661 89
subst 42662 283 198 4030 4030
mp 42469 42657 42663
mp 42459 4030 42664
intro 42665
gen 42666
mp 42446 42456 42667
intro 42668
dne 42669
intro 42670
intro 42671
gen 42672
gen 42673
gen 42674
gen 42675
gen 42676
gen 42677
mp 1928 42443 42678
intro 42679
= 1084 132
imp 42681 89
imp 574 42682
imp 42683 89
imp 42684 89
all 42685
imp 42686 89
imp 42687 89
all 42688
imp 42689 89
imp 382 42690
spec 1096 5 4030
spec 42691 1 42692
spec 17411 1 17412
mp 102 42694 29675
subst 196 0 1 4030 12304
mp 196 4030 42696
intro 42697
mp 17409 42695 42698
mp 382 42693 42699
imp 42000 89
imp 3367 196
imp 1920 89
all 42703
imp 42704 89
imp 511 42705
imp 42706 89
imp 42702 42707
imp 42708 89
imp 42709 89
all 42710
imp 42711 89
spec 42710 5 4030
imp 1879 42176
imp 1920 42093
all 42715
imp 42186 42119
all 42717
all 42718
spec 1890 117 4030
spec 42719 17 42720
spec 42716 5 42721
spec 42714 1 42722
mp 1088 42723 4030
mp 1886 42713 42724
intro 42725
mp 42712 4030 42726
intro 42727
gen 42728
mp 1090 4030 42729
intro 42730
dne 42731
mp 42701 4030 42732
intro 42733
gen 42734
mp 1093 42700 42735
intro 42736
dne 42737
mp 1899 4030 42738
intro 42739
= 0 0
imp 196 42741
+ 31323 1
= 42743 17
imp 42744 89
imp 530 42745
imp 42746 89
imp 42747 89
all 42748
imp 42749 89
imp 382 42750
imp 42751 89
imp 42742 42752
imp 42753 89
spec 1897 0 4030
intro 12304
mp 42742 4030 42756
spec 17602 1 17603
mp 382 42758 4030
subst 18795 1 0 4030 18804
mp 17408 42759 42760
intro 42761
dne 42762
intro 42763
mp 42751 42757 42764
intro 42765
mp 42754 42755 42766
intro 42767
mp 1899 4030 42768
intro 42769
mp 197 42740 42770
intro 42771
dne 42772
gen 42773
gen 42774
mp 1901 42680 42775
intro 42776
spec 17602 17 17603
= 238 173
imp 42779 89
all 42780
imp 42781 89
imp 191 382
imp 42782 42783
spec 9080 198 9081
spec 42784 17 42785
spec 41961 1 41962
mp 102 42787 29675
mp 373 42786 42788
mp 574 4030 4030
intro 42790
intro 42791
mp 1087 4030 42792
intro 42793
dne 42794
mp 574 42789 42795
mp 641 42778 42796
subst 1099 17 0 4030 26588
mp 42196 42797 42798
intro 42799
dne 42800
intro 42801
mp 1870 4030 42802
spec 1880 1 4030
mp 1088 42804 4030
intro 42805
intro 42806
mp 1883 42803 42807
intro 42808
intro 42809
gen 42810
gen 42811
gen 42812
gen 42813
mp 1891 42777 42814
intro 42815
= 18634 7578
imp 42817 89
all 42818
imp 42819 89
imp 42820 89
all 42821
= 18644 7726
imp 42823 89
all 42824
imp 42825 89
imp 42826 89
all 42827
imp 42828 89
+ 295 7515
= 42830 7845
imp 42831 89
all 42832
imp 42833 89
imp 42834 89
all 42835
imp 42836 89
* 295 138
+ 267 42838
= 42839 7726
imp 42840 89
all 42841
imp 42842 89
spec 42835 140 4030
* 267 140
+ 260 42845
* 267 25
+ 132 42847
= 42846 42848
spec 42841 25 4030
= 42839 1
+ 41721 2632
+ 267 37362
+ 42853 28424
= 42854 1
+ 283 13937
+ 42856 2632
+ 260 33741
+ 42858 28424
= 42859 1
+ 18634 13937
+ 260 28424
+ 42862 33741
= 42863 1
+ 7578 13937
+ 4953 33741
= 42866 1
+ 13490 132
+ 28809 42868
* 295 140
+ 283 42870
= 1 42871
= 42871 1
+ 28809 13490
+ 132 42874
+ 29774 13591
+ 283 42876
= 42877 1
+ 132 13490
+ 28809 42879
+ 283 13591
+ 29774 42881
+ 29774 1
= 42882 42883
spec 35242 13490 35243
refl 42880
law 42886
subst 42884 42879 42868 42885 42887
+ 283 42883
+ 29774 4285
= 42889 42890
spec 35410 28809 35411
spec 42891 13490 42892
subst 42878 42880 42869 42888 42893
= 42871 4285
= 42870 1
* 267 42
* 295 1832
= 42898 1
+ 2634 13937
+ 296 33741
= 42901 1
+ 28809 13937
+ 29774 33741
= 42904 42883
spec 36946 17 36947
refl 42903
law 42907
subst 42905 13937 13490 42906 42908
+ 1 33741
= 42901 42910
spec 36946 1 36947
refl 42900
law 42913
subst 42911 2634 28809 42912 42914
subst 42902 42903 42874 42909 42915
* 295 8
+ 296 4954
= 42917 42918
* 293 8
+ 7515 2507
= 42920 42921
all 42922
spec 74 267 4030
spec 42923 1 42924
spec 42919 17 42925
subst 42899 42900 42874 42916 42926
= 42870 4954
spec 40738 1 40739
refl 42847
law 42930
subst 42928 25 42 42929 42931
subst 42896 42897 42874 42927 42932
refl 42848
law 42934
subst 42895 42847 42874 42933 42935
subst 42873 42875 42869 42894 42936
subst 42872 42848 42869 42937 42935
+ 28809 132
+ 42939 13490
+ 29774 283
+ 42941 13591
= 42942 1
+ 42941 1
= 42944 42890
+ 294 5
+ 42946 1
+ 294 8
= 42947 42948
all 42949
spec 23 28809 4030
spec 42950 132 42951
spec 42945 13490 42952
subst 42943 42880 42869 42888 42953
+ 42939 13937
+ 42941 33741
= 42956 42944
refl 42955
law 42958
subst 42957 13937 13490 42906 42959
= 42866 42910
= 4953 1
+ 132 28809
spec 35242 28809 35243
= 4953 4285
refl 7578
law 42966
subst 42965 2634 28809 42912 42967
subst 42962 42963 42939 42964 42968
refl 42865
law 42970
subst 42961 7578 42939 42969 42971
subst 42867 42955 42940 42960 42972
subst 42867 42940 42869 42954 42973
subst 42867 42869 42848 42938 42974
= 42863 42910
refl 42861
law 42977
subst 42976 18634 7578 4030 42978
subst 42864 42865 42848 42975 42979
+ 13490 283
+ 29756 42981
= 1 42863
+ 29756 283
+ 42984 13490
* 17 295
+ 42986 260
+ 42987 13591
= 42988 1
+ 283 13490
+ 29756 42990
+ 260 13591
+ 42986 42992
+ 42986 1
= 42993 42994
spec 12315 13490 12316
refl 42991
law 42997
subst 42995 42990 42981 42996 42998
+ 42987 1
+ 42986 2951
= 43000 43001
+ 34319 5
+ 43003 1
+ 34319 8
= 43004 43005
all 43006
spec 23 29756 4030
spec 43007 283 43008
spec 43002 13490 43009
subst 42989 42991 42982 42999 43010
+ 42984 13937
+ 42987 33741
= 43013 43000
refl 43012
law 43015
subst 43014 13937 13490 42906 43016
= 42862 1
+ 283 29756
spec 12315 29756 12316
= 42862 2951
spec 36946 5 36947
refl 18634
law 43023
subst 43021 2632 29756 43022 43024
subst 43018 43019 42984 43020 43025
subst 42976 18634 42984 43026 42978
subst 42864 43012 42985 43017 43027
subst 42864 42985 42982 43011 43028
subst 42983 42861 42982 43029 42978
+ 42981 29756
+ 13591 260
+ 43032 42986
= 43033 1
+ 13490 42984
+ 13591 42994
+ 13591 1
+ 42986 43037
= 43036 43038
+ 34256 8
+ 34256 1
+ 5 43041
= 43040 43042
all 43043
spec 34 13490 4030
spec 43044 29756 43045
spec 43039 283 43046
+ 13490 43019
+ 260 42986
+ 13591 43049
= 43050 43037
refl 43048
law 43052
subst 43051 43019 42984 43020 43053
+ 43032 1
+ 13591 2951
= 43055 43056
+ 34256 5
+ 43058 1
= 43059 43040
all 43060
spec 23 13490 4030
spec 43061 283 43062
spec 43057 29756 43063
subst 43034 43048 43035 43054 43064
subst 43034 43035 42982 43047 43065
+ 42981 2632
+ 43032 28424
= 43068 43055
refl 43067
law 43070
subst 43069 2632 29756 43022 43071
+ 1 28424
= 42859 43073
= 42858 1
= 42858 2951
refl 42856
law 43077
subst 43076 13937 13490 42906 43078
subst 43075 42990 42981 42996 43079
refl 42857
law 43081
subst 43074 42856 42981 43080 43082
subst 42860 43067 43031 43072 43083
subst 42860 43031 42982 43066 43084
subst 42860 42982 42861 43030 43085
subst 42860 42861 42848 42980 43086
= 42854 43073
refl 42852
law 43089
subst 43088 41721 42856 4030 43090
subst 42855 42857 42848 43087 43091
+ 13485 260
+ 29756 43093
= 1 42854
+ 43093 29756
+ 13586 267
+ 43097 42986
= 43098 1
+ 29756 260
+ 13485 43100
+ 13586 42994
+ 13586 1
+ 42986 43103
= 43102 43104
+ 1026 8
+ 1026 1
+ 5 43107
= 43106 43108
all 43109
spec 34 13485 4030
spec 43110 29756 43111
spec 43105 260 43112
+ 260 29756
+ 13485 43114
+ 267 42986
+ 13586 43116
= 43117 43103
spec 38047 29756 38048
refl 43115
law 43120
subst 43118 43114 43100 43119 43121
+ 43097 1
+ 13586 3549
= 43123 43124
+ 1026 5
+ 43126 1
= 43127 43106
all 43128
spec 23 13485 4030
spec 43129 260 43130
spec 43125 29756 43131
subst 43099 43115 43101 43122 43132
subst 43099 43101 43094 43113 43133
+ 43093 2632
+ 43097 28424
= 43136 43123
refl 43135
law 43138
subst 43137 2632 29756 43022 43139
= 42853 1
+ 260 13485
spec 38047 13485 38048
= 42853 3549
spec 36946 117 36947
refl 41721
law 43146
subst 43144 13932 13485 43145 43147
subst 43141 43142 43093 43143 43148
subst 43088 41721 43093 43149 43090
subst 42855 43135 43096 43140 43150
subst 42855 43096 43094 43134 43151
subst 43095 42852 43094 43152 43090
+ 29756 13485
+ 260 43154
+ 42986 13586
+ 267 43156
= 43157 1
+ 29756 43142
+ 267 13586
+ 42986 43160
= 43161 42994
refl 43159
law 43163
subst 43162 43142 43093 43143 43164
+ 267 42994
+ 42986 3549
= 43166 43167
spec 37975 29756 37976
spec 43168 13485 43169
subst 43158 43159 43094 43165 43170
= 42839 3549
= 42838 1
* 267 1832
* 295 1748
= 43175 1
+ 2632 13932
+ 28424 37362
= 43178 1
+ 29756 13932
+ 42986 37362
= 43181 42994
refl 43180
law 43183
subst 43182 13932 13485 43145 43184
+ 1 37362
= 43178 43186
refl 43177
law 43188
subst 43187 2632 29756 43022 43189
subst 43179 43180 43154 43185 43190
* 295 25
+ 28424 4954
= 43192 43193
spec 42923 5 42924
spec 43194 117 43195
subst 43176 43177 43154 43191 43196
= 42838 4954
spec 9010 5 9011
refl 42845
law 43200
subst 43198 140 1832 43199 43201
subst 43173 43174 43154 43197 43202
refl 42846
law 43204
subst 43172 42845 43154 43203 43205
subst 42851 43155 43094 43171 43206
subst 42851 43094 42852 43153 43207
subst 42851 42852 42848 43092 43208
mp 42849 42850 43209
intro 43210
mp 42843 42844 43211
intro 43212
mp 42837 4030 43213
intro 43214
gen 43215
mp 42819 4030 43216
intro 43217
dne 43218
mp 42829 4030 43219
intro 43220
gen 43221
mp 42822 4030 43222
intro 43223
dne 43224
mp 18888 4030 43225
intro 43226
gen 43227
mp 1764 4030 43228
intro 43229
dne 43230
mp 18881 4030 43231
intro 43232
gen 43233
mp 1767 4030 43234
intro 43235
dne 43236
intro 43237
intro 43238
gen 43239
gen 43240
gen 43241
gen 43242
mp 1869 42816 43243
intro 43244
imp 417 1516
imp 126 43246
spec 219 5 4030
spec 43247 1 43248
= 255 7636
imp 43250 89
all 43251
imp 43252 89
imp 43253 126
imp 1863 43254
= 174 12312
imp 43256 89
all 43257
imp 43258 89
imp 43259 113
imp 17819 43260
all 43261
spec 1840 17 4030
spec 43262 5 43263
spec 43255 1 43264
mp 1783 43265 4030
= 118 1832
imp 43267 89
all 43268
imp 43269 89
= 255 132
imp 43271 89
all 43272
imp 43273 89
imp 769 1665
imp 43274 43275
spec 23435 17 23436
spec 43276 42 43277
mp 871 43278 4030
spec 43268 1 4030
mp 14423 43280 42929
intro 43281
mp 43270 43279 43282
mp 1836 43266 43283
mp 113 43249 43284
= 7 1751
imp 43286 89
all 43287
imp 43288 89
= 174 7636
imp 43290 89
all 43291
imp 43292 89
imp 43293 113
imp 1856 43294
spec 43262 1 43263
spec 43295 5 43296
+ 132 1304
= 15264 43298
imp 43299 89
all 43300
imp 43301 89
imp 43302 89
all 43303
imp 43304 89
imp 1863 43305
= 18666 17803
imp 43307 89
all 43308
imp 43309 89
imp 43310 89
all 43311
imp 43312 89
imp 17819 43313
all 43314
spec 1795 17 4030
spec 43315 5 43316
spec 43306 1 43317
mp 1783 43318 4030
mp 1792 43297 43319
= 118 1751
imp 43321 89
all 43322
imp 43323 89
imp 769 191
imp 3373 43325
+ 5 17
imp 113 1665
imp 1147 43328
all 43329
spec 130 198 4030
spec 43330 17 43331
spec 43326 43327 43332
mp 574 43333 4030
= 18 43327
spec 43322 5 4030
spec 40738 5 40739
mp 43335 43336 43337
intro 43338
mp 43324 43334 43339
mp 43289 43320 43340
mp 209 43285 43341
intro 43342
intro 43343
intro 43344
gen 43345
gen 43346
gen 43347
mp 1847 43245 43348
intro 43349
+ 1832 1
= 43351 17
imp 43352 89
all 43353
imp 43354 89
= 255 1748
imp 43356 89
all 43357
imp 43358 89
+ 1748 1
= 43360 5
imp 43361 89
all 43362
imp 43363 89
imp 43364 1665
imp 43359 43365
spec 23435 42 23436
spec 43366 5 43367
mp 1836 43368 4030
imp 191 43364
imp 1856 43370
+ 7743 1
= 43372 5
imp 43373 89
all 43374
imp 43375 89
imp 191 43376
imp 17819 43377
all 43378
spec 1830 17 4030
spec 43379 1 43380
spec 43371 5 43381
mp 1792 43382 43319
imp 425 574
spec 705 5 4030
spec 43384 1 43385
mp 205 43386 4030
mp 530 43383 43387
mp 43355 43369 43388
mp 23425 23426 43389
intro 43390
dne 43391
intro 43392
intro 43393
gen 43394
gen 43395
gen 43396
mp 1841 43350 43397
intro 43398
= 25 173
imp 43400 89
all 43401
imp 43402 89
imp 1665 126
imp 31359 43404
imp 113 769
imp 3027 43406
all 43407
spec 130 5 4030
spec 43408 6 43409
spec 43405 1 43410
spec 107 5 4030
mp 43403 43411 43412
mp 191 43413 4030
= 41773 17
imp 43415 89
all 43416
imp 43417 89
= 164 17
imp 43419 89
all 43420
imp 43421 89
= 41773 140
imp 43423 89
all 43424
imp 43425 89
+ 132 283
+ 43427 1
= 43428 138
imp 43429 89
all 43430
imp 43431 89
= 139 5
imp 43433 89
all 43434
imp 43435 89
= 43428 5
imp 43437 89
all 43438
imp 43439 89
imp 43436 43440
imp 43432 43441
+ 283 260
+ 43443 1
= 43444 17
imp 43445 89
all 43446
imp 43447 89
= 43444 5
imp 43449 89
all 43450
imp 43451 89
imp 113 43452
imp 43448 43453
all 43454
spec 130 1751 4030
spec 43455 25 43456
spec 43442 5 43457
= 118 117
imp 43459 89
all 43460
imp 43461 89
= 43428 4267
imp 43463 89
all 43464
imp 43465 89
imp 28779 43466
imp 28775 43467
= 4285 283
imp 43469 89
all 43470
imp 43471 89
+ 283 17
+ 43473 1
= 43474 623
imp 43475 89
all 43476
imp 43477 89
imp 113 43478
imp 43472 43479
all 43480
+ 10545 1
= 43482 140
imp 43483 89
all 43484
imp 43485 89
imp 113 43486
imp 25508 43487
all 43488
all 43489
spec 149 17 4030
spec 43490 17 43491
spec 43481 117 43492
spec 43468 1 43493
spec 97 17 4030
mp 43462 43494 43495
= 1304 5
imp 43497 89
all 43498
imp 43499 89
imp 197 28779
imp 43500 43501
spec 1710 117 4030
spec 43502 1 43503
+ 138 1304
= 1760 43505
imp 43506 89
all 43507
imp 43508 89
imp 43509 89
all 43510
imp 43511 89
imp 43512 2258
imp 2258 43512
imp 43514 89
imp 43513 43515
+ 43473 3519
= 3518 43517
imp 43518 89
all 43519
imp 43520 89
imp 43521 89
all 43522
imp 43523 89
imp 43524 43500
imp 43500 43524
imp 43526 89
imp 43525 43527
imp 43528 89
+ 1805 2634
= 3951 43530
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
all 43535
imp 43536 89
= 3519 5
imp 43538 89
all 43539
imp 43540 89
imp 43537 43541
imp 43541 43537
imp 43543 89
imp 43542 43544
imp 43545 89
all 43546
spec 1820 117 4030
spec 43547 17 43548
spec 43529 1 43549
mp 43513 4030 4030
intro 43551
intro 43552
mp 43516 43550 43553
intro 43554
dne 43555
= 1 140
refl 25
law 43558
subst 43557 25 5 4030 43559
subst 18519 5 25 43560 4030
mp 43512 43556 43561
mp 2258 43504 43562
mp 197 43563 4030
mp 769 43496 43564
mp 43426 43458 43565
= 140 1
imp 43567 43436
spec 115 25 4030
spec 43568 5 43569
mp 110 43570 4030
mp 43422 43566 43571
intro 43572
imp 22310 17905
spec 194 17 4030
spec 43574 5 43575
mp 1147 43576 4030
= 18937 1
= 18937 118
refl 18926
law 43580
subst 43579 0 1 42760 43581
subst 43578 25 5 4030 43582
= 1 18937
subst 43584 18926 17 18928 43581
subst 17904 18926 5 43583 43585
mp 37 43577 43586
intro 43587
mp 197 43573 43588
mp 43418 4030 43589
intro 43590
gen 43591
mp 112 43414 43592
intro 43593
dne 43594
intro 43595
intro 43596
gen 43597
gen 43598
gen 43599
mp 1831 43399 43600
intro 43601
+ 0 1775
= 1784 43603
imp 43604 89
all 43605
imp 43606 89
imp 43607 89
all 43608
imp 43609 89
+ 0 1304
= 15264 43611
imp 43612 89
all 43613
imp 43614 89
imp 43615 89
all 43616
imp 43617 89
imp 43618 2258
spec 1746 17 4030
spec 43619 1 43620
+ 1805 1442
+ 18937 1775
= 43622 43623
imp 43624 89
all 43625
imp 43626 89
imp 43627 89
all 43628
imp 43629 89
+ 1751 1749
+ 18926 1304
= 43631 43632
imp 43633 89
all 43634
imp 43635 89
imp 43636 89
all 43637
imp 43638 89
= 1848 43611
imp 43640 89
all 43641
imp 43642 89
imp 43643 89
all 43644
imp 43645 89
imp 43639 43646
+ 1748 3517
+ 1751 3519
= 43648 43649
imp 43650 89
all 43651
imp 43652 89
imp 43653 89
all 43654
imp 43655 89
imp 43656 17810
all 43657
+ 1748 2632
+ 1751 2634
= 43659 43660
imp 43661 89
all 43662
imp 43663 89
imp 43664 89
all 43665
imp 43666 89
= 4917 18681
imp 43668 89
all 43669
imp 43670 89
imp 43671 89
all 43672
imp 43673 89
imp 43667 43674
all 43675
all 43676
spec 1772 17 4030
spec 43677 1 43678
spec 43658 0 43679
spec 43647 5 43680
+ 14970 1749
= 43682 1849
imp 43683 89
all 43684
imp 43685 89
imp 43686 89
all 43687
imp 43688 89
+ 5 0
= 1 18926
add0 5
law 43692
refl 43690
law 43694
subst 43691 43690 5 43693 43695
refl 8
law 43697
spec 43306 8 43317
mp 1813 43699 4030
subst 43305 8 8 43698 43700
subst 43689 5 43690 43696 43701
mp 43630 43681 43702
mp 43610 43621 43703
intro 43704
mp 1814 4030 43705
= 43622 1785
imp 43707 89
all 43708
imp 43709 89
imp 43710 89
all 43711
imp 43712 89
+ 14970 1304
= 15264 43714
imp 43715 89
all 43716
imp 43717 89
imp 43718 89
all 43719
imp 43720 89
imp 43689 43721
spec 43315 8 43316
spec 43722 5 43723
+ 132 0
+ 43725 1304
= 15264 43726
imp 43727 89
all 43728
imp 43729 89
imp 43730 89
all 43731
imp 43732 89
imp 43646 43639
imp 17810 43656
all 43735
imp 43674 43667
all 43737
all 43738
spec 1800 17 4030
spec 43739 1 43740
spec 43736 0 43741
spec 43734 5 43742
imp 2258 43618
spec 1803 17 4030
spec 43744 1 43745
mp 1725 43746 4030
mp 43610 43743 43747
subst 43733 8 8 43698 43748
subst 43689 43690 5 43693 43749
mp 43713 43724 43750
intro 43751
mp 1815 43706 43752
intro 43753
gen 43754
gen 43755
gen 43756
mp 1821 43602 43757
intro 43758
= 1774 43603
imp 43760 89
all 43761
imp 43762 89
imp 43763 89
all 43764
imp 43765 89
+ 17 42032
= 43767 1737
imp 43768 89
all 43769
imp 43770 89
spec 43764 0 4030
= 31316 2660
spec 43769 1 4030
= 43767 1
= 153 1
+ 0 153
= 1 43777
= 43777 1
+ 0 25650
spec 3 25650 4030
= 43777 2
refl 2660
law 43783
subst 43782 70 25650 40042 43784
subst 43779 43780 25650 43781 43785
subst 43778 2660 25650 43786 43784
subst 43776 25650 2660 43787 40042
= 1 153
refl 70
law 43790
subst 43789 70 5 4030 43791
subst 1516 70 2660 43788 43792
= 43767 25
refl 31316
law 43795
subst 43794 31315 0 39662 43796
subst 43775 43690 5 43693 43797
subst 43775 5 2660 43793 43798
mp 43773 43774 43799
intro 43800
mp 43771 43772 43801
intro 43802
mp 43766 4030 43803
intro 43804
gen 43805
mp 1706 4030 43806
intro 43807
dne 43808
intro 43809
gen 43810
gen 43811
mp 1804 43759 43812
intro 43813
+ 2631 3517
+ 41764 3519
= 43815 43816
imp 43817 89
all 43818
imp 43819 89
imp 43820 89
all 43821
imp 43822 89
+ 13169 2632
+ 43427 2634
= 43824 43825
imp 43826 89
all 43827
imp 43828 89
imp 43829 89
all 43830
imp 43831 89
= 41826 43816
imp 43833 89
all 43834
imp 43835 89
spec 43830 5 4030
spec 43834 1 4030
= 41826 1
= 1 41783
= 41783 1
subst 43841 41763 41736 41782 41787
subst 43840 1752 41736 43842 41786
subst 41739 41736 1752 43843 41761
subst 41841 1760 1761 4030 41849
subst 41731 41714 1752 43844 43845
= 1 41730
subst 43847 41713 41798 41851 41849
subst 43839 41800 41798 41825 41831
subst 43839 41798 41713 43848 43849
subst 43839 41713 1752 43846 43850
mp 1753 43838 43851
intro 43852
mp 43836 43837 43853
intro 43854
mp 43832 4030 43855
intro 43856
gen 43857
mp 1764 4030 43858
intro 43859
dne 43860
mp 43823 4030 43861
intro 43862
gen 43863
mp 1767 4030 43864
intro 43865
dne 43866
intro 43867
gen 43868
gen 43869
gen 43870
gen 43871
mp 1801 43814 43872
intro 43873
= 1848 43298
imp 43875 89
all 43876
imp 43877 89
imp 43878 89
all 43879
imp 43880 89
= 17802 18520
imp 43882 89
all 43883
imp 43884 89
imp 43885 89
all 43886
imp 43887 89
spec 43886 1 4030
= 1776 1774
spec 43876 5 4030
+ 132 3104
= 1 43892
refl 1774
law 43894
subst 43893 1774 1776 4030 43895
mp 43890 43891 43896
intro 43897
mp 43878 43889 43898
intro 43899
mp 43888 4030 43900
intro 43901
gen 43902
mp 1779 4030 43903
intro 43904
dne 43905
mp 43881 4030 43906
intro 43907
gen 43908
mp 1782 4030 43909
intro 43910
dne 43911
intro 43912
gen 43913
gen 43914
gen 43915
mp 1796 43874 43916
intro 43917
subst 43841 41736 41714 41762 43842
subst 43839 1752 41714 43919 4030
= 1 41826
subst 43921 1750 41798 43849 41830
subst 41731 41798 1750 43922 41851
subst 41731 1750 41714 43920 43923
mp 41715 41729 43924
mp 1762 41712 43925
intro 43926
mp 41710 41711 43927
intro 43928
mp 18633 4030 43929
intro 43930
gen 43931
mp 1755 4030 43932
intro 43933
dne 43934
mp 3527 4030 43935
intro 43936
gen 43937
mp 1758 4030 43938
intro 43939
dne 43940
intro 43941
gen 43942
gen 43943
gen 43944
gen 43945
mp 1773 43918 43946
intro 43947
= 1775 117
imp 43949 89
all 43950
imp 43951 89
+ 117 151
= 1775 43953
imp 43954 89
all 43955
imp 43956 89
= 1775 151
imp 43958 89
all 43959
imp 43960 89
= 1304 4267
imp 43962 89
all 43963
imp 43964 89
= 1304 132
imp 43966 89
all 43967
imp 43968 89
imp 43965 43969
imp 43500 43970
= 3519 18
imp 43972 89
all 43973
imp 43974 89
= 3519 17
imp 43976 89
all 43977
imp 43978 89
imp 43975 43979
imp 43541 43980
all 43981
spec 1734 117 4030
spec 43982 17 43983
spec 43971 153 43984
= 153 153
spec 43959 5 4030
refl 153
law 43988
mp 43986 43987 43989
intro 43990
mp 43961 43985 43991
= 391 1736
spec 43955 1 4030
= 1442 1
= 1 43953
refl 1736
law 43997
subst 43996 1736 1737 4030 43998
+ 0 1442
= 1 44000
= 44000 1
+ 0 2006
spec 3 2006 4030
= 44000 2
refl 1737
law 44006
subst 44005 391 2006 40257 44007
subst 44002 44003 2006 44004 44008
subst 44001 1737 2006 44009 44007
subst 43995 2006 1737 44010 40257
subst 43995 1737 1736 43999 44011
mp 43993 43994 44012
intro 44013
mp 43957 43992 44014
mp 43952 4030 44015
intro 44016
gen 44017
mp 1740 4030 44018
intro 44019
dne 44020
mp 395 4030 44021
intro 44022
gen 44023
mp 1743 4030 44024
intro 44025
dne 44026
intro 44027
gen 44028
gen 44029
mp 1747 43948 44030
intro 44031
= 391 43327
imp 44033 89
all 44034
imp 44035 89
imp 14969 89
= 1775 18
imp 44038 89
all 44039
imp 44040 89
imp 44041 2258
imp 44037 44042
= 1304 17
imp 44044 89
all 44045
imp 44046 89
= 1304 18
imp 44048 89
all 44049
imp 44050 89
imp 44051 43500
imp 44047 44052
all 44053
spec 1729 17 4030
spec 44054 1 44055
spec 44043 5 44056
mp 1725 44057 4030
spec 14423 1 14424
subst 2258 8 13 44059 4030
mp 44036 44058 44060
intro 44061
intro 44062
gen 44063
gen 44064
gen 44065
mp 1735 44032 44066
intro 44067
= 1304 117
imp 44069 89
all 44070
imp 44071 89
+ 14970 1
= 44073 132
imp 44074 89
all 44075
imp 44076 89
spec 92 132 4030
subst 43541 0 17 42798 44078
intro 44079
= 118 0
imp 44081 89
all 44082
imp 44083 89
spec 1716 17 4030
= 41773 37006
imp 44086 89
all 44087
imp 44088 89
= 4268 24723
imp 44090 89
all 44091
imp 44092 89
= 133 0
imp 44094 89
all 44095
imp 44096 89
imp 44093 44097
spec 4291 0 4293
spec 44098 117 44099
= 44073 37006
imp 44101 89
all 44102
imp 44103 89
= 41773 14970
imp 44105 89
all 44106
imp 44107 89
+ 283 132
= 43428 44109
imp 44110 89
all 44111
imp 44112 89
+ 44109 1
= 44114 5
imp 44115 89
all 44116
imp 44117 89
imp 44118 43440
imp 44113 44119
+ 0 117
spec 43455 1805 43456
spec 44120 44121 44122
= 1751 1805
= 41764 1
imp 44125 43440
spec 115 1751 4030
spec 44126 1805 44127
= 1 14970
refl 1805
law 44130
subst 44129 1805 1751 41790 44131
mp 44124 44128 44132
mp 44108 44123 44133
= 133 37006
imp 44135 89
all 44136
imp 44137 89
= 44114 283
imp 44139 89
all 44140
imp 44141 89
imp 28779 44118
imp 44142 44143
+ 260 283
+ 44145 1
= 44146 17
imp 44147 89
all 44148
imp 44149 89
= 44146 5
imp 44151 89
all 44152
imp 44153 89
imp 113 44154
imp 44150 44155
all 44156
spec 130 1805 4030
spec 44157 117 44158
spec 44144 44121 44159
mp 44077 44160 4030
= 117 44121
spec 31085 44121 31086
= 1 37006
spec 3 117 4030
refl 44121
law 44166
subst 44164 44121 117 44165 44167
mp 44162 44163 44168
mp 44138 44161 44169
mp 44104 44134 44170
mp 44089 44100 44171
mp 44084 44085 44172
mp 1098 44080 44173
intro 44174
= 42286 132
imp 44176 89
all 44177
imp 44178 89
= 44073 1749
imp 44180 89
all 44181
imp 44182 89
= 44114 2163
imp 44184 89
all 44185
imp 44186 89
+ 2163 1
= 44188 5
imp 44189 89
all 44190
imp 44191 89
imp 44192 44118
imp 44187 44193
spec 44157 1775 44158
spec 44194 117 44195
= 1805 1775
= 14970 1
imp 44198 44118
spec 115 1805 4030
spec 44199 1775 44200
= 1 1749
refl 1775
law 44203
subst 44202 1775 1805 4030 44204
mp 44197 44201 44205
mp 44183 44196 44206
= 42082 132
imp 44208 89
all 44209
imp 44210 89
= 42286 3104
imp 44212 89
all 44213
imp 44214 89
= 44188 2159
imp 44216 89
all 44217
imp 44218 89
+ 2159 1
= 44220 5
imp 44221 89
all 44222
imp 44223 89
imp 44224 44192
imp 44219 44225
+ 13932 1
= 44227 17
imp 44228 89
all 44229
imp 44230 89
= 44227 5
imp 44232 89
all 44233
imp 44234 89
imp 113 44235
imp 44231 44236
all 44237
spec 130 1775 4030
spec 44238 1442 44239
spec 44226 117 44240
= 44188 3517
imp 44242 89
all 44243
imp 44244 89
imp 113 44245
imp 22723 44246
= 3549 267
imp 44248 89
all 44249
imp 44250 89
+ 13937 1
= 44252 2632
imp 44253 89
all 44254
imp 44255 89
imp 113 44256
imp 44251 44257
all 44258
= 3544 117
imp 44260 89
all 44261
imp 44262 89
+ 28424 1
= 44264 153
imp 44265 89
all 44266
imp 44267 89
imp 113 44268
imp 44263 44269
all 44270
all 44271
spec 162 132 4030
spec 44272 132 44273
spec 44259 1 44274
spec 44247 5 44275
spec 97 132 4030
mp 43472 44276 44277
imp 425 417
spec 211 5 4030
spec 44279 1 44280
mp 205 44281 4030
mp 209 44278 44282
mp 44215 44241 44283
= 1442 117
= 3104 1
imp 44286 44224
spec 115 1442 4030
spec 44287 117 44288
mp 44285 44289 4030
mp 44211 44284 44290
mp 44179 44207 44291
mp 44077 44175 44292
mp 44072 4030 44293
intro 44294
= 3519 132
imp 44296 89
all 44297
imp 44298 89
spec 44297 1 4030
= 43298 14970
= 41788 9009
= 3517 132
imp 44302 44303
+ 1 13937
= 44305 13
= 13937 5
imp 44306 44307
all 44308
spec 46 1304 4030
spec 44309 117 44310
spec 44304 132 44311
= 3518 1
+ 2159 3517
= 44314 1
* 260 140
= 44316 1
= 44316 3519
refl 14993
law 44319
subst 44318 25 5 4030 44320
subst 44317 1749 14970 4030 44321
= 1 44316
* 260 118
+ 2159 3519
= 44324 44325
spec 34719 17 34720
spec 44326 1 44327
subst 44323 14993 14994 44328 44320
subst 44315 14993 14970 44322 44329
= 3518 41788
= 1 2159
refl 3104
law 44333
subst 44332 3104 132 4030 44334
refl 43298
law 44336
subst 44331 132 3104 44335 44337
subst 44313 14994 14970 44330 44338
mp 44301 44312 44339
mp 44069 44300 44340
intro 44341
mp 44299 4030 44342
intro 44343
gen 44344
mp 112 4030 44345
intro 44346
dne 44347
mp 44072 4030 44348
intro 44349
mp 205 44295 44350
intro 44351
dne 44352
mp 44072 4030 44353
intro 44354
gen 44355
mp 14965 4030 44356
intro 44357
dne 44358
mp 44037 4030 44359
intro 44360
gen 44361
mp 394 4030 44362
intro 44363
dne 44364
intro 44365
intro 44366
gen 44367
gen 44368
gen 44369
mp 1730 44068 44370
intro 44371
spec 219 1 4030
spec 218 0 44373
mp 1715 44374 4030
mp 102 44375 29675
intro 44376
gen 44377
mp 1717 44372 44378
intro 44379
= 41987 17
imp 44381 89
all 44382
imp 44383 89
= 118 153
imp 44385 89
all 44386
imp 44387 89
= 133 151
imp 44389 89
all 44390
imp 44391 89
= 152 5
imp 44393 89
all 44394
imp 44395 89
imp 44396 769
imp 44392 44397
spec 31364 70 31365
spec 44398 5 44399
= 133 1442
imp 44401 89
all 44402
imp 44403 89
imp 382 44404
spec 412 17 4030
spec 44405 1 44406
mp 382 44407 42699
mp 44388 44400 44408
imp 43776 44396
spec 115 70 4030
spec 44410 5 44411
mp 1704 44412 4030
mp 44384 44409 44413
intro 44414
= 153 391
subst 44416 1 0 4030 43791
subst 43776 31315 0 39662 44417
subst 1516 70 0 44418 43792
mp 1118 4030 44419
intro 44420
mp 197 44415 44421
mp 122 4030 44422
intro 44423
gen 44424
mp 1706 4030 44425
intro 44426
dne 44427
intro 44428
intro 44429
gen 44430
gen 44431
mp 1711 44380 44432
intro 44433
s 43327
+ 44435 1
= 44436 1805
imp 44437 89
all 44438
imp 44439 89
s 18
+ 44441 1
= 44442 4267
imp 44443 89
all 44444
imp 44445 89
imp 44446 3373
spec 1150 1 4030
spec 1149 17 44448
spec 44447 5 44449
= 7 14970
imp 44451 89
all 44452
imp 44453 89
= 25191 1
= 1 43327
refl 13
law 44457
subst 44456 13 1697 4030 44458
= 1 3133
subst 44460 1697 25181 36568 36566
subst 44455 1697 13 44459 44461
s 36231
+ 44463 1
= 44464 5
imp 44465 89
all 44466
imp 44467 89
= 1 1805
refl 18
law 44470
subst 44469 18 43327 43337 44471
= 44464 140
imp 44473 89
all 44474
imp 44475 89
imp 769 44476
imp 1684 44477
s 43473
+ 44479 1
= 44480 4267
imp 44481 89
all 44482
imp 44483 89
imp 113 44484
imp 19104 44485
all 44486
s 10545
+ 44488 1
= 44489 140
imp 44490 89
all 44491
imp 44492 89
imp 113 44493
imp 22269 44494
all 44495
all 44496
spec 1695 17 4030
spec 44497 5 44498
spec 44487 17 44499
spec 44478 17 44500
mp 1147 44501 4030
mp 43462 44502 43495
subst 44468 43327 18 44472 44503
subst 44454 25181 13 44462 44504
mp 44440 44450 44505
intro 44506
intro 44507
gen 44508
gen 44509
gen 44510
mp 1703 44434 44511
intro 44512
+ 707 17
+ 44514 1
= 44515 140
imp 44516 89
all 44517
imp 44518 89
= 1686 44514
imp 44520 89
all 44521
imp 44522 89
s 10534
+ 44524 1
+ 709 117
= 44525 44526
imp 44527 89
all 44528
imp 44529 89
+ 44526 1
= 44531 5
imp 44532 89
all 44533
imp 44534 89
= 44525 5
imp 44536 89
all 44537
imp 44538 89
imp 44535 44539
imp 44530 44540
s 10628
+ 44542 1
= 44543 17
imp 44544 89
all 44545
imp 44546 89
= 44543 5
imp 44548 89
all 44549
imp 44550 89
imp 113 44551
imp 44547 44552
all 44553
+ 254 5
spec 130 1138 4030
spec 44554 44555 44556
spec 44541 25 44557
= 1138 44555
= 1685 1
imp 44560 44539
spec 115 1138 4030
spec 44561 44555 44562
= 1 44514
s 133
= 708 44565
spec 11 117 4030
spec 44566 5 44567
refl 44555
law 44569
subst 44564 44555 1138 44568 44570
mp 44559 44563 44571
mp 44523 44558 44572
= 44531 4267
imp 44574 89
all 44575
imp 44576 89
imp 126 44577
imp 19104 44578
+ 938 17
+ 44580 1
= 44581 623
imp 44582 89
all 44583
imp 44584 89
imp 113 44585
imp 19163 44586
all 44587
+ 940 17
+ 44589 1
= 44590 140
imp 44591 89
all 44592
imp 44593 89
imp 113 44594
imp 17739 44595
all 44596
all 44597
spec 149 254 4030
spec 44598 17 44599
spec 44588 5 44600
spec 44579 1 44601
mp 1684 44602 4030
mp 113 44603 4030
mp 44519 44573 44604
intro 44605
intro 44606
gen 44607
gen 44608
gen 44609
gen 44610
mp 1696 44513 44611
intro 44612
= 956 938
imp 44614 89
all 44615
imp 44616 89
imp 28194 25907
imp 44618 89
imp 44619 89
imp 253 44620
imp 44621 89
imp 44622 89
imp 237 44623
imp 44624 89
imp 44625 89
all 44626
imp 44627 89
imp 44628 89
all 44629
imp 44630 89
imp 44631 89
all 44632
imp 44633 89
imp 44634 89
all 44635
imp 44636 89
imp 44637 1668
imp 1595 44638
imp 44617 44639
all 44640
all 44641
all 44642
all 44643
all 44644
imp 1676 44645
all 44646
= 956 0
imp 44648 89
all 44649
imp 44650 89
imp 29402 1397
imp 44652 89
imp 44653 89
imp 253 44654
imp 44655 89
imp 44656 89
imp 237 44657
imp 44658 89
imp 44659 89
all 44660
imp 44661 89
imp 44662 89
all 44663
imp 44664 89
imp 44665 89
all 44666
imp 44667 89
imp 44668 89
all 44669
imp 44670 89
imp 44671 1668
imp 1514 44672
imp 44651 44673
all 44674
all 44675
all 44676
all 44677
all 44678
ind 1676
= 956 283
imp 44681 89
all 44682
imp 44683 89
spec 186 132 4030
= 939 0
imp 44686 89
all 44687
imp 44688 89
imp 102 18151
imp 44689 44690
spec 29989 0 29990
spec 44691 132 44692
mp 44651 44693 4030
mp 18763 44694 18765
mp 44684 44685 44695
intro 44696
dne 44697
intro 44698
intro 44699
intro 44700
gen 44701
gen 44702
gen 44703
gen 44704
gen 44705
mp 44679 44680 44706
imp 30194 29846
imp 44708 89
imp 44709 89
all 44710
imp 44711 89
imp 44712 89
all 44713
= 1478 25951
imp 44715 89
all 44716
imp 44717 89
+ 25956 267
= 132 44719
imp 44720 89
all 44721
imp 44722 89
imp 44723 89
imp 44718 44724
imp 44725 89
imp 44726 25980
imp 44727 89
imp 44728 89
imp 28305 44729
imp 44730 89
imp 44731 89
imp 253 44732
imp 44733 89
imp 44734 89
imp 237 44735
imp 44736 89
imp 44737 89
all 44738
imp 44739 89
imp 44740 89
all 44741
imp 44742 89
imp 44743 89
all 44744
imp 44745 89
imp 44746 89
all 44747
imp 44748 89
= 132 30208
imp 44750 29949
imp 44751 89
imp 44752 89
imp 2506 44753
imp 44754 89
imp 44755 89
all 44756
imp 44757 89
imp 44758 89
all 44759
imp 44760 89
imp 44749 44761
imp 30463 30274
imp 44763 89
imp 44764 89
all 44765
imp 44766 89
imp 44767 89
all 44768
imp 44769 89
imp 28423 44770
all 44771
imp 1000 2319
all 44773
all 44774
all 44775
imp 44776 1179
imp 44777 89
imp 44778 89
imp 253 44779
imp 44780 89
imp 44781 89
imp 237 44782
imp 44783 89
imp 44784 89
all 44785
imp 44786 89
imp 44787 89
all 44788
imp 44789 89
imp 44790 89
all 44791
imp 44792 89
imp 44793 89
all 44794
imp 44795 89
= 117 37137
imp 44797 30334
imp 44798 89
imp 44799 89
imp 31181 44800
imp 44801 89
imp 44802 89
all 44803
imp 44804 89
imp 44805 89
all 44806
imp 44807 89
imp 44796 44808
all 44809
all 44810
+ 2687 897
s 44812
+ 44813 1
= 44814 302
imp 44815 89
all 44816
imp 44817 89
+ 307 44812
= 267 44819
imp 44820 89
all 44821
imp 44822 89
imp 44823 89
imp 44818 44824
imp 44825 89
imp 44826 2720
imp 44827 89
imp 292 44828
imp 276 44829
imp 1000 44830
all 44831
all 44832
all 44833
imp 44834 1179
imp 44835 89
imp 44836 89
imp 253 44837
imp 44838 89
imp 44839 89
imp 237 44840
imp 44841 89
imp 44842 89
all 44843
imp 44844 89
imp 44845 89
all 44846
imp 44847 89
imp 44848 89
all 44849
imp 44850 89
imp 44851 89
all 44852
imp 44853 89
+ 29696 1304
= 117 44855
imp 44856 37179
imp 44857 89
imp 44858 89
imp 31250 44859
imp 44860 89
imp 44861 89
all 44862
imp 44863 89
imp 44864 89
all 44865
imp 44866 89
imp 44854 44867
all 44868
all 44869
all 44870
spec 1326 267 4030
spec 44871 260 44872
spec 44811 283 44873
spec 44772 5 44874
spec 44762 1 44875
mp 44637 44876 4030
imp 1661 89
imp 27912 44878
imp 44879 89
imp 27914 89
subst 2890 117 29838 4030 9103
= 25 30069
imp 44883 89
all 44884
imp 44885 89
imp 126 18169
imp 17739 44887
imp 113 27618
imp 18165 44889
all 44890
spec 130 709 4030
spec 44891 5 44892
spec 44888 29838 44893
= 1478 295
imp 44895 89
all 44896
imp 44897 89
imp 2388 5739
imp 44899 89
imp 44900 89
imp 253 44901
imp 44902 89
imp 44903 89
imp 237 44904
imp 44905 89
imp 44906 89
all 44907
imp 44908 89
imp 44909 89
all 44910
imp 44911 89
imp 44912 89
all 44913
imp 44914 89
imp 44915 89
all 44916
imp 44917 89
imp 19844 2483
imp 44919 89
imp 44920 89
imp 2451 44921
imp 44922 89
imp 44923 89
imp 253 44924
imp 44925 89
imp 44926 89
imp 237 44927
imp 44928 89
imp 44929 89
all 44930
imp 44931 89
imp 44932 89
all 44933
imp 44934 89
imp 44935 89
all 44936
imp 44937 89
imp 44938 89
all 44939
imp 44940 89
imp 44941 18154
imp 44918 44942
imp 18143 44943
= 2729 2469
imp 44945 89
all 44946
imp 44947 89
+ 2474 896
= 17 44949
imp 44950 89
all 44951
imp 44952 89
imp 44953 89
imp 44948 44954
imp 44955 89
imp 44956 89
imp 5982 44957
imp 44958 89
imp 44959 89
imp 2788 44960
imp 44961 89
imp 44962 89
imp 253 44963
imp 44964 89
imp 44965 89
imp 237 44966
imp 44967 89
imp 44968 89
all 44969
imp 44970 89
imp 44971 89
all 44972
imp 44973 89
imp 44974 89
all 44975
imp 44976 89
imp 44977 89
all 44978
imp 44979 89
imp 30463 18172
imp 44980 44981
imp 18147 44982
all 44983
= 4801 2732
imp 44985 89
all 44986
imp 44987 89
+ 2737 1206
= 132 44989
imp 44990 89
all 44991
imp 44992 89
imp 44993 89
imp 44988 44994
imp 44995 89
imp 44996 8302
imp 44997 89
imp 44998 89
imp 3266 44999
imp 45000 89
imp 45001 89
imp 253 45002
imp 45003 89
imp 45004 89
imp 237 45005
imp 45006 89
imp 45007 89
all 45008
imp 45009 89
imp 45010 89
all 45011
imp 45012 89
imp 45013 89
all 45014
imp 45015 89
imp 45016 89
all 45017
imp 45018 89
imp 9466 18186
imp 45019 45020
imp 18161 45021
all 45022
all 45023
imp 9534 8441
imp 45025 89
imp 45026 89
imp 253 45027
imp 45028 89
imp 45029 89
imp 237 45030
imp 45031 89
imp 45032 89
all 45033
imp 45034 89
imp 45035 89
all 45036
imp 45037 89
imp 45038 89
all 45039
imp 45040 89
imp 45041 89
all 45042
imp 45043 89
imp 9608 1668
imp 45044 45045
imp 18180 45046
all 45047
all 45048
all 45049
= 956 1206
imp 45051 89
all 45052
imp 45053 89
imp 36080 18196
imp 45054 45055
all 45056
all 45057
all 45058
all 45059
spec 45060 260 4030
spec 45050 283 45061
spec 45024 132 45062
spec 44984 5 45063
spec 44944 1 45064
imp 23721 89
imp 45066 27618
imp 18418 45067
spec 215 260 4030
spec 45068 267 45069
= 1478 1464
imp 45071 89
all 45072
imp 45073 89
= 1465 6
imp 45075 89
all 45076
imp 45077 89
imp 45078 18418
spec 405 260 4030
spec 45079 267 45080
mp 45074 45081 4030
mp 15038 45070 45082
mp 4000 45083 4030
mp 44898 45065 45084
mp 31129 45085 4030
mp 30194 45086 4030
mp 18139 45087 18344
intro 45088
dne 45089
mp 17728 44894 45090
spec 43405 29838 43410
mp 43403 45092 43412
+ 28562 1329
= 255 45094
imp 45095 89
all 45096
imp 45097 89
+ 117 1345
= 7 45099
imp 45100 89
all 45101
imp 45102 89
imp 45103 89
imp 45098 45104
imp 45105 89
imp 44941 45106
imp 3543 45107
= 174 898
imp 45109 89
all 45110
imp 45111 89
= 7 914
imp 45113 89
all 45114
imp 45115 89
imp 45116 89
imp 45112 45117
imp 45118 89
imp 30463 45119
imp 2672 45120
all 45121
= 174 29681
imp 45123 89
all 45124
imp 45125 89
= 7 29697
imp 45127 89
all 45128
imp 45129 89
imp 45130 89
imp 45126 45131
imp 45132 89
imp 13108 45133
imp 3155 45134
all 45135
all 45136
+ 1205 1442
= 174 45138
imp 45139 89
all 45140
imp 45141 89
= 7 1224
imp 45143 89
all 45144
imp 45145 89
imp 45146 89
imp 45142 45147
imp 45148 89
imp 13158 45149
imp 9481 45150
all 45151
all 45152
all 45153
spec 1462 293 4030
spec 45154 295 45155
spec 45137 267 45156
spec 45122 5 45157
spec 45108 1 45158
mp 30068 45159 4030
mp 30194 45160 4030
mp 30073 4030 4030
intro 45162
intro 45163
mp 30080 45161 45164
intro 45165
dne 45166
mp 30073 45093 45167
mp 44886 45091 45168
subst 18169 29838 117 44882 45169
mp 27890 4030 45170
subst 1099 17 29841 4030 26588
= 8 30074
imp 45173 89
all 45174
imp 45175 89
imp 113 18151
imp 17728 45177
spec 29989 1 29990
spec 45178 29841 45179
mp 18137 4030 4030
intro 45181
intro 45182
mp 18139 45087 45183
intro 45184
dne 45185
mp 18137 45180 45186
imp 191 113
imp 43403 45188
spec 130 1 4030
spec 129 198 45190
spec 45189 29841 45191
spec 107 1 4030
mp 107 45192 45193
mp 30078 4030 4030
intro 45195
intro 45196
mp 30080 45161 45197
intro 45198
dne 45199
mp 30078 45194 45200
mp 45176 45187 45201
subst 18151 29841 17 45172 45202
mp 27912 45171 45203
intro 45204
mp 44881 4030 45205
intro 45206
imp 2451 9247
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
= 260 17
imp 42484 89
imp 45228 45229
imp 45230 89
imp 44941 45231
imp 45227 45232
= 267 5
imp 45234 31066
imp 45235 89
imp 30463 45236
imp 14524 45237
all 45238
imp 3206 9549
imp 45240 89
imp 45241 89
imp 253 45242
imp 45243 89
imp 45244 89
imp 237 45245
imp 45246 89
imp 45247 89
all 45248
imp 45249 89
imp 45250 89
all 45251
imp 45252 89
imp 45253 89
all 45254
imp 45255 89
imp 45256 89
all 45257
imp 45258 89
= 295 5
imp 45260 1517
imp 45261 89
imp 9466 45262
imp 45259 45263
all 45264
all 45265
imp 9573 8582
imp 45267 89
imp 45268 89
imp 253 45269
imp 45270 89
imp 45271 89
imp 237 45272
imp 45273 89
imp 45274 89
all 45275
imp 45276 89
imp 45277 89
all 45278
imp 45279 89
imp 45280 89
all 45281
imp 45282 89
imp 45283 89
all 45284
imp 45285 89
imp 9608 1519
imp 45286 45287
all 45288
all 45289
all 45290
imp 37236 1519
imp 36080 45292
all 45293
all 45294
all 45295
all 45296
imp 37303 1494
imp 45298 89
imp 45299 89
imp 253 45300
imp 45301 89
imp 45302 89
imp 237 45303
imp 45304 89
imp 45305 89
all 45306
imp 45307 89
imp 45308 89
all 45309
imp 45310 89
imp 45311 89
all 45312
imp 45313 89
imp 45314 89
all 45315
imp 45316 89
imp 37323 1519
imp 45317 45318
all 45319
all 45320
all 45321
all 45322
all 45323
spec 1527 293 4030
spec 45324 295 45325
spec 45297 267 45326
spec 45291 283 45327
spec 45266 132 45328
spec 45239 5 45329
spec 45233 1 45330
imp 12029 2319
all 45332
all 45333
all 45334
= 2729 12035
imp 45336 89
all 45337
imp 45338 89
+ 12040 896
= 132 45340
imp 45341 89
all 45342
imp 45343 89
imp 45344 89
imp 45339 45345
imp 45346 89
= 2324 12050
imp 45348 89
all 45349
imp 45350 89
+ 12055 889
= 17 45352
imp 45353 89
all 45354
imp 45355 89
imp 45356 89
imp 45351 45357
imp 45358 89
imp 45359 89
imp 45347 45360
imp 45361 89
imp 45362 89
imp 45335 45363
imp 45364 89
imp 45365 89
imp 253 45366
imp 45367 89
imp 45368 89
imp 237 45369
imp 45370 89
imp 45371 89
all 45372
imp 45373 89
imp 45374 89
all 45375
imp 45376 89
imp 45377 89
all 45378
imp 45379 89
imp 45380 89
all 45381
imp 45382 89
subst 45383 260 267 4030 4030
mp 3752 45331 45384
mp 30194 45385 4030
mp 17930 4030 4030
intro 45387
intro 45388
mp 17933 45386 45389
intro 45390
dne 45391
subst 15859 283 5 45392 18358
subst 1665 29838 117 44882 45167
subst 1915 5 283 45393 45394
mp 27890 4030 45395
mp 17931 4030 4030
intro 45397
intro 45398
mp 17933 45386 45399
intro 45400
dne 45401
subst 3386 132 1 45402 23411
subst 191 29841 17 45172 45200
subst 1874 1 132 45403 45404
mp 27912 45396 45405
intro 45406
mp 44881 4030 45407
intro 45408
mp 4000 45207 45409
intro 45410
dne 45411
intro 45412
mp 29842 4030 4030
intro 45414
intro 45415
mp 29844 4030 45416
intro 45417
dne 45418
mp 29842 45413 45419
intro 45420
mp 29839 4030 4030
intro 45422
intro 45423
mp 29844 4030 45424
intro 45425
dne 45426
mp 29839 45421 45427
intro 45428
mp 29845 4030 4030
intro 45430
intro 45431
mp 44708 4030 45432
intro 45433
dne 45434
mp 29845 45429 45435
intro 45436
mp 30194 4030 4030
intro 45438
intro 45439
mp 44708 4030 45440
intro 45441
dne 45442
mp 30194 45437 45443
intro 45444
mp 44709 45445 4030
mp 44881 4030 45446
intro 45447
gen 45448
mp 44711 4030 45449
intro 45450
dne 45451
mp 44880 4030 45452
intro 45453
gen 45454
mp 44714 44877 45455
intro 45456
dne 45457
intro 45458
intro 45459
intro 45460
gen 45461
gen 45462
gen 45463
gen 45464
gen 45465
intro 45466
gen 45467
mp 44647 44707 45468
intro 45469
gen 45470
gen 45471
mp 1680 44613 45472
intro 45473
imp 3047 36622
imp 45475 89
imp 45476 89
imp 253 45477
imp 45478 89
imp 45479 89
imp 237 45480
imp 45481 89
imp 45482 89
all 45483
imp 45484 89
imp 45485 89
all 45486
imp 45487 89
imp 45488 89
all 45489
imp 45490 89
imp 45491 89
all 45492
imp 45493 89
imp 3102 1519
imp 45494 45495
all 45496
all 45497
all 45498
all 45499
imp 1525 45500
all 45501
imp 39560 29430
imp 45503 89
imp 45504 89
imp 253 45505
imp 45506 89
imp 45507 89
imp 237 45508
imp 45509 89
imp 45510 89
all 45511
imp 45512 89
imp 45513 89
all 45514
imp 45515 89
imp 45516 89
all 45517
imp 45518 89
imp 45519 89
all 45520
imp 45521 89
imp 39580 1519
imp 45522 45523
all 45524
all 45525
all 45526
all 45527
ind 1525
imp 29402 39532
imp 45530 89
imp 45531 89
imp 253 45532
imp 45533 89
imp 45534 89
imp 237 45535
imp 45536 89
imp 45537 89
all 45538
imp 45539 89
imp 45540 89
all 45541
imp 45542 89
imp 45543 89
all 45544
imp 45545 89
imp 45546 89
all 45547
imp 45548 89
imp 45549 39555
imp 29454 1397
imp 45551 89
imp 45552 89
imp 253 45553
imp 45554 89
imp 45555 89
imp 237 45556
imp 45557 89
imp 45558 89
all 45559
imp 45560 89
imp 45561 89
all 45562
imp 45563 89
imp 45564 89
all 45565
imp 45566 89
imp 45567 89
all 45568
imp 45569 89
imp 45570 1420
all 45571
+ 28240 1329
s 45573
+ 45574 1
= 45575 302
imp 45576 89
all 45577
imp 45578 89
+ 307 45573
= 267 45580
imp 45581 89
all 45582
imp 45583 89
imp 45584 89
imp 45579 45585
imp 45586 89
imp 45587 28273
imp 45588 89
imp 292 45589
imp 276 45590
imp 259 45591
all 45592
all 45593
all 45594
imp 45595 1397
imp 45596 89
imp 45597 89
imp 253 45598
imp 45599 89
imp 45600 89
imp 237 45601
imp 45602 89
imp 45603 89
all 45604
imp 45605 89
imp 45606 89
all 45607
imp 45608 89
imp 45609 89
all 45610
imp 45611 89
imp 45612 89
all 45613
imp 45614 89
imp 45615 1420
all 45616
all 45617
spec 1424 283 4030
spec 45618 132 45619
spec 45572 5 45620
spec 45550 1 45621
mp 39580 45622 4030
mp 1419 45623 39636
intro 45624
dne 45625
subst 1119 5 51 45626 18906
imp 29402 29469
imp 45628 89
imp 45629 89
imp 253 45630
imp 45631 89
imp 45632 89
imp 237 45633
imp 45634 89
imp 45635 89
all 45636
imp 45637 89
imp 45638 89
all 45639
imp 45640 89
imp 45641 89
all 45642
imp 45643 89
imp 45644 89
all 45645
imp 45646 89
imp 45647 29492
spec 45572 117 45620
spec 45648 17 45649
mp 45522 45650 4030
mp 29398 45651 29598
intro 45652
dne 45653
subst 17931 51 5 45627 45654
mp 1515 4030 45655
mp 1419 45623 39644
intro 45657
dne 45658
subst 18795 1 0 45659 18804
mp 29398 45651 26583
intro 45661
dne 45662
subst 17904 0 1 45660 45663
mp 1516 45656 45664
intro 45665
intro 45666
intro 45667
gen 45668
gen 45669
gen 45670
gen 45671
mp 45528 45529 45672
= 283 29775
= 132 29778
imp 45675 89
imp 45674 45676
imp 45677 89
imp 45678 89
imp 29282 45679
imp 45680 89
imp 45681 89
all 45682
imp 45683 89
imp 45684 89
all 45685
imp 28194 37092
imp 45687 89
imp 45688 89
imp 253 45689
imp 45690 89
imp 45691 89
imp 237 45692
imp 45693 89
imp 45694 89
all 45695
imp 45696 89
imp 45697 89
all 45698
imp 45699 89
imp 45700 89
all 45701
imp 45702 89
imp 45703 89
all 45704
imp 45705 89
= 260 29838
imp 45707 29843
imp 45708 89
imp 45709 89
imp 30194 45710
imp 45711 89
imp 45712 89
all 45713
imp 45714 89
imp 45715 89
all 45716
imp 45717 89
imp 45706 45718
spec 30222 117 30352
spec 45719 17 45720
mp 45494 45721 4030
= 283 117
imp 17903 89
imp 45723 45724
imp 45725 89
= 283 30208
= 132 29947
imp 45728 89
imp 45727 45729
imp 45730 89
imp 45731 89
imp 2506 45732
imp 45733 89
imp 45734 89
all 45735
imp 45736 89
imp 45737 89
all 45738
= 1465 25951
imp 45740 89
all 45741
imp 45742 89
+ 25956 295
= 132 45744
imp 45745 89
all 45746
imp 45747 89
imp 45748 89
imp 45743 45749
imp 45750 89
= 1478 25966
imp 45752 89
all 45753
imp 45754 89
+ 25971 267
= 17 45756
imp 45757 89
all 45758
imp 45759 89
imp 45760 89
imp 45755 45761
imp 45762 89
imp 45763 89
imp 45751 45764
imp 45765 89
imp 45766 89
imp 28305 45767
imp 45768 89
imp 45769 89
imp 253 45770
imp 45771 89
imp 45772 89
imp 237 45773
imp 45774 89
imp 45775 89
all 45776
imp 45777 89
imp 45778 89
all 45779
imp 45780 89
imp 45781 89
all 45782
imp 45783 89
imp 45784 89
all 45785
imp 45786 89
= 2341 28371
imp 45788 89
all 45789
imp 45790 89
+ 28376 293
= 132 45792
imp 45793 89
all 45794
imp 45795 89
imp 45796 89
imp 45791 45797
imp 45798 89
imp 45799 28400
imp 45800 89
imp 45801 89
imp 28368 45802
imp 45803 89
imp 45804 89
imp 253 45805
imp 45806 89
imp 45807 89
imp 237 45808
imp 45809 89
imp 45810 89
all 45811
imp 45812 89
imp 45813 89
all 45814
imp 45815 89
imp 45816 89
all 45817
imp 45818 89
imp 45819 89
all 45820
imp 45821 89
= 260 30267
imp 45823 30271
imp 45824 89
imp 45825 89
imp 30463 45826
imp 45827 89
imp 45828 89
all 45829
imp 45830 89
imp 45831 89
all 45832
imp 45833 89
imp 45822 45834
imp 9466 44800
imp 45836 89
imp 45837 89
all 45838
imp 45839 89
imp 45840 89
all 45841
imp 45842 89
imp 28498 45843
all 45844
imp 1000 2724
all 45846
all 45847
all 45848
imp 45849 1179
imp 45850 89
imp 45851 89
imp 253 45852
imp 45853 89
imp 45854 89
imp 237 45855
imp 45856 89
imp 45857 89
all 45858
imp 45859 89
imp 45860 89
all 45861
imp 45862 89
imp 45863 89
all 45864
imp 45865 89
imp 45866 89
all 45867
imp 45868 89
imp 30519 37182
imp 45870 89
imp 45871 89
all 45872
imp 45873 89
imp 45874 89
all 45875
imp 45876 89
imp 45869 45877
all 45878
all 45879
+ 3165 897
s 45881
+ 45882 1
= 45883 302
imp 45884 89
all 45885
imp 45886 89
+ 307 45881
= 267 45888
imp 45889 89
all 45890
imp 45891 89
imp 45892 89
imp 45887 45893
imp 45894 89
imp 45895 3198
imp 45896 89
imp 292 45897
imp 276 45898
imp 1000 45899
all 45900
all 45901
all 45902
imp 45903 1179
imp 45904 89
imp 45905 89
imp 253 45906
imp 45907 89
imp 45908 89
imp 237 45909
imp 45910 89
imp 45911 89
all 45912
imp 45913 89
imp 45914 89
all 45915
imp 45916 89
imp 45917 89
all 45918
imp 45919 89
imp 45920 89
all 45921
imp 45922 89
+ 1223 1304
= 117 45924
imp 45925 37242
imp 45926 89
imp 45927 89
imp 30588 45928
imp 45929 89
imp 45930 89
all 45931
imp 45932 89
imp 45933 89
all 45934
imp 45935 89
imp 45923 45936
all 45937
all 45938
all 45939
spec 1326 295 4030
spec 45940 267 45941
spec 45880 260 45942
spec 45845 117 45943
spec 45835 17 45944
mp 45787 45945 4030
= 260 132
imp 45723 89
imp 45947 45948
imp 45949 89
= 267 283
imp 45947 89
imp 45951 45952
imp 45953 89
+ 32414 33816
= 45955 1
subst 15859 283 30208 4030 18358
+ 14326 33816
= 45958 1330
spec 17992 117 4030
spec 17967 17 45960
spec 17937 5 45961
spec 17909 1 45962
mp 17854 45963 4030
mp 2506 45964 4030
mp 1518 45965 18125
intro 45966
dne 45967
subst 2890 117 5 45968 9103
+ 1328 7545
= 45970 1330
mp 1516 4030 4030
intro 45972
intro 45973
mp 1518 45965 45974
intro 45975
dne 45976
subst 1099 17 1 45977 26588
refl 30208
law 45979
subst 45971 1 17 45978 45980
subst 45959 5 117 45969 45981
subst 45956 30208 283 45957 45982
subst 10438 28501 283 45983 4030
mp 45951 4030 45984
+ 132 28562
= 45986 1
subst 3386 132 29947 4030 23411
+ 1 28562
= 45989 1346
+ 17 14326
= 45991 1346
refl 29947
law 45993
subst 45992 1 17 45978 45994
subst 45990 5 117 45969 45995
subst 45987 29947 132 45988 45996
subst 23721 28504 132 45997 4030
mp 45947 45985 45998
intro 45999
intro 46000
mp 45728 4030 4030
intro 46002
intro 46003
mp 45730 4030 46004
intro 46005
dne 46006
mp 45728 46001 46007
intro 46008
mp 45727 4030 4030
intro 46010
intro 46011
mp 45730 4030 46012
intro 46013
dne 46014
mp 45727 46009 46015
intro 46016
mp 45731 4030 4030
intro 46018
intro 46019
mp 45733 4030 46020
intro 46021
dne 46022
mp 45731 46017 46023
intro 46024
mp 2506 4030 4030
intro 46026
intro 46027
mp 45733 4030 46028
intro 46029
dne 46030
mp 2506 46025 46031
intro 46032
mp 45734 46033 4030
mp 45954 4030 46034
intro 46035
gen 46036
mp 45736 4030 46037
intro 46038
dne 46039
mp 45950 4030 46040
intro 46041
gen 46042
mp 45739 45946 46043
intro 46044
dne 46045
intro 46046
mp 45675 4030 4030
intro 46048
intro 46049
mp 45677 4030 46050
intro 46051
dne 46052
mp 45675 46047 46053
intro 46054
mp 45674 4030 4030
intro 46056
intro 46057
mp 45677 4030 46058
intro 46059
dne 46060
mp 45674 46055 46061
intro 46062
mp 45678 4030 4030
intro 46064
intro 46065
mp 45680 4030 46066
intro 46067
dne 46068
mp 45678 46063 46069
intro 46070
mp 45680 4030 30665
intro 46072
dne 46073
mp 29282 46071 46074
intro 46075
mp 45681 46076 4030
mp 45726 4030 46077
intro 46078
gen 46079
mp 45683 4030 46080
intro 46081
dne 46082
mp 42459 4030 46083
intro 46084
gen 46085
mp 45686 45722 46086
intro 46087
dne 46088
intro 46089
intro 46090
gen 46091
gen 46092
gen 46093
gen 46094
intro 46095
gen 46096
mp 45502 45673 46097
gen 46098
gen 46099
mp 1528 45474 46100
intro 46101
= 25182 1443
imp 46103 89
all 46104
imp 46105 89
= 174 25181
imp 46107 89
all 46108
imp 46109 89
= 255 25191
imp 46111 89
all 46112
imp 46113 89
imp 25200 1665
imp 46114 46115
+ 13217 391
spec 23435 25203 23436
spec 46116 46117 46118
+ 1997 1
= 46120 25181
imp 46121 89
all 46122
imp 46123 89
= 174 1997
imp 46125 89
all 46126
imp 46127 89
= 255 14445
imp 46129 89
all 46130
imp 46131 89
+ 14445 1
= 46133 5
imp 46134 89
all 46135
imp 46136 89
imp 46137 1665
imp 46132 46138
spec 23435 13199 23436
spec 46139 25203 46140
= 6 13199
= 173 1
imp 46143 1665
spec 115 6 4030
spec 46144 13199 46145
= 1 1997
subst 46147 13199 4401 14425 36273
= 1997 1
s 43690
s 18926
= 46151 198
refl 46150
law 46153
subst 46152 43690 5 43693 46154
addS 5 0
law 46156
subst 46149 46150 6 46155 46157
subst 46147 13199 6 46158 36273
subst 46143 13199 4401 14425 46159
subst 46143 4401 13199 46148 46160
mp 46142 46146 46161
mp 46128 46141 46162
= 25182 25181
imp 46164 89
all 46165
imp 46166 89
= 46133 25191
imp 46168 89
all 46169
imp 46170 89
imp 25200 46137
imp 46171 46172
+ 132 51
+ 46174 1
= 46175 17
imp 46176 89
all 46177
imp 46178 89
= 46175 5
imp 46180 89
all 46181
imp 46182 89
imp 113 46183
imp 46179 46184
all 46185
spec 130 13199 4030
spec 46186 25203 46187
spec 46173 25203 46188
= 46133 140
imp 46190 89
all 46191
imp 46192 89
imp 382 46193
imp 43462 46194
= 139 4267
imp 46196 89
all 46197
imp 46198 89
imp 113 46199
imp 28775 46200
all 46201
= 43474 140
imp 46203 89
all 46204
imp 46205 89
imp 113 46206
imp 29233 46207
all 46208
all 46209
spec 149 5 4030
spec 46210 5 46211
spec 46202 51 46212
spec 46195 5 46213
mp 26290 46214 26321
imp 4844 29716
all 46216
all 46217
all 46218
imp 46219 22328
imp 46220 89
imp 46221 89
imp 253 46222
imp 46223 89
imp 46224 89
imp 237 46225
imp 46226 89
imp 46227 89
all 46228
imp 46229 89
imp 46230 89
all 46231
imp 46232 89
imp 46233 89
all 46234
imp 46235 89
imp 46236 89
all 46237
imp 46238 89
imp 46239 641
imp 1302 378
all 46241
imp 893 1571
all 46243
all 46244
all 46245
imp 46246 975
imp 46247 89
imp 46248 89
imp 253 46249
imp 46250 89
imp 46251 89
imp 237 46252
imp 46253 89
imp 46254 89
all 46255
imp 46256 89
imp 46257 89
all 46258
imp 46259 89
imp 46260 89
all 46261
imp 46262 89
imp 46263 89
all 46264
imp 46265 89
imp 46266 378
all 46267
all 46268
= 222 260
imp 46270 89
all 46271
imp 46272 89
imp 893 29876
all 46274
all 46275
all 46276
imp 46277 975
imp 46278 89
imp 46279 89
imp 253 46280
imp 46281 89
imp 46282 89
imp 237 46283
imp 46284 89
imp 46285 89
all 46286
imp 46287 89
imp 46288 89
all 46289
imp 46290 89
imp 46291 89
all 46292
imp 46293 89
imp 46294 89
all 46295
imp 46296 89
imp 46297 378
all 46298
all 46299
all 46300
imp 46273 46301
spec 1435 132 4030
spec 46302 117 46303
mp 1440 46304 4030
spec 46269 17 46305
spec 46242 5 46306
spec 46240 1 46307
mp 995 46308 4030
mp 378 46215 46309
mp 46124 46189 46310
= 25203 25203
spec 25624 25203 25625
refl 25203
law 46314
mp 46312 46313 46315
mp 46167 46311 46316
mp 46124 46163 46317
mp 46110 46119 46318
+ 1441 1
= 46320 1443
imp 46321 89
all 46322
imp 46323 89
= 25182 1441
imp 46325 89
all 46326
imp 46327 89
= 25196 3103
imp 46329 89
all 46330
imp 46331 89
= 35036 5
imp 46333 89
all 46334
imp 46335 89
imp 46336 25200
imp 46332 46337
+ 36231 1
= 46339 17
imp 46340 89
all 46341
imp 46342 89
= 46339 5
imp 46344 89
all 46345
imp 46346 89
imp 113 46347
imp 46343 46348
all 46349
spec 130 25203 4030
spec 46350 13217 46351
spec 46338 46117 46352
* 17 221
+ 46354 1
= 46355 1441
imp 46356 89
all 46357
imp 46358 89
= 25182 46354
imp 46360 89
all 46361
imp 46362 89
* 117 221
= 25196 46364
imp 46365 89
all 46366
imp 46367 89
+ 46364 1
= 46369 5
imp 46370 89
all 46371
imp 46372 89
imp 46373 25200
imp 46368 46374
* 5 221
spec 46350 46376 46351
spec 46375 13217 46377
= 25203 46376
spec 25624 46376 25625
= 1 46354
= 46354 1
* 5 4376
* 17 4376
= 46384 1
+ 32299 32299
+ 41031 41031
= 46387 1
+ 5 32299
+ 17 41031
= 46390 25
spec 53 5 4030
refl 46389
law 46393
subst 46391 32299 5 46392 46394
+ 1 41031
= 46387 46396
refl 46386
law 46398
subst 46397 32299 5 46392 46399
subst 46388 46389 25203 46395 46400
* 17 238
+ 41031 70
= 46402 46403
spec 40205 51 40206
spec 46404 51 46405
subst 46385 46386 25203 46401 46406
= 46354 70
refl 46376
law 46409
subst 46408 221 4376 4427 46410
subst 46382 46383 25203 46407 46411
subst 46381 46376 25203 46412 46410
mp 46379 46380 46413
mp 46363 46378 46414
= 46320 1441
imp 46416 89
all 46417
imp 46418 89
= 46369 3103
imp 46420 89
all 46421
imp 46422 89
imp 46336 46373
imp 46423 46424
* 132 221
+ 46426 1
= 46427 17
imp 46428 89
all 46429
imp 46430 89
= 46427 5
imp 46432 89
all 46433
imp 46434 89
imp 113 46435
imp 46431 46436
all 46437
spec 130 46376 4030
spec 46438 13217 46439
spec 46425 13217 46440
= 46369 153
imp 46442 89
all 46443
imp 46444 89
imp 9037 46445
imp 43462 46446
= 152 1442
imp 46448 89
all 46449
imp 46450 89
imp 113 46451
imp 28775 46452
all 46453
= 42082 153
imp 46455 89
all 46456
imp 46457 89
imp 113 46458
imp 29233 46459
all 46460
all 46461
spec 162 5 4030
spec 46462 5 46463
spec 46454 221 46464
spec 46447 132 46465
mp 26290 46466 26321
mp 1440 46467 4030
mp 46359 46441 46468
= 13217 13217
= 1441 1
imp 46471 46336
spec 115 13217 4030
spec 46472 13217 46473
refl 13217
law 46475
mp 46470 46474 46476
mp 46419 46469 46477
mp 46359 46415 46478
mp 46328 46353 46479
+ 1441 0
+ 46481 1
= 46482 1443
imp 46483 89
all 46484
imp 46485 89
= 46320 46481
imp 46487 89
all 46488
imp 46489 89
= 35036 28873
imp 46491 89
all 46492
imp 46493 89
+ 28873 1
= 46495 5
imp 46496 89
all 46497
imp 46498 89
imp 46499 46336
imp 46494 46500
= 28864 17
imp 46502 89
all 46503
imp 46504 89
= 28864 5
imp 46506 89
all 46507
imp 46508 89
imp 113 46509
imp 46505 46510
all 46511
+ 13217 0
spec 130 13217 4030
spec 46512 46513 46514
spec 46501 46117 46515
= 13217 46513
spec 46472 46513 46473
= 1 46481
add0 13217
law 46520
refl 46513
law 46522
subst 46519 46513 13217 46521 46523
mp 46517 46518 46524
mp 46490 46516 46525
+ 1443 1
= 46527 1443
imp 46528 89
all 46529
imp 46530 89
= 46495 3105
imp 46532 89
all 46533
imp 46534 89
+ 3105 1
= 46536 5
imp 46537 89
all 46538
imp 46539 89
imp 46540 46499
imp 46535 46541
+ 28875 1
= 46543 17
imp 46544 89
all 46545
imp 46546 89
= 46543 5
imp 46548 89
all 46549
imp 46550 89
imp 113 46551
imp 46547 46552
all 46553
spec 130 46513 4030
spec 46554 46117 46555
spec 46542 46117 46556
= 2 1442
imp 46558 89
all 46559
imp 46560 89
= 35036 3103
imp 46562 89
all 46563
imp 46564 89
+ 3103 5
= 46495 46566
imp 46567 89
all 46568
imp 46569 89
imp 102 46570
imp 46565 46571
+ 28230 17
+ 46573 1
+ 28230 5
= 46574 46575
imp 46576 89
all 46577
imp 46578 89
imp 113 46579
imp 28930 46580
all 46581
= 28931 117
imp 46583 89
all 46584
imp 46585 89
+ 28326 17
+ 46587 1
= 46588 140
imp 46589 89
all 46590
imp 46591 89
imp 113 46592
imp 46586 46593
all 46594
all 46595
spec 149 13217 4030
spec 46596 13217 46597
spec 46582 0 46598
spec 46572 391 46599
spec 97 13217 4030
mp 46419 46600 46601
spec 102 391 4030
mp 46561 46602 46603
mp 46486 46557 46604
= 46117 46117
= 1443 1
imp 46607 46540
spec 115 46117 4030
spec 46608 46117 46609
refl 46117
law 46611
mp 46606 46610 46612
mp 46531 46605 46613
mp 46486 46526 46614
mp 46324 46480 46615
mp 46106 46319 46616
mp 1447 4030 46617
= 4503 1449
imp 46619 89
all 46620
imp 46621 89
= 7 4401
imp 46623 89
all 46624
imp 46625 89
= 174 14401
imp 46627 89
all 46628
imp 46629 89
+ 14401 1
= 46631 5
imp 46632 89
all 46633
imp 46634 89
imp 46635 191
imp 46630 46636
+ 5 33345
spec 43330 238 43331
spec 46637 46638 46639
= 198 238
= 6 1
imp 46642 191
spec 115 198 4030
spec 46643 238 46644
spec 15 1 4030
spec 14 51 46646
= 1 13199
= 13199 1
s 32310
= 46150 198
refl 46650
law 46652
subst 46651 32310 1 32312 46653
addS 1 0
law 46655
subst 46649 46650 198 46654 46656
refl 2018
law 46658
subst 46648 2018 198 46657 46659
subst 46642 2018 238 46647 46660
mp 46641 46645 46661
mp 46626 46640 46662
+ 1449 1
= 46664 1449
imp 46665 89
all 46666
imp 46667 89
= 46631 3108
imp 46669 89
all 46670
imp 46671 89
+ 3108 1
= 46673 5
imp 46674 89
all 46675
imp 46676 89
imp 46677 46635
imp 46672 46678
+ 41028 1
= 46680 17
imp 46681 89
all 46682
imp 46683 89
= 46680 5
imp 46685 89
all 46686
imp 46687 89
imp 113 46688
imp 46684 46689
all 46690
spec 130 238 4030
spec 46691 46638 46692
spec 46679 46638 46693
= 8 1448
imp 46695 89
all 46696
imp 46697 89
= 46631 140
imp 46699 89
all 46700
imp 46701 89
imp 113 46702
imp 641 46703
= 46631 4267
imp 46705 89
all 46706
imp 46707 89
imp 113 46708
imp 511 46709
all 46710
all 46704
all 46712
spec 149 51 4030
spec 46713 5 46714
spec 46711 1 46715
spec 46704 33345 46716
mp 378 46717 46309
+ 32299 1
= 46719 1448
imp 46720 89
all 46721
imp 46722 89
= 8 32299
imp 46724 89
all 46725
imp 46726 89
= 25 41031
imp 46728 89
all 46729
imp 46730 89
+ 41031 1
= 46732 5
imp 46733 89
all 46734
imp 46735 89
imp 46736 113
imp 46731 46737
spec 129 52 45190
spec 46738 33345 46739
= 1 52
spec 115 1 4030
spec 114 52 46742
= 1 32299
refl 52
law 46745
subst 46744 52 1 32304 46746
mp 46741 46743 46747
mp 46727 46740 46748
+ 1448 1
= 46750 1448
imp 46751 89
all 46752
imp 46753 89
= 46732 3107
imp 46755 89
all 46756
imp 46757 89
= 14299 5
imp 46759 89
all 46760
imp 46761 89
imp 46762 46736
imp 46758 46763
+ 41033 1
= 46765 17
imp 46766 89
all 46767
imp 46768 89
= 46765 5
imp 46770 89
all 46771
imp 46772 89
imp 113 46773
imp 46769 46774
all 46775
spec 130 52 4030
spec 46776 33345 46777
spec 46764 33345 46778
= 46732 69
imp 46780 89
all 46781
imp 46782 89
imp 382 46783
imp 26290 46784
= 1875 153
imp 46786 89
all 46787
imp 46788 89
imp 113 46789
imp 43462 46790
all 46791
spec 162 1 4030
spec 161 1 46793
spec 46792 51 46794
spec 46785 132 46795
mp 97 46796 32249
imp 9037 382
imp 7430 46798
spec 9080 221 9081
spec 46799 132 46800
mp 7430 46801 7459
mp 1440 46802 4030
mp 3491 46797 46803
mp 46723 46779 46804
= 33345 33345
= 1448 1
imp 46807 46762
spec 115 33345 4030
spec 46808 33345 46809
refl 33345
law 46811
mp 46806 46810 46812
mp 46754 46805 46813
mp 46723 46749 46814
mp 46698 46718 46815
mp 46622 46694 46816
= 46638 46638
= 1449 1
imp 46819 46677
spec 115 46638 4030
spec 46820 46638 46821
refl 46638
law 46823
mp 46818 46822 46824
mp 46668 46817 46825
mp 46622 46663 46826
mp 1453 46618 46827
intro 46828
intro 46829
intro 46830
gen 46831
gen 46832
gen 46833
gen 46834
gen 46835
mp 1463 46102 46836
intro 46837
imp 1199 378
all 46839
all 46840
imp 1432 46841
all 46842
imp 1417 378
all 46844
all 46845
ind 1432
spec 373 0 4030
subst 382 51 5 39640 46848
intro 46849
gen 46850
gen 46851
mp 46846 46847 46852
+ 13490 1
= 46854 30029
imp 46855 89
all 46856
imp 46857 89
= 238 13490
imp 46859 89
all 46860
imp 46861 89
= 238 13591
imp 46863 89
all 46864
imp 46865 89
= 43037 5
imp 46867 89
all 46868
imp 46869 89
imp 46870 382
imp 46866 46871
spec 9080 1303 9081
spec 46872 1305 46873
= 238 153
imp 46875 89
all 46876
imp 46877 89
imp 382 46878
imp 641 46879
spec 389 5 4030
spec 46880 260 46881
imp 30022 641
imp 29282 378
all 46884
spec 46885 5 4030
spec 46883 1 46886
mp 1302 46887 4030
mp 378 46882 46888
= 238 51
imp 46890 89
all 46891
imp 46892 89
imp 382 382
imp 46893 46894
spec 9080 51 9081
spec 46895 260 46896
mp 46893 46897 46848
spec 46799 260 46800
mp 7430 46899 7459
mp 3132 46900 4030
mp 2895 46898 46901
mp 2895 46889 46902
mp 46862 46874 46903
+ 13490 0
+ 46905 1
= 46906 30029
imp 46907 89
all 46908
imp 46909 89
= 46854 46905
imp 46911 89
all 46912
imp 46913 89
+ 13591 0
= 43037 46915
imp 46916 89
all 46917
imp 46918 89
+ 46915 1
= 46920 5
imp 46921 89
all 46922
imp 46923 89
imp 46924 46870
imp 46919 46925
= 43041 17
imp 46927 89
all 46928
imp 46929 89
= 43041 5
imp 46931 89
all 46932
imp 46933 89
imp 113 46934
imp 46930 46935
all 46936
+ 1303 0
spec 130 1303 4030
spec 46937 46938 46939
spec 46926 1305 46940
= 1303 46938
= 13490 1
imp 46943 46870
spec 115 1303 4030
spec 46944 46938 46945
= 1 46905
add0 1303
law 46948
refl 46938
law 46950
subst 46947 46938 1303 46949 46951
mp 46942 46946 46952
mp 46914 46941 46953
+ 30029 1
= 46955 30029
imp 46956 89
all 46957
imp 46958 89
+ 13591 13937
= 46920 46960
imp 46961 89
all 46962
imp 46963 89
+ 46960 1
= 46965 5
imp 46966 89
all 46967
imp 46968 89
imp 46969 46924
imp 46964 46970
+ 34256 0
+ 46972 1
= 46973 17
imp 46974 89
all 46975
imp 46976 89
= 46973 5
imp 46978 89
all 46979
imp 46980 89
imp 113 46981
imp 46977 46982
all 46983
spec 130 46938 4030
spec 46984 1305 46985
spec 46971 1305 46986
= 2 3517
imp 46988 89
all 46989
imp 46990 89
= 46854 13490
imp 46992 89
all 46993
imp 46994 89
= 43037 13591
imp 46996 89
all 46997
imp 46998 89
+ 13591 5
= 46920 47000
imp 47001 89
all 47002
imp 47003 89
imp 102 47004
imp 46999 47005
= 43041 34256
imp 47007 89
all 47008
imp 47009 89
+ 34256 17
+ 47011 1
= 47012 43058
imp 47013 89
all 47014
imp 47015 89
imp 113 47016
imp 47010 47017
all 47018
+ 34267 1
= 47020 117
imp 47021 89
all 47022
imp 47023 89
+ 34267 17
+ 47025 1
= 47026 140
imp 47027 89
all 47028
imp 47029 89
imp 113 47030
imp 47024 47031
all 47032
all 47033
spec 149 1303 4030
spec 47034 1303 47035
spec 47019 0 47036
spec 47006 1304 47037
spec 97 1303 4030
mp 46995 47038 47039
spec 102 1304 4030
mp 46991 47040 47041
mp 46910 46987 47042
= 1305 1305
= 30029 1
imp 47045 46969
spec 115 1305 4030
spec 47046 1305 47047
refl 1305
law 47049
mp 47044 47048 47050
mp 46959 47043 47051
mp 46910 46954 47052
mp 46858 46904 47053
subst 382 1305 117 39687 47054
intro 47055
mp 1309 47056 30124
intro 47057
mp 1306 47058 30132
intro 47059
mp 1312 47060 30140
intro 47061
mp 1302 47062 30148
intro 47063
mp 1315 47064 4030
mp 511 4030 47065
intro 47066
gen 47067
mp 1317 4030 47068
intro 47069
dne 47070
mp 641 4030 47071
intro 47072
gen 47073
mp 1320 29970 47074
intro 47075
dne 47076
intro 47077
gen 47078
gen 47079
intro 47080
gen 47081
mp 46843 46853 47082
intro 47083
gen 47084
gen 47085
mp 1436 46838 47086
intro 47087
imp 1118 89
imp 39553 47089
imp 47090 89
imp 29398 89
imp 29490 26500
imp 47093 89
= 283 51
imp 47095 3137
imp 47096 89
s 36236
= 1478 47098
imp 47099 89
all 47100
imp 47101 89
* 1 47098
+ 47103 267
= 283 47104
imp 47105 89
all 47106
imp 47107 89
imp 47108 89
imp 47102 47109
imp 47110 89
= 7 47098
imp 47112 89
all 47113
imp 47114 89
+ 47103 5
= 283 47116
imp 47117 89
all 47118
imp 47119 89
imp 47120 89
imp 47115 47121
imp 47122 89
imp 47123 17740
imp 47111 47124
s 14406
= 174 47126
imp 47127 89
all 47128
imp 47129 89
* 1 47126
+ 47131 17
= 260 47132
imp 47133 89
all 47134
imp 47135 89
imp 47136 89
imp 47130 47137
imp 47138 89
= 7 47126
imp 47140 89
all 47141
imp 47142 89
+ 47131 5
= 260 47144
imp 47145 89
all 47146
imp 47147 89
imp 47148 89
imp 47143 47149
imp 47150 89
imp 47151 109
imp 47139 47152
all 47153
= 7 262
imp 47155 89
all 47156
imp 47157 89
+ 268 5
= 267 47159
imp 47160 89
all 47161
imp 47162 89
imp 47163 89
imp 47158 47164
imp 47165 89
imp 47166 109
imp 276 47167
all 47168
all 47169
= 295 610
imp 47171 89
all 47172
imp 47173 89
imp 47174 89
imp 609 47175
imp 47176 89
= 295 285
imp 47178 89
all 47179
imp 47180 89
imp 47181 89
imp 282 47182
imp 47183 89
imp 47184 109
imp 47177 47185
all 47186
all 47187
all 47188
spec 764 117 4030
spec 47189 17 47190
spec 47170 0 47191
spec 47154 283 47192
spec 47125 51 47193
mp 1381 47194 4030
mp 237 47195 4030
mp 47095 4030 47196
s 7438
= 939 47198
imp 47199 89
all 47200
imp 47201 89
* 1 47198
+ 47203 260
= 117 47204
imp 47205 89
all 47206
imp 47207 89
imp 47208 89
imp 47202 47209
imp 47210 89
= 7 47198
imp 47212 89
all 47213
imp 47214 89
+ 47203 5
= 117 47216
imp 47217 89
all 47218
imp 47219 89
imp 47220 89
imp 47215 47221
imp 47222 89
imp 47223 42484
imp 47211 47224
= 174 224
imp 47226 89
all 47227
imp 47228 89
+ 229 17
= 132 47230
imp 47231 89
all 47232
imp 47233 89
imp 47234 89
imp 47229 47235
imp 47236 89
= 7 224
imp 47238 89
all 47239
imp 47240 89
+ 229 5
= 132 47242
imp 47243 89
all 47244
imp 47245 89
imp 47246 89
imp 47241 47247
imp 47248 89
imp 47249 109
imp 47237 47250
all 47251
= 260 610
imp 47253 89
all 47254
imp 47255 89
imp 47256 89
imp 609 47257
imp 47258 89
= 260 285
imp 47260 89
all 47261
imp 47262 89
imp 47263 89
imp 282 47264
imp 47265 89
imp 47266 109
imp 47259 47267
all 47268
all 47269
all 47270
spec 764 5 4030
spec 47271 1 47272
spec 762 0 47273
spec 47252 132 47274
spec 47225 0 47275
mp 1393 47276 4030
mp 253 47277 4030
mp 3136 47197 47278
intro 47279
intro 47280
mp 1393 4030 4030
intro 47282
intro 47283
mp 1395 4030 47284
intro 47285
dne 47286
mp 1393 47281 47287
intro 47288
mp 1381 4030 4030
intro 47290
intro 47291
mp 1395 4030 47292
intro 47293
dne 47294
mp 1381 47289 47295
intro 47296
mp 1396 4030 4030
intro 47298
intro 47299
mp 1398 4030 47300
intro 47301
dne 47302
mp 1396 47297 47303
intro 47304
mp 1369 4030 4030
intro 47306
intro 47307
mp 1398 4030 47308
intro 47309
dne 47310
mp 1369 47305 47311
intro 47312
mp 1399 4030 4030
intro 47314
intro 47315
mp 1401 4030 47316
intro 47317
dne 47318
mp 1399 47313 47319
intro 47320
mp 253 4030 4030
intro 47322
intro 47323
mp 1401 4030 47324
intro 47325
dne 47326
mp 253 47321 47327
intro 47328
mp 1402 4030 4030
intro 47330
intro 47331
mp 1404 4030 47332
intro 47333
dne 47334
mp 1402 47329 47335
intro 47336
mp 237 4030 4030
intro 47338
intro 47339
mp 1404 4030 47340
intro 47341
dne 47342
mp 237 47337 47343
intro 47344
mp 1405 47345 4030
mp 47097 4030 47346
intro 47347
gen 47348
mp 1407 4030 47349
intro 47350
dne 47351
mp 47094 4030 47352
intro 47353
gen 47354
mp 1410 4030 47355
intro 47356
dne 47357
mp 47092 4030 47358
intro 47359
gen 47360
mp 1413 4030 47361
intro 47362
dne 47363
mp 47091 4030 47364
intro 47365
gen 47366
mp 1416 4030 47367
intro 47368
dne 47369
intro 47370
gen 47371
gen 47372
gen 47373
gen 47374
mp 1425 47088 47375
intro 47376
= 117 29759
imp 47378 89
imp 29758 47379
imp 47380 89
imp 47381 89
imp 1657 47382
imp 47383 89
imp 47384 89
all 47385
imp 47386 89
imp 47387 89
all 47388
imp 47389 89
imp 45686 89
= 283 29841
imp 47392 89
imp 45707 47393
imp 47394 89
imp 47395 89
imp 30194 47396
imp 47397 89
imp 47398 89
all 47399
imp 47400 89
imp 47401 89
all 47402
imp 47403 89
= 267 30208
= 260 29947
imp 47406 89
imp 47405 47407
imp 47408 89
imp 47409 89
imp 2506 47410
imp 47411 89
imp 47412 89
all 47413
imp 47414 89
imp 47415 89
all 47416
imp 47417 89
* 1464 132
s 47419
= 7 47420
imp 47421 89
all 47422
imp 47423 89
* 1 47420
+ 47425 5
= 283 47426
imp 47427 89
all 47428
imp 47429 89
imp 47430 89
imp 47424 47431
imp 47432 89
imp 47433 89
all 47434
= 7 532
imp 47436 89
all 47437
imp 47438 89
* 1 532
+ 47440 5
= 260 47441
imp 47442 89
all 47443
imp 47444 89
imp 47445 89
imp 47439 47446
imp 47447 89
imp 47448 89
all 47449
imp 47450 89
= 267 470
imp 47452 89
all 47453
imp 47454 89
imp 47455 89
imp 459 47456
imp 47457 89
imp 47458 89
all 47459
imp 47460 89
all 47461
spec 487 117 4030
spec 47462 17 47463
spec 47451 260 47464
= 295 30267
= 267 30269
imp 47467 89
imp 47466 47468
imp 47469 89
imp 47470 89
imp 30463 47471
imp 47472 89
imp 47473 89
all 47474
imp 47475 89
imp 47476 89
all 47477
imp 47478 89
= 7 1250
imp 47480 89
all 47481
imp 47482 89
+ 1255 5
= 132 47484
imp 47485 89
all 47486
imp 47487 89
imp 47488 89
imp 47483 47489
imp 47490 89
imp 47491 89
all 47492
imp 878 89
all 47494
imp 47495 89
= 260 470
imp 47497 89
all 47498
imp 47499 89
imp 47500 89
imp 459 47501
imp 47502 89
imp 47503 89
all 47504
imp 47505 89
all 47506
spec 487 17 4030
spec 47507 5 47508
spec 47496 267 47509
= 293 37137
= 295 30332
imp 47512 89
imp 47511 47513
imp 47514 89
imp 47515 89
imp 9466 47516
imp 47517 89
imp 47518 89
all 47519
imp 47520 89
imp 47521 89
all 47522
imp 47523 89
= 295 45970
= 267 45991
imp 47526 89
imp 47525 47527
imp 47528 89
imp 47529 89
imp 9315 47530
imp 47531 89
imp 47532 89
all 47533
imp 47534 89
spec 47522 5 4030
spec 47533 1 4030
= 293 230
imp 47538 89
all 47539
imp 47540 89
imp 47541 89
imp 228 47542
imp 47543 89
= 894 269
imp 47545 89
all 47546
imp 47547 89
imp 47548 89
imp 266 47549
imp 47550 89
= 894 2041
imp 47552 89
all 47553
imp 47554 89
imp 47555 89
imp 2040 47556
imp 47557 89
imp 47558 2065
imp 47559 89
imp 292 47560
imp 47551 47561
imp 2384 47562
all 47563
all 47564
all 47565
= 956 2391
imp 47567 89
all 47568
imp 47569 89
+ 2396 283
= 293 47571
imp 47572 89
all 47573
imp 47574 89
imp 47575 89
imp 47570 47576
imp 47577 89
= 708 2406
imp 47579 89
all 47580
imp 47581 89
+ 2411 132
= 17 47583
imp 47584 89
all 47585
imp 47586 89
imp 47587 89
imp 47582 47588
imp 47589 89
imp 47590 89
imp 47578 47591
imp 47592 89
imp 47593 89
imp 47566 47594
imp 47595 89
imp 47596 89
imp 253 47597
imp 47598 89
imp 47599 89
imp 47544 47600
imp 47601 89
imp 47602 89
all 47603
imp 47604 89
imp 47605 89
all 47606
imp 47607 89
imp 47608 89
all 47609
imp 47610 89
spec 2504 283 4030
s 29608
= 222 47613
imp 47614 89
all 47615
imp 47616 89
* 1 47613
+ 47618 51
= 295 47619
imp 47620 89
all 47621
imp 47622 89
imp 47623 89
imp 47617 47624
imp 47625 89
* 254 889
s 47627
= 174 47628
imp 47629 89
all 47630
imp 47631 89
* 1 47628
+ 47633 17
= 896 47634
imp 47635 89
all 47636
imp 47637 89
imp 47638 89
imp 47632 47639
imp 47640 89
* 300 889
s 47642
= 28244 47643
imp 47644 89
all 47645
imp 47646 89
* 1 47643
+ 47648 28242
= 896 47649
imp 47650 89
all 47651
imp 47652 89
imp 47653 89
imp 47647 47654
imp 47655 89
imp 47656 28273
imp 47657 89
imp 292 47658
imp 47641 47659
imp 2280 47660
all 47661
all 47662
all 47663
* 2325 267
s 47665
= 708 47666
imp 47667 89
all 47668
imp 47669 89
* 1 47666
+ 47671 132
= 295 47672
imp 47673 89
all 47674
imp 47675 89
imp 47676 89
imp 47670 47677
imp 47678 89
= 255 2343
imp 47680 89
all 47681
imp 47682 89
+ 2348 117
= 17 47684
imp 47685 89
all 47686
imp 47687 89
imp 47688 89
imp 47683 47689
imp 47690 89
imp 47691 89
imp 47679 47692
imp 47693 89
imp 47694 89
imp 47664 47695
imp 47696 89
imp 47697 89
imp 253 47698
imp 47699 89
imp 47700 89
imp 47626 47701
imp 47702 89
imp 47703 89
all 47704
imp 47705 89
imp 47706 89
all 47707
imp 47708 89
spec 47609 132 4030
s 14408
= 222 47711
imp 47712 89
all 47713
imp 47714 89
* 1 47711
+ 47716 51
= 267 47717
imp 47718 89
all 47719
imp 47720 89
imp 47721 89
imp 47715 47722
imp 47723 89
= 283 246
imp 47725 89
all 47726
imp 47727 89
imp 47728 89
imp 244 47729
imp 47730 89
* 254 293
s 47732
= 174 47733
imp 47734 89
all 47735
imp 47736 89
* 1 47733
+ 47738 17
= 889 47739
imp 47740 89
all 47741
imp 47742 89
imp 47743 89
imp 47737 47744
imp 47745 89
* 300 293
s 47747
= 1538 47748
imp 47749 89
all 47750
imp 47751 89
* 1 47748
+ 47753 1536
= 889 47754
imp 47755 89
all 47756
imp 47757 89
imp 47758 89
imp 47752 47759
imp 47760 89
= 295 1559
imp 47762 89
all 47763
imp 47764 89
imp 47765 89
imp 1558 47766
imp 47767 89
imp 47768 89
imp 47761 47769
imp 47770 89
imp 47184 47771
imp 47746 47772
imp 1599 47773
all 47774
all 47775
all 47776
* 996 260
s 47778
= 255 47779
imp 47780 89
all 47781
imp 47782 89
* 1 47779
+ 47784 117
= 267 47785
imp 47786 89
all 47787
imp 47788 89
imp 47789 89
imp 47783 47790
imp 47791 89
= 174 1620
imp 47793 89
all 47794
imp 47795 89
+ 1625 17
= 283 47797
imp 47798 89
all 47799
imp 47800 89
imp 47801 89
imp 47796 47802
imp 47803 89
imp 47804 89
imp 47792 47805
imp 47806 89
imp 47807 89
imp 47777 47808
imp 47809 89
imp 47810 89
imp 47731 47811
imp 47812 89
imp 47813 89
imp 47724 47814
imp 47815 89
imp 47816 89
all 47817
imp 47818 89
spec 47707 117 4030
= 222 47126
imp 47821 89
all 47822
imp 47823 89
+ 47131 51
= 260 47825
imp 47826 89
all 47827
imp 47828 89
imp 47829 89
imp 47824 47830
imp 47831 89
= 238 224
imp 47833 89
all 47834
imp 47835 89
+ 229 0
= 132 47837
imp 47838 89
all 47839
imp 47840 89
imp 47841 89
imp 47836 47842
imp 47843 89
* 254 295
s 47845
= 174 47846
imp 47847 89
all 47848
imp 47849 89
* 1 47846
+ 47851 17
= 293 47852
imp 47853 89
all 47854
imp 47855 89
imp 47856 89
imp 47850 47857
imp 47858 89
* 300 295
s 47860
= 1210 47861
imp 47862 89
all 47863
imp 47864 89
* 1 47861
+ 47866 1208
= 293 47867
imp 47868 89
all 47869
imp 47870 89
imp 47871 89
imp 47865 47872
imp 47873 89
= 1226 302
imp 47875 89
all 47876
imp 47877 89
+ 307 1224
= 267 47879
imp 47880 89
all 47881
imp 47882 89
imp 47883 89
imp 47878 47884
imp 47885 89
imp 47886 89
imp 47874 47887
imp 47888 89
imp 47166 47889
imp 47859 47890
imp 1203 47891
all 47892
all 47893
all 47894
* 1248 283
s 47896
= 174 47897
imp 47898 89
all 47899
imp 47900 89
* 1 47897
+ 47902 17
= 260 47903
imp 47904 89
all 47905
imp 47906 89
imp 47907 89
imp 47901 47908
imp 47909 89
imp 47910 47492
imp 47911 89
imp 47912 89
imp 47895 47913
imp 47914 89
imp 47915 89
imp 47844 47916
imp 47917 89
imp 47918 89
imp 47832 47919
imp 47920 89
spec 47817 17 4030
mp 47832 4030 4030
mp 47844 4030 4030
= 708 2452
imp 47925 89
all 47926
imp 47927 89
* 707 293
s 47929
= 255 47930
imp 47931 89
all 47932
imp 47933 89
* 1 47930
+ 47935 117
= 889 47936
imp 47937 89
all 47938
imp 47939 89
imp 47940 89
imp 47934 47941
imp 47942 89
* 707 267
s 47944
= 7 47945
imp 47946 89
all 47947
imp 47948 89
* 1 47945
+ 47950 5
= 295 47951
imp 47952 89
all 47953
imp 47954 89
imp 47955 89
imp 47949 47956
imp 47957 89
* 117 1533
+ 47959 1535
s 47960
+ 47961 1
s 707
* 47963 293
s 47964
= 47962 47965
imp 47966 89
all 47967
imp 47968 89
* 1 47965
+ 47970 47960
= 889 47971
imp 47972 89
all 47973
imp 47974 89
imp 47975 89
imp 47969 47976
imp 47977 89
+ 117 1551
s 47979
+ 47980 1
* 47963 267
s 47982
= 47981 47983
imp 47984 89
all 47985
imp 47986 89
* 1 47983
+ 47988 47979
= 295 47989
imp 47990 89
all 47991
imp 47992 89
imp 47993 89
imp 47987 47994
imp 47995 89
imp 47996 89
imp 47978 47997
imp 47998 89
imp 47958 47999
imp 47943 48000
imp 47928 48001
= 956 2730
imp 48003 89
all 48004
imp 48005 89
* 709 889
s 48007
= 174 48008
imp 48009 89
all 48010
imp 48011 89
* 1 48008
+ 48013 17
= 896 48014
imp 48015 89
all 48016
imp 48017 89
imp 48018 89
imp 48012 48019
imp 48020 89
* 709 295
s 48022
= 7 48023
imp 48024 89
all 48025
imp 48026 89
* 1 48023
+ 48028 5
= 293 48029
imp 48030 89
all 48031
imp 48032 89
imp 48033 89
imp 48027 48034
imp 48035 89
s 709
* 48037 889
s 48038
= 28244 48039
imp 48040 89
all 48041
imp 48042 89
* 1 48039
+ 48044 28242
= 896 48045
imp 48046 89
all 48047
imp 48048 89
imp 48049 89
imp 48043 48050
imp 48051 89
* 48037 295
s 48053
= 28260 48054
imp 48055 89
all 48056
imp 48057 89
* 1 48054
+ 48059 28258
= 293 48060
imp 48061 89
all 48062
imp 48063 89
imp 48064 89
imp 48058 48065
imp 48066 89
imp 48067 89
imp 48052 48068
imp 48069 89
imp 48036 48070
imp 48021 48071
imp 48006 48072
all 48073
* 254 896
s 48075
= 174 48076
imp 48077 89
all 48078
imp 48079 89
* 1 48076
+ 48081 17
= 894 48082
imp 48083 89
all 48084
imp 48085 89
imp 48086 89
imp 48080 48087
imp 48088 89
= 7 47733
imp 48090 89
all 48091
imp 48092 89
+ 47738 5
= 889 48094
imp 48095 89
all 48096
imp 48097 89
imp 48098 89
imp 48093 48099
imp 48100 89
* 300 896
s 48102
= 2036 48103
imp 48104 89
all 48105
imp 48106 89
* 1 48103
+ 48108 2034
= 894 48109
imp 48110 89
all 48111
imp 48112 89
imp 48113 89
imp 48107 48114
imp 48115 89
= 2052 47748
imp 48117 89
all 48118
imp 48119 89
+ 47753 2050
= 889 48121
imp 48122 89
all 48123
imp 48124 89
imp 48125 89
imp 48120 48126
imp 48127 89
imp 48128 89
imp 48116 48129
imp 48130 89
imp 48101 48131
imp 48089 48132
imp 28364 48133
all 48134
all 48135
spec 48136 17 4030
spec 48074 5 48137
spec 48002 1 48138
= 4361 2389
imp 48140 89
all 48141
imp 48142 89
imp 7341 22310
imp 23444 48144
imp 113 18137
imp 22265 48146
all 48147
spec 130 173 4030
spec 48148 896 48149
spec 48145 2325 48150
mp 1203 48151 4030
spec 107 896 4030
mp 48143 48152 48153
mp 3043 48139 48154
mp 47859 48155 4030
mp 47166 48156 4030
intro 48157
intro 48158
intro 48159
gen 48160
gen 48161
gen 48162
mp 47895 4030 48163
mp 47910 4030 4030
mp 47491 48165 4030
intro 48166
mp 47912 48164 48167
intro 48168
mp 47915 47924 48169
intro 48170
mp 47918 47923 48171
intro 48172
mp 47921 47922 48173
intro 48174
mp 47819 47820 48175
intro 48176
mp 47709 47710 48177
intro 48178
mp 47611 47612 48179
intro 48180
mp 2506 4030 48181
* 3048 283
s 48183
= 1332 48184
imp 48185 89
all 48186
imp 48187 89
* 1 48184
+ 48189 1330
= 260 48190
imp 48191 89
all 48192
imp 48193 89
imp 48194 89
imp 48188 48195
imp 48196 89
= 1465 48184
imp 48198 89
all 48199
imp 48200 89
+ 48189 295
= 260 48202
imp 48203 89
all 48204
imp 48205 89
imp 48206 89
imp 48201 48207
imp 48208 89
* 25873 260
s 48210
= 2341 48211
imp 48212 89
all 48213
imp 48214 89
* 1 48211
+ 48216 293
= 267 48217
imp 48218 89
all 48219
imp 48220 89
imp 48221 89
imp 48215 48222
imp 48223 89
= 7 48211
imp 48225 89
all 48226
imp 48227 89
+ 48216 5
= 267 48229
imp 48230 89
all 48231
imp 48232 89
imp 48233 89
imp 48228 48234
imp 48235 89
imp 48236 10438
imp 48224 48237
* 25949 267
s 48239
= 174 48240
imp 48241 89
all 48242
imp 48243 89
* 1 48240
+ 48245 17
= 295 48246
imp 48247 89
all 48248
imp 48249 89
imp 48250 89
imp 48244 48251
imp 48252 89
= 7 48240
imp 48254 89
all 48255
imp 48256 89
+ 48245 5
= 295 48258
imp 48259 89
all 48260
imp 48261 89
imp 48262 89
imp 48257 48263
imp 48264 89
imp 48265 109
imp 48253 48266
all 48267
= 7 47846
imp 48269 89
all 48270
imp 48271 89
+ 47851 5
= 293 48273
imp 48274 89
all 48275
imp 48276 89
imp 48277 89
imp 48272 48278
imp 48279 89
imp 48280 109
imp 47859 48281
all 48282
all 48283
= 889 610
imp 48285 89
all 48286
imp 48287 89
imp 48288 89
imp 609 48289
imp 48290 89
= 889 285
imp 48292 89
all 48293
imp 48294 89
imp 48295 89
imp 282 48296
imp 48297 89
imp 48298 109
imp 48291 48299
all 48300
all 48301
all 48302
spec 764 283 4030
spec 48303 132 48304
spec 48284 1464 48305
spec 48268 267 48306
spec 48238 30208 48307
mp 48209 48308 4030
= 1348 3050
imp 48310 89
all 48311
imp 48312 89
+ 3055 1346
= 132 48314
imp 48315 89
all 48316
imp 48317 89
imp 48318 89
imp 48313 48319
imp 48320 89
imp 48321 89
imp 48197 48322
= 2341 1248
imp 48324 89
all 48325
imp 48326 89
= 2324 996
imp 48328 89
all 48329
imp 48330 89
* 996 132
s 48332
= 7 48333
imp 48334 89
all 48335
imp 48336 89
* 1 48333
+ 48338 5
= 283 48339
imp 48340 89
all 48341
imp 48342 89
imp 48343 89
imp 48337 48344
imp 48345 89
+ 28644 897
s 48347
+ 48348 1
= 48349 48211
imp 48350 89
all 48351
imp 48352 89
+ 48216 48347
= 267 48354
imp 48355 89
all 48356
imp 48357 89
imp 48358 89
imp 48353 48359
imp 48360 89
+ 117 913
s 48362
+ 48363 1
* 25873 132
s 48365
= 48364 48366
imp 48367 89
all 48368
imp 48369 89
* 1 48366
+ 48371 48362
= 283 48372
imp 48373 89
all 48374
imp 48375 89
imp 48376 89
imp 48370 48377
imp 48378 89
imp 48379 89
imp 48361 48380
imp 48381 89
imp 48346 48382
imp 47792 48383
imp 48331 48384
= 2729 2325
imp 48386 89
all 48387
imp 48388 89
= 174 47666
imp 48390 89
all 48391
imp 48392 89
+ 47671 17
= 295 48394
imp 48395 89
all 48396
imp 48397 89
imp 48398 89
imp 48393 48399
imp 48400 89
* 2325 283
s 48402
= 7 48403
imp 48404 89
all 48405
imp 48406 89
* 1 48403
+ 48408 5
= 260 48409
imp 48410 89
all 48411
imp 48412 89
imp 48413 89
imp 48407 48414
imp 48415 89
= 29683 48240
imp 48417 89
all 48418
imp 48419 89
+ 48245 29681
= 295 48421
imp 48422 89
all 48423
imp 48424 89
imp 48425 89
imp 48420 48426
imp 48427 89
* 25949 283
s 48429
= 29699 48430
imp 48431 89
all 48432
imp 48433 89
* 1 48430
+ 48435 29697
= 260 48436
imp 48437 89
all 48438
imp 48439 89
imp 48440 89
imp 48434 48441
imp 48442 89
imp 48443 89
imp 48428 48444
imp 48445 89
imp 48416 48446
imp 48401 48447
imp 48389 48448
all 48449
imp 3043 47891
all 48451
all 48452
spec 48453 295 4030
spec 48450 5 48454
spec 48385 1 48455
spec 97 1464 4030
mp 48327 48456 48457
mp 47910 48458 4030
mp 47491 48459 4030
mp 48197 4030 4030
intro 48461
intro 48462
mp 48323 48460 48463
intro 48464
dne 48465
mp 48197 48309 48466
mp 47405 4030 48467
= 1478 3050
imp 48469 89
all 48470
imp 48471 89
+ 3055 267
= 132 48473
imp 48474 89
all 48475
imp 48476 89
imp 48477 89
imp 48472 48478
imp 48479 89
= 1465 48366
imp 48481 89
all 48482
imp 48483 89
+ 48371 295
= 283 48485
imp 48486 89
all 48487
imp 48488 89
imp 48489 89
imp 48484 48490
imp 48491 89
= 7 48366
imp 48493 89
all 48494
imp 48495 89
+ 48371 5
= 283 48497
imp 48498 89
all 48499
imp 48500 89
imp 48501 89
imp 48496 48502
imp 48503 89
imp 48504 23721
imp 48492 48505
= 174 48430
imp 48507 89
all 48508
imp 48509 89
+ 48435 17
= 260 48511
imp 48512 89
all 48513
imp 48514 89
imp 48515 89
imp 48510 48516
imp 48517 89
= 7 48430
imp 48519 89
all 48520
imp 48521 89
+ 48435 5
= 260 48523
imp 48524 89
all 48525
imp 48526 89
imp 48527 89
imp 48522 48528
imp 48529 89
imp 48530 109
imp 48518 48531
all 48532
spec 47170 1464 47191
spec 48533 260 48534
spec 48506 29947 48535
mp 48480 48536 4030
mp 48321 4030 4030
intro 48538
intro 48539
mp 48323 48460 48540
intro 48541
dne 48542
mp 48321 48537 48543
mp 47406 48468 48544
intro 48545
mp 47409 48182 48546
intro 48547
mp 47412 47537 48548
intro 48549
mp 47535 47536 48550
intro 48551
mp 47524 4030 48552
intro 48553
gen 48554
mp 47493 47510 48555
intro 48556
dne 48557
mp 47479 4030 48558
intro 48559
gen 48560
mp 47435 47465 48561
intro 48562
dne 48563
intro 48564
mp 1175 4030 4030
intro 48566
intro 48567
mp 1177 4030 48568
intro 48569
dne 48570
mp 1175 48565 48571
intro 48572
mp 1163 4030 4030
intro 48574
intro 48575
mp 1177 4030 48576
intro 48577
dne 48578
mp 1163 48573 48579
intro 48580
mp 1178 4030 4030
intro 48582
intro 48583
mp 1180 4030 48584
intro 48585
dne 48586
mp 1178 48581 48587
intro 48588
mp 1004 4030 4030
intro 48590
intro 48591
mp 1180 4030 48592
intro 48593
dne 48594
mp 1004 48589 48595
intro 48596
mp 1181 4030 4030
intro 48598
intro 48599
mp 1183 4030 48600
intro 48601
dne 48602
mp 1181 48597 48603
intro 48604
mp 1183 4030 47324
intro 48606
dne 48607
mp 253 48605 48608
intro 48609
mp 1184 4030 4030
intro 48611
intro 48612
mp 1186 4030 48613
intro 48614
dne 48615
mp 1184 48610 48616
intro 48617
mp 1186 4030 47340
intro 48619
dne 48620
mp 237 48618 48621
intro 48622
mp 1187 48623 4030
mp 47418 4030 48624
intro 48625
gen 48626
mp 1189 4030 48627
intro 48628
dne 48629
mp 47404 4030 48630
intro 48631
gen 48632
mp 1192 4030 48633
intro 48634
dne 48635
mp 47391 4030 48636
intro 48637
gen 48638
mp 1195 4030 48639
intro 48640
dne 48641
mp 47390 4030 48642
intro 48643
gen 48644
mp 1198 4030 48645
intro 48646
dne 48647
intro 48648
gen 48649
gen 48650
gen 48651
gen 48652
gen 48653
mp 1327 47377 48654
intro 48655
+ 44555 1
= 48657 18
imp 48658 89
all 48659
imp 48660 89
+ 707 5
+ 48662 1
= 48663 140
imp 48664 89
all 48665
imp 48666 89
imp 48667 1684
+ 709 5
+ 48669 1
= 48670 18
imp 48671 89
all 48672
imp 48673 89
imp 48674 22265
all 48675
spec 171 173 4030
spec 48676 5 48677
spec 48668 1 48678
= 48657 1138
imp 48680 89
all 48681
imp 48682 89
= 44515 1685
imp 48684 89
all 48685
imp 48686 89
= 1686 5
imp 48688 89
all 48689
imp 48690 89
= 44515 5
imp 48692 89
all 48693
imp 48694 89
imp 48691 48695
imp 48687 48696
= 44531 17
imp 48698 89
all 48699
imp 48700 89
imp 113 44535
imp 48701 48702
all 48703
s 25
spec 130 174 4030
spec 48704 48705 48706
spec 48697 8 48707
= 174 48705
= 44555 1
imp 48710 48695
spec 115 174 4030
spec 48711 48705 48712
s 118
= 255 48714
spec 11 17 4030
spec 48715 1 48716
mp 48709 48713 48717
mp 48683 48708 48718
mp 1143 48719 4030
mp 48661 48679 48720
intro 48721
gen 48722
gen 48723
gen 48724
mp 1151 48656 48725
intro 48726
imp 1112 89
all 48728
imp 48729 89
imp 42078 89
all 48731
imp 48732 89
spec 48731 1 4030
imp 1879 42078
imp 1920 42105
all 48736
imp 42186 15871
all 48738
all 48739
spec 1116 117 4030
spec 48740 17 48741
spec 48737 5 48742
spec 48735 1 48743
mp 1088 48744 4030
mp 1112 48734 48745
intro 48746
mp 48733 4030 48747
intro 48748
gen 48749
mp 1090 4030 48750
intro 48751
dne 48752
mp 48730 4030 48753
intro 48754
gen 48755
mp 1093 42700 48756
intro 48757
dne 48758
mp 1135 4030 48759
intro 48760
= 5 5
imp 196 48762
+ 59 17
= 48764 17
imp 48765 89
all 48766
imp 48767 89
imp 48768 89
imp 191 48769
imp 48770 89
imp 382 48771
imp 48772 89
imp 48763 48773
imp 48774 89
spec 1133 5 4030
intro 18906
mp 48763 4030 48777
mp 48772 48778 42764
intro 48779
mp 48775 48776 48780
intro 48781
mp 1135 4030 48782
intro 48783
mp 197 48761 48784
intro 48785
dne 48786
gen 48787
gen 48788
mp 1137 48727 48789
intro 48790
mp 1100 4030 42802
mp 574 4030 42795
spec 1103 5 4030
mp 1087 4030 42209
intro 48795
dne 48796
mp 1085 48794 48797
intro 48798
mp 1105 48793 48799
intro 48800
intro 48801
mp 1109 48792 48802
intro 48803
intro 48804
gen 48805
gen 48806
gen 48807
gen 48808
mp 1117 48791 48809
intro 48810
spec 489 1 4030
mp 382 48812 4030
imp 41994 89
all 48814
imp 48815 89
imp 42007 89
all 48817
imp 48818 89
subst 1119 5 198 4030 18906
= 7 173
imp 48821 89
all 48822
imp 48823 89
+ 42508 5
= 48825 132
imp 48826 89
all 48827
imp 48828 89
imp 48829 89
imp 48824 48830
imp 48831 89
imp 48832 89
all 48833
spec 452 1 4030
spec 451 17 48835
= 7 707
imp 48837 89
all 48838
imp 48839 89
+ 42519 1
= 48841 283
imp 48842 89
imp 48840 48843
imp 48844 89
imp 48845 89
all 48846
imp 48847 89
imp 48848 89
all 48849
imp 48850 89
= 7 709
imp 48852 89
all 48853
imp 48854 89
+ 714 1
= 48856 260
imp 48857 89
imp 48855 48858
imp 48859 89
imp 48860 89
all 48861
imp 48862 89
imp 48863 89
all 48864
imp 48865 89
spec 48864 1 4030
imp 732 48827
imp 48868 89
spec 48846 5 4030
mp 732 4030 4030
mp 48826 48871 4030
intro 48872
mp 48869 48870 48873
intro 48874
mp 48848 48867 48875
intro 48876
mp 48866 4030 48877
intro 48878
gen 48879
mp 48828 4030 48880
intro 48881
dne 48882
intro 48883
mp 48829 4030 4030
intro 48885
intro 48886
mp 48831 4030 48887
intro 48888
dne 48889
mp 48829 48884 48890
intro 48891
mp 48824 4030 4030
intro 48893
intro 48894
mp 48831 4030 48895
intro 48896
dne 48897
mp 48824 48892 48898
intro 48899
mp 48832 48900 4030
mp 48851 4030 48901
intro 48902
gen 48903
mp 48834 48836 48904
intro 48905
dne 48906
subst 48819 198 5 48820 48907
mp 48816 4030 48908
intro 48909
gen 48910
mp 201 48813 48911
intro 48912
dne 48913
intro 48914
gen 48915
gen 48916
mp 1097 48811 48917
intro 48918
imp 1199 89
all 48920
imp 48921 89
imp 48922 89
all 48923
imp 48924 89
imp 1080 48925
all 48926
imp 1417 89
all 48928
imp 48929 89
imp 48930 89
all 48931
imp 48932 89
ind 1080
s 30069
+ 48935 1
= 48936 302
imp 48937 89
all 48938
imp 48939 89
+ 307 30069
= 267 48941
imp 48942 89
all 48943
imp 48944 89
imp 48945 89
imp 48940 48946
imp 48947 89
s 30074
+ 48949 1
= 48950 321
imp 48951 89
all 48952
imp 48953 89
+ 326 30074
= 283 48955
imp 48956 89
all 48957
imp 48958 89
imp 48959 89
imp 48954 48960
imp 48961 89
imp 48962 89
imp 48948 48963
imp 48964 89
imp 292 48965
imp 276 48966
imp 259 48967
all 48968
all 48969
all 48970
imp 237 1394
imp 48972 89
imp 48973 89
imp 48971 48974
imp 48975 89
imp 48976 89
imp 253 48977
imp 48978 89
imp 48979 89
imp 237 48980
imp 48981 89
imp 48982 89
all 48983
imp 48984 89
imp 48985 89
all 48986
imp 48987 89
imp 48988 89
all 48989
imp 48990 89
imp 48991 89
all 48992
imp 48993 89
imp 48994 89
all 48995
imp 48996 89
spec 48931 51 4030
spec 48995 0 4030
+ 28503 296
s 49000
+ 49001 1
= 49002 302
imp 49003 89
all 49004
imp 49005 89
+ 307 49000
= 267 49007
imp 49008 89
all 49009
imp 49010 89
imp 49011 89
imp 49006 49012
imp 49013 89
imp 49014 48963
imp 49015 89
imp 292 49016
imp 276 49017
imp 259 49018
all 49019
all 49020
all 49021
imp 49022 347
imp 49023 89
imp 49024 89
imp 253 49025
imp 49026 89
imp 49027 89
imp 237 49028
imp 49029 89
imp 49030 89
all 49031
imp 49032 89
imp 49033 89
all 49034
imp 49035 89
imp 49036 89
all 49037
imp 49038 89
imp 49039 89
all 49040
imp 49041 89
spec 368 5 4030
spec 49042 1 49043
mp 367 48999 49044
intro 49045
mp 48997 48998 49046
intro 49047
mp 48933 48934 49048
= 939 25749
imp 49050 89
all 49051
imp 49052 89
+ 25754 260
= 132 49054
imp 49055 89
all 49056
imp 49057 89
imp 49058 89
imp 49053 49059
imp 49060 89
imp 49061 25778
imp 49062 89
imp 49063 89
imp 29720 49064
imp 49065 89
imp 49066 89
imp 253 49067
imp 49068 89
imp 49069 89
imp 237 49070
imp 49071 89
imp 49072 89
all 49073
imp 49074 89
imp 49075 89
all 49076
imp 49077 89
imp 49078 89
all 49079
imp 49080 89
imp 49081 89
all 49082
imp 49083 89
imp 49084 89
all 49085
imp 49086 89
imp 49087 89
all 49088
imp 49089 89
imp 3102 89
all 49091
imp 49092 89
imp 49093 89
all 49094
imp 49095 89
+ 28958 35844
s 49097
+ 49098 1
= 49099 25749
imp 49100 89
all 49101
imp 49102 89
+ 25754 49097
= 132 49104
imp 49105 89
all 49106
imp 49107 89
imp 49108 89
imp 49103 49109
imp 49110 89
imp 49111 25778
imp 49112 89
imp 49113 89
imp 29720 49114
imp 49115 89
imp 49116 89
imp 253 49117
imp 49118 89
imp 49119 89
imp 237 49120
imp 49121 89
imp 49122 89
all 49123
imp 49124 89
imp 49125 89
all 49126
imp 49127 89
imp 49128 89
all 49129
imp 49130 89
imp 49131 89
all 49132
imp 49133 89
imp 49134 89
all 49135
imp 49136 89
spec 49094 46117 4030
spec 49135 46638 4030
+ 28958 34232
s 49140
+ 49141 1
= 49142 25749
imp 49143 89
all 49144
imp 49145 89
+ 25754 49140
= 132 49147
imp 49148 89
all 49149
imp 49150 89
imp 49151 89
imp 49146 49152
imp 49153 89
+ 267 34267
s 49155
+ 49156 1
= 49157 25764
imp 49158 89
all 49159
imp 49160 89
+ 25769 49155
= 17 49162
imp 49163 89
all 49164
imp 49165 89
imp 49166 89
imp 49161 49167
imp 49168 89
imp 49169 89
imp 49154 49170
imp 49171 89
imp 49172 89
imp 29720 49173
imp 49174 89
imp 49175 89
imp 253 49176
imp 49177 89
imp 49178 89
imp 237 49179
imp 49180 89
imp 49181 89
all 49182
imp 49183 89
imp 49184 89
all 49185
imp 49186 89
imp 49187 89
all 49188
imp 49189 89
imp 49190 89
all 49191
imp 49192 89
imp 46239 49193
+ 34391 33480
s 49195
+ 49196 1
= 49197 3050
imp 49198 89
all 49199
imp 49200 89
+ 3055 49195
= 132 49202
imp 49203 89
all 49204
imp 49205 89
imp 49206 89
imp 49201 49207
imp 49208 89
+ 260 14295
s 49210
+ 49211 1
= 49212 3065
imp 49213 89
all 49214
imp 49215 89
+ 3070 49210
= 17 49217
imp 49218 89
all 49219
imp 49220 89
imp 49221 89
imp 49216 49222
imp 49223 89
imp 49224 89
imp 49209 49225
imp 49226 89
imp 49227 89
imp 3047 49228
imp 49229 89
imp 49230 89
imp 253 49231
imp 49232 89
imp 49233 89
imp 237 49234
imp 49235 89
imp 49236 89
all 49237
imp 49238 89
imp 49239 89
all 49240
imp 49241 89
imp 49242 89
all 49243
imp 49244 89
imp 49245 89
all 49246
imp 49247 89
imp 1302 49248
all 49249
+ 14302 13205
s 49251
+ 49252 1
= 49253 1012
imp 49254 89
all 49255
imp 49256 89
+ 1017 49251
= 132 49258
imp 49259 89
all 49260
imp 49261 89
imp 49262 89
imp 49257 49263
imp 49264 89
+ 260 32699
s 49266
+ 49267 1
= 49268 1031
imp 49269 89
all 49270
imp 49271 89
+ 1036 49266
= 17 49273
imp 49274 89
all 49275
imp 49276 89
imp 49277 89
imp 49272 49278
imp 49279 89
imp 49280 89
imp 49265 49281
imp 49282 89
imp 49283 89
imp 29797 49284
imp 49285 89
imp 49286 89
imp 253 49287
imp 49288 89
imp 49289 89
imp 237 49290
imp 49291 89
imp 49292 89
all 49293
imp 49294 89
imp 49295 89
all 49296
imp 49297 89
imp 49298 89
all 49299
imp 49300 89
imp 49301 89
all 49302
imp 49303 89
imp 46266 49304
all 49305
all 49306
+ 32705 1006
s 49308
+ 49309 1
= 49310 1012
imp 49311 89
all 49312
imp 49313 89
+ 1017 49308
= 132 49315
imp 49316 89
all 49317
imp 49318 89
imp 49319 89
imp 49314 49320
imp 49321 89
* 283 1206
+ 260 49323
s 49324
+ 49325 1
= 49326 1031
imp 49327 89
all 49328
imp 49329 89
+ 1036 49324
= 17 49331
imp 49332 89
all 49333
imp 49334 89
imp 49335 89
imp 49330 49336
imp 49337 89
imp 49338 89
imp 49322 49339
imp 49340 89
imp 49341 89
imp 29880 49342
imp 49343 89
imp 49344 89
imp 253 49345
imp 49346 89
imp 49347 89
imp 237 49348
imp 49349 89
imp 49350 89
all 49351
imp 49352 89
imp 49353 89
all 49354
imp 49355 89
imp 49356 89
all 49357
imp 49358 89
imp 49359 89
all 49360
imp 49361 89
imp 46297 49362
all 49363
all 49364
all 49365
spec 1073 132 4030
spec 49366 117 49367
spec 49307 17 49368
spec 49250 5 49369
spec 49194 1 49370
mp 995 49371 4030
mp 1068 49139 49372
intro 49373
mp 49137 49138 49374
intro 49375
mp 49096 4030 49376
intro 49377
gen 49378
mp 1076 4030 49379
intro 49380
dne 49381
mp 49090 4030 49382
intro 49383
gen 49384
mp 1079 4030 49385
intro 49386
dne 49387
intro 49388
gen 49389
mp 48927 49049 49390
gen 49391
gen 49392
mp 1083 48919 49393
intro 49394
+ 267 34598
s 49396
+ 49397 1
= 49398 25764
imp 49399 89
all 49400
imp 49401 89
+ 25769 49396
= 17 49403
imp 49404 89
all 49405
imp 49406 89
imp 49407 89
imp 49402 49408
imp 49409 89
imp 49410 89
imp 49111 49411
imp 49412 89
imp 49413 89
imp 29720 49414
imp 49415 89
imp 49416 89
imp 253 49417
imp 49418 89
imp 49419 89
imp 237 49420
imp 49421 89
imp 49422 89
all 49423
imp 49424 89
imp 49425 89
all 49426
imp 49427 89
imp 49428 89
all 49429
imp 49430 89
imp 49431 89
all 49432
imp 49433 89
* 295 896
+ 49435 35923
s 49436
+ 49437 1
= 49438 3050
imp 49439 89
all 49440
imp 49441 89
+ 3055 49436
= 132 49443
imp 49444 89
all 49445
imp 49446 89
imp 49447 89
imp 49442 49448
imp 49449 89
+ 295 34617
s 49451
+ 49452 1
= 49453 3065
imp 49454 89
all 49455
imp 49456 89
+ 3070 49451
= 17 49458
imp 49459 89
all 49460
imp 49461 89
imp 49462 89
imp 49457 49463
imp 49464 89
imp 49465 89
imp 49450 49466
imp 49467 89
imp 49468 89
imp 3047 49469
imp 49470 89
imp 49471 89
imp 253 49472
imp 49473 89
imp 49474 89
imp 237 49475
imp 49476 89
imp 49477 89
all 49478
imp 49479 89
imp 49480 89
all 49481
imp 49482 89
imp 49483 89
all 49484
imp 49485 89
imp 49486 89
all 49487
imp 49488 89
+ 38444 38074
s 49490
+ 49491 1
= 49492 25875
imp 49493 89
all 49494
imp 49495 89
+ 25880 49490
= 132 49497
imp 49498 89
all 49499
imp 49500 89
imp 49501 89
imp 49496 49502
imp 49503 89
* 295 894
+ 293 49505
s 49506
+ 49507 1
= 49508 25890
imp 49509 89
all 49510
imp 49511 89
+ 25895 49506
= 17 49513
imp 49514 89
all 49515
imp 49516 89
imp 49517 89
imp 49512 49518
imp 49519 89
imp 49520 89
imp 49504 49521
imp 49522 89
imp 49523 89
imp 28194 49524
imp 49525 89
imp 49526 89
imp 253 49527
imp 49528 89
imp 49529 89
imp 237 49530
imp 49531 89
imp 49532 89
all 49533
imp 49534 89
imp 49535 89
all 49536
imp 49537 89
imp 49538 89
all 49539
imp 49540 89
imp 49541 89
all 49542
imp 49543 89
+ 38446 38083
s 49545
+ 49546 1
= 49547 25951
imp 49548 89
all 49549
imp 49550 89
+ 25956 49545
= 132 49552
imp 49553 89
all 49554
imp 49555 89
imp 49556 89
imp 49551 49557
imp 49558 89
+ 889 39109
s 49560
+ 49561 1
= 49562 25966
imp 49563 89
all 49564
imp 49565 89
+ 25971 49560
= 17 49567
imp 49568 89
all 49569
imp 49570 89
imp 49571 89
imp 49566 49572
imp 49573 89
imp 49574 89
imp 49559 49575
imp 49576 89
imp 49577 89
imp 28305 49578
imp 49579 89
imp 49580 89
imp 253 49581
imp 49582 89
imp 49583 89
imp 237 49584
imp 49585 89
imp 49586 89
all 49587
imp 49588 89
imp 49589 89
all 49590
imp 49591 89
imp 49592 89
all 49593
imp 49594 89
imp 49595 89
all 49596
imp 49597 89
= 49438 3065
imp 49599 89
all 49600
imp 49601 89
+ 3070 49436
= 17 49603
imp 49604 89
all 49605
imp 49606 89
imp 49607 89
imp 49602 49608
imp 49609 89
= 174 2325
imp 49611 89
all 49612
imp 49613 89
imp 49614 832
all 49615
all 49616
imp 49617 89
imp 49610 49618
imp 49619 89
imp 49620 89
all 49621
imp 49622 89
imp 49623 89
all 49624
= 255 25890
imp 49626 89
all 49627
imp 49628 89
+ 25895 117
= 17 49630
imp 49631 89
all 49632
imp 49633 89
imp 49634 89
imp 49629 49635
imp 49636 89
= 174 2389
imp 49638 89
all 49639
imp 49640 89
imp 863 477
imp 49641 49642
all 49643
all 49644
imp 49645 89
imp 49637 49646
imp 49647 89
imp 49648 89
all 49649
imp 49650 89
imp 49651 89
all 49652
imp 49653 89
* 173 293
s 49655
= 7 49656
imp 49657 89
all 49658
imp 49659 89
* 1 49656
+ 49661 5
= 889 49662
imp 49663 89
all 49664
imp 49665 89
imp 49666 89
imp 49660 49667
imp 49668 89
imp 49669 477
imp 816 49670
all 49671
all 49672
imp 49673 89
imp 812 49674
imp 49675 89
imp 49676 89
all 49677
imp 49678 89
imp 49679 89
all 49680
imp 49681 89
all 49682
= 896 824
imp 49684 89
all 49685
imp 49686 89
imp 49687 89
imp 822 49688
imp 49689 89
imp 49690 477
imp 816 49691
all 49692
all 49693
imp 49694 89
imp 812 49695
imp 49696 89
imp 49697 89
all 49698
imp 49699 89
imp 49700 89
all 49701
imp 49702 89
all 49703
all 49704
spec 847 117 4030
spec 49705 17 49706
spec 49683 938 49707
spec 49654 28328 49708
+ 38465 38093
s 49710
+ 49711 1
= 49712 28371
imp 49713 89
all 49714
imp 49715 89
+ 28376 49710
= 132 49717
imp 49718 89
all 49719
imp 49720 89
imp 49721 89
imp 49716 49722
imp 49723 89
+ 896 39126
s 49725
+ 49726 1
= 49727 28386
imp 49728 89
all 49729
imp 49730 89
+ 28391 49725
= 17 49732
imp 49733 89
all 49734
imp 49735 89
imp 49736 89
imp 49731 49737
imp 49738 89
imp 49739 89
imp 49724 49740
imp 49741 89
imp 49742 89
imp 28368 49743
imp 49744 89
imp 49745 89
imp 253 49746
imp 49747 89
imp 49748 89
imp 237 49749
imp 49750 89
imp 49751 89
all 49752
imp 49753 89
imp 49754 89
all 49755
imp 49756 89
imp 49757 89
all 49758
imp 49759 89
imp 49760 89
all 49761
imp 49762 89
+ 38514 38209
s 49764
+ 49765 1
= 49766 28446
imp 49767 89
all 49768
imp 49769 89
+ 28451 49764
= 132 49771
imp 49772 89
all 49773
imp 49774 89
imp 49775 89
imp 49770 49776
imp 49777 89
* 896 1533
+ 894 49779
s 49780
+ 49781 1
= 49782 28461
imp 49783 89
all 49784
imp 49785 89
+ 28466 49780
= 17 49787
imp 49788 89
all 49789
imp 49790 89
imp 49791 89
imp 49786 49792
imp 49793 89
imp 49794 89
imp 49778 49795
imp 49796 89
imp 49797 89
imp 28443 49798
imp 49799 89
imp 49800 89
imp 253 49801
imp 49802 89
imp 49803 89
imp 237 49804
imp 49805 89
imp 49806 89
all 49807
imp 49808 89
imp 49809 89
all 49810
imp 49811 89
imp 49812 89
all 49813
imp 49814 89
imp 49815 89
all 49816
imp 49817 89
= 174 2452
imp 49819 89
all 49820
imp 49821 89
imp 49822 832
all 49823
all 49824
imp 49825 89
imp 49574 49826
imp 49827 89
imp 49828 89
all 49829
imp 49830 89
imp 49831 89
all 49832
= 255 28386
imp 49834 89
all 49835
imp 49836 89
+ 28391 117
= 17 49838
imp 49839 89
all 49840
imp 49841 89
imp 49842 89
imp 49837 49843
imp 49844 89
= 174 2730
imp 49846 89
all 49847
imp 49848 89
imp 49849 49642
all 49850
all 49851
imp 49852 89
imp 49845 49853
imp 49854 89
imp 49855 89
all 49856
imp 49857 89
imp 49858 89
all 49859
imp 49860 89
spec 49683 1464 49707
spec 49861 49396 49862
= 255 4721
imp 49864 89
all 49865
imp 49866 89
imp 49867 2724
all 49868
all 49869
all 49870
* 1206 2032
+ 49872 38306
s 49873
+ 49874 1
s 2730
* 49876 117
s 49877
= 49875 49878
imp 49879 89
all 49880
imp 49881 89
* 1 49878
+ 49883 49873
= 132 49884
imp 49885 89
all 49886
imp 49887 89
imp 49888 89
imp 49882 49889
imp 49890 89
* 894 2032
+ 1206 49892
s 49893
+ 49894 1
* 49876 5
s 49896
= 49895 49897
imp 49898 89
all 49899
imp 49900 89
* 1 49897
+ 49902 49893
= 17 49903
imp 49904 89
all 49905
imp 49906 89
imp 49907 89
imp 49901 49908
imp 49909 89
imp 49910 89
imp 49891 49911
imp 49912 89
imp 49913 89
imp 49871 49914
imp 49915 89
imp 49916 89
imp 253 49917
imp 49918 89
imp 49919 89
imp 237 49920
imp 49921 89
imp 49922 89
all 49923
imp 49924 89
imp 49925 89
all 49926
imp 49927 89
imp 49928 89
all 49929
imp 49930 89
imp 49931 89
all 49932
imp 49933 89
= 255 5081
imp 49935 89
all 49936
imp 49937 89
imp 49938 3202
all 49939
all 49940
all 49941
* 1204 2030
+ 49943 38385
s 49944
+ 49945 1
s 3208
* 49947 117
s 49948
= 49946 49949
imp 49950 89
all 49951
imp 49952 89
* 1 49949
+ 49954 49944
= 132 49955
imp 49956 89
all 49957
imp 49958 89
imp 49959 89
imp 49953 49960
imp 49961 89
* 1206 2030
+ 1204 49963
s 49964
+ 49965 1
* 49947 5
s 49967
= 49966 49968
imp 49969 89
all 49970
imp 49971 89
* 1 49968
+ 49973 49964
= 17 49974
imp 49975 89
all 49976
imp 49977 89
imp 49978 89
imp 49972 49979
imp 49980 89
imp 49981 89
imp 49962 49982
imp 49983 89
imp 49984 89
imp 49942 49985
imp 49986 89
imp 49987 89
imp 253 49988
imp 49989 89
imp 49990 89
imp 237 49991
imp 49992 89
imp 49993 89
all 49994
imp 49995 89
imp 49996 89
all 49997
imp 49998 89
imp 49999 89
all 50000
imp 50001 89
imp 50002 89
all 50003
imp 50004 89
= 267 230
imp 50006 89
all 50007
imp 50008 89
imp 50009 89
imp 228 50010
imp 50011 89
= 889 269
imp 50013 89
all 50014
imp 50015 89
imp 50016 89
imp 266 50017
imp 50018 89
= 889 2696
imp 50020 89
all 50021
imp 50022 89
imp 50023 89
imp 2695 50024
imp 50025 89
imp 50026 2720
imp 50027 89
imp 292 50028
imp 50019 50029
imp 49867 50030
all 50031
all 50032
all 50033
= 267 49884
imp 50035 89
all 50036
imp 50037 89
imp 50038 89
imp 49882 50039
imp 50040 89
imp 50041 49911
imp 50042 89
imp 50043 89
imp 50034 50044
imp 50045 89
imp 50046 89
imp 253 50047
imp 50048 89
imp 50049 89
imp 50012 50050
imp 50051 89
imp 50052 89
all 50053
imp 50054 89
imp 50055 89
all 50056
imp 50057 89
imp 50058 89
all 50059
imp 50060 89
spec 50003 117 4030
= 2286 47861
imp 50063 89
all 50064
imp 50065 89
+ 47866 2284
= 293 50067
imp 50068 89
all 50069
imp 50070 89
imp 50071 89
imp 50066 50072
imp 50073 89
imp 50074 2315
imp 50075 89
imp 292 50076
imp 47859 50077
imp 28439 50078
all 50079
all 50080
all 50081
* 28444 283
s 50083
= 49766 50084
imp 50085 89
all 50086
imp 50087 89
* 1 50084
+ 50089 49764
= 260 50090
imp 50091 89
all 50092
imp 50093 89
imp 50094 89
imp 50088 50095
imp 50096 89
imp 50097 49795
imp 50098 89
imp 50099 89
imp 50082 50100
imp 50101 89
imp 50102 89
imp 253 50103
imp 50104 89
imp 50105 89
imp 47832 50106
imp 50107 89
imp 50108 89
all 50109
imp 50110 89
imp 50111 89
all 50112
imp 50113 89
spec 50059 17 4030
= 222 47098
imp 50116 89
all 50117
imp 50118 89
+ 47103 51
= 283 50120
imp 50121 89
all 50122
imp 50123 89
imp 50124 89
imp 50119 50125
imp 50126 89
= 117 246
imp 50128 89
all 50129
imp 50130 89
imp 50131 89
imp 244 50132
imp 50133 89
* 254 267
s 50135
= 174 50136
imp 50137 89
all 50138
imp 50139 89
* 1 50136
+ 50141 17
= 295 50142
imp 50143 89
all 50144
imp 50145 89
imp 50146 89
imp 50140 50147
imp 50148 89
* 300 267
s 50150
= 2036 50151
imp 50152 89
all 50153
imp 50154 89
* 1 50151
+ 50156 2034
= 295 50157
imp 50158 89
all 50159
imp 50160 89
imp 50161 89
imp 50155 50162
imp 50163 89
= 260 2057
imp 50165 89
all 50166
imp 50167 89
imp 50168 89
imp 2056 50169
imp 50170 89
imp 50171 89
imp 50164 50172
imp 50173 89
imp 47266 50174
imp 50149 50175
imp 28364 50176
all 50177
all 50178
all 50179
* 28369 132
s 50181
= 49712 50182
imp 50183 89
all 50184
imp 50185 89
* 1 50182
+ 50187 49710
= 283 50188
imp 50189 89
all 50190
imp 50191 89
imp 50192 89
imp 50186 50193
imp 50194 89
= 117 49732
imp 50196 89
all 50197
imp 50198 89
imp 50199 89
imp 49731 50200
imp 50201 89
imp 50202 89
imp 50195 50203
imp 50204 89
imp 50205 89
imp 50180 50206
imp 50207 89
imp 50208 89
imp 50134 50209
imp 50210 89
imp 50211 89
imp 50127 50212
imp 50213 89
imp 50214 89
all 50215
imp 50216 89
spec 50112 5 4030
spec 50215 1 4030
= 238 2325
imp 50220 89
all 50221
imp 50222 89
= 238 2389
imp 50224 89
all 50225
imp 50226 89
s 10342
= 7 50228
imp 50229 89
all 50230
imp 50231 89
* 1 50228
+ 50233 5
= 293 50234
imp 50235 89
all 50236
imp 50237 89
imp 50238 89
imp 50232 50239
imp 50240 89
imp 50241 47123
imp 50227 50242
imp 49669 47448
imp 49822 50244
all 50245
spec 50246 0 4030
spec 50243 51 50247
spec 373 889 4030
mp 50223 50248 50249
mp 47626 50250 4030
mp 237 4030 50251
= 238 47126
imp 50253 89
all 50254
imp 50255 89
+ 47131 0
= 260 50257
imp 50258 89
all 50259
imp 50260 89
imp 50261 89
imp 50256 50262
imp 50263 89
= 7 47711
imp 50265 89
all 50266
imp 50267 89
+ 47716 5
= 267 50269
imp 50270 89
all 50271
imp 50272 89
imp 50273 89
imp 50268 50274
imp 50275 89
imp 50276 47223
imp 50227 50277
spec 49824 0 4030
spec 50278 0 50279
mp 50223 50280 50249
mp 50264 50281 4030
mp 253 4030 50282
= 17 1206
imp 50284 89
+ 300 1
= 50286 2730
imp 50287 89
all 50288
imp 50289 89
+ 47963 1
= 50291 3208
imp 50292 89
all 50293
imp 50294 89
* 47963 896
s 50296
= 7 50297
imp 50298 89
all 50299
imp 50300 89
* 1 50297
+ 50302 5
= 894 50303
imp 50304 89
all 50305
imp 50306 89
imp 50307 89
imp 50301 50308
imp 50309 89
= 7 47983
imp 50311 89
all 50312
imp 50313 89
+ 47988 5
= 295 50315
imp 50316 89
all 50317
imp 50318 89
imp 50319 89
imp 50314 50320
imp 50321 89
imp 50310 50322
imp 50295 50323
= 174 4785
imp 50325 89
all 50326
imp 50327 89
* 173 894
s 50329
= 7 50330
imp 50331 89
all 50332
imp 50333 89
* 1 50330
+ 50335 5
= 1206 50336
imp 50337 89
all 50338
imp 50339 89
imp 50340 89
imp 50334 50341
imp 50342 89
imp 50343 863
imp 50328 50344
all 50345
spec 50346 173 4030
spec 50324 37782 50347
= 50291 6
imp 50349 89
all 50350
imp 50351 89
imp 22310 50352
spec 180 173 4030
spec 50353 1206 50354
mp 2280 50355 4030
mp 50290 50348 50356
= 28260 47861
imp 50358 89
all 50359
imp 50360 89
+ 47866 28258
= 293 50362
imp 50363 89
all 50364
imp 50365 89
imp 50366 89
imp 50361 50367
imp 50368 89
imp 50369 89
imp 47656 50370
= 708 1533
imp 50372 89
all 50373
imp 50374 89
* 707 896
s 50376
= 255 50377
imp 50378 89
all 50379
imp 50380 89
* 1 50377
+ 50382 117
= 894 50383
imp 50384 89
all 50385
imp 50386 89
imp 50387 89
imp 50381 50388
imp 50389 89
= 7 47930
imp 50391 89
all 50392
imp 50393 89
+ 47935 5
= 889 50395
imp 50396 89
all 50397
imp 50398 89
imp 50399 89
imp 50394 50400
imp 50401 89
* 117 2030
+ 50403 2033
s 50404
+ 50405 1
= 50406 50297
imp 50407 89
all 50408
imp 50409 89
+ 50302 50404
= 894 50411
imp 50412 89
all 50413
imp 50414 89
imp 50415 89
imp 50410 50416
imp 50417 89
+ 117 2049
s 50419
+ 50420 1
= 50421 47965
imp 50422 89
all 50423
imp 50424 89
+ 47970 50419
= 889 50426
imp 50427 89
all 50428
imp 50429 89
imp 50430 89
imp 50425 50431
imp 50432 89
imp 50433 89
imp 50418 50434
imp 50435 89
imp 50402 50436
imp 50390 50437
imp 50375 50438
= 956 2032
imp 50440 89
all 50441
imp 50442 89
* 709 894
s 50444
= 174 50445
imp 50446 89
all 50447
imp 50448 89
* 1 50445
+ 50450 17
= 1206 50451
imp 50452 89
all 50453
imp 50454 89
imp 50455 89
imp 50449 50456
imp 50457 89
= 7 48008
imp 50459 89
all 50460
imp 50461 89
+ 48013 5
= 896 50463
imp 50464 89
all 50465
imp 50466 89
imp 50467 89
imp 50462 50468
imp 50469 89
* 48037 894
s 50471
= 2286 50472
imp 50473 89
all 50474
imp 50475 89
* 1 50472
+ 50477 2284
= 1206 50478
imp 50479 89
all 50480
imp 50481 89
imp 50482 89
imp 50476 50483
imp 50484 89
= 2302 48039
imp 50486 89
all 50487
imp 50488 89
+ 48044 2300
= 896 50490
imp 50491 89
all 50492
imp 50493 89
imp 50494 89
imp 50489 50495
imp 50496 89
imp 50497 89
imp 50485 50498
imp 50499 89
imp 50470 50500
imp 50458 50501
imp 50443 50502
all 50503
* 254 1206
s 50505
= 174 50506
imp 50507 89
all 50508
imp 50509 89
* 1 50506
+ 50511 17
= 1204 50512
imp 50513 89
all 50514
imp 50515 89
imp 50516 89
imp 50510 50517
imp 50518 89
= 7 48076
imp 50520 89
all 50521
imp 50522 89
+ 48081 5
= 894 50524
imp 50525 89
all 50526
imp 50527 89
imp 50528 89
imp 50523 50529
imp 50530 89
* 300 1206
s 50532
= 2691 50533
imp 50534 89
all 50535
imp 50536 89
* 1 50533
+ 50538 2689
= 1204 50539
imp 50540 89
all 50541
imp 50542 89
imp 50543 89
imp 50537 50544
imp 50545 89
= 2707 48103
imp 50547 89
all 50548
imp 50549 89
+ 48108 2705
= 894 50551
imp 50552 89
all 50553
imp 50554 89
imp 50555 89
imp 50550 50556
imp 50557 89
imp 50558 89
imp 50546 50559
imp 50560 89
imp 50531 50561
imp 50519 50562
imp 2685 50563
all 50564
all 50565
spec 50566 17 4030
spec 50504 5 50567
spec 50439 1 50568
mp 2280 50569 4030
all 50346
= 174 4721
imp 50572 89
all 50573
imp 50574 89
* 173 1206
s 50576
= 7 50577
imp 50578 89
all 50579
imp 50580 89
* 1 50577
+ 50582 5
= 1204 50583
imp 50584 89
all 50585
imp 50586 89
imp 50587 89
imp 50581 50588
imp 50589 89
imp 50590 49669
imp 50575 50591
all 50592
all 50593
= 708 3208
imp 50595 89
all 50596
imp 50597 89
= 7 50377
imp 50599 89
all 50600
imp 50601 89
+ 50382 5
= 894 50603
imp 50604 89
all 50605
imp 50606 89
imp 50607 89
imp 50602 50608
imp 50609 89
imp 47958 50610
imp 50598 50611
imp 50594 50612
= 174 5081
imp 50614 89
all 50615
imp 50616 89
* 173 1204
s 50618
= 7 50619
imp 50620 89
all 50621
imp 50622 89
* 1 50619
+ 50624 5
= 1533 50625
imp 50626 89
all 50627
imp 50628 89
imp 50629 89
imp 50623 50630
imp 50631 89
* 173 889
s 50633
= 7 50634
imp 50635 89
all 50636
imp 50637 89
* 1 50634
+ 50639 5
= 896 50640
imp 50641 89
all 50642
imp 50643 89
imp 50644 89
imp 50638 50645
imp 50646 89
imp 50632 50647
imp 50617 50648
all 50649
all 50650
imp 863 50343
imp 50328 50652
imp 50651 50653
all 50654
* 173 1533
s 50656
= 7 50657
imp 50658 89
all 50659
imp 50660 89
* 1 50657
+ 50662 5
= 2032 50663
imp 50664 89
all 50665
imp 50666 89
imp 50667 89
imp 50661 50668
imp 50669 89
* 173 896
s 50671
= 7 50672
imp 50673 89
all 50674
imp 50675 89
* 1 50672
+ 50677 5
= 894 50678
imp 50679 89
all 50680
imp 50681 89
imp 50682 89
imp 50676 50683
imp 50684 89
imp 50670 50685
imp 659 50686
all 50687
all 50688
imp 49669 50590
imp 871 50690
imp 50689 50691
all 50692
all 50693
* 173 2032
s 50695
= 7 50696
imp 50697 89
all 50698
imp 50699 89
* 1 50696
+ 50701 5
= 2030 50702
imp 50703 89
all 50704
imp 50705 89
imp 50706 89
imp 50700 50707
imp 50708 89
= 1206 667
imp 50710 89
all 50711
imp 50712 89
imp 50713 89
imp 665 50714
imp 50715 89
imp 50709 50716
imp 659 50717
all 50718
all 50719
= 896 777
imp 50721 89
all 50722
imp 50723 89
imp 50724 89
imp 775 50725
imp 50726 89
imp 50727 50632
imp 871 50728
imp 50720 50729
all 50730
all 50731
all 50732
* 173 2030
s 50734
= 7 50735
imp 50736 89
all 50737
imp 50738 89
* 1 50735
+ 50740 5
= 2281 50741
imp 50742 89
all 50743
imp 50744 89
imp 50745 89
imp 50739 50746
imp 50747 89
imp 50748 674
imp 659 50749
all 50750
all 50751
imp 878 50670
imp 871 50753
imp 50752 50754
all 50755
all 50756
all 50757
all 50758
= 2686 856
imp 50760 89
all 50761
imp 50762 89
imp 50763 89
imp 854 50764
imp 50765 89
imp 50766 674
imp 659 50767
all 50768
all 50769
= 2030 667
imp 50771 89
all 50772
imp 50773 89
imp 50774 89
imp 665 50775
imp 50776 89
imp 878 50777
imp 871 50778
imp 50770 50779
all 50780
all 50781
all 50782
all 50783
all 50784
spec 887 889 4030
spec 50785 293 50786
spec 50759 260 50787
spec 50733 283 50788
spec 50694 2452 50789
spec 50655 17 50790
spec 50613 5 50791
mp 50571 50792 4030
mp 25944 50793 4030
mp 276 50794 4030
mp 47641 50570 50795
imp 50647 674
imp 50328 50797
all 50798
all 50799
imp 50685 831
imp 50575 50801
all 50802
all 50803
* 707 283
s 50805
= 7 50806
imp 50807 89
all 50808
imp 50809 89
* 1 50806
+ 50811 5
= 260 50812
imp 50813 89
all 50814
imp 50815 89
imp 50816 89
imp 50810 50817
imp 50818 89
imp 50819 50402
imp 50598 50820
imp 50804 50821
imp 50617 50344
all 50823
all 50824
imp 674 50647
imp 50328 50826
imp 50825 50827
all 50828
imp 659 50591
all 50830
all 50831
imp 831 50685
imp 871 50833
imp 50832 50834
all 50835
all 50836
= 896 667
imp 50838 89
all 50839
imp 50840 89
imp 50841 89
imp 665 50842
imp 50843 89
imp 50632 50844
imp 659 50845
all 50846
all 50847
= 293 777
imp 50849 89
all 50850
imp 50851 89
imp 50852 89
imp 775 50853
imp 50854 89
imp 50855 50343
imp 871 50856
imp 50848 50857
all 50858
all 50859
all 50860
imp 50670 674
imp 659 50862
all 50863
all 50864
imp 878 50590
imp 871 50866
imp 50865 50867
all 50868
all 50869
all 50870
all 50871
= 2030 856
imp 50873 89
all 50874
imp 50875 89
imp 50876 89
imp 854 50877
imp 50878 89
imp 50879 674
imp 659 50880
all 50881
all 50882
= 1533 667
imp 50884 89
all 50885
imp 50886 89
imp 50887 89
imp 665 50888
imp 50889 89
imp 878 50890
imp 871 50891
imp 50883 50892
all 50893
all 50894
all 50895
all 50896
all 50897
spec 887 295 4030
spec 50898 267 50899
spec 50872 132 50900
spec 50861 117 50901
spec 50837 2452 50902
spec 50829 17 50903
spec 50822 1 50904
mp 50800 50905 4030
mp 25944 50906 4030
mp 292 50907 4030
mp 48280 50796 50908
mp 47656 4030 4030
intro 50910
intro 50911
mp 50371 50909 50912
intro 50913
dne 50914
mp 47656 50357 50915
mp 28256 4030 50916
= 7 47965
imp 50918 89
all 50919
imp 50920 89
+ 47970 5
= 889 50922
imp 50923 89
all 50924
imp 50925 89
imp 50926 89
imp 50921 50927
imp 50928 89
* 47963 283
s 50930
= 7 50931
imp 50932 89
all 50933
imp 50934 89
* 1 50931
+ 50936 5
= 260 50937
imp 50938 89
all 50939
imp 50940 89
imp 50941 89
imp 50935 50942
imp 50943 89
imp 50929 50944
imp 50295 50945
spec 50799 173 4030
spec 50946 37327 50947
mp 50290 50948 50356
mp 50369 4030 4030
intro 50950
intro 50951
mp 50371 50909 50952
intro 50953
dne 50954
mp 50369 50949 50955
mp 28272 50917 50956
intro 50957
intro 50958
= 118 1204
imp 50960 89
all 50961
imp 50962 89
imp 17905 22310
imp 769 50964
spec 215 17 4030
spec 50965 1206 50966
imp 42463 769
spec 405 17 4030
spec 50968 1206 50969
mp 25944 50970 4030
mp 50963 50967 50971
mp 50285 50972 4030
mp 2280 50959 50973
mp 28275 4030 50974
intro 50975
* 2032 17
+ 50403 50977
s 50978
+ 50979 1
s 6
* 50981 267
s 50982
= 50980 50983
imp 50984 89
all 50985
imp 50986 89
* 1 50983
+ 50988 50978
= 295 50989
imp 50990 89
all 50991
imp 50992 89
imp 50993 89
imp 50987 50994
imp 50995 89
+ 117 2031
s 50997
+ 50998 1
* 50981 283
s 51000
= 50999 51001
imp 51002 89
all 51003
imp 51004 89
* 1 51001
+ 51006 50997
= 260 51007
imp 51008 89
all 51009
imp 51010 89
imp 51011 89
imp 51005 51012
imp 51013 89
imp 51014 89
imp 50996 51015
imp 51016 89
subst 1099 17 1206 4030 26588
+ 2049 50977
s 51019
+ 51020 1
* 49947 267
s 51022
= 51021 51023
imp 51024 89
all 51025
imp 51026 89
* 1 51023
+ 51028 51019
= 295 51029
imp 51030 89
all 51031
imp 51032 89
imp 51033 89
imp 51027 51034
imp 51035 89
+ 5 2031
s 51037
+ 51038 1
* 49947 283
s 51040
= 51039 51041
imp 51042 89
all 51043
imp 51044 89
* 1 51041
+ 51046 51037
= 260 51047
imp 51048 89
all 51049
imp 51050 89
imp 51051 89
imp 51045 51052
imp 51053 89
imp 51054 89
imp 51036 51055
imp 51056 89
* 2730 260
s 51058
= 174 51059
imp 51060 89
all 51061
imp 51062 89
* 1 51059
+ 51064 17
= 267 51065
imp 51066 89
all 51067
imp 51068 89
imp 51069 89
imp 51063 51070
imp 51071 89
= 4801 51059
imp 51073 89
all 51074
imp 51075 89
+ 51064 1206
= 267 51077
imp 51078 89
all 51079
imp 51080 89
imp 51081 89
imp 51076 51082
imp 51083 89
* 3208 267
s 51085
= 4784 51086
imp 51087 89
all 51088
imp 51089 89
* 1 51086
+ 51091 1204
= 295 51092
imp 51093 89
all 51094
imp 51095 89
imp 51096 89
imp 51090 51097
imp 51098 89
= 7 51086
imp 51100 89
all 51101
imp 51102 89
+ 51091 5
= 295 51104
imp 51105 89
all 51106
imp 51107 89
imp 51108 89
imp 51103 51109
imp 51110 89
imp 51111 7391
imp 51099 51112
* 4785 295
s 51114
= 174 51115
imp 51116 89
all 51117
imp 51118 89
* 1 51115
+ 51120 17
= 293 51121
imp 51122 89
all 51123
imp 51124 89
imp 51125 89
imp 51119 51126
imp 51127 89
= 7 51115
imp 51129 89
all 51130
imp 51131 89
+ 51120 5
= 293 51133
imp 51134 89
all 51135
imp 51136 89
imp 51137 89
imp 51132 51138
imp 51139 89
imp 51140 109
imp 51128 51141
all 51142
imp 48101 109
imp 47746 51144
all 51145
all 51146
= 896 610
imp 51148 89
all 51149
imp 51150 89
imp 51151 89
imp 609 51152
imp 51153 89
= 896 285
imp 51155 89
all 51156
imp 51157 89
imp 51158 89
imp 282 51159
imp 51160 89
imp 51161 109
imp 51154 51162
all 51163
all 51164
all 51165
spec 764 260 4030
spec 51166 283 51167
spec 51147 1206 51168
spec 51143 894 51169
spec 51113 5 51170
* 2730 889
s 51172
= 4801 51173
imp 51174 89
all 51175
imp 51176 89
* 1 51173
+ 51178 1206
= 896 51179
imp 51180 89
all 51181
imp 51182 89
imp 51183 89
imp 51177 51184
imp 51185 89
= 4784 2730
imp 51187 89
all 51188
imp 51189 89
= 5024 3208
imp 51191 89
all 51192
imp 51193 89
* 3208 896
s 51195
= 7 51196
imp 51197 89
all 51198
imp 51199 89
* 1 51196
+ 51201 5
= 894 51202
imp 51203 89
all 51204
imp 51205 89
imp 51206 89
imp 51200 51207
imp 51208 89
imp 51209 51111
imp 51194 51210
spec 50346 1206 4030
spec 51211 894 51212
spec 97 2452 4030
mp 51190 51213 51214
mp 51186 51215 4030
mp 51084 51171 51216
* 6 267
s 51218
= 255 51219
imp 51220 89
all 51221
imp 51222 89
* 1 51219
+ 51224 117
= 295 51225
imp 51226 89
all 51227
imp 51228 89
imp 51229 89
imp 51223 51230
imp 51231 89
subst 51232 17 1206 4030 4030
mp 51072 51217 51233
+ 49943 2033
s 51235
+ 51236 1
= 51237 51023
imp 51238 89
all 51239
imp 51240 89
+ 51028 51235
= 295 51242
imp 51243 89
all 51244
imp 51245 89
imp 51246 89
imp 51241 51247
imp 51248 89
+ 1204 2049
s 51250
+ 51251 1
= 51252 51041
imp 51253 89
all 51254
imp 51255 89
+ 51046 51250
= 260 51257
imp 51258 89
all 51259
imp 51260 89
imp 51261 89
imp 51256 51262
imp 51263 89
imp 51264 89
imp 51249 51265
imp 51266 89
* 2730 132
s 51268
= 7 51269
imp 51270 89
all 51271
imp 51272 89
* 1 51269
+ 51274 5
= 283 51275
imp 51276 89
all 51277
imp 51278 89
imp 51279 89
imp 51273 51280
imp 51281 89
= 3207 51269
imp 51283 89
all 51284
imp 51285 89
+ 51274 894
= 283 51287
imp 51288 89
all 51289
imp 51290 89
imp 51291 89
imp 51286 51292
imp 51293 89
* 3208 283
s 51295
= 4801 51296
imp 51297 89
all 51298
imp 51299 89
* 1 51296
+ 51301 1206
= 260 51302
imp 51303 89
all 51304
imp 51305 89
imp 51306 89
imp 51300 51307
imp 51308 89
= 7 51296
imp 51310 89
all 51311
imp 51312 89
+ 51301 5
= 260 51314
imp 51315 89
all 51316
imp 51317 89
imp 51318 89
imp 51313 51319
imp 51320 89
imp 51321 9085
imp 51309 51322
* 4785 260
s 51324
= 174 51325
imp 51326 89
all 51327
imp 51328 89
* 1 51325
+ 51330 17
= 267 51331
imp 51332 89
all 51333
imp 51334 89
imp 51335 89
imp 51329 51336
imp 51337 89
= 7 51325
imp 51339 89
all 51340
imp 51341 89
+ 51330 5
= 267 51343
imp 51344 89
all 51345
imp 51346 89
imp 51347 89
imp 51342 51348
imp 51349 89
imp 51350 109
imp 51338 51351
all 51352
= 7 50136
imp 51354 89
all 51355
imp 51356 89
+ 50141 5
= 295 51358
imp 51359 89
all 51360
imp 51361 89
imp 51362 89
imp 51357 51363
imp 51364 89
imp 51365 109
imp 50149 51366
all 51367
all 51368
= 293 610
imp 51370 89
all 51371
imp 51372 89
imp 51373 89
imp 609 51374
imp 51375 89
= 293 285
imp 51377 89
all 51378
imp 51379 89
imp 51380 89
imp 282 51381
imp 51382 89
imp 51383 109
imp 51376 51384
all 51385
all 51386
all 51387
spec 764 132 4030
spec 51388 117 51389
spec 51369 1206 51390
spec 51353 896 51391
spec 51323 1 51392
* 2730 295
s 51394
= 3207 51395
imp 51396 89
all 51397
imp 51398 89
* 1 51395
+ 51400 894
= 293 51401
imp 51402 89
all 51403
imp 51404 89
imp 51405 89
imp 51399 51406
imp 51407 89
* 3208 293
s 51409
= 7 51410
imp 51411 89
all 51412
imp 51413 89
* 1 51410
+ 51415 5
= 889 51416
imp 51417 89
all 51418
imp 51419 89
imp 51420 89
imp 51414 51421
imp 51422 89
imp 51423 51321
imp 51194 51424
spec 50799 1206 4030
spec 51425 896 51426
mp 51190 51427 51214
mp 51408 51428 4030
mp 51294 51393 51429
s 42559
= 174 51431
imp 51432 89
all 51433
imp 51434 89
* 1 51431
+ 51436 17
= 260 51437
imp 51438 89
all 51439
imp 51440 89
imp 51441 89
imp 51435 51442
imp 51443 89
subst 51444 17 1206 4030 4030
mp 51282 51430 51445
* 49876 132
s 51447
= 49895 51448
imp 51449 89
all 51450
imp 51451 89
* 1 51448
+ 51453 49893
= 283 51454
imp 51455 89
all 51456
imp 51457 89
imp 51458 89
imp 51452 51459
imp 51460 89
* 49876 260
s 51462
= 49875 51463
imp 51464 89
all 51465
imp 51466 89
* 1 51463
+ 51468 49873
= 267 51469
imp 51470 89
all 51471
imp 51472 89
imp 51473 89
imp 51467 51474
imp 51475 89
mp 51476 4030 4030
mp 51461 51477 4030
intro 51478
subst 51267 896 1 51446 51479
subst 51057 894 5 51234 51480
subst 51017 1206 17 51018 51481
mp 28275 4030 51482
intro 51483
mp 50285 50976 51484
intro 51485
dne 51486
intro 51487
intro 51488
intro 51489
gen 51490
gen 51491
gen 51492
mp 28305 4030 51493
mp 49559 4030 4030
mp 49574 51495 4030
intro 51496
mp 49577 51494 51497
intro 51498
mp 49580 50283 51499
intro 51500
mp 49583 50252 51501
intro 51502
mp 49586 50219 51503
intro 51504
mp 50217 50218 51505
intro 51506
mp 50114 50115 51507
intro 51508
mp 50061 50062 51509
intro 51510
intro 51511
mp 49825 4030 4030
intro 51513
intro 51514
mp 49827 4030 51515
intro 51516
dne 51517
mp 49825 51512 51518
intro 51519
mp 49574 4030 4030
intro 51521
intro 51522
mp 49827 4030 51523
intro 51524
dne 51525
mp 49574 51520 51526
intro 51527
mp 49828 51528 4030
mp 50005 4030 51529
intro 51530
gen 51531
mp 49830 4030 51532
intro 51533
dne 51534
mp 49934 4030 51535
intro 51536
gen 51537
mp 49833 49863 51538
intro 51539
dne 51540
intro 51541
mp 49617 4030 4030
intro 51543
intro 51544
mp 49619 4030 51545
intro 51546
dne 51547
mp 49617 51542 51548
intro 51549
mp 49610 4030 4030
intro 51551
intro 51552
mp 49619 4030 51553
intro 51554
dne 51555
mp 49610 51550 51556
intro 51557
mp 49620 51558 4030
mp 49818 4030 51559
intro 51560
gen 51561
mp 49622 4030 51562
intro 51563
dne 51564
mp 49763 4030 51565
intro 51566
gen 51567
mp 49625 49709 51568
intro 51569
dne 51570
intro 51571
mp 971 4030 4030
intro 51573
intro 51574
mp 973 4030 51575
intro 51576
dne 51577
mp 971 51572 51578
intro 51579
mp 955 4030 4030
intro 51581
intro 51582
mp 973 4030 51583
intro 51584
dne 51585
mp 955 51580 51586
intro 51587
mp 974 4030 4030
intro 51589
intro 51590
mp 976 4030 51591
intro 51592
dne 51593
mp 974 51588 51594
intro 51595
mp 937 4030 4030
intro 51597
intro 51598
mp 976 4030 51599
intro 51600
dne 51601
mp 937 51596 51602
intro 51603
mp 977 4030 4030
intro 51605
intro 51606
mp 979 4030 51607
intro 51608
dne 51609
mp 977 51604 51610
intro 51611
mp 979 4030 47324
intro 51613
dne 51614
mp 253 51612 51615
intro 51616
mp 980 4030 4030
intro 51618
intro 51619
mp 982 4030 51620
intro 51621
dne 51622
mp 980 51617 51623
intro 51624
mp 982 4030 47340
intro 51626
dne 51627
mp 237 51625 51628
intro 51629
mp 983 51630 4030
mp 49598 4030 51631
intro 51632
gen 51633
mp 985 4030 51634
intro 51635
dne 51636
mp 49544 4030 51637
intro 51638
gen 51639
mp 988 4030 51640
intro 51641
dne 51642
mp 49489 4030 51643
intro 51644
gen 51645
mp 991 4030 51646
intro 51647
dne 51648
mp 49434 4030 51649
intro 51650
gen 51651
mp 994 4030 51652
intro 51653
dne 51654
intro 51655
gen 51656
gen 51657
gen 51658
gen 51659
gen 51660
mp 1074 49395 51661
intro 51662
imp 51365 89
all 51664
imp 863 89
all 51666
imp 51667 89
= 889 470
imp 51669 89
all 51670
imp 51671 89
imp 51672 89
imp 459 51673
imp 51674 89
imp 51675 89
all 51676
imp 51677 89
all 51678
spec 487 260 4030
spec 51679 283 51680
spec 51668 5 51681
* 707 295
s 51683
= 7 51684
imp 51685 89
all 51686
imp 51687 89
* 1 51684
+ 51689 5
= 293 51690
imp 51691 89
all 51692
imp 51693 89
imp 51694 89
imp 51688 51695
imp 51696 89
= 174 535
imp 51698 89
all 51699
imp 51700 89
* 1 535
+ 51702 17
= 260 51703
imp 51704 89
all 51705
imp 51706 89
imp 51707 89
imp 51701 51708
imp 51709 89
= 7 535
imp 51711 89
all 51712
imp 51713 89
+ 51702 5
= 260 51715
imp 51716 89
all 51717
imp 51718 89
imp 51719 89
imp 51714 51720
imp 51721 89
* 707 260
s 51723
= 174 51724
imp 51725 89
all 51726
imp 51727 89
* 1 51724
+ 51729 17
= 267 51730
imp 51731 89
all 51732
imp 51733 89
imp 51734 89
imp 51728 51735
imp 51736 89
= 7 51724
imp 51738 89
all 51739
imp 51740 89
+ 51729 5
= 267 51742
imp 51743 89
all 51744
imp 51745 89
imp 51746 89
imp 51741 51747
imp 51748 89
imp 51749 109
imp 51737 51750
* 709 267
s 51752
= 174 51753
imp 51754 89
all 51755
imp 51756 89
* 1 51753
+ 51758 17
= 295 51759
imp 51760 89
all 51761
imp 51762 89
imp 51763 89
imp 51757 51764
imp 51765 89
= 7 51753
imp 51767 89
all 51768
imp 51769 89
+ 51758 5
= 295 51771
imp 51772 89
all 51773
imp 51774 89
imp 51775 89
imp 51770 51776
imp 51777 89
imp 51778 109
imp 51766 51779
all 51780
spec 48284 17 48305
spec 51781 1 51782
spec 51751 5 51783
= 708 283
imp 51785 89
all 51786
imp 51787 89
imp 51697 51749
imp 51788 51789
imp 49669 831
imp 816 51791
all 51792
spec 51793 17 4030
spec 51790 1 51794
mp 43274 51795 4030
mp 51365 51796 4030
mp 51722 51784 51797
mp 51710 51798 4030
subst 51697 1 5 51799 4030
mp 50149 4030 51800
intro 51801
gen 51802
mp 51665 51682 51803
intro 51804
dne 51805
intro 51806
intro 51807
intro 51808
gen 51809
gen 51810
gen 51811
gen 51812
gen 51813
gen 51814
gen 51815
mp 888 51663 51816
intro 51817
imp 515 421
imp 382 51819
all 51820
= 43474 5
imp 51822 89
all 51823
imp 51824 89
imp 51825 89
imp 51821 51826
imp 51827 89
imp 51828 89
imp 382 51829
imp 51830 89
imp 51831 89
all 51832
+ 260 117
+ 51834 1
= 51835 5
imp 51836 89
all 51837
imp 51838 89
imp 51839 89
imp 424 51840
imp 51841 89
imp 51842 89
imp 382 51843
imp 51844 89
imp 51845 89
all 51846
imp 51847 89
spec 434 118 4030
spec 51848 5 51849
= 708 12050
imp 51851 89
all 51852
imp 51853 89
+ 12055 132
= 17 51855
imp 51856 89
all 51857
imp 51858 89
imp 51859 89
imp 51854 51860
imp 51861 89
imp 16143 49642
all 51863
all 51864
imp 51865 89
imp 51862 51866
imp 51867 89
imp 51868 89
all 51869
imp 51870 89
imp 51871 89
all 51872
imp 51873 89
imp 831 784
imp 816 51875
all 51876
all 51877
imp 51878 89
all 51879
= 8 283
imp 51881 89
all 51882
imp 51883 89
imp 51884 421
imp 382 51885
all 51886
imp 863 784
imp 16143 51888
all 51889
all 51890
imp 51891 89
all 51892
imp 51893 89
imp 25213 51894
imp 51887 51895
imp 382 51896
imp 49669 784
imp 659 51898
all 51899
all 51900
imp 51901 89
all 51902
imp 51903 89
imp 22727 51904
imp 424 51905
imp 382 51906
all 51907
imp 50844 784
imp 659 51909
all 51910
all 51911
imp 51912 89
all 51913
imp 51914 89
imp 18418 51915
imp 424 51916
imp 382 51917
all 51918
all 51919
spec 797 132 4030
spec 51920 117 51921
spec 51908 17 51922
spec 51897 1 51923
mp 382 51924 4030
mp 51821 51925 4030
= 4285 43473
imp 51927 89
all 51928
imp 51929 89
= 2951 51834
imp 51931 89
all 51932
imp 51933 89
imp 51839 25213
imp 51934 51935
imp 113 22727
imp 23430 51937
all 51938
spec 130 132 4030
spec 51939 4267 51940
spec 51936 1 51941
= 4267 4267
spec 51928 5 4030
refl 4267
law 51945
mp 51943 51944 51946
intro 51947
mp 51930 51942 51948
mp 51825 51949 4030
mp 28779 51926 51950
* 938 5
s 51952
= 956 51953
imp 51954 89
all 51955
imp 51956 89
* 1 51953
+ 51958 283
= 17 51959
imp 51960 89
all 51961
imp 51962 89
imp 51963 89
imp 51957 51964
imp 51965 89
imp 17522 49670
all 51967
all 51968
imp 51969 89
imp 51966 51970
imp 51971 89
imp 51972 89
all 51973
imp 51974 89
imp 51975 89
all 51976
imp 51977 89
= 708 12035
imp 51979 89
all 51980
imp 51981 89
+ 12040 132
= 5 51983
imp 51984 89
all 51985
imp 51986 89
imp 51987 89
imp 51982 51988
imp 51989 89
= 132 47441
imp 51991 89
all 51992
imp 51993 89
imp 51994 89
imp 47439 51995
imp 51996 89
= 117 47441
imp 51998 89
all 51999
imp 52000 89
imp 52001 89
imp 47439 52002
imp 52003 89
imp 51997 52004
imp 16143 52005
all 52006
all 52007
imp 52008 89
imp 51990 52009
imp 52010 89
imp 52011 89
all 52012
imp 51884 567
imp 382 52014
all 52015
imp 42483 645
imp 382 52017
all 52018
* 938 132
s 52020
= 174 52021
imp 52022 89
all 52023
imp 52024 89
* 1 52021
+ 52026 17
= 5 52027
imp 52028 89
all 52029
imp 52030 89
imp 52031 89
imp 52025 52032
imp 52033 89
= 283 667
imp 52035 89
all 52036
imp 52037 89
imp 52038 89
imp 665 52039
imp 52040 89
imp 52041 681
imp 17522 52042
all 52043
all 52044
imp 52045 89
imp 52034 52046
imp 52047 89
imp 52048 89
all 52049
imp 52050 89
imp 417 52051
imp 52019 52052
imp 641 52053
imp 417 519
imp 382 52055
all 52056
= 5 51703
imp 52058 89
all 52059
imp 52060 89
imp 52061 89
imp 51701 52062
imp 52063 89
= 260 824
imp 52065 89
all 52066
imp 52067 89
imp 52068 89
imp 822 52069
imp 52070 89
= 117 824
imp 52072 89
all 52073
imp 52074 89
imp 52075 89
imp 822 52076
imp 52077 89
imp 52071 52078
imp 659 52079
all 52080
all 52081
imp 52082 89
imp 52064 52083
imp 52084 89
imp 52085 89
all 52086
imp 52087 89
imp 515 52088
imp 52057 52089
imp 511 52090
all 52091
spec 697 1 4030
spec 696 5 52093
spec 52092 117 52094
spec 52054 17 52095
mp 378 52096 4030
mp 52016 52097 4030
= 51835 17
imp 52099 89
all 52100
imp 52101 89
= 118 51834
imp 52103 89
all 52104
imp 52105 89
= 133 22237
imp 52107 89
all 52108
imp 52109 89
+ 22237 1
= 52111 5
imp 52112 89
all 52113
imp 52114 89
imp 52115 769
imp 52110 52116
spec 31364 43473 31365
spec 52117 5 52118
= 7743 43473
spec 52104 283 4030
spec 40738 283 40739
mp 52120 52121 52122
intro 52123
mp 52106 52119 52124
mp 52102 52125 4030
mp 122 52098 52126
= 939 958
imp 52128 89
all 52129
imp 52130 89
+ 963 260
= 17 52132
imp 52133 89
all 52134
imp 52135 89
imp 52136 89
imp 52131 52137
imp 52138 89
= 174 293
imp 52140 89
all 52141
imp 52142 89
imp 50647 477
imp 52143 52144
all 52145
all 52146
imp 52147 89
imp 52139 52148
imp 52149 89
imp 52150 89
all 52151
imp 52152 89
imp 52153 89
all 52154
imp 52155 89
spec 52154 1 4030
imp 863 52004
imp 16143 52158
all 52159
all 52160
imp 52161 89
imp 51990 52162
imp 52163 89
spec 51973 17 4030
mp 51990 4030 4030
= 283 47159
imp 52167 89
all 52168
imp 52169 89
imp 52170 89
imp 47158 52171
imp 52172 89
= 132 47159
imp 52174 89
all 52175
imp 52176 89
imp 52177 89
imp 47158 52178
imp 52179 89
imp 52173 52180
imp 12029 52181
= 283 824
imp 52183 89
all 52184
imp 52185 89
imp 52186 89
imp 822 52187
imp 52188 89
imp 52071 52189
imp 52143 52190
all 52191
spec 52192 5 4030
spec 52182 1 52193
mp 16143 52194 4030
imp 48101 52173
imp 12029 52196
imp 50647 52071
imp 52143 52198
all 52199
spec 52200 5 4030
spec 52197 1 52201
mp 16143 52202 4030
mp 863 52203 4030
mp 51997 52195 52204
intro 52205
intro 52206
gen 52207
gen 52208
mp 52161 52166 52209
intro 52210
mp 52164 52165 52211
intro 52212
mp 51975 52157 52213
intro 52214
intro 52215
mp 52008 4030 4030
intro 52217
intro 52218
mp 52010 4030 52219
intro 52220
dne 52221
mp 52008 52216 52222
intro 52223
intro 52166
intro 52225
mp 52010 4030 52226
intro 52227
dne 52228
mp 51990 52224 52229
intro 52230
mp 52011 52231 4030
mp 52156 4030 52232
intro 52233
gen 52234
mp 52013 52127 52235
intro 52236
dne 52237
mp 51978 4030 52238
intro 52239
gen 52240
mp 51880 51951 52241
intro 52242
dne 52243
intro 52244
mp 51825 4030 4030
intro 52246
intro 52247
mp 51827 4030 52248
intro 52249
dne 52250
mp 51825 52245 52251
intro 52252
mp 51821 4030 4030
intro 52254
intro 52255
mp 51827 4030 52256
intro 52257
dne 52258
mp 51821 52253 52259
intro 52260
mp 51828 4030 4030
intro 52262
intro 52263
mp 51830 4030 52264
intro 52265
dne 52266
mp 51828 52261 52267
intro 52268
mp 382 4030 4030
intro 52270
intro 52271
mp 51830 4030 52272
intro 52273
dne 52274
mp 382 52269 52275
intro 52276
mp 51831 52277 4030
mp 51874 4030 52278
intro 52279
gen 52280
mp 51833 51850 52281
intro 52282
dne 52283
gen 52284
gen 52285
gen 52286
gen 52287
mp 848 51818 52288
intro 52289
imp 831 52004
imp 3373 52291
all 52292
all 52293
imp 52294 89
all 52295
imp 52296 89
imp 417 52297
all 52298
spec 52298 5 4030
mp 26290 52300 26321
intro 52301
= 174 707
imp 52303 89
all 52304
imp 52305 89
imp 52306 52291
all 52307
all 52308
imp 52309 89
all 52310
imp 52311 89
imp 574 52312
imp 52298 52313
all 52314
= 2 17
imp 52316 89
all 52317
imp 52318 89
= 174 0
imp 52320 89
all 52321
imp 52322 89
imp 52323 785
all 52324
all 52325
imp 52326 89
all 52327
imp 52328 89
imp 52319 52329
ind 52298
= 0 470
imp 52332 89
all 52333
imp 52334 89
imp 52335 89
imp 459 52336
imp 52337 89
imp 47448 52338
imp 52323 52339
all 52340
all 52341
spec 52327 0 4030
imp 102 1665
imp 259 52344
spec 23435 0 23436
spec 52345 5 52346
mp 52323 52347 4030
spec 102 5 4030
mp 52319 52348 52349
mp 23425 23426 52350
intro 52351
dne 52352
intro 52353
intro 52354
gen 52355
gen 52356
mp 52342 52343 52357
intro 52358
intro 52359
mp 52330 52331 52360
mp 417 4030 4030
= 174 709
imp 52363 89
all 52364
imp 52365 89
imp 863 681
imp 52366 52367
all 52368
all 52369
imp 52370 89
all 52371
imp 52372 89
imp 47166 89
all 52374
imp 831 89
all 52376
imp 52377 89
= 293 470
imp 52379 89
all 52380
imp 52381 89
imp 52382 89
imp 459 52383
imp 52384 89
imp 52385 89
all 52386
imp 52387 89
all 52388
spec 487 283 4030
spec 52389 132 52390
spec 52378 5 52391
= 174 938
imp 52393 89
all 52394
imp 52395 89
imp 49669 52078
imp 52396 52397
all 52398
all 52399
imp 52400 89
all 52401
imp 52402 89
= 174 50806
imp 52404 89
all 52405
imp 52406 89
+ 50811 17
= 5 52408
imp 52409 89
all 52410
imp 52411 89
imp 52412 89
imp 52407 52413
imp 52414 89
imp 52189 52078
imp 816 52416
all 52417
all 52418
imp 52419 89
imp 52415 52420
imp 52421 89
imp 52422 89
all 52423
= 59 260
imp 52425 89
all 52426
imp 52427 89
imp 51884 52428
imp 382 52429
all 52430
* 709 260
s 52432
= 174 52433
imp 52434 89
all 52435
imp 52436 89
* 1 52433
+ 52438 17
= 5 52439
imp 52440 89
all 52441
imp 52442 89
imp 52443 89
imp 52437 52444
imp 52445 89
= 260 856
imp 52447 89
all 52448
imp 52449 89
imp 52450 89
imp 854 52451
imp 52452 89
= 117 856
imp 52454 89
all 52455
imp 52456 89
imp 52457 89
imp 854 52458
imp 52459 89
imp 52453 52460
imp 16143 52461
all 52462
all 52463
imp 52464 89
imp 52446 52465
imp 52466 89
imp 52467 89
all 52468
imp 52469 89
imp 51884 52470
imp 52431 52471
imp 3491 52472
= 59 267
imp 52474 89
all 52475
imp 52476 89
imp 417 52477
imp 382 52478
all 52479
= 5 50142
imp 52481 89
all 52482
imp 52483 89
imp 52484 89
imp 50140 52485
imp 52486 89
= 267 49662
imp 52488 89
all 52489
imp 52490 89
imp 52491 89
imp 49660 52492
imp 52493 89
= 117 49662
imp 52495 89
all 52496
imp 52497 89
imp 52498 89
imp 49660 52499
imp 52500 89
imp 52494 52501
imp 659 52502
all 52503
all 52504
imp 52505 89
imp 52487 52506
imp 52507 89
imp 52508 89
all 52509
imp 52510 89
imp 42483 52511
imp 52480 52512
imp 16026 52513
all 52514
= 295 667
imp 52516 89
all 52517
imp 52518 89
imp 52519 89
imp 665 52520
imp 52521 89
imp 52522 681
imp 659 52523
all 52524
all 52525
imp 52526 89
imp 655 52527
imp 52528 89
imp 52529 89
all 52530
imp 52531 89
imp 417 52532
imp 648 52533
imp 641 52534
all 52535
all 52536
spec 697 5 4030
spec 52537 117 52538
spec 52515 17 52539
spec 52473 1 52540
mp 511 52541 4030
= 8 267
imp 52543 89
all 52544
imp 52545 89
imp 52546 52428
imp 382 52547
spec 52548 1 4030
mp 382 52549 4030
= 133 260
imp 52551 89
all 52552
imp 52553 89
= 25 283
imp 52555 89
all 52556
imp 52557 89
imp 28779 113
imp 52558 52559
spec 129 117 45190
spec 52560 283 52561
mp 515 52562 4030
mp 52554 52563 4030
mp 42483 52550 52564
intro 52565
intro 52566
gen 52567
mp 522 52542 52568
= 25 295
imp 52570 89
all 52571
imp 52572 89
imp 18418 113
imp 52573 52574
spec 129 260 45190
spec 52575 117 52576
= 8 295
imp 52578 89
all 52579
imp 52580 89
imp 47958 52581
imp 863 15241
all 52583
imp 51675 10421
all 52585
all 52586
spec 702 260 4030
spec 52587 283 52588
spec 52584 17 52589
spec 52582 1 52590
mp 47166 52591 4030
mp 52546 52577 52592
mp 25512 52593 4030
mp 515 52569 52594
= 174 940
imp 52596 89
all 52597
imp 52598 89
imp 50647 52460
imp 52599 52600
all 52601
all 52602
imp 52603 89
all 52604
imp 52605 89
spec 52604 1 4030
imp 30367 89
= 260 48273
imp 52609 89
all 52610
imp 52611 89
imp 52612 89
imp 48272 52613
imp 52614 89
= 132 48273
imp 52616 89
all 52617
imp 52618 89
imp 52619 89
imp 48272 52620
imp 52621 89
imp 52615 52622
imp 31355 52623
= 283 49662
imp 52625 89
all 52626
imp 52627 89
imp 52628 89
imp 49660 52629
imp 52630 89
imp 52494 52631
imp 17522 52632
all 52633
spec 52634 5 4030
spec 52624 1 52635
mp 816 52636 4030
= 7 47628
imp 52638 89
all 52639
imp 52640 89
+ 47633 5
= 896 52642
imp 52643 89
all 52644
imp 52645 89
imp 52646 89
imp 52641 52647
imp 52648 89
imp 52649 52615
imp 31355 52650
imp 50685 52494
imp 17522 52652
all 52653
spec 52654 5 4030
spec 52651 1 52655
mp 816 52656 4030
mp 49669 52657 4030
mp 52189 52637 52658
intro 52659
= 25 260
imp 52661 89
all 52662
imp 52663 89
imp 1517 1665
imp 126 52665
spec 215 5 4030
spec 52666 283 52667
= 255 6
imp 52669 89
all 52670
imp 52671 89
imp 52672 126
spec 405 5 4030
spec 52673 283 52674
mp 52396 52675 4030
mp 52664 52668 52676
mp 52608 52677 4030
mp 816 52660 52678
mp 52078 4030 52679
intro 52680
* 6 295
s 52682
= 174 52683
imp 52684 89
all 52685
imp 52686 89
* 1 52683
+ 52688 17
= 132 52689
imp 52690 89
all 52691
imp 52692 89
imp 52693 89
imp 52687 52694
imp 52695 89
subst 1119 5 283 4030 18906
* 938 293
s 52698
= 7 52699
imp 52700 89
all 52701
imp 52702 89
* 1 52699
+ 52704 5
= 889 52705
imp 52706 89
all 52707
imp 52708 89
imp 52709 89
imp 52703 52710
imp 52711 89
* 940 295
s 52713
= 7 52714
imp 52715 89
all 52716
imp 52717 89
* 1 52714
+ 52719 5
= 132 52720
imp 52721 89
all 52722
imp 52723 89
imp 52724 89
imp 52718 52725
imp 52726 89
= 708 52699
imp 52728 89
all 52729
imp 52730 89
+ 52704 132
= 889 52732
imp 52733 89
all 52734
imp 52735 89
imp 52736 89
imp 52731 52737
imp 52738 89
* 940 889
s 52740
= 956 52741
imp 52742 89
all 52743
imp 52744 89
* 1 52741
+ 52746 283
= 896 52747
imp 52748 89
all 52749
imp 52750 89
imp 52751 89
imp 52745 52752
imp 52753 89
= 7 52741
imp 52755 89
all 52756
imp 52757 89
+ 52746 5
= 896 52759
imp 52760 89
all 52761
imp 52762 89
imp 52763 89
imp 52758 52764
imp 52765 89
imp 52766 17931
imp 52754 52767
* 1464 896
s 52769
= 174 52770
imp 52771 89
all 52772
imp 52773 89
* 1 52770
+ 52775 17
= 894 52776
imp 52777 89
all 52778
imp 52779 89
imp 52780 89
imp 52774 52781
imp 52782 89
= 7 52770
imp 52784 89
all 52785
imp 52786 89
+ 52775 5
= 894 52788
imp 52789 89
all 52790
imp 52791 89
imp 52792 89
imp 52787 52793
imp 52794 89
imp 52795 109
imp 52783 52796
all 52797
* 254 894
s 52799
= 174 52800
imp 52801 89
all 52802
imp 52803 89
* 1 52800
+ 52805 17
= 1206 52806
imp 52807 89
all 52808
imp 52809 89
imp 52810 89
imp 52804 52811
imp 52812 89
= 7 52800
imp 52814 89
all 52815
imp 52816 89
+ 52805 5
= 1206 52818
imp 52819 89
all 52820
imp 52821 89
imp 52822 89
imp 52817 52823
imp 52824 89
imp 52825 109
imp 52813 52826
all 52827
all 52828
= 1204 610
imp 52830 89
all 52831
imp 52832 89
imp 52833 89
imp 609 52834
imp 52835 89
= 1204 285
imp 52837 89
all 52838
imp 52839 89
imp 52840 89
imp 282 52841
imp 52842 89
imp 52843 109
imp 52836 52844
all 52845
all 52846
all 52847
spec 764 293 4030
spec 52848 295 52849
spec 52829 283 52850
spec 52798 117 52851
spec 52768 1 52852
mp 52739 52853 4030
mp 52712 52854 4030
subst 52727 117 1 52855 4030
intro 52856
* 6 889
s 52858
= 174 52859
imp 52860 89
all 52861
imp 52862 89
* 1 52859
+ 52864 17
= 896 52865
imp 52866 89
all 52867
imp 52868 89
imp 52869 89
imp 52863 52870
imp 52871 89
subst 15859 283 5 52697 18358
subst 52872 5 283 52873 4030
mp 52712 52857 52874
subst 52696 283 5 52697 52875
mp 52078 4030 52876
intro 52877
mp 52608 52681 52878
intro 52879
dne 52880
intro 52881
intro 52882
gen 52883
gen 52884
mp 52400 52607 52885
intro 52886
intro 52887
mp 52419 4030 4030
intro 52889
intro 52890
mp 52421 4030 52891
intro 52892
dne 52893
mp 52419 52888 52894
intro 52895
mp 52415 4030 4030
intro 52897
intro 52898
mp 52421 4030 52899
intro 52900
dne 52901
mp 52415 52896 52902
intro 52903
mp 52422 52904 4030
mp 52606 4030 52905
intro 52906
gen 52907
mp 52424 52595 52908
intro 52909
dne 52910
mp 52403 4030 52911
intro 52912
gen 52913
mp 52375 52392 52914
intro 52915
dne 52916
mp 52373 4030 52917
intro 52918
gen 52919
mp 52296 52362 52920
intro 52921
dne 52922
intro 52923
spec 45189 17 45191
mp 107 52925 45193
mp 574 52926 4030
mp 417 52924 52927
intro 52928
intro 52929
gen 52930
mp 52315 52361 52931
mp 52299 52302 52932
intro 52933
intro 52934
intro 52935
gen 52936
gen 52937
gen 52938
gen 52939
mp 798 52290 52940
intro 52941
+ 618 5
= 52943 283
imp 52944 89
all 52945
imp 52946 89
imp 52947 89
imp 282 52948
imp 52949 89
+ 618 17
= 52951 283
imp 52952 89
all 52953
imp 52954 89
imp 52955 89
imp 609 52956
imp 52957 89
= 255 50806
imp 52959 89
all 52960
imp 52961 89
* 50806 1
+ 52963 117
= 52964 260
imp 52965 89
all 52966
imp 52967 89
imp 52968 89
imp 52962 52969
imp 52970 89
+ 52963 5
= 52972 260
imp 52973 89
all 52974
imp 52975 89
imp 52976 89
imp 50810 52977
imp 52978 89
imp 52979 1516
imp 52971 52980
* 52433 1
+ 52982 17
= 52983 267
imp 52984 89
all 52985
imp 52986 89
imp 52987 89
imp 52437 52988
imp 52989 89
= 7 52433
imp 52991 89
all 52992
imp 52993 89
+ 52982 5
= 52995 267
imp 52996 89
all 52997
imp 52998 89
imp 52999 89
imp 52994 53000
imp 53001 89
imp 53002 109
imp 52990 53003
all 53004
= 733 295
imp 53006 89
all 53007
imp 53008 89
imp 53009 89
imp 732 53010
imp 53011 89
= 441 295
imp 53013 89
all 53014
imp 53015 89
imp 53016 89
imp 439 53017
imp 53018 89
imp 53019 109
imp 53012 53020
all 53021
all 53022
spec 752 132 4030
spec 53023 454 53024
spec 53005 5 53025
spec 52981 1 53026
imp 50819 52979
* 661 1
+ 53029 5
= 53030 267
imp 53031 89
all 53032
imp 53033 89
imp 53034 89
imp 665 53035
imp 53036 89
imp 674 53037
all 53038
= 295 470
imp 53040 89
all 53041
imp 53042 89
imp 53043 89
imp 459 53044
imp 53045 89
= 461 295
imp 53047 89
all 53048
imp 53049 89
imp 53050 89
imp 459 53051
imp 53052 89
imp 53046 53053
all 53054
all 53055
spec 757 132 4030
spec 53056 117 53057
spec 53039 17 53058
spec 53028 5 53059
mp 617 53060 4030
mp 52958 53027 53061
spec 53028 1 53059
mp 292 53063 4030
mp 52950 53062 53064
intro 53065
intro 53066
gen 53067
gen 53068
gen 53069
gen 53070
gen 53071
mp 765 52942 53072
intro 53073
mp 459 4030 4030
intro 53075
intro 53076
mp 476 4030 53077
intro 53078
dne 53079
mp 459 4030 53080
mp 474 4030 4030
intro 53082
intro 53083
mp 476 4030 53084
intro 53085
dne 53086
spec 52953 1 4030
* 278 5
+ 53089 17
= 53090 1
subst 3386 132 470 4030 23411
= 53090 42
= 618 284
spec 66 455 4030
spec 53094 1 53095
refl 461
law 53097
subst 53093 460 469 53096 53098
subst 53091 470 132 53092 53099
mp 462 53088 53100
intro 53101
mp 52955 4030 53102
intro 53103
gen 53104
mp 473 53087 53105
intro 53106
dne 53107
mp 465 53081 53108
intro 53109
intro 53110
gen 53111
gen 53112
gen 53113
gen 53114
mp 758 53074 53115
intro 53116
imp 719 89
all 53118
+ 714 17
= 715 53120
= 9009 7632
= 132 117
imp 53122 53123
spec 42600 17 42601
spec 53124 714 53125
* 709 17
+ 53127 132
= 53128 1
* 709 1
+ 53130 117
+ 53127 117
= 53131 53132
= 255 709
imp 53134 89
all 53135
imp 53136 89
= 708 938
imp 53138 89
all 53139
imp 53140 89
+ 12049 117
= 53142 260
+ 53130 132
= 53144 260
imp 53145 209
imp 53143 53146
imp 53141 53147
= 956 940
imp 53149 89
all 53150
imp 53151 89
+ 51952 132
= 53153 267
* 938 1
+ 53155 283
= 53156 267
imp 53157 209
imp 53154 53158
imp 53152 53159
all 53160
= 939 1464
imp 53162 89
all 53163
imp 53164 89
+ 957 283
= 53166 295
* 940 1
+ 53168 17
= 53169 295
imp 53170 209
imp 53167 53171
imp 53165 53172
all 53173
all 53174
= 708 1248
imp 53176 89
all 53177
imp 53178 89
+ 4864 117
= 53180 293
* 1464 1
+ 53182 17
= 53183 293
imp 53184 209
imp 53181 53185
imp 53179 53186
all 53187
all 53188
all 53189
all 42535
spec 727 283 4030
spec 53191 132 53192
spec 53190 17 53193
spec 53175 117 53194
spec 53161 1 53195
spec 53148 5 53196
mp 53137 53197 4030
mp 719 53198 4030
mp 716 53199 4030
mp 113 43249 53200
= 53128 260
= 53131 260
imp 53203 417
imp 53202 53204
imp 44617 53205
= 939 940
imp 53207 89
all 53208
imp 53209 89
+ 51952 283
= 53211 267
+ 53155 132
= 53213 267
imp 53214 209
imp 53212 53215
imp 53210 53216
all 53217
+ 957 260
= 53219 295
imp 53220 53171
imp 45074 53221
all 53222
all 53223
spec 53190 117 53193
spec 53224 17 53225
spec 53218 5 53226
spec 53206 1 53227
mp 713 53228 4030
mp 716 53229 4030
mp 719 53230 4030
mp 209 53201 53231
subst 1119 5 1 53232 18906
subst 18795 1 5 53233 18804
refl 53120
law 53235
subst 53133 5 1 53234 53236
= 1 53142
refl 718
law 53239
subst 53238 718 283 4030 53240
subst 17740 718 53120 53237 53241
subst 53129 283 53120 53242 4030
mp 53121 53126 53243
mp 18815 4030 53244
intro 53245
gen 53246
mp 53119 4030 53247
intro 53248
dne 53249
mp 37 4030 53250
intro 53251
gen 53252
mp 736 4030 53253
intro 53254
dne 53255
intro 53256
mp 744 4030 4030
intro 53258
intro 53259
mp 746 4030 53260
intro 53261
dne 53262
mp 744 53257 53263
intro 53264
mp 439 4030 4030
intro 53266
intro 53267
mp 746 4030 53268
intro 53269
dne 53270
mp 439 53265 53271
intro 53272
mp 747 53273 4030
intro 53274
mp 737 4030 4030
intro 53276
intro 53277
mp 739 4030 53278
intro 53279
dne 53280
mp 737 53275 53281
intro 53282
intro 48871
intro 53284
mp 739 4030 53285
intro 53286
dne 53287
mp 732 53283 53288
intro 53289
mp 740 53290 4030
intro 53291
intro 53292
gen 53293
gen 53294
gen 53295
gen 53296
mp 753 53117 53297
intro 53298
s 53128
+ 53300 1
= 53301 53128
imp 53302 89
all 53303
imp 53304 89
spec 186 715 4030
+ 53142 1
= 53307 53128
imp 53308 89
all 53309
imp 53310 89
= 53301 53142
imp 53312 89
all 53313
imp 53314 89
* 938 117
+ 53316 283
s 53317
+ 53318 1
* 938 17
+ 53320 132
= 53319 53321
imp 53322 89
all 53323
imp 53324 89
+ 53321 1
= 53326 5
imp 53327 89
all 53328
imp 53329 89
= 53319 5
imp 53331 89
all 53332
imp 53333 89
imp 53330 53334
imp 53325 53335
* 940 132
+ 53337 260
s 53338
+ 53339 1
= 53340 17
imp 53341 89
all 53342
imp 53343 89
= 53340 5
imp 53345 89
all 53346
imp 53347 89
imp 113 53348
imp 53344 53349
all 53350
s 715
spec 130 53352 4030
spec 53351 718 53353
spec 53336 715 53354
+ 53127 709
+ 53356 1
= 53357 53142
imp 53358 89
all 53359
imp 53360 89
= 53301 53356
imp 53362 89
all 53363
imp 53364 89
+ 53316 938
= 53319 53366
imp 53367 89
all 53368
imp 53369 89
+ 53366 1
= 53371 5
imp 53372 89
all 53373
imp 53374 89
imp 53375 53334
imp 53370 53376
+ 714 707
spec 53351 53378 53353
spec 53377 718 53379
+ 53127 707
+ 53381 1
= 53382 53356
imp 53383 89
all 53384
imp 53385 89
= 53301 53381
imp 53387 89
all 53388
imp 53389 89
+ 53316 709
= 53319 53391
imp 53392 89
all 53393
imp 53394 89
+ 53391 1
= 53396 5
imp 53397 89
all 53398
imp 53399 89
imp 53400 53334
imp 53395 53401
+ 714 254
spec 53351 53403 53353
spec 53402 53378 53404
= 53352 53403
= 53300 1
imp 53407 53334
spec 115 53352 4030
spec 53408 53403 53409
= 1 53381
addS 714 117
law 53412
refl 53403
law 53414
subst 53411 53403 53352 53413 53415
mp 53406 53410 53416
mp 53390 53405 53417
+ 53127 1
= 53419 53127
imp 53420 89
all 53421
imp 53422 89
+ 53316 1
= 53424 53316
imp 53425 89
all 53426
imp 53427 89
+ 53316 5
= 53396 53429
imp 53430 89
all 53431
imp 53432 89
imp 18137 53433
imp 53428 53434
+ 53337 1
= 53436 53337
imp 53437 89
all 53438
imp 53439 89
+ 53337 17
+ 53441 1
+ 53337 5
= 53442 53443
imp 53444 89
all 53445
imp 53446 89
imp 113 53447
imp 53440 53448
all 53449
* 1464 283
+ 53451 1
= 53452 117
imp 53453 89
all 53454
imp 53455 89
+ 53451 17
+ 53457 1
= 53458 140
imp 53459 89
all 53460
imp 53461 89
imp 113 53462
imp 53456 53463
all 53464
all 53465
spec 149 714 4030
spec 53466 714 53467
spec 53450 254 53468
spec 53435 707 53469
spec 97 714 4030
mp 53423 53470 53471
mp 713 53472 4030
mp 53386 53418 53473
mp 53365 53380 53474
+ 12049 1
= 53476 53142
imp 53477 89
all 53478
imp 53479 89
= 53357 12049
imp 53481 89
all 53482
imp 53483 89
= 53371 53320
imp 53485 89
all 53486
imp 53487 89
+ 53320 1
= 53489 5
imp 53490 89
all 53491
imp 53492 89
imp 53493 53375
imp 53488 53494
+ 53337 940
+ 53496 1
= 53497 17
imp 53498 89
all 53499
imp 53500 89
= 53497 5
imp 53502 89
all 53503
imp 53504 89
imp 113 53505
imp 53501 53506
all 53507
spec 130 53378 4030
spec 53508 717 53509
spec 53495 718 53510
* 709 173
+ 53512 1
= 53513 12049
imp 53514 89
all 53515
imp 53516 89
= 53357 53512
imp 53518 89
all 53519
imp 53520 89
* 938 254
= 53371 53522
imp 53523 89
all 53524
imp 53525 89
+ 53522 1
= 53527 5
imp 53528 89
all 53529
imp 53530 89
imp 53531 53375
imp 53526 53532
* 707 6
spec 53508 53534 53509
spec 53533 717 53535
= 53378 53534
= 53356 1
imp 53538 53375
spec 115 53378 4030
spec 53539 53534 53540
= 1 53512
mulS 707 5
law 53543
refl 53534
law 53545
subst 53542 53534 53378 53544 53546
mp 53537 53541 53547
mp 53521 53536 53548
= 956 709
imp 53550 89
all 53551
imp 53552 89
= 939 938
imp 53554 89
all 53555
imp 53556 89
= 53527 51952
imp 53558 89
all 53559
imp 53560 89
imp 1665 53561
imp 53557 53562
= 1478 940
imp 53564 89
all 53565
imp 53566 89
* 940 17
+ 53568 1
= 53569 957
imp 53570 89
all 53571
imp 53572 89
imp 113 53573
imp 53567 53574
all 53575
* 1464 17
+ 53577 1
= 53578 153
imp 53579 89
all 53580
imp 53581 89
imp 113 53582
imp 22292 53583
all 53584
all 53585
spec 162 707 4030
spec 53586 707 53587
spec 53576 6 53588
spec 53563 1 53589
spec 97 707 4030
mp 53553 53590 53591
mp 191 53592 4030
mp 53517 53549 53593
mp 53484 53511 53594
= 718 718
spec 53478 17 4030
mp 53596 53597 53240
intro 53598
mp 53480 53595 53599
mp 53361 53475 53600
mp 53315 53355 53601
= 718 715
= 53142 1
imp 53604 53330
spec 115 718 4030
spec 53605 715 53606
= 1 53128
refl 715
law 53609
subst 53608 715 283 4030 53610
subst 53604 283 715 53611 4030
mp 53603 53607 53612
mp 53311 53602 53613
mp 53305 53306 53614
intro 53615
mp 191 53616 31340
intro 53617
dne 53618
intro 53619
intro 53620
intro 53621
gen 53622
gen 53623
gen 53624
gen 53625
gen 53626
gen 53627
mp 728 53299 53628
intro 53629
imp 18795 89
spec 215 1 4030
spec 214 5 53632
mp 209 53633 44282
spec 29385 1 29386
subst 18795 1 5 4030 18804
mp 109 53635 53636
mp 113 4030 53637
intro 53638
mp 53631 53634 53639
intro 53640
gen 53641
gen 53642
mp 706 53630 53643
intro 53644
+ 5 469
= 53646 132
spec 52556 469 4030
* 5 278
+ 17 53649
= 53650 1
spec 14423 469 14424
subst 53651 470 132 53092 53652
mp 53647 53648 53653
intro 53654
mp 52558 4030 53655
intro 53656
gen 53657
mp 473 53087 53658
intro 53659
dne 53660
intro 53661
gen 53662
gen 53663
gen 53664
gen 53665
mp 703 53645 53666
intro 53667
* 51431 1
* 50806 17
s 53670
= 53669 53671
imp 53672 89
all 53673
imp 53674 89
imp 1874 53675
all 53676
imp 53677 89
all 53678
imp 209 519
imp 382 53680
all 53681
* 6 260
s 53683
* 53684 1
* 262 17
s 53686
= 53685 53687
imp 53688 89
all 53689
imp 53690 89
imp 574 53691
all 53692
imp 53693 89
all 53694
imp 53695 89
imp 53682 53696
imp 511 53697
spec 591 17 4030
spec 53698 5 53699
mp 641 53700 4030
mp 648 53701 4030
+ 50811 117
= 5 53703
imp 53704 89
all 53705
imp 53706 89
imp 53707 89
imp 52962 53708
imp 53709 89
imp 831 52078
imp 816 53711
all 53712
all 53713
imp 53714 89
imp 53710 53715
imp 53716 89
imp 53717 89
all 53718
imp 53719 89
s 53089
* 277 283
+ 53722 17
* 53721 53723
+ 283 53724
= 53725 610
imp 53726 89
all 53727
imp 53728 89
imp 53729 89
imp 609 53730
imp 53731 89
* 52433 117
s 53733
* 52432 267
+ 53735 132
* 53734 53736
+ 267 53737
= 53738 667
imp 53739 89
all 53740
imp 53741 89
imp 53742 89
imp 665 53743
imp 53744 89
imp 674 53745
imp 659 53746
all 53747
all 53748
imp 53749 89
imp 53732 53750
imp 53751 89
s 460
* 454 132
+ 53754 5
* 53753 53755
+ 132 53756
spec 53718 53757 4030
= 25 277
imp 53759 89
all 53760
imp 53761 89
imp 126 52672
spec 180 5 4030
spec 53763 454 53764
= 133 277
imp 53766 89
all 53767
imp 53768 89
= 25 132
imp 53770 89
all 53771
imp 53772 89
imp 28779 126
imp 42479 53774
spec 43408 117 43409
spec 53775 454 53776
mp 53773 53777 4030
+ 36236 1
= 53779 277
imp 53780 89
all 53781
imp 53782 89
= 133 36236
imp 53784 89
all 53785
imp 53786 89
= 4285 14406
imp 53788 89
all 53789
imp 53790 89
+ 14406 1
= 53792 5
imp 53793 89
all 53794
imp 53795 89
imp 53796 28779
imp 53791 53797
spec 30709 223 30710
spec 53798 454 53799
= 117 223
spec 31085 223 31086
= 1 36236
refl 223
law 53804
subst 53803 223 117 36480 53805
mp 53801 53802 53806
mp 53787 53800 53807
= 53792 714
imp 53809 89
all 53810
imp 53811 89
imp 28779 53812
imp 41952 53813
= 238 709
imp 53815 89
all 53816
imp 53817 89
= 7439 12049
imp 53819 89
all 53820
imp 53821 89
imp 113 53822
imp 53818 53823
all 53824
spec 7454 173 7455
spec 53825 117 53826
spec 53814 117 53827
spec 373 17 4030
mp 41948 53828 53829
mp 28775 53830 28801
mp 53783 53808 53831
mp 53769 53778 53832
mp 53762 53765 53833
mp 609 4030 53834
* 1 53755
+ 53836 132
* 53837 455
+ 53838 5
= 53757 53839
spec 53727 53837 4030
s 618
* 53842 53723
+ 283 53843
* 1 53723
+ 53845 283
* 53846 278
+ 53847 17
= 53844 53848
s 52963
* 50805 260
+ 53851 5
* 53850 53852
+ 260 53853
* 1 53852
+ 53855 260
* 53856 50806
+ 53857 5
= 53854 53858
all 53859
s 52982
* 52432 17
+ 53862 5
* 53861 53863
+ 17 53864
* 1 53863
+ 53866 17
* 53867 52433
+ 53868 5
= 53865 53869
all 53870
all 53871
spec 604 454 4030
spec 53872 132 53873
spec 53860 5 53874
spec 53849 1 53875
mp 53840 53841 53876
intro 53877
mp 53729 53835 53878
intro 53879
mp 53732 4030 53880
= 53029 53737
imp 53882 89
all 53883
imp 53884 89
* 50136 1
= 53886 5
imp 53887 89
all 53888
imp 53889 89
= 19290 50142
imp 53891 89
all 53892
imp 53893 89
imp 53894 89
imp 50140 53895
imp 53896 89
imp 53890 53897
imp 50149 53898
+ 53851 117
* 53671 53900
= 174 51684
imp 53902 89
all 53903
imp 53904 89
+ 51689 17
= 293 53906
imp 53907 89
all 53908
imp 53909 89
imp 53910 89
imp 53905 53911
imp 53912 89
* 51684 1
= 53914 5
imp 53915 89
all 53916
imp 53917 89
= 19287 53906
imp 53919 89
all 53920
imp 53921 89
imp 53922 89
imp 53905 53923
imp 53924 89
imp 53918 53925
imp 53913 53926
all 53927
* 47733 1
= 53929 5
imp 53930 89
all 53931
imp 53932 89
= 12156 47739
imp 53934 89
all 53935
imp 53936 89
imp 53937 89
imp 47737 53938
imp 53939 89
imp 53933 53940
imp 47746 53941
all 53942
all 53943
+ 896 5
= 53945 610
imp 53946 89
all 53947
imp 53948 89
imp 53949 89
imp 609 53950
imp 53951 89
imp 622 53952
imp 51154 53953
all 53954
all 53955
all 53956
spec 636 260 4030
spec 53957 283 53958
spec 53944 5 53959
spec 53928 1 53960
spec 53899 53901 53961
mp 674 53962 4030
= 53029 53734
imp 53964 89
all 53965
imp 53966 89
* 938 267
s 53968
* 53969 132
s 53970
= 53886 53971
imp 53972 89
all 53973
imp 53974 89
* 53971 5
= 53886 53976
imp 53977 89
all 53978
imp 53979 89
imp 53975 53980
= 53914 17
imp 53982 89
all 53983
imp 53984 89
= 53914 69
imp 53986 89
all 53987
imp 53988 89
imp 53985 53989
all 53990
spec 402 51431 4030
spec 53991 53671 53992
spec 53981 53900 53993
* 51219 1
= 53995 53971
imp 53996 89
all 53997
imp 53998 89
imp 16043 53999
spec 54000 5 4030
mp 659 54001 4030
mp 53967 53994 54002
mp 53885 53963 54003
intro 54004
intro 54005
gen 54006
gen 54007
mp 53749 53881 54008
intro 54009
mp 53752 53758 54010
intro 54011
mp 53720 4030 54012
intro 54013
gen 54014
mp 53679 53702 54015
intro 54016
dne 54017
intro 54018
intro 54019
intro 54020
gen 54021
gen 54022
gen 54023
gen 54024
mp 698 53668 54025
intro 54026
mp 609 4030 4030
intro 54028
intro 54029
mp 616 4030 54030
intro 54031
dne 54032
mp 609 4030 54033
mp 614 4030 4030
intro 54035
intro 54036
mp 616 4030 54037
intro 54038
dne 54039
= 10545 53703
imp 54041 89
all 54042
imp 54043 89
= 52963 17
imp 54045 89
all 54046
+ 52438 132
= 10536 54048
imp 54049 89
all 54050
imp 54051 89
* 8 50806
+ 54053 117
= 10545 54054
spec 54050 8 4030
* 18 52433
+ 54057 132
= 7632 54058
* 5 50806
+ 54060 117
subst 15026 260 54061 4030 15344
* 17 52433
+ 54063 132
+ 54064 1
= 54065 54058
* 52433 5
= 1 54067
refl 52963
law 54069
subst 54068 52963 17 4030 54070
subst 1099 17 52963 54071 26588
+ 54064 54067
= 54073 1
* 1 34325
* 5 34325
+ 1448 117
+ 54076 54077
+ 5 54078
+ 13218 54079
+ 54075 54080
+ 1 54081
= 1 54058
= 54058 1
+ 54076 1448
+ 5 54085
+ 13218 54086
+ 54075 54087
+ 1 54088
+ 54089 117
* 5 35770
* 17 35770
+ 54092 3107
+ 17 54093
+ 1303 54094
+ 54091 54095
+ 5 54096
+ 54097 132
= 54098 1
+ 54088 117
+ 1 54100
+ 54096 132
+ 5 54102
= 54103 8
= 54102 1
+ 54087 117
+ 54075 54106
+ 54095 132
+ 54091 54108
+ 54091 1
= 54109 54110
= 54108 1
+ 54086 117
+ 13218 54113
+ 54094 132
+ 1303 54115
= 54116 41742
= 54115 1
+ 54085 117
+ 5 54119
+ 54093 132
+ 17 54121
= 54122 25
+ 54093 1
+ 54092 14299
= 54124 54125
* 260 267
* 117 54127
+ 54128 5
+ 54129 1
+ 54128 8
= 54130 54131
all 54132
spec 23 54076 4030
spec 54133 1448 54134
spec 54126 117 54135
refl 54120
law 54137
subst 54123 54119 54078 54136 54138
+ 54094 1
+ 17 54124
= 54140 54141
+ 117 8
= 164 54143
all 54144
spec 23 5 4030
spec 54145 54085 54146
spec 54142 117 54147
subst 54118 54120 54079 54139 54148
refl 54114
law 54150
subst 54117 54113 54079 54149 54151
+ 54095 1
+ 1303 54140
= 54153 54154
+ 13490 5
+ 54156 1
+ 13490 8
= 54157 54158
all 54159
spec 23 13218 4030
spec 54160 54086 54161
spec 54155 117 54162
subst 54112 54114 54080 54152 54163
refl 54107
law 54165
subst 54111 54106 54080 54164 54166
+ 54096 1
+ 54091 54153
= 54168 54169
* 17 54127
+ 54171 5
+ 54172 1
+ 54171 8
= 54173 54174
all 54175
spec 23 54075 4030
spec 54176 54087 54177
spec 54170 117 54178
subst 54105 54107 54081 54167 54179
refl 54101
law 54181
subst 54104 54100 54081 54180 54182
+ 54097 1
+ 5 54168
= 54184 54185
spec 23 1 4030
spec 22 54088 54187
spec 54186 117 54188
subst 54099 54101 54082 54183 54189
= 54058 9009
= 54057 1
+ 34325 283
+ 51 54193
* 13 54194
+ 35770 260
+ 51 54196
* 43327 54197
= 54198 1
+ 54075 13218
+ 1 54200
+ 54201 54086
+ 54091 1303
+ 5 54203
+ 54204 54094
= 54205 1
+ 54200 54086
+ 1 54207
+ 54203 54094
+ 5 54209
= 54210 8
+ 54203 1
+ 54091 41742
= 54212 54213
spec 54176 13218 54177
spec 54214 54086 54215
refl 54208
law 54217
subst 54211 54207 54088 54216 54218
+ 54204 1
+ 5 54212
= 54220 54221
spec 22 54200 54187
spec 54222 54086 54223
subst 54206 54208 54089 54219 54224
* 1 54194
* 5 54194
+ 54226 54227
* 5 54197
* 17 54197
+ 54229 54230
= 54231 1
+ 54201 54227
+ 54204 54230
= 54234 54220
= 54230 1
* 5 54193
+ 32299 54237
* 17 54196
+ 41031 54239
= 54240 1
+ 5 54237
+ 17 54239
= 54243 25
+ 35770 1
* 17 54245
+ 54092 70
= 54246 54247
spec 40205 34325 40206
spec 54248 283 54249
refl 54242
law 54251
subst 54244 54237 54085 54250 54252
+ 1 54239
= 54240 54254
refl 54238
law 54256
subst 54255 32299 5 46392 54257
subst 54241 54242 54086 54253 54258
spec 46404 54193 46405
subst 54236 54238 54086 54259 54260
refl 54233
law 54262
subst 54235 54227 54086 54261 54263
+ 1 54230
= 54231 54265
= 54229 1
* 1 54193
+ 52 54268
* 5 54196
+ 32299 54270
= 54271 1
+ 1 54268
+ 5 54270
= 54274 8
* 5 54245
+ 54091 59
= 54276 54277
spec 74 1 4030
spec 73 34325 54279
spec 54278 283 54280
refl 54273
law 54282
subst 54275 54268 54200 54281 54283
+ 1 54270
= 54271 54285
refl 54269
law 54287
subst 54286 52 1 32304 54288
subst 54272 54273 54201 54284 54289
* 5 238
+ 32299 59
= 54291 54292
spec 73 51 54279
spec 54293 54193 54294
subst 54267 54269 54201 54290 54295
refl 54228
law 54297
subst 54266 54226 54201 54296 54298
subst 54232 54233 54202 54264 54299
* 43327 1
+ 59 70
= 54301 54302
spec 80 1 4030
spec 79 5 54304
spec 54303 54194 54305
subst 54199 54228 54202 54300 54306
subst 54199 54202 54089 54225 54307
* 13 50806
* 43327 52433
= 54310 54301
= 52433 1
+ 54193 51
+ 54196 51
= 54314 1
+ 51 283
+ 34325 54316
+ 35770 238
+ 51 54245
= 54318 54319
+ 54127 8
+ 54127 1
+ 5 54322
= 54321 54323
all 54324
spec 34 34325 4030
spec 54325 51 54326
spec 54320 283 54327
+ 34325 2184
+ 35770 28988
= 54330 54245
spec 12315 51 12316
refl 54329
law 54333
subst 54331 2184 54316 54332 54334
+ 54196 1
+ 35770 2951
= 54336 54337
+ 54127 5
+ 54339 1
= 54340 54321
all 54341
spec 23 34325 4030
spec 54342 283 54343
spec 54338 51 54344
subst 54315 54329 54317 54335 54345
subst 54315 54317 54194 54328 54346
s 54193
= 1 54314
+ 54193 0
s 54350
+ 54196 0
s 54352
= 54353 198
add0 54193
law 54355
refl 54351
law 54357
subst 54354 54350 54193 54356 54358
addS 54193 0
law 54360
subst 54315 54351 54348 54359 54361
refl 54313
law 54363
subst 54349 54313 54348 54362 54364
= 52433 198
= 52432 1
+ 51 132
* 54368 283
* 54316 260
= 54370 1
+ 283 34325
spec 12315 34325 12316
+ 14406 34325
+ 14408 35770
+ 1 35770
= 54375 54376
refl 54374
law 54378
subst 54377 14406 283 14411 54379
* 54316 1
+ 55 1304
= 54381 54382
spec 4405 132 4406
spec 54383 283 54384
subst 54371 54374 54372 54380 54385
subst 54371 54372 54193 54373 54386
= 52432 1307
= 709 1
spec 35242 51 35243
= 1 2184
= 2184 1
s 43725
s 36935
= 54394 198
add0 132
law 54396
refl 54393
law 54398
subst 54395 43725 132 54397 54399
addS 132 0
law 54401
subst 54392 54393 707 54400 54402
refl 46174
law 54404
subst 54391 46174 707 54403 54405
subst 54389 46174 54368 54390 54406
refl 50805
law 54408
subst 54388 707 54368 54407 54409
subst 54367 54369 54193 54387 54410
refl 50806
law 54412
subst 54366 50805 54193 54411 54413
subst 54312 54348 54313 54365 54414
subst 54312 54313 54194 54347 54415
refl 54309
law 54417
subst 54311 50806 54194 54416 54418
= 54057 52438
refl 54053
law 54421
subst 54420 8 13 44059 54422
subst 54192 54309 54195 54419 54423
subst 54192 54195 54089 54308 54424
refl 54054
law 54426
subst 54191 54053 54089 54425 54427
subst 54084 54090 54082 54190 54428
subst 54083 54054 54082 54429 54427
+ 54079 54201
+ 3107 132
+ 54092 54432
+ 17 54433
+ 54434 54204
= 54435 1
+ 13218 54078
+ 54075 54437
+ 1 54438
+ 5 54439
+ 1303 54433
+ 54091 54441
+ 5 54442
+ 17 54443
= 54444 1
+ 5 54438
+ 1 54446
+ 17 54442
+ 5 54448
= 54449 8
= 54448 1
+ 5 54437
+ 54075 54452
+ 17 54441
+ 54091 54454
= 54455 54110
+ 17 41742
+ 1303 25
= 54457 54458
+ 5 118
= 54143 54460
all 54461
spec 34 5 4030
spec 54462 13218 54463
spec 54459 54078 54464
refl 54453
law 54466
subst 54456 54452 54080 54465 54467
+ 17 54110
+ 54091 25
= 54469 54470
spec 54462 54075 54463
spec 54471 54437 54472
subst 54451 54453 54081 54468 54473
refl 54447
law 54475
subst 54450 54446 54081 54474 54476
spec 54462 1 54463
spec 32 54438 54478
subst 54445 54447 54082 54477 54479
+ 54078 54201
+ 5 54481
+ 54433 54204
+ 17 54483
= 54484 25
= 54483 1
+ 13218 54077
+ 54075 54487
+ 1 54488
+ 54076 54489
+ 1303 54432
+ 54091 54491
+ 5 54492
+ 54092 54493
= 54494 1
+ 54076 54488
+ 1 54496
+ 54092 54492
+ 5 54498
= 54499 8
= 54498 1
+ 54076 54487
+ 54075 54502
+ 54092 54491
+ 54091 54504
= 54505 54110
+ 54092 41742
+ 54092 1
+ 1303 54508
= 54507 54509
+ 54128 1
+ 5 54511
= 54131 54512
all 54513
spec 34 54076 4030
spec 54514 13218 54515
spec 54510 54077 54516
refl 54503
law 54518
subst 54506 54502 54437 54517 54519
+ 54092 54110
+ 54091 54508
= 54521 54522
spec 54514 54075 54515
spec 54523 54487 54524
subst 54501 54503 54438 54520 54525
refl 54497
law 54527
subst 54500 54496 54438 54526 54528
+ 54092 8
+ 5 54508
= 54530 54531
spec 54514 1 54515
spec 54532 54488 54533
subst 54495 54497 54439 54529 54534
+ 54077 54201
+ 54076 54536
+ 54432 54204
+ 54092 54538
= 54539 54508
= 54538 1
+ 54075 41740
+ 1 54542
+ 1448 54543
+ 1303 132
+ 54091 54545
+ 5 54546
+ 3107 54547
= 54548 1
+ 1448 54542
+ 1 54550
+ 3107 54546
+ 5 54552
= 54553 8
= 54552 1
+ 1448 41740
+ 54075 54556
+ 3107 54545
+ 54091 54558
= 54559 54110
+ 3107 41742
+ 1303 14299
= 54561 54562
spec 14366 13218 14367
spec 54563 117 54564
refl 54557
law 54566
subst 54560 54556 54487 54565 54567
+ 3107 54110
+ 54091 14299
= 54569 54570
spec 14366 54075 14367
spec 54571 41740 54572
subst 54555 54557 54488 54568 54573
refl 54551
law 54575
subst 54554 54550 54488 54574 54576
+ 3107 8
+ 5 14299
= 54578 54579
spec 14366 1 14367
spec 54580 54542 54581
subst 54549 54551 54489 54577 54582
+ 117 54201
+ 1448 54584
+ 132 54204
+ 3107 54586
= 54587 14299
= 54586 1
+ 117 54200
+ 1 54590
+ 132 54203
+ 5 54592
= 54593 8
= 54592 1
+ 54075 41750
+ 54091 32756
= 54597 54110
refl 54596
law 54599
subst 54598 41750 41740 41751 54600
+ 132 54110
+ 54091 133
= 54602 54603
+ 283 8
+ 5 4285
= 54605 54606
all 54607
spec 34 117 4030
spec 54608 54075 54609
spec 54604 13218 54610
subst 54595 54596 54542 54601 54611
refl 54591
law 54613
subst 54594 54590 54542 54612 54614
spec 54608 1 54609
spec 40891 54200 54616
subst 54589 54591 54543 54615 54617
refl 54585
law 54619
subst 54588 54584 54543 54618 54620
+ 54432 1
+ 3107 133
= 54622 54623
spec 14385 117 14386
spec 54624 54201 54625
subst 54541 54585 54544 54621 54626
subst 54541 54544 54489 54583 54627
refl 54537
law 54629
subst 54540 54536 54489 54628 54630
+ 54433 1
+ 54092 54622
= 54632 54633
spec 54133 54077 54134
spec 54634 54201 54635
subst 54486 54537 54490 54631 54636
subst 54486 54490 54439 54535 54637
refl 54482
law 54639
subst 54485 54481 54439 54638 54640
+ 54434 1
+ 17 54632
= 54642 54643
spec 54145 54078 54146
spec 54644 54201 54645
subst 54436 54482 54440 54641 54646
subst 54436 54440 54082 54480 54647
+ 54079 52963
+ 54434 54067
= 54650 54642
= 54067 1
* 54194 1
* 54197 5
= 54654 1
* 54193 1
+ 55 54656
* 54196 5
+ 239 54658
= 54659 1
+ 1 54656
+ 5 54658
= 54662 8
= 54658 1
+ 34326 1304
* 35770 5
+ 54666 3517
= 54667 1
+ 54075 1304
+ 54091 3517
= 54670 54110
refl 54669
law 54672
subst 54671 1304 13218 41753 54673
= 54667 41788
= 54666 1
* 132 13218
* 283 1303
= 54678 1
* 33345 283
* 1448 1
* 5 1304
= 54681 54682
spec 85 132 14336
spec 54683 283 54684
* 1775 283
* 1749 260
= 54687 1307
spec 34334 1 34335
refl 54686
law 54690
subst 54688 1775 33345 54689 54691
= 1 54687
spec 34347 1 34348
spec 34301 283 54694
subst 54693 54686 54677 54695 54691
subst 54679 54686 54680 54692 54696
subst 54679 54680 54075 54685 54697
* 283 3517
= 54699 1304
refl 34327
law 54701
subst 54700 1304 13218 41753 54702
* 35770 1
* 283 3519
= 54704 54705
spec 34347 283 34348
spec 54706 1 54707
subst 54676 34327 54677 54703 54708
subst 54676 54677 54075 54698 54709
refl 54665
law 54711
subst 54675 34326 54075 54710 54712
subst 54668 54669 54200 54674 54713
* 54196 1
+ 54704 3519
= 54715 54716
* 54339 1
* 54127 1
+ 54719 59
= 54718 54720
all 54721
spec 80 34325 4030
spec 54722 283 54723
spec 54717 1 54724
subst 54664 54665 54200 54714 54725
refl 54661
law 54727
subst 54663 54656 54200 54726 54728
+ 1 54658
= 54659 54730
spec 56 1 4030
refl 54657
law 54733
subst 54731 55 1 54732 54734
subst 54660 54661 54201 54729 54735
* 54197 1
+ 55 54715
= 54737 54738
spec 4405 54193 4406
spec 54739 1 54740
subst 54655 54657 54201 54736 54741
= 54067 64
subst 54743 50806 54194 54416 54070
subst 54652 54653 54201 54742 54744
refl 54649
law 54746
subst 54651 52963 54201 54745 54747
+ 1 54067
= 54073 54749
= 54064 1
= 54064 9009
= 54063 1
= 54063 70
refl 54060
law 54755
subst 54754 50806 54194 54416 54756
subst 54753 54227 54086 54261 54757
refl 54061
law 54759
subst 54752 54060 54086 54758 54760
subst 54751 54113 54079 54149 54761
+ 54061 52963
refl 54763
law 54764
subst 54750 54061 54079 54762 54765
subst 54074 54649 54431 54748 54766
subst 54074 54431 54082 54648 54767
subst 54074 54082 54054 54430 54768
subst 54066 52963 17 54072 54769
subst 54059 54061 260 54062 54770
mp 54055 54056 54771
intro 54772
mp 54052 4030 54773
intro 54774
gen 54775
mp 54047 4030 54776
intro 54777
dne 54778
mp 54044 4030 54779
intro 54780
gen 54781
mp 613 54040 54782
intro 54783
dne 54784
mp 627 54034 54785
intro 54786
intro 54787
intro 54788
gen 54789
gen 54790
gen 54791
gen 54792
gen 54793
mp 637 54027 54794
intro 54795
* 799 1907
+ 117 54797
= 54798 1
+ 17 34792
+ 5 54800
+ 39799 54801
+ 40505 54802
+ 39926 54803
+ 64 54804
* 5 1907
+ 54806 117
* 54807 707
+ 54808 17
= 1 54809
= 54809 1
+ 39799 54800
+ 40505 54812
+ 39926 54813
+ 64 54814
+ 54815 5
+ 117 34323
+ 39814 54817
+ 40507 54818
+ 39933 54819
+ 2511 54820
+ 54821 17
= 54822 1
+ 54814 5
+ 64 54824
+ 54820 17
+ 2511 54826
+ 2511 1
= 54827 54828
= 54826 1
+ 54813 5
+ 39926 54831
+ 54819 17
+ 39933 54833
= 54834 40057
= 54833 1
+ 54812 5
+ 40505 54837
+ 54818 17
+ 40507 54839
+ 40507 1
= 54840 54841
= 54839 1
+ 54800 5
+ 39799 54844
+ 54817 17
+ 39814 54846
+ 39814 1
= 54847 54848
= 54846 1
+ 5 34792
+ 17 54851
+ 117 25
+ 17 118
= 54853 54854
spec 40892 5 40893
spec 54855 34792 54856
+ 34792 5
+ 17 54858
+ 34323 17
+ 117 54860
= 54861 118
= 36530 36516
spec 15 34792 4030
spec 54863 5 54864
refl 54859
law 54866
subst 54862 54858 54851 54865 54867
+ 54817 1
+ 117 36530
= 54869 54870
spec 41777 34792 41778
spec 54871 5 54872
subst 54850 54859 54852 54868 54873
subst 54850 54852 54801 54857 54874
refl 54845
law 54876
subst 54849 54844 54801 54875 54877
+ 54818 1
+ 39814 54869
= 54879 54880
+ 39831 5
+ 54882 1
+ 39831 8
= 54883 54884
all 54885
spec 23 39799 4030
spec 54886 54800 54887
spec 54881 5 54888
subst 54843 54845 54802 54878 54889
refl 54838
law 54891
subst 54842 54837 54802 54890 54892
+ 54819 1
+ 40507 54879
= 54894 54895
* 17 34325
+ 54897 5
+ 54898 1
+ 54897 8
= 54899 54900
all 54901
spec 23 40505 4030
spec 54902 54812 54903
spec 54896 5 54904
subst 54836 54838 54803 54893 54905
refl 54832
law 54907
subst 54835 54831 54803 54906 54908
+ 54820 1
+ 39933 54894
= 54910 54911
+ 35103 5
+ 54913 1
+ 35103 8
= 54914 54915
all 54916
spec 23 39926 4030
spec 54917 54813 54918
spec 54912 5 54919
subst 54830 54832 54804 54909 54920
refl 54825
law 54922
subst 54829 54824 54804 54921 54923
+ 54821 1
+ 2511 54910
= 54925 54926
+ 54858 1
+ 34792 8
= 54928 54929
all 54930
spec 23 64 4030
spec 54931 54814 54932
spec 54927 5 54933
subst 54823 54825 54805 54924 54934
= 54809 42
= 54808 1
+ 40505 17
+ 64 54938
* 54939 41028
+ 40507 117
+ 2511 54941
* 54942 54368
= 54943 1
+ 64 39926
+ 54945 54813
+ 2511 39933
+ 54947 1
+ 2511 40057
= 54948 54949
spec 54931 39926 54932
spec 54950 54813 54951
* 64 41028
* 54938 41028
+ 54953 54954
* 2511 54368
* 54941 54368
+ 54956 54957
= 54958 1
+ 54945 54954
+ 54947 54957
= 54961 54948
= 54957 1
+ 40505 39799
+ 54964 54800
+ 40507 39814
+ 54966 1
+ 40507 54848
= 54967 54968
spec 54902 39799 54903
spec 54969 54800 54970
* 40505 41028
* 17 41028
+ 54972 54973
* 40507 54368
* 117 54368
+ 54975 54976
= 54977 1
+ 54964 54973
+ 54966 54976
= 54980 54967
= 54976 1
+ 41031 34792
+ 41033 34323
= 54984 36516
refl 54983
law 54986
subst 54985 41031 17 41037 54987
spec 41043 117 41044
subst 54982 54983 54800 54988 54989
refl 54979
law 54991
subst 54981 54973 54800 54990 54992
+ 1 54976
= 54977 54994
= 54975 1
* 40505 51
* 40505 117
+ 54997 54998
* 40507 51
* 40507 132
+ 55000 55001
= 55002 1
+ 40505 54998
+ 40507 55001
= 55005 54841
= 55001 1
* 34792 117
* 1 55008
* 34323 132
* 5 55010
= 55011 59
spec 34796 117 34797
refl 55009
law 55014
subst 55012 55008 39788 55013 55015
* 40507 1
* 5 34794
= 55017 55018
spec 85 34792 14336
spec 55019 117 55020
subst 55007 55009 39799 55016 55021
refl 55004
law 55023
subst 55006 54998 39799 55022 55024
+ 1 55001
= 55002 55026
spec 53 40505 4030
refl 54999
law 55029
subst 55027 54997 40505 55028 55030
subst 55003 55004 54964 55025 55031
* 40507 238
+ 55000 55017
= 55033 55034
* 54897 8
* 54897 5
* 54897 1
+ 55037 55038
= 55036 55039
all 55040
spec 74 40505 4030
spec 55041 51 55042
spec 55035 117 55043
subst 54996 54999 54964 55032 55044
refl 54974
law 55046
subst 54995 54972 54964 55045 55047
subst 54978 54979 54965 54993 55048
* 54941 1
+ 55017 391
= 55050 55051
* 54898 1
+ 55038 59
= 55053 55054
all 55055
spec 80 40505 4030
spec 55056 17 55057
spec 55052 41028 55058
subst 54963 54974 54965 55049 55059
subst 54963 54965 54813 54971 55060
refl 54960
law 55062
subst 54962 54954 54813 55061 55063
+ 1 54957
= 54958 55065
= 54956 1
* 64 51
+ 55068 40174
* 2511 51
* 2511 132
+ 55070 55071
= 55072 1
+ 64 40174
+ 2511 55071
= 55075 54828
refl 55074
law 55077
subst 55076 40174 39926 40179 55078
+ 1 55071
= 55072 55080
spec 53 64 4030
refl 55069
law 55083
subst 55081 55068 64 55082 55084
subst 55073 55074 54945 55079 55085
* 2511 238
+ 55070 40175
= 55087 55088
* 34792 8
+ 40565 39978
= 55090 55091
all 55092
spec 74 64 4030
spec 55093 51 55094
spec 55089 117 55095
subst 55067 55069 54945 55086 55096
refl 54955
law 55098
subst 55066 54953 54945 55097 55099
subst 54959 54960 54946 55064 55100
* 54942 1
+ 40175 55050
= 55102 55103
* 54858 1
+ 39978 59
= 55105 55106
all 55107
spec 80 64 4030
spec 55108 54938 55109
spec 55104 41028 55110
subst 54944 54955 54946 55101 55111
subst 54944 54946 54815 54952 55112
* 54939 254
* 54942 707
= 55115 55102
= 707 1
spec 9010 51 9011
= 1 46174
= 46174 1
s 18937
= 54393 198
refl 55121
law 55123
subst 55122 18937 117 18939 55124
addS 117 0
law 55126
subst 55120 55121 254 55125 55127
refl 14445
law 55129
subst 55119 14445 254 55128 55130
subst 55117 14445 41028 55118 55131
refl 55114
law 55133
subst 55116 254 41028 55132 55134
* 1 707
= 54808 55136
= 54807 1
+ 64 40505
+ 55139 17
+ 2511 40507
+ 55141 1
+ 2511 54841
= 55142 55143
spec 54931 40505 54932
spec 55144 17 55145
= 54807 7632
= 54806 1
* 1 54851
* 5 25
+ 2511 59
= 55150 55151
spec 73 5 54279
spec 55152 34792 55153
= 54806 59
= 1907 1
= 1907 42
refl 594
law 55158
subst 55157 500 34792 34805 55159
subst 55156 54858 54851 54865 55160
refl 597
law 55162
subst 55155 594 54851 55161 55163
subst 55148 55149 55139 55154 55164
refl 598
law 55166
subst 55147 597 55139 55165 55167
subst 55138 55140 54939 55146 55168
refl 599
law 55170
subst 55137 598 54939 55169 55171
subst 54937 55114 54940 55135 55172
subst 54937 54940 54815 55113 55173
refl 600
law 55175
subst 54936 599 54815 55174 55176
subst 54811 54816 54805 54935 55177
subst 54810 600 54805 55178 55176
+ 39799 54851
+ 40505 55180
+ 39926 55181
+ 64 55182
+ 17 55183
+ 17 34323
+ 39814 55185
+ 40507 55186
+ 39933 55187
+ 2511 55188
+ 117 55189
= 55190 1
+ 17 55182
+ 64 55192
+ 117 55188
+ 2511 55194
= 55195 54828
= 55194 1
+ 17 55181
+ 39926 55198
+ 117 55187
+ 39933 55200
= 55201 40057
= 55200 1
+ 17 55180
+ 40505 55204
+ 117 55186
+ 40507 55206
= 55207 54841
= 55206 1
+ 39799 54852
+ 117 55185
+ 39814 55211
= 55212 54848
refl 55210
law 55214
subst 55213 54852 54801 54857 55215
+ 117 54848
+ 39814 118
= 55217 55218
spec 40892 39799 40893
spec 55219 54851 55220
subst 55209 55210 54802 55216 55221
refl 55205
law 55223
subst 55208 55204 54802 55222 55224
+ 117 54841
+ 40507 118
= 55226 55227
spec 40892 40505 40893
spec 55228 55180 55229
subst 55203 55205 54803 55225 55230
refl 55199
law 55232
subst 55202 55198 54803 55231 55233
+ 117 40057
+ 39933 118
= 55235 55236
spec 40892 39926 40893
spec 55237 55181 55238
subst 55197 55199 54804 55234 55239
refl 55193
law 55241
subst 55196 55192 54804 55240 55242
+ 117 54828
+ 2511 118
= 55244 55245
spec 40892 64 40893
spec 55246 55182 55247
subst 55191 55193 54805 55243 55248
= 54798 118
= 54797 1
+ 1 2006
+ 51 55252
* 55253 54851
+ 5 13217
+ 51 55255
* 55256 55185
= 55257 1
+ 39926 54964
+ 64 55259
+ 54851 55260
+ 39933 54966
+ 2511 55262
+ 55185 55263
= 55264 1
+ 39799 34792
+ 40505 55266
+ 39926 55267
+ 64 55268
+ 5 55269
+ 39814 34323
+ 40507 55271
+ 39933 55272
+ 2511 55273
+ 17 55274
= 55275 1
+ 5 55268
+ 64 55277
+ 17 55273
+ 2511 55279
= 55280 54828
= 55279 1
+ 5 55267
+ 39926 55283
+ 17 55272
+ 39933 55285
= 55286 40057
= 55285 1
+ 5 55266
+ 40505 55289
+ 17 55271
+ 40507 55291
= 55292 54841
+ 17 54848
+ 39814 25
= 55294 55295
spec 54462 39799 54463
spec 55296 34792 55297
refl 55290
law 55299
subst 55293 55289 55180 55298 55300
+ 17 54841
+ 40507 25
= 55302 55303
spec 54462 40505 54463
spec 55304 55266 55305
subst 55288 55290 55181 55301 55306
refl 55284
law 55308
subst 55287 55283 55181 55307 55309
+ 17 40057
+ 39933 25
= 55311 55312
spec 54462 39926 54463
spec 55313 55267 55314
subst 55282 55284 55182 55310 55315
refl 55278
law 55317
subst 55281 55277 55182 55316 55318
+ 17 54828
+ 2511 25
= 55320 55321
spec 54462 64 54463
spec 55322 55268 55323
subst 55276 55278 55183 55319 55324
+ 34792 55260
+ 5 55326
+ 34323 55263
+ 17 55328
= 55329 25
= 55328 1
+ 34792 55259
+ 64 55332
+ 34323 55262
+ 2511 55334
= 55335 54828
= 55334 1
+ 34792 54964
+ 39926 55338
+ 34323 54966
+ 39933 55340
= 55341 40057
= 55340 1
+ 34792 39799
+ 40505 55344
+ 34323 39814
+ 40507 55346
= 55347 54841
spec 54863 39799 54864
refl 55345
law 55350
subst 55348 55344 55266 55349 55351
+ 34323 54841
+ 40507 36530
= 55353 55354
+ 34325 8
+ 34325 1
+ 5 55357
= 55356 55358
all 55359
spec 34 34792 4030
spec 55360 40505 55361
spec 55355 39799 55362
subst 55343 55345 55267 55352 55363
refl 55339
law 55365
subst 55342 55338 55267 55364 55366
+ 34323 40057
+ 39933 36530
= 55368 55369
spec 55360 39926 55361
spec 55370 54964 55371
subst 55337 55339 55268 55367 55372
refl 55333
law 55374
subst 55336 55332 55268 55373 55375
+ 34323 54828
+ 2511 36530
= 55377 55378
spec 55360 64 55361
spec 55379 55259 55380
subst 55331 55333 55269 55376 55381
refl 55327
law 55383
subst 55330 55326 55269 55382 55384
+ 55185 1
+ 17 36530
= 55386 55387
spec 54145 34792 54146
spec 55388 55260 55389
subst 55265 55327 55270 55385 55390
subst 55265 55270 55183 55325 55391
* 51 54851
* 55252 54851
+ 55393 55394
* 51 55185
* 55255 55185
+ 55396 55397
= 55398 1
+ 54851 55394
+ 55185 55397
= 55401 55386
= 55397 1
+ 39926 39799
+ 55139 55404
+ 39933 39814
+ 55141 55406
= 55407 1
+ 40505 55404
+ 64 55409
+ 40507 55406
+ 2511 55411
= 55412 54828
+ 40507 40057
+ 39933 54841
= 55414 55415
+ 54897 1
+ 5 55417
= 54900 55418
all 55419
spec 34 40505 4030
spec 55420 39926 55421
spec 55416 39799 55422
refl 55410
law 55424
subst 55413 55409 55259 55423 55425
spec 55144 55404 55145
subst 55408 55410 55260 55426 55427
* 2006 54851
+ 55149 55429
* 5 55185
* 13217 55185
+ 55431 55432
= 55433 1
+ 55139 55429
+ 55141 55432
= 55436 55142
= 55432 1
* 2006 34792
+ 40217 55439
* 13217 34323
+ 40220 55441
= 55442 1
+ 39926 55439
+ 39933 55441
= 55445 40057
= 55441 1
* 117 34792
* 1 55448
* 132 34323
* 5 55450
= 55451 59
= 55450 1
* 500 117
* 1906 132
= 55455 33345
refl 55454
law 55457
subst 55456 500 34792 34805 55458
= 1 55455
spec 34812 117 34813
subst 55460 55454 55448 55461 55458
subst 55453 55454 55008 55459 55462
subst 55453 55008 39788 55013 55463
refl 55449
law 55465
subst 55452 55448 39788 55464 55466
spec 40236 34792 40237
subst 55447 55449 39799 55467 55468
refl 55444
law 55470
subst 55446 55439 39799 55469 55471
+ 1 55441
= 55442 55473
refl 55440
law 55475
subst 55474 40217 39926 40239 55476
subst 55443 55444 55404 55472 55477
* 13217 25
+ 40220 40234
= 55479 55480
spec 40284 5 40285
spec 55481 34792 55482
subst 55438 55440 55404 55478 55483
refl 55435
law 55485
subst 55437 55429 55404 55484 55486
+ 1 55432
= 55433 55488
refl 55430
law 55490
subst 55489 55149 55139 55154 55491
subst 55434 55435 55405 55487 55492
* 55255 1
+ 59 40234
= 55494 55495
spec 79 2006 54304
spec 55496 54851 55497
subst 55403 55430 55405 55493 55498
subst 55403 55405 55260 55428 55499
refl 55400
law 55501
subst 55402 55394 55260 55500 55502
+ 1 55397
= 55398 55504
= 55396 1
* 51 34792
+ 239 55507
* 51 34323
+ 7438 55509
= 55510 1
+ 5 55507
+ 17 55509
= 55513 25
spec 56 34792 4030
refl 55512
law 55516
subst 55514 55507 34792 55515 55517
+ 1 55509
= 55510 55519
refl 55508
law 55521
subst 55520 239 5 25638 55522
subst 55511 55512 54851 55518 55523
* 51 25
+ 7438 55
= 55525 55526
spec 29148 5 29149
spec 55527 34792 55528
subst 55506 55508 54851 55524 55529
refl 55395
law 55531
subst 55505 55393 54851 55530 55532
subst 55399 55400 55261 55503 55533
* 55256 1
+ 55 55494
= 55535 55536
spec 4405 55252 4406
spec 55537 54851 55538
subst 55258 55395 55261 55534 55539
subst 55258 55261 55183 55392 55540
* 55253 594
* 55256 1907
= 55543 55535
refl 55542
law 55545
subst 55544 594 54851 55161 55546
* 1 1907
= 54797 55548
= 799 1
+ 55252 51
+ 55255 51
= 55552 1
+ 51 2006
+ 1 55554
+ 5 238
= 55556 4504
spec 34 1 4030
spec 33 51 55558
spec 55557 2006 55559
+ 2006 51
+ 1 55561
+ 13217 51
+ 5 55563
= 55564 8
+ 1 13217
= 40198 55566
spec 15 2006 4030
spec 55567 51 55568
refl 55562
law 55570
subst 55565 55561 55554 55569 55571
+ 55255 1
+ 5 40198
= 55573 55574
spec 22 2006 54187
spec 55575 51 55576
subst 55553 55562 55555 55572 55577
subst 55553 55555 55253 55560 55578
s 55252
= 1 55552
+ 55252 0
s 55582
+ 55255 0
s 55584
= 55585 198
add0 55252
law 55587
refl 55583
law 55589
subst 55586 55582 55252 55588 55590
addS 55252 0
law 55592
subst 55553 55583 55580 55591 55593
refl 55551
law 55595
subst 55581 55551 55580 55594 55596
= 799 198
= 714 1
* 54368 5
= 55600 1
+ 239 1442
= 55602 1
+ 1 391
+ 5 1442
= 55605 8
refl 55604
law 55607
subst 55606 391 2006 40257 55608
+ 1 1442
= 55602 55610
refl 41321
law 55612
subst 55611 55 1 54732 55613
subst 55603 55604 55252 55609 55614
* 54368 1
+ 55 1775
= 55616 55617
spec 4405 117 4406
spec 55618 1 55619
subst 55601 41321 55252 55615 55620
= 714 64
refl 440
law 55623
subst 55622 254 41028 55132 55624
subst 55599 41320 55252 55621 55625
refl 593
law 55627
subst 55598 440 55252 55626 55628
subst 55550 55580 55551 55597 55629
subst 55550 55551 55253 55579 55630
refl 595
law 55632
subst 55549 593 55253 55631 55633
subst 55251 55542 55254 55547 55634
subst 55251 55254 55183 55541 55635
refl 596
law 55637
subst 55250 595 55183 55636 55638
subst 54799 55184 54805 55249 55639
subst 54799 54805 600 55179 55640
gen 55641
gen 55642
gen 55643
gen 55644
mp 605 54796 55645
intro 55646
imp 574 53675
all 55648
imp 55649 89
all 55650
imp 55651 89
imp 209 55652
all 55653
spec 55653 1 4030
mp 97 55655 32249
intro 55656
imp 439 53675
all 55658
imp 55659 89
all 55660
imp 55661 89
imp 530 55662
imp 55653 55663
all 55664
= 7 0
imp 55666 89
all 55667
imp 55668 89
imp 55669 583
all 55670
imp 55671 89
all 55672
imp 55673 89
imp 102 55674
ind 55653
s 42493
* 55677 1
* 455 0
s 55679
= 55678 55680
imp 55681 89
all 55682
imp 55683 89
imp 55669 55684
all 55685
spec 55672 0 4030
spec 186 1 4030
imp 102 191
imp 52323 55689
spec 43330 0 43331
spec 55690 1 55691
mp 55669 55692 4030
mp 102 55693 29675
mp 185 55688 55694
intro 55695
dne 55696
intro 55697
gen 55698
mp 55686 55687 55699
intro 55700
intro 55701
mp 55675 55676 55702
spec 45189 5 45191
mp 107 55704 45193
mp 530 55705 4030
mp 209 4030 55706
* 52433 17
s 55708
= 53685 55709
imp 55710 89
all 55711
imp 55712 89
imp 48840 55713
all 55714
imp 55715 89
all 55716
imp 55717 89
* 535 5
= 55719 53850
imp 55720 89
all 55721
imp 55722 89
imp 55723 89
all 55724
* 661 5
= 55726 53861
imp 55727 89
all 55728
imp 55729 89
imp 55730 89
all 55731
imp 55732 89
imp 1874 55733
imp 28775 55734
imp 52431 55735
imp 3491 55736
imp 42483 52477
imp 382 55738
all 55739
* 818 5
s 53886
= 55741 55742
imp 55743 89
all 55744
imp 55745 89
imp 55746 89
all 55747
imp 55748 89
imp 530 55749
imp 52558 55750
imp 55740 55751
imp 16026 55752
all 55753
= 59 295
imp 55755 89
all 55756
imp 55757 89
imp 515 55758
imp 382 55759
all 55760
* 850 5
* 47846 1
s 55763
= 55762 55764
imp 55765 89
all 55766
imp 55767 89
imp 55768 89
all 55769
imp 55770 89
imp 530 55771
imp 526 55772
imp 55761 55773
imp 2895 55774
all 55775
all 55776
spec 551 117 4030
spec 55777 17 55778
spec 55754 17 55779
spec 55737 5 55780
mp 511 55781 4030
mp 522 55782 4030
mp 43462 55783 43495
mp 871 55784 4030
* 53969 17
s 55786
= 53995 55787
imp 55788 89
all 55789
imp 55790 89
imp 48855 55791
all 55792
imp 55793 89
all 55794
imp 55795 89
= 7 938
imp 55797 89
all 55798
imp 55799 89
* 52683 1
* 52714 17
s 55802
= 55801 55803
imp 55804 89
all 55805
imp 55806 89
imp 55800 55807
all 55808
imp 55809 89
all 55810
imp 55811 89
* 132 55787
+ 55813 17
* 53969 55814
s 55815
= 53995 55816
imp 55817 89
all 55818
imp 55819 89
imp 48855 55820
all 55821
* 17 53850
+ 55823 1
spec 55810 55824 4030
* 850 1
= 55826 5
imp 55827 89
all 55828
imp 55829 89
s 54067
* 53734 55831
* 117 55831
+ 55833 5
* 52433 55834
s 55835
= 1 55816
* 53969 1
s 55838
* 132 55839
+ 55840 1
* 53969 55841
s 55842
* 53971 55839
= 55843 55844
* 52714 1
s 55846
* 5 55847
+ 55848 1
* 52714 55849
s 55850
* 52714 5
s 55852
* 55853 55847
= 55851 55854
all 55855
spec 562 52433 4030
spec 55856 117 55857
spec 55845 5 55858
refl 55836
law 55860
subst 55837 55836 55832 55859 55861
* 53971 55787
= 53995 55863
imp 55864 89
all 55865
imp 55866 89
* 52714 283
s 55868
= 55826 55869
imp 55870 89
all 55871
imp 55872 89
* 55869 5
= 55826 55874
imp 55875 89
all 55876
imp 55877 89
imp 55873 55878
= 53929 17
imp 55880 89
all 55881
imp 55882 89
= 53929 69
imp 55884 89
all 55885
imp 55886 89
imp 55883 55887
all 55888
* 198 260
s 55890
spec 402 55891 4030
spec 55889 53734 55892
spec 55879 55831 55893
= 55801 55869
imp 55895 89
all 55896
imp 55897 89
imp 16043 55898
spec 55899 1 4030
spec 214 132 53632
spec 405 1 4030
spec 404 132 55902
mp 48855 55903 4030
mp 51884 55901 55904
mp 30368 55905 4030
mp 1915 55900 55906
mp 53999 55894 55907
mp 55867 4030 55908
intro 55909
* 52714 117
s 55911
* 55869 55912
= 55801 55913
imp 55914 89
all 55915
imp 55916 89
subst 18795 1 132 4030 18804
* 938 295
s 55919
* 55920 1
= 55921 5
imp 55922 89
all 55923
imp 55924 89
* 55831 53734
= 1 55863
* 53971 1
* 1 53971
= 55928 55929
spec 66 53734 4030
spec 55930 55831 55931
refl 55832
law 55933
subst 55927 55832 55926 55932 55934
* 51753 1
= 55936 55787
imp 55937 89
all 55938
imp 55939 89
= 55921 55912
imp 55941 89
all 55942
imp 55943 89
* 55912 5
= 55921 55945
imp 55946 89
all 55947
imp 55948 89
imp 55944 55949
* 940 293
s 55951
* 55952 1
= 55953 17
imp 55954 89
all 55955
imp 55956 89
= 55953 69
imp 55958 89
all 55959
imp 55960 89
imp 55957 55961
all 55962
spec 402 51724 4030
spec 55963 55831 55964
spec 55950 53734 55965
* 51724 17
= 55967 55831
spec 55938 17 4030
mp 55968 55969 4030
intro 55970
mp 55940 55966 55971
subst 55925 55926 55832 55935 55972
subst 55917 132 1 55918 55973
mp 55867 4030 55974
intro 55975
mp 30368 55910 55976
intro 55977
dne 55978
subst 55830 55832 55836 55862 55979
intro 55980
gen 55981
mp 55822 55825 55982
intro 55983
mp 55812 4030 55984
intro 55985
gen 55986
mp 55722 4030 55987
intro 55988
dne 55989
mp 55796 4030 55990
intro 55991
gen 55992
mp 55725 55785 55993
intro 55994
dne 55995
mp 55718 4030 55996
intro 55997
gen 55998
mp 55651 55707 55999
intro 56000
dne 56001
intro 56002
intro 56003
gen 56004
mp 55665 55703 56005
mp 55654 55657 56006
intro 56007
intro 56008
gen 56009
gen 56010
mp 592 55647 56011
intro 56012
s 153
* 17 56014
+ 56015 5
* 117 56016
s 56017
= 56018 1
* 5 34526
* 1 56020
+ 25650 2511
+ 56021 56022
+ 51 56023
s 500
* 56025 56014
= 1 56026
= 56026 1
+ 51 2511
+ 51 25650
* 56029 56030
+ 51 34792
+ 51 2003
* 56032 56033
= 56034 1
+ 56021 2511
+ 56030 56036
* 5 39788
+ 56038 34792
+ 56033 56039
= 56040 1
+ 25650 56036
+ 51 56042
+ 2003 56039
+ 51 56044
= 56045 238
+ 56038 1
+ 2003 56047
+ 56038 41603
= 56048 56049
+ 34421 8
+ 5 41676
= 56051 56052
all 56053
spec 34 25650 4030
spec 56054 56021 56055
spec 56050 2511 56056
refl 56043
law 56058
subst 56046 56042 56023 56057 56059
+ 56033 1
+ 51 41603
= 56061 56062
spec 4506 25650 4507
spec 56063 56036 56064
subst 56041 56043 56024 56060 56065
* 51 56030
* 2511 56030
+ 56067 56068
* 51 56033
* 34792 56033
+ 56070 56071
= 56072 1
+ 56030 56068
+ 56033 56071
= 56075 56061
= 56071 1
+ 2511 56021
+ 34792 1
+ 1 34792
= 56079 56080
spec 15 2511 4030
spec 56081 56021 56082
* 2511 25650
+ 55070 56084
* 34792 51
* 34792 2003
+ 56086 56087
= 56088 1
+ 2511 56084
+ 34792 56087
= 56091 56079
= 56087 1
* 5 40616
* 17 40663
= 56095 1
* 64 34526
spec 40177 34526 40178
* 59 34526
* 69 1996
= 56100 39924
refl 56099
law 56102
subst 56101 59 64 40185 56103
= 1 56100
spec 84 34526 40190
subst 56105 56099 56094 56106 56103
subst 56096 56099 56097 56104 56107
subst 56096 56097 56021 56098 56108
* 5 40934
* 17 40936
= 56111 70
refl 56110
law 56113
subst 56112 40934 40616 40952 56114
spec 39980 25650 39986
subst 56093 56110 56094 56115 56116
subst 56093 56094 56021 56109 56117
refl 56090
law 56119
subst 56092 56084 56021 56118 56120
+ 1 56087
= 56088 56122
spec 53 2511 4030
refl 56085
law 56125
subst 56123 55070 2511 56124 56126
subst 56089 56090 56078 56121 56127
* 34792 238
+ 56086 39978
= 56129 56130
* 34323 8
+ 40525 34794
= 56132 56133
all 56134
spec 74 2511 4030
spec 56135 51 56136
spec 56131 25650 56137
subst 56077 56085 56078 56128 56138
subst 56077 56078 56036 56083 56139
refl 56074
law 56141
subst 56076 56068 56036 56140 56142
+ 1 56071
= 56072 56144
= 56070 1
* 51 25650
+ 26614 56147
* 51 2003
+ 26614 56149
= 56150 1
+ 51 56147
+ 51 56149
= 56153 238
spec 56 25650 4030
refl 56152
law 56156
subst 56154 56147 25650 56155 56157
+ 1 56149
= 56150 56159
refl 56148
law 56161
subst 56160 26614 51 26619 56162
subst 56151 56152 56030 56158 56163
spec 29144 25650 29150
subst 56146 56148 56030 56164 56165
refl 56069
law 56167
subst 56145 56067 56030 56166 56168
subst 56073 56074 56037 56143 56169
* 56032 1
+ 55 39978
= 56171 56172
spec 4405 2511 4406
spec 56173 56030 56174
subst 56035 56069 56037 56170 56175
subst 56035 56037 56024 56066 56176
* 56029 553
* 56032 56014
= 56179 56171
= 56014 1
+ 25650 51
+ 1 2003
= 41603 56183
spec 15 25650 4030
spec 56184 51 56185
s 25650
+ 2003 51
= 1 56188
= 56188 1
+ 25650 0
s 56191
+ 2003 0
s 56193
= 56194 198
add0 25650
law 56196
refl 56192
law 56198
subst 56195 56191 25650 56197 56199
addS 25650 0
law 56201
subst 56190 56192 56187 56200 56202
refl 56182
law 56204
subst 56189 56182 56187 56203 56205
= 56014 198
refl 553
law 56208
subst 56207 70 25650 40042 56209
subst 56181 56187 56182 56206 56210
subst 56181 56182 56030 56186 56211
refl 56178
law 56213
subst 56180 553 56030 56212 56214
* 1 56014
= 56026 56216
= 56025 1
+ 2511 51
spec 56081 51 56082
s 2511
+ 34792 51
= 1 56222
= 56222 1
+ 2511 0
s 56225
+ 34792 0
s 56227
= 56228 198
add0 2511
law 56230
refl 56226
law 56232
subst 56229 56225 2511 56231 56233
addS 2511 0
law 56235
subst 56224 56226 56221 56234 56236
refl 56219
law 56238
subst 56223 56219 56221 56237 56239
= 56025 198
refl 558
law 56242
subst 56241 69 2511 39973 56243
subst 56218 56221 56219 56240 56244
subst 56218 56219 56029 56220 56245
refl 559
law 56247
subst 56217 558 56029 56246 56248
subst 56028 56178 56031 56215 56249
subst 56028 56031 56024 56177 56250
subst 56027 559 56024 56251 56248
+ 56023 51
+ 2003 34792
+ 56038 56254
+ 56255 51
= 56256 1
+ 51 56022
+ 56021 56258
+ 56038 238
+ 51 56047
= 56260 56261
* 17 39794
+ 56263 8
+ 56263 1
+ 5 56265
= 56264 56266
all 56267
spec 34 56021 4030
spec 56268 51 56269
spec 56262 56022 56270
+ 56022 51
+ 56021 56272
+ 56254 51
+ 56038 56274
= 56275 56047
= 56274 1
+ 25650 56029
+ 2003 238
= 56279 56062
spec 56054 51 56055
spec 56280 2511 56281
+ 25650 56219
+ 2003 56222
= 56284 41603
refl 56283
law 56286
subst 56285 56219 56029 56220 56287
+ 56254 1
+ 2003 56079
= 56289 56290
+ 41661 1
= 56292 56051
all 56293
spec 23 25650 4030
spec 56294 2511 56295
spec 56291 51 56296
subst 56277 56283 56278 56288 56297
subst 56277 56278 56258 56282 56298
refl 56273
law 56300
subst 56276 56272 56258 56299 56301
+ 56255 1
+ 56038 56289
= 56303 56304
+ 56263 5
+ 56306 1
= 56307 56264
all 56308
spec 23 56021 4030
spec 56309 56022 56310
spec 56305 51 56311
subst 56257 56273 56259 56302 56312
subst 56257 56259 56024 56271 56313
s 56023
= 1 56256
+ 56023 0
s 56317
+ 56255 0
s 56319
= 56320 198
add0 56023
law 56322
refl 56318
law 56324
subst 56321 56317 56023 56323 56325
addS 56023 0
law 56327
subst 56257 56318 56315 56326 56328
refl 56253
law 56330
subst 56316 56253 56315 56329 56331
= 56018 198
= 56017 1
* 1 2511
+ 56335 5
+ 1 56336
* 17 56337
+ 39801 17
+ 5 56339
* 117 56340
= 56341 1
* 17 56336
+ 70 56343
* 117 56339
+ 153 56345
= 56346 1
+ 25650 56343
+ 2003 56345
= 56349 41603
= 56345 1
* 17 56335
+ 56352 69
* 117 39801
+ 56354 500
= 56355 1
+ 56021 69
+ 56038 500
= 56358 56047
refl 56357
law 56360
subst 56359 69 2511 39973 56361
+ 1 500
= 56355 56363
= 56354 1
* 17 2511
* 1 56366
* 5 55448
= 56368 59
= 55448 1
* 2511 17
spec 39980 17 39986
* 69 17
= 55454 2006
refl 56373
law 56375
subst 56374 69 2511 39973 56376
= 1 55454
spec 39997 17 39998
subst 56378 56373 56366 56379 56376
subst 56370 56373 56371 56377 56380
subst 56370 56371 56020 56372 56381
refl 56367
law 56383
subst 56369 56366 56020 56382 56384
* 25650 2511
spec 40035 2511 40036
* 70 2511
* 153 34792
= 56389 40505
refl 56388
law 56391
subst 56390 70 25650 40042 56392
= 1 56389
spec 39983 2511 40047
subst 56394 56388 56352 56395 56392
subst 56365 56388 56386 56393 56396
subst 56365 56386 56367 56387 56397
subst 56365 56367 56021 56385 56398
refl 56353
law 56400
subst 56364 56352 56021 56399 56401
subst 56356 56357 56036 56362 56402
+ 39801 1
* 117 56404
+ 56354 391
= 56405 56406
spec 40062 56335 40063
spec 56407 5 56408
subst 56351 56353 56036 56403 56409
refl 56348
law 56411
subst 56350 56343 56036 56410 56412
+ 1 56345
= 56346 56414
refl 56344
law 56416
subst 56415 70 25650 40042 56417
subst 56347 56348 56042 56413 56418
spec 40062 1 40063
spec 40204 56336 56420
subst 56342 56344 56042 56419 56421
subst 56342 56042 56023 56057 56422
= 56017 391
= 56016 1
+ 56336 1
+ 56339 5
= 56427 1
+ 56335 13
+ 39801 8
+ 5 56404
= 56430 56431
+ 39816 8
+ 39816 1
+ 5 56434
= 56433 56435
all 56436
spec 34 56335 4030
spec 56437 1 56438
spec 56432 5 56439
+ 56335 8
+ 39801 18
= 56442 56404
refl 56441
law 56444
subst 56443 8 13 44059 56445
+ 56339 1
+ 39801 25
= 56447 56448
+ 39816 5
+ 56450 1
= 56451 56433
all 56452
spec 23 56335 4030
spec 56453 5 56454
spec 56449 1 56455
subst 56428 56441 56429 56446 56456
subst 56428 56429 56337 56440 56457
= 56016 13
= 56015 1
* 5 56030
* 17 56033
= 56462 1
+ 5 56335
spec 14423 56335 14424
* 5 25650
+ 32299 56466
+ 41031 40010
= 56468 1
+ 5 56466
+ 17 40010
= 56471 25
= 40010 1
* 64 17
spec 40177 17 40178
* 59 17
= 40018 2006
refl 56476
law 56478
subst 56477 59 64 40185 56479
= 1 40018
spec 84 17 40190
subst 56481 56476 56466 56482 56479
subst 56473 56476 56474 56480 56483
subst 56473 56474 56335 56475 56484
refl 56470
law 56486
subst 56472 56466 56335 56485 56487
+ 1 40010
= 56468 56489
refl 56467
law 56491
subst 56490 32299 5 46392 56492
subst 56469 56470 56464 56488 56493
spec 46404 25650 46405
subst 56463 56467 56464 56494 56495
subst 56463 56464 56336 56465 56496
= 56015 70
refl 554
law 56499
subst 56498 553 56030 56212 56500
subst 56460 56461 56336 56497 56501
refl 555
law 56503
subst 56459 554 56336 56502 56504
subst 56425 56426 56337 56458 56505
refl 556
law 56507
subst 56424 555 56337 56506 56508
subst 56334 56338 56023 56423 56509
refl 557
law 56511
subst 56333 556 56023 56510 56512
subst 56019 56315 56253 56332 56513
subst 56019 56253 56024 56314 56514
subst 56019 56024 559 56252 56515
gen 56516
gen 56517
gen 56518
mp 563 56013 56519
intro 56520
* 262 5
* 51724 1
s 56523
= 56522 56524
imp 56525 89
all 56526
imp 56527 89
imp 56528 89
all 56529
imp 56530 89
= 58 283
imp 56532 89
all 56533
spec 52430 198 4030
spec 373 1 4030
mp 373 56535 56536
= 118 132
imp 56538 89
all 56539
imp 56540 89
spec 43326 117 43332
+ 198 5
= 56543 17
spec 572 5 4030
+ 6 17
= 56546 1
+ 51 13
+ 173 5
= 1 56549
= 56549 1
+ 14401 5
= 56552 1
+ 51 18
= 56554 238
refl 4504
law 56556
subst 56555 8 13 44059 56557
+ 51 25
= 46631 56559
spec 4506 5 4507
spec 56560 1 56561
subst 56553 4504 56548 56558 56562
= 56549 13
refl 7
law 56565
subst 56564 6 4401 46160 56566
subst 56551 4503 56548 56563 56567
subst 56550 7 56548 56568 56566
+ 238 5
spec 4506 1 4507
spec 4505 5 56571
= 56546 42
refl 56543
law 56574
subst 56573 198 238 46661 56575
subst 56547 56570 56548 56572 56576
subst 56547 56548 7 56569 56577
subst 56547 7 17 4030 56578
mp 56544 56545 56579
intro 56580
mp 574 56542 56581
mp 56541 56582 4030
mp 1874 56537 56583
* 47945 5
s 55936
= 56585 56586
imp 56587 89
all 56588
imp 56589 89
imp 56590 89
all 56591
imp 56592 89
* 262 1
* 261 261
* 261 56595
s 56596
= 56594 56597
imp 56598 89
all 56599
= 238 261
imp 56601 89
all 56602
imp 56603 89
spec 498 531 4030
= 238 714
imp 56606 89
all 56607
imp 56608 89
imp 382 56609
imp 41952 56610
spec 389 173 4030
spec 56611 283 56612
mp 41948 56613 53829
mp 16026 56614 4030
mp 56604 56605 56615
* 48023 5
s 55921
= 56617 56618
imp 56619 89
all 56620
imp 56621 89
imp 56622 89
all 56623
imp 56624 89
* 707 17
* 707 47944
* 56626 56627
+ 56628 5
* 47945 56629
= 56630 56586
imp 56631 89
all 56632
imp 56633 89
* 254 261
* 42519 56635
+ 56636 1
spec 56623 56637 4030
* 262 56637
* 51724 56636
s 56640
= 56639 56641
spec 56632 56636 4030
= 56630 1
* 262 56636
+ 56645 56594
* 47945 56628
+ 56647 56585
= 56648 1
+ 56645 56597
* 47944 47944
* 47944 56651
s 56652
+ 56647 56653
= 56654 1
* 660 56636
s 56656
+ 56645 56657
* 50135 56628
s 56659
+ 56647 56660
= 56661 1
+ 262 660
* 56663 56636
s 56664
+ 47945 50135
* 56666 56628
s 56667
* 1 56628
s 56669
= 56668 56670
= 1 51753
= 51753 1
+ 254 173
* 56674 260
s 56675
+ 707 254
* 56677 267
s 56678
= 56679 1
+ 261 660
s 56681
= 1 56666
+ 47945 1
+ 47944 1
s 56685
= 56684 56686
spec 11 261 4030
spec 56687 660 56688
refl 56663
law 56690
subst 56683 56663 56682 56689 56691
= 56679 198
* 56677 1
+ 717 440
= 56694 56695
* 48669 1
+ 53130 59
= 56697 56698
all 56699
spec 80 254 4030
spec 56700 173 56701
spec 56696 260 56702
refl 56676
law 56704
subst 56693 56675 56681 56703 56705
subst 56680 56682 56663 56692 56706
s 28809
= 51753 56708
+ 254 17
s 56710
= 1 56677
addS 254 17
law 56713
refl 56674
law 56715
subst 56712 56674 56711 56714 56716
= 709 198
+ 707 117
= 1 56719
refl 56710
law 56721
subst 56720 56710 132 4030 56722
refl 707
law 56724
subst 56718 132 56710 56723 56725
subst 54389 56711 56674 56717 56726
refl 51724
law 56728
subst 56709 707 56674 56727 56729
subst 56673 56676 56663 56707 56730
subst 56672 51724 56663 56731 56729
refl 56665
law 56733
subst 56671 56663 51724 56732 56734
+ 56645 56656
s 56736
+ 56647 56659
s 56738
= 56739 198
= 1 56667
* 56666 1
* 47945 1
* 50135 1
+ 56743 56744
= 56742 56745
+ 48023 5
* 56747 1
* 48023 1
+ 56749 59
= 56748 56750
all 56751
spec 80 262 4030
spec 56752 660 56753
spec 56746 56636 56754
refl 56664
law 56756
subst 56741 56664 56736 56755 56757
refl 56737
law 56759
subst 56740 56736 56664 56758 56760
addS 56645 56656
law 56762
subst 56662 56737 56665 56761 56763
subst 56662 56665 56641 56735 56764
+ 56647 198
= 56654 56766
= 1 56659
= 56659 1
* 173 42519
* 260 56635
* 56770 56771
* 267 56627
* 1 56773
= 56774 56652
* 254 56626
= 1 56776
= 56776 1
* 254 42505
* 254 17
* 707 56780
= 56781 717
refl 56779
law 56783
subst 56782 42505 260 4030 56784
+ 39801 2003
+ 2511 56786
+ 5 56787
= 1 56781
= 56781 1
+ 5 2511
* 41028 56791
* 54368 54800
= 56793 1
+ 56791 56786
+ 54800 1
+ 17 56079
= 56796 56797
spec 54145 2511 54146
spec 56798 56786 56799
* 51 56791
* 117 56791
+ 56801 56802
* 51 54800
* 132 54800
+ 56804 56805
= 56806 1
+ 56791 56802
+ 54800 56805
= 56809 56796
= 56805 1
+ 2003 39801
spec 41678 39801 41679
* 117 2511
+ 153 56814
* 132 34792
+ 151 56816
= 56817 1
+ 2003 56814
+ 34421 56816
= 56820 41676
= 56816 1
* 5 500
* 17 1906
= 56824 70
refl 56823
law 56826
subst 56825 500 34792 34805 56827
* 2003 17
spec 41455 17 41456
* 153 17
* 151 117
= 56832 2006
refl 56831
law 56834
subst 56833 153 2003 40230 56835
= 1 56832
spec 41466 17 41467
subst 56837 56831 56814 56838 56835
subst 56822 56831 56829 56836 56839
subst 56822 56829 56823 56830 56840
subst 56822 56823 39801 56828 56841
refl 56819
law 56843
subst 56821 56814 39801 56842 56844
+ 1 56816
= 56817 56846
refl 56815
law 56848
subst 56847 153 2003 40230 56849
subst 56818 56819 56812 56845 56850
* 132 25
+ 151 1775
= 56852 56853
spec 35142 5 35143
spec 56854 2511 56855
subst 56811 56815 56812 56851 56856
subst 56811 56812 56786 56813 56857
refl 56808
law 56859
subst 56810 56802 56786 56858 56860
+ 1 56805
= 56806 56862
= 56804 1
* 51 2511
+ 239 56865
+ 7438 55507
= 56867 1
+ 5 56865
+ 17 55507
= 56870 25
spec 56 2511 4030
refl 56869
law 56873
subst 56871 56865 2511 56872 56874
+ 1 55507
= 56867 56876
refl 56866
law 56878
subst 56877 239 5 25638 56879
subst 56868 56869 56791 56875 56880
spec 55527 2511 55528
subst 56864 56866 56791 56881 56882
refl 56803
law 56884
subst 56863 56801 56791 56883 56885
subst 56807 56808 56795 56861 56886
spec 55618 56791 55619
subst 56794 56803 56795 56887 56888
subst 56794 56795 56788 56800 56889
* 41028 42505
* 54368 56780
= 56892 55616
= 56780 1
* 14401 5
* 41028 17
= 56896 1
+ 239 69
+ 7438 500
= 56899 1
+ 5 69
+ 17 500
= 56902 25
refl 56901
law 56904
subst 56903 69 2511 39973 56905
= 56899 56363
refl 56898
law 56908
subst 56907 239 5 25638 56909
subst 56900 56901 56791 56906 56910
spec 41322 5 41323
subst 56897 56898 56791 56911 56912
= 56780 25650
= 254 1
= 1 14445
= 14445 1
= 55121 198
refl 46151
law 56919
subst 56918 18926 17 18928 56920
addS 17 0
law 56922
subst 56917 46151 173 56921 56923
refl 1997
law 56925
subst 56916 1997 173 56924 56926
subst 56915 1997 14401 40740 56927
refl 42505
law 56929
subst 56914 173 14401 56928 56930
subst 56894 56895 56791 56913 56931
refl 56891
law 56933
subst 56893 42505 56791 56932 56934
* 1 56780
= 56781 56936
subst 56937 254 41028 55132 56784
subst 56790 56891 56792 56935 56938
subst 56790 56792 56788 56890 56939
subst 56789 56779 56788 56940 56784
+ 5 2003
* 14401 56942
+ 17 34421
* 41028 56944
= 56945 1
+ 2511 39801
+ 56942 56947
+ 34792 39816
+ 56944 56949
= 56950 1
+ 2003 56947
+ 5 56952
+ 34421 56949
+ 17 56954
= 56955 25
= 56954 1
+ 2511 56812
+ 34421 39816
+ 34792 56959
= 56960 56079
refl 56958
law 56962
subst 56961 56812 56786 56813 56963
+ 34421 56079
+ 34792 41676
= 56965 56966
+ 34259 8
+ 34259 1
+ 5 56969
= 56968 56970
all 56971
spec 34 2003 4030
spec 56972 2511 56973
spec 56967 39801 56974
subst 56957 56958 56787 56964 56975
refl 56953
law 56977
subst 56956 56952 56787 56976 56978
+ 56944 1
+ 17 41676
= 56980 56981
spec 54145 2003 54146
spec 56982 56947 56983
subst 56951 56953 56788 56979 56984
* 51 56942
* 17 56942
+ 56986 56987
* 51 56944
* 117 56944
+ 56989 56990
= 56991 1
+ 56942 56987
+ 56944 56990
= 56994 56980
= 56990 1
+ 69 40010
+ 500 40012
= 56998 1
+ 2511 40010
+ 34792 40012
= 57001 56079
refl 57000
law 57003
subst 57002 40010 39801 40028 57004
+ 1 40012
= 56998 57006
refl 56997
law 57008
subst 57007 69 2511 39973 57009
subst 56999 57000 56947 57005 57010
* 117 25
+ 500 391
= 57012 57013
spec 40062 5 40063
spec 57014 2003 57015
subst 56996 56997 56947 57011 57016
refl 56993
law 57018
subst 56995 56987 56947 57017 57019
+ 1 56990
= 56991 57021
= 56989 1
+ 239 56149
* 51 34421
+ 7438 57025
= 57026 1
+ 5 56149
+ 17 57025
= 57029 25
spec 56 2003 4030
refl 57028
law 57032
subst 57030 56149 2003 57031 57033
+ 1 57025
= 57026 57035
refl 57024
law 57037
subst 57036 239 5 25638 57038
subst 57027 57028 56942 57034 57039
spec 55527 2003 55528
subst 57023 57024 56942 57040 57041
refl 56988
law 57043
subst 57022 56986 56942 57042 57044
subst 56992 56993 56948 57020 57045
spec 41322 56942 41323
subst 56946 56988 56948 57046 57047
subst 56946 56948 56788 56985 57048
* 14401 42519
* 41028 56626
= 57051 41320
= 56626 1
* 41028 5
* 54368 17
= 57055 1
+ 239 153
+ 7438 151
= 57058 1
+ 5 153
+ 17 151
= 57061 25
refl 57060
law 57063
subst 57062 153 2003 40230 57064
+ 1 151
= 57058 57066
refl 57057
law 57068
subst 57067 239 5 25638 57069
subst 57059 57060 56942 57065 57070
spec 55618 5 55619
subst 57056 57057 56942 57071 57072
= 56626 25650
refl 42519
law 57075
subst 57074 254 41028 55132 57076
subst 57053 57054 56942 57073 57077
refl 57050
law 57079
subst 57052 42519 56942 57078 57080
* 1 56626
= 56776 57082
refl 56770
law 57084
subst 57083 173 14401 56928 57085
subst 56778 57050 56943 57081 57086
subst 56778 56943 56788 57049 57087
subst 56778 56788 56779 56941 57088
subst 56778 56779 261 56785 57089
subst 56777 56770 261 57090 57085
* 47944 1
= 57092 56652
= 1 56773
= 56773 1
* 260 254
* 57096 261
* 267 707
* 57098 47944
* 1 47944
= 57099 57100
spec 28810 254 28811
refl 57097
law 57103
subst 57101 57096 261 57102 57104
= 1 57099
* 57098 1
* 267 717
= 57107 57108
* 296 1
* 295 59
= 57110 57111
all 57112
spec 86 260 4030
spec 57113 254 57114
spec 57109 261 57115
subst 57106 57097 56771 57116 57104
subst 57095 57097 56595 57105 57117
refl 56771
law 57119
subst 57094 56771 56595 57118 57120
refl 56596
law 57122
subst 57093 56595 56771 57121 57123
subst 56775 261 56770 57091 57124
* 56626 1
* 50135 57126
* 56776 2634
= 57127 57128
* 51683 59
* 714 4954
= 57130 57131
all 57132
* 53127 59
* 12049 70
= 57134 57135
all 57136
all 57137
spec 506 173 4030
spec 57138 260 57139
spec 57133 42519 57140
spec 57129 56635 57141
subst 56769 56772 56596 57125 57142
refl 56656
law 57144
subst 56768 56656 56596 57143 57145
refl 56650
law 57147
subst 56767 56596 56656 57146 57148
subst 56655 56658 56641 56765 57149
+ 56647 1
= 56648 57151
refl 56646
law 57153
subst 57152 56594 56597 4030 57154
subst 56649 56650 56641 57150 57155
+ 56628 1
* 47945 57157
+ 56647 56743
= 57158 57159
* 48023 8
+ 56617 56749
= 57161 57162
all 57163
spec 74 262 4030
spec 57164 56636 57165
spec 57160 1 57166
subst 56644 56646 56641 57156 57167
mp 56642 56643 57168
intro 57169
mp 56634 56638 57170
intro 57171
mp 56625 4030 57172
intro 57173
gen 57174
mp 56600 56616 57175
intro 57176
dne 57177
mp 56593 4030 57178
intro 57179
gen 57180
mp 56534 56584 57181
intro 57182
dne 57183
mp 56531 4030 57184
intro 57185
gen 57186
mp 529 4030 57187
intro 57188
dne 57189
intro 57190
intro 57191
intro 57192
intro 57193
gen 57194
gen 57195
gen 57196
gen 57197
mp 552 56521 57198
intro 57199
* 1906 69
= 57201 1
* 117 83
* 117 69
* 132 57204
= 57205 1
* 117 40176
* 151 153
= 1 57208
spec 41466 70 41467
refl 502
law 57211
subst 57209 502 57207 57210 57212
= 57205 1775
= 57204 1
= 1 40568
= 40568 1
= 40568 70
refl 40176
law 57219
subst 57218 70 25650 40042 57220
subst 57217 56466 56335 56485 57221
subst 57216 40176 56335 57222 57220
* 17 64
= 56814 1
* 1 69
= 56823 59
refl 57226
law 57228
subst 57227 69 2511 39973 57229
* 25650 5
spec 40035 5 40036
* 70 5
= 56831 25650
refl 57233
law 57235
subst 57234 70 25650 40042 57236
= 1 56831
spec 39983 5 40047
subst 57238 57233 57224 57239 57236
subst 57225 57233 57231 57237 57240
subst 57225 57231 57226 57232 57241
subst 57225 57226 56335 57230 57242
= 57204 391
refl 83
law 57245
subst 57244 59 64 40185 57246
subst 57215 57224 56335 57243 57247
subst 57215 56335 40176 57223 57248
refl 57203
law 57250
subst 57214 83 40176 57249 57251
subst 57206 57207 502 57213 57252
spec 34812 59 34813
subst 57202 57203 502 57253 57254
gen 57255
gen 57256
gen 57257
gen 57258
mp 507 57200 57259
intro 57260
* 17 34526
s 57262
= 42508 57263
imp 57264 89
all 57265
imp 57266 89
s 59
* 6 57268
= 57269 493
spec 57265 57268 4030
s 64
* 198 57272
* 1 1999
s 57274
= 57273 57275
* 6 5
s 57277
* 50981 57278
= 57279 1
+ 1999 57274
+ 1999 57281
+ 1999 57282
+ 1 57283
+ 1 57284
+ 1 57285
+ 51 57286
+ 51 57287
* 198 198
* 198 57289
s 57290
* 6 6
* 6 57292
s 57293
= 1 57294
= 57294 1
+ 57287 51
+ 491 492
+ 491 57298
+ 491 57299
+ 5 57300
+ 5 57301
+ 5 57302
+ 51 57303
+ 57304 51
= 57305 1
+ 57286 51
+ 51 57307
+ 57303 51
+ 51 57309
= 57310 238
= 57309 1
+ 51 57285
+ 1 57313
spec 55557 57285 55559
+ 57285 51
+ 1 57316
+ 57302 51
+ 5 57318
= 57319 8
= 57318 1
+ 51 57284
+ 1 57322
spec 55557 57284 55559
+ 57284 51
+ 1 57325
+ 57301 51
+ 5 57327
= 57328 8
= 57327 1
+ 51 57283
+ 1 57331
spec 55557 57283 55559
+ 57283 51
+ 1 57334
+ 57300 51
+ 5 57336
= 57337 8
= 57336 1
+ 51 57282
+ 1999 57340
+ 491 238
+ 491 1
+ 51 57343
= 57342 57344
+ 34526 8
+ 34526 1
+ 5 57347
= 57346 57348
all 57349
spec 34 1999 4030
spec 57350 51 57351
spec 57345 57282 57352
+ 57282 51
+ 1999 57354
+ 57299 51
+ 491 57356
= 57357 57343
= 57356 1
+ 51 57281
+ 1999 57360
spec 57345 57281 57352
+ 57281 51
+ 1999 57363
+ 57298 51
+ 491 57365
= 57366 57343
= 57365 1
+ 51 57274
+ 1999 57369
spec 57345 57274 57352
+ 57274 51
+ 1999 57372
+ 492 51
+ 491 57374
= 57375 57343
+ 492 1
+ 1 492
= 57377 57378
spec 15 57274 4030
spec 57379 51 57380
refl 57373
law 57382
subst 57376 57372 57369 57381 57383
+ 57298 1
+ 491 57377
= 57385 57386
+ 34526 5
+ 57388 1
= 57389 57346
all 57390
spec 23 1999 4030
spec 57391 57274 57392
spec 57387 51 57393
subst 57368 57373 57370 57384 57394
subst 57368 57370 57360 57371 57395
refl 57364
law 57397
subst 57367 57363 57360 57396 57398
+ 57299 1
+ 491 57385
= 57400 57401
spec 57391 57281 57392
spec 57402 51 57403
subst 57359 57364 57361 57399 57404
subst 57359 57361 57340 57362 57405
refl 57355
law 57407
subst 57358 57354 57340 57406 57408
+ 57300 1
+ 491 57400
= 57410 57411
spec 57391 57282 57392
spec 57412 51 57413
subst 57339 57355 57341 57409 57414
subst 57339 57341 57331 57353 57415
refl 57335
law 57417
subst 57338 57334 57331 57416 57418
+ 57301 1
+ 5 57410
= 57420 57421
spec 22 57283 54187
spec 57422 51 57423
subst 57330 57335 57332 57419 57424
subst 57330 57332 57322 57333 57425
refl 57326
law 57427
subst 57329 57325 57322 57426 57428
+ 57302 1
+ 5 57420
= 57430 57431
spec 22 57284 54187
spec 57432 51 57433
subst 57321 57326 57323 57429 57434
subst 57321 57323 57313 57324 57435
refl 57317
law 57437
subst 57320 57316 57313 57436 57438
+ 57303 1
+ 5 57430
= 57440 57441
spec 22 57285 54187
spec 57442 51 57443
subst 57312 57317 57314 57439 57444
subst 57312 57314 57287 57315 57445
refl 57308
law 57447
subst 57311 57307 57287 57446 57448
+ 57304 1
+ 51 57440
= 57450 57451
spec 4506 57286 4507
spec 57452 51 57453
subst 57306 57308 57288 57449 57454
s 57287
= 1 57305
+ 57287 0
s 57458
+ 57304 0
s 57460
= 57461 198
add0 57287
law 57463
refl 57459
law 57465
subst 57462 57458 57287 57464 57466
addS 57287 0
law 57468
subst 57306 57459 57456 57467 57469
refl 57297
law 57471
subst 57457 57297 57456 57470 57472
= 57294 198
= 57293 1
+ 1 1999
+ 1 57476
+ 51 57477
* 238 57478
+ 5 491
+ 5 57480
+ 51 57481
* 4401 57482
= 57483 1
+ 1 57282
+ 57478 57485
+ 5 57299
+ 57482 57487
= 57488 1
+ 57477 57485
+ 51 57490
+ 57481 57487
+ 51 57492
= 57493 238
= 57492 1
+ 57476 57485
+ 1 57496
+ 57480 57487
+ 5 57498
= 57499 8
= 57498 1
+ 1999 57485
+ 1 57502
+ 491 57487
+ 5 57504
= 57505 8
+ 491 8
+ 5 57343
= 57507 57508
spec 57350 1 57351
spec 57509 57282 57510
refl 57503
law 57512
subst 57506 57502 57284 57511 57513
+ 57480 1
= 57515 57508
spec 22 1999 54187
spec 57516 57485 57517
subst 57501 57503 57285 57514 57518
refl 57497
law 57520
subst 57500 57496 57285 57519 57521
+ 57481 1
+ 5 57515
= 57523 57524
spec 22 57476 54187
spec 57525 57485 57526
subst 57495 57497 57286 57522 57527
refl 57491
law 57529
subst 57494 57490 57286 57528 57530
+ 57482 1
+ 51 57523
= 57532 57533
spec 4506 57477 4507
spec 57534 57485 57535
subst 57489 57491 57287 57531 57536
* 51 57478
* 1 57478
+ 57538 57539
* 51 57482
* 5 57482
+ 57541 57542
= 57543 1
+ 57478 57539
+ 57482 57542
= 57546 57532
= 57542 1
* 1 57477
+ 52 57549
* 5 57481
+ 32299 57551
= 57552 1
+ 1 57549
+ 5 57551
= 57555 8
= 57551 1
* 1 57476
+ 1999 57558
* 5 57480
+ 491 57560
= 57561 57343
* 5 8
+ 491 59
= 57563 57564
spec 73 1 54279
spec 57565 1999 57566
refl 57559
law 57568
subst 57562 57558 57281 57567 57569
spec 57565 57476 57566
subst 57557 57559 57282 57570 57571
refl 57554
law 57573
subst 57556 57549 57282 57572 57574
+ 1 57551
= 57552 57576
refl 57550
law 57578
subst 57577 52 1 32304 57579
subst 57553 57554 57485 57575 57580
spec 54293 57477 54294
subst 57548 57550 57485 57581 57582
refl 57545
law 57584
subst 57547 57539 57485 57583 57585
+ 1 57542
= 57543 57587
= 57541 1
* 51 57477
+ 26614 57590
* 51 57481
+ 26614 57592
= 57593 1
+ 51 57590
+ 51 57592
= 57596 238
= 57592 1
* 51 57476
+ 55 57599
* 51 57480
+ 239 57601
= 57602 1
+ 1 57599
+ 5 57601
= 57605 8
= 57601 1
* 51 1999
+ 55 57608
* 51 491
+ 239 57610
= 57611 1
+ 1 57608
+ 5 57610
= 57614 8
spec 56 1999 4030
refl 57613
law 57617
subst 57615 57608 1999 57616 57618
+ 1 57610
= 57611 57620
refl 57609
law 57622
subst 57621 55 1 54732 57623
subst 57612 57613 57476 57619 57624
spec 29148 1 29149
spec 29147 1999 57626
subst 57607 57609 57476 57625 57627
refl 57604
law 57629
subst 57606 57599 57476 57628 57630
+ 1 57601
= 57602 57632
refl 57600
law 57634
subst 57633 55 1 54732 57635
subst 57603 57604 57477 57631 57636
spec 29147 57476 57626
subst 57598 57600 57477 57637 57638
refl 57595
law 57640
subst 57597 57590 57477 57639 57641
+ 1 57592
= 57593 57643
refl 57591
law 57645
subst 57644 26614 51 26619 57646
subst 57594 57595 57478 57642 57647
spec 29144 57477 29150
subst 57589 57591 57478 57648 57649
refl 57540
law 57651
subst 57588 57538 57478 57650 57652
subst 57544 57545 57486 57586 57653
spec 4405 1 4406
spec 4404 57478 57655
subst 57484 57540 57486 57654 57656
subst 57484 57486 57287 57537 57657
* 238 57289
* 4401 57292
= 57660 4402
= 57292 1
* 238 238
* 4401 4401
= 57664 1
+ 238 57476
spec 4505 57476 56571
* 1 238
+ 29142 57668
* 51 4401
* 5 4401
+ 57670 57671
= 57672 1
+ 238 57668
+ 4401 57671
= 57675 4503
= 57671 1
+ 52 1999
+ 32299 491
+ 1 491
= 57679 57680
refl 57678
law 57682
subst 57681 52 1 32304 57683
spec 54293 1 54294
subst 57677 57678 57476 57684 57685
refl 57674
law 57687
subst 57676 57668 57476 57686 57688
+ 1 57671
= 57672 57690
= 57670 1
+ 26614 239
= 57693 1
+ 51 55
+ 51 239
= 57696 238
refl 57695
law 57698
subst 57697 55 1 54732 57699
+ 1 239
= 57693 57701
refl 29143
law 57703
subst 57702 26614 51 26619 57704
subst 57694 57695 238 57700 57705
spec 29144 1 29150
subst 57692 29143 238 57706 57707
refl 57669
law 57709
subst 57691 29142 238 57708 57710
subst 57673 57674 57666 57689 57711
spec 4404 238 57655
subst 57665 57669 57666 57712 57713
subst 57665 57666 57478 57667 57714
* 238 198
* 4401 6
= 57717 4402
refl 57716
law 57719
subst 57718 198 238 46661 57720
* 1 6
= 57292 57722
refl 57289
law 57724
subst 57723 198 238 46661 57725
subst 57662 57716 57663 57721 57726
subst 57662 57663 57478 57715 57727
refl 57659
law 57729
subst 57661 57289 57478 57728 57730
* 1 57292
= 57293 57732
refl 57290
law 57734
subst 57733 198 238 46661 57735
subst 57475 57659 57479 57731 57736
subst 57475 57479 57287 57658 57737
refl 57291
law 57739
subst 57474 57290 57287 57738 57740
subst 57296 57456 57297 57473 57741
subst 57296 57297 57288 57455 57742
subst 57295 57291 57288 57743 57740
+ 51 57476
* 4501 57745
+ 51 4401
+ 51 57480
* 57747 57748
= 57749 1
+ 1 57485
+ 51 57751
+ 57745 57752
+ 5 57487
+ 51 57754
+ 57748 57755
= 57756 1
+ 57476 57752
+ 51 57758
+ 57480 57755
+ 51 57760
= 57761 238
= 57760 1
+ 1999 57752
+ 1 57764
+ 491 57755
+ 5 57766
= 57767 8
= 57766 1
+ 1999 57751
+ 51 57770
+ 491 57754
+ 51 57772
= 57773 238
= 57772 1
spec 57509 57485 57510
subst 57775 57503 57285 57514 57776
refl 57771
law 57778
subst 57774 57770 57285 57777 57779
spec 57345 57751 57352
subst 57769 57771 57313 57780 57781
refl 57765
law 57783
subst 57768 57764 57313 57782 57784
spec 57516 57752 57517
subst 57763 57765 57314 57785 57786
subst 57763 57314 57287 57315 57787
refl 57759
law 57789
subst 57762 57758 57287 57788 57790
+ 57748 1
+ 51 57515
= 57792 57793
spec 4506 57476 4507
spec 57794 57752 57795
subst 57757 57759 57288 57791 57796
* 51 57745
* 238 57745
+ 57798 57799
* 51 57748
* 4401 57748
+ 57801 57802
= 57803 1
+ 57745 57799
+ 57748 57802
= 57806 57792
= 57802 1
+ 1 57281
+ 57745 57809
+ 5 57298
+ 57748 57811
= 57812 1
+ 57476 57809
+ 51 57814
+ 57480 57811
+ 51 57816
= 57817 238
= 57816 1
+ 1999 57809
+ 1 57820
+ 491 57811
+ 5 57822
= 57823 8
spec 57509 57281 57510
refl 57821
law 57826
subst 57824 57820 57485 57825 57827
spec 57516 57809 57517
subst 57819 57821 57751 57828 57829
refl 57815
law 57831
subst 57818 57814 57751 57830 57832
spec 57794 57809 57795
subst 57813 57815 57752 57833 57834
* 1 57745
+ 57798 57836
* 5 57748
+ 57801 57838
= 57839 1
+ 57745 57836
+ 57748 57838
= 57842 57792
= 57838 1
+ 52 57558
+ 32299 57560
= 57846 1
+ 1 57558
+ 5 57560
= 57849 8
refl 57848
law 57851
subst 57850 57558 57281 57567 57852
+ 1 57560
= 57846 57854
refl 57845
law 57856
subst 57855 52 1 32304 57857
subst 57847 57848 57809 57853 57858
spec 54293 57476 54294
subst 57844 57845 57809 57859 57860
refl 57841
law 57862
subst 57843 57836 57809 57861 57863
+ 1 57838
= 57839 57865
= 57801 1
+ 26614 57599
+ 26614 57601
= 57869 1
+ 51 57599
+ 51 57601
= 57872 238
refl 57871
law 57874
subst 57873 57599 57476 57628 57875
= 57869 57632
refl 57868
law 57878
subst 57877 26614 51 26619 57879
subst 57870 57871 57745 57876 57880
spec 29144 57476 29150
subst 57867 57868 57745 57881 57882
refl 57837
law 57884
subst 57866 57798 57745 57883 57885
subst 57840 57841 57810 57864 57886
spec 4404 57745 57655
subst 57808 57837 57810 57887 57888
subst 57808 57810 57752 57835 57889
refl 57805
law 57891
subst 57807 57799 57752 57890 57892
+ 1 57802
= 57803 57894
refl 57800
law 57896
subst 57895 57798 57745 57883 57897
subst 57804 57805 57753 57893 57898
* 57747 1
+ 55 4402
= 57900 57901
spec 4405 238 4406
spec 57902 57745 57903
subst 57750 57800 57753 57899 57904
subst 57750 57753 57288 57797 57905
* 198 1
s 57907
* 4501 57908
* 57747 57278
= 57910 57900
= 57278 1
+ 57476 51
+ 57480 51
= 57914 1
+ 51 1999
+ 1 57916
spec 55557 1999 55559
+ 1999 51
+ 1 57919
+ 491 51
+ 5 57921
= 57922 8
= 57343 57680
spec 15 1999 4030
spec 57924 51 57925
refl 57920
law 57927
subst 57923 57919 57916 57926 57928
spec 57516 51 57517
subst 57915 57920 57917 57929 57930
subst 57915 57917 57745 57918 57931
s 57476
= 1 57914
+ 57476 0
s 57935
+ 57480 0
s 57937
= 57938 198
add0 57476
law 57940
refl 57936
law 57942
subst 57939 57935 57476 57941 57943
addS 57476 0
law 57945
subst 57915 57936 57933 57944 57946
refl 57913
law 57948
subst 57934 57913 57933 57947 57949
= 57278 198
= 57277 1
* 238 1
* 4401 5
= 57954 1
+ 55 1999
+ 239 491
= 57957 57680
refl 57956
law 57959
subst 57958 55 1 54732 57960
spec 4404 1 57655
subst 57955 57956 57476 57961 57962
= 57277 64
refl 57907
law 57965
subst 57964 198 238 46661 57966
subst 57952 57953 57476 57963 57967
refl 57908
law 57969
subst 57951 57907 57476 57968 57970
subst 57912 57933 57913 57950 57971
subst 57912 57913 57745 57932 57972
refl 57909
law 57974
subst 57911 57908 57745 57973 57975
* 1 57278
= 57279 57977
s 198
= 50981 1
+ 238 51
+ 4401 51
= 57982 1
+ 51 2018
+ 51 13199
= 57985 238
refl 57984
law 57987
subst 57986 2018 238 46647 57988
spec 4505 51 56571
subst 57983 57984 4501 57989 57990
s 238
= 1 57982
+ 238 0
s 57994
+ 4401 0
s 57996
= 57997 198
add0 238
law 57999
refl 57995
law 58001
subst 57998 57994 238 58000 58002
addS 238 0
law 58004
subst 57983 57995 57992 58003 58005
refl 57981
law 58007
subst 57993 57981 57992 58006 58008
= 50981 198
refl 57979
law 58011
subst 58010 198 238 46661 58012
subst 57980 57992 57981 58009 58013
subst 57980 57981 4501 57991 58014
* 57979 57908
refl 58016
law 58017
subst 57978 57979 4501 58015 58018
subst 57280 57909 57746 57976 58019
subst 57280 57746 57288 57906 58020
subst 57280 57288 57291 57744 58021
subst 57276 198 5 48820 58022
mp 57270 57271 58023
intro 58024
mp 57267 4030 58025
intro 58026
gen 58027
mp 201 48813 58028
intro 58029
dne 58030
intro 58031
gen 58032
mp 499 57261 58033
intro 58034
spec 203 1 4030
mp 197 58036 42762
intro 58037
gen 58038
mp 490 58035 58039
intro 58040
imp 468 89
all 58042
= 52943 17
imp 58044 89
all 58045
imp 58046 89
imp 58047 89
imp 282 58048
imp 58049 89
imp 58050 89
all 58051
imp 58052 89
* 198 5
spec 452 58054 4030
spec 58053 17 58055
imp 292 89
all 58057
imp 58058 89
spec 58057 1 4030
imp 52950 292
* 532 1
+ 58062 5
= 58063 260
imp 58064 89
all 58065
imp 58066 89
imp 58067 89
imp 47439 58068
imp 58069 89
imp 58070 47448
all 58071
= 461 267
imp 58073 89
all 58074
imp 58075 89
imp 58076 89
imp 459 58077
imp 58078 89
imp 58079 47458
all 58080
all 58081
spec 481 117 4030
spec 58082 17 58083
spec 58072 5 58084
spec 58061 1 58085
mp 468 58086 4030
mp 477 58060 58087
intro 58088
mp 58059 4030 58089
intro 58090
gen 58091
mp 58043 58056 58092
intro 58093
dne 58094
gen 58095
gen 58096
gen 58097
mp 488 58041 58098
intro 58099
mp 467 4030 53077
intro 58101
dne 58102
mp 459 4030 58103
mp 465 4030 4030
intro 58105
intro 58106
mp 467 4030 58107
intro 58108
dne 58109
spec 612 1 4030
= 1 53090
subst 58112 461 132 4030 53098
subst 42484 461 470 53099 58113
mp 471 58111 58114
intro 58115
mp 614 4030 58116
intro 58117
gen 58118
mp 464 58110 58119
intro 58120
dne 58121
mp 474 58104 58122
intro 58123
intro 58124
gen 58125
gen 58126
gen 58127
gen 58128
mp 482 58100 58129
intro 58130
= 441 173
imp 58132 89
all 58133
imp 58134 89
imp 58135 89
imp 439 58136
imp 58137 89
imp 58138 89
all 58139
imp 58140 89
imp 451 58141
all 58142
= 48825 0
imp 58144 89
all 58145
imp 58146 89
imp 58147 89
imp 48824 58148
imp 58149 89
imp 58150 89
all 58151
imp 58152 89
ind 451
+ 58 0
= 58155 0
imp 58156 89
all 58157
imp 58158 89
imp 58159 89
imp 373 58160
imp 58161 89
spec 58151 0 4030
mp 373 4030 56536
* 198 0
+ 58165 0
= 58166 0
spec 58157 0 4030
* 6 0
+ 58169 0
= 58170 1
mul0 198
law 58172
add0 58165
law 58174
subst 58171 58165 0 58173 58175
mp 58167 58168 58176
intro 58177
mp 58159 58164 58178
intro 58179
mp 58162 58163 58180
intro 58181
mp 58153 58154 58182
+ 717 5
= 58184 254
imp 58185 89
all 58186
imp 58187 89
imp 58188 89
imp 48840 58189
imp 58190 89
imp 58191 89
all 58192
imp 58193 89
mp 445 4030 4030
intro 58195
intro 58196
mp 447 4030 58197
intro 58198
dne 58199
+ 53130 5
= 58201 707
imp 58202 89
all 58203
imp 58204 89
imp 58205 89
imp 48855 58206
imp 58207 89
imp 58208 89
all 58209
imp 58210 89
= 6 254
imp 58212 89
s 173
+ 58214 1
= 58215 707
imp 58216 89
all 58217
imp 58218 89
+ 717 173
= 58220 254
imp 58221 89
all 58222
imp 58223 89
imp 58224 89
imp 58219 58225
imp 58226 89
spec 58209 6 4030
imp 46143 89
= 50286 5
imp 58230 89
all 58231
imp 58232 89
imp 58229 58233
imp 1665 58234
spec 215 6 4030
spec 58235 254 58236
mp 52306 58237 4030
mp 58213 58238 4030
mp 58219 4030 58239
+ 440 6
= 58241 173
spec 58222 1 4030
+ 714 173
= 58244 1
s 441
s 53120
= 58247 198
refl 58246
law 58249
subst 58248 441 17 4030 58250
addS 440 5
law 58252
subst 58245 58246 173 58251 58253
mp 58242 58243 58254
intro 58255
mp 58224 58240 58256
intro 58257
mp 58227 58228 58258
intro 58259
mp 58211 4030 58260
intro 58261
+ 717 0
= 58263 254
imp 58264 89
all 58265
imp 58266 89
imp 58267 89
imp 41952 58268
imp 58269 89
spec 58209 0 4030
spec 373 117 4030
mp 41952 4030 58272
* 254 198
+ 58274 0
= 58275 173
spec 58265 198 4030
+ 53534 0
= 58278 1
+ 440 254
= 53378 1
+ 64 1
+ 64 173
= 58282 58283
= 1 707
= 1 173
refl 6
law 58287
subst 58286 6 254 4030 58288
refl 254
law 58290
subst 58285 254 6 58289 58291
+ 58 6
refl 58293
law 58294
subst 58284 6 254 58292 58295
subst 58281 58241 173 58254 58296
mulS 254 1
law 58298
add0 58274
law 58300
subst 58279 58274 58280 58299 58301
subst 58279 58280 173 58297 58302
mp 58276 58277 58303
intro 58304
mp 58267 58273 58305
intro 58306
mp 58270 58271 58307
intro 58308
mp 58211 4030 58309
intro 58310
mp 58213 58262 58311
intro 58312
dne 58313
mp 58211 4030 58314
intro 58315
gen 58316
mp 444 58200 58317
intro 58318
dne 58319
intro 58320
mp 447 4030 53268
intro 58322
dne 58323
mp 439 58321 58324
mp 58194 4030 58325
intro 58326
gen 58327
mp 450 4030 58328
intro 58329
dne 58330
intro 58331
gen 58332
mp 58143 58183 58333
gen 58334
mp 453 58131 58335
intro 58336
= 8 254
imp 58338 89
all 58339
imp 58340 89
imp 58341 421
imp 382 58342
all 58343
imp 58344 425
imp 58345 89
imp 58346 89
imp 382 58347
imp 58348 89
imp 58349 89
all 58350
imp 58351 89
imp 433 58352
all 58353
imp 1715 421
imp 382 58355
all 58356
imp 58357 205
imp 58358 89
imp 58359 89
imp 382 58360
imp 58361 89
imp 58362 89
all 58363
imp 58364 89
ind 433
= 59 173
imp 58367 89
all 58368
imp 58369 89
imp 1715 58370
imp 382 58371
all 58372
imp 107 89
imp 58373 58374
imp 58375 89
imp 58376 89
imp 373 58377
imp 58378 89
spec 58363 198 4030
spec 9080 1 9081
spec 9079 0 58381
mp 382 58382 4030
mp 1715 58383 4030
mp 9062 9063 58384
intro 58385
dne 58386
intro 58387
intro 58388
gen 58389
mp 58373 4030 58390
mp 107 58391 45193
intro 58392
mp 58376 58164 58393
intro 58394
mp 58379 58380 58395
intro 58396
mp 58365 58366 58397
= 8 707
imp 58399 89
all 58400
imp 58401 89
imp 58402 421
imp 382 58403
all 58404
imp 769 89
imp 58405 58406
imp 58407 89
imp 58408 89
imp 382 58409
imp 58410 89
imp 58411 89
all 58412
imp 58413 89
* 5 173
= 238 58415
imp 58416 89
all 58417
imp 58418 89
* 17 254
= 59 58420
imp 58421 89
all 58422
imp 58423 89
imp 58341 58424
imp 382 58425
all 58426
= 118 58415
imp 58428 89
all 58429
imp 58430 89
imp 58431 89
imp 58427 58432
imp 58433 89
imp 58434 89
imp 58419 58435
imp 58436 89
spec 58412 57722 4030
spec 389 1 4030
spec 388 6 58439
mp 382 58440 4030
spec 373 5 4030
mp 42782 58441 58442
mp 58419 4030 58443
imp 58286 89
= 70 117
imp 58446 89
all 58447
imp 58448 89
= 70 153
imp 58450 89
all 58451
imp 58452 89
imp 58449 58453
spec 402 1 4030
spec 401 5 58455
spec 58454 173 58456
imp 515 567
imp 382 58458
spec 58459 1 4030
mp 382 58460 4030
spec 404 17 55902
spec 214 173 53632
mp 58341 58463 4030
mp 58445 58464 4030
mp 439 58462 58465
mp 417 58461 58466
mp 421 58457 58467
mp 58424 4030 58468
intro 58469
= 64 58415
spec 58422 5 4030
= 25650 58420
subst 18795 1 173 4030 18804
* 1 254
= 440 58475
spec 66 173 4030
spec 58476 5 58477
subst 58473 173 1 58474 58478
mp 58471 58472 58479
intro 58480
mp 58424 4030 58481
intro 58482
mp 58445 58470 58483
intro 58484
dne 58485
intro 58486
intro 58487
gen 58488
mp 58427 4030 58489
= 8 58415
imp 58491 89
all 58492
imp 58493 89
spec 31364 1 31365
spec 43407 57722 58495
mp 126 58496 4030
spec 412 1 4030
spec 411 6 58498
mp 42782 58499 58442
mp 58494 58497 58500
mp 58431 58490 58501
intro 58502
mp 58434 58444 58503
intro 58504
mp 58437 58438 58505
intro 58506
intro 58507
mp 126 4030 4030
intro 58509
intro 58510
mp 426 4030 58511
intro 58512
dne 58513
mp 126 58508 58514
intro 58515
mp 424 4030 4030
intro 58517
intro 58518
mp 426 4030 58519
intro 58520
dne 58521
mp 424 58516 58522
intro 58523
mp 427 4030 4030
intro 58525
intro 58526
mp 429 4030 58527
intro 58528
dne 58529
mp 427 58524 58530
intro 58531
mp 429 4030 52272
intro 58533
dne 58534
mp 382 58532 58535
intro 58536
mp 430 58537 4030
mp 58414 4030 58538
intro 58539
gen 58540
mp 432 4030 58541
intro 58542
dne 58543
intro 58544
gen 58545
mp 58354 58398 58546
gen 58547
mp 435 58337 58548
intro 58549
= 118 41033
imp 58551 89
all 58552
imp 58553 89
imp 46773 126
imp 58554 58555
spec 43408 32299 43409
spec 58556 59 58557
= 5 32299
spec 29385 32299 29386
= 1 41031
refl 32299
law 58562
subst 58561 32299 5 46392 58563
mp 58559 58560 58564
mp 46731 58558 58565
= 46765 153
imp 58567 89
all 58568
imp 58569 89
imp 382 58570
imp 43462 58571
spec 46454 51 46464
spec 58572 1 58573
mp 26290 58574 26321
mp 382 58575 4030
mp 46783 58566 58576
intro 58577
gen 58578
gen 58579
mp 413 58550 58580
intro 58581
= 46120 13199
imp 58583 89
all 58584
imp 58585 89
= 4268 18
imp 58587 89
all 58588
imp 58589 89
imp 58590 3027
all 58591
spec 171 5 4030
spec 58592 1 58593
spec 169 51 58594
= 174 13199
imp 58596 89
all 58597
imp 58598 89
= 46120 173
imp 58600 89
all 58601
imp 58602 89
= 46133 254
imp 58604 89
all 58605
imp 58606 89
imp 1665 46137
imp 58607 58608
spec 46186 6 46187
spec 58609 2018 58610
= 13199 6
imp 46149 46137
spec 115 13199 4030
spec 58613 6 58614
subst 58286 6 4401 46160 58288
subst 46149 4401 6 58616 14425
mp 58612 58615 58617
mp 58603 58611 58618
= 7 13199
imp 58620 89
all 58621
imp 58622 89
imp 191 1665
imp 42492 58624
spec 23435 198 23436
spec 58625 2018 58626
mp 178 58627 4030
= 198 2018
spec 46643 2018 46644
subst 46648 2018 238 46647 46659
subst 46642 238 2018 58631 46661
mp 58629 58630 58632
mp 58623 58628 58633
mp 58599 58619 58634
mp 58586 58595 58635
intro 58636
gen 58637
gen 58638
mp 406 58582 58639
intro 58640
= 1775 500
imp 58642 89
all 58643
imp 58644 89
* 117 64
= 58646 69
spec 58643 64 4030
* 132 2511
= 58649 1
* 391 5
* 1442 17
= 58652 25650
refl 58651
law 58654
subst 58653 391 17 4030 58655
= 1 58652
spec 34378 5 40262
subst 58657 58651 58646 58658 58655
subst 58650 58651 69 58656 58659
mp 58647 58648 58660
intro 58661
mp 58645 4030 58662
intro 58663
gen 58664
mp 394 4030 58665
intro 58666
dne 58667
intro 58668
gen 58669
gen 58670
gen 58671
mp 403 58641 58672
intro 58673
+ 26614 1
= 58675 69
imp 58676 89
all 58677
imp 58678 89
= 238 26614
imp 58680 89
all 58681
imp 58682 89
= 58675 5
imp 58684 89
all 58685
imp 58686 89
imp 58687 382
imp 58683 58688
spec 9080 26614 9081
spec 58689 59 58690
= 51 26614
= 51 1
imp 58693 382
spec 115 51 4030
spec 58694 26614 58695
= 1 26614
refl 26614
law 58698
subst 58697 26614 51 26619 58699
mp 58692 58696 58700
mp 58683 58691 58701
= 58675 153
imp 58703 89
all 58704
imp 58705 89
imp 382 58706
imp 641 58707
= 7439 1442
imp 58709 89
all 58710
imp 58711 89
imp 113 58712
imp 511 58713
all 58714
spec 7454 5 7455
spec 58715 51 58716
spec 58708 1 58717
mp 378 58718 4030
mp 382 58719 4030
mp 58679 58702 58720
intro 58721
intro 58722
gen 58723
gen 58724
mp 390 58674 58725
intro 58726
gen 42788
mp 374 58727 58728
intro 58729
= 51 230
imp 58731 89
all 58732
imp 58733 89
imp 58734 89
imp 228 58735
imp 58736 89
= 51 269
imp 58738 89
all 58739
imp 58740 89
imp 58741 89
imp 266 58742
imp 58743 89
+ 42986 2632
s 58745
+ 58746 1
= 58747 302
imp 58748 89
all 58749
imp 58750 89
+ 307 58745
= 51 58752
imp 58753 89
all 58754
imp 58755 89
imp 58756 89
imp 58751 58757
imp 58758 89
+ 17 29774
s 58760
+ 58761 1
= 58762 321
imp 58763 89
all 58764
imp 58765 89
+ 326 58760
= 283 58767
imp 58768 89
all 58769
imp 58770 89
imp 58771 89
imp 58766 58772
imp 58773 89
imp 58774 89
imp 58759 58775
imp 58776 89
imp 292 58777
imp 58744 58778
imp 259 58779
all 58780
all 58781
all 58782
imp 58737 344
imp 58784 89
imp 58785 89
imp 58783 58786
imp 58787 89
imp 58788 89
imp 253 58789
imp 58790 89
imp 58791 89
imp 58737 58792
imp 58793 89
imp 58794 89
all 58795
imp 58796 89
imp 58797 89
all 58798
imp 58799 89
imp 58800 89
all 58801
imp 58802 89
spec 365 51 4030
s 26614
= 222 58805
imp 58806 89
all 58807
imp 58808 89
* 1 58805
+ 58810 51
= 51 58811
imp 58812 89
all 58813
imp 58814 89
imp 58815 89
imp 58809 58816
imp 58817 89
* 254 51
s 58819
= 174 58820
imp 58821 89
all 58822
imp 58823 89
* 1 58820
+ 58825 17
= 51 58826
imp 58827 89
all 58828
imp 58829 89
imp 58830 89
imp 58824 58831
imp 58832 89
s 30029
+ 58834 1
* 300 51
s 58836
= 58835 58837
imp 58838 89
all 58839
imp 58840 89
* 1 58837
+ 58842 30029
= 51 58843
imp 58844 89
all 58845
imp 58846 89
imp 58847 89
imp 58841 58848
imp 58849 89
s 29972
+ 58851 1
= 58852 321
imp 58853 89
all 58854
imp 58855 89
+ 326 29972
= 283 58857
imp 58858 89
all 58859
imp 58860 89
imp 58861 89
imp 58856 58862
imp 58863 89
imp 58864 89
imp 58850 58865
imp 58866 89
imp 292 58867
imp 58833 58868
imp 259 58869
all 58870
all 58871
all 58872
imp 58818 344
imp 58874 89
imp 58875 89
imp 58873 58876
imp 58877 89
imp 58878 89
imp 253 58879
imp 58880 89
imp 58881 89
imp 58818 58882
imp 58883 89
imp 58884 89
all 58885
imp 58886 89
imp 58887 89
all 58888
imp 58889 89
spec 58801 51 4030
= 0 246
imp 58892 89
all 58893
imp 58894 89
imp 58895 89
imp 244 58896
imp 58897 89
= 0 285
imp 58899 89
all 58900
imp 58901 89
imp 58902 89
imp 282 58903
imp 58904 89
+ 3107 1749
s 58906
+ 58907 1
= 58908 58837
imp 58909 89
all 58910
imp 58911 89
+ 58842 58906
= 51 58913
imp 58914 89
all 58915
imp 58916 89
imp 58917 89
imp 58912 58918
imp 58919 89
+ 17 1303
s 58921
+ 58922 1
= 58923 321
imp 58924 89
all 58925
imp 58926 89
+ 326 58921
= 0 58928
imp 58929 89
all 58930
imp 58931 89
imp 58932 89
imp 58927 58933
imp 58934 89
imp 58935 89
imp 58920 58936
imp 58937 89
imp 58905 58938
imp 58833 58939
imp 259 58940
all 58941
all 58942
all 58943
imp 58898 89
imp 58818 58945
imp 58946 89
imp 58947 89
imp 58944 58948
imp 58949 89
imp 58950 89
imp 58898 58951
imp 58952 89
imp 58953 89
imp 58818 58954
imp 58955 89
imp 58956 89
all 58957
imp 58958 89
spec 58888 0 4030
= 238 58805
imp 58961 89
all 58962
imp 58963 89
+ 58810 0
= 0 58965
imp 58966 89
all 58967
imp 58968 89
imp 58969 89
imp 58964 58970
imp 58971 89
= 7 58820
imp 58973 89
all 58974
imp 58975 89
+ 58825 5
= 0 58977
imp 58978 89
all 58979
imp 58980 89
imp 58981 89
imp 58976 58982
imp 58983 89
s 1443
+ 58985 1
= 58986 58837
imp 58987 89
all 58988
imp 58989 89
+ 58842 1443
= 51 58991
imp 58992 89
all 58993
imp 58994 89
imp 58995 89
imp 58990 58996
imp 58997 89
s 1449
+ 58999 1
= 59000 58837
imp 59001 89
all 59002
imp 59003 89
+ 58842 1449
= 0 59005
imp 59006 89
all 59007
imp 59008 89
imp 59009 89
imp 59004 59010
imp 59011 89
imp 59012 89
imp 58998 59013
imp 59014 89
imp 58984 59015
imp 58833 59016
imp 259 59017
all 59018
all 59019
all 59020
imp 58972 89
imp 58818 59022
imp 59023 89
imp 59024 89
imp 59021 59025
imp 59026 89
imp 59027 89
imp 58972 59028
imp 59029 89
imp 59030 89
imp 58818 59031
imp 59032 89
spec 58957 51 4030
+ 221 0
= 59035 58805
spec 58807 0 4030
= 59035 1
= 1 58805
= 58805 1
= 58805 198
refl 58805
law 59042
subst 59041 26614 51 26619 59043
subst 59040 221 4376 4427 59044
subst 59039 58805 4376 59045 59043
= 59035 32310
refl 59035
law 59048
subst 59047 221 4376 4427 59049
subst 59038 4540 4376 4544 59050
subst 59038 4376 58805 59046 59051
mp 59036 59037 59052
intro 59053
mp 58809 4030 59054
* 0 58805
+ 59056 51
= 51 59057
spec 58813 0 4030
= 1 59057
= 59057 1
= 59057 2018
= 59056 1
* 0 4376
spec 49 4376 4030
= 59056 48
refl 59056
law 59067
subst 59066 58805 4376 59045 59068
subst 59063 59064 0 59065 59069
refl 59057
law 59071
subst 59062 59056 0 59070 59072
subst 59061 39657 51 39658 59073
subst 59060 59057 51 59074 59072
mp 59058 59059 59075
intro 59076
mp 58815 59055 59077
intro 59078
mp 58818 4030 59079
= 4376 58805
spec 58962 51 4030
mp 59081 59082 59046
intro 59083
mp 58964 4030 59084
+ 59056 0
= 0 59086
spec 58967 0 4030
= 1 59086
= 59086 1
+ 0 0
add0 0
law 59092
= 59086 32310
refl 59086
law 59095
subst 59094 59056 0 59070 59096
subst 59090 59091 0 59093 59097
subst 59089 59086 0 59098 59096
mp 59087 59088 59099
intro 59100
mp 58969 59085 59101
intro 59102
mp 58972 4030 59103
= 255 117
imp 59105 89
all 59106
imp 59107 89
spec 186 17 4030
= 708 0
imp 59110 89
all 59111
imp 59112 89
imp 102 22310
imp 59113 59114
spec 48148 0 48149
spec 59115 17 59116
mp 259 59117 4030
mp 41960 59118 41964
mp 59108 59109 59119
intro 59120
dne 59121
intro 59122
intro 59123
intro 59124
gen 59125
gen 59126
gen 59127
mp 59021 4030 59128
mp 58972 59080 59103
intro 59130
mp 59024 59129 59131
intro 59132
mp 59027 59104 59133
intro 59134
mp 59030 59080 59135
intro 59136
mp 59033 59034 59137
intro 59138
mp 58959 58960 59139
intro 59140
mp 58890 58891 59141
intro 59142
mp 58803 58804 59143
intro 59144
gen 59145
gen 59146
mp 369 58730 59147
intro 59148
spec 23435 1 23436
spec 43329 5 59150
spec 52666 1 52667
mp 113 59152 4030
mp 192 59153 4030
mp 191 59151 59154
mp 209 59155 4030
mp 23425 23426 59156
intro 59157
dne 59158
intro 59159
intro 59160
gen 59161
gen 59162
mp 220 59149 59163
intro 59164
mp 197 58036 4030
spec 1682 1 4030
= 48662 1
= 1 138
refl 140
law 59170
subst 59169 140 17 4030 59171
subst 1099 17 140 59172 26588
= 48662 133
+ 51 7632
+ 117 198
+ 132 6
= 1 59177
= 59177 1
+ 117 238
+ 132 4401
= 59181 1
+ 51 118
+ 51 4267
= 59184 238
refl 59183
law 59186
subst 59185 118 7632 9012 59187
+ 132 238
+ 51 133
= 59189 59190
spec 54608 51 54609
spec 59191 1 59192
subst 59182 59183 59175 59188 59193
= 59177 133
refl 59176
law 59196
subst 59195 198 238 46661 59197
subst 59179 59180 59175 59194 59198
subst 59178 59176 59175 59199 59197
+ 54368 5
= 59201 1
+ 54368 1
= 59203 59190
spec 4506 117 4507
spec 59204 1 59205
subst 59202 59183 59175 59188 59206
= 48662 13
refl 255
law 59209
subst 59208 254 41028 55132 59210
subst 59168 46680 59175 59207 59211
subst 59168 59175 59176 59200 59212
subst 59174 198 5 48820 59213
subst 59168 140 17 59173 59214
mp 1144 59167 59215
intro 59216
mp 1684 4030 59217
intro 59218
gen 59219
mp 201 59166 59220
intro 59221
dne 59222
mp 1147 4030 59223
intro 59224
= 117 118
subst 59226 0 1 42760 43585
subst 17904 25 5 4030 59227
mp 37 4030 59228
intro 59229
dne 59230
mp 1147 4030 59231
intro 59232
mp 197 59225 59233
intro 59234
dne 59235
mp 1147 4030 59236
intro 59237
gen 59238
mp 112 4030 59239
intro 59240
dne 59241
intro 59242
intro 59243
gen 59244
gen 59245
mp 216 59165 59246
intro 59247
= 8 173
imp 59249 89
all 59250
imp 59251 89
imp 2933 59252
all 59253
imp 211 59254
all 59255
imp 102 89
imp 59257 1715
all 59258
ind 211
mp 102 4030 29675
intro 59261
dne 59262
intro 59263
gen 59264
mp 59259 59260 59265
= 25 254
imp 59267 89
all 59268
imp 59269 89
spec 180 1 4030
spec 179 17 59271
imp 58406 515
spec 59273 1 4030
imp 769 42463
spec 180 17 4030
spec 59275 1 59276
mp 126 59277 4030
subst 22310 198 5 48820 59278
mp 1147 4030 59279
intro 59280
mp 425 59274 59281
mp 417 59272 59282
subst 58402 198 5 48820 59283
mp 59270 4030 59284
intro 59285
gen 59286
mp 201 59166 59287
intro 59288
dne 59289
mp 59252 4030 59290
intro 59291
spec 102 6 4030
subst 58341 0 1 42760 59293
mp 59252 4030 59294
intro 59295
mp 197 59292 59296
intro 59297
dne 59298
intro 59299
gen 59300
intro 59301
gen 59302
mp 59256 59266 59303
mp 212 59248 59304
intro 59305
= 198 0
imp 59307 89
= 6 198
imp 59309 89
all 59310
imp 59311 89
imp 59308 59312
imp 203 59313
all 59314
imp 42741 89
= 0 198
imp 59317 89
all 59318
imp 59319 89
imp 59316 59320
ind 203
mp 42741 4030 12304
intro 59323
dne 59324
intro 59325
mp 59321 59322 59326
= 198 198
spec 59310 1 4030
refl 198
law 59330
mp 59328 59329 59331
intro 59332
intro 59333
intro 59334
gen 59335
mp 59315 59327 59336
mp 204 59306 59337
intro 59338
mp 191 59151 4030
spec 114 5 46742
mp 18795 59341 18907
mp 209 59340 59342
mp 23425 23426 59343
intro 59344
intro 59345
gen 59346
gen 59347
mp 195 59339 59348
intro 59349
nz 1
law 59351
+ 5 198
= 59353 43690
+ 1 6
= 59355 32310
= 6 0
imp 59356 59357
+ 1 173
= 59359 13
= 173 5
imp 59360 59361
all 59362
spec 46 198 4030
spec 59363 0 59364
spec 59358 5 59365
+ 17 6
= 59367 1
subst 56551 5 43690 43696 4030
+ 17 4401
= 59370 1
+ 17 238
= 59372 56559
spec 54462 51 54463
spec 59373 1 59374
subst 59371 4504 56548 56558 59375
= 59367 25
refl 59353
law 59378
subst 59377 198 238 46661 59379
subst 59368 55556 56548 59376 59380
subst 59368 56548 7 56569 59381
subst 59368 7 43690 59369 59382
mp 59354 59366 59383
mp 59307 59352 59384
mp 89 4030 59385
intro 59386
gen 59387
mp 184 4030 59388
intro 59389
dne 59390
intro 59391
gen 59392
mp 187 59350 59393
intro 59394
spec 42490 1 4030
= 44555 198
subst 1119 5 25 43560 18906
+ 51 42
= 1 1138
= 1138 1
+ 42 51
+ 1832 51
= 59403 1
+ 1 14401
spec 55557 17 55559
+ 1 1997
+ 5 14445
= 59408 8
refl 59407
law 59410
subst 59409 1997 14401 40740 59411
= 43351 54460
spec 22 17 54187
spec 59413 51 59414
subst 59404 59407 59405 59412 59415
subst 59404 59405 59399 59406 59416
s 42
= 1 59403
+ 42 0
s 59420
+ 1832 0
s 59422
= 59423 198
add0 42
law 59425
refl 59421
law 59427
subst 59424 59420 42 59426 59428
addS 42 0
law 59430
subst 59404 59421 59418 59429 59431
refl 59402
law 59433
subst 59419 59402 59418 59432 59434
= 1138 198
refl 48705
law 59437
subst 59436 25 42 42929 59438
subst 59401 59418 59402 59435 59439
subst 59401 59402 59399 59417 59440
subst 59400 48705 59399 59441 59438
+ 41028 5
= 59443 1
+ 51 140
= 59445 238
refl 56559
law 59447
subst 59446 25 42 42929 59448
= 46680 59183
spec 4506 17 4507
spec 59450 1 59451
subst 59444 56559 59399 59449 59452
= 44555 13
refl 174
law 59455
subst 59454 173 14401 56928 59456
subst 48710 46631 59399 59453 59457
subst 48710 59399 48705 59442 59458
subst 59397 25 5 59398 59459
mp 175 59396 59460
intro 59461
mp 42492 4030 59462
intro 59463
gen 59464
mp 112 4030 59465
intro 59466
dne 59467
intro 59468
gen 59469
gen 59470
mp 181 59395 59471
intro 59472
spec 135 1 4030
+ 118 5
= 59475 18
= 4268 118
= 4267 117
imp 59477 59478
= 43474 8
= 43473 5
imp 59480 59481
all 59482
spec 40 118 4030
spec 59483 17 59484
spec 59479 5 59485
+ 4267 17
= 59487 1
+ 1 1832
+ 138 5
= 1 59490
= 59490 1
+ 1748 5
= 59493 1
+ 5 7632
spec 32 117 54478
+ 17 4267
= 59497 25
refl 54460
law 59499
subst 59498 118 7632 9012 59500
+ 17 133
= 43360 59502
spec 54145 117 54146
spec 59503 1 59504
subst 59494 54460 59495 59501 59505
subst 59494 59495 59489 59496 59506
= 59490 13
refl 164
law 59509
subst 59508 140 1832 43199 59510
subst 59492 43351 59489 59507 59511
subst 59491 164 59489 59512 59510
+ 7632 5
+ 7636 17
= 59515 1
+ 1 140
+ 5 138
= 59518 8
refl 59517
law 59520
subst 59519 140 1832 43199 59521
+ 7636 1
= 59523 40890
spec 22 117 54187
spec 59524 5 59525
subst 59516 59517 59489 59522 59526
= 59487 42
refl 59475
law 59529
subst 59528 118 7632 9012 59530
subst 59488 59514 59489 59527 59531
subst 59488 59489 164 59513 59532
subst 59488 164 18 4030 59533
mp 59476 59486 59534
mp 119 59474 59535
intro 59536
mp 137 4030 59537
intro 59538
gen 59539
mp 167 4030 59540
intro 59541
dne 59542
intro 59543
gen 59544
gen 59545
gen 59546
mp 172 59473 59547
intro 59548
+ 2164 1
= 59550 151
imp 59551 89
all 59552
imp 59553 89
+ 33479 1
= 59555 2164
imp 59556 89
all 59557
imp 59558 89
+ 2003 1775
+ 2164 59560
= 59561 151
spec 59557 59560 4030
+ 34421 64
+ 33479 59564
= 59565 2006
subst 12313 623 132 4030 12319
subst 3386 132 623 59567 23411
* 10545 5
+ 34421 59569
+ 33479 59570
* 10545 1
= 59571 59572
subst 9008 118 17 4030 9014
subst 1099 17 118 59574 26588
= 59571 1
+ 2003 34259
+ 13218 59577
+ 64 59578
* 623 118
* 10545 4267
= 1 59581
= 59581 1
* 12312 7632
+ 17 260
* 59585 7636
= 59586 1
+ 64 2003
+ 13218 34259
+ 59588 59589
+ 2511 34421
+ 1303 34269
+ 59591 59592
= 59593 1
+ 2003 59589
+ 64 59595
+ 34421 59592
+ 2511 59597
= 59598 54828
+ 34421 41742
+ 1303 41676
= 59600 59601
spec 56972 13218 56973
spec 59602 34259 59603
refl 59596
law 59605
subst 59599 59595 59578 59604 59606
+ 59591 1
+ 2511 41676
= 59608 59609
spec 54931 2003 54932
spec 59610 59589 59611
subst 59594 59596 59579 59607 59612
* 5 7632
* 283 7632
+ 59614 59615
* 17 7636
* 260 7636
+ 59617 59618
= 59619 1
+ 59588 59615
+ 59591 59618
= 59622 59608
= 59618 1
+ 1304 2164
+ 3517 33479
= 59626 1
+ 13218 2164
+ 1303 33479
= 59629 41742
refl 59628
law 59631
subst 59630 2164 34259 34292 59632
+ 1 33479
= 59626 59634
refl 59625
law 59636
subst 59635 1304 13218 41753 59637
subst 59627 59628 59589 59633 59638
spec 34719 1 34720
spec 14998 117 59640
subst 59624 59625 59589 59639 59641
refl 59621
law 59643
subst 59623 59615 59589 59642 59644
+ 1 59618
= 59619 59646
= 59617 1
+ 59 2003
+ 69 34421
= 59650 41677
refl 59649
law 59652
subst 59651 59 64 40185 59653
spec 40205 1 40206
spec 72 117 59655
subst 59648 59649 59588 59654 59656
refl 59616
law 59658
subst 59647 59614 59588 59657 59659
subst 59620 59621 59590 59645 59660
* 59585 1
+ 70 3519
= 59662 59663
* 140 1
+ 391 59
= 59665 59666
all 59667
spec 80 5 4030
spec 59668 283 59669
spec 59664 7632 59670
subst 59587 59616 59590 59661 59671
subst 59587 59590 59579 59613 59672
* 12312 118
* 59585 4267
= 59675 59662
refl 59674
law 59677
subst 59676 118 7632 9012 59678
* 1 4267
= 59581 59680
refl 59580
law 59682
subst 59681 623 12312 12317 59683
subst 59583 59674 59584 59679 59684
subst 59583 59584 59579 59673 59685
subst 59582 59580 59579 59686 59683
+ 13218 2003
+ 64 59688
+ 34259 59689
+ 1303 34421
+ 2511 59691
+ 34269 59692
= 59693 1
+ 34259 59688
+ 64 59695
+ 34269 59691
+ 2511 59697
= 59698 54828
= 59697 1
+ 34259 2003
+ 13218 59701
+ 34269 34421
+ 1303 59703
= 59704 41742
spec 34408 2003 34409
refl 59702
law 59707
subst 59705 59701 59577 59706 59708
+ 34269 41742
+ 1303 34406
= 59710 59711
+ 35224 8
+ 35224 1
+ 5 59714
= 59713 59715
all 59716
spec 34 34259 4030
spec 59717 13218 59718
spec 59712 2003 59719
subst 59700 59702 59578 59709 59720
refl 59696
law 59722
subst 59699 59695 59578 59721 59723
+ 34269 54828
+ 2511 34406
= 59725 59726
spec 59717 64 59718
spec 59727 59688 59728
subst 59694 59696 59579 59724 59729
* 623 1
+ 2003 59731
+ 34259 59732
+ 34269 59570
= 59734 34406
= 59570 1
+ 64 13218
+ 2003 59737
+ 2511 1303
+ 34421 59739
= 59740 1
+ 2003 13218
+ 64 59742
+ 34421 1303
+ 2511 59744
= 59745 54828
spec 41678 13218 41679
refl 59743
law 59748
subst 59746 59742 59688 59747 59749
+ 34421 54828
= 59751 59609
spec 56972 64 56973
spec 59752 13218 59753
subst 59741 59743 59689 59750 59754
= 59570 41676
= 59569 1
* 12312 1
* 59585 5
= 59759 1
+ 59 1304
+ 69 3517
= 59762 1
+ 64 1304
+ 2511 3517
= 59765 54828
refl 59764
law 59767
subst 59766 1304 13218 41753 59768
= 59762 41788
refl 59761
law 59771
subst 59770 59 64 40185 59772
subst 59763 59764 59737 59769 59773
spec 59664 1 59670
subst 59760 59761 59737 59774 59775
= 59569 64
refl 59731
law 59778
subst 59777 623 12312 12317 59779
subst 59757 59758 59737 59776 59780
refl 59732
law 59782
subst 59756 59731 59737 59781 59783
subst 59736 59738 59689 59755 59784
refl 59733
law 59786
subst 59735 59732 59689 59785 59787
+ 1 59570
= 59571 59789
+ 2164 59732
refl 59791
law 59792
subst 59790 2164 34259 34292 59793
subst 59576 59733 59690 59788 59794
subst 59576 59690 59579 59730 59795
subst 59576 59579 59580 59687 59796
subst 59573 118 17 59575 59797
subst 59566 623 132 59568 59798
mp 59562 59563 59799
intro 59800
mp 59559 4030 59801
intro 59802
gen 59803
mp 121 4030 59804
intro 59805
dne 59806
mp 59554 4030 59807
intro 59808
gen 59809
mp 136 4030 59810
intro 59811
dne 59812
intro 59813
intro 59814
gen 59815
gen 59816
gen 59817
gen 59818
mp 163 59549 59819
intro 59820
+ 10534 1
= 59822 138
imp 59823 89
all 59824
imp 59825 89
+ 10628 1
= 59827 10534
imp 59828 89
all 59829
imp 59830 89
+ 10534 8
= 59832 138
spec 59829 8 4030
+ 10628 18
= 59835 7632
= 59835 43482
= 59835 1
+ 5 2631
+ 1 59839
+ 623 118
+ 10545 4267
= 1 59842
= 59842 1
+ 12312 7632
+ 59585 7636
= 59846 1
+ 1 2631
+ 5 59848
spec 32 2631 54478
+ 283 7632
+ 5 59851
+ 260 7636
+ 17 59853
= 59854 25
= 59853 1
+ 1 10534
+ 5 10628
= 59858 8
spec 12315 117 12316
refl 59857
law 59861
subst 59859 10534 2631 59860 59862
spec 34917 1 34918
spec 35409 117 59864
subst 59856 59857 59848 59863 59865
refl 59852
law 59867
subst 59855 59851 59848 59866 59868
+ 59585 1
+ 17 2951
= 59870 59871
spec 54145 283 54146
spec 59872 7632 59873
subst 59847 59852 59849 59869 59874
subst 59847 59849 59840 59850 59875
+ 12312 118
+ 59585 4267
= 59878 59870
refl 59877
law 59880
subst 59879 118 7632 9012 59881
+ 1 4267
= 59842 59883
refl 59841
law 59885
subst 59884 623 12312 12317 59886
subst 59844 59877 59845 59882 59887
subst 59844 59845 59840 59876 59888
subst 59843 59841 59840 59889 59886
+ 2631 13
+ 13169 43327
= 59892 1
+ 1 12312
+ 117 59894
+ 5 59585
+ 132 59896
= 59897 1
+ 117 12312
+ 1 59899
+ 132 59585
+ 5 59901
= 59902 8
+ 132 25
= 59904 59502
spec 54608 5 54609
spec 59905 283 59906
refl 59900
law 59908
subst 59903 59899 59839 59907 59909
spec 40891 12312 54616
subst 59898 59900 59840 59910 59911
+ 283 13
+ 117 59913
+ 260 43327
+ 132 59915
= 59916 133
= 59915 1
+ 1 623
+ 5 10545
= 59920 8
refl 59919
law 59922
subst 59921 623 12312 12317 59923
spec 35409 5 59864
subst 59918 59919 59894 59924 59925
refl 59914
law 59927
subst 59917 59913 59894 59926 59928
+ 13169 1
+ 132 2951
= 59930 59931
= 4280 54605
all 59933
spec 23 117 4030
spec 59934 283 59935
spec 59932 13 59936
subst 59893 59914 59895 59929 59937
subst 59893 59895 59840 59912 59938
+ 2631 8
+ 13169 18
= 59941 59930
refl 59940
law 59943
subst 59942 8 13 44059 59944
+ 1 18
= 59835 59946
refl 59832
law 59948
subst 59947 10534 2631 59860 59949
subst 59838 59940 59891 59945 59950
subst 59838 59891 59840 59939 59951
subst 59838 59840 59841 59890 59952
subst 59837 118 17 59575 59953
subst 59836 623 132 59568 59954
mp 59833 59834 59955
intro 59956
mp 59831 4030 59957
intro 59958
gen 59959
mp 121 4030 59960
intro 59961
dne 59962
mp 59826 4030 59963
intro 59964
gen 59965
mp 136 4030 59966
intro 59967
dne 59968
intro 59969
intro 59970
gen 59971
gen 59972
gen 59973
gen 59974
mp 150 59821 59975
intro 59976
= 40889 17
spec 29231 8 4030
+ 283 18
= 59980 1
= 59980 13
= 1 43473
subst 59983 4267 117 4030 51946
subst 2890 117 4267 59984 9103
+ 1 7636
+ 43473 5
= 1 59987
= 59987 1
+ 7743 5
= 59990 1
+ 5 9009
spec 32 132 54478
+ 17 623
= 59994 25
spec 35242 1 35243
refl 40890
law 59997
subst 59995 133 9009 59996 59998
+ 17 4285
= 43372 60000
spec 54145 132 54146
spec 60001 1 60002
subst 59991 40890 59992 59999 60003
subst 59991 59992 59986 59993 60004
= 59987 13
spec 35242 5 35243
refl 4268
law 60008
subst 60006 4267 7636 60007 60009
subst 59989 59523 59986 60005 60010
subst 59988 4268 59986 60011 60009
+ 132 13
+ 283 43327
= 60014 1
+ 5 43473
= 60016 8
refl 59883
law 60018
subst 60017 4267 7636 60007 60019
spec 35410 1 35411
spec 54607 5 60021
subst 60015 59883 59986 60020 60022
= 59980 4285
refl 40889
law 60025
subst 60024 8 13 44059 60026
subst 59981 60013 59986 60023 60027
subst 59981 59986 4268 60012 60028
subst 59982 4267 117 59985 60029
subst 59981 118 17 59575 60030
mp 59978 59979 60031
intro 60032
mp 29233 4030 60033
intro 60034
gen 60035
mp 121 4030 60036
intro 60037
dne 60038
mp 3027 4030 60039
intro 60040
gen 60041
mp 121 4030 60042
intro 60043
dne 60044
intro 60045
intro 60046
gen 60047
gen 60048
gen 60049
mp 131 59977 60050
intro 60051
= 43690 1
spec 111 0 4030
= 18926 1
subst 60055 5 1 4030 43693
mp 60053 60054 60056
intro 60057
intro 60058
gen 60059
gen 60060
mp 116 60052 60061
intro 60062
= 2018 198
spec 105 51 4030
= 1 6
subst 60066 198 238 46661 59331
subst 46649 238 198 60067 46647
mp 60064 60065 60068
intro 60069
gen 60070
mp 108 60063 60071
intro 60072
spec 100 1 4030
mp 3 60074 32155
intro 60075
gen 60076
mp 103 60073 60077
intro 60078
= 32310 1
spec 95 0 4030
mp 60080 60081 32312
intro 60082
gen 60083
mp 98 60079 60084
intro 60085
= 18434 0
spec 90 0 4030
mp 60087 60088 32315
intro 60089
gen 60090
mp 93 60086 60091
intro 60092
* 69 198
* 5 198
* 17 60095
= 60094 60096
imp 84 60097
all 60098
* 59 0
* 5 18434
= 60100 60101
ind 84
* 69 0
= 60104 1
= 31315 70
= 1 31323
refl 18434
law 60108
subst 60107 18434 0 32315 60109
refl 31323
law 60111
subst 60106 0 18434 60110 60112
= 1 31315
mul0 5
law 60115
subst 60114 31323 0 60116 60112
subst 17408 31323 60101 60113 60117
mul0 59
law 60119
subst 60105 0 60101 60118 60120
mp 60102 60103 60121
* 500 6
= 60123 1
+ 82 69
+ 39773 500
= 60126 1
+ 83 69
+ 57204 500
= 60129 1
+ 59 5
* 17 60131
+ 69 17
* 117 60133
= 60134 391
* 17 6
= 1 60136
mulS 5 1
law 60138
refl 60095
law 60140
subst 60137 60095 60131 60139 60141
refl 60132
law 60143
subst 60135 60131 60095 60142 60144
= 1 60134
* 117 1084
+ 57204 391
= 60147 60148
spec 40062 59 40063
spec 60149 5 60150
subst 60146 60132 60128 60151 60144
subst 60130 60132 60096 60145 60152
= 60126 56363
refl 60125
law 60155
subst 60154 82 83 4030 60156
subst 60127 60128 60096 60153 60157
mulS 69 1
law 60159
subst 60124 60125 60096 60158 60160
intro 60161
gen 60162
mp 60099 60122 60163
gen 60164
gen 60165
mp 87 60093 60166
intro 60167
* 1805 5
= 60169 1
* 1 18
* 5 1805
= 60172 1
+ 25650 64
+ 2003 2511
= 60175 1
+ 70 64
+ 153 2511
= 60178 41987
spec 66 1 4030
spec 65 5 60180
refl 60177
law 60182
subst 60179 64 59 60181 60183
+ 1 2511
= 60175 60185
spec 65 17 60180
refl 60174
law 60188
subst 60186 25650 70 60187 60189
subst 60176 60177 77 60184 60190
* 5 118
+ 2003 59
= 60192 60193
spec 73 17 54279
spec 60194 5 60195
subst 60173 60174 77 60191 60196
* 1805 1
* 1 1805
= 60198 60199
spec 66 18 4030
spec 60200 1 60201
subst 60170 60171 77 60197 60202
gen 60203
gen 60204
gen 60205
mp 81 60168 60206
intro 60207
* 17 59353
* 17 198
+ 69 60210
= 60209 60211
imp 72 60212
all 60213
* 5 32310
+ 59 31323
= 60215 60216
ind 72
* 17 43690
= 60219 1
= 69 1
+ 59 0
+ 69 0
= 60223 1084
refl 60222
law 60225
subst 60224 0 31323 60117 60226
= 1 60223
add0 59
law 60229
subst 60228 60222 59 60230 60226
subst 60221 60222 60216 60227 60231
= 60219 70
refl 60215
law 60234
subst 60233 32310 1 32312 60235
subst 60220 59 60216 60232 60236
mp 60217 60218 60237
* 117 59367
= 60239 1
* 17 9
* 117 44441
= 60242 1
+ 68 17
* 117 18
+ 60245 117
= 60246 1
+ 71 17
+ 500 153
+ 60249 117
= 60250 1
+ 70 17
+ 69 60252
+ 153 117
+ 500 60254
= 60255 1875
* 117 6
= 1 60257
mulS 17 1
law 60259
refl 60210
law 60261
subst 60258 60210 60252 60260 60262
refl 60253
law 60264
subst 60256 60252 60210 60263 60265
+ 60249 1
+ 500 41987
= 60267 60268
+ 42276 1
+ 1906 8
= 60270 60271
all 60272
spec 23 69 4030
spec 60273 70 60274
spec 60269 17 60275
subst 60251 60253 60211 60266 60276
= 60246 7632
refl 60244
law 60279
subst 60278 68 71 4030 60280
subst 60247 60248 60211 60277 60281
mulS 17 8
law 60283
subst 60243 60244 60211 60282 60284
= 60239 391
addS 5 1
law 60287
refl 60209
law 60289
subst 60286 59353 9 60288 60290
subst 60240 60241 60211 60285 60291
intro 60292
gen 60293
mp 60214 60238 60294
gen 60295
gen 60296
mp 75 60208 60297
intro 60298
= 60095 58054
imp 65 60300
all 60301
= 18434 48
ind 65
= 31323 1
= 1 3469
refl 48
law 60307
subst 60306 48 0 18930 60308
subst 60305 0 48 60309 32315
mp 60303 60304 60310
= 60136 1
= 60133 1
+ 64 5
* 6 17
= 1 60315
spec 62 1 4030
spec 61 5 60317
refl 58054
law 60319
subst 60316 58054 60314 60318 60320
= 60133 42
refl 60131
law 60323
subst 60322 59 64 4030 60324
subst 60313 60314 58054 60321 60325
subst 60312 60131 58054 60326 60139
intro 60327
gen 60328
mp 60302 60311 60329
gen 60330
mp 67 60299 60331
intro 60332
* 6 198
+ 60095 198
= 60334 60335
imp 61 60336
all 60337
+ 18434 0
= 58165 60339
ind 61
= 58169 1
+ 31323 0
= 1 60343
add0 18434
law 60345
refl 60339
law 60347
subst 60344 60339 18434 60346 60348
subst 17408 18434 60339 60349 60110
subst 60342 0 60339 60350 58173
mp 60340 60341 60351
* 173 6
= 60353 1
+ 42505 173
= 60355 1
+ 60 6
+ 69 5
+ 60358 173
= 60359 1
+ 60 5
s 60361
+ 60358 17
s 60363
= 60364 1
+ 60131 1
s 60366
+ 60133 5
s 60368
= 60369 1
+ 60131 198
+ 60133 6
= 60372 59355
refl 60371
law 60374
subst 60373 60131 60095 60142 60375
= 1 60372
addS 60131 1
law 60378
subst 60377 60371 60367 60379 60375
subst 60370 60371 60335 60376 60380
= 60364 198
+ 60358 1
+ 1084 5
= 60383 60384
+ 594 1
+ 1875 5
= 60386 60387
all 60388
spec 29 59 4030
spec 60389 1 60390
spec 60385 5 60391
refl 60362
law 60393
subst 60382 60361 60366 60392 60394
subst 60365 60367 60335 60381 60395
addS 60 5
law 60397
subst 60360 60362 60335 60396 60398
= 60355 59359
subst 60400 58 60 4030 58295
subst 60356 60357 60335 60399 60401
mulS 6 1
law 60403
subst 60354 58293 60335 60402 60404
intro 60405
gen 60406
mp 60338 60352 60407
gen 60408
mp 63 60333 60409
intro 60410
* 51 198
= 60412 198
imp 56 60413
all 60414
* 51 0
= 60416 0
ind 56
mul0 51
law 60419
mp 60417 60418 60420
* 51 6
= 60422 1
+ 55 51
+ 239 51
= 60425 1
+ 55 0
s 60427
+ 239 0
s 60429
= 60430 1
s 55
= 240 198
refl 60432
law 60434
subst 60433 55 1 4030 60435
= 60430 198
add0 55
law 60438
refl 60428
law 60440
subst 60437 60427 55 60439 60441
subst 60431 60432 198 60436 60442
addS 55 0
law 60444
subst 60426 60428 198 60443 60445
mulS 51 1
law 60447
subst 60423 60424 198 60446 60448
intro 60449
gen 60450
mp 60415 60421 60451
mp 57 60411 60452
intro 60453
= 32299 1
+ 18434 1
+ 31323 5
= 60457 1
= 60457 13
refl 60456
law 60460
subst 60459 18434 0 32315 60461
subst 60458 2 1 32155 60462
mulS 1 0
law 60464
subst 60455 60456 1 60463 60465
gen 60466
mp 54 60454 60467
intro 60468
* 0 198
= 60470 0
imp 49 60471
all 60472
= 39650 0
ind 49
mp 60474 60475 39665
* 0 6
= 60477 1
+ 48 0
+ 3469 0
= 60480 1
add0 48
law 60482
subst 60481 48 0 4030 60483
mulS 0 1
law 60485
subst 60478 60479 0 60484 60486
intro 60487
gen 60488
mp 60473 60476 60489
mp 50 60469 60490
intro 60491
= 118 25
imp 60493 18815
= 133 8
imp 60495 30464
all 60496
spec 40 17 4030
spec 60497 5 60498
spec 60494 1 60499
= 1832 1
spec 14 5 46646
subst 60501 13 8 60502 4030
subst 43567 42 8 60503 42929
mp 36 60500 60504
intro 60505
gen 60506
gen 60507
gen 60508
mp 47 60492 60509
intro 60510
+ 17 198
= 60512 59353
imp 60513 37
imp 38 60514
all 60515
= 43690 32310
imp 60517 109
ind 38
subst 60055 32310 1 32312 4030
subst 1516 43690 1 60520 43696
intro 60521
mp 60518 60519 60522
= 48705 9
inj 25 8
law 60525
+ 117 6
= 60527 1
subst 60528 59353 9 60288 4030
= 1 60527
addS 17 1
law 60531
refl 60512
law 60533
subst 60530 60512 48705 60532 60534
subst 59401 60512 9 60529 60535
mp 60524 60526 60536
mp 36 4030 60537
intro 60538
intro 60539
gen 60540
mp 60516 60523 60541
gen 60542
gen 60543
mp 41 60511 60544
intro 60545
+ 117 18
= 60547 1
+ 1805 5
= 60549 1
+ 43327 1
= 1822 54854
spec 54145 17 54146
spec 60552 1 60553
= 60549 13
refl 19
law 60556
subst 60555 18 43327 43337 60557
subst 60550 60551 31 60554 60558
= 1 60549
+ 1805 1
= 60561 54853
spec 41777 5 41778
spec 60562 1 60563
subst 60560 19 20 60564 60557
subst 60548 19 31 60559 60565
gen 60566
gen 60567
gen 60568
mp 35 60546 60569
intro 60570
+ 17 13
+ 140 17
= 1 60573
spec 41777 1 41778
spec 54144 5 60575
refl 26
law 60577
subst 60574 26 60572 60576 60578
= 60547 118
refl 20
law 60581
subst 60580 8 13 44059 60582
subst 60548 60572 26 60579 60583
subst 60550 20 26 60584 60564
gen 60585
gen 60586
gen 60587
mp 30 60571 60588
intro 60589
+ 18 198
+ 17 59353
= 60591 60592
imp 21 60593
all 60594
+ 8 0
+ 5 32310
= 60596 60597
ind 21
+ 18 0
= 60600 1
= 18 25
= 1 43690
refl 32310
law 60604
subst 60603 32310 1 32312 60605
subst 60602 1 32310 60606 43698
add0 8
law 60608
subst 60601 8 60597 60607 60609
mp 60598 60599 60610
+ 1805 6
= 60612 1
s 19
s 60549
= 60615 1
s 20
s 60547
= 60618 1
+ 17 9
+ 117 44441
= 60621 118
= 1 59367
subst 60623 59353 9 60288 59379
refl 60620
law 60625
subst 60622 9 59353 60624 60626
= 1 60621
addS 17 8
law 60629
subst 60628 60620 60617 60630 60626
subst 60619 60620 60592 60627 60631
= 60615 198
refl 60614
law 60634
subst 60633 19 20 4030 60635
subst 60616 60617 60592 60632 60636
addS 18 1
law 60638
subst 60613 60614 60592 60637 60639
intro 60640
gen 60641
mp 60595 60611 60642
gen 60643
gen 60644
mp 24 60590 60645
intro 60646
= 59353 56543
imp 14 60648
all 60649
= 32310 2
ind 14
= 1 24723
refl 2
law 60654
subst 60653 2 1 32155 60655
subst 60053 1 2 60656 32312
mp 60651 60652 60657
= 44441 1
s 13
= 1 56546
spec 11 1 4030
spec 10 5 60662
subst 60661 56543 60660 60663 56575
= 44441 198
refl 9
law 60666
subst 60665 8 13 4030 60667
subst 60659 60660 56543 60664 60668
subst 59368 9 56543 60669 60288
intro 60670
gen 60671
mp 60650 60658 60672
gen 60673
mp 16 60647 60674
intro 60675
+ 6 198
s 59353
= 60677 60678
imp 10 60679
all 60680
+ 198 0
= 60682 46650
ind 10
+ 6 0
= 60685 1
subst 59309 1 32310 60606 59331
add0 198
law 60688
subst 60686 198 46650 60687 60689
mp 60683 60684 60690
+ 173 6
= 60692 1
s 7
s 56549
= 60695 1
s 9
s 44441
= 60698 198
refl 60697
law 60700
subst 60699 9 59353 60624 60701
= 60695 198
refl 60694
law 60704
subst 60703 7 9 4030 60705
subst 60696 60697 60678 60702 60706
addS 6 1
law 60708
subst 60693 60694 60678 60707 60709
intro 60710
gen 60711
mp 60681 60691 60712
gen 60713
mp 12 60676 60714
intro 60715
+ 0 198
= 60717 198
imp 3 60718
all 60719
= 59091 0
ind 3
mp 60721 60722 59093
+ 0 6
= 60724 1
s 2
s 24723
= 60727 198
refl 60726
law 60729
subst 60728 2 1 4030 60730
addS 0 1
law 60732
subst 60725 60726 198 60731 60733
intro 60734
gen 60735
mp 60720 60723 60736
mp 4 60716 60737"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, ((((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n11 : Nat, (((n3 + n11) = n4) → False)) → False) → (((∀ n11 : Nat, (((n4 + n11) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n5 + (n9 * n11)) = (n7 + (n9 * n12))) → False)) → False) → False)) → False) → (((((n0 = (Nat.succ (Nat.succ 0))) → ((((n2 = (Nat.succ 0)) → ((((n3 = 0) → ((n4 = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n11 : Nat, (((n3 + n11) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → (((∀ n11 : Nat, (((n4 + n11) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n5 + (n9 * n11)) = (n7 + (n9 * n12))) → False)) → False) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → ((n2 = (Nat.succ 0)) → ((((n3 = 0) → ((n4 = (Nat.succ (Nat.succ 0))) → False)) → (((n3 = (Nat.succ (Nat.succ 0))) → ((n4 = 0) → False)) → False)) → False))) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n0) → False)) → False) → (((n0 * n0) = (n1 + (Nat.succ 0))) → (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n3) → False)) → False) → (((∀ n11 : Nat, (((n3 + n11) = n2) → False)) → False) → (((∀ n11 : Nat, (((n4 + n11) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((n7 + (n9 * n11)) = (n5 + (n9 * n12))) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n15) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)) → False)) → False) → False)) → False) → ((((((∀ n18 : Nat, ((((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) → False)) → False) → (((∀ n18 : Nat, ((n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0)))) → False)) → False) → False)) → False) → False)) → False))))))) → (((((((∀ n15 : Nat, ((((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n4 = n3) → False) → ((n4 + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n9) * n6))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n11)))) → (((∃ n12 : Nat, (((Nat.succ ((n10 * n0) + (n1 * n11))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n6))) + ((n10 * n0) + (n1 * n11)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + (n11 * n0))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + (n11 * n0))))))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n11 : Nat, ((n3 + n11) = n4)) → ((∃ n11 : Nat, ((n4 + n11) = ((Nat.succ (Nat.succ 0)) * n2))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((n5 + (n9 * n11)) = (n7 + (n9 * n12))))) → ((((n0 = (Nat.succ (Nat.succ 0))) ∧ ((n2 = (Nat.succ 0)) ∧ ((n3 = 0) ∧ (n4 = (Nat.succ (Nat.succ 0)))))) → False) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))))))) → (n3 = n4))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n11 : Nat, ((n3 + n11) = ((Nat.succ (Nat.succ 0)) * n2))) → ((∃ n11 : Nat, ((n4 + n11) = ((Nat.succ (Nat.succ 0)) * n2))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((n5 + (n9 * n11)) = (n7 + (n9 * n12))))) → (((n0 = (Nat.succ (Nat.succ 0))) → ((n2 = (Nat.succ 0)) → ((((n3 = 0) → ((n4 = (Nat.succ (Nat.succ 0))) → False)) → ((n3 = (Nat.succ (Nat.succ 0))) ∧ (n4 = 0))) → False))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))))))) → (n3 = n4))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n0)) → (((n0 * n0) = (n1 + (Nat.succ 0))) → ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n3)) → ((∃ n11 : Nat, ((n3 + n11) = n2)) → ((∃ n11 : Nat, ((n4 + n11) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2))) → ((∃ n11 : Nat, (∃ n12 : Nat, ((n7 + (n9 * n11)) = (n5 + (n9 * n12))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n5) + n15) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n3) * n12))) + n5)))) ∧ ((∃ n15 : Nat, (((Nat.succ n6) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n6)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n7) + n15) = (Nat.succ ((Nat.succ n4) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n4) * n12))) + n7)))) ∧ ((∃ n15 : Nat, (((Nat.succ n8) + n15) = (Nat.succ ((Nat.succ n4) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n4) * n14))) + n8)))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n15) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ n15) * n12))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n17)))) → (((∃ n18 : Nat, (((Nat.succ ((n16 * n0) + (n1 * n17))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n12)))) ∧ (∃ n18 : Nat, (n11 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n12))) + ((n16 * n0) + (n1 * n17)))))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + (n17 * n0))) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + (n17 * n0))))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n9) + n15) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))))))) → (((n4 = n3) → False) → ((n4 + n3) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)))))))))))))))))))))))))) :=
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
